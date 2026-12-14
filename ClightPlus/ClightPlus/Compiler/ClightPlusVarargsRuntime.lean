/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusExprgen

@[expose] public section

namespace ClightPlus.VarargsRuntime

open CRIS itreeS
open scoped itreeS.ITreeNotations

/-! Memory-backed variadic arguments for the pinned x86-64 ELF frontend.
The register save area and overflow area belong to the invocation. Each
24-byte va_list contains independent cursors into those shared areas, so the
frontend's ordinary memcpy lowering of va_copy preserves its behavior.
-/

structure Cursor where
  gp : Nat := 0
  fp : Nat := 0
  stack : Nat := 0
  deriving DecidableEq, Repr

structure Frame where
  save : block
  overflow : block
  overflowSize : _root_.Int
  gp : Nat
  fp : Nat
  stack : Nat

structure Slot where
  floating : Bool
  chunk : memory_chunk
  value : val

structure Placement where
  overflow : Bool
  offset : Nat
  slot : Slot

/-- Register counters saturate; both classes share the overflow cursor. -/
def place (c : Cursor) (s : Slot) : Placement × Cursor :=
  if s.floating then
    if c.fp < 8 then
      (⟨false, 48 + 16 * c.fp, s⟩, { c with fp := c.fp + 1 })
    else
      (⟨true, c.stack, s⟩, { c with stack := c.stack + 8 })
  else if c.gp < 6 then
    (⟨false, 8 * c.gp, s⟩, { c with gp := c.gp + 1 })
  else
    (⟨true, c.stack, s⟩, { c with stack := c.stack + 8 })

def layout (c : Cursor) : List Slot → List Placement × Cursor
  | [] => ([], c)
  | s :: ss =>
      let (p, c') := place c s
      let (ps, c'') := layout c' ss
      (p :: ps, c'')

/-- GP save instructions store full eight-byte slots. Widening integer
arguments also makes their low four bytes readable by va_int32. -/
def integerSlot : val → Option Slot
  | Vint i => some ⟨false, Mint64, Vlong (Int64.repr (Int.unsigned i))⟩
  | Vlong i => some ⟨false, Mint64, Vlong i⟩
  | Vptr b o => some ⟨false, Mint64, Vptr b o⟩
  | Vundef => some ⟨false, Mint64, Vundef⟩
  | _ => none

/-- Named argument types determine their ABI class even for undefined values.
Small named floating arguments occupy FP slots without variadic promotion. -/
def namedSlot (ty : Ctypes.type) (v : val) : Option Slot :=
  match ty, v with
  | Ctypes.Tfloat Ctypes.F32 _, Vsingle _
  | Ctypes.Tfloat Ctypes.F32 _, Vundef => some ⟨true, Mfloat32, v⟩
  | Ctypes.Tfloat Ctypes.F64 _, Vfloat _
  | Ctypes.Tfloat Ctypes.F64 _, Vundef => some ⟨true, Mfloat64, v⟩
  | Ctypes.Tfloat _ _, _ => none
  | Ctypes.Tint _ _ _, _ | Ctypes.Tlong _ _, _ | Ctypes.Tpointer _ _, _
  | Ctypes.Tarray _ _ _, _ | Ctypes.Tstruct _ _, _ | Ctypes.Tunion _ _, _ =>
      integerSlot v
  | _, _ => none

/-- The caller has applied default argument promotions. An undefined surplus
argument has no recoverable ABI class in List val, so it is rejected explicitly. -/
def extraSlot (v : val) : Option Slot :=
  match v with
  | Vfloat _ => some ⟨true, Mfloat64, v⟩
  | Vint _ | Vlong _ | Vptr _ _ => integerSlot v
  | _ => none

def splitSlots : List (ident × Ctypes.type) → List val →
    Option (List Slot × List Slot)
  | [], args => do
      let extra ← args.mapM extraSlot
      pure ([], extra)
  | (_, ty) :: fixed, arg :: args => do
      let s ← namedSlot ty arg
      let (named, extra) ← splitSlots fixed args
      pure (s :: named, extra)
  | _, _ => none

def offset (p : val) (n : _root_.Int) : val :=
  Val.addl p (Vlong (Int64.repr n))

/-- The memory contract requires positive allocation sizes. A single backing
byte for an empty overflow area still cannot satisfy any supported va_arg load. -/
def overflowAllocationSize (stack : Nat) : Nat := max 1 stack

noncomputable section

variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]

def storePlacements (mode : FailureMode.t) (save overflow : block) :
    List Placement → itree eff Unit
  | [] => Ret ()
  | p :: ps =>
      FailureMode.ccall mode MemName.store
        (p.slot.chunk, Vptr (if p.overflow then overflow else save)
          (Ptrofs.repr p.offset), p.slot.value) ;;;
      storePlacements mode save overflow ps

/-- Allocate both invocation-owned areas, including positive backing storage
when no arguments overflow. Extraction still uses the existing memory checks. -/
def setup (mode : FailureMode.t) (fixed : List (ident × Ctypes.type))
    (args : List val) : itree eff Frame :=
  if Archi.ptr64 && !Archi.win64 then
    slots <- FailureMode.unwrap mode (splitSlots fixed args) ;;
    let (named, first) := layout {} slots.1
    let (extra, final) := layout first slots.2
    let overflowSize := overflowAllocationSize final.stack
    save <- FailureMode.ccall mode MemName.salloc 176 ;;
    overflow <- FailureMode.ccall mode MemName.salloc overflowSize ;;
    storePlacements mode save overflow (named ++ extra) ;;;
    Ret ⟨save, overflow, overflowSize, first.gp, first.fp, first.stack⟩
  else FailureMode.fail mode

def «initialize» (mode : FailureMode.t) (frame : Frame) (ap : val) : itree eff Unit :=
  FailureMode.ccall mode MemName.store
    (Mint32, ap, Vint (Int.repr (8 * frame.gp))) ;;;
  FailureMode.ccall mode MemName.store
    (Mint32, offset ap 4, Vint (Int.repr (48 + 16 * frame.fp))) ;;;
  FailureMode.ccall mode MemName.store
    (Mint64, offset ap 8, Vptr frame.overflow (Ptrofs.repr frame.stack)) ;;;
  FailureMode.ccall mode MemName.store
    (Mint64, offset ap 16, Vptr frame.save Ptrofs.zero)

def extractAt (mode : FailureMode.t) (chunk : memory_chunk) (floating : Bool)
    (ap : val) (i : int) : itree eff val :=
  let field := if floating then 4 else 0
  let limit := if floating then 176 else 48
  let stride := if floating then 16 else 8
  if Int.unsigned i < limit then
    save <- FailureMode.ccall mode MemName.load (Mint64, offset ap 16) ;;
    v <- FailureMode.ccall mode MemName.load (chunk, offset save (Int.unsigned i)) ;;
    FailureMode.ccall mode MemName.store
      (Mint32, offset ap field, Vint (Int.add i (Int.repr stride))) ;;;
    Ret v
  else
    overflow <- FailureMode.ccall mode MemName.load (Mint64, offset ap 8) ;;
    v <- FailureMode.ccall mode MemName.load (chunk, overflow) ;;
    FailureMode.ccall mode MemName.store
      (Mint64, offset ap 8, offset overflow 8) ;;;
    Ret v

/-- Each helper reads and advances the cursor held in the actual va_list.
Mint64 preserves pointer fragments, including va_arg(ap, char *). -/
def extract (mode : FailureMode.t) (chunk : memory_chunk) (floating : Bool)
    (ap : val) : itree eff val :=
  if (floating && decide (chunk = Mfloat64)) ||
      (!floating && decide (chunk = Mint32 ∨ chunk = Mint64)) then
    let field := if floating then 4 else 0
    cursor <- FailureMode.ccall mode MemName.load (Mint32, offset ap field) ;;
    match cursor with
    | Vint i => extractAt mode chunk floating ap i
    | _ => FailureMode.fail mode
  else FailureMode.fail mode

def release (mode : FailureMode.t) (frame : Frame) : itree eff Unit :=
  FailureMode.ccall mode MemName.sfree (some frame.overflow, frame.overflowSize) ;;;
  FailureMode.ccall mode MemName.sfree (some frame.save, 176)

end
end ClightPlus.VarargsRuntime
