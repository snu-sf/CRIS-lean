/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.Tactics
public import ClightPlus.Compiler.ClightPlusFailureMode
public import ClightPlus.Compiler.ClightPlusSkel
public import ClightPlus.CompCert.Clightdefs
public import ClightPlus.CompCert.Globalenvs
public import ClightPlus.CompCert.IntPtrRel
public import ClightPlus.Mem.ClightPlusMemHeader
public meta import ClightPlus.Compiler.ClightPlusCompat
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Concrete ClightPlus memory module

Lean port of `mem/ClightPlusMemI.v`.
-/

namespace ClightPlus
-- PTree indexes blocks using their Pos representation.
set_option backward.isDefEq.respectTransparency.types false

open CRIS itreeS
open Iris BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace MemI

@[rocq_alias MemI.loadbytesv]
def loadbytesv (m : mem) (addr : val) (sz : _root_.Int) : Option (List memval) :=
  match addr with
  | Vint n =>
      if !Archi.ptr64 then
        match Mem.denormalize (Int.unsigned n) m with
        | some (b, ofs) => Mem.loadbytes m b ofs sz
        | none => none
      else none
  | Vlong n =>
      if Archi.ptr64 then
        match Mem.denormalize (Int64.unsigned n) m with
        | some (b, ofs) => Mem.loadbytes m b ofs sz
        | none => none
      else none
  | Vptr b ofs => Mem.loadbytes m b (Ptrofs.unsigned ofs) sz
  | _ => none

@[rocq_alias MemI.storebytesv]
def storebytesv (m : mem) (addr : val) (mvl : List memval) : Option mem :=
  match addr with
  | Vint n =>
      if !Archi.ptr64 then
        match Mem.denormalize (Int.unsigned n) m with
        | some (b, ofs) => Mem.storebytes m b ofs mvl
        | none => none
      else none
  | Vlong n =>
      if Archi.ptr64 then
        match Mem.denormalize (Int64.unsigned n) m with
        | some (b, ofs) => Mem.storebytes m b ofs mvl
        | none => none
      else none
  | Vptr b ofs => Mem.storebytes m b (Ptrofs.unsigned ofs) mvl
  | _ => none

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

@[rocq_alias MemI.scopes]
def scopes : List String := ["Mem"]

@[rocq_alias MemI.v_mem]
def v_mem : key := "Mem" ↯ "Mem"

variable (genv : CRIS.GEnv.t.{0})

@[rocq_alias MemI.non_static_glob]
def non_static_glob : List String → List block
  | [] => []
  | x :: publics =>
      match (CEnv.load_genvenv genv).id2blk x with
      | some b => Pos.of_succ_nat b :: non_static_glob publics
      | none => non_static_glob publics

def init_mem_mode (mode : FailureMode.t) (varg : List String) : itree (crisE.{0} «Σ») Unit :=
  let global_block_capture := non_static_glob genv varg
  ITree.iter
    (fun bs =>
      match bs with
      | [] => Ret (Sum.inr ())
      | b :: bs' =>
          FailureMode.ccall mode MemName.capture [Vptr b Ptrofs.zero] ;;;
          Ret (Sum.inl bs'))
    global_block_capture

/-- Legacy U interface. -/
@[rocq_alias MemI.init_mem]
def init_mem := legacy_eta% (init_mem_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations init_mem via init_mem_mode

def salloc_mode (mode : FailureMode.t) (varg : _root_.Int) : itree (crisE.{0} «Σ») block :=
  mem <- FailureMode.cget mode v_mem ;;
  let (mem1, blk) := Mem.alloc mem 0 varg
  cput v_mem mem1 ;;;
  Ret blk

/-- Legacy U interface. -/
@[rocq_alias MemI.salloc]
def salloc := legacy_eta% (salloc_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations salloc via salloc_mode

def sfree_mode (mode : FailureMode.t) (varg : Option block × _root_.Int) : itree (crisE.{0} «Σ») Unit :=
  mem <- FailureMode.cget mode v_mem ;;
  let (ob, sz) := varg
  match ob with
  | some b =>
      mem1 <- (FailureMode.unwrap mode (Mem.free mem b 0 sz)) ;;
      cput v_mem mem1
  | none => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias MemI.sfree]
def sfree := legacy_eta% (sfree_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations sfree via sfree_mode

def load_mode (mode : FailureMode.t) (varg : memory_chunk × val) : itree (crisE.{0} «Σ») val :=
  mem <- FailureMode.cget mode v_mem ;;
  let (chunk, addr) := varg
  v <- (FailureMode.unwrap mode (Mem.loadv chunk mem addr)) ;;
  Ret v

/-- Legacy U interface. -/
@[rocq_alias MemI.load]
def load := legacy_eta% (load_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations load via load_mode

def loadbytes_mode (mode : FailureMode.t) (varg : val × _root_.Int) : itree (crisE.{0} «Σ») (List memval) :=
  mem <- FailureMode.cget mode v_mem ;;
  let (addr, n) := varg
  v <- (FailureMode.unwrap mode (loadbytesv mem addr n)) ;;
  Ret v

/-- Legacy U interface. -/
@[rocq_alias MemI.loadbytes]
def loadbytes := legacy_eta% (loadbytes_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations loadbytes via loadbytes_mode

def store_mode (mode : FailureMode.t) (varg : memory_chunk × val × val) : itree (crisE.{0} «Σ») Unit :=
  mem <- FailureMode.cget mode v_mem ;;
  let (chunk, addr, v) := varg
  mem1 <- (FailureMode.unwrap mode (Mem.storev chunk mem addr v)) ;;
  cput v_mem mem1

/-- Legacy U interface. -/
@[rocq_alias MemI.store]
def store := legacy_eta% (store_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations store via store_mode

def storebytes_mode (mode : FailureMode.t) (varg : val × List memval) : itree (crisE.{0} «Σ») Unit :=
  mem <- FailureMode.cget mode v_mem ;;
  let (addr, bytes) := varg
  mem1 <- (FailureMode.unwrap mode (storebytesv mem addr bytes)) ;;
  cput v_mem mem1

/-- Legacy U interface. -/
@[rocq_alias MemI.storebytes]
def storebytes := legacy_eta% (storebytes_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations storebytes via storebytes_mode

def cmp_ptr_mode (mode : FailureMode.t) (varg : comparison × val × val) : itree (crisE.{0} «Σ») Bool :=
  let (c, v1, v2) := varg
  mem <- FailureMode.cget mode v_mem ;;
  if Archi.ptr64 then (FailureMode.unwrap mode (cmplu_join_common mem c v1 v2))
  else (FailureMode.unwrap mode (cmpu_join_common mem c v1 v2))

/-- Legacy U interface. -/
@[rocq_alias MemI.cmp_ptr]
def cmp_ptr := legacy_eta% (cmp_ptr_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations cmp_ptr via cmp_ptr_mode

def sub_ptr_mode (mode : FailureMode.t) (varg : _root_.Int × val × val) : itree (crisE.{0} «Σ») val :=
  let (sz, v1, v2) := varg
  mem <- FailureMode.cget mode v_mem ;;
  n <- (FailureMode.unwrap mode (Cop._sem_ptr_sub_join_common v1 v2 mem)) ;;
  if Coqlib.proj_sumbool (Coqlib.zlt 0 sz) &&
      Coqlib.proj_sumbool (Coqlib.zle sz Ptrofs.max_signed) then
    Ret (Vptrofs (Ptrofs.divs n (Ptrofs.repr sz)))
  else FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias MemI.sub_ptr]
def sub_ptr := legacy_eta% (sub_ptr_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations sub_ptr via sub_ptr_mode

def non_null_mode (mode : FailureMode.t) (varg : val) : itree (crisE.{0} «Σ») Bool :=
  mem <- FailureMode.cget mode (A := mem) v_mem ;;
  match varg with
  | Vptr b ofs =>
      if Mem.weak_valid_pointer mem b (Ptrofs.unsigned ofs) then
        Ret true
      else FailureMode.fail mode
  | Vlong i =>
      if Archi.ptr64 then Ret (Int64.cmpu Cne Int64.zero i)
      else FailureMode.fail mode
  | Vint i =>
      if !Archi.ptr64 then Ret (Int.cmpu Cne Int.zero i)
      else FailureMode.fail mode
  | _ => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias MemI.non_null]
def non_null := legacy_eta% (non_null_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations non_null via non_null_mode

def get_valid_ptr_mode (mode : FailureMode.t) (varg : val) : itree (crisE.{0} «Σ») (block × ptrofs) :=
  mem <- FailureMode.cget mode v_mem ;;
  v <- (FailureMode.unwrap mode (Mem.to_ptr varg mem)) ;;
  match v with
  | Vptr b ofs =>
      FailureMode.guard mode (Mem.perm mem b (Ptrofs.unsigned ofs) Cur Nonempty) ;;;
      Ret (b, ofs)
  | _ => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias MemI.get_valid_ptr]
def get_valid_ptr := legacy_eta% (get_valid_ptr_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations get_valid_ptr via get_valid_ptr_mode

def malloc_mode (mode : FailureMode.t) (varg : List val) : itree (crisE.{0} «Σ») val :=
  mem <- FailureMode.cget mode (A := mem) v_mem ;;
  allocated <-
    (match Archi.ptr64, varg with
    | true, [Vlong i] => Ret
        (Mem.alloc mem (-size_chunk Mptr) (Int64.unsigned i))
    | false, [Vint i] => Ret
        (Mem.alloc mem (-size_chunk Mptr) (Int.unsigned i))
    | _, _ => FailureMode.fail mode) ;;
  let (mem1, b) := allocated
  v <- (FailureMode.unwrap mode (varg.head?)) ;;
  mem2 <- (FailureMode.unwrap mode (Mem.store Mptr mem1 b (-size_chunk Mptr) v)) ;;
  cput v_mem mem2 ;;;
  Ret (Vptr b Ptrofs.zero)

/-- Legacy U interface. -/
@[rocq_alias MemI.malloc]
def malloc := legacy_eta% (malloc_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations malloc via malloc_mode

def free_mode (mode : FailureMode.t) (varg : List val) : itree (crisE.{0} «Σ») val :=
  mem <- FailureMode.cget mode (A := mem) v_mem ;;
  isnull <-
    (match Archi.ptr64, varg with
    | true, [Vlong i] => Ret (Int64.eq i Int64.zero)
    | false, [Vint i] => Ret (Int.eq i Int.zero)
    | _, [_] => Ret false
    | _, _ => FailureMode.fail mode) ;;
  if isnull then Ret Vundef
  else
    match varg with
    | [vaddr] =>
        match Mem.to_ptr vaddr mem with
        | some (Vptr b ofs) =>
            v_sz <- (FailureMode.unwrap mode (Mem.load Mptr mem b (Ptrofs.unsigned ofs - size_chunk Mptr))) ;;
            let sz :=
              match Archi.ptr64, v_sz with
              | true, Vlong i => Int64.unsigned i
              | false, Vint i => Int.unsigned i
              | _, _ => -1
            if Coqlib.proj_sumbool (Coqlib.zlt 0 sz) then
              mem' <- (FailureMode.unwrap mode (Mem.free mem b (Ptrofs.unsigned ofs - size_chunk Mptr)
                (Ptrofs.unsigned ofs + sz))) ;;
              cput v_mem mem' ;;;
              Ret Vundef
            else FailureMode.fail mode
        | _ => FailureMode.fail mode
    | _ => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias MemI.free]
def free := legacy_eta% (free_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations free via free_mode

def memcpy_mode (mode : FailureMode.t) (varg : _root_.Int × _root_.Int × List val) : itree (crisE.{0} «Σ») val :=
  let (al, sz, vl) := varg
  match vl with
  | [vaddr, vaddr'] =>
      if sz = 0 then Ret Vundef
      else
        mem <- FailureMode.cget mode v_mem ;;
        vp <- (FailureMode.unwrap mode (Mem.to_ptr vaddr mem)) ;;
        vp' <- (FailureMode.unwrap mode (Mem.to_ptr vaddr' mem)) ;;
        match vp, vp' with
        | Vptr b ofs, Vptr b' ofs' =>
            let chk1 := decide (al = 1) || decide (al = 2) || decide (al = 4) || decide (al = 8)
            let chk2 := decide (0 ≤ sz) && decide (al ∣ sz)
            let chk3 := decide (al ∣ Ptrofs.unsigned ofs') && decide (al ∣ Ptrofs.unsigned ofs)
            if !(chk1 && chk2 && chk3) then FailureMode.fail mode
            else
              let odst := Ptrofs.unsigned ofs
              let osrc := Ptrofs.unsigned ofs'
              let chk4 := decide (osrc + sz ≤ odst) || decide (odst + sz ≤ osrc) ||
                decide (b' ≠ b) || decide (odst = osrc)
              if !chk4 then FailureMode.fail mode
              else
                bytes <- (FailureMode.unwrap mode (Mem.loadbytes mem b' osrc sz)) ;;
                mem' <- (FailureMode.unwrap mode (Mem.storebytes mem b odst bytes)) ;;
                cput v_mem mem' ;;;
                Ret Vundef
        | _, _ => FailureMode.fail mode
  | _ => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias MemI.memcpy]
def memcpy := legacy_eta% (memcpy_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations memcpy via memcpy_mode

def capture_mode (mode : FailureMode.t) (varg : List val) : itree (crisE.{0} «Σ») val :=
  mem <- FailureMode.cget mode (A := mem) v_mem ;;
  match varg with
  | [Vptr b ofs] =>
      guarantee (¬Mem.capture_oom mem b) ;;;
      FailureMode.guard mode (∃ addr mem', Mem.capture mem b addr mem') ;;;
      chosen <- trigger
        (ULift.{1,0}
          {im' : _root_.Int × ClightPlus.mem // Mem.capture mem b im'.1 im'.2})
        (coreE.Choose
          (ULift.{1,0}
            {im' : _root_.Int × ClightPlus.mem // Mem.capture mem b im'.1 im'.2})) ;;
      let i := chosen.down.val.1
      let mem' := chosen.down.val.2
      cput v_mem mem' ;;;
      Ret (Vptrofs (Ptrofs.repr (i + Ptrofs.unsigned ofs)))
  | [Vint i] =>
      if Archi.ptr64 then FailureMode.fail mode
      else Ret (Vint i)
  | [Vlong i] =>
      if Archi.ptr64 then Ret (Vlong i)
      else FailureMode.fail mode
  | _ => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias MemI.capture]
def capture := legacy_eta% (capture_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations capture via capture_mode

def realloc_mode (mode : FailureMode.t) (varg : List val) : itree (crisE.{0} «Σ») val :=
  match varg with
  | [addr, v_sz'] =>
      match Archi.ptr64, addr with
      | true, Vlong i =>
          if Int64.eq i Int64.zero then
            FailureMode.ccall mode MemName.malloc [v_sz']
          else FailureMode.fail mode
      | false, Vint i =>
          if Int.eq i Int.zero then
            FailureMode.ccall mode MemName.malloc [v_sz']
          else FailureMode.fail mode
      | _, Vptr b ofs =>
          mem <- FailureMode.cget mode v_mem ;;
          v_sz <- (FailureMode.unwrap mode (Mem.load Mptr mem b (Ptrofs.unsigned ofs - size_chunk Mptr))) ;;
          let sz : _root_.Int :=
            match Archi.ptr64, v_sz with
            | true, Vlong i => Int64.unsigned i
            | false, Vint i => Int.unsigned i
            | _, _ => -1
          let sz' : _root_.Int :=
            match Archi.ptr64, v_sz' with
            | true, Vlong i => Int64.unsigned i
            | false, Vint i => Int.unsigned i
            | _, _ => -1
          if decide (0 ≤ sz) && decide (0 ≤ sz') then
            addr' <- FailureMode.ccall mode MemName.malloc [v_sz'] ;;
            data <- FailureMode.ccall mode MemName.loadbytes (addr, sz) ;;
            FailureMode.ccall mode MemName.free [addr] ;;;
            FailureMode.ccall mode MemName.storebytes
              (addr', data.take sz'.toNat) ;;;
            Ret addr'
          else FailureMode.fail mode
      | _, _ => FailureMode.fail mode
  | _ => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias MemI.realloc]
def realloc := legacy_eta% (realloc_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations realloc via realloc_mode

/-! ## Initial memory -/

@[rocq_alias MemI.store_init_data]
def store_init_data (m : mem) (b : block) (p : _root_.Int) : init_data → Option mem
  | Init_int8 n => Mem.store Mint8unsigned m b p (Vint n)
  | Init_int16 n => Mem.store Mint16unsigned m b p (Vint n)
  | Init_int32 n => Mem.store Mint32 m b p (Vint n)
  | Init_int64 n => Mem.store Mint64 m b p (Vlong n)
  | Init_float32 n => Mem.store Mfloat32 m b p (Vsingle n)
  | Init_float64 n => Mem.store Mfloat64 m b p (Vfloat n)
  | Init_space _ => some m
  | Init_addrof symb ofs =>
      match (CEnv.load_genvenv genv).id2blk (Clightdefs.string_of_ident symb) with
      | some b' => Mem.store Mptr m b p (Vptr (Pos.of_succ_nat b') ofs)
      | none => none

@[rocq_alias MemI.store_init_data_list]
def store_init_data_list : mem → block → _root_.Int → List init_data → Option mem
  | m, _, _, [] => some m
  | m, b, p, id :: idl' =>
      (store_init_data genv m b p id).bind
        (fun m' => store_init_data_list m' b (p + init_data_size id) idl')

@[rocq_alias MemI.alloc_global]
def alloc_global (m : mem) (gd : globdef Clight.fundef Ctypes.type) : Option mem :=
  match gd with
  | Gfun _ =>
      let (m1, b) := Mem.alloc m 0 1
      Mem.drop_perm m1 b 0 1 Nonempty
  | Gvar v =>
      let init := v.gvar_init
      let sz := init_data_list_size init
      let (m1, b) := Mem.alloc m 0 sz
      (store_zeros m1 b 0 sz).bind (fun m2 =>
        (store_init_data_list genv m2 b 0 init).bind (fun m3 =>
          Mem.drop_perm m3 b 0 sz (Genv.perm_globvar v)))

@[rocq_alias MemI.alloc_globals]
def alloc_globals : mem → CRIS.GEnv.t.{0} → Option mem
  | m, [] => some m
  | m, (_, t) :: gl' =>
      match Any.downcast (T := globdef Clight.fundef Ctypes.type) t with
      | some gd => (alloc_global genv m gd).bind (fun m' => alloc_globals m' gl')
      | none =>
          let (m', _) := Mem.alloc m 0 0
          alloc_globals m' gl'

@[rocq_alias MemI.load_mem]
def load_mem : Option mem := alloc_globals genv Mem.empty genv

@[rocq_alias MemI.default_mem]
def default_mem : mem where
  mem_contents := Mem.empty.mem_contents
  mem_access := Mem.empty.mem_access
  mem_concrete := Mem.empty.mem_concrete
  nextblock := Pos.add Mem.empty.nextblock (Pos.of_nat genv.length)
  access_max := Mem.empty.access_max
  nextblock_noaccess := by
    intro b ofs k _
    change PMap.get b (PMap.init (fun _ _ => none)) ofs k = none
    rw [PMap.gi]
  contents_default := Mem.empty.contents_default
  nextblocks_logical := by
    intro b _
    exact PTree.gempty b
  valid_address_bounded := by
    intro bo addr H
    cases H with
    | addr_in_block_intro caddr HC _ _ =>
        change PTree.get bo (PTree.empty _root_.Int) = some caddr at HC
        rw [PTree.gempty] at HC
        contradiction
  no_concrete_overlap := by
    intro addr b1 b2 H1 _
    cases H1 with
    | addr_in_block_intro caddr HC _ _ =>
        change PTree.get b1 (PTree.empty _root_.Int) = some caddr at HC
        rw [PTree.gempty] at HC
        contradiction
  concrete_align := by
    intro b zero_addr HC
    change PTree.get b (PTree.empty _root_.Int) = some zero_addr at HC
    rw [PTree.gempty] at HC
    contradiction
  weak_valid_address_range := by
    intro b zero_addr ofs HC
    change PTree.get b (PTree.empty _root_.Int) = some zero_addr at HC
    rw [PTree.gempty] at HC
    contradiction

def mask : emask.{0} «Σ» :=
  msk_real (msk_scp scopes msk_true)

def fnsems_mode (mode : FailureMode.t) : fnsemmap.{0} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name MemName.init_mem),
        some (mask, (none,
          FailureMode.cfun mode MemName.init_mem ((init_mem_mode (mode := mode)) genv)))),
     (fname.funid (fn_name MemName.salloc),
        some (mask, (none,
          FailureMode.cfun mode MemName.salloc (salloc_mode (mode := mode))))),
     (fname.funid (fn_name MemName.sfree),
        some (mask, (none,
          FailureMode.cfun mode MemName.sfree (sfree_mode (mode := mode))))),
     (fname.funid (fn_name MemName.load),
        some (mask, (none,
          FailureMode.cfun mode MemName.load (load_mode (mode := mode))))),
     (fname.funid (fn_name MemName.store),
        some (mask, (none,
          FailureMode.cfun mode MemName.store (store_mode (mode := mode))))),
     (fname.funid (fn_name MemName.sub_ptr),
        some (mask, (none,
          FailureMode.cfun mode MemName.sub_ptr (sub_ptr_mode (mode := mode))))),
     (fname.funid (fn_name MemName.cmp_ptr),
        some (mask, (none,
          FailureMode.cfun mode MemName.cmp_ptr (cmp_ptr_mode (mode := mode))))),
     (fname.funid (fn_name MemName.get_valid_ptr),
        some (mask, (none,
          FailureMode.cfun mode MemName.get_valid_ptr (get_valid_ptr_mode (mode := mode))))),
     (fname.funid (fn_name MemName.non_null),
        some (mask, (none,
          FailureMode.cfun mode MemName.non_null (non_null_mode (mode := mode))))),
     (fname.funid (fn_name MemName.malloc),
        some (mask, (none,
          FailureMode.cfun mode MemName.malloc (malloc_mode (mode := mode))))),
     (fname.funid (fn_name MemName.free),
        some (mask, (none,
          FailureMode.cfun mode MemName.free (free_mode (mode := mode))))),
     (fname.funid (fn_name MemName.memcpy),
        some (mask, (none,
          FailureMode.cfun mode MemName.memcpy (memcpy_mode (mode := mode))))),
     (fname.funid (fn_name MemName.capture),
        some (mask, (none,
          FailureMode.cfun mode MemName.capture (capture_mode (mode := mode)))))]

/-- Legacy U interface. -/
@[rocq_alias MemI.fnsems]
def fnsems := legacy_eta% (fnsems_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations fnsems via fnsems_mode

private theorem fnsems_lookup_mask_mode (mode : FailureMode.t) {fno : fname} {x : fnsem_type.{0} «Σ»} :
    PartialMap.get? ((fnsems_mode (mode := mode)) genv) fno = some (some x) →
      x.1 = mask := by
  intro hx
  unfold fnsems_mode at hx
  dsimp only at hx
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  change PartialMap.get? (∅ : fnsemmap.{0} «Σ») fno = some (some x) at hx
  rw [Iris.Std.lookup_empty] at hx
  cases hx

def initial_st : initMap.{0} :=
  let m := match load_mem genv with
    | some m => m
    | none => default_mem genv
  PartialMap.singleton v_mem (some (m↑))

def Mod_mode (mode : FailureMode.t) : SMod.t.{0} «Σ» :=
  { scopes := scopes
    fnsems := (fnsems_mode (mode := mode)) genv
    initial_st := initial_st genv
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get? ((fnsems_mode (mode := mode) («Σ» := «Σ»)) genv) fno with
      | none => simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none => simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := (fnsems_lookup_mask_mode (mode := mode) (genv := genv)) hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                simp [mask, msk_real, msk_scp] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
              · intro k hmaskEvent
                simp [mask, msk_real, msk_scp] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
    well_scoped_init := by
      intro k hk
      unfold initial_st at hk
      split at hk <;>
        rw [Iris.Std.dom_singleton] at hk <;>
        subst k <;>
        simp [v_mem, scopes, sf]
    nodup_init := by
      intro _ k v hv
      unfold initial_st at hv
      split at hv <;>
        rw [Iris.Std.lookup_singleton_Some] at hv <;>
        rcases hv with ⟨_, hv⟩ <;>
        subst v <;>
        rfl }

/-- Legacy U interface. -/
@[rocq_alias MemI.Mod]
def Mod := legacy_eta% (Mod_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations Mod via Mod_mode

def t_mode (mode : FailureMode.t) : CRIS.Mod.t.{0} «Σ» :=
  SMod.to_mod (Γ := Γ) (β := β) (∅ : specmap.{0} «Σ»)
    ((Mod_mode (mode := mode)) genv)

/-- Legacy U interface. -/
@[rocq_alias MemI.t]
def t (genv : CRIS.GEnv.t.{0}) : CRIS.Mod.t.{0} «Σ» :=
  legacy_eta% (t_mode (Γ := Γ) (β := β) (τ := τ) genv .U)

legacy_u_equations t via t_mode

end MemI

end

end ClightPlus
