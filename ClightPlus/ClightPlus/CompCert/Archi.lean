/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Iris.Std.RocqPorting
public import Iris.Std.Positives

@[expose] public section

/-! # CompCert x86-64 architecture constants

The requested examples were generated for CompCert's x86/64 model. This is
the dependency slice of `CompCert-intptr/x86_64/Archi.v` needed by ClightPlus.
-/

namespace ClightPlus

namespace Archi

@[irreducible, rocq_alias Archi.ptr64]
def ptr64 : Bool := true

@[irreducible, rocq_alias Archi.big_endian]
def big_endian : Bool := false

@[rocq_alias Archi.align_int64]
def align_int64 : _root_.Int := 8

@[rocq_alias Archi.align_float64]
def align_float64 : _root_.Int := 8

@[irreducible, rocq_alias Archi.splitlong]
def splitlong : Bool := !ptr64

@[rocq_alias Archi.splitlong_ptr32]
theorem splitlong_ptr32 (H : splitlong = true) : ptr64 = false := by
  unfold splitlong at H
  cases hptr : ptr64 <;> simp_all

@[irreducible, rocq_alias Archi.default_nan_64]
def default_nan_64 : Bool × Pos :=
  (true,
    Nat.rec (motive := fun _ => Pos) Pos.xH
      (fun _ p => Pos.xO p) 51)

@[irreducible, rocq_alias Archi.default_nan_32]
def default_nan_32 : Bool × Pos :=
  (true,
    Nat.rec (motive := fun _ => Pos) Pos.xH
      (fun _ p => Pos.xO p) 22)

@[irreducible, rocq_alias Archi.choose_nan_64]
def choose_nan_64 : List (Bool × Pos) → Bool × Pos
  | [] => default_nan_64
  | n :: _ => n

@[irreducible, rocq_alias Archi.choose_nan_32]
def choose_nan_32 : List (Bool × Pos) → Bool × Pos
  | [] => default_nan_32
  | n :: _ => n

@[rocq_alias Archi.choose_nan_64_idem]
theorem choose_nan_64_idem (n : Bool × Pos) :
    choose_nan_64 [n, n] = choose_nan_64 [n] := by
  simp only [choose_nan_64]

@[rocq_alias Archi.choose_nan_32_idem]
theorem choose_nan_32_idem (n : Bool × Pos) :
    choose_nan_32 [n, n] = choose_nan_32 [n] := by
  simp only [choose_nan_32]

@[irreducible, rocq_alias Archi.fma_order]
def fma_order {A : Type} (x y z : A) : A × A × A :=
  (x, y, z)

@[irreducible, rocq_alias Archi.fma_invalid_mul_is_nan]
def fma_invalid_mul_is_nan : Bool := false

@[irreducible, rocq_alias Archi.float_of_single_preserves_sNaN]
def float_of_single_preserves_sNaN : Bool := false

@[irreducible, rocq_alias Archi.float_conversion_default_nan]
def float_conversion_default_nan : Bool := false

/- `win64` is a build-time parameter in Coq.  This project targets the
non-Windows x86-64 ABI; an irreducible definition preserves abstraction. -/
@[irreducible, rocq_alias Archi.win64]
def win64 : Bool := false

end Archi

end ClightPlus
