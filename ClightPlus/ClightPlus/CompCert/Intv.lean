/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Coqlib
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Semi-open integer intervals

Dependency-directed port of `CompCert-intptr/lib/Intv.v`.
-/

namespace ClightPlus.Intv

@[rocq_alias Intv.interv]
def interv : Type := _root_.Int × _root_.Int

@[rocq_alias Intv.In]
def In (x : _root_.Int) (i : interv) : Prop := i.1 ≤ x ∧ x < i.2

@[rocq_alias Intv.In_dec]
def In_dec (x : _root_.Int) (i : interv) : Decidable (In x i) :=
  by
    unfold In
    infer_instance

@[rocq_alias Intv.notin_range]
theorem notin_range (x : _root_.Int) (i : interv)
    (OUTSIDE : x < i.1 ∨ x ≥ i.2) : ¬In x i := by
  unfold In
  omega

@[rocq_alias Intv.range_notin]
theorem range_notin (x : _root_.Int) (i : interv)
    (NOT_IN : ¬In x i) (NONEMPTY : i.1 < i.2) :
    x < i.1 ∨ x ≥ i.2 := by
  unfold In at NOT_IN
  omega

@[rocq_alias Intv.empty]
def empty (i : interv) : Prop := i.1 ≥ i.2

@[rocq_alias Intv.empty_dec]
def empty_dec (i : interv) : Decidable (empty i) := by
  unfold empty
  infer_instance

@[rocq_alias Intv.is_notempty]
theorem is_notempty (i : interv) (NONEMPTY : i.1 < i.2) : ¬empty i := by
  unfold empty
  omega

@[rocq_alias Intv.empty_notin]
theorem empty_notin (x : _root_.Int) (i : interv) (EMPTY : empty i) :
    ¬In x i := by
  unfold empty In at *
  omega

@[rocq_alias Intv.in_notempty]
theorem in_notempty (x : _root_.Int) (i : interv) (MEMBER : In x i) :
    ¬empty i := by
  unfold empty In at *
  omega

@[rocq_alias Intv.disjoint]
def disjoint (i j : interv) : Prop := ∀ x, In x i → ¬In x j

@[rocq_alias Intv.disjoint_sym]
theorem disjoint_sym (i j : interv) (DISJOINT : disjoint i j) :
    disjoint j i := by
  intro x MEMBER_J MEMBER_I
  exact DISJOINT x MEMBER_I MEMBER_J

@[rocq_alias Intv.empty_disjoint_r]
theorem empty_disjoint_r (i j : interv) (EMPTY : empty j) :
    disjoint i j := by
  intro x _MEMBER
  exact empty_notin x j EMPTY

@[rocq_alias Intv.empty_disjoint_l]
theorem empty_disjoint_l (i j : interv) (EMPTY : empty i) :
    disjoint i j := by
  exact disjoint_sym j i (empty_disjoint_r j i EMPTY)

@[rocq_alias Intv.disjoint_range]
theorem disjoint_range (i j : interv)
    (SEPARATED : i.2 ≤ j.1 ∨ j.2 ≤ i.1) : disjoint i j := by
  intro x MEMBER_I MEMBER_J
  unfold In at MEMBER_I MEMBER_J
  omega

end ClightPlus.Intv
