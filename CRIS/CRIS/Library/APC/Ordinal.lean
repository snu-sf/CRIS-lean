/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # APC-local ordinal tree

Lean port of the ordinal fragment used by `library/apc/APCHeader.v`.

The Coq ordinal library defines `Ord.t` as a W-type-like tree with `Ord.le`
and `Ord.lt`.  Lean rejects the literal constructor
`forall a, exists b, le ...` as an invalid nested inductive occurrence, so the
constructor stores the witness function and proof directly.  The theorem
`Ord.le_equivalent` exposes the original existential view.
-/

namespace CRIS
namespace Ord

/-- Coq `Ord.t`, specialized to the original APC baseline's small type universe. -/
@[rocq_alias Ord.t]
inductive t : Type 1 where
  | build (A : Type) (os : A → t) : t

@[rocq_alias Ord.proj1]
def proj1 : t → Type
  | t.build A _ => A

@[rocq_alias Ord.proj2]
def proj2 (o : t) : proj1 o → t :=
  match o with
  | t.build _ os => os

@[rocq_alias Ord.le]
inductive le : t → t → Prop where
  | intro {A0 A1 : Type} {os0 : A0 → t} {os1 : A1 → t}
      (f : A0 → A1) (LE : ∀ a0 : A0, le (os0 a0) (os1 (f a0))) :
      le (t.build A0 os0) (t.build A1 os1)

@[rocq_alias Ord.lt]
inductive lt : t → t → Prop where
  | intro (o : t) {A : Type} {os : A → t} (a : A) (LE : le o (os a)) :
      lt o (t.build A os)

instance : LE t := ⟨le⟩
instance : LT t := ⟨lt⟩

@[rocq_alias Ord.le_proj]
theorem le_proj (o0 o1 : t) (a0 : proj1 o0) (LE : le o0 o1) :
    ∃ a1 : proj1 o1, le (proj2 o0 a0) (proj2 o1 a1) := by
  cases LE with
  | intro f LE0 => exact ⟨f a0, LE0 a0⟩

@[rocq_alias Ord.le_proj_rev]
theorem le_proj_rev (o0 o1 : t)
    (LE : ∀ a0 : proj1 o0, ∃ a1 : proj1 o1, le (proj2 o0 a0) (proj2 o1 a1)) :
    le o0 o1 := by
  cases o0 with
  | build A0 os0 =>
      cases o1 with
      | build A1 os1 =>
          exact le.intro (fun a0 => Classical.choose (LE a0))
            (fun a0 => Classical.choose_spec (LE a0))

@[rocq_alias Ord.le_inv]
theorem le_inv {A0 A1 : Type} {os0 : A0 → t} {os1 : A1 → t} (a0 : A0)
    (LE : le (t.build A0 os0) (t.build A1 os1)) :
    ∃ a1 : A1, le (os0 a0) (os1 a1) :=
  le_proj (t.build A0 os0) (t.build A1 os1) a0 LE

@[rocq_alias Ord.le_equivalent]
theorem le_equivalent {A0 A1 : Type} {os0 : A0 → t} {os1 : A1 → t} :
    le (t.build A0 os0) (t.build A1 os1) ↔
      ∀ a0 : A0, ∃ a1 : A1, le (os0 a0) (os1 a1) := by
  constructor
  · intro LE a0
    exact le_inv a0 LE
  · intro LE
    exact le_proj_rev (t.build A0 os0) (t.build A1 os1) LE

@[rocq_alias Ord.lt_proj]
theorem lt_proj (o0 o1 : t) (LT : lt o0 o1) :
    ∃ a : proj1 o1, le o0 (proj2 o1 a) := by
  cases LT with
  | intro a LE => exact ⟨a, LE⟩

@[rocq_alias Ord.lt_proj_rev]
theorem lt_proj_rev (o0 o1 : t)
    (LT : ∃ a : proj1 o1, le o0 (proj2 o1 a)) : lt o0 o1 := by
  cases o1 with
  | build A os =>
      rcases LT with ⟨a, LE⟩
      exact lt.intro o0 a LE

@[rocq_alias Ord.lt_inv]
theorem lt_inv {A1 : Type} {os1 : A1 → t} {o0 : t}
    (LT : lt o0 (t.build A1 os1)) : ∃ a : A1, le o0 (os1 a) :=
  lt_proj o0 (t.build A1 os1) LT

@[rocq_alias Ord.lt_equivalent]
theorem lt_equivalent {A1 : Type} {os1 : A1 → t} {o0 : t} :
    lt o0 (t.build A1 os1) ↔ ∃ a : A1, le o0 (os1 a) := by
  constructor
  · exact lt_inv
  · intro LT
    exact lt_proj_rev o0 (t.build A1 os1) LT

@[rocq_alias Ord.le_refl]
theorem le_refl (o : t) : le o o := by
  induction o with
  | build A os ih =>
      exact le.intro (fun a => a) (fun a => ih a)

@[rocq_alias Ord.le_trans]
theorem le_trans (o1 o0 o2 : t) (LE0 : le o0 o1) (LE1 : le o1 o2) :
    le o0 o2 := by
  induction o2 generalizing o0 o1 with
  | build _ _ ih =>
      cases o0 with
      | build A0 os0 =>
          cases o1 with
          | build _ os1 =>
              cases LE0 with
              | intro f01 h01 =>
                  cases LE1 with
                  | intro f12 h12 =>
                      exact le.intro (fun a0 => f12 (f01 a0))
                        (fun a0 => ih (f12 (f01 a0)) (os1 (f01 a0)) (os0 a0)
                          (h01 a0) (h12 (f01 a0)))

@[rocq_alias Ord.lt_le]
theorem lt_le (o0 o1 : t) (LT : lt o0 o1) : le o0 o1 := by
  induction o1 generalizing o0 with
  | build A os ih =>
      rcases lt_inv LT with ⟨a, LE⟩
      cases o0 with
      | build A0 os0 =>
          exact le.intro (fun _ => a) (fun a0 => by
            rcases le_proj (t.build A0 os0) (os a) a0 LE with ⟨a1, hle⟩
            exact ih a (os0 a0) (lt_proj_rev (os0 a0) (os a) ⟨a1, hle⟩))

@[rocq_alias Ord.le_lt_lt]
theorem le_lt_lt (o1 o0 o2 : t) (LE : le o0 o1) (LT : lt o1 o2) :
    lt o0 o2 := by
  cases LT with
  | intro a h =>
      exact lt.intro o0 a (le_trans o1 o0 _ LE h)

@[rocq_alias Ord.lt_le_lt]
theorem lt_le_lt (o1 o0 o2 : t) (LT : lt o0 o1) (LE : le o1 o2) :
    lt o0 o2 := by
  rcases lt_proj o0 o1 LT with ⟨a1, h01⟩
  rcases le_proj o1 o2 a1 LE with ⟨a2, h12⟩
  exact lt_proj_rev o0 o2 ⟨a2, le_trans _ _ _ h01 h12⟩

@[rocq_alias Ord.lt_well_founded]
theorem lt_well_founded : _root_.WellFounded lt := by
  refine ⟨fun a => ?_⟩
  suffices ∀ b, le b a → _root_.Acc lt b by
    exact this a (le_refl a)
  induction a with
  | build A os ih =>
      intro b hb
      refine _root_.Acc.intro b ?_
      intro y hy
      rcases lt_proj y b hy with ⟨bb, hyb⟩
      rcases le_proj b (t.build A os) bb hb with ⟨aa, hba⟩
      exact ih aa y (le_trans _ _ _ hyb hba)

end Ord
end CRIS
