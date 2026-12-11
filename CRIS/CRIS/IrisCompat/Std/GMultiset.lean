module

public import CRIS.IrisCompat.Std.GMap
public import Iris.Std.GenMultiSets
meta import Iris.Std.RocqPorting

/-! Countable finite multisets, represented as maps to multiplicities.

This module provides a minimal compatibility shim for stdpp's `gmultiset.v`. -/

@[expose] public section

namespace Iris.Std

/-- A `GMultiset` is implemented as a `GMap` whose stored natural `n`
represents the strictly positive multiplicity `n + 1`.  This is the
zero-based encoding of stdpp's `gmap A positive` representation and therefore
retains its canonicality: an absent key has multiplicity zero, while every
present key has positive multiplicity. -/
def GMultiset (A : Type u) [Ord A] [Std.TransOrd A] [Std.LawfulEqOrd A] :=
  GMap A Nat

abbrev gmultiset := GMultiset

namespace GMultiset

variable {A : Type u} [Ord A] [Std.TransOrd A] [Std.LawfulEqOrd A]

/-- The empty multiset. -/
def empty : GMultiset A := (∅ : GMap A Nat)

instance : EmptyCollection (GMultiset A) := ⟨empty⟩

/-- The multiplicity of an element in a multiset. -/
def multiplicity (x : A) (X : GMultiset A) : Nat :=
  match get? (X : GMap A Nat) x with
  | none => 0
  | some n => n + 1

/-- Singleton multiset. -/
def singleton (x : A) : GMultiset A :=
  (PartialMap.singleton x 0 : GMap A Nat)

instance : Singleton A (GMultiset A) where
  singleton := singleton

/-- Membership: `x ∈ X` iff `0 < multiplicity x X`. -/
instance : Membership A (GMultiset A) where
  mem X x := 0 < multiplicity x X

/-- `gmultiset.v: gmultiset_elements`.  Expand the canonical positive
multiplicity stored at each map entry. -/
@[rocq_alias cris.gmultiset_elements]
def elements (X : GMultiset A) : List A :=
  (FiniteMap.toList (X : GMap A Nat)).flatMap fun xn =>
    List.replicate (xn.2 + 1) xn.1

/-- A non-empty canonical multiset has a non-empty elements list. -/
theorem elements_ne_nil (X : GMultiset A) (Hne : X ≠ ∅) : elements X ≠ [] := by
  cases hX : FiniteMap.toList (X : GMap A Nat) with
  | nil =>
      exfalso
      apply Hne
      apply ExtensionalPartialMap.equiv_iff_eq.mp
      intro x
      change PartialMap.get? (X : GMap A Nat) x = none
      cases hx : PartialMap.get? (X : GMap A Nat) x with
      | none => rfl
      | some n =>
          exfalso
          have hmem : (x, n) ∈ FiniteMap.toList (X : GMap A Nat) :=
            LawfulFiniteMap.toList_get.mpr hx
          rw [hX] at hmem
          simp at hmem
  | cons xn Xs =>
      rcases xn with ⟨x, n⟩
      simp [elements, hX, List.replicate_succ]

/-- `gmultiset.v: gmultiset_elem_of_elements`. -/
@[rocq_alias cris.gmultiset_elem_of_elements]
theorem gmultiset_elem_of_elements {x : A} {X : GMultiset A} :
    x ∈ elements X ↔ x ∈ X := by
  constructor
  · intro hmem
    rcases List.mem_flatMap.mp hmem with ⟨xn, hxn, hx⟩
    rcases xn with ⟨y, n⟩
    have hget : PartialMap.get? (X : GMap A Nat) y = some n :=
      LawfulFiniteMap.toList_get.mp hxn
    have hxy : x = y := by simpa using hx
    subst y
    show 0 < multiplicity x X
    simp [multiplicity, hget]
  · intro hmem
    show x ∈ (FiniteMap.toList (X : GMap A Nat)).flatMap
      (fun xn => List.replicate (xn.2 + 1) xn.1)
    cases hget : PartialMap.get? (X : GMap A Nat) x with
    | none =>
        exfalso
        have hpos : 0 < multiplicity x X := hmem
        simp [multiplicity, hget] at hpos
    | some n =>
        apply List.mem_flatMap.mpr
        exact ⟨(x, n), LawfulFiniteMap.toList_get.mpr hget, by simp⟩

/-! ## stdpp `gmultiset.v: multiplicity_*` lemmas

These are direct ports of the basic multiplicity lemmas in `gmultiset.v`. -/

/-- `gmultiset.v: multiplicity_empty`. -/
theorem multiplicity_empty {x : A} : multiplicity x (empty : GMultiset A) = 0 := by
  show (match get? (∅ : GMap A Nat) x with | none => 0 | some n => n + 1) = 0
  rfl

/-- `gmultiset.v: multiplicity_empty` for `∅`. -/
theorem multiplicity_empty' {x : A} : multiplicity x (∅ : GMultiset A) = 0 :=
  multiplicity_empty

/-- `gmultiset.v: multiplicity_singleton`. -/
theorem multiplicity_singleton {x : A} : multiplicity x (singleton x) = 1 := by
  show (match get? (PartialMap.singleton x 0 : GMap A Nat) x with
    | none => 0 | some n => n + 1) = 1
  rw [LawfulPartialMap.get?_singleton_eq (rfl : x = x)]

/-- `gmultiset.v: multiplicity_singleton_ne`. -/
theorem multiplicity_singleton_ne {x y : A} (h : x ≠ y) :
    multiplicity x (singleton y) = 0 := by
  show (match get? (PartialMap.singleton y 0 : GMap A Nat) x with
    | none => 0 | some n => n + 1) = 0
  rw [LawfulPartialMap.get?_singleton_ne (Ne.symm h)]

/-- `gmultiset.v: multiplicity_singleton'`. -/
theorem multiplicity_singleton' [DecidableEq A] (x y : A) :
    multiplicity x (singleton y) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h; rw [multiplicity_singleton]; simp
  · rw [multiplicity_singleton_ne h]; simp [h]

/-! ## Element-of (membership) lemmas -/

/-- `gmultiset.v: elem_of_multiplicity`. -/
theorem elem_of_multiplicity {x : A} {X : GMultiset A} :
    x ∈ X ↔ 0 < multiplicity x X :=
  Iff.rfl

/-- `gmultiset.v: gmultiset_elem_of_empty`. -/
theorem gmultiset_elem_of_empty {x : A} : ¬ x ∈ (∅ : GMultiset A) := by
  rw [elem_of_multiplicity, multiplicity_empty']; decide

/-- `gmultiset.v: gmultiset_not_elem_of_empty`. -/
theorem gmultiset_not_elem_of_empty {x : A} : x ∉ (∅ : GMultiset A) :=
  gmultiset_elem_of_empty

/-- `gmultiset.v: gmultiset_elem_of_singleton`. -/
theorem gmultiset_elem_of_singleton {x y : A} :
    x ∈ (singleton y : GMultiset A) ↔ x = y := by
  by_cases h : x = y
  · subst h
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    show 0 < multiplicity x (singleton x)
    rw [multiplicity_singleton]; decide
  · refine ⟨fun hin => ?_, fun heq => absurd heq h⟩
    exact absurd hin (by
      show ¬ (0 < multiplicity x (singleton y))
      rw [multiplicity_singleton_ne h]; decide)

/-- `gmultiset.v: gmultiset_non_empty_singleton`. -/
theorem gmultiset_non_empty_singleton (x : A) :
    (singleton x : GMultiset A) ≠ (empty : GMultiset A) := by
  intro h
  have h1 : multiplicity x (singleton x) = multiplicity x (empty : GMultiset A) := by
    rw [h]
  rw [multiplicity_singleton, multiplicity_empty] at h1
  cases h1

/-! ## Disjoint union (sum), union

The Coq `gmultiset.v` defines several operations on multisets.  We provide
basic implementations and the multiplicity laws for them.

* `X + Y` (disjoint union, a.k.a. Coq's `X ⊎ Y`) -- pointwise sum
* `X ∪ Y` -- pointwise max

-/

/-- `gmultiset.v: gmultiset_disj_union`: pointwise sum (multiset addition). -/
def disj_union (X Y : GMultiset A) : GMultiset A :=
  (PartialMap.merge (fun _ a b => a + b + 1) (X : GMap A Nat) (Y : GMap A Nat) :
    GMap A Nat)

instance : Add (GMultiset A) where
  add := disj_union

/-- `gmultiset.v: gmultiset_union`: pointwise max. -/
def union (X Y : GMultiset A) : GMultiset A :=
  (PartialMap.merge (fun _ a b => Nat.max a b)
    (X : GMap A Nat) (Y : GMap A Nat) : GMap A Nat)

instance : Union (GMultiset A) where
  union := union

/-! ## Multiplicity lemmas for the operations -/

/-- `gmultiset.v: multiplicity_disj_union`. -/
theorem multiplicity_disj_union (X Y : GMultiset A) (x : A) :
    multiplicity x (X + Y) = multiplicity x X + multiplicity x Y := by
  show (match get? (PartialMap.merge (fun _ a b => a + b + 1)
    (X : GMap A Nat) (Y : GMap A Nat)) x with
    | none => 0 | some n => n + 1) = _
  erw [LawfulPartialMap.get?_merge]
  cases h1 : get? (X : GMap A Nat) x <;> cases h2 : get? (Y : GMap A Nat) x <;>
    simp [multiplicity, h1, h2, Option.merge, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm]

/-- `gmultiset.v: multiplicity_union`. -/
theorem multiplicity_union (X Y : GMultiset A) (x : A) :
    multiplicity x (X ∪ Y) = Nat.max (multiplicity x X) (multiplicity x Y) := by
  show (match get? (PartialMap.merge (fun _ a b => Nat.max a b)
    (X : GMap A Nat) (Y : GMap A Nat)) x with
    | none => 0 | some n => n + 1) = _
  erw [LawfulPartialMap.get?_merge]
  cases h1 : get? (X : GMap A Nat) x <;> cases h2 : get? (Y : GMap A Nat) x <;>
    simp [multiplicity, h1, h2, Option.merge, Nat.max] <;> omega

/-! ## More element-of lemmas using the operations -/

/-- `gmultiset.v: gmultiset_elem_of_disj_union`. -/
theorem gmultiset_elem_of_disj_union {X Y : GMultiset A} {x : A} :
    x ∈ X + Y ↔ x ∈ X ∨ x ∈ Y := by
  rw [elem_of_multiplicity, elem_of_multiplicity, elem_of_multiplicity,
      multiplicity_disj_union]
  omega

/-- `gmultiset.v: gmultiset_elem_of_union`. -/
theorem gmultiset_elem_of_union {X Y : GMultiset A} {x : A} :
    x ∈ X ∪ Y ↔ x ∈ X ∨ x ∈ Y := by
  rw [elem_of_multiplicity, elem_of_multiplicity, elem_of_multiplicity,
      multiplicity_union]
  rw [show ∀ a b : Nat, 0 < Nat.max a b ↔ 0 < a ∨ 0 < b from
    fun a b => by cases a <;> cases b <;> simp [Nat.max]]

/-! ## Algebraic laws on disjoint union expressed via multiplicity -/

/-- `gmultiset.v: gmultiset_disj_union_left_id` (pointwise). -/
theorem multiplicity_disj_union_empty_l (X : GMultiset A) (x : A) :
    multiplicity x ((empty : GMultiset A) + X) = multiplicity x X := by
  rw [multiplicity_disj_union, multiplicity_empty]
  omega

/-- `gmultiset.v: gmultiset_disj_union_right_id` (pointwise). -/
theorem multiplicity_disj_union_empty_r (X : GMultiset A) (x : A) :
    multiplicity x (X + (empty : GMultiset A)) = multiplicity x X := by
  rw [multiplicity_disj_union, multiplicity_empty]
  omega

/-- `gmultiset.v: gmultiset_disj_union_comm` (pointwise). -/
theorem multiplicity_disj_union_comm (X Y : GMultiset A) (x : A) :
    multiplicity x (X + Y) = multiplicity x (Y + X) := by
  rw [multiplicity_disj_union, multiplicity_disj_union]
  omega

/-- `gmultiset.v: gmultiset_disj_union_assoc` (pointwise). -/
theorem multiplicity_disj_union_assoc (X Y Z : GMultiset A) (x : A) :
    multiplicity x ((X + Y) + Z) = multiplicity x (X + (Y + Z)) := by
  rw [multiplicity_disj_union, multiplicity_disj_union,
      multiplicity_disj_union, multiplicity_disj_union]
  omega

/-! The positive-count representation implements Iris's finite-multiset operations. -/

instance : Inter (GMultiset A) := ⟨fun X Y =>
  (PartialMap.zipWith Nat.min (X : GMap A Nat) (Y : GMap A Nat) : GMap A Nat)⟩

instance : SDiff (GMultiset A) := ⟨fun X Y =>
  (PartialMap.differenceWith (fun _ a b => if b < a then some (a - b - 1) else none)
    (X : GMap A Nat) (Y : GMap A Nat) : GMap A Nat)⟩

instance : FiniteMultiSet (GMultiset A) A where
  multiplicity := multiplicity
  disjUnion := disj_union
  ext := by
    intro X Y heq
    apply ExtensionalPartialMap.equiv_iff_eq.mp
    intro x
    have h := heq x
    change multiplicity x X = multiplicity x Y at h
    cases hx : get? (X : GMap A Nat) x <;> cases hy : get? (Y : GMap A Nat) x <;>
      simp_all [multiplicity]
  multiplicity_empty := multiplicity_empty
  multiplicity_singleton_eq := multiplicity_singleton
  multiplicity_singleton_ne := multiplicity_singleton_ne
  multiplicity_disjUnion := fun {X Y x} => multiplicity_disj_union X Y x
  multiplicity_union := fun {X Y x} => multiplicity_union X Y x
  multiplicity_intersection := by
    intro X Y x
    unfold multiplicity
    erw [LawfulPartialMap.get?_zipWith]
    cases get? (X : GMap A Nat) x <;> cases get? (Y : GMap A Nat) x <;> simp [Nat.min]
  multiplicity_difference := by
    intro X Y x
    unfold multiplicity
    erw [LawfulPartialMap.get?_differenceWith]
    cases get? (X : GMap A Nat) x <;> cases get? (Y : GMap A Nat) x <;>
      simp [Option.elim]
    split <;> simp_all <;> omega
  toList := elements

end GMultiset

end Iris.Std
