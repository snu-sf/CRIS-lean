module

public import Iris.Std.GenSets

/-! ## stdpp `sets.v` compatibility wrapper.

Most basic set lemmas are already provided by `Iris.Std.GenSets` under the
`LawfulSet` interface. This file re-exports them and adds stdpp-named
aliases so that ports of stdpp/Iris developments can refer to lemmas by
their original names (e.g. `intersection_assoc` rather than `inter_assoc`,
`subseteq_refl` rather than `subset_refl`).

The setoid relation `≡` of stdpp is interpreted as Leibniz equality `=`,
so all `_proper`/`Proper`/`NonExpansive`/`Equiv` lemmas are dropped.
-/

@[expose] public section

namespace Iris.Std

export LawfulSet (ofList setForall setExists setFinite setInfinite)

namespace LawfulSet

section StdppAliases

variable {S : Type _} {A : Type _} [LawfulSet S A]

/-! ### stdpp-named aliases for membership / extensionality -/

/-- stdpp: `elem_of_empty`. -/
theorem elem_of_empty {x : A} : x ∉ (∅ : S) := mem_empty

/-- stdpp: `not_elem_of_empty`. -/
theorem not_elem_of_empty {x : A} : x ∉ (∅ : S) := mem_empty

/-- stdpp: `elem_of_singleton`. -/
theorem elem_of_singleton {x y : A} : x ∈ ({y} : S) ↔ x = y := mem_singleton

/-- stdpp: `not_elem_of_singleton`. -/
theorem not_elem_of_singleton {x y : A} : x ∉ ({y} : S) ↔ x ≠ y := by
  rw [mem_singleton]

/-- stdpp: `elem_of_union`. -/
theorem elem_of_union {x : A} {X Y : S} : x ∈ (X ∪ Y) ↔ x ∈ X ∨ x ∈ Y :=
  mem_union

/-- stdpp: `elem_of_intersection`. -/
theorem elem_of_intersection {x : A} {X Y : S} : x ∈ (X ∩ Y) ↔ x ∈ X ∧ x ∈ Y :=
  mem_inter

/-- stdpp: `elem_of_difference`. -/
theorem elem_of_difference {x : A} {X Y : S} : x ∈ (X \ Y) ↔ x ∈ X ∧ x ∉ Y :=
  mem_diff

/-- stdpp: `elem_of_union_l`. -/
theorem elem_of_union_l {x : A} {X Y : S} : x ∈ X → x ∈ X ∪ Y :=
  fun h => mem_union.mpr (.inl h)

/-- stdpp: `elem_of_union_r`. -/
theorem elem_of_union_r {x : A} {X Y : S} : x ∈ Y → x ∈ X ∪ Y :=
  fun h => mem_union.mpr (.inr h)

/-- stdpp: `not_elem_of_union`. -/
theorem not_elem_of_union {x : A} {X Y : S} : x ∉ X ∪ Y ↔ x ∉ X ∧ x ∉ Y := by
  rw [mem_union]; exact not_or

/-- stdpp: `set_eq` — extensionality. -/
theorem set_eq {X Y : S} : X = Y ↔ ∀ x, x ∈ X ↔ x ∈ Y := by
  exact ⟨fun h x => by subst h; exact Iff.rfl, fun h => by ext x; exact h x⟩

/-- stdpp: `set_equiv`. In the no-setoid port `≡` is `=`. -/
theorem set_equiv {X Y : S} : X = Y ↔ ∀ x, x ∈ X ↔ x ∈ Y := set_eq

/-- stdpp: `elem_of_subseteq`. -/
theorem elem_of_subseteq {X Y : S} : X ⊆ Y ↔ ∀ x, x ∈ X → x ∈ Y := Iff.rfl

/-- stdpp: `set_equiv_subseteq`. -/
theorem set_equiv_subseteq {X Y : S} : X = Y ↔ X ⊆ Y ∧ Y ⊆ X := by
  refine ⟨fun h => by subst h; exact ⟨subset_refl, subset_refl⟩, fun ⟨h1, h2⟩ => ?_⟩
  exact eq_subset h1 h2

/-! ### stdpp-named aliases for subset relation -/

/-- stdpp: `subseteq_refl`. -/
theorem subseteq_refl {X : S} : X ⊆ X := subset_refl

/-- stdpp: `subseteq_trans`. -/
theorem subseteq_trans {X Y Z : S} : X ⊆ Y → Y ⊆ Z → X ⊆ Z := subset_trans

/-- stdpp: `union_subseteq_l`. -/
theorem union_subseteq_l {X Y : S} : X ⊆ X ∪ Y := union_subset_left

/-- stdpp: `union_subseteq_r`. -/
theorem union_subseteq_r {X Y : S} : Y ⊆ X ∪ Y := union_subset_right

/-- stdpp: `subseteq_union`. -/
theorem subseteq_union {X Y : S} : X ⊆ Y ↔ X ∪ Y = Y := by
  refine ⟨fun h => union_subset_absorption h, fun h x hx => ?_⟩
  rw [← h, mem_union]; left; exact hx

/-- stdpp: `subseteq_union_1`. -/
theorem subseteq_union_1 {X Y : S} (h : X ⊆ Y) : X ∪ Y = Y :=
  subseteq_union.mp h

/-- stdpp: `subseteq_union_2`. -/
theorem subseteq_union_2 {X Y : S} (h : X ∪ Y = Y) : X ⊆ Y :=
  subseteq_union.mpr h

/-- stdpp: `union_least`. -/
theorem union_least {X Y Z : S} : X ⊆ Z → Y ⊆ Z → X ∪ Y ⊆ Z := by
  intro h1 h2 x hx
  rw [mem_union] at hx
  exact hx.elim (h1 _) (h2 _)

/-- stdpp: `union_subseteq` — split union on left. -/
theorem union_subseteq {X Y Z : S} : X ∪ Y ⊆ Z ↔ X ⊆ Z ∧ Y ⊆ Z := by
  refine ⟨fun h => ⟨subseteq_trans union_subseteq_l h, subseteq_trans union_subseteq_r h⟩,
          fun ⟨h1, h2⟩ => union_least h1 h2⟩

/-- stdpp: `union_subseteq_l'` (sets.v:359). For goals like `X ⊆ X' ∪ Y`,
backtrack onto the left side. -/
theorem union_subseteq_l' {X X' Y : S} (h : X ⊆ X') : X ⊆ X' ∪ Y :=
  subseteq_trans h union_subseteq_l

/-- stdpp: `union_subseteq_r'` (sets.v:363). For goals like `Y ⊆ X ∪ Y'`,
backtrack onto the right side. -/
theorem union_subseteq_r' {X Y Y' : S} (h : Y ⊆ Y') : Y ⊆ X ∪ Y' :=
  subseteq_trans h union_subseteq_r

/-- stdpp: `empty_subseteq` (sets.v:414). -/
theorem empty_subseteq {X : S} : (∅ : S) ⊆ X := empty_subset

/-! ### stdpp-named aliases for disjointness -/

/-- stdpp: `disjoint_empty_l` (sets.v:456). -/
theorem disjoint_empty_l {Y : S} : (∅ : S) ## Y := disjoint_empty_left

/-- stdpp: `disjoint_empty_r` (sets.v:458). -/
theorem disjoint_empty_r {X : S} : X ## (∅ : S) := disjoint_empty_right

/-- stdpp: `disjoint_union_l` (sets.v:464). -/
theorem disjoint_union_l {X1 X2 Y : S} : X1 ∪ X2 ## Y ↔ X1 ## Y ∧ X2 ## Y :=
  disjoint_union_left

/-- stdpp: `disjoint_union_r` (sets.v:466). -/
theorem disjoint_union_r {X Y1 Y2 : S} : X ## Y1 ∪ Y2 ↔ X ## Y1 ∧ X ## Y2 :=
  disjoint_union_right

/-! ### stdpp-named aliases for difference -/

/-- stdpp: `subseteq_difference_r` (sets.v:703). When the goal has a difference
on the right, this rule splits into a disjointness and a subset. -/
theorem subseteq_difference_r {X Y1 Y2 : S}
    (Hd : X ## Y2) (Hs : X ⊆ Y1) : X ⊆ Y1 \ Y2 := by
  intro x hx
  rw [mem_diff]
  refine ⟨Hs x hx, fun hY2 => ?_⟩
  show False
  have : ¬(x ∈ X ∧ x ∈ Y2) := Hd x
  exact this ⟨hx, hY2⟩

/-- stdpp: `subseteq_difference_l` (sets.v:706). Lossy fallback that drops
the difference on the left. -/
theorem subseteq_difference_l {X1 X2 Y : S} (h : X1 ⊆ Y) : X1 \ X2 ⊆ Y := by
  intro x hx
  rw [mem_diff] at hx
  exact h x hx.1

/-- stdpp: `disjoint_difference_l1` (sets.v:712). The "smart" difference rule:
`X1 \ X2 ## Y` follows from `Y ⊆ X2`. -/
theorem disjoint_difference_l1 {X1 X2 Y : S} (h : Y ⊆ X2) : X1 \ X2 ## Y := by
  intro x ⟨hx1, hx2⟩
  rw [mem_diff] at hx1
  exact hx1.2 (h x hx2)

/-- stdpp: `disjoint_difference_l2` (sets.v:714). Lossy fallback: drop the
difference and keep the disjointness on the underlying set. -/
theorem disjoint_difference_l2 {X1 X2 Y : S} (h : X1 ## Y) : X1 \ X2 ## Y := by
  intro x ⟨hx1, hx2⟩
  rw [mem_diff] at hx1
  exact h x ⟨hx1.1, hx2⟩

/-- stdpp: `disjoint_difference_r1` (sets.v:716). Mirror of `_l1`. -/
theorem disjoint_difference_r1 {X Y1 Y2 : S} (h : X ⊆ Y2) : X ## Y1 \ Y2 :=
  disjoint_comm.mp (disjoint_difference_l1 h)

/-- stdpp: `disjoint_difference_r2` (sets.v:718). Mirror of `_l2`. -/
theorem disjoint_difference_r2 {X Y1 Y2 : S} (h : X ## Y1) : X ## Y1 \ Y2 :=
  disjoint_comm.mp (disjoint_difference_l2 (disjoint_comm.mp h))

/-! ### stdpp-named aliases for union/intersection laws -/

/-- stdpp: `intersection_comm`. -/
theorem intersection_comm {X Y : S} : X ∩ Y = Y ∩ X := inter_comm

/-- stdpp: `intersection_assoc`. -/
theorem intersection_assoc {X Y Z : S} : X ∩ (Y ∩ Z) = X ∩ Y ∩ Z := inter_assoc

/-- stdpp: `intersection_idemp`. -/
theorem intersection_idemp {X : S} : X ∩ X = X := inter_idem

/-- stdpp: `union_idemp`. -/
theorem union_idemp {X : S} : X ∪ X = X := union_idem

/-- stdpp: `union_empty`. -/
theorem union_empty {X : S} : X ∪ ∅ = X := union_empty_right

/-- stdpp: `empty_union`. -/
theorem empty_union {X : S} : ∅ ∪ X = X := union_empty_left

/-! ### stdpp Forall / Exists aliases -/

/-- stdpp: `set_Forall` predicate. -/
abbrev set_Forall : (A → Prop) → S → Prop := setForall

/-- stdpp: `set_Exists` predicate. -/
abbrev set_Exists : (A → Prop) → S → Prop := setExists

/-! ### stdpp finiteness predicate aliases -/

/-- stdpp: `set_finite`. -/
abbrev set_finite : S → Prop := setFinite

/-- stdpp: `set_infinite`. -/
abbrev set_infinite : S → Prop := setInfinite

end StdppAliases

end LawfulSet

end Iris.Std
