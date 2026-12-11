module

public import CRIS.IrisCompat.Std.Orders
public import CRIS.IrisCompat.Std.List

/-! Sorting predicates and stdpp compatibility wrappers. -/

@[expose] public section

namespace Iris.Std

/-- stdpp's `Sorted` predicate (head-relation form): consecutive elements are
related by `R`. -/
def Sorted (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => R x y ∧ Sorted R (y :: xs)

/-- stdpp's `StronglySorted`: every element is `R`-related to all later
elements.  Implemented in terms of Lean's `List.Pairwise`. -/
abbrev StronglySorted (R : α → α → Prop) (l : List α) : Prop :=
  List.Pairwise R l

theorem StronglySorted_nil_iff {R : α → α → Prop} : StronglySorted R [] :=
  List.Pairwise.nil

theorem StronglySorted_cons {R : α → α → Prop} {x : α} {l : List α} :
    StronglySorted R (x :: l) ↔ (∀ y ∈ l, R x y) ∧ StronglySorted R l := by
  constructor
  · intro h
    cases h with
    | cons hx hl => exact ⟨hx, hl⟩
  · rintro ⟨hx, hl⟩
    exact List.Pairwise.cons hx hl

theorem StronglySorted_app {R : α → α → Prop} (l₁ l₂ : List α) :
    StronglySorted R (l₁ ++ l₂) ↔
      (∀ x₁ ∈ l₁, ∀ x₂ ∈ l₂, R x₁ x₂) ∧
      StronglySorted R l₁ ∧ StronglySorted R l₂ := by
  induction l₁ with
  | nil => simp
  | cons x xs IH =>
    simp only [List.cons_append, StronglySorted_cons, List.mem_cons, IH]
    constructor
    · rintro ⟨hx, hxs, hl₁, hl₂⟩
      refine ⟨?_, ⟨?_, hl₁⟩, hl₂⟩
      · rintro x₁ (rfl | hx₁) x₂ hx₂
        · exact hx _ (List.mem_append.mpr (Or.inr hx₂))
        · exact hxs x₁ hx₁ x₂ hx₂
      · intro y hy; exact hx _ (List.mem_append.mpr (Or.inl hy))
    · rintro ⟨hcross, ⟨hxs, hl₁⟩, hl₂⟩
      refine ⟨?_, ?_, hl₁, hl₂⟩
      · intro y hy
        rcases List.mem_append.mp hy with h | h
        · exact hxs _ h
        · exact hcross _ (Or.inl rfl) _ h
      · intro x₁ hx₁ x₂ hx₂
        exact hcross _ (Or.inr hx₁) _ hx₂

theorem StronglySorted_app_1_l {R : α → α → Prop} {l₁ l₂ : List α} :
    StronglySorted R (l₁ ++ l₂) → StronglySorted R l₁ := by
  intro h; exact ((StronglySorted_app l₁ l₂).mp h).2.1

theorem StronglySorted_app_1_r {R : α → α → Prop} {l₁ l₂ : List α} :
    StronglySorted R (l₁ ++ l₂) → StronglySorted R l₂ := by
  intro h; exact ((StronglySorted_app l₁ l₂).mp h).2.2

/-- A `Sorted` list (with a transitive `R`) is also `StronglySorted`. -/
theorem Sorted_StronglySorted {R : α → α → Prop} [Transitive R] :
    ∀ {l : List α}, Sorted R l → StronglySorted R l
  | [], _ => List.Pairwise.nil
  | [_], _ => List.Pairwise.cons (fun _ h => absurd h List.not_mem_nil) List.Pairwise.nil
  | x :: y :: xs, ⟨hxy, hrest⟩ => by
    have ih := Sorted_StronglySorted (l := y :: xs) hrest
    refine List.Pairwise.cons ?_ ih
    intro a ha
    cases ih with
    | cons hy _ =>
      rcases List.mem_cons.mp ha with heq | hain
      · exact heq ▸ hxy
      · exact trans hxy (hy a hain)

/-- stdpp's `merge_sort`, implemented via Lean's efficient `List.mergeSort`. -/
def merge_sort {α : Type u} (R : α → α → Prop) [DecidableRel R] (l : List α) : List α :=
  l.mergeSort (fun x y => decide (R x y))

theorem merge_sort_Permutation {α : Type u} (R : α → α → Prop) [DecidableRel R]
    (l : List α) : (merge_sort R l).Perm l :=
  List.mergeSort_perm l _

end Iris.Std
