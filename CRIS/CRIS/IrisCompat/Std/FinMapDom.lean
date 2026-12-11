module

public import CRIS.IrisCompat.Std.FinMaps

/-! ## Domain lemmas for finite maps

This module provides stdpp-named theorems for the domain of finite maps.
The domain `dom : M V → (K → Prop)` is implemented as a characteristic predicate.

Set equality and operations are expressed via predicate-level extensionality
(via `funext` + `propext`). -/

@[expose] public section

namespace Iris.Std

open scoped PartialMap
open LawfulPartialMap

instance instMembershipPred {α : Type u} : Membership α (α → Prop) where
  mem s x := s x

namespace FinMapDom

/-- The domain of a partial map as a predicate `K → Prop`. -/
def dom [PartialMap M K] (m : M V) : K → Prop :=
  PartialMap.dom m

end FinMapDom

open FinMapDom

/-- `elem_of_dom`: characterization of membership in `dom`. -/
theorem elem_of_dom [PartialMap M K] {m : M V} {i : K} :
    i ∈ dom m ↔ (get? m i).isSome :=
  Iff.rfl

/-- `elem_of_dom_2`: a key with a value is in the domain. -/
theorem elem_of_dom_2 [PartialMap M K] {m : M V} {i : K} {x : V} :
    get? m i = some x → i ∈ dom m := by
  intro h
  show (get? m i).isSome
  simp [h]

/-- `not_elem_of_dom`: a key is absent from the domain iff it has no value. -/
theorem not_elem_of_dom [PartialMap M K] {m : M V} {i : K} :
    i ∉ dom m ↔ get? m i = none := by
  show ¬(get? m i).isSome ↔ get? m i = none
  exact Option.not_isSome_iff_eq_none

/-- `not_elem_of_dom_1`: forward direction of `not_elem_of_dom`. -/
theorem not_elem_of_dom_1 [PartialMap M K] {m : M V} {i : K} :
    i ∉ dom m → get? m i = none :=
  not_elem_of_dom.mp

/-- `not_elem_of_dom_2`: backward direction of `not_elem_of_dom`. -/
theorem not_elem_of_dom_2 [PartialMap M K] {m : M V} {i : K} :
    get? m i = none → i ∉ dom m :=
  not_elem_of_dom.mpr

/-- `subseteq_dom`: submap implies domain inclusion. -/
theorem subseteq_dom [PartialMap M K] {m₁ m₂ : M V} (h : m₁ ⊆ m₂) :
    ∀ i, i ∈ dom m₁ → i ∈ dom m₂ := by
  intro i hi
  show (get? m₂ i).isSome
  have h1 : (get? m₁ i).isSome := hi
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h1
  simp [h i v hv]

/-- `dom_empty`: the domain of the empty map is empty. -/
theorem dom_empty [LawfulPartialMap M K] :
    dom (∅ : M V) = fun _ => False := by
  funext k
  apply propext
  show (get? (∅ : M V) k).isSome ↔ False
  rw [lookup_empty]
  simp

/-- `dom_empty_iff`: the domain is empty iff the map is empty (pointwise). -/
theorem dom_empty_iff [LawfulPartialMap M K] (m : M V) :
    dom m = (fun _ => False) ↔ m ≡ₘ (∅ : M V) := by
  constructor
  · intro h k
    rw [lookup_empty]
    have hd : ¬ (get? m k).isSome := fun hs => by
      have heq : dom m k = False := by rw [h]
      exact heq ▸ (hs : dom m k)
    exact Option.not_isSome_iff_eq_none.mp hd
  · intro h
    funext k
    apply propext
    show (get? m k).isSome ↔ False
    rw [h k, lookup_empty]
    simp

/-- `dom_singleton`: the domain of a singleton is a singleton predicate. -/
theorem dom_singleton [LawfulPartialMap M K] {i : K} {x : V} :
    dom (PartialMap.singleton i x : M V) = (fun k => i = k) := by
  funext k
  apply propext
  show (get? (PartialMap.singleton i x : M V) k).isSome ↔ i = k
  by_cases h : i = k
  · rw [get?_singleton_eq h]; simp [h]
  · rw [get?_singleton_ne h]; simp [h]

/-- `dom_insert`: the domain of an insert is the union with a singleton. -/
theorem dom_insert [LawfulPartialMap M K] {m : M V} {i : K} {x : V} :
    dom (insert m i x) = (fun k => i = k ∨ k ∈ dom m) := by
  funext k
  apply propext
  show (get? (insert m i x) k).isSome ↔ i = k ∨ (get? m k).isSome
  by_cases h : i = k
  · rw [get?_insert_eq h]; simp [h]
  · rw [get?_insert_ne h]; simp [h]

/-- `dom_insert_subseteq`: dom is monotone under insert. -/
theorem dom_insert_subseteq [LawfulPartialMap M K] {m : M V} {i : K} {x : V} :
    ∀ k, k ∈ dom m → k ∈ dom (insert m i x) := by
  intro k hk
  show (get? (insert m i x) k).isSome
  by_cases h : i = k
  · rw [get?_insert_eq h]; simp
  · rw [get?_insert_ne h]; exact hk

/-- `dom_insert_lookup`: insert preserves dom when the key is already present. -/
theorem dom_insert_lookup [LawfulPartialMap M K] {m : M V} {i : K} {x : V}
    (h : (get? m i).isSome) : dom (insert m i x) = dom m := by
  funext k
  apply propext
  show (get? (insert m i x) k).isSome ↔ (get? m k).isSome
  by_cases hik : i = k
  · subst hik; rw [get?_insert_eq rfl]; simp [h]
  · rw [get?_insert_ne hik]

/-- `dom_delete`: the domain of a delete is the dom with the deleted key removed. -/
theorem dom_delete [LawfulPartialMap M K] {m : M V} {i : K} :
    dom (delete m i) = (fun k => k ∈ dom m ∧ i ≠ k) := by
  funext k
  apply propext
  show (get? (delete m i) k).isSome ↔ (get? m k).isSome ∧ i ≠ k
  by_cases h : i = k
  · rw [get?_delete_eq h]; simp [h]
  · rw [get?_delete_ne h]; simp [h]

/-- `delete_insert_dom`: deleting a freshly inserted key recovers the original. -/
theorem delete_insert_dom [LawfulPartialMap M K] {m : M V} {i : K} {x : V}
    (h : i ∉ FinMapDom.dom m) : delete (insert m i x) i ≡ₘ m := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.delete_insert_cancel (not_elem_of_dom.mp h)

/-- `map_disjoint_dom`: disjointness corresponds to domain disjointness. -/
theorem map_disjoint_dom [PartialMap M K] {m₁ m₂ : M V} :
    PartialMap.disjoint m₁ m₂ ↔ ∀ k, k ∈ FinMapDom.dom m₁ → k ∉ FinMapDom.dom m₂ := by
  constructor
  · intro hdisj k hk1 hk2
    exact hdisj k ⟨hk1, hk2⟩
  · intro h k ⟨hs1, hs2⟩
    exact h k hs1 hs2

/-- `map_disjoint_dom_1`: forward direction of `map_disjoint_dom`. -/
theorem map_disjoint_dom_1 [PartialMap M K] {m₁ m₂ : M V} :
    PartialMap.disjoint m₁ m₂ → ∀ k, k ∈ FinMapDom.dom m₁ → k ∉ FinMapDom.dom m₂ :=
  map_disjoint_dom.mp

/-- `map_disjoint_dom_2`: backward direction of `map_disjoint_dom`. -/
theorem map_disjoint_dom_2 [PartialMap M K] {m₁ m₂ : M V}
    (h : ∀ k, k ∈ FinMapDom.dom m₁ → k ∉ FinMapDom.dom m₂) :
    PartialMap.disjoint m₁ m₂ :=
  map_disjoint_dom.mpr h

/-- `dom_union`: dom of a union is the union of doms. -/
theorem dom_union [LawfulPartialMap M K] {m₁ m₂ : M V} :
    FinMapDom.dom (PartialMap.union m₁ m₂) =
      (fun k => k ∈ FinMapDom.dom m₁ ∨ k ∈ FinMapDom.dom m₂) := by
  funext k
  apply propext
  show (get? (PartialMap.union m₁ m₂) k).isSome ↔
    (get? m₁ k).isSome ∨ (get? m₂ k).isSome
  rw [lookup_union]
  cases h1 : get? m₁ k <;> cases h2 : get? m₂ k <;> simp [Option.orElse]

/-- `dom_fmap`: dom is preserved by fmap. -/
theorem dom_fmap [LawfulPartialMap M K] {f : V → V'} {m : M V} :
    FinMapDom.dom (PartialMap.map f m) = FinMapDom.dom m := by
  funext k
  apply propext
  show (get? (PartialMap.map f m) k).isSome ↔ (get? m k).isSome
  rw [LawfulPartialMap.get?_map]
  cases get? m k <;> simp

end Iris.Std
