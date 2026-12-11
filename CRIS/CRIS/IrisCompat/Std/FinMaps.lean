module

public import CRIS.IrisCompat.Std.PartialMap
public import CRIS.IrisCompat.Std.HeapInstances
public import CRIS.IrisCompat.Std.Option

/-! stdpp `fin_maps.v` compatibility over `PartialMap`.

This module provides stdpp-named theorems for finite maps. Following the porting
strategy, the setoid relation `≡` from Coq's stdpp is replaced by the pointwise
equivalence `≡ₘ` (or Leibniz equality `=` for `ExtensionalPartialMap`s).

Most theorems are stated with `≡ₘ` which is pointwise equivalence on `get?`.
For maps that are extensional (like `α → Option β`), `≡ₘ` reduces to `=`. -/

@[expose] public section

namespace Iris.Std

open PartialMap LawfulPartialMap

namespace FinMap

abbrev lookup [PartialMap M K] (m : M V) (k : K) : Option V := get? m k

def list_to_map [PartialMap M K] (xs : List (K × V)) : M V :=
  PartialMap.ofList xs

def map_to_list [FiniteMap M K] (m : M V) : List (K × V) :=
  toList m

def map_Forall [PartialMap M K] (P : K → V → Prop) (m : M V) : Prop :=
  PartialMap.all P m

def map_Exists [PartialMap M K] (P : K → V → Prop) (m : M V) : Prop :=
  ∃ k v, get? m k = some v ∧ P k v

def map_relation [PartialMap M K] (R : K → V → W → Prop) (m₁ : M V) (m₂ : M W) : Prop :=
  ∀ k, Iris.Std.option_relation (R k) (fun _ => False) (fun _ => False) (get? m₁ k) (get? m₂ k)

def map_Forall2 [PartialMap M K] (R : K → V → W → Prop) (m₁ : M V) (m₂ : M W) : Prop :=
  map_relation R m₁ m₂

def map_disjoint [PartialMap M K] (m₁ m₂ : M V) : Prop :=
  PartialMap.disjoint m₁ m₂

def map_zip_with [PartialMap M K] (f : V → W → X) (m₁ : M V) (m₂ : M W) : M X :=
  PartialMap.zipWith f m₁ m₂

def map_seq [FiniteMap M Nat] (start : Nat) (xs : List V) : M V :=
  FiniteMap.map_seq start xs

end FinMap

/-! ## Core lookup lemmas (stdpp-named) -/

/-- `lookup_empty`: lookup in the empty map yields `none`. -/
theorem lookup_empty [LawfulPartialMap M K] {i : K} :
    get? (∅ : M V) i = none :=
  LawfulPartialMap.get?_empty i

/-- `lookup_empty_is_Some`: there is no key with a value in the empty map. -/
theorem lookup_empty_is_Some [LawfulPartialMap M K] {i : K} :
    ¬ (get? (∅ : M V) i).isSome := by
  rw [lookup_empty]; simp

/-- `lookup_empty_Some`: the empty map has no entry equal to `some x`. -/
theorem lookup_empty_Some [LawfulPartialMap M K] {i : K} {x : V} :
    ¬ get? (∅ : M V) i = some x := by
  rw [lookup_empty]; simp

/-- `lookup_insert`: insert sets the value at the inserted key. -/
theorem lookup_insert [LawfulPartialMap M K] {m : M V} {i : K} {x : V} :
    get? (insert m i x) i = some x :=
  get?_insert_eq rfl

/-- `lookup_insert_ne`: insert preserves the value at other keys. -/
theorem lookup_insert_ne [LawfulPartialMap M K] {m : M V} {i j : K} {x : V} (h : i ≠ j) :
    get? (insert m i x) j = get? m j :=
  get?_insert_ne h

/-- `lookup_insert_rev`: a value retrieved at the inserted key is the inserted value. -/
theorem lookup_insert_rev [LawfulPartialMap M K] {m : M V} {i : K} {x y : V} :
    get? (insert m i x) i = some y → x = y :=
  get?_insert_rev

/-- `lookup_insert_Some`: characterization of when insert lookup yields `some y`. -/
theorem lookup_insert_Some [LawfulPartialMap M K] [DecidableEq K] {m : M V} {i j : K} {x y : V} :
    get? (insert m i x) j = some y ↔ (i = j ∧ x = y) ∨ (i ≠ j ∧ get? m j = some y) :=
  get?_insert_some_iff

/-- `lookup_insert_None`: characterization of when insert lookup yields `none`. -/
theorem lookup_insert_None [LawfulPartialMap M K] [DecidableEq K] {m : M V} {i j : K} {x : V} :
    get? (insert m i x) j = none ↔ get? m j = none ∧ i ≠ j :=
  get?_insert_none_iff

/-- `lookup_insert_is_Some`: characterization of when insert lookup is some. -/
theorem lookup_insert_is_Some [LawfulPartialMap M K] [DecidableEq K] {m : M V} {i j : K} {x : V} :
    (get? (insert m i x) j).isSome ↔ i = j ∨ (i ≠ j ∧ (get? m j).isSome) :=
  get?_insert_isSome

/-- `lookup_delete`: delete removes the value at the deleted key. -/
theorem lookup_delete [LawfulPartialMap M K] {m : M V} {i : K} :
    get? (delete m i) i = none :=
  get?_delete_eq rfl

/-- `lookup_delete_ne`: delete preserves the value at other keys. -/
theorem lookup_delete_ne [LawfulPartialMap M K] {m : M V} {i j : K} (h : i ≠ j) :
    get? (delete m i) j = get? m j :=
  get?_delete_ne h

/-- `lookup_delete_Some`: characterization of when delete lookup yields `some`. -/
theorem lookup_delete_Some [LawfulPartialMap M K] [DecidableEq K] {m : M V} {i j : K} {y : V} :
    get? (delete m i) j = some y ↔ i ≠ j ∧ get? m j = some y :=
  get?_delete_some_iff

/-- `lookup_delete_None`: characterization of when delete lookup yields `none`. -/
theorem lookup_delete_None [LawfulPartialMap M K] [DecidableEq K] {m : M V} {i j : K} :
    get? (delete m i) j = none ↔ i = j ∨ get? m j = none :=
  get?_delete_none_iff

/-- `lookup_delete_is_Some`: characterization of when delete lookup is some. -/
theorem lookup_delete_is_Some [LawfulPartialMap M K] [DecidableEq K] {m : M V} {i j : K} :
    (get? (delete m i) j).isSome ↔ i ≠ j ∧ (get? m j).isSome :=
  get?_delete_isSome

/-- `lookup_singleton`: singleton lookup at the singleton key. -/
theorem lookup_singleton [LawfulPartialMap M K] {i : K} {x : V} :
    get? (PartialMap.singleton i x : M V) i = some x :=
  get?_singleton_eq rfl

/-- `lookup_singleton_ne`: singleton lookup at a different key yields `none`. -/
theorem lookup_singleton_ne [LawfulPartialMap M K] {i j : K} {x : V} (h : i ≠ j) :
    get? (PartialMap.singleton i x : M V) j = none :=
  get?_singleton_ne h

/-- `lookup_singleton_Some`: characterization of singleton lookup yielding `some`. -/
theorem lookup_singleton_Some [LawfulPartialMap M K] [DecidableEq K] {i j : K} {x y : V} :
    get? (PartialMap.singleton i x : M V) j = some y ↔ i = j ∧ x = y := by
  by_cases h : i = j
  · rw [get?_singleton_eq h]
    simp [h]
  · rw [get?_singleton_ne h]
    simp [h]

/-- `lookup_singleton_None`: characterization of singleton lookup yielding `none`. -/
theorem lookup_singleton_None [LawfulPartialMap M K] [DecidableEq K] {i j : K} {x : V} :
    get? (PartialMap.singleton i x : M V) j = none ↔ i ≠ j := by
  by_cases h : i = j
  · rw [get?_singleton_eq h]; simp [h]
  · rw [get?_singleton_ne h]; simp [h]

/-! ## Delete and insert interaction lemmas -/

/-- `delete_empty`: deleting from the empty map yields the empty map. -/
theorem delete_empty [LawfulPartialMap M K] {i : K} :
    delete (∅ : M V) i ≡ₘ (∅ : M V) := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.delete_empty

/-- `delete_singleton`: deleting the only key of a singleton yields empty. -/
theorem delete_singleton [LawfulPartialMap M K] {i : K} {x : V} :
    delete (PartialMap.singleton i x : M V) i ≡ₘ (∅ : M V) := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.delete_singleton_eq

/-- `delete_singleton_ne`: deleting a different key from singleton is a no-op. -/
theorem delete_singleton_ne [LawfulPartialMap M K] {i j : K} {x : V} (h : i ≠ j) :
    delete (PartialMap.singleton j x : M V) i ≡ₘ PartialMap.singleton j x := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.delete_singleton_ne h

/-- `delete_notin`: deleting a key not in the map is a no-op. -/
theorem delete_notin [LawfulPartialMap M K] {m : M V} {i : K} (h : get? m i = none) :
    delete m i ≡ₘ m := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.delete_of_get? h

/-- `delete_idemp` / `delete_delete`: deleting twice equals deleting once. -/
theorem delete_idemp [LawfulPartialMap M K] {m : M V} {i : K} :
    delete (delete m i) i ≡ₘ delete m i := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.delete_delete

/-- `delete_commute`: deletes commute with one another. -/
theorem delete_commute [LawfulPartialMap M K] {m : M V} {i j : K} :
    delete (delete m i) j ≡ₘ delete (delete m j) i := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.delete_delete_comm

/-- `delete_insert`: when inserting a fresh entry, deleting recovers the original. -/
theorem delete_insert [LawfulPartialMap M K] {m : M V} {i : K} {x : V}
    (h : get? m i = none) : delete (insert m i x) i ≡ₘ m := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.delete_insert_cancel h

/-- `delete_insert_delete`: deleting after inserting equals deleting. -/
theorem delete_insert_delete [LawfulPartialMap M K] {m : M V} {i : K} {x : V} :
    delete (insert m i x) i ≡ₘ delete m i := by
  intro k
  by_cases h : i = k
  · rw [get?_delete_eq h, get?_delete_eq h]
  · rw [get?_delete_ne h, get?_insert_ne h, get?_delete_ne h]

/-- `delete_insert_ne`: delete and insert commute on different keys. -/
theorem delete_insert_ne [LawfulPartialMap M K] {m : M V} {i j : K} {x : V} (h : i ≠ j) :
    delete (insert m i x) j ≡ₘ insert (delete m j) i x := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.delete_insert_of_ne h

/-! ## Insert lemmas -/

/-- `insert_insert`: inserting twice at the same key yields the latter value. -/
theorem insert_insert [LawfulPartialMap M K] {m : M V} {i : K} {x y : V} :
    insert (insert m i y) i x ≡ₘ insert m i x := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.insert_insert_same

/-- `insert_commute`: inserts at distinct keys commute. -/
theorem insert_commute [LawfulPartialMap M K] {m : M V} {i j : K} {x y : V} (h : i ≠ j) :
    insert (insert m i x) j y ≡ₘ insert (insert m j y) i x := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.insert_insert_comm h

/-- `insert_id`: inserting an existing entry is a no-op. -/
theorem insert_id [LawfulPartialMap M K] {m : M V} {i : K} {x : V}
    (h : get? m i = some x) : insert m i x ≡ₘ m := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.insert_get? h

/-- `insert_empty`: inserting into the empty map yields a singleton. -/
theorem insert_empty [LawfulPartialMap M K] {i : K} {x : V} :
    insert (∅ : M V) i x ≡ₘ PartialMap.singleton i x :=
  PartialMap.equiv.refl _

/-- `insert_non_empty`: an insert is never the empty map. -/
theorem insert_non_empty [LawfulPartialMap M K] {m : M V} {i : K} {x : V} :
    ¬ insert m i x ≡ₘ (∅ : M V) := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.insert_ne_empty

/-- `insert_delete_insert`: insert after delete equals insert. -/
theorem insert_delete_insert [LawfulPartialMap M K] {m : M V} {i : K} {x : V} :
    insert (delete m i) i x ≡ₘ insert m i x := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.insert_delete

/-- `insert_delete`: inserting an existing entry after deleting recovers the map. -/
theorem insert_delete [LawfulPartialMap M K] {m : M V} {i : K} {x : V}
    (h : get? m i = some x) : insert (delete m i) i x ≡ₘ m := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.insert_delete_cancel h

/-! ## Subset and disjoint lemmas -/

/-- `map_empty_subseteq`: the empty map is a subset of any map. -/
theorem map_empty_subseteq [LawfulPartialMap M K] (m : M V) : (∅ : M V) ⊆ m :=
  LawfulPartialMap.empty_subset m

/-- `delete_subseteq`: delete produces a submap. -/
theorem delete_subseteq [LawfulPartialMap M K] {m : M V} {i : K} :
    delete m i ⊆ m :=
  LawfulPartialMap.delete_subset_self

/-- `delete_mono`: delete is monotone w.r.t. submap. -/
theorem delete_mono [LawfulPartialMap M K] {m₁ m₂ : M V} {i : K}
    (h : m₁ ⊆ m₂) : delete m₁ i ⊆ delete m₂ i :=
  LawfulPartialMap.delete_subset_delete h

/-- `insert_mono`: insert is monotone w.r.t. submap. -/
theorem insert_mono [LawfulPartialMap M K] {m₁ m₂ : M V} {i : K} {x : V}
    (h : m₁ ⊆ m₂) : insert m₁ i x ⊆ insert m₂ i x :=
  LawfulPartialMap.insert_subset_insert h

/-- `insert_subseteq`: a map is a submap of itself extended with a fresh entry. -/
theorem insert_subseteq [LawfulPartialMap M K] {m : M V} {i : K} {x : V}
    (h : get? m i = none) : m ⊆ insert m i x :=
  LawfulPartialMap.subset_insert h

/-- `lookup_weaken`: a value in a submap is also in the larger map. -/
theorem lookup_weaken [LawfulPartialMap M K] {m₁ m₂ : M V} {i : K} {x : V}
    (hk : get? m₁ i = some x) (h : m₁ ⊆ m₂) : get? m₂ i = some x :=
  h i x hk

/-- `lookup_weaken_None`: if a key is absent in a larger map, it is absent in submaps. -/
theorem lookup_weaken_None [LawfulPartialMap M K] {m₁ m₂ : M V} {i : K}
    (hk : get? m₂ i = none) (h : m₁ ⊆ m₂) : get? m₁ i = none := by
  cases h₁ : get? m₁ i with
  | none => rfl
  | some v =>
    have hm : get? m₂ i = some v := h i v h₁
    rw [hk] at hm
    cases hm

/-- `map_disjoint_empty_l`: the empty map is disjoint from any map. -/
theorem map_disjoint_empty_l [LawfulPartialMap M K] (m : M V) :
    PartialMap.disjoint (∅ : M V) m :=
  LawfulPartialMap.disjoint_empty_left m

/-- `map_disjoint_empty_r`: any map is disjoint from the empty map. -/
theorem map_disjoint_empty_r [LawfulPartialMap M K] (m : M V) :
    PartialMap.disjoint m (∅ : M V) :=
  LawfulPartialMap.disjoint_empty_right m

/-- `map_disjoint_insert_l`: insertion preserves disjointness on the left. -/
theorem map_disjoint_insert_l [LawfulPartialMap M K] {m₁ m₂ : M V} {i : K} {x : V}
    (hi : get? m₂ i = none) (hd : PartialMap.disjoint m₁ m₂) :
    PartialMap.disjoint (insert m₁ i x) m₂ :=
  LawfulPartialMap.disjoint_insert_left hi hd

/-- `map_disjoint_insert_r`: insertion preserves disjointness on the right. -/
theorem map_disjoint_insert_r [LawfulPartialMap M K] {m₁ m₂ : M V} {i : K} {x : V}
    (hi : get? m₁ i = none) (hd : PartialMap.disjoint m₁ m₂) :
    PartialMap.disjoint m₁ (insert m₂ i x) :=
  LawfulPartialMap.disjoint_insert_right hi hd

/-- `map_disjoint_delete_l`: delete preserves disjointness on the left. -/
theorem map_disjoint_delete_l [LawfulPartialMap M K] {m₁ m₂ : M V} {i : K}
    (hd : PartialMap.disjoint m₁ m₂) :
    PartialMap.disjoint (delete m₁ i) m₂ :=
  LawfulPartialMap.disjoint_delete_left hd

/-- `map_disjoint_delete_r`: delete preserves disjointness on the right. -/
theorem map_disjoint_delete_r [LawfulPartialMap M K] {m₁ m₂ : M V} {i : K}
    (hd : PartialMap.disjoint m₁ m₂) :
    PartialMap.disjoint m₁ (delete m₂ i) :=
  LawfulPartialMap.disjoint_delete_right hd

/-- `map_disjoint_singleton_l`: singleton disjoint left. -/
theorem map_disjoint_singleton_l [LawfulPartialMap M K] {m : M V} {i : K} {x : V}
    (h : get? m i = none) :
    PartialMap.disjoint (PartialMap.singleton i x : M V) m :=
  LawfulPartialMap.disjoint_singleton_left h

/-- `map_disjoint_singleton_r`: singleton disjoint right. -/
theorem map_disjoint_singleton_r [LawfulPartialMap M K] {m : M V} {i : K} {x : V}
    (h : get? m i = none) :
    PartialMap.disjoint m (PartialMap.singleton i x : M V) :=
  LawfulPartialMap.disjoint_singleton_right h

/-! ## Map equality -/

/-- `map_eq_iff`: equivalent maps satisfy `≡ₘ`. -/
theorem map_eq_iff [LawfulPartialMap M K] {m₁ m₂ : M V} :
    m₁ ≡ₘ m₂ ↔ ∀ i, get? m₁ i = get? m₂ i :=
  Iff.rfl

/-- `map_empty`: a map equals empty iff every lookup yields none. -/
theorem map_empty [LawfulPartialMap M K] {m : M V} :
    m ≡ₘ (∅ : M V) ↔ ∀ i, get? m i = none := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.eq_empty_iff

/-! ## Map_Forall lemmas -/

/-- `map_Forall_empty`: every property holds vacuously on the empty map. -/
theorem map_Forall_empty [LawfulPartialMap M K] (P : K → V → Prop) :
    FinMap.map_Forall P (∅ : M V) :=
  LawfulPartialMap.all_empty P

/-- `map_Forall_insert`: characterize map_Forall on an insert. -/
theorem map_Forall_insert [LawfulPartialMap M K] {P : K → V → Prop} {m : M V} {i : K} {x : V}
    (hi : get? m i = none) :
    FinMap.map_Forall P (insert m i x) ↔ P i x ∧ FinMap.map_Forall P m :=
  LawfulPartialMap.all_insert_iff P hi

/-- `map_Forall_singleton`: characterize map_Forall on a singleton. -/
theorem map_Forall_singleton [LawfulPartialMap M K] {P : K → V → Prop} {i : K} {x : V} :
    FinMap.map_Forall P (PartialMap.singleton i x : M V) ↔ P i x :=
  LawfulPartialMap.all_singleton P

/-- `map_Forall_delete`: map_Forall is preserved under delete. -/
theorem map_Forall_delete [LawfulPartialMap M K] {P : K → V → Prop} {m : M V} {i : K}
    (h : FinMap.map_Forall P m) : FinMap.map_Forall P (delete m i) :=
  LawfulPartialMap.all_delete P h

/-! ## Union and difference lemmas -/

/-- `lookup_union`: characterization of lookup in a union. -/
theorem lookup_union [LawfulPartialMap M K] {m₁ m₂ : M V} {k : K} :
    get? (PartialMap.union m₁ m₂) k =
      (get? m₁ k).orElse (fun _ => get? m₂ k) :=
  LawfulPartialMap.get?_union

/-- `lookup_union_None`: union lookup yields none iff both maps' lookups are none. -/
theorem lookup_union_None [LawfulPartialMap M K] {m₁ m₂ : M V} {i : K} :
    get? (PartialMap.union m₁ m₂) i = none ↔ get? m₁ i = none ∧ get? m₂ i = none :=
  LawfulPartialMap.get?_union_none

/-- `insert_union_l`: insert distributes over union on the left. -/
theorem insert_union_l [LawfulPartialMap M K] {m₁ m₂ : M V} {i : K} {x : V} :
    insert (PartialMap.union m₁ m₂) i x ≡ₘ PartialMap.union (insert m₁ i x) m₂ := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.union_insert_left

/-- `lookup_difference`: difference lookup. -/
theorem lookup_difference [LawfulPartialMap M K] {m₁ m₂ : M V} {k : K} :
    get? (m₁ \ m₂) k = if (get? m₂ k).isSome then none else get? m₁ k :=
  LawfulPartialMap.get?_difference

/-- `map_disjoint_difference_r`: m₂ is disjoint from m₁ \ m₂. -/
theorem map_disjoint_difference_r [LawfulPartialMap M K] {m₁ m₂ : M V} :
    PartialMap.disjoint m₂ (m₁ \ m₂) :=
  LawfulPartialMap.disjoint_difference_right

/-! ## Map / filterMap / zipWith lemmas -/

/-- `lookup_fmap`: lookup commutes with map. -/
theorem lookup_fmap [LawfulPartialMap M K] {f : V → V'} {m : M V} {k : K} :
    get? (PartialMap.map f m) k = (get? m k).map f :=
  LawfulPartialMap.get?_map

/-- `map_fmap_id`: map of identity is identity. -/
theorem map_fmap_id [LawfulPartialMap M K] {m : M V} :
    PartialMap.map id m ≡ₘ m := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.map_id

/-- `lookup_filter`: lookup in `filter` map. -/
theorem lookup_filter [LawfulPartialMap M K] {φ : K → V → Bool} {m : M V} {k : K} :
    get? (PartialMap.filter φ m) k =
      (get? m k).bind (fun v => if φ k v then some v else none) :=
  LawfulPartialMap.get?_filter

/-- `lookup_zip_with`: lookup in `zipWith` map. -/
theorem lookup_zip_with [LawfulPartialMap M K] {f : V → V' → V''} {m₁ : M V} {m₂ : M V'} {k : K} :
    get? (PartialMap.zipWith f m₁ m₂) k =
      (get? m₁ k).bind fun v₁ => (get? m₂ k).map fun v₂ => f v₁ v₂ :=
  LawfulPartialMap.get?_zipWith

/-- `map_zip_with_empty_l`: zipWith with empty on the left. -/
theorem map_zip_with_empty_l [LawfulPartialMap M K] {f : V → V' → V''} {m : M V'} :
    PartialMap.zipWith f (∅ : M V) m ≡ₘ (∅ : M V'') := by
  intro k
  rw [LawfulPartialMap.get?_zipWith, lookup_empty, lookup_empty]
  simp [Option.bind]

/-- `map_zip_with_empty_r`: zipWith with empty on the right. -/
theorem map_zip_with_empty_r [LawfulPartialMap M K] {f : V → V' → V''} {m : M V} :
    PartialMap.zipWith f m (∅ : M V') ≡ₘ (∅ : M V'') := by
  intro k
  rw [LawfulPartialMap.get?_zipWith, lookup_empty]
  cases get? m k <;> simp [Option.bind, lookup_empty]

/-- `map_zip_with_insert`: zipWith distributes over insert. -/
theorem map_zip_with_insert [LawfulPartialMap M K]
    {f : V → V' → V''} {m₁ : M V} {m₂ : M V'} {k : K} {v : V} {v' : V'} :
    PartialMap.zipWith f (insert m₁ k v) (insert m₂ k v') ≡ₘ
      insert (PartialMap.zipWith f m₁ m₂) k (f v v') := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.zipWith_insert

/-- `map_zip_with_delete`: zipWith distributes over delete. -/
theorem map_zip_with_delete [LawfulPartialMap M K]
    {f : V → V' → V''} {m₁ : M V} {m₂ : M V'} {k : K} :
    PartialMap.zipWith f (delete m₁ k) (delete m₂ k) ≡ₘ delete (PartialMap.zipWith f m₁ m₂) k := by
  rw [LawfulPartialMap.equiv_iff_eq]
  exact LawfulPartialMap.zipWith_delete

/-! ## list_to_map / map_to_list lemmas -/

/-- `list_to_map_cons`: cons-prepending an entry equals insert. -/
theorem list_to_map_cons [LawfulPartialMap M K] {l : List (K × V)} {k : K} {v : V} :
    (FinMap.list_to_map ((k, v) :: l) : M V) = insert (FinMap.list_to_map l) k v :=
  LawfulPartialMap.ofList_cons

/-- `elem_of_list_to_map_1`: a value in the constructed map is in the list. -/
theorem elem_of_list_to_map_1 [LawfulFiniteMap M K] [DecidableEq K]
    {l : List (K × V)} {i : K} {x : V} :
    get? (FinMap.list_to_map l : M V) i = some x → (i, x) ∈ l :=
  LawfulFiniteMap.mem_of_mem_ofList

/-- `elem_of_list_to_map_2`: an entry in a NoDupKeys list is in the constructed map. -/
theorem elem_of_list_to_map_2 [LawfulPartialMap M K] [DecidableEq K]
    {l : List (K × V)} {i : K} {x : V}
    (hnodup : NoDupKeys l) (hin : (i, x) ∈ l) :
    get? (FinMap.list_to_map l : M V) i = some x :=
  LawfulPartialMap.get?_ofList_some hin hnodup

end Iris.Std
