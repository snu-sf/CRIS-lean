module

public import CRIS.IrisCompat.Std.FinMapDom
public import CRIS.IrisCompat.Std.Countable
public import CRIS.IrisCompat.Std.List
meta import Iris.Std.RocqPorting

/-!
`gmap` compatibility.

The Lean port uses `Std.ExtTreeMap` for extensional finite maps.  This module
provides stdpp-style names over ordered keys.  For keys such as `Nat`, `String`,
and `Pos`, Lean's standard order instances provide the required map structure.
-/

@[expose] public section

namespace Iris.Std

abbrev GMap (K : Type u) [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] (V : Type v) :=
  Std.ExtTreeMap K V compare

abbrev gmap := GMap

namespace GMap

variable {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
variable {V : Type v}

/-! ## Key mapping

The stdpp `kmap` operation maps finite-map keys through an injective function.
It is defined through `toList`/`ofList`, matching stdpp's finite-map semantics. -/

@[rocq_alias cris.kmap]
def kmap {K' : Type w} [Ord K'] [Std.TransOrd K'] [Std.LawfulEqOrd K']
    (f : K → K') (m : GMap K V) : GMap K' V :=
  PartialMap.ofList ((FiniteMap.toList m).map fun kv => (f kv.1, kv.2))

private theorem kmap_nodup {K' : Type w} [Ord K'] [Std.TransOrd K']
    [Std.LawfulEqOrd K'] (f : K → K') (hf : Function.Injective f) (m : GMap K V) :
    NoDupKeys ((FiniteMap.toList m).map fun kv => (f kv.1, kv.2)) := by
  unfold NoDupKeys
  have h := List.nodup_map_of_injective hf (LawfulFiniteMap.toList_noDupKeys (m := m))
  rw [List.map_map] at h ⊢
  exact h

@[rocq_alias cris.lookup_kmap]
theorem lookup_kmap {K' : Type w} [Ord K'] [Std.TransOrd K'] [Std.LawfulEqOrd K']
    [DecidableEq K']
    (f : K → K') (hf : Function.Injective f) (m : GMap K V) (k : K) :
    PartialMap.get? (kmap f m) (f k) = PartialMap.get? m k := by
  have hnodup := kmap_nodup f hf m
  cases hm : PartialMap.get? m k with
  | none =>
      apply LawfulPartialMap.get?_ofList_none ?_ hnodup
      rintro ⟨v, hmem⟩
      obtain ⟨kv, hkv, heq⟩ := List.mem_map.mp hmem
      rcases kv with ⟨k', v'⟩
      simp only [Prod.mk.injEq] at heq
      have hkk' : k' = k := hf heq.1
      subst k'
      have hget : PartialMap.get? m k = some v' := LawfulFiniteMap.toList_get.mp hkv
      rw [hm] at hget
      cases hget
  | some v =>
      apply LawfulPartialMap.get?_ofList_some ?_ hnodup
      exact List.mem_map.mpr ⟨(k, v), LawfulFiniteMap.toList_get.mpr hm, rfl⟩

theorem lookup_kmap_notin {K' : Type w} [Ord K'] [Std.TransOrd K']
    [Std.LawfulEqOrd K'] [DecidableEq K'] (f : K → K') (hf : Function.Injective f)
    (m : GMap K V) (k' : K') (hnot : ∀ k, f k ≠ k') :
    PartialMap.get? (kmap f m) k' = none := by
  apply LawfulPartialMap.get?_ofList_none ?_ (kmap_nodup f hf m)
  rintro ⟨v, hmem⟩
  obtain ⟨kv, _hkv, heq⟩ := List.mem_map.mp hmem
  exact hnot kv.1 (congrArg Prod.fst heq)

@[rocq_alias cris.kmap_empty]
theorem kmap_empty {K' : Type w} [Ord K'] [Std.TransOrd K'] [Std.LawfulEqOrd K']
    [DecidableEq K'] (f : K → K') (hf : Function.Injective f) :
    kmap f (∅ : GMap K V) =
      (∅ : GMap K' V) := by
  apply ExtensionalPartialMap.equiv_iff_eq.mp
  intro j
  by_cases RANGE : ∃ k, f k = j
  · obtain ⟨k, rfl⟩ := RANGE
    rw [lookup_kmap f hf, LawfulPartialMap.get?_empty,
      LawfulPartialMap.get?_empty]
  · have NIN : ∀ k, f k ≠ j := fun k EQ => RANGE ⟨k, EQ⟩
    rw [lookup_kmap_notin f hf _ j NIN, LawfulPartialMap.get?_empty]

@[rocq_alias cris.lookup_kmap_Some]
theorem lookup_kmap_Some {K' : Type w} [Ord K'] [Std.TransOrd K']
    [Std.LawfulEqOrd K'] [DecidableEq K'] (f : K → K')
    (hf : Function.Injective f) (m : GMap K V) (j : K') (x : V) :
    PartialMap.get? (kmap f m) j = some x ↔
      ∃ i, j = f i ∧ PartialMap.get? m i = some x := by
  constructor
  · intro LOOK
    have MEM :
        (j, x) ∈ (FiniteMap.toList m).map (fun kv => (f kv.1, kv.2)) := by
      exact LawfulFiniteMap.mem_of_mem_ofList LOOK
    obtain ⟨kv, MEM, EQ⟩ := List.mem_map.mp MEM
    rcases kv with ⟨i, y⟩
    have EQJ : j = f i := congrArg Prod.fst EQ |>.symm
    have EQX : x = y := congrArg Prod.snd EQ |>.symm
    subst y
    exact ⟨i, EQJ, LawfulFiniteMap.toList_get.mp MEM⟩
  · rintro ⟨i, rfl, LOOK⟩
    apply LawfulPartialMap.get?_ofList_some
    · exact List.mem_map.mpr
        ⟨(i, x), LawfulFiniteMap.toList_get.mpr LOOK, rfl⟩
    · exact kmap_nodup f hf m

@[rocq_alias cris.kmap_insert]
theorem kmap_insert {K' : Type w} [Ord K'] [Std.TransOrd K'] [Std.LawfulEqOrd K']
    [DecidableEq K']
    (f : K → K') (hf : Function.Injective f) (m : GMap K V) (k : K) (v : V) :
    kmap f (PartialMap.insert m k v) = PartialMap.insert (kmap f m) (f k) v := by
  apply ExtensionalPartialMap.equiv_iff_eq.mp
  intro j
  by_cases hj : ∃ k', f k' = j
  · obtain ⟨k', rfl⟩ := hj
    rw [lookup_kmap f hf]
    by_cases hkk' : k = k'
    · subst k'
      rw [LawfulPartialMap.get?_insert_eq rfl,
        LawfulPartialMap.get?_insert_eq rfl]
    · rw [LawfulPartialMap.get?_insert_ne hkk',
        LawfulPartialMap.get?_insert_ne (fun h => hkk' (hf h)),
        lookup_kmap f hf]
  · have hnot : ∀ k', f k' ≠ j := fun k' h => hj ⟨k', h⟩
    rw [lookup_kmap_notin f hf _ j hnot]
    rw [LawfulPartialMap.get?_insert_ne (hnot k)]
    exact (lookup_kmap_notin f hf m j hnot).symm

@[rocq_alias cris.fmap_insert]
theorem map_insert {V' : Type v} (f : V → V') (m : GMap K V) (k : K) (v : V) :
    PartialMap.map f (PartialMap.insert m k v) =
      PartialMap.insert (PartialMap.map f m) k (f v) := by
  apply ExtensionalPartialMap.equiv_iff_eq.mp
  intro k'
  by_cases h : k = k'
  · rw [LawfulPartialMap.get?_map, LawfulPartialMap.get?_insert_eq h,
      LawfulPartialMap.get?_insert_eq h]
    rfl
  · rw [LawfulPartialMap.get?_map, LawfulPartialMap.get?_insert_ne h,
      LawfulPartialMap.get?_insert_ne h, LawfulPartialMap.get?_map]

@[rocq_alias cris.fmap_empty]
theorem map_empty {V' : Type v} (f : V → V') :
    PartialMap.map f (∅ : GMap K V) =
      (∅ : GMap K V') := by
  apply ExtensionalPartialMap.equiv_iff_eq.mp
  intro k
  rw [LawfulPartialMap.get?_map, LawfulPartialMap.get?_empty,
    LawfulPartialMap.get?_empty]
  rfl

@[rocq_alias cris.fmap_delete]
theorem map_delete {V' : Type v} (f : V → V') (m : GMap K V) (k : K) :
    PartialMap.map f (PartialMap.delete m k) =
      PartialMap.delete (PartialMap.map f m) k := by
  apply ExtensionalPartialMap.equiv_iff_eq.mp
  intro k'
  by_cases h : k = k'
  · rw [LawfulPartialMap.get?_map, LawfulPartialMap.get?_delete_eq h,
      LawfulPartialMap.get?_delete_eq h]
    rfl
  · rw [LawfulPartialMap.get?_map, LawfulPartialMap.get?_delete_ne h,
      LawfulPartialMap.get?_delete_ne h, LawfulPartialMap.get?_map]

/-! ## stdpp `gmap.v` compatibility lemmas

These lemmas use the underlying `PartialMap` interface to give stdpp-style
names.  They mirror `lookup_empty`, `lookup_singleton`, `lookup_insert`,
etc. from `gmap.v`.
-/

/-- `gmap.v: lookup_empty`. -/
theorem lookup_gmap_empty {k : K} : get? (∅ : GMap K V) k = none :=
  LawfulPartialMap.get?_empty k

/-- `gmap.v: lookup_insert`. -/
theorem lookup_gmap_insert {m : GMap K V} {k : K} {v : V} :
    get? (insert m k v) k = some v :=
  LawfulPartialMap.get?_insert_eq rfl

/-- `gmap.v: lookup_insert_ne`. -/
theorem lookup_gmap_insert_ne {m : GMap K V} {k k' : K} {v : V} (h : k ≠ k') :
    get? (insert m k v) k' = get? m k' :=
  LawfulPartialMap.get?_insert_ne h

/-- `gmap.v: lookup_singleton`. -/
theorem lookup_gmap_singleton {k : K} {v : V} :
    get? (PartialMap.singleton k v : GMap K V) k = some v :=
  LawfulPartialMap.get?_singleton_eq rfl

/-- `gmap.v: lookup_singleton_ne`. -/
theorem lookup_gmap_singleton_ne {k k' : K} {v : V} (h : k ≠ k') :
    get? (PartialMap.singleton k v : GMap K V) k' = none :=
  LawfulPartialMap.get?_singleton_ne h

/-- `gmap.v: lookup_delete`. -/
theorem lookup_gmap_delete {m : GMap K V} {k : K} :
    get? (delete m k) k = none :=
  LawfulPartialMap.get?_delete_eq rfl

/-- `gmap.v: lookup_delete_ne`. -/
theorem lookup_gmap_delete_ne {m : GMap K V} {k k' : K} (h : k ≠ k') :
    get? (delete m k) k' = get? m k' :=
  LawfulPartialMap.get?_delete_ne h

/-! ## Lookup case-analysis lemmas mirroring stdpp -/

/-- `gmap.v: lookup_insert_Some`. -/
theorem lookup_gmap_insert_Some [DecidableEq K] {m : GMap K V} {k k' : K} {v v' : V} :
    get? (insert m k v) k' = some v' ↔
      (k = k' ∧ v = v') ∨ (k ≠ k' ∧ get? m k' = some v') :=
  LawfulPartialMap.get?_insert_some_iff

/-- `gmap.v: lookup_insert_None`. -/
theorem lookup_gmap_insert_None [DecidableEq K] {m : GMap K V} {k k' : K} {v : V} :
    get? (insert m k v) k' = none ↔ get? m k' = none ∧ k ≠ k' :=
  LawfulPartialMap.get?_insert_none_iff

/-- `gmap.v: lookup_delete_Some`. -/
theorem lookup_gmap_delete_Some [DecidableEq K] {m : GMap K V} {k k' : K} {v : V} :
    get? (delete m k) k' = some v ↔ k ≠ k' ∧ get? m k' = some v :=
  LawfulPartialMap.get?_delete_some_iff

/-- `gmap.v: lookup_delete_None`. -/
theorem lookup_gmap_delete_None [DecidableEq K] {m : GMap K V} {k k' : K} :
    get? (delete m k) k' = none ↔ k = k' ∨ get? m k' = none :=
  LawfulPartialMap.get?_delete_none_iff

/-! ## Domain lemmas (stdpp `dom_*`)

The base `dom` definition lives in `FinMapDom`. We re-export the relevant
lemmas under stdpp-style names. -/

/-- `gmap.v: dom_empty`. -/
theorem dom_gmap_empty : FinMapDom.dom (∅ : GMap K V) = fun _ => False :=
  Iris.Std.dom_empty

/-- `gmap.v: dom_singleton`. -/
theorem dom_gmap_singleton {k : K} {v : V} :
    FinMapDom.dom (PartialMap.singleton k v : GMap K V) = (fun k' => k = k') :=
  Iris.Std.dom_singleton

/-- `gmap.v: dom_insert`. -/
theorem dom_gmap_insert {m : GMap K V} {k : K} {v : V} :
    FinMapDom.dom (insert m k v) = (fun k' => k = k' ∨ k' ∈ FinMapDom.dom m) :=
  Iris.Std.dom_insert

/-- `gmap.v: dom_delete`. -/
theorem dom_gmap_delete {m : GMap K V} {k : K} :
    FinMapDom.dom (delete m k) = (fun k' => k' ∈ FinMapDom.dom m ∧ k ≠ k') :=
  Iris.Std.dom_delete

/-- `gmap.v: not_elem_of_dom` for the empty map. -/
theorem not_elem_of_dom_gmap_empty {k : K} : k ∉ FinMapDom.dom (∅ : GMap K V) := by
  show ¬ (get? (∅ : GMap K V) k).isSome
  have h : get? (∅ : GMap K V) k = none := LawfulPartialMap.get?_empty k
  rw [h]
  simp

/-- `gmap.v: elem_of_dom_singleton`. -/
theorem elem_of_dom_gmap_singleton {k : K} {v : V} :
    k ∈ FinMapDom.dom (PartialMap.singleton k v : GMap K V) := by
  show (get? (PartialMap.singleton k v : GMap K V) k).isSome
  rw [lookup_gmap_singleton]
  simp

end GMap

/-- High-priority empty-map notation routed through the abstract
`PartialMap` instance.  `Std.ExtTreeMap` also supplies an empty-map
instance; selecting this one keeps generic finite-map lemmas and concrete
`GMap` expressions definitionally aligned. -/
instance (priority := high) instEmptyCollection_GMap (K : Type u)
    [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] (V : Type v) :
    EmptyCollection (GMap K V) := ⟨PartialMap.empty⟩

/-- High-priority `Union (GMap K V)` instance routing through the
abstract `PartialMap.instUnion` rather than the inherited
`Std.ExtTreeMap.instUnionOfTransCmp`.

Without this override, lemmas about `m₁ ∪ m₂` stated in terms of the
abstract `LawfulFiniteMap M K` typeclass (e.g. `Iris.BI.bigSepM_union`)
would fail to apply to concrete `GMap K V` arguments, because the
elaborator would pick the inherited `instUnionOfTransCmp` for the goal
while the lemma uses `PartialMap.instUnion`.  The two compute the same
value but are not definitionally equal.

Adding this `priority := high` instance ensures all `X ∪ Y` for
`X Y : GMap K V` use the same `PartialMap.instUnion` form throughout. -/
instance (priority := high) instUnion_GMap (K : Type u)
    [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] (V : Type v) :
    Union (GMap K V) := PartialMap.instUnion

end Iris.Std
