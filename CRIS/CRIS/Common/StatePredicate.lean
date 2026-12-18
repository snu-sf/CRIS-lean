/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.IrisCompat.Algebra.Auth
public import CRIS.IrisCompat.Algebra.BigOp
public import CRIS.IrisCompat.Algebra.Excl
public import CRIS.IrisCompat.Algebra.Functions
public import CRIS.IrisCompat.Algebra.ReservationMap
public import Iris.BI.BigOp
public import Iris.ProofMode
public import Iris.Std.CoPset
public import CRIS.IrisCompat.Std.GMap
public import CRIS.IrisCompat.Std.Mapset
public import CRIS.IrisCompat.Std.Strings
public meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS

open Iris Iris.Discrete Iris.Discrete.Auth BI Iris.Discrete.CMRA Iris.Std Iris.Algebra LawfulSet
open scoped Iris.Algebra PartialMap

attribute [local simp] Iris.ORA.unit_right_id Iris.UORA.unit_left_id

@[rocq_alias stateV]
abbrev stateV.{g} : Type (g+1) := Excl (Any.t.{g})

@[rocq_alias stateF]
abbrev stateF.{g} : Type (g+1) := String -d> reservation_map stateV.{g}

@[rocq_alias stateR]
abbrev stateR.{g} : Type (g+1) := Auth Iris.Discrete.PNat stateF.{g}

@[rocq_alias state_key_encode]
def state_key_encode (k : key) : Pos := Countable.encode k

theorem state_key_encode_inj : Function.Injective state_key_encode :=
  Countable.encode_inj

@[reducible, rocq_alias «stateΣ»]
noncomputable def «stateΣ».{g} : GRA.{g+1} where
  len := 1
  lookup
    | 0 => ⟨stateR.{g}, inferInstance⟩

@[rocq_alias «subG_stateΣ»]
noncomputable instance «subG_stateΣ» («Σ» : GRA.{g+1}) [hsub : subG «stateΣ».{g} «Σ»] :
    inG stateR.{g} «Σ» := by
  obtain ⟨j, hd⟩ := hsub.subG_in 0
  refine ⟨j, ?_, ?_⟩
  · exact (congrArg DRA.RA hd).symm
  · have hcmra : ∀ {d d' : DRA}, d = d' → HEq d.cmra d'.cmra := by
      intros d d' h
      cases h
      rfl
    exact (hcmra hd).symm

@[rocq_alias stateGpreS]
class stateGpreS.{g} («Σ» : GRA.{g+1}) where
  stateGpreS_inG : inG stateR.{g} «Σ»

attribute [reducible, instance] stateGpreS.stateGpreS_inG

@[rocq_alias subG_stateGpreS]
noncomputable instance subG_stateGpreS («Σ» : GRA.{g+1}) [subG «stateΣ».{g} «Σ»] :
    stateGpreS «Σ» where
  stateGpreS_inG := inferInstance

@[rocq_alias stateGS]
class stateGS.{g} («Σ» : GRA.{g+1}) extends stateGpreS «Σ» where
  name_tgt : GName
  name_src : GName

attribute [instance] stateGS.tostateGpreS

section DEFINITIONS

variable {«Σ» : GRA.{g+1}} [stateGS «Σ»]

@[rocq_alias state_data]
noncomputable def state_data (k : key) (v : Any.t.{g}) : stateF.{g} :=
  discreteFunSingleton k.scope
    (reservation_map_data (A := stateV.{g}) (state_key_encode k) (Excl.excl v))

@[rocq_alias state_token]
noncomputable def state_token (scope : String) (E : CoPset) : stateF.{g} :=
  discreteFunSingleton scope (reservation_map_token (A := stateV.{g}) E)

@[reducible, rocq_alias points_to_tgt]
noncomputable def points_to_tgt (k : key) (v : Any.t.{g}) : iProp «Σ» :=
  own (stateGS.name_tgt «Σ») (Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_data k v))

@[reducible, rocq_alias points_to_src]
noncomputable def points_to_src (k : key) (v : Any.t.{g}) : iProp «Σ» :=
  own (stateGS.name_src «Σ») (Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_data k v))

@[rocq_alias uninit_tgt_scope]
noncomputable def uninit_tgt_scope (scope : String) (E : CoPset) : iProp «Σ» :=
  own (stateGS.name_tgt «Σ») (Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_token scope E))

@[rocq_alias uninit_src_scope]
noncomputable def uninit_src_scope (scope : String) (E : CoPset) : iProp «Σ» :=
  own (stateGS.name_src «Σ») (Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_token scope E))

@[rocq_alias uninit_tgt]
noncomputable def uninit_tgt (k : key) : iProp «Σ» :=
  uninit_tgt_scope k.scope {state_key_encode k}

@[rocq_alias uninit_src]
noncomputable def uninit_src (k : key) : iProp «Σ» :=
  uninit_src_scope k.scope {state_key_encode k}

@[reducible, rocq_alias state_cell_tgt]
noncomputable def state_cell_tgt (k : key) (ov : Option (Any.t.{g})) : iProp «Σ» :=
  match ov with
  | some v => points_to_tgt k v
  | none => uninit_tgt k

@[reducible, rocq_alias state_cell_src]
noncomputable def state_cell_src (k : key) (ov : Option (Any.t.{g})) : iProp «Σ» :=
  match ov with
  | some v => points_to_src k v
  | none => uninit_src k

@[rocq_alias live_state]
def live_state (m : GMap key (Option (Any.t.{g}))) : GMap key (Any.t.{g}) :=
  PartialMap.bindAlter (fun _ ov => ov) m

@[rocq_alias state_slice]
def state_slice (S : GSet String) (m : GMap key (Option (Any.t.{g}))) :
    GMap key (Any.t.{g}) :=
  PartialMap.filter (fun k _ => decide (k.scope ∈ S)) (live_state m)

@[rocq_alias state_entries]
def state_entries (scope : String) (m : GMap key (Option (Any.t.{g}))) :
    GMap key (Any.t.{g}) :=
  PartialMap.filter (fun k _ => decide (k.scope = scope)) (live_state m)

@[rocq_alias state_values]
noncomputable def state_values (scope : String) (m : GMap key (Option (Any.t.{g}))) :
    GMap Pos stateV.{g} :=
  GMap.kmap state_key_encode
    (Iris.Std.PartialMap.map Excl.excl (state_entries scope m))

@[rocq_alias state_fields]
noncomputable def state_fields (scope : String) (m : GMap key (Option (Any.t.{g}))) :
    GSet Pos :=
  FiniteMap.dom_set (state_values scope m)

@[rocq_alias state_uninit_set]
noncomputable def state_uninit_set (scope : String)
    (m : GMap key (Option (Any.t.{g}))) : CoPset :=
  ⊤ \ set_to_coPset (state_fields scope m)

@[rocq_alias state_present]
noncomputable def state_present (m : GMap key (Option (Any.t.{g}))) : stateF.{g} :=
  fun scope =>
    ReservationMap (state_values scope m)
      (DisjointLeibnizSet.valid (state_uninit_set scope m))

@[rocq_alias state_absent]
noncomputable def state_absent (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) : stateF.{g} :=
  fun scope =>
    if scope ∈ S then
      reservation_map_token (A := stateV.{g}) (state_uninit_set scope m)
    else Discrete.CMRA.unit

@[rocq_alias state_points]
noncomputable def state_points (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) : stateF.{g} :=
  [^ Discrete.CMRA.op map] k ↦ v ∈ state_slice S m, state_data k v

@[rocq_alias state_fragment]
noncomputable def state_fragment (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) : stateF.{g} :=
  fun scope => if scope ∈ S then state_present m scope else Discrete.CMRA.unit

@[rocq_alias state_fragment_rest]
noncomputable def state_fragment_rest (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) : stateF.{g} :=
  fun scope => if scope ∈ S then Discrete.CMRA.unit else state_present m scope

@[reducible, rocq_alias SI_tgt]
noncomputable def SI_tgt (m : GMap key (Option (Any.t.{g}))) : iProp «Σ» :=
  own (stateGS.name_tgt «Σ») (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present m))

@[reducible, rocq_alias SI_src]
noncomputable def SI_src (m : GMap key (Option (Any.t.{g}))) : iProp «Σ» :=
  own (stateGS.name_src «Σ») (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present m))

end DEFINITIONS

@[rocq_alias state_init_tgt]
noncomputable def state_init_tgt {«Σ» : GRA.{g+1}} (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) (STATE : stateGS «Σ») : iProp «Σ» :=
  let _ : stateGS «Σ» := STATE
  iprop(Iris.BI.bigSepM (fun k v => points_to_tgt k v) (state_slice S m) ∗
    own (stateGS.name_tgt «Σ») (Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_absent S m)))

@[rocq_alias state_init_src]
noncomputable def state_init_src {«Σ» : GRA.{g+1}} (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) (STATE : stateGS «Σ») : iProp «Σ» :=
  let _ : stateGS «Σ» := STATE
  iprop(Iris.BI.bigSepM (fun k v => points_to_src k v) (state_slice S m) ∗
    own (stateGS.name_src «Σ») (Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_absent S m)))

@[rocq_alias set_state_cell]
def set_state_cell (k : key) (ov : Option (Any.t.{g}))
    (m : GMap key (Option (Any.t.{g}))) : GMap key (Option (Any.t.{g})) :=
  match ov with
  | some v => PartialMap.insert m k (some v)
  | none => PartialMap.delete m k

@[rocq_alias state_cell_transition]
def state_cell_transition (ov ov' : Option (Any.t.{g})) : Prop :=
  ov' = ov ∨ ov'.isSome

section BASIC_LEMMAS

variable {«Σ» : GRA.{g+1}} [stateGS «Σ»]

local instance stateF_lookup_op_homomorphism (scope : String) :
    Iris.Discrete.Algebra.MonoidHomomorphism Discrete.CMRA.op Discrete.CMRA.op Discrete.CMRA.unit Discrete.CMRA.unit
      (fun f : stateF.{g} => f scope) where
  map_op := rfl
  map_unit := rfl

@[rocq_alias live_state_lookup]
theorem live_state_lookup (m : GMap key (Option (Any.t.{g}))) (k : key) :
    PartialMap.get? (live_state m) k = (PartialMap.get? m k).join := by
  unfold live_state
  rw [LawfulPartialMap.get?_bindAlter]
  cases PartialMap.get? m k <;> rfl

@[rocq_alias state_slice_lookup]
theorem state_slice_lookup (S : GSet String) (m : GMap key (Option (Any.t.{g})))
    (k : key) :
    PartialMap.get? (state_slice S m) k =
      if k.scope ∈ S then (PartialMap.get? m k).join else none := by
  unfold state_slice
  rw [LawfulPartialMap.get?_filter, live_state_lookup]
  by_cases h : k.scope ∈ S <;> simp [h]

@[rocq_alias state_slice_lookup_in]
theorem state_slice_lookup_in (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) (k : key) (IN : k.scope ∈ S) :
    PartialMap.get? (state_slice S m) k = (PartialMap.get? m k).join := by
  rw [state_slice_lookup]
  simp [IN]

@[rocq_alias state_slice_lookup_notin]
theorem state_slice_lookup_notin (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) (k : key) (NIN : k.scope ∉ S) :
    PartialMap.get? (state_slice S m) k = none := by
  rw [state_slice_lookup]
  simp [NIN]

@[rocq_alias state_data_lookup]
theorem state_data_lookup (k : key) (v : Any.t.{g}) (scope : String) :
    state_data k v scope =
      if k.scope = scope then
        reservation_map_data (A := stateV.{g}) (state_key_encode k) (Excl.excl v)
      else Discrete.CMRA.unit := by
  unfold state_data
  by_cases h : k.scope = scope
  · subst scope
    rw [discreteFunLookupSingleton]
    simp
  · rw [discreteFunLookupSingleton_ne _ h]
    simp [h]

@[rocq_alias state_slice_insert]
theorem state_slice_insert (S : GSet String) (m : GMap key (Option (Any.t.{g})))
    (k : key) (v : Any.t.{g}) (IN : k.scope ∈ S) :
    state_slice S (PartialMap.insert m k (some v)) =
      PartialMap.insert (state_slice S m) k v := by
  apply ExtensionalPartialMap.equiv_iff_eq.mp
  intro k'
  rw [state_slice_lookup]
  by_cases h : k = k'
  · subst k'
    rw [LawfulPartialMap.get?_insert_eq rfl,
      LawfulPartialMap.get?_insert_eq rfl]
    simp [IN]
  · rw [LawfulPartialMap.get?_insert_ne h,
      LawfulPartialMap.get?_insert_ne h, state_slice_lookup]

@[rocq_alias state_slice_delete]
theorem state_slice_delete (S : GSet String) (m : GMap key (Option (Any.t.{g})))
    (k : key) :
    state_slice S (PartialMap.delete m k) = PartialMap.delete (state_slice S m) k := by
  apply ExtensionalPartialMap.equiv_iff_eq.mp
  intro k'
  rw [state_slice_lookup]
  by_cases h : k = k'
  · rw [LawfulPartialMap.get?_delete_eq h,
      LawfulPartialMap.get?_delete_eq h]
    simp
  · rw [LawfulPartialMap.get?_delete_ne h,
      LawfulPartialMap.get?_delete_ne h, state_slice_lookup]

@[rocq_alias state_slice_set_state_cell_eq]
theorem state_slice_set_state_cell_eq (S : GSet String)
    (m1 m2 : GMap key (Option (Any.t.{g}))) (k : key) (ov : Option (Any.t.{g}))
    (IN : k.scope ∈ S) (EQ : state_slice S m1 = state_slice S m2) :
    state_slice S (set_state_cell k ov m1) =
      state_slice S (set_state_cell k ov m2) := by
  cases ov with
  | some v =>
      change state_slice S (PartialMap.insert m1 k (some v)) =
        state_slice S (PartialMap.insert m2 k (some v))
      rw [state_slice_insert S m1 k v IN, state_slice_insert S m2 k v IN, EQ]
  | none =>
      change state_slice S (PartialMap.delete m1 k) =
        state_slice S (PartialMap.delete m2 k)
      rw [state_slice_delete S m1 k, state_slice_delete S m2 k, EQ]

@[rocq_alias state_slice_union]
theorem state_slice_union (S1 S2 : GSet String)
    (m : GMap key (Option (Any.t.{g}))) :
    state_slice (S1 ∪ S2) m = state_slice S1 m ∪ state_slice S2 m := by
  apply ExtensionalPartialMap.equiv_iff_eq.mp
  intro k
  rw [state_slice_lookup, LawfulPartialMap.get?_union,
    state_slice_lookup, state_slice_lookup]
  cases hm : (PartialMap.get? m k).join <;>
    by_cases h1 : k.scope ∈ S1 <;> by_cases h2 : k.scope ∈ S2 <;>
      simp [LawfulSet.mem_union, h1, h2, hm, Option.orElse]

@[rocq_alias state_slice_disjoint]
theorem state_slice_disjoint (S1 S2 : GSet String)
    (m : GMap key (Option (Any.t.{g}))) (DISJ : S1 ## S2) :
    state_slice S1 m ##ₘ state_slice S2 m := by
  intro k hboth
  have h1 : k.scope ∈ S1 := by
    have hs := hboth.1
    rw [state_slice_lookup] at hs
    by_cases hk : k.scope ∈ S1
    · exact hk
    · simp [hk] at hs
  have h2 : k.scope ∈ S2 := by
    have hs := hboth.2
    rw [state_slice_lookup] at hs
    by_cases hk : k.scope ∈ S2
    · exact hk
    · simp [hk] at hs
  exact DISJ k.scope ⟨h1, h2⟩

@[rocq_alias state_values_lookup]
theorem state_values_lookup (m : GMap key (Option (Any.t.{g}))) (k : key) :
    PartialMap.get? (state_values k.scope m) (state_key_encode k) =
      (PartialMap.get? (live_state m) k).map Excl.excl := by
  unfold state_values
  rw [GMap.lookup_kmap state_key_encode state_key_encode_inj,
    LawfulPartialMap.get?_map]
  unfold state_entries
  rw [LawfulPartialMap.get?_filter]
  cases LOOK : PartialMap.get? (live_state m) k <;> simp [LOOK]

private theorem state_entries_insert (m : GMap key (Option (Any.t.{g})))
    (k : key) (v : Any.t.{g}) (scope : String) :
    state_entries scope (PartialMap.insert m k (some v)) =
      if k.scope = scope then
        PartialMap.insert (state_entries scope m) k v
      else state_entries scope m := by
  by_cases EQ : k.scope = scope
  · rw [ite_eq_left EQ]
    apply ExtensionalPartialMap.equiv_iff_eq.mp
    intro k'
    by_cases EQK : k = k'
    · subst k'
      unfold state_entries
      rw [LawfulPartialMap.get?_filter, live_state_lookup,
        LawfulPartialMap.get?_insert_eq rfl,
        LawfulPartialMap.get?_insert_eq rfl]
      simp [EQ]
    · unfold state_entries
      rw [LawfulPartialMap.get?_filter, live_state_lookup,
        LawfulPartialMap.get?_insert_ne EQK,
        LawfulPartialMap.get?_insert_ne EQK,
        LawfulPartialMap.get?_filter, live_state_lookup]
  · rw [ite_eq_right EQ]
    apply ExtensionalPartialMap.equiv_iff_eq.mp
    intro k'
    by_cases EQK : k = k'
    · subst k'
      unfold state_entries
      rw [LawfulPartialMap.get?_filter, live_state_lookup,
        LawfulPartialMap.get?_insert_eq rfl,
        LawfulPartialMap.get?_filter, live_state_lookup]
      simp [EQ]
    · unfold state_entries
      rw [LawfulPartialMap.get?_filter, live_state_lookup,
        LawfulPartialMap.get?_insert_ne EQK,
        LawfulPartialMap.get?_filter, live_state_lookup]

@[rocq_alias state_values_insert]
theorem state_values_insert (m : GMap key (Option (Any.t.{g}))) (k : key)
    (v : Any.t.{g}) (scope : String) :
    state_values scope (PartialMap.insert m k (some v)) =
      if k.scope = scope then
        PartialMap.insert (state_values scope m) (state_key_encode k) (Excl.excl v)
      else state_values scope m := by
  unfold state_values
  rw [state_entries_insert]
  by_cases EQ : k.scope = scope
  · rw [ite_eq_left EQ, ite_eq_left EQ, GMap.map_insert,
      GMap.kmap_insert state_key_encode state_key_encode_inj]
  · rw [ite_eq_right EQ, ite_eq_right EQ]

@[rocq_alias elem_of_state_fields]
theorem elem_of_state_fields (m : GMap key (Option (Any.t.{g}))) (k : key) :
    state_key_encode k ∈ state_fields k.scope m ↔
      (PartialMap.get? (live_state m) k).isSome := by
  unfold state_fields
  rw [LawfulFiniteMap.mem_dom_set, state_values_lookup]
  cases PartialMap.get? (live_state m) k <;> simp

@[rocq_alias elem_of_state_uninit_set]
theorem elem_of_state_uninit_set (m : GMap key (Option (Any.t.{g}))) (k : key) :
    state_key_encode k ∈ state_uninit_set k.scope m ↔
      PartialMap.get? (live_state m) k = none := by
  constructor
  · intro IN
    have NIN : state_key_encode k ∉ set_to_coPset (state_fields k.scope m) :=
      (CoPset.in_diff.mp IN).2
    rw [mem_set_to_coPset, elem_of_state_fields] at NIN
    cases LOOK : PartialMap.get? (live_state m) k
    · rfl
    · exact (NIN (by simp [LOOK])).elim
  · intro NONE
    apply CoPset.in_diff.mpr
    refine ⟨CoPset.mem_full, ?_⟩
    rw [mem_set_to_coPset, elem_of_state_fields]
    simp [NONE]

private theorem state_entries_filter_slice (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) (scope : String) (IN : scope ∈ S) :
    state_entries scope m =
      PartialMap.filter (fun k _ => decide (k.scope = scope)) (state_slice S m) := by
  apply ExtensionalPartialMap.equiv_iff_eq.mp
  intro k
  unfold state_entries state_slice
  simp only [LawfulPartialMap.get?_filter]
  cases LOOK : PartialMap.get? (live_state m) k with
  | none => simp [LOOK]
  | some v =>
      by_cases EQ : k.scope = scope
      · simp [LOOK, EQ, IN]
      · simp [LOOK, EQ]

@[rocq_alias state_fields_slice_ext]
theorem state_fields_slice_ext (S : GSet String)
    (m1 m2 : GMap key (Option (Any.t.{g}))) (scope : String)
    (IN : scope ∈ S) (EQ : state_slice S m1 = state_slice S m2) :
    state_fields scope m1 = state_fields scope m2 := by
  have ENTRIES : state_entries scope m1 = state_entries scope m2 := by
    rw [state_entries_filter_slice S m1 scope IN,
      state_entries_filter_slice S m2 scope IN, EQ]
  unfold state_fields state_values
  rw [ENTRIES]

@[rocq_alias state_absent_slice_ext]
theorem state_absent_slice_ext (S : GSet String)
    (m1 m2 : GMap key (Option (Any.t.{g})))
    (EQ : state_slice S m1 = state_slice S m2) :
    state_absent S m1 = state_absent S m2 := by
  funext scope
  unfold state_absent state_uninit_set
  by_cases IN : scope ∈ S
  · simp [IN, state_fields_slice_ext S m1 m2 scope IN EQ]
  · simp [IN]

@[rocq_alias state_fields_insert]
theorem state_fields_insert (m : GMap key (Option (Any.t.{g}))) (k : key)
    (v : Any.t.{g}) (scope : String) :
    state_fields scope (PartialMap.insert m k (some v)) =
      if k.scope = scope then
        {state_key_encode k} ∪ state_fields scope m
      else state_fields scope m := by
  unfold state_fields
  rw [state_values_insert]
  by_cases EQ : k.scope = scope
  · rw [ite_eq_left EQ, ite_eq_left EQ]
    apply LawfulSet.ext
    intro i
    rw [LawfulFiniteMap.mem_dom_set, LawfulSet.mem_union,
      LawfulSet.mem_singleton, LawfulFiniteMap.mem_dom_set]
    by_cases EQI : state_key_encode k = i
    · subst i
      rw [LawfulPartialMap.get?_insert_eq rfl]
      simp
    · rw [LawfulPartialMap.get?_insert_ne EQI]
      have NEQI : i ≠ state_key_encode k := fun h => EQI h.symm
      simp [NEQI]
  · rw [ite_eq_right EQ, ite_eq_right EQ]

@[rocq_alias state_absent_insert_new]
theorem state_absent_insert_new (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) (k : key) (v : Any.t.{g})
    (IN : k.scope ∈ S) (NONE : PartialMap.get? (live_state m) k = none) :
    state_absent S m =
      state_token k.scope {state_key_encode k} •
        state_absent S (PartialMap.insert m k (some v)) := by
  funext scope
  rw [discreteFunLookupOp]
  by_cases INS : scope ∈ S
  · by_cases EQ : k.scope = scope
    · subst scope
      have ABS :
          state_uninit_set k.scope (PartialMap.insert m k (some v)) =
            state_uninit_set k.scope m \ {state_key_encode k} := by
        apply CoPset.ext
        intro i
        unfold state_uninit_set
        rw [state_fields_insert, ite_eq_left rfl]
        simp only [CoPset.in_diff, mem_set_to_coPset,
          LawfulSet.mem_union, LawfulSet.mem_singleton]
        constructor
        · rintro ⟨TOP, NIN⟩
          exact ⟨⟨TOP, fun OLD => NIN (.inr OLD)⟩,
            fun EQI => NIN (.inl EQI)⟩
        · rintro ⟨⟨TOP, NIN⟩, NEQ⟩
          exact ⟨TOP, fun H => H.elim NEQ NIN⟩
      have SUB : ({state_key_encode k} : CoPset) ⊆ state_uninit_set k.scope m := by
        intro i INI
        have EQI : i = state_key_encode k := CoPset.in_singleton.mp INI
        subst i
        exact (elem_of_state_uninit_set m k).2 NONE
      unfold state_absent state_token
      rw [discreteFunLookupSingleton]
      simp only [ite_eq_left IN]
      rw [ABS]
      exact reservation_map.token_difference _ _ SUB
    · simp [state_absent, state_token, INS, EQ, state_uninit_set,
        state_fields_insert]
  · by_cases EQ : k.scope = scope
    · subst scope
      exact (INS IN).elim
    · simp [state_absent, state_token, INS, EQ]

@[rocq_alias state_absent_union]
theorem state_absent_union (S1 S2 : GSet String)
    (m : GMap key (Option (Any.t.{g}))) (DISJ : S1 ## S2) :
    state_absent (S1 ∪ S2) m = state_absent S1 m • state_absent S2 m := by
  funext scope
  by_cases IN1 : scope ∈ S1
  · by_cases IN2 : scope ∈ S2
    · exact (DISJ scope ⟨IN1, IN2⟩).elim
    · simp [state_absent, LawfulSet.mem_union, IN1, IN2]
  · by_cases IN2 : scope ∈ S2
    · simp [state_absent, LawfulSet.mem_union, IN1, IN2]
    · simp [state_absent, LawfulSet.mem_union, IN1, IN2]

@[rocq_alias state_fields_insert_existing]
theorem state_fields_insert_existing (m : GMap key (Option (Any.t.{g})))
    (k : key) (v old : Any.t.{g})
    (LOOK : PartialMap.get? (live_state m) k = some old) (scope : String) :
    state_fields scope (PartialMap.insert m k (some v)) = state_fields scope m := by
  rw [state_fields_insert]
  by_cases EQ : k.scope = scope
  · rw [ite_eq_left EQ]
    subst scope
    have IN : state_key_encode k ∈ state_fields k.scope m := by
      rw [elem_of_state_fields, LOOK]
      simp
    rw [← LawfulSet.insert_union, LawfulSet.insert_idem IN]
  · rw [ite_eq_right EQ]

@[rocq_alias state_absent_insert_existing]
theorem state_absent_insert_existing (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) (k : key) (v old : Any.t.{g})
    (LOOK : PartialMap.get? (live_state m) k = some old) :
    state_absent S (PartialMap.insert m k (some v)) = state_absent S m := by
  funext scope
  unfold state_absent state_uninit_set
  rw [state_fields_insert_existing m k v old LOOK scope]

@[rocq_alias state_absent_insert_value]
theorem state_absent_insert_value (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) (k : key) (v1 v2 : Any.t.{g}) :
    state_absent S (PartialMap.insert m k (some v1)) =
      state_absent S (PartialMap.insert m k (some v2)) := by
  funext scope
  unfold state_absent state_uninit_set
  rw [state_fields_insert, state_fields_insert]

@[rocq_alias state_present_valid]
theorem state_present_valid (m : GMap key (Option (Any.t.{g}))) :
    ✓ state_present m := by
  intro scope
  unfold state_present
  rw [reservation_map.valid_eq]
  constructor
  · intro i
    cases LOOK : PartialMap.get? (state_values scope m) i with
    | none => trivial
    | some x =>
        cases x with
        | excl v => trivial
        | invalid =>
            have BAD :=
              (GMap.lookup_kmap_Some state_key_encode state_key_encode_inj
                (Iris.Std.PartialMap.map Excl.excl (state_entries scope m)) i Excl.invalid).1 LOOK
            obtain ⟨k, _EQ, BAD⟩ := BAD
            rw [LawfulPartialMap.get?_map] at BAD
            cases ENTRY : PartialMap.get? (state_entries scope m) k <;>
              simp [ENTRY] at BAD
  · intro i
    cases LOOK : PartialMap.get? (state_values scope m) i with
    | none => exact .inl rfl
    | some x =>
        right
        intro IN
        apply (CoPset.in_diff.mp IN).2
        rw [mem_set_to_coPset]
        unfold state_fields
        rw [LawfulFiniteMap.mem_dom_set, LOOK]
        simp

@[rocq_alias reservation_map_points]
theorem reservation_map_points (sm : GMap key (Any.t.{g})) :
    ([^ Discrete.CMRA.op map] k ↦ v ∈ sm,
      reservation_map_data (A := stateV.{g}) (state_key_encode k) (Excl.excl v)) =
      (ReservationMap
        (GMap.kmap state_key_encode (Iris.Std.PartialMap.map Excl.excl sm)) Discrete.CMRA.unit :
          reservation_map stateV.{g}) := by
  apply LawfulFiniteMap.induction_on
      (P := fun sm : GMap key (Any.t.{g}) =>
        ([^ Discrete.CMRA.op map] k ↦ v ∈ sm,
          reservation_map_data (A := stateV.{g})
            (state_key_encode k) (Excl.excl v)) =
          (ReservationMap
            (GMap.kmap state_key_encode (Iris.Std.PartialMap.map Excl.excl sm)) Discrete.CMRA.unit :
              reservation_map stateV.{g}))
  · rw [BigOpM.bigOpM_empty, GMap.map_empty,
      GMap.kmap_empty state_key_encode state_key_encode_inj]
    rfl
  · intro k v sm NONE IH
    rw [BigOpM.bigOpM_insert_eq _ v NONE, GMap.map_insert,
      GMap.kmap_insert state_key_encode state_key_encode_inj, IH]
    have ENC_NONE :
        PartialMap.get?
          (GMap.kmap state_key_encode (Iris.Std.PartialMap.map Excl.excl sm))
          (state_key_encode k) = none := by
      rw [GMap.lookup_kmap state_key_encode state_key_encode_inj,
        LawfulPartialMap.get?_map, NONE]
      rfl
    apply reservation_map.ext
    · exact (GMap.insert_singleton_op _ _ _ ENC_NONE).symm
    · exact Discrete.CMRA.unit_left_id

@[rocq_alias state_slice_scope]
theorem state_slice_scope (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) (scope : String) :
    PartialMap.filter (fun k _ => decide (k.scope = scope)) (state_slice S m) =
      if scope ∈ S then state_entries scope m else ∅ := by
  apply ExtensionalPartialMap.equiv_iff_eq.mp
  intro k
  rw [LawfulPartialMap.get?_filter, state_slice_lookup]
  by_cases IN : scope ∈ S
  · rw [ite_eq_left IN]
    unfold state_entries
    rw [LawfulPartialMap.get?_filter, live_state_lookup]
    cases LOOK : (PartialMap.get? m k).join with
    | none => simp [LOOK]
    | some v =>
        by_cases EQ : k.scope = scope
        · simp [LOOK, EQ, IN]
        · simp [LOOK, EQ]
  · rw [ite_eq_right IN, GMap.lookup_gmap_empty]
    cases LOOK : (PartialMap.get? m k).join with
    | none => simp [LOOK]
    | some v =>
        by_cases EQ : k.scope = scope
        · subst scope
          simp [LOOK, IN]
        · simp [LOOK, EQ]

@[rocq_alias state_points_filter]
theorem state_points_filter (sm : GMap key (Any.t.{g})) (scope : String) :
    ([^ Discrete.CMRA.op map] k ↦ v ∈ sm,
      if k.scope = scope then
        reservation_map_data (A := stateV.{g})
          (state_key_encode k) (Excl.excl v)
      else Discrete.CMRA.unit) =
    ([^ Discrete.CMRA.op map] k ↦ v ∈
      PartialMap.filter (fun k _ => decide (k.scope = scope)) sm,
      reservation_map_data (A := stateV.{g})
        (state_key_encode k) (Excl.excl v)) := by
  simpa using
    (BigOpM.bigOpM_filter_eq
      (fun k (_ : Any.t.{g}) => decide (k.scope = scope))
      (fun k v => reservation_map_data (A := stateV.{g})
        (state_key_encode k) (Excl.excl v)) sm).symm

@[rocq_alias state_points_lookup]
theorem state_points_lookup (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) (scope : String) :
    state_points S m scope =
      if scope ∈ S then
        (ReservationMap (state_values scope m) Discrete.CMRA.unit :
          reservation_map stateV.{g})
      else Discrete.CMRA.unit := by
  unfold state_points
  rw [Iris.Discrete.Algebra.bigOpM_hom
    (op₁ := Discrete.CMRA.op (α := stateF.{g}))
    (op₂ := Discrete.CMRA.op (α := reservation_map stateV.{g}))
    (unit₁ := Discrete.CMRA.unit (α := stateF.{g}))
    (unit₂ := Discrete.CMRA.unit (α := reservation_map stateV.{g}))
    (f := fun f : stateF.{g} => f scope)
    (fun k v => state_data k v) (state_slice S m)]
  calc
    ([^ Discrete.CMRA.op map] k ↦ v ∈ state_slice S m, state_data k v scope) =
        ([^ Discrete.CMRA.op map] k ↦ v ∈ state_slice S m,
          if k.scope = scope then
            reservation_map_data (A := stateV.{g})
              (state_key_encode k) (Excl.excl v)
          else Discrete.CMRA.unit) := by
            apply BigOpM.bigOpM_eq
            intro k v _LOOK
            exact state_data_lookup k v scope
    _ = ([^ Discrete.CMRA.op map] k ↦ v ∈
          PartialMap.filter (fun k _ => decide (k.scope = scope))
            (state_slice S m),
          reservation_map_data (A := stateV.{g})
            (state_key_encode k) (Excl.excl v)) :=
      state_points_filter (state_slice S m) scope
    _ = if scope ∈ S then
          (ReservationMap (state_values scope m) Discrete.CMRA.unit :
            reservation_map stateV.{g})
        else Discrete.CMRA.unit := by
      rw [state_slice_scope]
      by_cases IN : scope ∈ S
      · rw [ite_eq_left IN, ite_eq_left IN]
        simpa [state_values] using reservation_map_points (state_entries scope m)
      · rw [ite_eq_right IN, ite_eq_right IN]
        rfl

@[rocq_alias state_fragment_points]
theorem state_fragment_points (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) :
    state_fragment S m = state_points S m • state_absent S m := by
  funext scope
  rw [discreteFunLookupOp, state_points_lookup]
  by_cases IN : scope ∈ S
  · simp only [state_fragment, state_absent, state_present, ite_eq_left IN]
    apply reservation_map.ext
    · exact (Discrete.CMRA.unit_right_id _).symm
    · exact Discrete.CMRA.unit_left_id.symm
  · simp [state_fragment, state_absent, IN]

@[rocq_alias state_fragment_included]
theorem state_fragment_included (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) :
    state_fragment S m ≼ state_present m := by
  refine ⟨state_fragment_rest S m, ?_⟩
  funext scope
  rw [discreteFunLookupOp]
  by_cases IN : scope ∈ S
  · simp [state_fragment, state_fragment_rest, IN]
  · simp [state_fragment, state_fragment_rest, IN]

@[rocq_alias reservation_map_replace_local_update]
theorem reservation_map_replace_local_update
    (values : GMap Pos stateV.{g}) (E : CoPset) (i : Pos)
    (v vn : Any.t.{g})
    (LOOK : PartialMap.get? values i = some (Excl.excl v)) :
    ((ReservationMap values (DisjointLeibnizSet.valid E) :
        reservation_map stateV.{g}),
      reservation_map_data (A := stateV.{g}) i (Excl.excl v)) ~l~>₀
    ((ReservationMap
        (PartialMap.insert values i (Excl.excl vn))
        (DisjointLeibnizSet.valid E) : reservation_map stateV.{g}),
      reservation_map_data (A := stateV.{g}) i (Excl.excl vn)) := by
  apply Discrete.local_update_unital.mpr
  intro z VALID EQ
  rcases z with ⟨frame, token⟩
  cases token with
  | error =>
      have EQE := congrArg
        (fun x : reservation_map stateV.{g} => x.reservation_map_token_proj) EQ
      change DisjointLeibnizSet.valid E =
        (DisjointLeibnizSet.valid ∅ : DisjointLeibnizSet CoPset) •
          DisjointLeibnizSet.error at EQE
      have HTOKEN :
          (DisjointLeibnizSet.valid ∅ : DisjointLeibnizSet CoPset) •
              DisjointLeibnizSet.error = DisjointLeibnizSet.error :=
        Discrete.CMRA.unit_left_id
      rw [HTOKEN] at EQE
      cases EQE
  | valid Ef =>
      have EQm := congrArg
        (fun x : reservation_map stateV.{g} => x.reservation_map_data_proj) EQ
      have EQE := congrArg
        (fun x : reservation_map stateV.{g} => x.reservation_map_token_proj) EQ
      change values =
        (PartialMap.singleton i (Excl.excl v) : GMap Pos stateV.{g}) • frame at EQm
      change DisjointLeibnizSet.valid E =
        (DisjointLeibnizSet.valid ∅ : DisjointLeibnizSet CoPset) •
          DisjointLeibnizSet.valid Ef at EQE
      have HTOKEN :
          (DisjointLeibnizSet.valid ∅ : DisjointLeibnizSet CoPset) •
              DisjointLeibnizSet.valid Ef = DisjointLeibnizSet.valid Ef :=
        Discrete.CMRA.unit_left_id
      rw [HTOKEN] at EQE
      rw [reservation_map.valid_eq] at VALID
      obtain ⟨VALID, DISJ⟩ := VALID
      change ✓ values at VALID
      change ∀ j, PartialMap.get? values j = none ∨ j ∉ E at DISJ
      have NONE : PartialMap.get? frame i = none := by
        cases FRAME : PartialMap.get? frame i with
        | none => rfl
        | some x =>
            have BAD := VALID i
            rw [EQm, GMap.lookup_op_eq,
              LawfulPartialMap.get?_singleton_eq rfl, FRAME] at BAD
            cases x <;> exact BAD.elim
      constructor
      · rw [reservation_map.valid_eq]
        constructor
        · intro j
          by_cases NEQ : i = j
          · subst j
            rw [LawfulPartialMap.get?_insert_eq rfl]
            trivial
          · rw [LawfulPartialMap.get?_insert_ne NEQ]
            exact VALID j
        · intro j
          by_cases NEQ : i = j
          · subst j
            right
            cases DISJ i with
            | inl ABSENT => rw [LOOK] at ABSENT; cases ABSENT
            | inr NIN => exact NIN
          · rw [LawfulPartialMap.get?_insert_ne NEQ]
            exact DISJ j
      · apply reservation_map.ext
        · change PartialMap.insert values i (Excl.excl vn) =
            (PartialMap.singleton i (Excl.excl vn) : GMap Pos stateV.{g}) • frame
          apply GMap.ext
          intro j
          by_cases NEQ : i = j
          · subst j
            rw [LawfulPartialMap.get?_insert_eq rfl, GMap.lookup_op_eq,
              LawfulPartialMap.get?_singleton_eq rfl, NONE]
            rfl
          · have EQmj := congrArg (fun m => PartialMap.get? m j) EQm
            change PartialMap.get? values j =
              PartialMap.get?
                ((PartialMap.singleton i (Excl.excl v) : GMap Pos stateV.{g}) • frame) j
              at EQmj
            rw [GMap.lookup_op_eq,
              LawfulPartialMap.get?_singleton_ne NEQ] at EQmj
            rw [LawfulPartialMap.get?_insert_ne NEQ, GMap.lookup_op_eq,
              LawfulPartialMap.get?_singleton_ne NEQ]
            exact EQmj
        · change DisjointLeibnizSet.valid E =
            (DisjointLeibnizSet.valid ∅ : DisjointLeibnizSet CoPset) •
              DisjointLeibnizSet.valid Ef
          exact EQE.trans HTOKEN.symm

@[rocq_alias reservation_map_insert_local_update]
theorem reservation_map_insert_local_update
    (values : GMap Pos stateV.{g}) (E : CoPset) (i : Pos) (v : Any.t.{g})
    (IN : i ∈ E) :
    ((ReservationMap values (DisjointLeibnizSet.valid E) :
        reservation_map stateV.{g}),
      reservation_map_token (A := stateV.{g}) {i}) ~l~>₀
    ((ReservationMap
        (PartialMap.insert values i (Excl.excl v))
        (DisjointLeibnizSet.valid (E \ {i})) : reservation_map stateV.{g}),
      reservation_map_data (A := stateV.{g}) i (Excl.excl v)) := by
  apply Discrete.local_update_unital.mpr
  intro z VALID EQ
  rcases z with ⟨frame, token⟩
  cases token with
  | error =>
      have EQE := congrArg
        (fun x : reservation_map stateV.{g} => x.reservation_map_token_proj) EQ
      change DisjointLeibnizSet.valid E =
        DisjointLeibnizSet.valid ({i} : CoPset) • DisjointLeibnizSet.error at EQE
      have HERROR :
          (DisjointLeibnizSet.valid {i} : DisjointLeibnizSet CoPset) •
              DisjointLeibnizSet.error = DisjointLeibnizSet.error := rfl
      rw [HERROR] at EQE
      cases EQE
  | valid Ef =>
      have EQm := congrArg
        (fun x : reservation_map stateV.{g} => x.reservation_map_data_proj) EQ
      have EQE := congrArg
        (fun x : reservation_map stateV.{g} => x.reservation_map_token_proj) EQ
      change values = (PartialMap.empty : GMap Pos stateV.{g}) • frame at EQm
      have HUNIT : (PartialMap.empty : GMap Pos stateV.{g}) • frame = frame :=
        Discrete.CMRA.unit_left_id
      rw [HUNIT] at EQm
      change DisjointLeibnizSet.valid E =
        DisjointLeibnizSet.valid ({i} : CoPset) •
          DisjointLeibnizSet.valid Ef at EQE
      have OPVALID :
          ✓ ((DisjointLeibnizSet.valid {i} : DisjointLeibnizSet CoPset) •
            DisjointLeibnizSet.valid Ef) := by
        rw [← EQE]
        trivial
      have DISJE : ({i} : CoPset) ## Ef :=
        DisjointLeibnizSet.valid_op_iff_disj.mp OPVALID
      rw [DisjointLeibnizSet.disj_op_union DISJE] at EQE
      have E_EQ : E = ({i} : CoPset) ∪ Ef := by
        cases EQE
        rfl
      rw [reservation_map.valid_eq] at VALID
      obtain ⟨VALID, DISJ⟩ := VALID
      change ✓ values at VALID
      change ∀ j, PartialMap.get? values j = none ∨ j ∉ E at DISJ
      have VALUES_NONE : PartialMap.get? values i = none :=
        (DISJ i).resolve_right fun NIN => NIN IN
      have NONE : PartialMap.get? frame i = none := by
        rw [← EQm]
        exact VALUES_NONE
      have REST : E \ {i} = Ef := by
        apply CoPset.ext
        intro j
        constructor
        · intro H
          obtain ⟨HE, HNIN⟩ := CoPset.in_diff.mp H
          rw [E_EQ] at HE
          cases CoPset.in_union.mp HE with
          | inl HI => exact (HNIN HI).elim
          | inr HEf => exact HEf
        · intro HEf
          apply CoPset.in_diff.mpr
          refine ⟨?_, ?_⟩
          · rw [E_EQ]
            exact CoPset.in_union.mpr (.inr HEf)
          · intro HI
            exact DISJE j ⟨HI, HEf⟩
      constructor
      · rw [reservation_map.valid_eq]
        constructor
        · intro j
          by_cases NEQ : i = j
          · subst j
            rw [LawfulPartialMap.get?_insert_eq rfl]
            trivial
          · rw [LawfulPartialMap.get?_insert_ne NEQ]
            exact VALID j
        · intro j
          by_cases NEQ : i = j
          · subst j
            right
            intro H
            exact (CoPset.in_diff.mp H).2 (CoPset.in_singleton.mpr rfl)
          · rw [LawfulPartialMap.get?_insert_ne NEQ]
            cases DISJ j with
            | inl ABSENT => exact .inl ABSENT
            | inr NIN =>
                exact .inr fun H => NIN (CoPset.in_diff.mp H).1
      · apply reservation_map.ext
        · change PartialMap.insert values i (Excl.excl v) =
            (PartialMap.singleton i (Excl.excl v) : GMap Pos stateV.{g}) • frame
          rw [EQm]
          exact GMap.insert_singleton_op frame i (Excl.excl v) NONE
        · change DisjointLeibnizSet.valid (E \ {i}) =
            (DisjointLeibnizSet.valid ∅ : DisjointLeibnizSet CoPset) •
              DisjointLeibnizSet.valid Ef
          rw [REST]
          exact Discrete.CMRA.unit_left_id.symm

@[rocq_alias state_present_update_local]
theorem state_present_update_local
    (m : GMap key (Option (Any.t.{g}))) (k : key) (v vn : Any.t.{g})
    (LOOK : PartialMap.get? (live_state m) k = some v) :
    (state_present m, state_data k v) ~l~>₀
      (state_present (PartialMap.insert m k (some vn)), state_data k vn) := by
  apply discreteFunLocalUpdate
  intro scope
  unfold state_present state_data
  by_cases EQ : k.scope = scope
  · subst scope
    rw [discreteFunLookupSingleton, discreteFunLookupSingleton,
      state_values_insert, ite_eq_left rfl]
    unfold state_uninit_set
    rw [state_fields_insert_existing m k vn v LOOK k.scope]
    apply reservation_map_replace_local_update
    rw [state_values_lookup, LOOK]
    rfl
  · rw [discreteFunLookupSingleton_ne _ EQ,
      discreteFunLookupSingleton_ne _ EQ,
      state_values_insert, ite_eq_right EQ]
    unfold state_uninit_set
    rw [state_fields_insert_existing m k vn v LOOK scope]
    exact LocalUpdate.id _

@[rocq_alias state_present_insert_local]
theorem state_present_insert_local
    (m : GMap key (Option (Any.t.{g}))) (k : key) (v : Any.t.{g})
    (NONE : PartialMap.get? (live_state m) k = none) :
    (state_present m, state_token k.scope {state_key_encode k}) ~l~>₀
      (state_present (PartialMap.insert m k (some v)), state_data k v) := by
  apply discreteFunLocalUpdate
  intro scope
  unfold state_present state_token state_data
  by_cases EQ : k.scope = scope
  · subst scope
    rw [discreteFunLookupSingleton, discreteFunLookupSingleton,
      state_values_insert, ite_eq_left rfl]
    have ABS :
        state_uninit_set k.scope (PartialMap.insert m k (some v)) =
          state_uninit_set k.scope m \ {state_key_encode k} := by
      apply CoPset.ext
      intro i
      unfold state_uninit_set
      rw [state_fields_insert, ite_eq_left rfl]
      simp only [CoPset.in_diff, mem_set_to_coPset,
        LawfulSet.mem_union, LawfulSet.mem_singleton]
      constructor
      · rintro ⟨TOP, NIN⟩
        exact ⟨⟨TOP, fun OLD => NIN (.inr OLD)⟩,
          fun EQI => NIN (.inl EQI)⟩
      · rintro ⟨⟨TOP, NIN⟩, NEQ⟩
        exact ⟨TOP, fun H => H.elim NEQ NIN⟩
    rw [ABS]
    apply reservation_map_insert_local_update
    exact (elem_of_state_uninit_set m k).2 NONE
  · rw [discreteFunLookupSingleton_ne _ EQ,
      discreteFunLookupSingleton_ne _ EQ,
      state_values_insert, ite_eq_right EQ]
    unfold state_uninit_set
    rw [state_fields_insert, ite_eq_right EQ]
    exact LocalUpdate.id _

@[rocq_alias state_present_data_lookup]
theorem state_present_data_lookup
    (m : GMap key (Option (Any.t.{g}))) (k : key) (v : Any.t.{g})
    (VALID :
      ✓ (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present m) •
        Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_data k v))) :
    PartialMap.get? (live_state m) k = some v := by
  obtain ⟨INCL, _VALID⟩ := Discrete.Auth.both_valid_discrete.mp VALID
  have INCL_SCOPE :=
    discreteFunIncludedSpec1 (state_data k v) (state_present m) k.scope INCL
  unfold state_data at INCL_SCOPE
  rw [discreteFunLookupSingleton] at INCL_SCOPE
  unfold state_present at INCL_SCOPE
  rw [reservation_map.included] at INCL_SCOPE
  obtain ⟨DATA, _TOKEN⟩ := INCL_SCOPE
  have VALUES_VALID : ✓ state_values k.scope m := by
    have VALID_PRESENT := state_present_valid m
    have VALID_SCOPE := VALID_PRESENT k.scope
    unfold state_present at VALID_SCOPE
    rw [reservation_map.valid_eq] at VALID_SCOPE
    exact VALID_SCOPE.1
  change (PartialMap.singleton (state_key_encode k) (Excl.excl v) :
      GMap Pos stateV.{g}) ≼ state_values k.scope m at DATA
  have DATA_LOOK :=
    (GMap.singleton_included_exclusive_l VALUES_VALID).mp DATA
  rw [state_values_lookup] at DATA_LOOK
  cases LIVE : PartialMap.get? (live_state m) k with
  | none =>
      rw [LIVE] at DATA_LOOK
      cases DATA_LOOK
  | some w =>
      rw [LIVE] at DATA_LOOK
      cases DATA_LOOK
      rfl

@[rocq_alias state_present_uninit_lookup]
theorem state_present_uninit_lookup
    (m : GMap key (Option (Any.t.{g}))) (k : key)
    (VALID :
      ✓ (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present m) •
        Discrete.Auth.frag (F := Iris.Discrete.PNat)
          (state_token k.scope {state_key_encode k}))) :
    PartialMap.get? (live_state m) k = none := by
  obtain ⟨INCL, _VALID⟩ := Discrete.Auth.both_valid_discrete.mp VALID
  have INCL_SCOPE :=
    discreteFunIncludedSpec1
      (state_token k.scope {state_key_encode k}) (state_present m) k.scope INCL
  unfold state_token at INCL_SCOPE
  rw [discreteFunLookupSingleton] at INCL_SCOPE
  unfold state_present at INCL_SCOPE
  rw [reservation_map.included] at INCL_SCOPE
  obtain ⟨_DATA, TOKEN⟩ := INCL_SCOPE
  change DisjointLeibnizSet.valid ({state_key_encode k} : CoPset) ≼
    DisjointLeibnizSet.valid (state_uninit_set k.scope m) at TOKEN
  have SUB := (coPset_disj_included _ _).mp TOKEN
  apply (elem_of_state_uninit_set m k).mp
  exact SUB _ (CoPset.in_singleton.mpr rfl)

private theorem state_points_sep (γ : GName) (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) :
    (own γ (Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_points S m)) : iProp «Σ») ⊢
      Iris.BI.bigSepM
        (fun k v => own γ (Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_data k v)))
        (state_slice S m) := by
  unfold state_points
  rw [Discrete.Auth.bigOpM_frag]
  exact big_opM_own_1 γ _ _

@[rocq_alias SI_tgt_lookup]
theorem SI_tgt_lookup (m : GMap key (Option (Any.t.{g})))
    (k : key) (v : Any.t.{g}) :
    ⊢@{iProp «Σ»} iprop(SI_tgt m -∗ points_to_tgt k v -∗
      ⌜PartialMap.get? m k = some (some v)⌝) := by
  iintro AUTH PT
  icombine AUTH PT gives %VALID
  have LIVE := state_present_data_lookup m k v VALID
  ipure_intro
  rw [live_state_lookup] at LIVE
  cases LOOK : PartialMap.get? m k with
  | none =>
      rw [LOOK] at LIVE
      cases LIVE
  | some ov =>
      cases ov with
      | none =>
          rw [LOOK] at LIVE
          cases LIVE
      | some w =>
          rw [LOOK] at LIVE
          cases LIVE
          rfl

@[rocq_alias SI_src_lookup]
theorem SI_src_lookup (m : GMap key (Option (Any.t.{g})))
    (k : key) (v : Any.t.{g}) :
    ⊢@{iProp «Σ»} iprop(SI_src m -∗ points_to_src k v -∗
      ⌜PartialMap.get? m k = some (some v)⌝) := by
  iintro AUTH PT
  icombine AUTH PT gives %VALID
  have LIVE := state_present_data_lookup m k v VALID
  ipure_intro
  rw [live_state_lookup] at LIVE
  cases LOOK : PartialMap.get? m k with
  | none =>
      rw [LOOK] at LIVE
      cases LIVE
  | some ov =>
      cases ov with
      | none =>
          rw [LOOK] at LIVE
          cases LIVE
      | some w =>
          rw [LOOK] at LIVE
          cases LIVE
          rfl

@[rocq_alias uninit_tgt_scope_split]
theorem uninit_tgt_scope_split (scope : String) (E : CoPset) (i : Pos)
    (IN : i ∈ E) :
    (uninit_tgt_scope scope E : iProp «Σ») ⊣⊢
      iprop(uninit_tgt_scope scope {i} ∗
        uninit_tgt_scope scope (E \ {i})) := by
  have SUB : ({i} : CoPset) ⊆ E := by
    intro j H
    have EQ : j = i := CoPset.in_singleton.mp H
    subst j
    exact IN
  unfold uninit_tgt_scope state_token
  rw [← own_op, ← Discrete.Auth.frag_op, discreteFunSingletonOp,
    ← reservation_map.token_difference ({i} : CoPset) E SUB]
  exact .rfl

@[rocq_alias uninit_src_scope_split]
theorem uninit_src_scope_split (scope : String) (E : CoPset) (i : Pos)
    (IN : i ∈ E) :
    (uninit_src_scope scope E : iProp «Σ») ⊣⊢
      iprop(uninit_src_scope scope {i} ∗
        uninit_src_scope scope (E \ {i})) := by
  have SUB : ({i} : CoPset) ⊆ E := by
    intro j H
    have EQ : j = i := CoPset.in_singleton.mp H
    subst j
    exact IN
  unfold uninit_src_scope state_token
  rw [← own_op, ← Discrete.Auth.frag_op, discreteFunSingletonOp,
    ← reservation_map.token_difference ({i} : CoPset) E SUB]
  exact .rfl

@[rocq_alias SI_tgt_update]
theorem SI_tgt_update (m : GMap key (Option (Any.t.{g})))
    (k : key) (v v' : Any.t.{g}) :
    ⊢@{iProp «Σ»} iprop(SI_tgt m -∗ points_to_tgt k v ==∗
      SI_tgt (PartialMap.insert m k (some v')) ∗ points_to_tgt k v') := by
  iintro AUTH PT
  icombine AUTH PT gives %VALID
  have LIVE := state_present_data_lookup m k v VALID
  iunfold SI_tgt in AUTH
  iunfold points_to_tgt in PT
  ihave STATE : (own (stateGS.name_tgt «Σ»)
      (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present m) •
        Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_data k v)) : iProp «Σ») $$ [AUTH PT]
  · iapply (BIBase.Entails.of_eq (own_op (stateGS.name_tgt «Σ»)
      (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present m))
      (Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_data k v))).symm)
    isplitl [AUTH]
    · iexact AUTH
    · iexact PT
  imod (own_update («Σ» := «Σ») (stateGS.name_tgt «Σ»)
    (Discrete.Auth.auth_update (F := Iris.Discrete.PNat)
      (state_present_update_local m k v v' LIVE))) $$ STATE with STATE
  ieval (rewrite [own_op]) in STATE
  icases STATE with ⟨AUTH, PT⟩
  imodintro
  iframe

@[rocq_alias SI_src_update]
theorem SI_src_update (m : GMap key (Option (Any.t.{g})))
    (k : key) (v v' : Any.t.{g}) :
    ⊢@{iProp «Σ»} iprop(SI_src m -∗ points_to_src k v ==∗
      SI_src (PartialMap.insert m k (some v')) ∗ points_to_src k v') := by
  iintro AUTH PT
  icombine AUTH PT gives %VALID
  have LIVE := state_present_data_lookup m k v VALID
  iunfold SI_src in AUTH
  iunfold points_to_src in PT
  ihave STATE : (own (stateGS.name_src «Σ»)
      (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present m) •
        Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_data k v)) : iProp «Σ») $$ [AUTH PT]
  · iapply (BIBase.Entails.of_eq (own_op (stateGS.name_src «Σ»)
      (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present m))
      (Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_data k v))).symm)
    isplitl [AUTH]
    · iexact AUTH
    · iexact PT
  imod (own_update («Σ» := «Σ») (stateGS.name_src «Σ»)
    (Discrete.Auth.auth_update (F := Iris.Discrete.PNat)
      (state_present_update_local m k v v' LIVE))) $$ STATE with STATE
  ieval (rewrite [own_op]) in STATE
  icases STATE with ⟨AUTH, PT⟩
  imodintro
  iframe

@[rocq_alias SI_tgt_insert]
theorem SI_tgt_insert (m : GMap key (Option (Any.t.{g})))
    (k : key) (v : Any.t.{g}) (NONE : PartialMap.get? m k = none) :
    ⊢@{iProp «Σ»} iprop(SI_tgt m -∗ uninit_tgt k ==∗
      SI_tgt (PartialMap.insert m k (some v)) ∗ points_to_tgt k v) := by
  iintro AUTH UNINIT
  have LIVE : PartialMap.get? (live_state m) k = none := by
    rw [live_state_lookup, NONE]
    rfl
  iunfold SI_tgt in AUTH
  iunfold uninit_tgt, uninit_tgt_scope in UNINIT
  ihave STATE : (own (stateGS.name_tgt «Σ»)
      (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present m) •
        Discrete.Auth.frag (F := Iris.Discrete.PNat)
          (state_token k.scope {state_key_encode k})) : iProp «Σ») $$ [AUTH UNINIT]
  · iapply (BIBase.Entails.of_eq (own_op (stateGS.name_tgt «Σ»)
      (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present m))
      (Discrete.Auth.frag (F := Iris.Discrete.PNat)
        (state_token k.scope {state_key_encode k}))).symm)
    isplitl [AUTH]
    · iexact AUTH
    · iexact UNINIT
  imod (own_update («Σ» := «Σ») (stateGS.name_tgt «Σ»)
    (Discrete.Auth.auth_update (F := Iris.Discrete.PNat)
      (state_present_insert_local m k v LIVE))) $$ STATE with STATE
  ieval (rewrite [own_op]) in STATE
  icases STATE with ⟨AUTH, PT⟩
  imodintro
  iframe

@[rocq_alias SI_src_insert]
theorem SI_src_insert (m : GMap key (Option (Any.t.{g})))
    (k : key) (v : Any.t.{g}) (NONE : PartialMap.get? m k = none) :
    ⊢@{iProp «Σ»} iprop(SI_src m -∗ uninit_src k ==∗
      SI_src (PartialMap.insert m k (some v)) ∗ points_to_src k v) := by
  iintro AUTH UNINIT
  have LIVE : PartialMap.get? (live_state m) k = none := by
    rw [live_state_lookup, NONE]
    rfl
  iunfold SI_src in AUTH
  iunfold uninit_src, uninit_src_scope in UNINIT
  ihave STATE : (own (stateGS.name_src «Σ»)
      (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present m) •
        Discrete.Auth.frag (F := Iris.Discrete.PNat)
          (state_token k.scope {state_key_encode k})) : iProp «Σ») $$ [AUTH UNINIT]
  · iapply (BIBase.Entails.of_eq (own_op (stateGS.name_src «Σ»)
      (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present m))
      (Discrete.Auth.frag (F := Iris.Discrete.PNat)
        (state_token k.scope {state_key_encode k}))).symm)
    isplitl [AUTH]
    · iexact AUTH
    · iexact UNINIT
  imod (own_update («Σ» := «Σ») (stateGS.name_src «Σ»)
    (Discrete.Auth.auth_update (F := Iris.Discrete.PNat)
      (state_present_insert_local m k v LIVE))) $$ STATE with STATE
  ieval (rewrite [own_op]) in STATE
  icases STATE with ⟨AUTH, PT⟩
  imodintro
  iframe

@[rocq_alias SI_tgt_uninit_lookup]
theorem SI_tgt_uninit_lookup (m : GMap key (Option (Any.t.{g}))) (k : key) :
    ⊢@{iProp «Σ»} iprop(SI_tgt m -∗ uninit_tgt k -∗
      ⌜(PartialMap.get? m k).join = none⌝) := by
  iintro AUTH UNINIT
  iunfold SI_tgt in AUTH
  iunfold uninit_tgt, uninit_tgt_scope in UNINIT
  ihave %VALID : iprop(⌜✓ (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present m) •
      Discrete.Auth.frag (F := Iris.Discrete.PNat)
        (state_token k.scope {state_key_encode k}))⌝) $$ [AUTH UNINIT]
  · iapply (own_valid_2 (stateGS.name_tgt «Σ»)
      (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present m))
      (Discrete.Auth.frag (F := Iris.Discrete.PNat)
        (state_token k.scope {state_key_encode k})))
    isplitl [AUTH]
    · iexact AUTH
    · iexact UNINIT
  ipure_intro
  rw [← live_state_lookup]
  exact state_present_uninit_lookup m k VALID

@[rocq_alias SI_src_uninit_lookup]
theorem SI_src_uninit_lookup (m : GMap key (Option (Any.t.{g}))) (k : key) :
    ⊢@{iProp «Σ»} iprop(SI_src m -∗ uninit_src k -∗
      ⌜(PartialMap.get? m k).join = none⌝) := by
  iintro AUTH UNINIT
  iunfold SI_src in AUTH
  iunfold uninit_src, uninit_src_scope in UNINIT
  ihave %VALID : iprop(⌜✓ (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present m) •
      Discrete.Auth.frag (F := Iris.Discrete.PNat)
        (state_token k.scope {state_key_encode k}))⌝) $$ [AUTH UNINIT]
  · iapply (own_valid_2 (stateGS.name_src «Σ»)
      (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present m))
      (Discrete.Auth.frag (F := Iris.Discrete.PNat)
        (state_token k.scope {state_key_encode k})))
    isplitl [AUTH]
    · iexact AUTH
    · iexact UNINIT
  ipure_intro
  rw [← live_state_lookup]
  exact state_present_uninit_lookup m k VALID

end BASIC_LEMMAS

section INIT_LAWS

variable {«Σ» : GRA.{g+1}} [STATE : stateGS «Σ»]

@[rocq_alias state_init_tgt_ext]
theorem state_init_tgt_ext (S : GSet String)
    (m1 m2 : GMap key (Option (Any.t.{g})))
    (EQ : state_slice S m1 = state_slice S m2) :
    state_init_tgt S m1 STATE ⊣⊢ state_init_tgt S m2 STATE := by
  dsimp only [state_init_tgt]
  rw [EQ, state_absent_slice_ext S m1 m2 EQ]
  exact .rfl

@[rocq_alias state_init_src_ext]
theorem state_init_src_ext (S : GSet String)
    (m1 m2 : GMap key (Option (Any.t.{g})))
    (EQ : state_slice S m1 = state_slice S m2) :
    state_init_src S m1 STATE ⊣⊢ state_init_src S m2 STATE := by
  dsimp only [state_init_src]
  rw [EQ, state_absent_slice_ext S m1 m2 EQ]
  exact .rfl

@[rocq_alias state_init_tgt_union]
theorem state_init_tgt_union (S1 S2 : GSet String)
    (m : GMap key (Option (Any.t.{g}))) (DISJ : S1 ## S2) :
    state_init_tgt (S1 ∪ S2) m STATE ⊣⊢
      iprop(state_init_tgt S1 m STATE ∗ state_init_tgt S2 m STATE) := by
  dsimp only [state_init_tgt]
  rw [state_slice_union, state_absent_union S1 S2 m DISJ,
    Discrete.Auth.frag_op]
  isplit
  · iintro ⟨PTS, ABS⟩
    ihave PTS' : iprop(
        Iris.BI.bigSepM (fun k v => points_to_tgt k v) (state_slice S1 m) ∗
        Iris.BI.bigSepM (fun k v => points_to_tgt k v) (state_slice S2 m)) $$ [PTS]
    · iapply (Iris.BI.BigSepM.bigSepM_union
        (state_slice_disjoint S1 S2 m DISJ)).1
      iexact PTS
    icases PTS' with ⟨P1, P2⟩
    ieval (rewrite [own_op]) in ABS
    icases ABS with ⟨A1, A2⟩
    isplitl [P1 A1] <;> iframe
  · iintro ⟨⟨P1, A1⟩, ⟨P2, A2⟩⟩
    isplitl [P1 P2]
    · iapply (Iris.BI.BigSepM.bigSepM_union
        (state_slice_disjoint S1 S2 m DISJ)).2
      iframe
    · ieval (rewrite [own_op])
      iframe

@[rocq_alias state_init_src_union]
theorem state_init_src_union (S1 S2 : GSet String)
    (m : GMap key (Option (Any.t.{g}))) (DISJ : S1 ## S2) :
    state_init_src (S1 ∪ S2) m STATE ⊣⊢
      iprop(state_init_src S1 m STATE ∗ state_init_src S2 m STATE) := by
  dsimp only [state_init_src]
  rw [state_slice_union, state_absent_union S1 S2 m DISJ,
    Discrete.Auth.frag_op]
  isplit
  · iintro ⟨PTS, ABS⟩
    ihave PTS' : iprop(
        Iris.BI.bigSepM (fun k v => points_to_src k v) (state_slice S1 m) ∗
        Iris.BI.bigSepM (fun k v => points_to_src k v) (state_slice S2 m)) $$ [PTS]
    · iapply (Iris.BI.BigSepM.bigSepM_union
        (state_slice_disjoint S1 S2 m DISJ)).1
      iexact PTS
    icases PTS' with ⟨P1, P2⟩
    ieval (rewrite [own_op]) in ABS
    icases ABS with ⟨A1, A2⟩
    isplitl [P1 A1] <;> iframe
  · iintro ⟨⟨P1, A1⟩, ⟨P2, A2⟩⟩
    isplitl [P1 P2]
    · iapply (Iris.BI.BigSepM.bigSepM_union
        (state_slice_disjoint S1 S2 m DISJ)).2
      iframe
    · ieval (rewrite [own_op])
      iframe

end INIT_LAWS

section INIT_ACCESS

variable {«Σ» : GRA.{g+1}} [STATE : stateGS «Σ»]

@[rocq_alias state_init_tgt_acc]
theorem state_init_tgt_acc (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) (k : key) (SCOPE : k.scope ∈ S) :
    state_init_tgt S m STATE ⊢ iprop(
      ∃ ov, ⌜ov = (PartialMap.get? m k).join⌝ ∗ state_cell_tgt k ov ∗
        (∀ ov', ⌜state_cell_transition ov ov'⌝ -∗
          state_cell_tgt k ov' -∗
          state_init_tgt S (set_state_cell k ov' m) STATE)) := by
  dsimp only [state_init_tgt]
  iintro ⟨PTS, ABS⟩
  cases LOOK : PartialMap.get? (live_state m) k with
  | some v =>
      have SL : PartialMap.get? (state_slice S m) k = some v := by
        rw [state_slice_lookup_in S m k SCOPE, ← live_state_lookup, LOOK]
      ihave ⟨PT, PTS⟩ : iprop(
          points_to_tgt k v ∗
            Iris.BI.bigSepM (fun k v => points_to_tgt k v)
              (PartialMap.delete (state_slice S m) k)) $$ [PTS]
      · iapply (Iris.BI.BigSepM.bigSepM_delete SL).1
        iexact PTS
      iexists some v
      isplitl []
      · ipure_intro
        rw [← live_state_lookup, LOOK]
      isplitl [PT]
      · iexact PT
      · iintro %ov' %TRANS CELL
        cases ov' with
        | some v' =>
            ieval (simp only [set_state_cell])
            ieval (rewrite [state_slice_insert S m k v' SCOPE])
            isplitl [CELL PTS]
            · iapply (Iris.BI.BigSepM.bigSepM_insert_delete).2
              iframe
            · ieval (rewrite [state_absent_insert_existing S m k v' v LOOK])
              iexact ABS
        | none =>
            simp [state_cell_transition] at TRANS
  | none =>
      have SL : PartialMap.get? (state_slice S m) k = none := by
        rw [state_slice_lookup_in S m k SCOPE, ← live_state_lookup, LOOK]
      let tt : Any.t.{g} :=
        Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())
      ieval (rewrite [state_absent_insert_new S m k tt SCOPE LOOK,
        Discrete.Auth.frag_op, own_op]) in ABS
      icases ABS with ⟨UNINIT, ABS⟩
      iexists none
      isplitl []
      · ipure_intro
        rw [← live_state_lookup, LOOK]
      isplitl [UNINIT]
      · iunfold state_cell_tgt, uninit_tgt, uninit_tgt_scope
        iexact UNINIT
      · iintro %ov' %TRANS CELL
        cases ov' with
        | some v' =>
            ieval (simp only [set_state_cell])
            ieval (rewrite [state_slice_insert S m k v' SCOPE])
            isplitl [CELL PTS]
            · iapply (Iris.BI.BigSepM.bigSepM_insert SL).2
              iframe
            · ieval (rewrite [state_absent_insert_value S m k v' tt])
              iexact ABS
        | none =>
            have DEL : PartialMap.delete (state_slice S m) k = state_slice S m :=
              ExtensionalPartialMap.equiv_iff_eq.mp
                (Iris.Std.delete_notin SL)
            have EQSL : state_slice S m =
                state_slice S (PartialMap.delete m k) := by
              rw [state_slice_delete]
              exact DEL.symm
            ieval (simp only [set_state_cell])
            ieval (rewrite [← EQSL,
              ← state_absent_slice_ext S m (PartialMap.delete m k) EQSL])
            isplitl [PTS]
            · iexact PTS
            · ieval (rewrite [state_absent_insert_new S m k tt SCOPE LOOK,
                Discrete.Auth.frag_op, own_op])
              iunfold state_cell_tgt, uninit_tgt, uninit_tgt_scope in CELL
              iframe

@[rocq_alias state_init_src_acc]
theorem state_init_src_acc (S : GSet String)
    (m : GMap key (Option (Any.t.{g}))) (k : key) (SCOPE : k.scope ∈ S) :
    state_init_src S m STATE ⊢ iprop(
      ∃ ov, ⌜ov = (PartialMap.get? m k).join⌝ ∗ state_cell_src k ov ∗
        (∀ ov', ⌜state_cell_transition ov ov'⌝ -∗
          state_cell_src k ov' -∗
          state_init_src S (set_state_cell k ov' m) STATE)) := by
  dsimp only [state_init_src]
  iintro ⟨PTS, ABS⟩
  cases LOOK : PartialMap.get? (live_state m) k with
  | some v =>
      have SL : PartialMap.get? (state_slice S m) k = some v := by
        rw [state_slice_lookup_in S m k SCOPE, ← live_state_lookup, LOOK]
      ihave ⟨PT, PTS⟩ : iprop(
          points_to_src k v ∗
            Iris.BI.bigSepM (fun k v => points_to_src k v)
              (PartialMap.delete (state_slice S m) k)) $$ [PTS]
      · iapply (Iris.BI.BigSepM.bigSepM_delete SL).1
        iexact PTS
      iexists some v
      isplitl []
      · ipure_intro
        rw [← live_state_lookup, LOOK]
      isplitl [PT]
      · iexact PT
      · iintro %ov' %TRANS CELL
        cases ov' with
        | some v' =>
            ieval (simp only [set_state_cell])
            ieval (rewrite [state_slice_insert S m k v' SCOPE])
            isplitl [CELL PTS]
            · iapply (Iris.BI.BigSepM.bigSepM_insert_delete).2
              iframe
            · ieval (rewrite [state_absent_insert_existing S m k v' v LOOK])
              iexact ABS
        | none =>
            simp [state_cell_transition] at TRANS
  | none =>
      have SL : PartialMap.get? (state_slice S m) k = none := by
        rw [state_slice_lookup_in S m k SCOPE, ← live_state_lookup, LOOK]
      let tt : Any.t.{g} :=
        Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())
      ieval (rewrite [state_absent_insert_new S m k tt SCOPE LOOK,
        Discrete.Auth.frag_op, own_op]) in ABS
      icases ABS with ⟨UNINIT, ABS⟩
      iexists none
      isplitl []
      · ipure_intro
        rw [← live_state_lookup, LOOK]
      isplitl [UNINIT]
      · iunfold state_cell_src, uninit_src, uninit_src_scope
        iexact UNINIT
      · iintro %ov' %TRANS CELL
        cases ov' with
        | some v' =>
            ieval (simp only [set_state_cell])
            ieval (rewrite [state_slice_insert S m k v' SCOPE])
            isplitl [CELL PTS]
            · iapply (Iris.BI.BigSepM.bigSepM_insert SL).2
              iframe
            · ieval (rewrite [state_absent_insert_value S m k v' tt])
              iexact ABS
        | none =>
            have DEL : PartialMap.delete (state_slice S m) k = state_slice S m :=
              ExtensionalPartialMap.equiv_iff_eq.mp
                (Iris.Std.delete_notin SL)
            have EQSL : state_slice S m =
                state_slice S (PartialMap.delete m k) := by
              rw [state_slice_delete]
              exact DEL.symm
            ieval (simp only [set_state_cell])
            ieval (rewrite [← EQSL,
              ← state_absent_slice_ext S m (PartialMap.delete m k) EQSL])
            isplitl [PTS]
            · iexact PTS
            · ieval (rewrite [state_absent_insert_new S m k tt SCOPE LOOK,
                Discrete.Auth.frag_op, own_op])
              iunfold state_cell_src, uninit_src, uninit_src_scope in CELL
              iframe

end INIT_ACCESS

section ALLOCATION

variable {«Σ» : GRA.{g+1}} [PRE : stateGpreS «Σ»]

@[rocq_alias state_alloc]
theorem state_alloc (S_src S_tgt : GSet String)
    (st_src st_tgt : GMap key (Option (Any.t.{g})))
    (NODUPS : FinMap.map_Forall
      (fun _ (ov : Option (Any.t.{g})) => ov.isSome = true) st_src)
    (NODUPT : FinMap.map_Forall
      (fun _ (ov : Option (Any.t.{g})) => ov.isSome = true) st_tgt) :
    ⊢@{iProp «Σ»} o=> ∃ STATE : stateGS «Σ»,
      @SI_src «Σ» STATE st_src ∗
      @SI_tgt «Σ» STATE st_tgt ∗
      state_init_src S_src st_src STATE ∗
      state_init_tgt S_tgt st_tgt STATE := by
  let inst : inG stateR.{g} «Σ» := PRE.stateGpreS_inG
  imod (own_alloc («Σ» := «Σ») (A := stateR.{g}) (iA := inst)
    (a := Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present st_src) •
      Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_fragment S_src st_src))
    (by
      apply Discrete.Auth.both_valid_discrete.mpr
      exact ⟨state_fragment_included S_src st_src,
        state_present_valid st_src⟩)) as (γ_src) STATE_SRC
  ihave STATE_SRC := (BIBase.Entails.of_eq (own_op γ_src
    (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present st_src))
    (Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_fragment S_src st_src)))) $$ STATE_SRC
  icases STATE_SRC with ⟨AUTH_SRC, FRAG_SRC⟩
  imod (own_alloc («Σ» := «Σ») (A := stateR.{g}) (iA := inst)
    (a := Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present st_tgt) •
      Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_fragment S_tgt st_tgt))
    (by
      apply Discrete.Auth.both_valid_discrete.mpr
      exact ⟨state_fragment_included S_tgt st_tgt,
        state_present_valid st_tgt⟩)) as (γ_tgt) STATE_TGT
  ihave STATE_TGT := (BIBase.Entails.of_eq (own_op γ_tgt
    (Discrete.Auth.authFull (F := Iris.Discrete.PNat) (state_present st_tgt))
    (Discrete.Auth.frag (F := Iris.Discrete.PNat) (state_fragment S_tgt st_tgt)))) $$ STATE_TGT
  icases STATE_TGT with ⟨AUTH_TGT, FRAG_TGT⟩
  let STATE : stateGS «Σ» :=
    { tostateGpreS := PRE
      name_tgt := γ_tgt
      name_src := γ_src }
  let _ : stateGS «Σ» := STATE
  ieval (rewrite [state_fragment_points, Discrete.Auth.frag_op, own_op]) in FRAG_SRC
  ieval (rewrite [state_fragment_points, Discrete.Auth.frag_op, own_op]) in FRAG_TGT
  icases FRAG_SRC with ⟨PTS_SRC, ABSENT_SRC⟩
  icases FRAG_TGT with ⟨PTS_TGT, ABSENT_TGT⟩
  ihave PTS_SRC := state_points_sep γ_src S_src st_src $$ PTS_SRC
  ihave PTS_TGT := state_points_sep γ_tgt S_tgt st_tgt $$ PTS_TGT
  iapply own_bupd_intro
  iexists STATE
  iunfold SI_src, SI_tgt
  dsimp only [state_init_src, state_init_tgt]
  iframe

end ALLOCATION

notation:20 k " ↦tgt " v => points_to_tgt k v
notation:20 k " ↦src " v => points_to_src k v

end CRIS
