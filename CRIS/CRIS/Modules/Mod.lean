/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Modules.FSpec
public import CRIS.Modules.ModTr
public import CRIS.Modules.Sandbox
public import CRIS.Modules.Sp
public import CRIS.Common.Fn
public import CRIS.Lib.Coqlib
public import CRIS.IrisCompat.Std.FinMapDom
public import CRIS.IrisCompat.Std.FinMaps
public import CRIS.IrisCompat.Std.Sorting
public import CRIS.IrisCompat.Std.Strings
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Modules (CRIS port)

Lean port of `theories/modules/Mod.v`.

The monomorphic Coq baseline exposes direct CRIS function bodies and direct
module linking. Finite-yield transport helpers such as `mod_up` and `itree_up`
are intentionally not part of this file.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

noncomputable section

/-! ## Map union helper -/

/-- Coq `uwnd`: when both maps define a key during linking, the linked value is
present but disabled (`none`). -/
@[rocq_alias uwnd]
def uwnd {A : Type u} (_ _ : Option A) : Option (Option A) :=
  some none

/-- `union_with uwnd` specialized to the Lean partial-map interface. -/
@[rocq_alias union_with_uwnd]
def union_with_uwnd {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {A : Type v} (m1 m2 : GMap K (Option A)) : GMap K (Option A) :=
  PartialMap.merge (fun _ x y => (uwnd x y).getD none) m1 m2

@[simp]
theorem lookup_union_with_uwnd_raw {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {A : Type v} (m1 m2 : GMap K (Option A)) (k : K) :
    (union_with_uwnd m1 m2)[k]? =
      match m1[k]?, m2[k]? with
      | some x, some y => uwnd x y
      | some x, none => some x
      | none, some y => some y
      | none, none => none := by
  unfold union_with_uwnd
  simp [PartialMap.merge]
  cases m1[k]? <;> cases m2[k]? <;> rfl

@[simp]
theorem lookup_union_with_uwnd {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {A : Type v} (m1 m2 : GMap K (Option A)) (k : K) :
    PartialMap.get? (union_with_uwnd m1 m2) k =
      match PartialMap.get? m1 k, PartialMap.get? m2 k with
      | some x, some y => uwnd x y
      | some x, none => some x
      | none, some y => some y
      | none, none => none := by
  unfold union_with_uwnd
  rw [LawfulPartialMap.get?_merge]
  cases PartialMap.get? m1 k <;> cases PartialMap.get? m2 k <;> rfl

@[rocq_alias union_with_uwnd_map]
theorem union_with_uwnd_map {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {A : Type v} {B : Type w} (m1 m2 : GMap K (Option A)) (f : A → B) :
    Std.ExtTreeMap.map (fun _ => Option.map f) (union_with_uwnd m1 m2) =
      union_with_uwnd (Std.ExtTreeMap.map (fun _ => Option.map f) m1)
        (Std.ExtTreeMap.map (fun _ => Option.map f) m2) := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro k
  rw [Std.ExtTreeMap.getElem?_map, lookup_union_with_uwnd_raw, lookup_union_with_uwnd_raw,
    Std.ExtTreeMap.getElem?_map, Std.ExtTreeMap.getElem?_map]
  cases m1[k]? <;> cases m2[k]? <;> simp [uwnd]

abbrev mod_fnsem.{g} («Σ» : GRA.{g+1}) : Type (g+2) :=
  emask.{g} «Σ» × fbody.{g} «Σ»

abbrev fnsemMap.{g} («Σ» : GRA.{g+1}) : Type (g+2) :=
  GMap fname (Option (mod_fnsem.{g} «Σ»))

abbrev initMap.{g} : Type (g+1) :=
  GMap key (Option (Any.t.{g}))

abbrev omap_id {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {A : Type v} (m : GMap K (Option A)) : GMap K A :=
  Std.ExtTreeMap.filterMap (fun _ x => x) m

theorem lookup_omap_id {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {A : Type v} (m : GMap K (Option A)) (k : K) :
    PartialMap.get? (omap_id m) k = (PartialMap.get? m k).bind id := by
  unfold omap_id
  simp [PartialMap.get?]

theorem StronglySorted_merge_sort_string (l : List String) :
    StronglySorted Iris.Std.String.le (merge_sort Iris.Std.String.le l) := by
  unfold merge_sort StronglySorted
  apply List.Pairwise.imp (fun {a b} h => of_decide_eq_true h)
  apply List.pairwise_mergeSort
  · intro a b c hab hbc
    exact decide_eq_true
      (Iris.Std.String.le_po.trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  · intro a b
    have h := Iris.Std.String.le_total.total a b
    cases h with
    | inl hle =>
        simpa using (Or.inl hle :
          Iris.Std.String.le a b ∨ Iris.Std.String.le b a)
    | inr hle =>
        simpa using (Or.inr hle :
          Iris.Std.String.le a b ∨ Iris.Std.String.le b a)

theorem stronglySorted_unique_string :
    ∀ {l1 l2 : List String},
      StronglySorted Iris.Std.String.le l1 →
      StronglySorted Iris.Std.String.le l2 →
      l1.Perm l2 →
      l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
      intro l2 _ _ hp
      exact (List.Perm.eq_nil hp.symm).symm
  | cons x xs ih =>
      intro l2 hs1 hs2 hp
      cases l2 with
      | nil =>
          cases List.Perm.eq_nil hp
      | cons y ys =>
          have hx_mem : x ∈ y :: ys := (List.Perm.mem_iff hp).mp List.mem_cons_self
          have hy_mem : y ∈ x :: xs :=
            (List.Perm.mem_iff hp.symm).mp List.mem_cons_self
          have hxy : Iris.Std.String.le x y := by
            cases hs1 with
            | cons hhead _ =>
                cases hy_mem with
                | head =>
                    exact Std.le_refl x
                | tail _ hy_tail =>
                    exact hhead y hy_tail
          have hyx : Iris.Std.String.le y x := by
            cases hs2 with
            | cons hhead _ =>
                cases hx_mem with
                | head =>
                    exact Std.le_refl x
                | tail _ hx_tail =>
                    exact hhead x hx_tail
          have hxy_eq : x = y := Iris.Std.String.le_po.antisymm hxy hyx
          subst y
          cases hs1 with
          | cons _ hs1_tail =>
              cases hs2 with
              | cons _ hs2_tail =>
                  have htail : xs.Perm ys := List.Perm.cons_inv hp
                  exact congrArg (List.cons x) (ih hs1_tail hs2_tail htail)

theorem merge_sort_string_unique {l1 l2 : List String} (hp : l1.Perm l2) :
    merge_sort Iris.Std.String.le l1 = merge_sort Iris.Std.String.le l2 :=
  stronglySorted_unique_string
    (StronglySorted_merge_sort_string l1)
    (StronglySorted_merge_sort_string l2)
    ((merge_sort_Permutation Iris.Std.String.le l1).trans
      (hp.trans (merge_sort_Permutation Iris.Std.String.le l2).symm))

theorem maxlen_perm {l1 l2 : List String} (hp : l1.Perm l2) :
    maxlen l1 = maxlen l2 := by
  exact list_max_perm (hp.map String.length)

theorem maxlen_append (l1 l2 : List String) :
    maxlen (l1 ++ l2) = max (maxlen l1) (maxlen l2) := by
  exact maxlen_app l1 l2

namespace Mod

/-- Coq `Mod.t`. -/
@[rocq_alias Mod.t]
structure t.{g} («Σ» : GRA.{g+1}) : Type (g+3) where
  scopes : List String
  fnsems : fnsemMap.{g} «Σ»
  initial_st : initMap.{g}
  sorted_scopes : StronglySorted Iris.Std.String.le scopes
  well_scoped_fns :
    FinMap.map_Forall
      (fun _ (x : mod_fnsem.{g} «Σ») =>
        (∀ (k : key) (v : Any.t.{g}),
          x.1 EventUnit.{g}
              (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                EventUnit.{g} (pgE.SPut k v)) = true →
            k.scope ∈ scopes) ∧
        (∀ (k : key),
          x.1 Any.t.{g}
              (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                Any.t.{g} (pgE.SGet k)) = true →
            k.scope ∈ scopes))
      (omap_id fnsems)
  well_scoped_init :
    ∀ k : key, k ∈ FinMapDom.dom initial_st → k.scope ∈ scopes
  nodup_init :
    scopes.Nodup →
      FinMap.map_Forall (fun _ (v : Option (Any.t.{g})) => v.isSome = true) initial_st

@[rocq_alias Mod.mk]
abbrev mk.{g} (scopes : List String) (fnsems : fnsemMap.{g} «Σ»)
    (initial_st : initMap.{g})
    (sorted_scopes : StronglySorted Iris.Std.String.le scopes)
    (well_scoped_fns :
      FinMap.map_Forall
        (fun _ (x : mod_fnsem.{g} «Σ») =>
          (∀ (k : key) (v : Any.t.{g}),
            x.1 EventUnit.{g}
                (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                  EventUnit.{g} (pgE.SPut k v)) = true →
              k.scope ∈ scopes) ∧
          (∀ (k : key),
            x.1 Any.t.{g}
                (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                  Any.t.{g} (pgE.SGet k)) = true →
              k.scope ∈ scopes))
        (omap_id fnsems))
    (well_scoped_init : ∀ k : key, k ∈ FinMapDom.dom initial_st → k.scope ∈ scopes)
    (nodup_init : scopes.Nodup →
      FinMap.map_Forall (fun _ (v : Option (Any.t.{g})) => v.isSome = true) initial_st) :
    t.{g} «Σ» :=
  { scopes, fnsems, initial_st, sorted_scopes, well_scoped_fns, well_scoped_init, nodup_init }

@[rocq_alias Mod.scopes]
abbrev scopes.{g} (ms : t.{g} «Σ») : List String := ms.scopes

@[rocq_alias Mod.fnsems]
abbrev fnsems.{g} (ms : t.{g} «Σ») : fnsemMap.{g} «Σ» := ms.fnsems

@[rocq_alias Mod.initial_st]
abbrev initial_st.{g} (ms : t.{g} «Σ») : initMap.{g} := ms.initial_st

@[rocq_alias Mod.sorted_scopes]
abbrev sorted_scopes.{g} (ms : t.{g} «Σ») :
    StronglySorted Iris.Std.String.le (scopes ms) :=
  ms.sorted_scopes

@[rocq_alias Mod.well_scoped_fns]
abbrev well_scoped_fns.{g} (ms : t.{g} «Σ») :
    FinMap.map_Forall
      (fun _ (x : mod_fnsem.{g} «Σ») =>
        (∀ (k : key) (v : Any.t.{g}),
          x.1 EventUnit.{g}
              (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                EventUnit.{g} (pgE.SPut k v)) = true →
            k.scope ∈ scopes ms) ∧
        (∀ (k : key),
          x.1 Any.t.{g}
              (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                Any.t.{g} (pgE.SGet k)) = true →
            k.scope ∈ scopes ms))
      (omap_id (fnsems ms)) :=
  ms.well_scoped_fns

@[rocq_alias Mod.well_scoped_init]
abbrev well_scoped_init.{g} (ms : t.{g} «Σ») :
    ∀ k : key, k ∈ FinMapDom.dom (initial_st ms) → k.scope ∈ scopes ms :=
  ms.well_scoped_init

@[rocq_alias Mod.nodup_init]
abbrev nodup_init.{g} (ms : t.{g} «Σ») :
    (scopes ms).Nodup →
      FinMap.map_Forall
        (fun _ (v : Option (Any.t.{g})) => v.isSome = true) (initial_st ms) :=
  ms.nodup_init

/-- Coq `Mod.wf`. -/
@[rocq_alias Mod.wf]
structure wf.{g} (md : t.{g} «Σ») : Prop where
  wf_fns :
    FinMap.map_Forall
      (fun _ (v : Option (mod_fnsem.{g} «Σ»)) => v.isSome = true) (fnsems md)
  wf_scopes : (scopes md).Nodup

@[rocq_alias Mod.mk_wf]
abbrev mk_wf.{g} {md : t.{g} «Σ»}
    (wf_fns :
      FinMap.map_Forall
        (fun _ (v : Option (mod_fnsem.{g} «Σ»)) => v.isSome = true) (fnsems md))
    (wf_scopes : (scopes md).Nodup) : wf md :=
  { wf_fns, wf_scopes }

/-- Coq `Mod.empty`. -/
@[rocq_alias Mod.empty]
def empty.{g} («Σ» : GRA.{g+1}) : t.{g} «Σ» :=
  { scopes := []
    fnsems := ∅
    initial_st := ∅
    sorted_scopes := List.Pairwise.nil
    well_scoped_fns := by
      intro k x hx
      rw [lookup_omap_id, Iris.Std.lookup_empty] at hx
      cases hx
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{g}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

theorem add_well_scoped_fns.{g} {«Σ» : GRA.{g+1}} (ms1 ms2 : t.{g} «Σ») :
    FinMap.map_Forall
      (fun _ (x : mod_fnsem.{g} «Σ») =>
        (∀ (k : key) (v : Any.t.{g}),
          x.1 EventUnit.{g}
              (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                EventUnit.{g} (pgE.SPut k v)) = true →
            k.scope ∈ merge_sort Iris.Std.String.le (scopes ms1 ++ scopes ms2)) ∧
        (∀ (k : key),
          x.1 Any.t.{g}
              (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                Any.t.{g} (pgE.SGet k)) = true →
            k.scope ∈ merge_sort Iris.Std.String.le (scopes ms1 ++ scopes ms2)))
      (omap_id (union_with_uwnd (fnsems ms1) (fnsems ms2))) := by
  intro fn x hx
  rw [lookup_omap_id, lookup_union_with_uwnd] at hx
  cases h1 : PartialMap.get? (fnsems ms1) fn with
  | none =>
      cases h2 : PartialMap.get? (fnsems ms2) fn with
      | none => simp [h1, h2] at hx
      | some o2 =>
          cases o2 with
          | none => simp [h1, h2] at hx
          | some p2 =>
              simp [h1, h2] at hx
              subst hx
              have hs := well_scoped_fns ms2 fn p2
              have hp : PartialMap.get? (omap_id (fnsems ms2)) fn = some p2 := by
                rw [lookup_omap_id, h2]
                rfl
              have hscope := hs hp
              constructor
              · intro k v hk
                exact (merge_sort_Permutation Iris.Std.String.le _).mem_iff.mpr
                  (List.mem_append.mpr (Or.inr (hscope.1 k v hk)))
              · intro k hk
                exact (merge_sort_Permutation Iris.Std.String.le _).mem_iff.mpr
                  (List.mem_append.mpr (Or.inr (hscope.2 k hk)))
  | some o1 =>
      cases h2 : PartialMap.get? (fnsems ms2) fn with
      | none =>
          cases o1 with
          | none => simp [h1, h2] at hx
          | some p1 =>
              simp [h1, h2] at hx
              subst hx
              have hs := well_scoped_fns ms1 fn p1
              have hp : PartialMap.get? (omap_id (fnsems ms1)) fn = some p1 := by
                rw [lookup_omap_id, h1]
                rfl
              have hscope := hs hp
              constructor
              · intro k v hk
                exact (merge_sort_Permutation Iris.Std.String.le _).mem_iff.mpr
                  (List.mem_append.mpr (Or.inl (hscope.1 k v hk)))
              · intro k hk
                exact (merge_sort_Permutation Iris.Std.String.le _).mem_iff.mpr
                  (List.mem_append.mpr (Or.inl (hscope.2 k hk)))
      | some o2 =>
          cases o1 <;> cases o2 <;> simp [h1, h2, uwnd] at hx

theorem add_well_scoped_init.{g} {«Σ» : GRA.{g+1}} (ms1 ms2 : t.{g} «Σ») :
    ∀ k : key,
      k ∈ FinMapDom.dom (union_with_uwnd (initial_st ms1) (initial_st ms2)) →
        k.scope ∈ merge_sort Iris.Std.String.le (scopes ms1 ++ scopes ms2) := by
  intro k hk
  show k.scope ∈ merge_sort Iris.Std.String.le (scopes ms1 ++ scopes ms2)
  change (PartialMap.get? (union_with_uwnd (initial_st ms1) (initial_st ms2)) k).isSome =
    true at hk
  rw [lookup_union_with_uwnd] at hk
  cases h1 : PartialMap.get? (initial_st ms1) k with
  | none =>
      cases h2 : PartialMap.get? (initial_st ms2) k with
      | none => simp [h1, h2] at hk
      | some v2 =>
          exact (merge_sort_Permutation Iris.Std.String.le _).mem_iff.mpr
            (List.mem_append.mpr (Or.inr
              (well_scoped_init ms2 k (Iris.Std.elem_of_dom_2 h2))))
  | some v1 =>
      cases h2 : PartialMap.get? (initial_st ms2) k with
      | none =>
          exact (merge_sort_Permutation Iris.Std.String.le _).mem_iff.mpr
            (List.mem_append.mpr (Or.inl
              (well_scoped_init ms1 k (Iris.Std.elem_of_dom_2 h1))))
      | some v2 =>
          exact (merge_sort_Permutation Iris.Std.String.le _).mem_iff.mpr
            (List.mem_append.mpr (Or.inl
              (well_scoped_init ms1 k (Iris.Std.elem_of_dom_2 h1))))

theorem add_nodup_init.{g} {«Σ» : GRA.{g+1}} (ms1 ms2 : t.{g} «Σ») :
    (merge_sort Iris.Std.String.le (scopes ms1 ++ scopes ms2)).Nodup →
      FinMap.map_Forall
        (fun _ (v : Option (Any.t.{g})) => v.isSome = true)
        (union_with_uwnd (initial_st ms1) (initial_st ms2)) := by
  intro hnd k v hv
  have happ : (scopes ms1 ++ scopes ms2).Nodup :=
    (List.Perm.nodup_iff (merge_sort_Permutation Iris.Std.String.le _)).mp hnd
  have hparts := List.nodup_append.mp happ
  have hnd1 : (scopes ms1).Nodup := hparts.1
  have hnd2 : (scopes ms2).Nodup := hparts.2.1
  have hdisj : ∀ s, s ∈ scopes ms1 → ∀ t, t ∈ scopes ms2 → s ≠ t := hparts.2.2
  have hinit1 := nodup_init ms1 hnd1
  have hinit2 := nodup_init ms2 hnd2
  rw [lookup_union_with_uwnd] at hv
  cases h1 : PartialMap.get? (initial_st ms1) k with
  | none =>
      cases h2 : PartialMap.get? (initial_st ms2) k with
      | none => simp [h1, h2] at hv
      | some v2 =>
          simp [h1, h2] at hv
          subst v
          exact hinit2 k v2 h2
  | some v1 =>
      cases h2 : PartialMap.get? (initial_st ms2) k with
      | none =>
          simp [h1, h2] at hv
          subst v
          exact hinit1 k v1 h1
      | some v2 =>
          simp [h1, h2, uwnd] at hv
          subst v
          have hin1 := well_scoped_init ms1 k (Iris.Std.elem_of_dom_2 h1)
          have hin2 := well_scoped_init ms2 k (Iris.Std.elem_of_dom_2 h2)
          exact False.elim ((hdisj k.scope hin1 k.scope hin2) rfl)

/-- Coq `Mod.add`. -/
@[rocq_alias Mod.add]
def add.{g} (ms1 ms2 : t.{g} «Σ») : t.{g} «Σ» :=
  { scopes := merge_sort Iris.Std.String.le (scopes ms1 ++ scopes ms2)
    fnsems := union_with_uwnd (fnsems ms1) (fnsems ms2)
    initial_st := union_with_uwnd (initial_st ms1) (initial_st ms2)
    sorted_scopes := StronglySorted_merge_sort_string _
    well_scoped_fns := add_well_scoped_fns ms1 ms2
    well_scoped_init := add_well_scoped_init ms1 ms2
    nodup_init := add_nodup_init ms1 ms2 }

@[rocq_alias Mod.t_eq]
theorem t_eq.{g} (ms1 ms2 : t.{g} «Σ») :
    scopes ms1 = scopes ms2 →
    fnsems ms1 = fnsems ms2 →
    initial_st ms1 = initial_st ms2 →
    ms1 = ms2 := by
  intro hscopes hfnsems hst
  cases ms1
  cases ms2
  simp_all [scopes, fnsems, initial_st]

@[rocq_alias Mod.add_comm]
theorem add_comm.{g} (ms1 ms2 : t.{g} «Σ») : add ms1 ms2 = add ms2 ms1 := by
  apply t_eq
  · unfold add scopes
    apply merge_sort_string_unique
    exact List.perm_append_comm
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro k
    change (union_with_uwnd (fnsems ms1) (fnsems ms2))[k]? =
      (union_with_uwnd (fnsems ms2) (fnsems ms1))[k]?
    rw [lookup_union_with_uwnd_raw, lookup_union_with_uwnd_raw]
    cases (fnsems ms1)[k]? <;> cases (fnsems ms2)[k]? <;> simp [uwnd]
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro k
    change (union_with_uwnd (initial_st ms1) (initial_st ms2))[k]? =
      (union_with_uwnd (initial_st ms2) (initial_st ms1))[k]?
    rw [lookup_union_with_uwnd_raw, lookup_union_with_uwnd_raw]
    cases (initial_st ms1)[k]? <;> cases (initial_st ms2)[k]? <;> simp [uwnd]

@[rocq_alias Mod.add_wf]
theorem add_wf.{g} (ms1 ms2 : t.{g} «Σ») :
    wf ms1 →
    wf ms2 →
    PartialMap.disjoint (fnsems ms1) (fnsems ms2) →
    (scopes ms1 ++ scopes ms2).Nodup →
    wf (add ms1 ms2) := by
  intro hms1 hms2 hfnsems hscopes
  constructor
  · intro i x hx
    rw [add, fnsems, lookup_union_with_uwnd] at hx
    cases h1 : PartialMap.get? (fnsems ms1) i with
    | none =>
        cases h2 : PartialMap.get? (fnsems ms2) i with
        | none => simp [h1, h2] at hx
        | some v2 =>
            simp [h1, h2] at hx
            subst x
            exact hms2.wf_fns i v2 h2
    | some v1 =>
        cases h2 : PartialMap.get? (fnsems ms2) i with
        | none =>
            simp [h1, h2] at hx
            subst x
            exact hms1.wf_fns i v1 h1
        | some v2 =>
            exfalso
            exact hfnsems i ⟨by simp [h1], by simp [h2]⟩
  · unfold add scopes
    exact (List.Perm.nodup_iff (merge_sort_Permutation Iris.Std.String.le _)).mpr hscopes

@[rocq_alias Mod.add_wf_inv]
theorem add_wf_inv.{g} (ms1 ms2 : t.{g} «Σ») :
    wf (add ms1 ms2) →
    wf ms1 ∧ wf ms2 ∧
      PartialMap.disjoint (fnsems ms1) (fnsems ms2) ∧
      (scopes ms1 ++ scopes ms2).Nodup := by
  intro hms
  have hscopes : (scopes ms1 ++ scopes ms2).Nodup := by
    exact (List.Perm.nodup_iff (merge_sort_Permutation Iris.Std.String.le _)).mp
      (by simpa [add, scopes] using hms.wf_scopes)
  refine ⟨?_, ?_, ?_, hscopes⟩
  · constructor
    · intro i x hx
      cases x with
      | none =>
          have hbad : (none : Option (mod_fnsem.{g} «Σ»)).isSome = true :=
            hms.wf_fns i none (by
              rw [add, fnsems, lookup_union_with_uwnd, hx]
              cases PartialMap.get? (fnsems ms2) i <;> rfl)
          simp at hbad
      | some _ =>
          rfl
    · exact (List.nodup_append.mp hscopes).1
  · constructor
    · intro i x hx
      cases x with
      | none =>
          have hbad : (none : Option (mod_fnsem.{g} «Σ»)).isSome = true :=
            hms.wf_fns i none (by
              rw [add, fnsems, lookup_union_with_uwnd, hx]
              cases PartialMap.get? (fnsems ms1) i <;> simp [uwnd])
          simp at hbad
      | some _ =>
          rfl
    · exact (List.nodup_append.mp hscopes).2.1
  · intro i hboth
    obtain ⟨h1some, h2some⟩ := hboth
    rcases Option.isSome_iff_exists.mp h1some with ⟨v1, h1⟩
    rcases Option.isSome_iff_exists.mp h2some with ⟨v2, h2⟩
    have hbad : (none : Option (mod_fnsem.{g} «Σ»)).isSome = true :=
      hms.wf_fns i none (by
        rw [add, fnsems, lookup_union_with_uwnd, h1, h2]
        rfl)
    simp at hbad

@[rocq_alias Mod.fnsems_add]
theorem fnsems_add.{g} (ms1 ms2 : t.{g} «Σ») :
    fnsems (add ms1 ms2) = union_with_uwnd (fnsems ms1) (fnsems ms2) :=
  rfl

@[rocq_alias Mod.dom_fnsems_add]
theorem dom_fnsems_add.{g} (ms1 ms2 : t.{g} «Σ») :
    FinMapDom.dom (fnsems (add ms1 ms2)) =
      fun f => f ∈ FinMapDom.dom (fnsems ms1) ∨
        f ∈ FinMapDom.dom (fnsems ms2) := by
  funext f
  apply propext
  change (PartialMap.get? (fnsems (add ms1 ms2)) f).isSome ↔
    (PartialMap.get? (fnsems ms1) f).isSome ∨
      (PartialMap.get? (fnsems ms2) f).isSome
  rw [fnsems_add, lookup_union_with_uwnd]
  cases PartialMap.get? (fnsems ms1) f <;>
    cases PartialMap.get? (fnsems ms2) f <;> simp [uwnd]

@[rocq_alias Mod.maxlen_scopes_add]
theorem maxlen_scopes_add.{g} (m1 m2 : t.{g} «Σ») :
    maxlen (scopes (add m1 m2)) = max (maxlen (scopes m1)) (maxlen (scopes m2)) := by
  unfold add scopes
  rw [maxlen_perm (merge_sort_Permutation Iris.Std.String.le _), maxlen_append]

@[rocq_alias Mod.lookup_add_l]
theorem lookup_add_l.{g} (ms1 ms2 : t.{g} «Σ») (fno : fname)
    (mb : mod_fnsem.{g} «Σ») :
    wf (add ms1 ms2) →
    PartialMap.get? (fnsems ms1) fno = some (some mb) →
    PartialMap.get? (fnsems (add ms1 ms2)) fno = some (some mb) := by
  intro hwf hin
  rw [fnsems_add, lookup_union_with_uwnd, hin]
  cases h2 : PartialMap.get? (fnsems ms2) fno with
  | none => rfl
  | some v2 =>
      have hbad : (none : Option (mod_fnsem.{g} «Σ»)).isSome = true :=
        hwf.wf_fns fno none (by
          rw [fnsems_add, lookup_union_with_uwnd, hin, h2]
          rfl)
      simp at hbad

@[rocq_alias Mod.lookup_add_r]
theorem lookup_add_r.{g} (ms1 ms2 : t.{g} «Σ») (fno : fname)
    (mb : mod_fnsem.{g} «Σ») :
    wf (add ms1 ms2) →
    PartialMap.get? (fnsems ms2) fno = some (some mb) →
    PartialMap.get? (fnsems (add ms1 ms2)) fno = some (some mb) := by
  intro hwf hin
  rw [fnsems_add, lookup_union_with_uwnd, hin]
  cases h1 : PartialMap.get? (fnsems ms1) fno with
  | none => rfl
  | some v1 =>
      have hbad : (none : Option (mod_fnsem.{g} «Σ»)).isSome = true :=
        hwf.wf_fns fno none (by
          rw [fnsems_add, lookup_union_with_uwnd, h1, hin]
          rfl)
      simp at hbad

@[rocq_alias Mod.to_lmod]
def to_lmod.{g} (ms : t.{g} «Σ») (r : GRAUR «Σ») :
    LMod.t.{g} (GRAUR «Σ») :=
  { fnsems :=
      Std.ExtTreeMap.map
        (fun _ kb => ModTr.trans_fnsem (SB.sandbox_body kb))
        (omap_id (fnsems ms))
    initial_st := (initial_st ms, r) }

@[rocq_alias Mod.to_lmod_fnsems]
theorem to_lmod_fnsems.{g} (m : t.{g} «Σ») (r : GRAUR «Σ») (fn : fname) :
    PartialMap.get? (LMod.fnsems (to_lmod m r)) fn =
      ((PartialMap.get? (fnsems m) fn).bind id).map
        (fun kb => ModTr.trans_fnsem (SB.sandbox_body kb)) := by
  simp [to_lmod, LMod.fnsems, PartialMap.get?]

@[rocq_alias Mod.mod_dom_subseteq]
theorem mod_dom_subseteq.{g} (ms1 ms2 ms3 : t.{g} «Σ») :
    (∀ fn, fn ∈ FinMapDom.dom (fnsems ms1) → fn ∈ FinMapDom.dom (fnsems ms2)) →
    ∀ fn, fn ∈ FinMapDom.dom (fnsems (add ms1 ms3)) →
      fn ∈ FinMapDom.dom (fnsems (add ms2 ms3)) := by
  intro hsub fn hfn
  rw [dom_fnsems_add] at hfn ⊢
  exact hfn.elim (fun h => Or.inl (hsub fn h)) Or.inr

@[rocq_alias Mod.addL]
def addL.{g} (ms : List (t.{g} «Σ»)) : t.{g} «Σ» :=
  ms.foldr add (empty.{g} «Σ»)

end Mod

scoped infixr:60 " ★ " => Mod.add
scoped notation "⌽" => Mod.empty _

@[rocq_alias real_mod]
def real_mod.{g} (md : Mod.t.{g} «Σ») : Prop :=
  FinMap.map_Forall
    (fun _ (v : Option (mod_fnsem.{g} «Σ»)) =>
      match v with
      | some (msk, _) =>
          (∀ P : iProp «Σ»,
            msk EventUnit.{g}
              (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
                EventUnit.{g} (agE.Assume P)) = false) ∧
          ∀ X : Type (g+1),
            msk X (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
              X (coreE.Take X)) = true →
              ∃ P : Prop, X = EventProp.{g} P
      | none => True)
    (Mod.fnsems md)

@[rocq_alias dom_union_with]
theorem dom_union_with {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {V : Type v} (m1 m2 : GMap K (Option V)) :
    FinMapDom.dom (union_with_uwnd m1 m2) =
      fun k => k ∈ FinMapDom.dom m1 ∨ k ∈ FinMapDom.dom m2 := by
  funext k
  apply propext
  change (PartialMap.get? (union_with_uwnd m1 m2) k).isSome ↔
    (PartialMap.get? m1 k).isSome ∨ (PartialMap.get? m2 k).isSome
  rw [lookup_union_with_uwnd]
  cases PartialMap.get? m1 k <;> cases PartialMap.get? m2 k <;> simp [uwnd]

@[rocq_alias map_Forall_union_with_inv_gen]
theorem map_Forall_union_with_inv_gen {K : Type u} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] {V : Type v} (m1 m2 : GMap K (Option V)) :
    FinMap.map_Forall (fun _ (v : Option V) => v.isSome = true)
        (union_with_uwnd m1 m2) →
      PartialMap.disjoint m1 m2 := by
  intro h i hboth
  obtain ⟨h1some, h2some⟩ := hboth
  rcases Option.isSome_iff_exists.mp h1some with ⟨v1, h1⟩
  rcases Option.isSome_iff_exists.mp h2some with ⟨v2, h2⟩
  have hbad : (none : Option V).isSome = true :=
    h i none (by
      rw [lookup_union_with_uwnd, h1, h2]
      rfl)
  simp at hbad

@[rocq_alias map_Forall_union_with_inv]
theorem map_Forall_union_with_inv {K : Type u} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] {V : Type v} (m1 m2 : GMap K (Option V)) :
    FinMap.map_Forall (fun _ (v : Option V) => v.isSome = true)
        (union_with_uwnd m1 m2) →
      FinMap.map_Forall (fun _ (v : Option V) => v.isSome = true) m1 ∧
        FinMap.map_Forall (fun _ (v : Option V) => v.isSome = true) m2 := by
  intro h
  constructor
  · intro i v hv
    cases v with
    | none =>
        have hbad : (none : Option V).isSome = true :=
          h i none (by
            rw [lookup_union_with_uwnd, hv]
            cases PartialMap.get? m2 i <;> rfl)
        cases hbad
    | some _ => rfl
  · intro i v hv
    cases v with
    | none =>
        have hbad : (none : Option V).isSome = true :=
          h i none (by
            rw [lookup_union_with_uwnd, hv]
            cases PartialMap.get? m1 i <;> simp [uwnd])
        simp at hbad
    | some _ => rfl

@[rocq_alias map_Forall_union_with]
theorem map_Forall_union_with {K : Type u} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] {V : Type v} (m1 m2 : GMap K (Option V)) :
    PartialMap.disjoint m1 m2 →
    FinMap.map_Forall (fun _ (v : Option V) => v.isSome = true) m1 ∧
      FinMap.map_Forall (fun _ (v : Option V) => v.isSome = true) m2 →
    FinMap.map_Forall (fun _ (v : Option V) => v.isSome = true)
      (union_with_uwnd m1 m2) := by
  intro hdisj hforall i v hv
  rw [lookup_union_with_uwnd] at hv
  cases h1 : PartialMap.get? m1 i with
  | none =>
      cases h2 : PartialMap.get? m2 i with
      | none => simp [h1, h2] at hv
      | some v2 =>
          simp [h1, h2] at hv
          subst v
          exact hforall.2 i v2 h2
  | some v1 =>
      cases h2 : PartialMap.get? m2 i with
      | none =>
          simp [h1, h2] at hv
          subst v
          exact hforall.1 i v1 h1
      | some v2 =>
          exfalso
          exact hdisj i ⟨by simp [h1], by simp [h2]⟩

@[rocq_alias lookup_union_with_l]
theorem lookup_union_with_l {K : Type u} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] {V : Type v} (m1 m2 : GMap K (Option V)) (k : K)
    (v : Option V) :
    FinMap.map_Forall (fun _ (v : Option V) => v.isSome = true)
        (union_with_uwnd m1 m2) →
    PartialMap.get? m1 k = some v →
    PartialMap.get? (union_with_uwnd m1 m2) k = some v := by
  intro h h1
  rw [lookup_union_with_uwnd, h1]
  cases h2 : PartialMap.get? m2 k with
  | none => rfl
  | some v2 =>
      have hbad : (none : Option V).isSome = true :=
        h k none (by rw [lookup_union_with_uwnd, h1, h2]; rfl)
      simp at hbad

@[rocq_alias lookup_union_with_r]
theorem lookup_union_with_r {K : Type u} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] {V : Type v} (m1 m2 : GMap K (Option V)) (k : K)
    (v : Option V) :
    FinMap.map_Forall (fun _ (v : Option V) => v.isSome = true)
        (union_with_uwnd m1 m2) →
    PartialMap.get? m2 k = some v →
    PartialMap.get? (union_with_uwnd m1 m2) k = some v := by
  intro h h2
  rw [lookup_union_with_uwnd, h2]
  cases h1 : PartialMap.get? m1 k with
  | none => rfl
  | some v1 =>
      have hbad : (none : Option V).isSome = true :=
        h k none (by rw [lookup_union_with_uwnd, h1, h2]; rfl)
      simp at hbad

@[rocq_alias insert_union_with_l']
theorem insert_union_with_l' {K : Type u} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] {V : Type v} (m1 m2 : GMap K (Option V)) (k : K)
    (v : Option V) :
    FinMap.map_Forall (fun _ (v : Option V) => v.isSome = true)
        (union_with_uwnd m1 m2) →
    (PartialMap.get? m1 k).isSome →
    PartialMap.insert (union_with_uwnd m1 m2) k v =
      union_with_uwnd (PartialMap.insert m1 k v) m2 := by
  intro hwf hm1
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro j
  by_cases hkj : k = j
  · subst hkj
    change PartialMap.get? (PartialMap.insert (union_with_uwnd m1 m2) k v) k =
      PartialMap.get? (union_with_uwnd (PartialMap.insert m1 k v) m2) k
    rw [Iris.Std.lookup_insert, lookup_union_with_uwnd,
      Iris.Std.lookup_insert]
    cases h2 : PartialMap.get? m2 k with
    | none => rfl
    | some v2 =>
        rcases Option.isSome_iff_exists.mp hm1 with ⟨v1, h1⟩
        have hbad : (none : Option V).isSome = true :=
          hwf k none (by
            rw [lookup_union_with_uwnd]
            rw [h1, h2]
            rfl)
        cases hbad
  · change PartialMap.get? (PartialMap.insert (union_with_uwnd m1 m2) k v) j =
      PartialMap.get? (union_with_uwnd (PartialMap.insert m1 k v) m2) j
    simp [lookup_union_with_uwnd, Iris.Std.lookup_insert_ne hkj]

@[rocq_alias insert_union_with_r']
theorem insert_union_with_r' {K : Type u} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] {V : Type v} (m1 m2 : GMap K (Option V)) (k : K)
    (v : Option V) :
    FinMap.map_Forall (fun _ (v : Option V) => v.isSome = true)
        (union_with_uwnd m1 m2) →
    (PartialMap.get? m2 k).isSome →
    PartialMap.insert (union_with_uwnd m1 m2) k v =
      union_with_uwnd m1 (PartialMap.insert m2 k v) := by
  intro hwf hm2
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro j
  by_cases hkj : k = j
  · subst hkj
    change PartialMap.get? (PartialMap.insert (union_with_uwnd m1 m2) k v) k =
      PartialMap.get? (union_with_uwnd m1 (PartialMap.insert m2 k v)) k
    rw [Iris.Std.lookup_insert, lookup_union_with_uwnd,
      Iris.Std.lookup_insert]
    cases h1 : PartialMap.get? m1 k with
    | none => rfl
    | some v1 =>
        rcases Option.isSome_iff_exists.mp hm2 with ⟨v2, h2⟩
        have hbad : (none : Option V).isSome = true :=
          hwf k none (by
            rw [lookup_union_with_uwnd]
            rw [h1, h2]
            rfl)
        cases hbad
  · change PartialMap.get? (PartialMap.insert (union_with_uwnd m1 m2) k v) j =
      PartialMap.get? (union_with_uwnd m1 (PartialMap.insert m2 k v)) j
    simp [lookup_union_with_uwnd, Iris.Std.lookup_insert_ne hkj]

@[rocq_alias map_Forall_insert_union_with]
theorem map_Forall_insert_union_with {K : Type u} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] {V : Type v} (m1 m2 : GMap K (Option V)) (k : K) (v : V) :
    FinMap.map_Forall (fun _ (v : Option V) => v.isSome = true)
        (union_with_uwnd m1 m2) →
    FinMap.map_Forall (fun _ (v : Option V) => v.isSome = true)
      (PartialMap.insert (union_with_uwnd m1 m2) k (some v)) := by
  intro hwf i x hx
  by_cases hki : k = i
  · subst hki
    rw [Iris.Std.lookup_insert] at hx
    simp at hx
    subst x
    rfl
  · rw [Iris.Std.lookup_insert_ne hki] at hx
    exact hwf i x hx

@[rocq_alias lookup_fnsems_inv]
theorem lookup_fnsems_inv.{g} (m1 m2 : Mod.t.{g} «Σ») (k : fname)
    (v : Option (mod_fnsem.{g} «Σ»)) :
    Mod.wf (m1 ★ m2) →
    PartialMap.get? (Mod.fnsems (m1 ★ m2)) k = some v →
      (PartialMap.get? (Mod.fnsems m1) k = some v ∧
        PartialMap.get? (Mod.fnsems m2) k = none) ∨
      (PartialMap.get? (Mod.fnsems m1) k = none ∧
        PartialMap.get? (Mod.fnsems m2) k = some v) := by
  intro hwf h
  have hsome := hwf.wf_fns k v h
  rw [Mod.fnsems_add, lookup_union_with_uwnd] at h
  cases h1 : PartialMap.get? (Mod.fnsems m1) k with
  | none =>
      cases h2 : PartialMap.get? (Mod.fnsems m2) k with
      | none => simp [h1, h2] at h
      | some v2 =>
          simp [h1, h2] at h
          subst v
          exact Or.inr ⟨rfl, rfl⟩
  | some v1 =>
      cases h2 : PartialMap.get? (Mod.fnsems m2) k with
      | none =>
          simp [h1, h2] at h
          subst v
          exact Or.inl ⟨rfl, rfl⟩
      | some v2 =>
          simp [h1, h2, uwnd] at h
          subst v
          simp at hsome

@[rocq_alias lookup_fnsems_l]
theorem lookup_fnsems_l.{g} (m1 m2 : Mod.t.{g} «Σ») (k : fname)
    (v : Option (mod_fnsem.{g} «Σ»)) :
    Mod.wf (m1 ★ m2) →
    PartialMap.get? (Mod.fnsems m1) k = some v →
    PartialMap.get? (Mod.fnsems (m1 ★ m2)) k = some v := by
  intro hwf h
  exact lookup_union_with_l (Mod.fnsems m1) (Mod.fnsems m2) k v hwf.wf_fns h

@[rocq_alias lookup_fnsems_l_2]
theorem lookup_fnsems_l_2.{g} (m1 m2 : Mod.t.{g} «Σ») (k : fname) :
    Mod.wf (m1 ★ m2) →
    k ∈ FinMapDom.dom (Mod.fnsems m1) →
    PartialMap.get? (Mod.fnsems (m1 ★ m2)) k =
      PartialMap.get? (Mod.fnsems m1) k := by
  intro hwf hk
  change (PartialMap.get? (Mod.fnsems m1) k).isSome at hk
  cases h : PartialMap.get? (Mod.fnsems m1) k with
  | none => simp [h] at hk
  | some v =>
      exact lookup_fnsems_l m1 m2 k v hwf h

@[rocq_alias lookup_fnsems_r]
theorem lookup_fnsems_r.{g} (m1 m2 : Mod.t.{g} «Σ») (k : fname)
    (v : Option (mod_fnsem.{g} «Σ»)) :
    Mod.wf (m1 ★ m2) →
    PartialMap.get? (Mod.fnsems m2) k = some v →
    PartialMap.get? (Mod.fnsems (m1 ★ m2)) k = some v := by
  intro hwf h
  exact lookup_union_with_r (Mod.fnsems m1) (Mod.fnsems m2) k v hwf.wf_fns h

@[rocq_alias lookup_fnsems_r_2]
theorem lookup_fnsems_r_2.{g} (m1 m2 : Mod.t.{g} «Σ») (k : fname) :
    Mod.wf (m1 ★ m2) →
    k ∈ FinMapDom.dom (Mod.fnsems m2) →
    PartialMap.get? (Mod.fnsems (m1 ★ m2)) k =
      PartialMap.get? (Mod.fnsems m2) k := by
  intro hwf hk
  change (PartialMap.get? (Mod.fnsems m2) k).isSome at hk
  cases h : PartialMap.get? (Mod.fnsems m2) k with
  | none => simp [h] at hk
  | some v =>
      exact lookup_fnsems_r m1 m2 k v hwf h

@[rocq_alias lookup_fnsems_None_l]
theorem lookup_fnsems_None_l.{g} (m1 m2 : Mod.t.{g} «Σ») (k : fname) :
    Mod.wf (m1 ★ m2) →
    PartialMap.get? (Mod.fnsems m1) k = none →
    PartialMap.get? (Mod.fnsems (m1 ★ m2)) k =
      PartialMap.get? (Mod.fnsems m2) k := by
  intro _ h
  rw [Mod.fnsems_add, lookup_union_with_uwnd, h]
  cases PartialMap.get? (Mod.fnsems m2) k <;> rfl

@[rocq_alias lookup_fnsems_None_r]
theorem lookup_fnsems_None_r.{g} (m1 m2 : Mod.t.{g} «Σ») (k : fname) :
    Mod.wf (m1 ★ m2) →
    PartialMap.get? (Mod.fnsems m2) k = none →
    PartialMap.get? (Mod.fnsems (m1 ★ m2)) k =
      PartialMap.get? (Mod.fnsems m1) k := by
  intro _ h
  rw [Mod.fnsems_add, lookup_union_with_uwnd, h]
  cases PartialMap.get? (Mod.fnsems m1) k <;> rfl

@[rocq_alias lookup_fnsems_l2]
theorem lookup_fnsems_l2.{g} (m1 m2 : Mod.t.{g} «Σ») (k : fname)
    (v : Option (mod_fnsem.{g} «Σ»)) :
    PartialMap.get? (Mod.fnsems m1) k = none →
    PartialMap.get? (Mod.fnsems m2) k = some v →
    PartialMap.get? (Mod.fnsems (m1 ★ m2)) k = some v := by
  intro h1 h2
  rw [Mod.fnsems_add, lookup_union_with_uwnd, h1, h2]

@[rocq_alias lookup_fnsems_r2]
theorem lookup_fnsems_r2.{g} (m1 m2 : Mod.t.{g} «Σ») (k : fname)
    (v : Option (mod_fnsem.{g} «Σ»)) :
    PartialMap.get? (Mod.fnsems m1) k = some v →
    PartialMap.get? (Mod.fnsems m2) k = none →
    PartialMap.get? (Mod.fnsems (m1 ★ m2)) k = some v := by
  intro h1 h2
  rw [Mod.fnsems_add, lookup_union_with_uwnd, h1, h2]

@[rocq_alias lookup_fnsems_None]
theorem lookup_fnsems_None.{g} (m1 m2 : Mod.t.{g} «Σ») (k : fname) :
    PartialMap.get? (Mod.fnsems m1) k = none →
    PartialMap.get? (Mod.fnsems m2) k = none →
    PartialMap.get? (Mod.fnsems (m1 ★ m2)) k = none := by
  intro h1 h2
  rw [Mod.fnsems_add, lookup_union_with_uwnd, h1, h2]

@[rocq_alias real_mod_add]
theorem real_mod_add.{g} (md1 md2 : Mod.t.{g} «Σ») :
    real_mod md1 → real_mod md2 → real_mod (md1 ★ md2) := by
  intro hmd1 hmd2
  unfold real_mod at hmd1 hmd2 ⊢
  intro fn v hv
  rw [Mod.fnsems_add, lookup_union_with_uwnd] at hv
  cases h1 : PartialMap.get? (Mod.fnsems md1) fn with
  | none =>
      cases h2 : PartialMap.get? (Mod.fnsems md2) fn with
      | none => simp [h1, h2] at hv
      | some v2 =>
          simp [h1, h2] at hv
          subst v
          exact hmd2 fn v2 h2
  | some v1 =>
      cases h2 : PartialMap.get? (Mod.fnsems md2) fn with
      | none =>
          simp [h1, h2] at hv
          subst v
          exact hmd1 fn v1 h1
      | some v2 =>
          simp [h1, h2, uwnd] at hv
          subst v
          trivial

@[rocq_alias mod_add_assoc]
theorem mod_add_assoc.{g} (md1 md2 md3 : Mod.t.{g} «Σ») :
    md1 ★ (md2 ★ md3) = (md1 ★ md2) ★ md3 := by
  apply Mod.t_eq
  · unfold Mod.add Mod.scopes
    apply merge_sort_string_unique
    have hp1 :
        (Mod.scopes md1 ++ merge_sort Iris.Std.String.le (Mod.scopes md2 ++ Mod.scopes md3)).Perm
          (Mod.scopes md1 ++ (Mod.scopes md2 ++ Mod.scopes md3)) :=
      List.Perm.append_left _ (merge_sort_Permutation Iris.Std.String.le _)
    have hp2 :
        (Mod.scopes md1 ++ (Mod.scopes md2 ++ Mod.scopes md3)).Perm
          ((Mod.scopes md1 ++ Mod.scopes md2) ++ Mod.scopes md3) := by
      rw [List.append_assoc]
    have hp3 :
        ((Mod.scopes md1 ++ Mod.scopes md2) ++ Mod.scopes md3).Perm
          (merge_sort Iris.Std.String.le (Mod.scopes md1 ++ Mod.scopes md2) ++
            Mod.scopes md3) :=
      (merge_sort_Permutation Iris.Std.String.le _).symm.append_right _
    exact hp1.trans (hp2.trans hp3)
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro fn
    change (union_with_uwnd (Mod.fnsems md1)
        (union_with_uwnd (Mod.fnsems md2) (Mod.fnsems md3)))[fn]? =
      (union_with_uwnd (union_with_uwnd (Mod.fnsems md1) (Mod.fnsems md2))
        (Mod.fnsems md3))[fn]?
    rw [lookup_union_with_uwnd_raw, lookup_union_with_uwnd_raw,
      lookup_union_with_uwnd_raw, lookup_union_with_uwnd_raw]
    cases (Mod.fnsems md1)[fn]? <;> cases (Mod.fnsems md2)[fn]? <;>
      cases (Mod.fnsems md3)[fn]? <;> simp [uwnd]
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro k
    change (union_with_uwnd (Mod.initial_st md1)
        (union_with_uwnd (Mod.initial_st md2) (Mod.initial_st md3)))[k]? =
      (union_with_uwnd (union_with_uwnd (Mod.initial_st md1) (Mod.initial_st md2))
        (Mod.initial_st md3))[k]?
    rw [lookup_union_with_uwnd_raw, lookup_union_with_uwnd_raw,
      lookup_union_with_uwnd_raw, lookup_union_with_uwnd_raw]
    cases (Mod.initial_st md1)[k]? <;> cases (Mod.initial_st md2)[k]? <;>
      cases (Mod.initial_st md3)[k]? <;> simp [uwnd]

@[rocq_alias mod_add_empty_l]
theorem mod_add_empty_l.{g} (md : Mod.t.{g} «Σ») : ⌽ ★ md = md := by
  apply Mod.t_eq
  · unfold Mod.add Mod.scopes Mod.empty
    simp only [List.nil_append]
    apply stronglySorted_unique_string (StronglySorted_merge_sort_string (Mod.scopes md))
      (Mod.sorted_scopes md)
    exact merge_sort_Permutation Iris.Std.String.le _
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro fn
    unfold Mod.add Mod.empty Mod.fnsems
    change (union_with_uwnd (∅ : fnsemMap.{g} «Σ») (Mod.fnsems md))[fn]? =
      (Mod.fnsems md)[fn]?
    rw [lookup_union_with_uwnd_raw]
    rw [show (∅ : fnsemMap.{g} «Σ»)[fn]? = none by
      exact Iris.Std.GMap.lookup_gmap_empty]
    cases (Mod.fnsems md)[fn]? <;> rfl
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro k
    unfold Mod.add Mod.empty Mod.initial_st
    change (union_with_uwnd (∅ : initMap.{g}) (Mod.initial_st md))[k]? =
      (Mod.initial_st md)[k]?
    rw [lookup_union_with_uwnd_raw]
    rw [show (∅ : initMap.{g})[k]? = none by
      exact Iris.Std.GMap.lookup_gmap_empty]
    cases (Mod.initial_st md)[k]? <;> rfl

@[rocq_alias mod_add_empty_r]
theorem mod_add_empty_r.{g} (md : Mod.t.{g} «Σ») : md ★ ⌽ = md := by
  apply Mod.t_eq
  · unfold Mod.add Mod.scopes Mod.empty
    simp only [List.append_nil]
    apply stronglySorted_unique_string (StronglySorted_merge_sort_string (Mod.scopes md))
      (Mod.sorted_scopes md)
    exact merge_sort_Permutation Iris.Std.String.le _
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro fn
    unfold Mod.add Mod.empty Mod.fnsems
    change (union_with_uwnd (Mod.fnsems md) (∅ : fnsemMap.{g} «Σ»))[fn]? =
      (Mod.fnsems md)[fn]?
    rw [lookup_union_with_uwnd_raw]
    rw [show (∅ : fnsemMap.{g} «Σ»)[fn]? = none by
      exact Iris.Std.GMap.lookup_gmap_empty]
    cases (Mod.fnsems md)[fn]? <;> rfl
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro k
    unfold Mod.add Mod.empty Mod.initial_st
    change (union_with_uwnd (Mod.initial_st md) (∅ : initMap.{g}))[k]? =
      (Mod.initial_st md)[k]?
    rw [lookup_union_with_uwnd_raw]
    rw [show (∅ : initMap.{g})[k]? = none by
      exact Iris.Std.GMap.lookup_gmap_empty]
    cases (Mod.initial_st md)[k]? <;> rfl

@[rocq_alias _mod_add_comm]
instance _mod_add_comm.{g} : Comm (@Eq (Mod.t.{g} «Σ»)) Mod.add where
  comm := Mod.add_comm

@[rocq_alias _mod_add_assoc]
instance _mod_add_assoc.{g} : Assoc (@Eq (Mod.t.{g} «Σ»)) Mod.add where
  assoc := mod_add_assoc

@[rocq_alias _mod_left_id]
instance _mod_left_id.{g} :
    LeftId (@Eq (Mod.t.{g} «Σ»)) (Mod.empty.{g} «Σ») Mod.add where
  left_id := by
    intro md
    exact mod_add_empty_l md

@[rocq_alias _mod_right_id]
instance _mod_right_id.{g} :
    RightId (@Eq (Mod.t.{g} «Σ»)) (Mod.empty.{g} «Σ») Mod.add where
  right_id := by
    intro md
    exact mod_add_empty_r md

end

end CRIS
