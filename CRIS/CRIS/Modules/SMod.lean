/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Modules.Mod
public import CRIS.Modules.SModTr
public import CRIS.Modules.Sp
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Structural modules (CRIS port)

Lean port of `theories/modules/SMod.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

noncomputable section

@[rocq_alias fnsem_type]
abbrev fnsem_type.{g} («Σ» : GRA.{g+1}) : Type (g+2) :=
  fnsem.{g} «Σ»

@[rocq_alias fnsemmap]
abbrev fnsemmap.{g} («Σ» : GRA.{g+1}) : Type (g+2) :=
  GMap fname (Option (fnsem_type.{g} «Σ»))

@[rocq_alias fnmap]
abbrev fnmap.{u} (T : Type u) : Type u :=
  GMap fname (Option T)

namespace SMod

/-- Coq `SMod.t`. -/
@[rocq_alias SMod.t]
structure t.{g} («Σ» : GRA.{g+1}) : Type (g+3) where
  scopes : List String
  fnsems : fnsemmap.{g} «Σ»
  initial_st : initMap.{g}
  sorted_scopes : StronglySorted Iris.Std.String.le scopes
  well_scoped_fns :
    FinMap.map_Forall
      (fun _ (x : fnsem_type.{g} «Σ») =>
        (∀ (k : key) (v : Any.t.{g}),
          x.1 (EventUnit.{g})
              (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                (EventUnit.{g}) (pgE.SPut k v)) = true →
            k.scope ∈ scopes) ∧
        (∀ (k : key),
          x.1 (Any.t.{g})
              (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                (Any.t.{g}) (pgE.SGet k)) = true →
            k.scope ∈ scopes))
      (omap_id fnsems)
  well_scoped_init :
    ∀ k : key, k ∈ FinMapDom.dom initial_st → k.scope ∈ scopes
  nodup_init :
    scopes.Nodup →
      FinMap.map_Forall (fun _ (v : Option (Any.t.{g})) => v.isSome = true) initial_st

@[rocq_alias SMod.mk]
abbrev mk (scopes : List String) (fnsems : fnsemmap.{g} «Σ»)
    (initial_st : initMap.{g})
    (sorted_scopes : StronglySorted Iris.Std.String.le scopes)
    (well_scoped_fns :
      FinMap.map_Forall
        (fun _ (x : fnsem_type.{g} «Σ») =>
          (∀ (k : key) (v : Any.t.{g}),
            x.1 (EventUnit.{g})
                (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                  (EventUnit.{g}) (pgE.SPut k v)) = true →
              k.scope ∈ scopes) ∧
          (∀ (k : key),
            x.1 (Any.t.{g})
                (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                  (Any.t.{g}) (pgE.SGet k)) = true →
              k.scope ∈ scopes))
        (omap_id fnsems))
    (well_scoped_init : ∀ k : key, k ∈ FinMapDom.dom initial_st → k.scope ∈ scopes)
    (nodup_init : scopes.Nodup →
      FinMap.map_Forall (fun _ (v : Option (Any.t.{g})) => v.isSome = true) initial_st) :
    t.{g} «Σ» :=
  { scopes, fnsems, initial_st, sorted_scopes, well_scoped_fns, well_scoped_init,
    nodup_init }

@[rocq_alias SMod.scopes]
abbrev scopes (ms : t.{g} «Σ») : List String := ms.scopes

@[rocq_alias SMod.fnsems]
abbrev fnsems (ms : t.{g} «Σ») : fnsemmap.{g} «Σ» := ms.fnsems

@[rocq_alias SMod.initial_st]
abbrev initial_st (ms : t.{g} «Σ») : initMap.{g} := ms.initial_st

@[rocq_alias SMod.sorted_scopes]
abbrev sorted_scopes (ms : t.{g} «Σ») :
    StronglySorted Iris.Std.String.le (scopes ms) :=
  ms.sorted_scopes

@[rocq_alias SMod.well_scoped_fns]
abbrev well_scoped_fns (ms : t.{g} «Σ») :
    FinMap.map_Forall
      (fun _ (x : fnsem_type.{g} «Σ») =>
        (∀ (k : key) (v : Any.t.{g}),
          x.1 (EventUnit.{g})
              (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                (EventUnit.{g}) (pgE.SPut k v)) = true →
            k.scope ∈ scopes ms) ∧
        (∀ (k : key),
          x.1 (Any.t.{g})
              (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                (Any.t.{g}) (pgE.SGet k)) = true →
            k.scope ∈ scopes ms))
      (omap_id (fnsems ms)) :=
  ms.well_scoped_fns

@[rocq_alias SMod.well_scoped_init]
abbrev well_scoped_init (ms : t.{g} «Σ») :
    ∀ k : key, k ∈ FinMapDom.dom (initial_st ms) → k.scope ∈ scopes ms :=
  ms.well_scoped_init

@[rocq_alias SMod.nodup_init]
abbrev nodup_init (ms : t.{g} «Σ») :
    (scopes ms).Nodup →
      FinMap.map_Forall
        (fun _ (v : Option (Any.t.{g})) => v.isSome = true) (initial_st ms) :=
  ms.nodup_init

@[rocq_alias SMod.t_eq]
theorem t_eq (ms1 ms2 : t.{g} «Σ») :
    scopes ms1 = scopes ms2 →
    fnsems ms1 = fnsems ms2 →
    initial_st ms1 = initial_st ms2 →
    ms1 = ms2 := by
  intro hscopes hfnsems hst
  cases ms1
  cases ms2
  simp_all [scopes, fnsems, initial_st]

@[rocq_alias SMod.is_real]
def is_real (m : t.{g} «Σ») : Prop :=
  ∀ fno msk fspo fbd,
    PartialMap.get? (fnsems m) fno = some (some (msk, (fspo, fbd))) →
      fspo = none

@[rocq_alias SMod.empty]
def empty («Σ» : GRA.{g+1}) : t.{g} «Σ» :=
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

theorem add_well_scoped_fns (ms1 ms2 : t.{g} «Σ») :
    FinMap.map_Forall
      (fun _ (x : fnsem_type.{g} «Σ») =>
        (∀ (k : key) (v : Any.t.{g}),
          x.1 (EventUnit.{g})
              (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                (EventUnit.{g}) (pgE.SPut k v)) = true →
            k.scope ∈ merge_sort Iris.Std.String.le (scopes ms1 ++ scopes ms2)) ∧
        (∀ (k : key),
          x.1 (Any.t.{g})
              (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                (Any.t.{g}) (pgE.SGet k)) = true →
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

theorem add_well_scoped_init (ms1 ms2 : t.{g} «Σ») :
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
      | some _ =>
          exact (merge_sort_Permutation Iris.Std.String.le _).mem_iff.mpr
            (List.mem_append.mpr (Or.inr
              (well_scoped_init ms2 k (Iris.Std.elem_of_dom_2 h2))))
  | some _ =>
      cases h2 : PartialMap.get? (initial_st ms2) k with
      | none =>
          exact (merge_sort_Permutation Iris.Std.String.le _).mem_iff.mpr
            (List.mem_append.mpr (Or.inl
              (well_scoped_init ms1 k (Iris.Std.elem_of_dom_2 h1))))
      | some _ =>
          exact (merge_sort_Permutation Iris.Std.String.le _).mem_iff.mpr
            (List.mem_append.mpr (Or.inl
              (well_scoped_init ms1 k (Iris.Std.elem_of_dom_2 h1))))

theorem add_nodup_init (ms1 ms2 : t.{g} «Σ») :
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
      | some _ =>
          simp [h1, h2, uwnd] at hv
          subst v
          have hin1 := well_scoped_init ms1 k (Iris.Std.elem_of_dom_2 h1)
          have hin2 := well_scoped_init ms2 k (Iris.Std.elem_of_dom_2 h2)
          exact False.elim ((hdisj k.scope hin1 k.scope hin2) rfl)

@[rocq_alias SMod.add]
def add (ms1 ms2 : t.{g} «Σ») : t.{g} «Σ» :=
  { scopes := merge_sort Iris.Std.String.le (scopes ms1 ++ scopes ms2)
    fnsems := union_with_uwnd (fnsems ms1) (fnsems ms2)
    initial_st := union_with_uwnd (initial_st ms1) (initial_st ms2)
    sorted_scopes := StronglySorted_merge_sort_string _
    well_scoped_fns := add_well_scoped_fns ms1 ms2
    well_scoped_init := add_well_scoped_init ms1 ms2
    nodup_init := add_nodup_init ms1 ms2 }

@[rocq_alias SMod.add_comm]
theorem add_comm (ms1 ms2 : t.{g} «Σ») : add ms1 ms2 = add ms2 ms1 := by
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

variable {Γ : HRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

def fnsem_to_mod {Γ : HRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») (x : fnsem_type.{g} «Σ») :
    mod_fnsem.{g} «Σ» :=
  (x.1, SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp x.2)

@[rocq_alias SMod.to_mod]
def to_mod {Γ : HRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») (ms : t.{g} «Σ») : Mod.t.{g} «Σ» :=
  { scopes := scopes ms
    fnsems := Std.ExtTreeMap.map
      (fun _ => Option.map (fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp))
      (fnsems ms)
    initial_st := initial_st ms
    sorted_scopes := sorted_scopes ms
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at hx
      cases hfn : (fnsems ms)[fno]? with
      | none => simp [hfn] at hx
      | some opt =>
          cases opt with
          | none => simp [hfn] at hx
          | some sm =>
              simp [hfn, fnsem_to_mod] at hx
              subst x
              have hlookup : PartialMap.get? (omap_id (fnsems ms)) fno = some sm := by
                rw [lookup_omap_id]
                simp [PartialMap.get?, hfn]
              exact well_scoped_fns ms fno sm hlookup
    well_scoped_init := well_scoped_init ms
    nodup_init := nodup_init ms }

@[rocq_alias SMod.to_mod_add]
theorem to_mod_add (sp : specmap.{g} «Σ») (ms1 ms2 : t.{g} «Σ») :
    to_mod (Γ := Γ) (α := α) (β := β) sp (add ms1 ms2) =
      Mod.add (to_mod (Γ := Γ) (α := α) (β := β) sp ms1)
        (to_mod (Γ := Γ) (α := α) (β := β) sp ms2) := by
  apply Mod.t_eq
  · rfl
  · unfold to_mod Mod.add Mod.fnsems SMod.fnsems
    exact union_with_uwnd_map (fnsems ms1) (fnsems ms2)
      (fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp)
  · rfl

@[rocq_alias SMod.addL]
def addL (ms : List (t.{g} «Σ»)) : t.{g} «Σ» :=
  ms.foldr add (empty.{g} «Σ»)

@[rocq_alias SMod.to_mod_addL]
theorem to_mod_addL (sp : specmap.{g} «Σ») (mds : List (t.{g} «Σ»)) :
    to_mod (Γ := Γ) (α := α) (β := β) sp (addL mds) =
      Mod.addL (mds.map (to_mod (Γ := Γ) (α := α) (β := β) sp)) := by
  induction mds with
  | nil =>
      apply Mod.t_eq
      · simp [to_mod, addL, Mod.addL, SMod.empty, Mod.empty]
      · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
        intro fn
        simp only [addL, Mod.addL, List.foldr_nil, List.map_nil]
        unfold to_mod SMod.empty Mod.empty SMod.fnsems Mod.fnsems
        rw [Std.ExtTreeMap.getElem?_map]
        simp
      · simp [to_mod, addL, Mod.addL, SMod.empty, Mod.empty]
  | cons md mds ih =>
      simp [addL, Mod.addL]
      unfold addL at ih
      rw [to_mod_add, ih]
      rfl

def update_spec_fnsem (f : Option (fspec_rel.{g} «Σ») → Option (fspec_rel.{g} «Σ»))
    (x : fnsem_type.{g} «Σ») : fnsem_type.{g} «Σ» :=
  (x.1, (f x.2.1, x.2.2))

@[rocq_alias SMod.update_spec]
def update_spec (f : Option (fspec_rel.{g} «Σ») → Option (fspec_rel.{g} «Σ»))
    (ms : t.{g} «Σ») : t.{g} «Σ» :=
  { scopes := scopes ms
    fnsems := Std.ExtTreeMap.map (fun _ => Option.map (update_spec_fnsem f)) (fnsems ms)
    initial_st := initial_st ms
    sorted_scopes := sorted_scopes ms
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at hx
      cases hfn : (fnsems ms)[fno]? with
      | none => simp [hfn] at hx
      | some opt =>
          cases opt with
          | none => simp [hfn] at hx
          | some sm =>
              simp [hfn, update_spec_fnsem] at hx
              subst x
              have hlookup : PartialMap.get? (omap_id (fnsems ms)) fno = some sm := by
                rw [lookup_omap_id]
                simp [PartialMap.get?, hfn]
              exact well_scoped_fns ms fno sm hlookup
    well_scoped_init := well_scoped_init ms
    nodup_init := nodup_init ms }

def filter_fnsem (mskF : emask.{g} «Σ» → emask.{g} «Σ»)
    (x : fnsem_type.{g} «Σ») : fnsem_type.{g} «Σ» :=
  (msk_and x.1 (mskF x.1), x.2)

@[rocq_alias SMod.filter]
def filter (mskF : emask.{g} «Σ» → emask.{g} «Σ»)
    (ms : t.{g} «Σ») : t.{g} «Σ» :=
  { scopes := scopes ms
    fnsems := Std.ExtTreeMap.map (fun _ => Option.map (filter_fnsem mskF)) (fnsems ms)
    initial_st := initial_st ms
    sorted_scopes := sorted_scopes ms
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at hx
      cases hfn : (fnsems ms)[fno]? with
      | none => simp [hfn] at hx
      | some opt =>
          cases opt with
          | none => simp [hfn] at hx
          | some sm =>
              simp [hfn, filter_fnsem] at hx
              subst x
              have hlookup : PartialMap.get? (omap_id (fnsems ms)) fno = some sm := by
                rw [lookup_omap_id]
                simp [PartialMap.get?, hfn]
              have hbase := well_scoped_fns ms fno sm hlookup
              constructor
              · intro k v hmask
                have hboth :
                    sm.1 (EventUnit.{g})
                        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                          (EventUnit.{g}) (pgE.SPut k v)) = true ∧
                      (mskF sm.1) (EventUnit.{g})
                        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                          (EventUnit.{g}) (pgE.SPut k v)) = true := by
                  simpa [msk_and, Bool.and_eq_true] using hmask
                exact hbase.1 k v hboth.1
              · intro k hmask
                have hboth :
                    sm.1 (Any.t.{g})
                        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                          (Any.t.{g}) (pgE.SGet k)) = true ∧
                      (mskF sm.1) (Any.t.{g})
                        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                          (Any.t.{g}) (pgE.SGet k)) = true := by
                  simpa [msk_and, Bool.and_eq_true] using hmask
                exact hbase.2 k hboth.1
    well_scoped_init := well_scoped_init ms
    nodup_init := nodup_init ms }

omit [concGS «Σ»] in
@[rocq_alias SMod.filter_add]
theorem filter_add (mskF : emask.{g} «Σ» → emask.{g} «Σ»)
    (ms1 ms2 : t.{g} «Σ») :
    filter mskF (add ms1 ms2) = add (filter mskF ms1) (filter mskF ms2) := by
  apply t_eq
  · rfl
  · unfold filter add SMod.fnsems
    exact union_with_uwnd_map (fnsems ms1) (fnsems ms2) (filter_fnsem mskF)
  · rfl

def fnsem_to_mod_cancel {Γ : HRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») (x : fnsem_type.{g} «Σ») :
    mod_fnsem.{g} «Σ» :=
  (x.1, SModTr.trans_cancel (Γ := Γ) (α := α) (β := β) sp x)

@[rocq_alias SMod.to_mod_cancel]
def to_mod_cancel {Γ : HRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») (ms : t.{g} «Σ») : Mod.t.{g} «Σ» :=
  { scopes := scopes ms
    fnsems := Std.ExtTreeMap.map
      (fun _ => Option.map
        (fnsem_to_mod_cancel (Γ := Γ) (α := α) (β := β) sp))
      (fnsems ms)
    initial_st := initial_st ms
    sorted_scopes := sorted_scopes ms
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at hx
      cases hfn : (fnsems ms)[fno]? with
      | none => simp [hfn] at hx
      | some opt =>
          cases opt with
          | none => simp [hfn] at hx
          | some sm =>
              simp [hfn, fnsem_to_mod_cancel] at hx
              subst x
              have hlookup : PartialMap.get? (omap_id (fnsems ms)) fno = some sm := by
                rw [lookup_omap_id]
                simp [PartialMap.get?, hfn]
              exact well_scoped_fns ms fno sm hlookup
    well_scoped_init := well_scoped_init ms
    nodup_init := nodup_init ms }

@[rocq_alias SMod.to_mod_cancel_add]
theorem to_mod_cancel_add (sp : specmap.{g} «Σ») (ms1 ms2 : t.{g} «Σ») :
    to_mod_cancel (Γ := Γ) (α := α) (β := β) sp (add ms1 ms2) =
      Mod.add (to_mod_cancel (Γ := Γ) (α := α) (β := β) sp ms1)
        (to_mod_cancel (Γ := Γ) (α := α) (β := β) sp ms2) := by
  apply Mod.t_eq
  · rfl
  · unfold to_mod_cancel Mod.add Mod.fnsems SMod.fnsems
    exact union_with_uwnd_map (fnsems ms1) (fnsems ms2)
      (fnsem_to_mod_cancel (Γ := Γ) (α := α) (β := β) sp)
  · rfl

def cancel_fnsem (x : fnsem_type.{g} «Σ») : fnsem_type.{g} «Σ» :=
  (x.1, (none, x.2.2))

@[rocq_alias SMod.cancel]
def cancel (ms : t.{g} «Σ») : t.{g} «Σ» :=
  { scopes := scopes ms
    fnsems := Std.ExtTreeMap.map (fun _ => Option.map cancel_fnsem) (fnsems ms)
    initial_st := initial_st ms
    sorted_scopes := sorted_scopes ms
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at hx
      cases hfn : (fnsems ms)[fno]? with
      | none => simp [hfn] at hx
      | some opt =>
          cases opt with
          | none => simp [hfn] at hx
          | some sm =>
              simp [hfn, cancel_fnsem] at hx
              subst x
              have hlookup : PartialMap.get? (omap_id (fnsems ms)) fno = some sm := by
                rw [lookup_omap_id]
                simp [PartialMap.get?, hfn]
              exact well_scoped_fns ms fno sm hlookup
    well_scoped_init := well_scoped_init ms
    nodup_init := nodup_init ms }

omit [concGS «Σ»] in
@[rocq_alias SMod.cancel_add]
theorem cancel_add (ms1 ms2 : t.{g} «Σ») :
    cancel (add ms1 ms2) = add (cancel ms1) (cancel ms2) := by
  apply t_eq
  · rfl
  · unfold cancel add SMod.fnsems
    exact union_with_uwnd_map (fnsems ms1) (fnsems ms2) cancel_fnsem
  · rfl

@[rocq_alias SMod.sp_core_from]
def sp_core_from (md : t.{g} «Σ») : GMap fname (fspec_rel.{g} «Σ») :=
  omap_id (Std.ExtTreeMap.map (fun _ (x : fnsem_type.{g} «Σ») => x.2.1)
    (omap_id (fnsems md)))

@[rocq_alias SMod.sp_from]
def sp_from (md : t.{g} «Σ») : specmap.{g} «Σ» :=
  (sp_core_from md, true)

@[rocq_alias SMod.cancellable]
def cancellable (ms : t.{g} «Σ») : Prop :=
  FinMap.map_Forall
    (fun _ v =>
      match v with
      | some (msk, _) => img_msk msk ∧ call_msk msk
      | none => True)
    (fnsems ms)

omit [concGS «Σ»] in
@[rocq_alias SMod.sp_core_from_lookup]
theorem sp_core_from_lookup (fn : fname) (fspo : fspec_rel.{g} «Σ») (m : t.{g} «Σ»)
    (LU : PartialMap.get? (sp_core_from m) fn = some fspo) :
    ∃ msk fbd,
      PartialMap.get? (fnsems m) fn = some (some (msk, (some fspo, fbd))) := by
  unfold sp_core_from at LU
  rw [lookup_omap_id] at LU
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at LU
  cases hfn : (fnsems m)[fn]? with
  | none => simp [hfn] at LU
  | some opt =>
      cases opt with
      | none => simp [hfn] at LU
      | some sm =>
          cases sm with
          | mk msk sem =>
              cases sem with
              | mk fsp bd =>
                  cases fsp with
                  | none => simp [hfn] at LU
                  | some fsp' =>
                      simp [hfn] at LU
                      subst fspo
                      exact ⟨msk, bd, by simp [PartialMap.get?, hfn]⟩

omit [concGS «Σ»] in
@[rocq_alias SMod.sp_core_from_add_lookup]
theorem sp_core_from_add_lookup (fn : fname) (fspo : fspec_rel.{g} «Σ»)
    (m1 m2 : t.{g} «Σ»)
    (LU : PartialMap.get? (sp_core_from (add m1 m2)) fn = some fspo) :
    (PartialMap.get? (sp_core_from m1) fn = some fspo ∧
        PartialMap.get? (sp_core_from m2) fn = none) ∨
      (PartialMap.get? (sp_core_from m1) fn = none ∧
        PartialMap.get? (sp_core_from m2) fn = some fspo) := by
  obtain ⟨msk, fbd, hlookup⟩ := sp_core_from_lookup fn fspo (add m1 m2) LU
  unfold add SMod.fnsems at hlookup
  rw [lookup_union_with_uwnd] at hlookup
  cases h1 : (fnsems m1)[fn]? with
  | none =>
      cases h2 : (fnsems m2)[fn]? with
      | none => simp [PartialMap.get?, h1, h2] at hlookup
      | some opt2 =>
          cases opt2 with
          | none => simp [PartialMap.get?, h1, h2] at hlookup
          | some sm2 =>
              cases sm2 with
              | mk msk2 sem2 =>
                  cases sem2 with
                  | mk fsp2 bd2 =>
                      cases fsp2 with
                      | none => simp [PartialMap.get?, h1, h2] at hlookup
                      | some fsp2' =>
                          simp [PartialMap.get?, h1, h2] at hlookup
                          rcases hlookup with ⟨_, hfsp, _⟩
                          subst fspo
                          right
                          constructor
                          · unfold sp_core_from
                            simp [PartialMap.get?, h1]
                          · unfold sp_core_from
                            simp [PartialMap.get?, h2]
  | some opt1 =>
      cases h2 : (fnsems m2)[fn]? with
      | none =>
          cases opt1 with
          | none => simp [PartialMap.get?, h1, h2] at hlookup
          | some sm1 =>
              cases sm1 with
              | mk msk1 sem1 =>
                  cases sem1 with
                  | mk fsp1 bd1 =>
                      cases fsp1 with
                      | none => simp [PartialMap.get?, h1, h2] at hlookup
                      | some fsp1' =>
                          simp [PartialMap.get?, h1, h2] at hlookup
                          rcases hlookup with ⟨_, hfsp, _⟩
                          subst fspo
                          left
                          constructor
                          · unfold sp_core_from
                            simp [PartialMap.get?, h1]
                          · unfold sp_core_from
                            simp [PartialMap.get?, h2]
      | some opt2 =>
          cases opt1 <;> cases opt2 <;> simp [PartialMap.get?, h1, h2, uwnd] at hlookup

omit [concGS «Σ»] in
@[rocq_alias SMod.cancellable_add]
theorem cancellable_add (ms1 ms2 : t.{g} «Σ») :
    cancellable ms1 → cancellable ms2 → cancellable (add ms1 ms2) := by
  intro h1 h2 fn v hv
  unfold cancellable at h1 h2
  unfold add SMod.fnsems at hv
  rw [lookup_union_with_uwnd] at hv
  cases hm1 : PartialMap.get? (fnsems ms1) fn with
  | none =>
      cases hm2 : PartialMap.get? (fnsems ms2) fn with
      | none => simp [hm1, hm2] at hv
      | some v2 =>
          simp [hm1, hm2] at hv
          subst v
          exact h2 fn v2 hm2
  | some v1 =>
      cases hm2 : PartialMap.get? (fnsems ms2) fn with
      | none =>
          simp [hm1, hm2] at hv
          subst v
          exact h1 fn v1 hm1
      | some v2 =>
          simp [hm1, hm2, uwnd] at hv
          subst v
          trivial

end SMod

scoped infixr:60 " ☆ " => SMod.add

@[rocq_alias lookup_sp_from]
theorem lookup_sp_from.{g} {«Σ» : GRA.{g+1}} (md : SMod.t.{g} «Σ») (fn : String)
    (kboo : Option (Option (fnsem_type.{g} «Σ»)))
    (FIND : PartialMap.get? (SMod.fnsems md) (fname.funid fn) = kboo) :
    PartialMap.get? (SMod.sp_core_from md) (fname.funid fn) =
      match kboo with
      | none => none
      | some none => none
      | some (some x) => x.2.1
      := by
  change (SMod.fnsems md)[fname.funid fn]? = kboo at FIND
  unfold SMod.sp_core_from
  rw [lookup_omap_id]
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  simp [FIND]
  cases kboo with
  | none => rfl
  | some opt =>
      cases opt with
      | none => rfl
      | some kb =>
          cases kb with
          | mk msk sem =>
              cases sem with
              | mk fsp bd =>
                  cases fsp <;> rfl

end

end CRIS
