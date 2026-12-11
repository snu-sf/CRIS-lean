/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Prophecy.ProphecyIAproof
public import CRIS.Filter.CallFilter
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Prophecy module facts

Lean port of `library/prophecy/ProphecyFacts.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [prophGS «Σ»]

private abbrev fidsOf (md : Mod.t.{g+1} «Σ») : GSet String :=
  get_fids (Iris.Std.FiniteMap.dom_set (Mod.fnsems md) : GSet fname)

private abbrev fidsList (md : Mod.t.{g+1} «Σ») : List String :=
  Iris.Std.FiniteSet.toList (fidsOf («Σ» := «Σ») md : GSet String)

private theorem prophecyI_wf (mn : String) :
    Mod.wf (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) := by
  constructor
  · intro fno x hx
    simp [ProphecyI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems, ProphecyI.Mod,
      ProphecyI.fnsems, PartialMap.get?, Std.ExtTreeMap.getElem?_map] at hx
    rcases hx with ⟨y, hlookup, hx⟩
    subst x
    change PartialMap.get? (M := GMap fname) _ fno = some y at hlookup
    rw [Iris.Std.lookup_insert_Some] at hlookup
    rcases hlookup with ⟨_, hlookup⟩ | ⟨_, hlookup⟩
    · subst y
      rfl
    · rw [Iris.Std.lookup_insert_Some] at hlookup
      rcases hlookup with ⟨_, hlookup⟩ | ⟨_, hlookup⟩
      · subst y
        rfl
      · rw [Iris.Std.lookup_singleton_Some] at hlookup
        rcases hlookup with ⟨_, hlookup⟩
        subst y
        rfl
  · simp [ProphecyI.t, SMod.to_mod, Mod.scopes, SMod.scopes, ProphecyI.Mod,
      ProphecyI.scopes]

private theorem prophecyI_scopes_disjoint (md : Mod.t.{g+1} «Σ») (mn : String) :
    List.Disjoint (Mod.scopes md)
      (Mod.scopes (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)) := by
  intro x hx hI
  simp [ProphecyI.t, SMod.to_mod, Mod.scopes, SMod.scopes, ProphecyI.Mod,
    ProphecyI.scopes] at hI

private theorem prophecyI_no_entry (mn : String) :
    fname.entry ∉ FinMapDom.dom
      (Mod.fnsems (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)) := by
  intro h
  change (PartialMap.get?
    (Mod.fnsems (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn))
      fname.entry).isSome = true at h
  have hnone : PartialMap.get?
      (Mod.fnsems (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn))
        fname.entry = none := by
    unfold ProphecyI.t SMod.to_mod Mod.fnsems SMod.fnsems ProphecyI.Mod
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
    have hraw : PartialMap.get? (ProphecyI.fnsems («Σ» := «Σ») mn) fname.entry = none := by
      unfold ProphecyI.fnsems
      have hnew :
          fname.funid (fn_name (Prophecy.«new».{g} mn)) ≠ fname.entry := by
        intro h
        cases h
      have hresolve :
          fname.funid (fn_name (Prophecy.resolve.{g} mn)) ≠ fname.entry := by
        intro h
        cases h
      have hclose :
          fname.funid (fn_name (Prophecy.close.{g} mn)) ≠ fname.entry := by
        intro h
        cases h
      rw [Iris.Std.lookup_insert_ne hnew, Iris.Std.lookup_insert_ne hresolve,
        Iris.Std.lookup_singleton_ne hclose]
    change (ProphecyI.fnsems («Σ» := «Σ») mn)[fname.entry]? = none at hraw
    rw [hraw]
    rfl
  rw [hnone] at h
  simp at h

private theorem prophecyI_exports_subset (mn : String) :
    fidsOf («Σ» := «Σ»)
      (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) ⊆
    Prophecy.exports mn := by
  intro fn hfn
  rw [elem_of_get_fids_dom] at hfn
  change (PartialMap.get?
    (Mod.fnsems (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn))
      (fname.funid fn)).isSome = true at hfn
  rcases Option.isSome_iff_exists.mp hfn with ⟨v, hv⟩
  simp only [ProphecyI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems, ProphecyI.Mod,
    PartialMap.get?, Std.ExtTreeMap.getElem?_map] at hv
  cases hraw : (ProphecyI.fnsems («Σ» := «Σ») mn)[fname.funid fn]? with
  | none =>
      simp [hraw] at hv
  | some y =>
      change PartialMap.get? (ProphecyI.fnsems («Σ» := «Σ») mn) (fname.funid fn) =
        some y at hraw
      unfold ProphecyI.fnsems at hraw
      rw [Iris.Std.lookup_insert_Some] at hraw
      rcases hraw with hnew | hraw
      · rcases hnew with ⟨hkey, _⟩
        injection hkey with hname
        subst fn
        rw [Prophecy.exports, ← LawfulSet.mem_ofList]
        exact List.mem_cons_self
      · rcases hraw with ⟨_, hraw⟩
        rw [Iris.Std.lookup_insert_Some] at hraw
        rcases hraw with hresolve | hraw
        · rcases hresolve with ⟨hkey, _⟩
          injection hkey with hname
          subst fn
          rw [Prophecy.exports, ← LawfulSet.mem_ofList]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases hraw with ⟨_, hraw⟩
          rw [Iris.Std.lookup_singleton_Some] at hraw
          rcases hraw with ⟨hkey, _⟩
          injection hkey with hname
          subst fn
          rw [Prophecy.exports, ← LawfulSet.mem_ofList]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))

@[rocq_alias prophecy_exports_long]
theorem prophecy_exports_long (mn fn : String)
    (INfn : fn ∈ Prophecy.exports mn) :
    String.length fn > String.length mn := by
  rw [Prophecy.exports, ← LawfulSet.mem_ofList] at INfn
  simp [Prophecy.«new», Prophecy.resolve, Prophecy.close, fn_name, fnsig] at INfn
  rcases INfn with hnew | hresolve | hclose
  · subst fn
    rw [String.length_append]
    have hpos : 0 < String.length "φ.new" := by decide
    omega
  · subst fn
    rw [String.length_append]
    have hpos : 0 < String.length "φ.resolve" := by decide
    omega
  · subst fn
    rw [String.length_append]
    have hpos : 0 < String.length "φ.close" := by decide
    omega

private theorem fidsOf_subset_add_left (m1 m2 : Mod.t.{g+1} «Σ») :
    fidsOf («Σ» := «Σ») m1 ⊆
      fidsOf («Σ» := «Σ») (m1 ★ m2) := by
  intro fn hfn
  rw [elem_of_get_fids_dom] at hfn ⊢
  rw [Mod.dom_fnsems_add]
  exact Or.inl hfn

private theorem fidsOf_subset_add_right (m1 m2 : Mod.t.{g+1} «Σ») :
    fidsOf («Σ» := «Σ») m2 ⊆
      fidsOf («Σ» := «Σ») (m1 ★ m2) := by
  intro fn hfn
  rw [elem_of_get_fids_dom] at hfn ⊢
  rw [Mod.dom_fnsems_add]
  exact Or.inr hfn

private theorem fidsOf_disjoint_exports_of_subset
    (sz : Nat) (m mall : Mod.t.{g+1} «Σ»)
    (SUB : fidsOf («Σ» := «Σ») m ⊆
      fidsOf («Σ» := «Σ») mall)
    (SZ : sz > max (maxlen (fidsList («Σ» := «Σ») mall))
      (maxlen (Mod.scopes mall))) :
    fidsOf («Σ» := «Σ») m ## Prophecy.exports (mname_long sz) := by
  intro fn hboth
  rcases hboth with ⟨hfn, hExp⟩
  have hAll : fn ∈ fidsOf («Σ» := «Σ») mall := SUB fn hfn
  have hLen : String.length fn ≤ maxlen (fidsList («Σ» := «Σ») mall) := by
    apply elem_of_maxlen
    change fn ∈ Iris.Std.FiniteSet.toList (fidsOf («Σ» := «Σ») mall : GSet String)
    exact Iris.Std.LawfulFiniteSet.mem_toList.mpr hAll
  have hMax : maxlen (fidsList («Σ» := «Σ») mall) < sz :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) SZ
  have hLong := prophecy_exports_long (mname_long sz) fn hExp
  rw [mname_long_length] at hLong
  omega

private theorem fidsOf_disjoint_exports_for_add_right
    (sz : Nat) (m1 m2 mall : Mod.t.{g+1} «Σ»)
    (SUB : fidsOf («Σ» := «Σ») (m1 ★ m2) ⊆
      fidsOf («Σ» := «Σ») mall)
    (SZ : sz > max (maxlen (fidsList («Σ» := «Σ») mall))
      (maxlen (Mod.scopes mall))) :
    fidsOf («Σ» := «Σ») m2 ## Prophecy.exports (mname_long sz) :=
  fidsOf_disjoint_exports_of_subset («Σ» := «Σ») (sz := sz)
    (m := m2) (mall := mall)
    (fun fn hfn => SUB fn (fidsOf_subset_add_right («Σ» := «Σ») m1 m2 fn hfn))
    SZ

private theorem fidsOf_add_right_subset_left_assoc
    (mds mdt ctx : Mod.t.{g+1} «Σ») :
    fidsOf («Σ» := «Σ») (mdt ★ ctx) ⊆
      fidsOf («Σ» := «Σ») ((mds ★ mdt) ★ ctx) := by
  intro fn hfn
  rw [elem_of_get_fids_dom] at hfn ⊢
  rw [Mod.dom_fnsems_add] at hfn ⊢
  rcases hfn with hmdt | hctx
  · left
    rw [Mod.dom_fnsems_add]
    exact Or.inr hmdt
  · exact Or.inr hctx

private theorem fidsOf_ctx_subset_left_assoc
    (mds mdt ctx : Mod.t.{g+1} «Σ») :
    fidsOf («Σ» := «Σ») ctx ⊆
      fidsOf («Σ» := «Σ») ((mds ★ mdt) ★ ctx) := by
  intro fn hfn
  rw [elem_of_get_fids_dom] at hfn ⊢
  rw [Mod.dom_fnsems_add]
  exact Or.inr hfn

private theorem fidsOf_mds_ctx_subset_left_assoc
    (mds mdt ctx : Mod.t.{g+1} «Σ») :
    fidsOf («Σ» := «Σ») (mds ★ ctx) ⊆
      fidsOf («Σ» := «Σ») ((mds ★ mdt) ★ ctx) := by
  intro fn hfn
  rw [elem_of_get_fids_dom] at hfn ⊢
  rw [Mod.dom_fnsems_add] at hfn ⊢
  rcases hfn with hmds | hctx
  · left
    rw [Mod.dom_fnsems_add]
    exact Or.inl hmds
  · exact Or.inr hctx

private theorem mod_add_swap_assoc_right
    (a b c : Mod.t.{g+1} «Σ») :
    (a ★ c) ★ b = (a ★ b) ★ c := by
  rw [← mod_add_assoc, Mod.add_comm c b, mod_add_assoc]

@[rocq_alias prophecy_refines]
theorem prophecy_refines (sz : Nat) (mds mdt ctx : Mod.t.{g+1} «Σ»)
    (mdm : String → Mod.t.{g+1} «Σ»)
    (SZ : sz > max
      (maxlen (Iris.Std.FiniteSet.toList
        (get_fids (Iris.Std.FiniteMap.dom_set
          (Mod.fnsems ((mds ★ mdt) ★ ctx)) : GSet fname) : GSet String)))
      (maxlen (Mod.scopes ((mds ★ mdt) ★ ctx))))
    (Realmdm : real_mod (mdm (mname_long sz)))
    (Realctx : real_mod ctx) :
    iprop(
      refines (Γ := Γ) (α := α) (β := β)
        ((CFilter.filter (Prophecy.exports (mname_long sz)) mdt ★
          ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ»)
            (mname_long sz)) ★
          CFilter.filter (Prophecy.exports (mname_long sz)) ctx)
        ((mdm (mname_long sz) ★
          ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ»)
            (mname_long sz)) ★
          CFilter.filter (Prophecy.exports (mname_long sz)) ctx) ∗
      ProphecyA.initial_cond («Σ» := «Σ») ∗
      refines (Γ := Γ) (α := α) (β := β)
        ((mdm (mname_long sz) ★
          ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ»)
            (mname_long sz) (∅ : specmap.{g+1} «Σ»)) ★
          CFilter.filter (Prophecy.exports (mname_long sz)) ctx)
        (mds ★ CFilter.filter (Prophecy.exports (mname_long sz)) ctx)) ⊢
      refines (Γ := Γ) (α := α) (β := β) (mdt ★ ctx) (mds ★ ctx) := by
  iintro ⟨REF1, INIT, REF2⟩
  let mn := mname_long sz
  let bl := Prophecy.exports mn
  let pI := ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn
  let pA := ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
    («Σ» := «Σ») mn (∅ : specmap.{g+1} «Σ»)
  let fctx := CFilter.filter bl ctx
  iapply (refines_trans (Γ := Γ) (α := α) (β := β)
    (mdt ★ ctx) (CFilter.filter bl (mdt ★ ctx)) (mds ★ ctx))
  isplitl []
  · iapply (ctxr_refines (Γ := Γ) (α := α) (β := β)
      (mdt ★ ctx) (CFilter.filter bl (mdt ★ ctx)))
    iapply (CFilter.intro_filter (τ := τ) bl (mdt ★ ctx))
  · iapply (refines_trans (Γ := Γ) (α := α) (β := β)
      (CFilter.filter bl (mdt ★ ctx))
      (CFilter.filter bl (mdt ★ ctx) ★ pI) (mds ★ ctx))
    isplitl []
    · iapply (CFilter.intro_module (Γ := Γ) (α := α) (β := β)
        bl (mdt ★ ctx) pI)
      · exact prophecyI_wf (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn
      · exact prophecyI_scopes_disjoint (Γ := Γ) (α := α) (β := β)
          («Σ» := «Σ») (mdt ★ ctx) mn
      · exact fidsOf_disjoint_exports_of_subset («Σ» := «Σ»)
          (sz := sz) (m := mdt ★ ctx) (mall := (mds ★ mdt) ★ ctx)
          (fidsOf_add_right_subset_left_assoc («Σ» := «Σ») mds mdt ctx) SZ
      · dsimp [pI, bl, mn]
        exact prophecyI_exports_subset (Γ := Γ) (α := α) (β := β)
          («Σ» := «Σ») (mname_long sz)
      · dsimp [pI]
        exact prophecyI_no_entry (Γ := Γ) (α := α) (β := β)
          («Σ» := «Σ») mn
    · rw [CFilter.filter_app]
      iapply (refines_trans (Γ := Γ) (α := α) (β := β)
        ((CFilter.filter bl mdt ★ CFilter.filter bl ctx) ★ pI)
        ((mdm mn ★ pI) ★ fctx) (mds ★ ctx))
      isplitl [REF1]
      · rw [mod_add_swap_assoc_right («Σ» := «Σ»)
          (CFilter.filter bl mdt) pI (CFilter.filter bl ctx)]
        iexact REF1
      · iapply (refines_trans (Γ := Γ) (α := α) (β := β)
          ((mdm mn ★ pI) ★ fctx) ((mdm mn ★ fctx) ★ pA) (mds ★ ctx))
        isplitl [INIT]
        · rw [← mod_add_swap_assoc_right («Σ» := «Σ») (mdm mn) pI fctx]
          iapply (ProphIA.adequacy_refines (Γ := Γ) (α := α) (β := β)
            (τ := τ) («Σ» := «Σ») (md := mdm mn ★ fctx) (mn := mn)
            (sp := (∅ : specmap.{g+1} «Σ»))
            (real_mod_add (mdm mn) fctx Realmdm
              (CFilter.real_mod ctx bl Realctx)))
          iexact INIT
        · iapply (refines_trans (Γ := Γ) (α := α) (β := β)
            ((mdm mn ★ fctx) ★ pA) (mds ★ fctx) (mds ★ ctx))
          isplitl [REF2]
          · rw [mod_add_swap_assoc_right («Σ» := «Σ») (mdm mn) pA fctx]
            iexact REF2
          · iapply (refines_trans (Γ := Γ) (α := α) (β := β)
              (mds ★ fctx) (CFilter.filter bl (mds ★ ctx)) (mds ★ ctx))
            isplitl []
            · iapply (ctxr_refines (Γ := Γ) (α := α) (β := β)
                (mds ★ fctx) (CFilter.filter bl (mds ★ ctx)))
              rw [CFilter.filter_app]
              iapply (ctxr_frameR (Γ := Γ) (α := α) (β := β)
                mds (CFilter.filter bl mds) fctx)
              iapply (CFilter.intro_filter (τ := τ) bl mds)
            · iapply (CFilter.elim_filter (Γ := Γ) (α := α) (β := β)
                (τ := τ) bl (mds ★ ctx))
              exact fidsOf_disjoint_exports_of_subset («Σ» := «Σ»)
                (sz := sz) (m := mds ★ ctx) (mall := (mds ★ mdt) ★ ctx)
                (fidsOf_mds_ctx_subset_left_assoc («Σ» := «Σ») mds mdt ctx) SZ

@[rocq_alias prophecy_main]
theorem prophecy_main (mds mdt ctx : Mod.t.{g+1} «Σ»)
    (mdm : String → Mod.t.{g+1} «Σ») :
    (∀ mn, real_mod (mdm mn)) →
    real_mod ctx →
    iprop(
      (∀ (mn : String),
        ctx_refines (Γ := Γ) (α := α) (β := β)
          (CFilter.filter (Prophecy.exports mn) mdt ★
            ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
          (mdm mn ★
            ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)) ∗
      ProphecyA.initial_cond («Σ» := «Σ») ∗
      (∀ (mn : String),
        ctx_refines (Γ := Γ) (α := α) (β := β)
          (mdm mn ★
            ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ»)
              mn (∅ : specmap.{g+1} «Σ»))
          mds)) ⊢
      refines (Γ := Γ) (α := α) (β := β) (mdt ★ ctx) (mds ★ ctx) := by
  intro Rmdm Rctx
  let sz : Nat :=
    Nat.succ (max
      (maxlen (fidsList («Σ» := «Σ») ((mds ★ mdt) ★ ctx)))
      (maxlen (Mod.scopes ((mds ★ mdt) ★ ctx))))
  iintro ⟨REF1, INIT, REF2⟩
  iapply (prophecy_refines (Γ := Γ) (α := α) (β := β) (τ := τ)
    (sz := sz) (mds := mds) (mdt := mdt) (ctx := ctx) (mdm := mdm)
    (by
      dsimp [sz, fidsList, fidsOf]
      omega)
    (Rmdm (mname_long sz)) Rctx)
  isplitl [REF1]
  · iapply ctxr_refines
    iapply (ctxr_frameR (Γ := Γ) (α := α) (β := β)
      (CFilter.filter (Prophecy.exports (mname_long sz)) mdt ★
        ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ»)
          (mname_long sz))
      (mdm (mname_long sz) ★
        ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ»)
          (mname_long sz))
      (CFilter.filter (Prophecy.exports (mname_long sz)) ctx))
    ispecialize REF1 $$ %(mname_long sz)
    iexact REF1
  · isplitl [INIT]
    · iexact INIT
    · iapply ctxr_refines
      iapply (ctxr_frameR (Γ := Γ) (α := α) (β := β)
        (mdm (mname_long sz) ★
          ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ»)
            (mname_long sz) (∅ : specmap.{g+1} «Σ»))
        mds
        (CFilter.filter (Prophecy.exports (mname_long sz)) ctx))
      ispecialize REF2 $$ %(mname_long sz)
      iexact REF2

end

end CRIS
