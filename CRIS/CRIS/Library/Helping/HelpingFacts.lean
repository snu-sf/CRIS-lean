/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproof
import CRIS.Library.Helping.HelpingTactics
import CRIS.Library.Helping.HelpingOnOffResource
public import CRIS.Filter.CallFilter
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping module facts

Lean port of `library/helping/HelpingFacts.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Agree
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped CRIS
open scoped PartialMap

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

universe g

namespace HelpingResources

variable {«Σ» : GRA.{g+2}} [hhelp : helpingGS.{g} «Σ»]

@[rocq_alias help_init_cond]
def help_init_cond : iProp «Σ» :=
  iprop(hinv_ownE (hhelp := hhelp) (⊤ : CoPset) ∗
    help_erasure_init_cond (hhelp := hhelp))

end HelpingResources

export HelpingResources (help_init_cond)

@[rocq_alias help_alloc]
theorem help_alloc {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} [subHG Γ «Σ»]
    [hpre : helpingGpreS.{g} Γ.toGRA] :
    ⊢@{iProp «Σ»} o=> ∃ (hhelp : helpingGS.{g} «Σ»),
      help_init_cond (hhelp := hhelp) := by
  let hpreSem : helpingGpreS.{g} «Σ» :=
    subHG_helpingGpreS (Γ := Γ) («Σ» := «Σ») hpre
  let initR : helpingRA.{g} :=
    HelpingResources.hinvOwnER (⊤ : CoPset) •
      HelpingResources.helpAuthR (∅ : GMap Nat help_state.{g})
  have Hvalid : ✓ initR := by
    unfold initR HelpingResources.hinvOwnER HelpingResources.helpAuthR
    constructor
    · trivial
    · exact GMapView.auth_valid
        (Iris.Std.PartialMap.map (Agree.toAgree (α := help_state.{g}))
          (∅ : GMap Nat help_state.{g}))
  imod (own_alloc («Σ» := «Σ») (A := helpingRA.{g})
    (iA := hpreSem.helping_inG) (a := initR) Hvalid) as (γh) Hinit
  let hhelp : helpingGS.{g} «Σ» :=
    { tohelpingGpreS := hpreSem
      help_name := γh }
  iapply own_bupd_intro
  iexists hhelp
  ihave Hinit := (BIBase.Entails.of_eq (own_op γh
    (HelpingResources.hinvOwnER (⊤ : CoPset))
    (HelpingResources.helpAuthR (∅ : GMap Nat help_state.{g})))) $$ Hinit
  unfold HelpingResources.help_init_cond HelpingResources.hinv_ownE
    HelpingResources.help_erasure_init_cond HelpingResources.HelpAuth
  iexact Hinit

section Helping

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α]
variable [hcris : crisG Γ «Σ» α β τ]
variable [hsch : schGS Γ «Σ» α]
variable [hhelp : helpingGS.{g} «Σ»]

@[rocq_alias helping_on_wf]
theorem helping_on_wf (mn : String) (jobs :
    SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g})) :
    Mod.wf (HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs) := by
  constructor
  · intro fno x hx
    simp [HelpingOn.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
      HelpingOn.Mod, HelpingOn.fnsems, PartialMap.get?,
      Std.ExtTreeMap.getElem?_map] at hx
    rcases hx with ⟨y, hlookup, hx⟩
    subst x
    change PartialMap.get? (M := GMap fname) _ fno = some y at hlookup
    rw [Iris.Std.lookup_insert_Some] at hlookup
    rcases hlookup with ⟨_, hlookup⟩ | ⟨_, hlookup⟩
    · subst y
      rfl
    · rw [Iris.Std.lookup_singleton_Some] at hlookup
      rcases hlookup with ⟨_, hlookup⟩
      subst y
      rfl
  · simp [HelpingOn.t, SMod.to_mod, Mod.scopes, SMod.scopes,
      HelpingOn.Mod, HelpingOn.scopes]

@[rocq_alias helping_dummy_wf]
theorem helping_dummy_wf (mn : String) :
    Mod.wf (HelpingDummy.t (Γ := Γ) (α := α) (β := β) mn) := by
  constructor
  · intro fno x hx
    simp [HelpingDummy.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
      HelpingDummy.Mod, HelpingDummy.fnsems, PartialMap.get?,
      Std.ExtTreeMap.getElem?_map] at hx
    rcases hx with ⟨y, hlookup, hx⟩
    subst x
    change PartialMap.get? (M := GMap fname) _ fno = some y at hlookup
    rw [Iris.Std.lookup_insert_Some] at hlookup
    rcases hlookup with ⟨_, hlookup⟩ | ⟨_, hlookup⟩
    · subst y
      rfl
    · rw [Iris.Std.lookup_singleton_Some] at hlookup
      rcases hlookup with ⟨_, hlookup⟩
      subst y
      rfl
  · simp [HelpingDummy.t, SMod.to_mod, Mod.scopes, SMod.scopes,
      HelpingDummy.Mod, HelpingDummy.scopes]

@[rocq_alias helping_exports_long]
theorem helping_exports_long (mn fn : String) :
    fn ∈ Helping.exports mn → String.length fn > String.length mn := by
  intro hmem
  rw [Helping.exports, ← LawfulSet.mem_ofList] at hmem
  simp [Helping.run, Helping.help] at hmem
  rcases hmem with hrun | hhelp
  · subst fn
    simp [String.length_append]
    native_decide
  · subst fn
    simp [String.length_append]
    native_decide

private abbrev fidsOf (md : Mod.t.{g+1} «Σ») : GSet String :=
  get_fids (Iris.Std.FiniteMap.dom_set (Mod.fnsems md) : GSet fname)

private abbrev fidsList (md : Mod.t.{g+1} «Σ») : List String :=
  Iris.Std.FiniteSet.toList (fidsOf («Σ» := «Σ») md : GSet String)

private theorem fidsOf_filter_subset (bl : GSet String) (m : Mod.t.{g+1} «Σ») :
    fidsOf («Σ» := «Σ») (CFilter.filter bl m) ⊆ fidsOf («Σ» := «Σ») m := by
  intro fn hfn
  rw [elem_of_get_fids_dom] at hfn ⊢
  change (PartialMap.get? (Mod.fnsems (CFilter.filter bl m))
    (fname.funid fn)).isSome = true at hfn
  change (PartialMap.get? (Mod.fnsems m) (fname.funid fn)).isSome = true
  simpa [CFilter.filter_fnsems, PartialMap.get?,
    Std.ExtTreeMap.getElem?_map] using hfn

private theorem fidsOf_start_subset_all (fns : GSet String)
    (mA mI sch ctx : Mod.t.{g+1} «Σ») :
    fidsOf («Σ» := «Σ») (mI ★ CFilter.filter fns (sch ★ ctx)) ⊆
      fidsOf («Σ» := «Σ») (((mA ★ mI) ★ sch) ★ ctx) := by
  intro fn hfn
  rw [elem_of_get_fids_dom] at hfn ⊢
  rw [Mod.dom_fnsems_add] at hfn
  rw [Mod.dom_fnsems_add]
  rcases hfn with hI | hschctxFiltered
  · left
    rw [Mod.dom_fnsems_add]
    left
    rw [Mod.dom_fnsems_add]
    exact Or.inr hI
  · have hschctx : fn ∈ fidsOf («Σ» := «Σ») (sch ★ ctx) :=
      fidsOf_filter_subset («Σ» := «Σ») fns (sch ★ ctx) fn (by
        rw [elem_of_get_fids_dom]
        exact hschctxFiltered)
    rw [elem_of_get_fids_dom] at hschctx
    rw [Mod.dom_fnsems_add] at hschctx
    rcases hschctx with hsch | hctx
    · left
      rw [Mod.dom_fnsems_add]
      exact Or.inr hsch
    · exact Or.inr hctx

private theorem fidsOf_disjoint_helping_exports_of_subset
    (sz : Nat) (m mall : Mod.t.{g+1} «Σ»)
    (SUB : fidsOf («Σ» := «Σ») m ⊆ fidsOf («Σ» := «Σ») mall)
    (SZ : sz > max (maxlen (fidsList («Σ» := «Σ») mall))
      (maxlen (Mod.scopes mall))) :
    fidsOf («Σ» := «Σ») m ## Helping.exports (mname_long sz) := by
  intro fn hboth
  rcases hboth with ⟨hfn, hExp⟩
  have hAll : fn ∈ fidsOf («Σ» := «Σ») mall := SUB fn hfn
  have hLen : String.length fn ≤ maxlen (fidsList («Σ» := «Σ») mall) := by
    apply elem_of_maxlen
    change fn ∈ Iris.Std.FiniteSet.toList
      (fidsOf («Σ» := «Σ») mall : GSet String)
    exact Iris.Std.LawfulFiniteSet.mem_toList.mpr hAll
  have hMax : maxlen (fidsList («Σ» := «Σ») mall) < sz :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) SZ
  have hLong := helping_exports_long (mname_long sz) fn hExp
  rw [mname_long_length] at hLong
  omega

private theorem helping_dummy_no_entry (mn : String) :
    fname.entry ∉ FinMapDom.dom
      (Mod.fnsems (HelpingDummy.t (Γ := Γ) (α := α) (β := β)
        («Σ» := «Σ») mn)) := by
  intro h
  change (PartialMap.get?
    (Mod.fnsems (HelpingDummy.t (Γ := Γ) (α := α) (β := β)
      («Σ» := «Σ») mn)) fname.entry).isSome = true at h
  have hhelp : fname.funid (Helping.help mn) ≠ fname.entry := by
    intro h
    cases h
  have hrun : fname.funid (Helping.run mn) ≠ fname.entry := by
    intro h
    cases h
  have hraw : PartialMap.get? (HelpingDummy.fnsems («Σ» := «Σ») mn)
      fname.entry = none := by
    unfold HelpingDummy.fnsems
    rw [Iris.Std.lookup_insert_ne hhelp, Iris.Std.lookup_singleton_ne hrun]
  have hnone : PartialMap.get?
      (Mod.fnsems (HelpingDummy.t (Γ := Γ) (α := α) (β := β)
        («Σ» := «Σ») mn)) fname.entry = none := by
    unfold HelpingDummy.t SMod.to_mod Mod.fnsems SMod.fnsems HelpingDummy.Mod
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
    change Option.map (Option.map (SMod.fnsem_to_mod ∅))
      (PartialMap.get? (HelpingDummy.fnsems («Σ» := «Σ») mn)
        fname.entry) = none
    rw [hraw]
    rfl
  rw [hnone] at h
  simp at h

private theorem helping_dummy_exports_subset (mn : String) :
    fidsOf («Σ» := «Σ»)
      (HelpingDummy.t (Γ := Γ) (α := α) (β := β)
        («Σ» := «Σ») mn) ⊆ Helping.exports mn := by
  intro fn hfn
  rw [elem_of_get_fids_dom] at hfn
  change (PartialMap.get?
    (Mod.fnsems (HelpingDummy.t (Γ := Γ) (α := α) (β := β)
      («Σ» := «Σ») mn)) (fname.funid fn)).isSome = true at hfn
  rcases Option.isSome_iff_exists.mp hfn with ⟨v, hv⟩
  simp only [HelpingDummy.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    HelpingDummy.Mod, PartialMap.get?, Std.ExtTreeMap.getElem?_map] at hv
  cases hraw : (HelpingDummy.fnsems («Σ» := «Σ») mn)[fname.funid fn]? with
  | none =>
      simp [hraw] at hv
  | some y =>
      change PartialMap.get? (HelpingDummy.fnsems («Σ» := «Σ») mn)
        (fname.funid fn) = some y at hraw
      unfold HelpingDummy.fnsems at hraw
      rw [Iris.Std.lookup_insert_Some] at hraw
      rcases hraw with hhelp | hraw
      · rcases hhelp with ⟨hkey, _⟩
        injection hkey with hname
        subst fn
        rw [Helping.exports, ← LawfulSet.mem_ofList]
        exact List.mem_cons_of_mem _
          (List.mem_singleton_self (Helping.help mn))
      · rcases hraw with ⟨_, hraw⟩
        rw [Iris.Std.lookup_singleton_Some] at hraw
        rcases hraw with ⟨hkey, _⟩
        injection hkey with hname
        subst fn
        rw [Helping.exports, ← LawfulSet.mem_ofList]
        exact List.mem_cons_self

private theorem mod_swap_assoc_right (a b c : Mod.t.{g+1} «Σ») :
    (a ★ c) ★ b = (a ★ b) ★ c := by
  rw [← mod_add_assoc, Mod.add_comm c b, mod_add_assoc]

private theorem helping_onoff_frame_eq (m md fsch fctx : Mod.t.{g+1} «Σ») :
    m ★ ((md ★ fsch) ★ fctx) = (m ★ (fsch ★ fctx)) ★ md := by
  calc
    m ★ ((md ★ fsch) ★ fctx) = ((m ★ md) ★ fsch) ★ fctx := by
      rw [mod_add_assoc m (md ★ fsch) fctx]
      rw [mod_add_assoc m md fsch]
    _ = ((m ★ md) ★ fctx) ★ fsch :=
      mod_swap_assoc_right (m ★ md) fctx fsch
    _ = (m ★ md) ★ (fctx ★ fsch) :=
      (mod_add_assoc (m ★ md) fctx fsch).symm
    _ = (m ★ (fctx ★ fsch)) ★ md :=
      mod_swap_assoc_right m (fctx ★ fsch) md
    _ = (m ★ (fsch ★ fctx)) ★ md := by
      rw [Mod.add_comm fctx fsch]

private theorem helping_main_dummy_eq (bl : GSet String)
    (mI mE sch ctx dummy : Mod.t.{g+1} «Σ») :
    ((CFilter.filter bl (mI ★ mE ★ sch) ★ dummy) ★
        CFilter.filter bl ctx) =
      ((CFilter.filter bl mI ★
          CFilter.filter (bl ∪ (∅ : GSet String)) (sch ★ mE ★ ctx)) ★
        dummy) := by
  simp [CFilter.filter_app]
  conv_lhs =>
    rw [mod_add_assoc (CFilter.filter bl mI) (CFilter.filter bl mE)
      (CFilter.filter bl sch)]
    rw [mod_swap_assoc_right
      ((CFilter.filter bl mI ★ CFilter.filter bl mE) ★ CFilter.filter bl sch)
      (CFilter.filter bl ctx) dummy]
    rw [mod_swap_assoc_right (CFilter.filter bl mI) (CFilter.filter bl sch)
      (CFilter.filter bl mE)]
  conv_rhs =>
    rw [mod_add_assoc (CFilter.filter bl mI) (CFilter.filter bl sch)
      (CFilter.filter bl mE ★ CFilter.filter bl ctx)]
    rw [mod_add_assoc (CFilter.filter bl mI ★ CFilter.filter bl sch)
      (CFilter.filter bl mE) (CFilter.filter bl ctx)]

private theorem helping_main_tail_eq (bl : GSet String)
    (m mE sch ctx tail : Mod.t.{g+1} «Σ») :
    (((m ★ CFilter.filter bl (mE ★ sch)) ★ tail) ★
        CFilter.filter bl ctx) =
      ((m ★ CFilter.filter (bl ∪ (∅ : GSet String))
        (sch ★ mE ★ ctx)) ★ tail) := by
  simp [CFilter.filter_app]
  conv_lhs =>
    rw [mod_add_assoc m (CFilter.filter bl mE) (CFilter.filter bl sch)]
    rw [mod_swap_assoc_right ((m ★ CFilter.filter bl mE) ★ CFilter.filter bl sch)
      (CFilter.filter bl ctx) tail]
    rw [mod_swap_assoc_right m (CFilter.filter bl sch) (CFilter.filter bl mE)]
  conv_rhs =>
    rw [mod_add_assoc m (CFilter.filter bl sch)
      (CFilter.filter bl mE ★ CFilter.filter bl ctx)]
    rw [mod_add_assoc (m ★ CFilter.filter bl sch)
      (CFilter.filter bl mE) (CFilter.filter bl ctx)]

private theorem helping_main_no_tail_eq (bl : GSet String)
    (m mE sch ctx : Mod.t.{g+1} «Σ») :
    ((m ★ CFilter.filter bl (mE ★ sch)) ★ CFilter.filter bl ctx) =
      (m ★ CFilter.filter (bl ∪ (∅ : GSet String))
        (sch ★ mE ★ ctx)) := by
  simp [CFilter.filter_app]
  conv_lhs =>
    rw [mod_add_assoc m (CFilter.filter bl mE) (CFilter.filter bl sch)]
    rw [mod_swap_assoc_right m (CFilter.filter bl sch) (CFilter.filter bl mE)]
  conv_rhs =>
    rw [mod_add_assoc m (CFilter.filter bl sch)
      (CFilter.filter bl mE ★ CFilter.filter bl ctx)]
    rw [mod_add_assoc (m ★ CFilter.filter bl sch)
      (CFilter.filter bl mE) (CFilter.filter bl ctx)]

private theorem helping_main_source_eq (mI mE sch ctx : Mod.t.{g+1} «Σ») :
    mI ★ CFilter.filter (∅ : GSet String) (sch ★ (mE ★ ctx)) =
      ((mI ★ mE) ★ sch) ★ ctx := by
  rw [CFilter.filter_empty]
  rw [mod_add_assoc mI sch (mE ★ ctx)]
  rw [mod_add_assoc (mI ★ sch) mE ctx]
  rw [← mod_add_assoc mI sch mE]
  rw [Mod.add_comm sch mE]
  rw [mod_add_assoc mI mE sch]

private theorem helping_main_target_eq (mA mE sch ctx : Mod.t.{g+1} «Σ») :
    (mA ★ sch) ★ (mE ★ ctx) = ((mA ★ mE) ★ sch) ★ ctx := by
  rw [mod_add_assoc (mA ★ sch) mE ctx]
  rw [← mod_add_assoc mA sch mE]
  rw [Mod.add_comm sch mE]
  rw [mod_add_assoc mA mE sch]

@[rocq_alias helping_refines_internal]
private theorem helping_refines_internal (fns : GSet String)
    (mM : String → Mod.t.{g+1} «Σ») (mA mI ctx : Mod.t.{g+1} «Σ»)
    (jobs : SAny.t.{g} → itree (crisE.{g+1} «Σ»)
      (SAny.t.{g} ⊕ SAny.t.{g}))
    (DISJ : fidsOf («Σ» := «Σ»)
      ((mA ★ SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)) ★ ctx) ## fns) :
    (iprop(
      help_erasure_init_cond (hhelp := hhelp) ∗
      (∀ (mn : String),
        refines (Γ := Γ) (α := α) (β := β)
          ((CFilter.filter (Helping.exports mn) mI ★
              CFilter.filter (Helping.exports mn ∪ fns)
                (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ★ ctx)) ★
            HelpingDummy.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
          ((mM mn ★ CFilter.filter (Helping.exports mn ∪ fns)
              (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ★ ctx)) ★
            HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs)) ∗
      (∀ (mn : String),
        refines (Γ := Γ) (α := α) (β := β)
          ((mM mn ★ CFilter.filter (Helping.exports mn ∪ fns)
              (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ★ ctx)) ★
            HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs)
          (mA ★ CFilter.filter (Helping.exports mn ∪ fns)
            (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ★ ctx)))
    ) : iProp «Σ») ⊢
      refines (Γ := Γ) (α := α) (β := β)
        (mI ★ CFilter.filter fns
          (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ★ ctx))
        ((mA ★ SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)) ★ ctx) := by
  iintro ⟨Hauth, REF1, REF2⟩
  let sch : Mod.t.{g+1} «Σ» :=
    SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
  let mall : Mod.t.{g+1} «Σ» := ((mA ★ mI) ★ sch) ★ ctx
  let sz : Nat :=
    Nat.succ (max (maxlen (fidsList («Σ» := «Σ») mall))
      (maxlen (Mod.scopes mall)))
  let mn : String := mname_long sz
  let bl : GSet String := Helping.exports mn
  let mskAll : GSet String := bl ∪ fns
  let start : Mod.t.{g+1} «Σ» := mI ★ CFilter.filter fns (sch ★ ctx)
  let dummy : Mod.t.{g+1} «Σ» :=
    HelpingDummy.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn
  let on : Mod.t.{g+1} «Σ» :=
    HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs
  let off : Mod.t.{g+1} «Σ» :=
    HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs
  let fschctx : Mod.t.{g+1} «Σ» := CFilter.filter mskAll (sch ★ ctx)
  let final : Mod.t.{g+1} «Σ» := (mA ★ sch) ★ ctx
  have Hsz : sz > max (maxlen (fidsList («Σ» := «Σ») mall))
      (maxlen (Mod.scopes mall)) := by
    dsimp [sz]
    omega
  iapply (refines_trans (Γ := Γ) (α := α) (β := β)
    start (CFilter.filter bl start) final)
  isplitr [Hauth REF1 REF2]
  · iapply ctxr_refines
    iapply (CFilter.intro_filter (τ := τ))
  · iapply (refines_trans (Γ := Γ) (α := α) (β := β)
      (CFilter.filter bl start) (CFilter.filter bl start ★ dummy) final)
    isplitr [Hauth REF1 REF2]
    · iapply (CFilter.intro_module (Γ := Γ) (α := α) (β := β)
        bl start dummy)
      · dsimp [dummy]
        exact helping_dummy_wf (Γ := Γ) (α := α) (β := β) (τ := τ) mn
      · intro scp hStart hDummy
        have hscp : scp = mn := by
          dsimp [dummy, mn] at hDummy
          simpa [HelpingDummy.t, SMod.to_mod, Mod.scopes, SMod.scopes,
            HelpingDummy.Mod, HelpingDummy.scopes] using hDummy
        subst scp
        have hLenStart : String.length mn ≤ maxlen (Mod.scopes start) :=
          elem_of_maxlen mn (Mod.scopes start) hStart
        have hStartLt : maxlen (Mod.scopes start) < sz := by
          dsimp [start, mall, sch, sz]
          rw [Mod.maxlen_scopes_add (m1 := mI)
            (m2 := CFilter.filter fns
              (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ★ ctx))]
          rw [CFilter.filter_scopes]
          repeat rw [Mod.maxlen_scopes_add]
          omega
        dsimp [mn] at hLenStart
        rw [mname_long_length] at hLenStart
        omega
      · dsimp [start, mall, bl, mn]
        exact fidsOf_disjoint_helping_exports_of_subset («Σ» := «Σ»)
          (sz := sz) (m := mI ★ CFilter.filter fns (sch ★ ctx))
          (mall := mall)
          (fidsOf_start_subset_all («Σ» := «Σ») fns mA mI sch ctx) Hsz
      · dsimp [dummy, bl, mn]
        exact helping_dummy_exports_subset (Γ := Γ) (α := α)
          (β := β) (τ := τ) («Σ» := «Σ») (mname_long sz)
      · dsimp [dummy]
        exact helping_dummy_no_entry (Γ := Γ) (α := α)
          (β := β) (τ := τ) («Σ» := «Σ») mn
    · iapply (refines_trans (Γ := Γ) (α := α) (β := β)
        (CFilter.filter bl start ★ dummy)
        ((mM mn ★ fschctx) ★ on) final)
      isplitl [REF1]
      · dsimp [start, fschctx, mskAll, dummy, on, bl]
        rw [CFilter.filter_app, ← CFilter.filter_union]
        ispecialize REF1 $$ %mn
        iexact REF1
      · iapply (refines_trans (Γ := Γ) (α := α) (β := β)
          ((mM mn ★ fschctx) ★ on)
          ((mM mn ★ fschctx) ★ off) final)
        isplitl [Hauth]
        · let fsch : Mod.t.{g+1} «Σ» := CFilter.filter mskAll sch
          let fctx : Mod.t.{g+1} «Σ» := CFilter.filter mskAll ctx
          have Hfschctx : fschctx = fsch ★ fctx := by
            dsimp [fschctx, fsch, fctx]
            rw [CFilter.filter_app]
          rw [Hfschctx]
          rw [← helping_onoff_frame_eq («Σ» := «Σ») (mM mn) on fsch fctx]
          rw [← helping_onoff_frame_eq («Σ» := «Σ») (mM mn) off fsch fctx]
          iapply ctxr_refines
          iapply ctxr_frameL
          iapply ctxr_frameR
          iapply (HelpingOnOff.helping_onoff_correct
            (Γ := Γ) (α := α) (β := β) (τ := τ)
            (mn := mn) (msk := mskAll) (jobs := jobs))
          · intro fn hfn
            exact Iris.Std.LawfulSet.mem_union.mpr (Or.inl hfn)
          · iexact Hauth
        · iapply (refines_trans (Γ := Γ) (α := α) (β := β)
            ((mM mn ★ fschctx) ★ off) (mA ★ fschctx) final)
          isplitl [REF2]
          · dsimp [fschctx, mskAll, off]
            ispecialize REF2 $$ %mn
            iexact REF2
          · iapply (refines_trans (Γ := Γ) (α := α) (β := β)
              (mA ★ fschctx) (CFilter.filter mskAll final) final)
            isplitl []
            · have HfilterFinal :
                  CFilter.filter mskAll final =
                    CFilter.filter mskAll mA ★ fschctx := by
                dsimp [final, fschctx]
                rw [← mod_add_assoc mA sch ctx]
                rw [CFilter.filter_app]
              rw [HfilterFinal]
              iapply ctxr_refines
              iapply ctxr_frameR
              iapply (CFilter.intro_filter (τ := τ))
            · iapply (CFilter.elim_filter (Γ := Γ) (α := α)
                (β := β) (τ := τ) mskAll final)
              dsimp [mskAll, bl, mn, final, mall, sch] at DISJ ⊢
              apply Iris.Std.LawfulSet.disjoint_union_r.mpr
              constructor
              · exact fidsOf_disjoint_helping_exports_of_subset («Σ» := «Σ»)
                  (sz := sz) (m := (mA ★ SchI.t
                    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)) ★ ctx)
                  (mall := ((mA ★ mI) ★ SchI.t
                    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)) ★ ctx)
                  (by
                    intro fn hfn
                    rw [elem_of_get_fids_dom] at hfn ⊢
                    rw [Mod.dom_fnsems_add] at hfn ⊢
                    rcases hfn with hleft | hctx
                    · left
                      rw [Mod.dom_fnsems_add] at hleft ⊢
                      rcases hleft with hA | hsch
                      · left
                        rw [Mod.dom_fnsems_add]
                        exact Or.inl hA
                      · exact Or.inr hsch
                    · exact Or.inr hctx) Hsz
              · exact DISJ

@[rocq_alias helping_main_filtered]
theorem helping_main_filtered (fns : GSet String)
    (mM : String → Mod.t.{g+1} «Σ») (mA mI ctx : Mod.t.{g+1} «Σ»)
    (jobs : SAny.t.{g} → itree (crisE.{g+1} «Σ»)
      (SAny.t.{g} ⊕ SAny.t.{g}))
    (DISJ : get_fids (Iris.Std.FiniteMap.dom_set (Mod.fnsems
      ((mA ★ SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)) ★ ctx)) :
        GSet fname) ## fns) :
    help_init_cond (hhelp := hhelp) ⊢
      iprop(
        (∀ (mn : String),
          hinv_ownE (hhelp := hhelp) (⊤ : CoPset) -∗
          ctx_refines (Γ := Γ) (α := α) (β := β)
            ((CFilter.filter (Helping.exports mn) mI ★
                CFilter.filter (Helping.exports mn ∪ fns)
                  (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ★ ctx)) ★
              HelpingDummy.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
            ((mM mn ★ CFilter.filter (Helping.exports mn ∪ fns)
                (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ★ ctx)) ★
              HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs)) -∗
        (∀ (mn : String),
          ctx_refines (Γ := Γ) (α := α) (β := β)
            ((mM mn ★ CFilter.filter (Helping.exports mn ∪ fns)
                (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ★ ctx)) ★
              HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs)
            (mA ★ CFilter.filter (Helping.exports mn ∪ fns)
              (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ★ ctx))) -∗
        refines (Γ := Γ) (α := α) (β := β)
          (mI ★ CFilter.filter fns
            (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ★ ctx))
          ((mA ★ SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)) ★ ctx)
      ) := by
  unfold HelpingResources.help_init_cond
  iintro ⟨HE, Hauth⟩ REF1 REF2
  iapply (helping_refines_internal (Γ := Γ) (α := α) (β := β)
    (τ := τ) fns mM mA mI ctx jobs DISJ)
  isplitl [Hauth]
  · iexact Hauth
  · isplitl [HE REF1]
    · iintro %mn
      iapply ctxr_refines
      ispecialize REF1 $$ %mn
      iapply REF1
      iexact HE
    · iintro %mn
      iapply ctxr_refines
      ispecialize REF2 $$ %mn
      iexact REF2

@[rocq_alias helping_main]
theorem helping_main (mM : String → Mod.t.{g+1} «Σ»)
    (mA mI mE : Mod.t.{g+1} «Σ»)
    (jobs : SAny.t.{g} → itree (crisE.{g+1} «Σ»)
      (SAny.t.{g} ⊕ SAny.t.{g})) :
    help_init_cond (hhelp := hhelp) ⊢
      iprop(
        (∀ (mn : String),
          hinv_ownE (hhelp := hhelp) (⊤ : CoPset) -∗
          ctx_refines (Γ := Γ) (α := α) (β := β)
            (CFilter.filter (Helping.exports mn)
                (mI ★ mE ★ SchI.t (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β)) ★
              HelpingDummy.t (Γ := Γ) (α := α) (β := β)
                («Σ» := «Σ») mn)
            ((mM mn ★ CFilter.filter (Helping.exports mn)
                (mE ★ SchI.t (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β))) ★
              HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs)) -∗
        (∀ (mn : String),
          ctx_refines (Γ := Γ) (α := α) (β := β)
            ((mM mn ★ CFilter.filter (Helping.exports mn)
                (mE ★ SchI.t (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β))) ★
              HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs)
            (mA ★ CFilter.filter (Helping.exports mn)
              (mE ★ SchI.t (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β)))) -∗
        ctx_refines (Γ := Γ) (α := α) (β := β)
          (mI ★ mE ★ SchI.t (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β))
          (mA ★ mE ★ SchI.t (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β))
      ) := by
  unfold HelpingResources.help_init_cond
  iintro ⟨HE, Hauth⟩ REF1 REF2 %ctx
  let sch : Mod.t.{g+1} «Σ» :=
    SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
  rw [mod_add_assoc mI mE
    (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))]
  rw [mod_add_assoc mA mE
    (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))]
  rw [← helping_main_source_eq («Σ» := «Σ») mI mE
    (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)) ctx]
  rw [← helping_main_target_eq («Σ» := «Σ») mA mE
    (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)) ctx]
  iapply (helping_refines_internal (Γ := Γ) (α := α) (β := β)
    (τ := τ) (∅ : GSet String) mM mA mI (mE ★ ctx) jobs)
  · exact Iris.Std.LawfulSet.disjoint_empty_r
  · isplitl [Hauth]
    · iexact Hauth
    · isplitl [HE REF1]
      · iintro %mn
        rw [← helping_main_dummy_eq («Σ» := «Σ»)
          (Helping.exports mn) mI mE sch ctx
          (HelpingDummy.t (Γ := Γ) (α := α) (β := β)
            («Σ» := «Σ») mn)]
        rw [← helping_main_tail_eq («Σ» := «Σ»)
          (Helping.exports mn) (mM mn) mE sch ctx
          (HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs)]
        iapply ctxr_refines
        iapply ctxr_frameR
        rw [mod_add_assoc mI mE sch]
        ispecialize REF1 $$ %mn
        iapply REF1
        iexact HE
      · iintro %mn
        rw [← helping_main_tail_eq («Σ» := «Σ»)
          (Helping.exports mn) (mM mn) mE sch ctx
          (HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs)]
        rw [← helping_main_no_tail_eq («Σ» := «Σ»)
          (Helping.exports mn) mA mE sch ctx]
        iapply ctxr_refines
        iapply ctxr_frameR
        ispecialize REF2 $$ %mn
        iexact REF2

end Helping

attribute [irreducible] HelpingResources.help_init_cond

end
end CRIS
