/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import ClightPlus.ProgramProof.ClightPlusModulegen
public import ClightPlus.ProofMode.ClightPlusMaskProof
public import ClightPlus.Mem.IA.ClightPlusMemIAproof
@[expose] public section
namespace ClightPlus.ExternalTemplate
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]

/-- Unsupported external handlers must be excluded by their callers. -/
def spec : fspec.{0} «Σ» :=
  fspec_simple (fun _ : Unit => ((fun _ => iprop(False)), (fun _ => iprop(False))))
def body : String × signature × List val → itree (crisE.{0} «Σ») val := fun _ => triggerUB

def fnsems : fnsemmap.{0} «Σ» := PartialMap.ofList
  [(fid ExtCallName.external_call,
    some (ProgramTemplate.contract_mask («Σ» := «Σ»), (fsp_some (spec («Σ» := «Σ»)), cfunN ExtCallName.external_call body))),
   (fid ExtCallName.inline_asm,
    some (ProgramTemplate.contract_mask («Σ» := «Σ»), (fsp_some (spec («Σ» := «Σ»)), cfunN ExtCallName.inline_asm body)))]

def N : SMod.t.{0} «Σ» :=
  { scopes := []
    fnsems := fnsems
    initial_st := ∅
    sorted_scopes := List.Pairwise.nil
    well_scoped_fns := by
      intro fn x H
      rw [lookup_omap_id] at H
      unfold fnsems at H
      cases E : PartialMap.get? (PartialMap.ofList
        [(fid ExtCallName.external_call,
          some (ProgramTemplate.contract_mask («Σ» := «Σ»), (fsp_some (spec («Σ» := «Σ»)), cfunN ExtCallName.external_call body))),
         (fid ExtCallName.inline_asm,
          some (ProgramTemplate.contract_mask («Σ» := «Σ»), (fsp_some (spec («Σ» := «Σ»)), cfunN ExtCallName.inline_asm body)))] : fnsemmap «Σ») fn with
      | none => simp [E] at H
      | some e =>
        rw [E] at H
        rw [LawfulPartialMap.ofList_cons, lookup_insert_Some] at E
        rcases E with ⟨_, rfl⟩ | ⟨_, E⟩
        · simp only [Option.bind_some, id_eq, Option.some.injEq] at H
          subst x
          constructor <;> intros <;> simp_all [ProgramTemplate.contract_mask, msk_scp, subevent_pg_cris_eq, bool_decide_eq_true]
        · rw [LawfulPartialMap.ofList_cons, lookup_insert_Some] at E
          rcases E with ⟨_, rfl⟩ | ⟨_, E⟩
          · simp only [Option.bind_some, id_eq, Option.some.injEq] at H
            subst x
            constructor <;> intros <;> simp_all [ProgramTemplate.contract_mask, msk_scp, subevent_pg_cris_eq, bool_decide_eq_true]
          · change PartialMap.get? (∅ : fnsemmap «Σ») fn = some e at E
            simp [lookup_empty] at E
    well_scoped_init := by
      intro k H
      change (PartialMap.get? (∅ : initMap.{0}) k).isSome = true at H
      simp [lookup_empty] at H
    nodup_init := fun _ => map_Forall_empty _ }

theorem simF (sp : specmap.{0} «Σ») (sig : fnsig_t (String × signature × List val) val)
    (SRC : PartialMap.get? (N («Σ» := «Σ»)).fnsems (fid sig) =
      some (some (ProgramTemplate.contract_mask («Σ» := «Σ»), (fsp_some (spec («Σ» := «Σ»)), cfunN (E := crisE.{0} «Σ») sig body))))
    (TGT : PartialMap.get? (ExtI.fnsems_mode («Σ» := «Σ») .U body body) (fid sig) =
      some (some (ExtI.mask («Σ» := «Σ»), (none, FailureMode.cfun (E := crisE.{0} «Σ») .U sig body)))) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
      (SMod.to_mod (Γ := Γ) (β := β) sp (N («Σ» := «Σ»)))
      (ExtI.Default_mode (Γ := Γ) (β := β) (τ := τ) .U) ProgramTemplate.Ist (fid sig) := by
  letI passTake : (X : Type 1) →
      HNormBool ((ProgramTemplate.contract_mask («Σ» := «Σ»)) _ (subevent X (coreE.Take X)) ||
        SB.msk_default («Σ» := «Σ») _ (subevent X (coreE.Take X))) true := fun X =>
    ⟨by simp [ProgramTemplate.contract_mask, msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq, subevent_ag_cris_eq]⟩
  letI passAssume : (P : iProp «Σ») →
      HNormBool ((ProgramTemplate.contract_mask («Σ» := «Σ»)) _ (subevent EventUnit (agE.Assume P)) ||
        SB.msk_default («Σ» := «Σ») _ (subevent EventUnit (agE.Assume P))) true := fun P =>
    ⟨by simp [ProgramTemplate.contract_mask, msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq, subevent_ag_cris_eq]⟩
  refine cStart_sim_fun_intro
    (fs := SB.sandbox_body (ProgramTemplate.contract_mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (β := β) sp (fsp_some (spec («Σ» := «Σ»)), cfunN (E := crisE.{0} «Σ») sig body)))
    (ft := SB.sandbox_body (ExtI.mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (β := β) ∅ (none, FailureMode.cfun (E := crisE.{0} «Σ») .U sig body))) ?_ ?_ ?_
  · intro _ _
    simp only [sandbox_fnsemmap_lookup, SMod.to_mod, Mod.fnsems, SMod.fnsems,
      cStart_lookup_extTreeMap_map, SRC, Option.map, SMod.fnsem_to_mod]
  · intro _ _
    simp only [sandbox_fnsemmap_lookup, ExtI.Default_mode, ExtI.t_mode,
      SMod.to_mod, Mod.fnsems, SMod.fnsems, ExtI.Mod_mode, cStart_lookup_extTreeMap_map]
    unfold body at TGT
    rw [TGT]
    rfl
  · intro STATE _ _
    _cStart_fun_body
    cNormS
    iapply wsim_take_src_fspec
    iintro %m
    cNormS
    iapply wsim_take_src
    iintro %varg
    cNormS
    iapply wsim_assume_src
    iintro ASM
    iunfold spec, fspec_simple, fspec_mk in ASM
    icases ASM with ⟨_, %F⟩
    exact F.elim

include τ crisG0 in
theorem refinement (sp : specmap.{0} «Σ») :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
      (ExtI.Default_mode (Γ := Γ) (β := β) (τ := τ) .U)
      (SMod.to_mod (Γ := Γ) (β := β) sp (N («Σ» := «Σ»))) := by
  letI passTake : (X : Type 1) →
      HNormBool ((ProgramTemplate.contract_mask («Σ» := «Σ»)) _ (subevent X (coreE.Take X)) ||
        SB.msk_default («Σ» := «Σ») _ (subevent X (coreE.Take X))) true := fun X =>
    ⟨by simp [ProgramTemplate.contract_mask, msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq, subevent_ag_cris_eq]⟩
  letI passAssume : (P : iProp «Σ») →
      HNormBool ((ProgramTemplate.contract_mask («Σ» := «Σ»)) _ (subevent EventUnit (agE.Assume P)) ||
        SB.msk_default («Σ» := «Σ») _ (subevent EventUnit (agE.Assume P))) true := fun P =>
    ⟨by simp [ProgramTemplate.contract_mask, msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq, subevent_ag_cris_eq]⟩
  iapply main_adequacy (Γ := Γ) (β := β) (τ := τ) _ _ ProgramTemplate.Ist
  iunfold ISim.t
  isplitl []
  · iunfold ISim.init_ist
    iintro %WF
    isplitl []
    · ipure_intro; exact List.Subperm.refl []
    · iintro %STATE _ _; iemp_intro
  · iunfold ISim.sim_funs
    iintro %WF
    isplitl []
    · ipure_intro
      constructor
      · unfold SMod.to_mod Mod.fnsems
        rw [cStart_map_Forall_extTreeMap_map]
        unfold SMod.fnsems N fnsems
        apply fname_ofList_map_Forall
        intro fn e H
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at H
        rcases H with H | H
        all_goals cases H; rfl
      · intro fn H
        rw [cStart_dom_to_mod] at H
        unfold ExtI.Default_mode ExtI.t_mode
        rw [cStart_dom_to_mod]
        change fn ∈ FinMapDom.dom (fnsems («Σ» := «Σ»)) at H
        change fn ∈ FinMapDom.dom (ExtI.fnsems_mode («Σ» := «Σ») .U body body)
        unfold fnsems at H
        unfold ExtI.fnsems_mode
        rw [fname_mem_dom_ofList_iff] at H ⊢
        exact H
    · iintro %fn %H
      rw [cStart_dom_to_mod] at H
      change fn ∈ FinMapDom.dom (fnsems («Σ» := «Σ»)) at H
      unfold fnsems at H
      rw [fname_mem_dom_ofList_iff] at H
      simp only [List.map_cons, List.map_nil, Prod.fst,
        List.mem_cons, List.not_mem_nil, _root_.or_false] at H
      rcases H with H | H
      · subst fn
        apply simF (Γ := Γ) (β := β) (τ := τ) sp ExtCallName.external_call
        all_goals simp (disch := decide) only [N, fnsems, ExtI.fnsems_mode,
          LawfulPartialMap.ofList_cons, lookup_insert, lookup_insert_ne] <;> rfl
      · subst fn
        apply simF (Γ := Γ) (β := β) (τ := τ) sp ExtCallName.inline_asm
        all_goals simp (disch := decide) only [N, fnsems, ExtI.fnsems_mode,
          LawfulPartialMap.ofList_cons, lookup_insert, lookup_insert_ne] <;> rfl

theorem cancellable : SMod.cancellable (N («Σ» := «Σ»)) := by
  intro fn e H
  change PartialMap.get? (fnsems («Σ» := «Σ»)) fn = some e at H
  unfold fnsems at H
  rw [LawfulPartialMap.ofList_cons, lookup_insert_Some] at H
  rcases H with ⟨_, rfl⟩ | ⟨_, H⟩
  · exact ⟨ProgramTemplate.contract_mask_img, ProgramTemplate.contract_mask_call⟩
  · rw [LawfulPartialMap.ofList_cons, lookup_insert_Some] at H
    rcases H with ⟨_, rfl⟩ | ⟨_, H⟩
    · exact ⟨ProgramTemplate.contract_mask_img, ProgramTemplate.contract_mask_call⟩
    · change PartialMap.get? (∅ : fnsemmap «Σ») fn = some e at H
      simp [lookup_empty] at H

include τ crisG0 in
theorem cancelled_refinement :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
      (SMod.to_mod (Γ := Γ) (β := β) ∅ (SMod.cancel (N («Σ» := «Σ»))))
      (ExtI.Default_mode (Γ := Γ) (β := β) (τ := τ) .N) := by
  apply mask_refinement (Γ := Γ) (β := β) (τ := τ)
  · rfl
  · rfl
  · intro fn entry H
    simp only [ExtI.Default_mode, ExtI.t_mode, SMod.to_mod, SMod.fnsems, ExtI.Mod_mode,
      PartialMap.get?, Std.ExtTreeMap.getElem?_map] at H
    change (PartialMap.get? (ExtI.fnsems_mode («Σ» := «Σ») .N body body) fn).map _ = _ at H
    cases E : PartialMap.get? (ExtI.fnsems_mode («Σ» := «Σ») .N body body) fn with
    | none => simp [E] at H
    | some e =>
      simp only [E, Option.map, Option.some.injEq] at H
      subst entry
      unfold ExtI.fnsems_mode at E
      simp only [LawfulPartialMap.ofList_cons, lookup_insert_Some] at E
      rcases E with ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨_, E⟩⟩
      all_goals first
      | (change PartialMap.get? (∅ : fnsemmap «Σ») _ = some _ at E; simp [lookup_empty] at E)
      | refine ⟨ExtI.mask, ProgramTemplate.contract_mask, _, rfl, ?_, real_scope_sub []⟩
        simp (disch := decide) only [SMod.to_mod, SMod.fnsems, SMod.cancel, N, fnsems,
          PartialMap.get?, Std.ExtTreeMap.getElem?_map,
          LawfulPartialMap.ofList_cons, lookup_insert, lookup_insert_ne, Option.map]
        rfl
end
end ClightPlus.ExternalTemplate
