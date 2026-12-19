/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffOwner
public import CRIS.Library.Helping.HelpingOnOffHelper
public import CRIS.Library.Helping.HelpingOnOffOrdinary
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off proof layer

Lean port of `library/helping/HelpingOnOffproof.v`.
-/

namespace CRIS

open itreeS
open Paco
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
open scoped CRIS
open scoped PartialMap

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace HelpingOnOff

universe g
universe r

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α]
variable [hcris : crisG Γ «Σ» α β τ] [hsch : schGS Γ «Σ» α]
variable [hhelp : helpingGS.{g} «Σ»]

variable (mn : String) (msk : GSet String)
variable (jobs : SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g}))

/- Erase the helping protocol after proving a common scheduler invariant.
The simulation splits on the role of the current thread. -/
set_option maxHeartbeats 8000000 in
@[rocq_alias HelpingOnOff.helping_onoff_correct]
theorem helping_onoff_correct :
    Helping.exports mn ⊆ msk →
    help_erasure_init_cond (hhelp := hhelp) ⊢
      ctx_refines (Γ := Γ) (α := α) (β := β)
        (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs)
        (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs) := by
  intro Hmsk
  iintro Hauth %ctx
  iapply (gsim_closed_adequacy
    (Γ := Γ) (α := α) (β := β)
    (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx)
    (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
  iapply (gsim_mod_intro
    (Γ := Γ) (α := α) (β := β)
    (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx)
    (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx)
    (help_erasure_init_cond (hhelp := hhelp)))
  · intro WF
    refine ⟨helping_onoff_wf_src (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn msk jobs ctx WF, ?_⟩
    intro rt rs Hval Hsplit
    have Hinit : (Own rs : iProp «Σ») ⊢
        iprop(|==> (Own rt ∗ help_erasure_init_cond (hhelp := hhelp))) := by
      iintro Hrs
      ihave ⟨Hrt, Hauth', _Hwinv⟩ := Hsplit $$ Hrs
      imodintro
      isplitl [Hrt]
      · iexact Hrt
      · iexact Hauth'
    have Hres0 := HelpingResources.res_rel_init
      (hhelp := hhelp) rt rs Hval Hinit
    let entryArg : Any.t.{g+1} :=
      Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ())
    cases Hctx : PartialMap.get? (Mod.fnsems ctx) fname.entry with
    | none =>
        exact helping_entry_none_gsim (Γ := Γ) (α := α) (β := β) (τ := τ)
          mn msk jobs ctx rt rs entryArg WF Hctx
    | some opt =>
        cases opt with
        | none =>
            exact helping_entry_disabled_gsim (Γ := Γ) (α := α) (β := β)
              (τ := τ) mn msk jobs ctx rt rs entryArg WF Hctx
        | some sem =>
            rcases sem with ⟨mskctx, bd⟩
            let entryFn : Any.t.{g+1} → lmodThread.{g+1} «Σ» :=
              ModTr.trans_fnsem (SB.sandbox_body (mskctx, bd))
            have WFS :
                Mod.wf
                  (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★
                    ctx) :=
              helping_onoff_wf_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx WF
            have Hsrc_mod :
                PartialMap.get?
                  (Mod.fnsems
                    (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★
                      ctx)) fname.entry =
                  some (some (mskctx, bd)) := by
              rw [lookup_fnsems_None_l
                (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs)
                ctx fname.entry WFS]
              · exact Hctx
              · exact mod_src_entry_none (Γ := Γ) (α := α) (β := β) (τ := τ)
                  mn msk jobs
            have Htgt_mod :
                PartialMap.get?
                  (Mod.fnsems
                    (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★
                      ctx)) fname.entry =
                  some (some (mskctx, bd)) := by
              rw [lookup_fnsems_None_l
                (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs)
                ctx fname.entry WF]
              · exact Hctx
              · exact mod_tgt_entry_none (Γ := Γ) (α := α) (β := β) (τ := τ)
                  mn msk jobs
            have Hsrc_lmod :
                PartialMap.get?
                  (LMod.fnsems
                    (Mod.to_lmod
                      (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★
                        ctx) rs)) fname.entry =
                  some entryFn := by
              rw [Mod.to_lmod_fnsems, Hsrc_mod]
              rfl
            have Htgt_lmod :
                PartialMap.get?
                  (LMod.fnsems
                    (Mod.to_lmod
                      (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★
                        ctx) rt)) fname.entry =
                  some entryFn := by
              rw [Mod.to_lmod_fnsems, Htgt_mod]
              rfl
            rw [compile_some_eq_thread
              (Mod.to_lmod
                (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx)
                rs) entryFn _ Hsrc_lmod]
            rw [compile_some_eq_thread
              (Mod.to_lmod
                (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx)
                rt) entryFn _ Htgt_lmod]
            apply Paco.gpaco7_init (clo := Paco.cpn7 _)
              (gf_mon := gsim_mon)
              (wcom := Paco.cpn7_wcompat _ gsim_mon)
            apply Paco.gpaco7_uclo _ _ _ gsim_mon _ _ bindC_spec
            unfold bindC
            apply bindR.bindR_intro
              (RR := fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
                ret_src.2 = ret_tgt.2)
            · gcofix CIH using
                (Paco.gpaco7_cofix (gf_mon := gsim_mon)
                  (l := helpingOnOffRel (Γ := Γ) (α := α)
                    (β := β) (τ := τ) (mn := mn) (msk := msk) (jobs := jobs)
                    (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
                      ret_src.2 = ret_tgt.2) ctx rt rs)) with rr
              case obg =>
                refine (helping_sim_coind_iff (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rt rs
                  (gpaco7 _gsim (cpn7 _gsim) Bot7 rr)).mpr ?_
                intro rt1 rs1 s t ts tt pt ps inv
                change helping_sim_goal (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs
                  ctx rr rt1 rs1 s t ts tt pt ps
                obtain ⟨tl, mtid, stid, ths, st_ctx, reqmap, rfl, rfl, rfl, rfl,
                  Hreqmap, Hlookup, Hst_src, Hst_tgt, Hres⟩ := inv
                unfold helping_sim_goal helping_sim_coind
                rw [prog_s_res (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs1 rs,
                  prog_t_res (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rt1 rt]
                cases Htid :
                    (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                      (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? with
                | none =>
                    -- With no current thread the source immediately reaches `triggerUB`.
                    exact helping_onoff_case_no_current
                      (Γ := Γ) (α := α) (β := β) (τ := τ)
                      (mn := mn) (msk := msk) (jobs := jobs)
                      (RR := fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
                        ret_src.2 = ret_tgt.2)
                      (rr := rr) ctx rt rs ps pt rt1 rs1 stid mtid
                      tl ths st_ctx reqmap Htid
                | some itr_s =>
                    rw [List.getElem?_map] at Htid
                    cases Htl : tl[stid]? with
                    | none =>
                        rw [Htl] at Htid
                        simp at Htid
                    | some item =>
                        rcases item with ⟨⟨itr_src0, itr_tgt0⟩, no⟩
                        rw [Htl] at Htid
                        simp at Htid
                        subst itr_src0
                        have Htid_src :
                            (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                              (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                                some itr_s := by
                          rw [List.getElem?_map, Htl]
                          rfl
                        have Htid_tgt :
                            (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                              (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
                                some itr_tgt0 := by
                          rw [List.getElem?_map, Htl]
                          rfl
                        have Hstid_cur_length : stid < tl.length :=
                          Iris.Std.List.lookup_lt_Some Htl
                        rcases no with _ | (⟨phase, rid, st, roles⟩ | helper)
                        · exact helping_sim_ordinary (Γ := Γ) (α := α) (β := β) (τ := τ)
                            mn msk jobs rr Hmsk ctx rt rs WF WFS ps pt rt1 rs1 tl mtid stid
                            ths st_ctx reqmap itr_s itr_tgt0 CIH Hlookup Hst_src Hst_tgt
                            Hres Htl Hreqmap
                        · exact helping_sim_owner (Γ := Γ) (α := α) (β := β) (τ := τ)
                            mn msk jobs rr ctx rt rs WF WFS ps pt rt1 rs1 tl mtid stid
                            ths st_ctx reqmap itr_s itr_tgt0 phase rid st roles CIH
                            Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl Hreqmap Htid_src Htid_tgt
                        · exact helping_sim_helper (Γ := Γ) (α := α) (β := β) (τ := τ)
                            mn msk jobs rr ctx rt rs WF WFS ps pt rt1 rs1 tl mtid stid
                            ths st_ctx reqmap itr_s itr_tgt0 helper CIH Hlookup Hst_src Hst_tgt
                            Hres Htl Hreqmap
              case a =>
                -- Start with one entry thread and an empty request map.
                exact helping_onoff_initial_rel
                  (Γ := Γ) (α := α) (β := β) (τ := τ)
                  (mn := mn) (msk := msk) (jobs := jobs)
                  (RR := fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
                    ret_src.2 = ret_tgt.2)
                  ctx rt rs mskctx bd WF WFS Hctx Hres0
            · intro ret_src ret_tgt SIM
              apply Paco.gpaco7_step (gf_mon := gsim_mon)
              exact _gsim.gsim_ret smj_bot smj_bot ret_src.2 ret_tgt.2 SIM
  · iexact Hauth

end HelpingOnOff

end
end CRIS
