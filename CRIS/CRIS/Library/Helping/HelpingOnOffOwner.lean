/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffOwnerPrehelp
public import CRIS.Library.Helping.HelpingOnOffproofInProgress
public import CRIS.Library.Helping.HelpingOnOffOwnerSelf
public import CRIS.Library.Helping.HelpingOnOffOwnerForeign
public import CRIS.Library.Helping.HelpingOnOffOwnerHelp
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off request owner

Case analysis on owner roles in `library/helping/HelpingOnOffOwner.v`.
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

open owner_phase thread_role

universe g
universe r

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α]
variable [hcris : crisG Γ «Σ» α β τ] [hsch : schGS Γ «Σ» α]
variable [hhelp : helpingGS.{g} «Σ»]

variable (mn : String) (msk : GSet String)
variable (jobs : SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g}))

@[rocq_alias HelpingOnOff.helping_sim_owner]
theorem helping_sim_owner
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (WF : Mod.wf
      (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (WFS : Mod.wf
      (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (ps pt : smj) (rt rs : GRAUR «Σ»)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (reqmap : GMap Nat help_state.{g})
    (itr_s itr_tgt0 : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (phase : owner_phase) (rid : Nat) (st : help_state.{g}) (roles : client_roles.{g})
    (HCIH :
      helpingOnOffRel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2) ctx rs_t rs_s <7= rr)
    (Hstid_cur_length : stid < tl.length)
    (Hlookup :
      ∀ (i : Nat) (old_s old_t :
          Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
        (old_tag : HelpThreadTag.{g}),
        tl[i]? = some ((old_s, old_t), old_tag) →
          help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
            (mn := mn) (msk := msk) jobs old_s old_t old_tag ∧
          thread_role_wf stid ths i old_tag)
    (Hst_src :
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldSrcState ths mtid st_ctx))
    (Hst_tgt :
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldTgtState ths mtid st_ctx))
    (Hres : HelpingResources.res_rel (hhelp := hhelp) reqmap rt rs)
    (Htl : tl[stid]? = some ((itr_s, itr_tgt0), some (ThreadOwner phase (rid, st, roles))))
    (Hreqmap : reqmap_rel tl reqmap)
    (Htid_src :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? = some itr_s)
    (Htid_tgt :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? = some itr_tgt0) :
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
      (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
        ret_src.2 = ret_tgt.2) ps pt
      (interpThread
        (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ)
          mn msk jobs ctx rs_s)
        stid
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»)))
        (yieldSrcState ths mtid st_ctx, rs))
      (interpThread
        (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ)
          mn msk jobs ctx rs_t)
        stid
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»)))
        (yieldTgtState ths mtid st_ctx, rt)) := by
  obtain ⟨Hrel, Hwf⟩ := Hlookup stid itr_s itr_tgt0 _ Htl
  cases Hrel with
  | help_rel_job_loop arg N rid _ _ k_s k_t Hsrc Htgt Hkont =>
      exact helping_onoff_case_inprogress_self_job mn msk jobs rr ctx rs_t rs_s
        WF WFS ps pt rt rs tl mtid stid ths st_ctx reqmap itr_s itr_tgt0 arg N rid k_s k_t
        HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl Hreqmap
        Htid_src Htid_tgt Hsrc Htgt Hkont
  | help_rel_helpee_inprogress arg jobarg N rid _ _ k_s k_t Hsrc Htgt Hkont =>
      exact helping_onoff_case_inprogress_being_helped mn msk jobs rr ctx rs_t rs_s
        WF WFS ps pt rt rs tl mtid stid ths st_ctx reqmap itr_s itr_tgt0 arg jobarg N rid k_s k_t
        HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl Hreqmap Hwf
        Htid_src Htid_tgt Hsrc Htgt Hkont
  | help_rel_helpee_done N rid arg _ _ k_s k_t ret Htgt Hsrc Hkont =>
      exact helping_onoff_case_done_client mn msk jobs rr ctx rs_t rs_s
        WF WFS ps pt rt rs tl mtid stid ths st_ctx reqmap itr_s itr_tgt0 rid ret
        HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl Hreqmap
        Htid_src Htid_tgt (.help_rel_helpee_done N rid arg _ _ k_s k_t ret Htgt Hsrc Hkont)
  | help_rel_helpee_pend N rid arg _ _ k_s k_t Hsrc Htgt Hkont =>
      exact helping_onoff_case_pending_client mn msk jobs rr ctx rs_t rs_s
        WF WFS ps pt rt rs tl mtid stid ths st_ctx reqmap itr_s itr_tgt0 N rid arg k_s k_t
        HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl Hreqmap Hwf
        Htid_src Htid_tgt Hsrc Htgt Hkont
  | help_rel_owner_helper_inprogress arg N rid _ _ k_s k_t Hsrc Htgt Hkont =>
      exact helping_onoff_case_owner_helper_inprogress mn msk jobs rr ctx rs_t rs_s
        WF WFS ps pt rt rs tl mtid stid ths st_ctx reqmap itr_s itr_tgt0 arg N rid k_s k_t
        HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl Hreqmap
        Htid_src Htid_tgt Hsrc Htgt Hkont
  | help_rel_owner_foreign_helper_inprogress rid st incoming N k_s rid_help arg_help N_help
      _ owned _ k_t Hforeign Hview Htgt Hkont =>
      exact helping_onoff_owner_foreign_resume mn msk jobs rr ctx rs_t rs_s
        WF WFS ps pt rt rs tl mtid stid ths st_ctx reqmap itr_s owned itr_tgt0
        N rid st incoming N_help rid_help arg_help k_s k_t
        HCIH Hlookup Hst_src Hst_tgt Hreqmap Htl Hres Hforeign Htgt Hview Hkont
  | help_rel_owner_prehelp N rid arg _ _ k_s k_t Hsrc Htgt Hkont =>
      rw [owner_prehelp_fresh] at Htgt
      exact helping_onoff_case_owner_prehelp mn msk jobs rr ctx rs_t rs_s WF WFS
        tl mtid stid ths st_ctx reqmap itr_s itr_tgt0 OwnerPrehelp rid N k_s k_t
        _ _ _ _ HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt Htl Hreqmap
        (.owner_helping_pend arg) Hkont ps pt rt rs Hres Htid_src Htid_tgt (.inl ⟨Hsrc, Htgt⟩)
  | help_rel_owner_prehelp_resume N rid arg _ _ k_s k_t Hsrc Htgt Hkont =>
      exact helping_onoff_case_owner_prehelp mn msk jobs rr ctx rs_t rs_s WF WFS
        tl mtid stid ths st_ctx reqmap itr_s itr_tgt0 OwnerPrehelpResume rid N k_s k_t
        _ _ _ _ HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt Htl Hreqmap
        (.owner_helping_pend arg) Hkont ps pt rt rs Hres Htid_src Htid_tgt (.inl ⟨Hsrc, Htgt⟩)
  | help_rel_owner_prehelp_resume_inprogress N rid arg _ _ k_s k_t Hsrc Htgt Hkont =>
      exact helping_onoff_case_owner_prehelp mn msk jobs rr ctx rs_t rs_s WF WFS
        tl mtid stid ths st_ctx reqmap itr_s itr_tgt0 OwnerPrehelpResume rid N k_s k_t
        _ _ _ _ HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt Htl Hreqmap
        (.owner_helping_inprogress arg) Hkont ps pt rt rs Hres Htid_src Htid_tgt (.inl ⟨Hsrc, Htgt⟩)
  | help_rel_owner_prehelp_resume_done N rid _ _ k_s k_t ret Hsrc Htgt Hkont =>
      exact helping_onoff_case_owner_prehelp mn msk jobs rr ctx rs_t rs_s WF WFS
        tl mtid stid ths st_ctx reqmap itr_s itr_tgt0 OwnerPrehelpResume rid N k_s k_t
        _ _ _ _ HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt Htl Hreqmap
        (.owner_helping_done ret) Hkont ps pt rt rs Hres Htid_src Htid_tgt (.inl ⟨Hsrc, Htgt⟩)
  | help_rel_owner_prehelp_loop _ _ _ _ _ _ _ Hfalse
  | help_rel_owner_prehelp_loop_inprogress _ _ _ _ _ _ _ Hfalse
  | help_rel_owner_prehelp_loop_done _ _ _ _ _ _ _ Hfalse => exact Hfalse.elim
  | help_rel_owner_prehelp_loop_done_owned N rid _ _ k_s k_t ret Hsrc Htgt Hkont =>
      exact helping_onoff_case_owner_prehelp mn msk jobs rr ctx rs_t rs_s WF WFS
        tl mtid stid ths st_ctx reqmap itr_s itr_tgt0 OwnerPrehelpResume rid N k_s k_t
        _ _ _ _ HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt Htl Hreqmap
        (.owner_helping_done ret) Hkont ps pt rt rs Hres Htid_src Htid_tgt (.inr ⟨Hsrc, Htgt⟩)
  | help_rel_owner_prehelp_loop_owned rid N k_s st incoming before _ _ k_t Hview Htgt Hkont =>
      exact helping_onoff_case_owner_prehelp mn msk jobs rr ctx rs_t rs_s WF WFS
        tl mtid stid ths st_ctx reqmap itr_s itr_tgt0 OwnerPrehelp rid N k_s k_t
        st incoming before itr_s HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt Htl Hreqmap
        Hview Hkont ps pt rt rs Hres Htid_src Htid_tgt (.inr ⟨rfl, Htgt⟩)
  | help_rel_owner_prehelp_help_owned rid N k_s st incoming before owned _ _ k_t
      Hview Heq Htgt Hkont =>
      subst owned
      exact helping_onoff_case_owner_prehelp_help_owned mn msk jobs rr ctx rs_t rs_s
        WF WFS ps pt rt rs tl mtid stid ths st_ctx reqmap before itr_s itr_tgt0
        N rid st incoming k_s k_t HCIH Hlookup Hst_src Hst_tgt Hreqmap Htl Hres
        Hview Htgt Hkont

end HelpingOnOff

end
end CRIS
