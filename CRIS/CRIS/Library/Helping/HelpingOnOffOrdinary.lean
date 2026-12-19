/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofCall
public import CRIS.Library.Helping.HelpingOnOffproofContext
public import CRIS.Library.Helping.HelpingOnOffproofInnerSpawn
public import CRIS.Library.Helping.HelpingOnOffproofJoin
public import CRIS.Library.Helping.HelpingOnOffproofTerminate
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off simulation for ordinary threads

Lean port of `library/helping/HelpingOnOffOrdinary.v`.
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

@[rocq_alias HelpingOnOff.helping_sim_ordinary]
theorem helping_sim_ordinary
    (rr : GSimRel.{g+1,g+2,g+2})
    (Hmsk : Helping.exports mn ⊆ msk)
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
    (CIH :
      helpingOnOffRel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2) ctx rs_t rs_s <7= rr)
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
    (Htl :
      tl[stid]? = some ((itr_s, itr_tgt0), none))
    (Hreqmap : reqmap_rel tl reqmap) :
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
      (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
        ret_src.2 = ret_tgt.2) ps pt
      (interpThread
        (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
        stid
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»)))
        (yieldSrcState ths mtid st_ctx, rs))
      (interpThread
        (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
        stid
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»)))
        (yieldTgtState ths mtid st_ctx, rt)) := by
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
  have Hlookup_stid := Hlookup stid itr_s itr_tgt0 none Htl
  rcases Hlookup_stid with ⟨Hrel, _⟩
  cases Hrel with
  | help_rel_ret ret =>
      exact helping_onoff_case_ret
        (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (rr := rr) ctx rs_t rs_s ps pt rt rs stid mtid tl ths
        st_ctx reqmap ret Htid_src Htid_tgt
  | help_rel_eq _ _ ktr_s ktr_t itr msk' Hsrc_eq Htgt_eq
      Hmskctx Hnot_ret Hkont =>
      exact helping_onoff_case_ctx_event
        (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (rr := rr) ctx rs_t rs_s WF WFS ps pt rt rs tl mtid stid ths
        st_ctx reqmap itr_s itr_tgt0 ktr_s ktr_t itr msk'
        CIH Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl
        Hreqmap Htid_src Htid_tgt Hsrc_eq Htgt_eq Hmskctx
        Hnot_ret Hkont
  | help_rel_call _ _ ktr_t ktr_s ctx_call rs_s_call rs_t_call fn arg
      Hfn Hwf Hsrc_eq Htgt_eq Hkont =>
      exact helping_onoff_case_call
        (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (rr := rr) ctx rs_t rs_s WF WFS ps pt rt rs tl mtid stid ths
        st_ctx reqmap itr_s itr_tgt0 ktr_t ktr_s ctx_call
        rs_s_call rs_t_call
        fn arg CIH Hstid_cur_length Hlookup Hst_src Hst_tgt
        Hres Htl Hreqmap Htid_src Htid_tgt Hfn Hwf Hsrc_eq
        Htgt_eq Hkont
  | help_rel_inner_spawn _ _ arg ktr_s ktr_t Htgt_eq
      Hsrc_eq Hkont =>
      exact helping_onoff_case_inner_spawn
        (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (rr := rr) ctx rs_t rs_s WF WFS ps pt rt rs tl mtid stid ths
        st_ctx reqmap itr_s itr_tgt0 arg ktr_s ktr_t CIH
        Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl
        Hreqmap Htid_src Htid_tgt Htgt_eq Hsrc_eq Hkont
  | help_rel_join _ _ arg ktr_s ktr_t tid Htgt_eq Hsrc_eq Hkont =>
      exact helping_onoff_case_join
        (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (rr := rr) ctx rs_t rs_s WF WFS ps pt rt rs tl mtid stid ths
        st_ctx reqmap itr_s itr_tgt0 arg ktr_s ktr_t tid CIH
        Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl
        Hreqmap Htid_src Htid_tgt Htgt_eq Hsrc_eq Hkont
  | help_rel_terminate _ _ ktr_s ktr_t Hsrc_eq Htgt_eq Hkont =>
      exact helping_onoff_case_terminate
        (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (rr := rr) ctx rs_t rs_s WF WFS ps pt rt rs tl mtid stid ths
        st_ctx reqmap itr_s itr_tgt0 ktr_s ktr_t CIH
        Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl
        Hreqmap Htid_src Htid_tgt Hsrc_eq Htgt_eq Hkont

end HelpingOnOff

end
end CRIS
