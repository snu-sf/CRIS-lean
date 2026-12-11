/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofCallScheduler
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off call case

Named helper for Coq split point line 2447.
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
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 8000000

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

/-!
Coq line 2447 `{ (* call case *) }`: dispatch calls to Helping, scheduler, or
context functions and preserve the untagged invariant across the call
continuation.
-/
theorem helping_onoff_case_call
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
    (ktr_t ktr_s : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
    (ctx_call : Mod.t.{g+1} «Σ»)
    (rs_s_call rs_t_call : GRAUR «Σ»)
    (fn : String) (arg : Any.t.{g+1})
    (CIH :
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
          match old_tag with
          | some (Sum.inl (_, help_state.Pend _ _, _)) =>
              ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
                ths[mtid_i]? = some (i, ro_i)
          | some (Sum.inl (_, help_state.InProgress, _)) =>
              ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
                ths[mtid_i]? = some (i, ro_i)
          | _ => True)
    (Hst_src :
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldSrcState ths mtid st_ctx))
    (Hst_tgt :
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldTgtState ths mtid st_ctx))
    (Hres : HelpingResources.res_rel (hhelp := hhelp) reqmap rt rs)
    (Htl :
      tl[stid]? = some ((itr_s, itr_tgt0), none))
    (Hreqmap : reqmap_rel tl reqmap)
    (Htid_src :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? = some itr_s)
    (Htid_tgt :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? = some itr_tgt0)
    (Hfn :
      (fname.funid fn ∈ FinMapDom.dom (Mod.fnsems (HelpingOn.t (Γ := Γ) (α := α)
        (β := β) mn jobs)) ∨
        fname.funid fn ∈ FinMapDom.dom (Mod.fnsems (SchI.t (Γ := Γ)
          («Σ» := «Σ») (α := α) (β := β)))))
    (Hwf : Mod.wf ((HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs ★
        CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))) ★
        ctx_call))
    (Hsrc_eq :
      itr_s = (bd <- unwrapU (E := (lmodE.{g+1} (GRAUR «Σ»)))
          ((prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx_call rs_s_call) fn) ;;
        x <- bd arg ;; ⇓cris (ktr_s x)))
    (Htgt_eq :
      itr_tgt0 = (bd <- unwrapU (E := (lmodE.{g+1} (GRAUR «Σ»)))
          ((prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx_call rs_t_call) fn) ;;
        x <- bd arg ;; ⇓cris (ktr_t x)))
    (Hkont :
      ∀ ret : Any.t.{g+1},
        help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
          (mn := mn) (msk := msk) jobs
          (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) :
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
  -- Coq branch `{ (* call case *) ... }`: dispatch by call domain.
  rcases Hfn with Hon | Hsch
  · rcases (dom_helping_on (Γ := Γ) (α := α)
      (β := β) (τ := τ) mn jobs (fname.funid fn)).mp Hon
      with Hrun | Hhelp
    · exact (helping_onoff_case_call_run
        (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (rr := rr) ctx rs_t rs_s WF WFS ps pt rt rs tl mtid stid ths st_ctx
        reqmap itr_s itr_tgt0 ktr_t ktr_s ctx_call rs_s_call rs_t_call fn arg CIH
        Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl Hreqmap
        Htid_src Htid_tgt
        Hrun Hwf Hsrc_eq Htgt_eq Hkont)
    · exact (helping_onoff_case_call_help
        (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (rr := rr) ctx rs_t rs_s WF WFS ps pt rt rs tl mtid stid ths st_ctx
        reqmap itr_s itr_tgt0 ktr_t ktr_s ctx_call rs_s_call rs_t_call fn arg CIH
        Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl Hreqmap
        Htid_src Htid_tgt
        Hhelp Hwf Hsrc_eq Htgt_eq Hkont)
  · exact (helping_onoff_case_call_scheduler
        (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (rr := rr) ctx rs_t rs_s WF WFS ps pt rt rs tl mtid stid ths st_ctx
        reqmap itr_s itr_tgt0 ktr_t ktr_s ctx_call rs_s_call rs_t_call fn arg CIH
        Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl Hreqmap
        Htid_src Htid_tgt
        Hsch Hwf Hsrc_eq Htgt_eq Hkont)
end HelpingOnOff

end
end CRIS
