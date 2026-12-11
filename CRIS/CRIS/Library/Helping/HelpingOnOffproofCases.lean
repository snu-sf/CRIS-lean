/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofContinue
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off coinduction cases

Named branches from the Paco coinduction in
`library/helping/HelpingOnOffproof.v`.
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
The Coq coinduction first handles scheduler exhaustion and tagged helping
states, then ordinary untagged threads.  This file stores named ordinary-thread
branches so the exported theorem can keep only the case dispatch.
-/

theorem helping_onoff_case_ret
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (ps pt : smj) (res_t res_s : GRAUR «Σ») (stid mtid : Nat)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (reqmap : GMap Nat help_state.{g}) (ret : Any.t.{g+1})
    (Htid_src :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
          some (Ret (E := (lmodE.{g+1} (GRAUR «Σ»))) ret))
    (Htid_tgt :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
          some (Ret (E := (lmodE.{g+1} (GRAUR «Σ»))) ret)) :
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
      (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
        ret_src.2 = ret_tgt.2) ps pt
      (interpThread
        (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
        stid
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»)))
        (yieldSrcState ths mtid st_ctx, res_s))
      (interpThread
        (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
        stid
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»)))
        (yieldTgtState ths mtid st_ctx, res_t)) := by
  -- Coq ordinary-thread branch: both sides return only for scheduler thread 0.
  cases stid with
  | zero =>
      rw [helping_interpThread_ret_zero
        (prog := prog_s (Γ := Γ) (α := α) (β := β)
          (τ := τ) mn msk jobs ctx rs_s)
        (tp := tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»)))
        (st := (yieldSrcState ths mtid st_ctx, res_s)) ret Htid_src]
      rw [helping_interpThread_ret_zero
        (prog := prog_t (Γ := Γ) (α := α) (β := β)
          (τ := τ) mn msk jobs ctx rs_t)
        (tp := tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»)))
        (st := (yieldTgtState ths mtid st_ctx, res_t)) ret Htid_tgt]
      apply Paco.gpaco7_step (gf_mon := gsim_mon)
      apply _gsim.gsim_tauL (ps0 := ps)
      apply _gsim.gsim_tauR (pt0 := pt)
      apply _gsim.gsim_ret
      rfl
  | succ stid' =>
      rw [helping_interpThread_ret_succ
        (prog := prog_s (Γ := Γ) (α := α) (β := β)
          (τ := τ) mn msk jobs ctx rs_s)
        (tid := stid')
        (tp := tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»)))
        (st := (yieldSrcState ths mtid st_ctx, res_s)) ret Htid_src]
      apply Paco.gpaco7_step (gf_mon := gsim_mon)
      apply _gsim.gsim_tauL (ps0 := ps)
      unfold triggerUB unwrapU impossibleU
      apply _gsim.gsim_takeL (ps0 := smj_top)
      intro x
      cases x.down.down

theorem helping_onoff_case_done_client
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
    (reqid : Nat) (ret : SAny.t.{g})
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
      tl[stid]? =
        some ((itr_s, itr_tgt0),
          some (Sum.inl (reqid, help_state.Done ret, none))))
    (Hreqmap : reqmap_rel tl reqmap)
    (Htid_src :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? = some itr_s)
    (Htid_tgt :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? = some itr_tgt0)
    (Hrel_done :
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) jobs itr_s itr_tgt0
        (some (Sum.inl (reqid, help_state.Done ret, none)))) :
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
  have Hrs : ✓ rs := Hres.1
  have Hr : (Own rs : iProp «Σ») ⊢
      iprop(|==> (Own rt ∗ HelpingResources.HelpAuth reqmap ∗
        HelpingResources.HelpRun reqmap)) := Hres.2
  have Hcontinue_tag_active :=
    helping_onoff_continue_tag_active
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx
      HCIH Hstid_cur_length Hlookup Hst_src
  have Hcontinue_none :=
    helping_onoff_continue_none
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx reqmap
      HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt
  cases Hrel_done
  case help_rel_helpee_done =>
    rename_i N arg k_s k_t Hkont Htgt_eq Hsrc_eq
    rw [Hsrc_eq] at Htid_src
    rw [Htgt_eq] at Htid_tgt
    refine gsim_tau_src (Hi := by
      simpa [HelpingOn.scopes, HelpingOff.scopes,
        SRed.bind, option_Assume_sred, SBRed.bind,
        itreeS.bind_bind] using Htid_src) ?_
    refine gsim_tau_tgt (Hi := by
      simpa [helpee_pend_t] using Htid_tgt) ?_
    let afterAssume_s : Unit →
        Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
      fun _ =>
        ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N)) ;;;
        x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (Ret (E := crisE.{g+1} «Σ»)
              (R := Any.t.{g+1})
              (Any.upcast (T := SAny.t.{g}) ret))) ;;
        k_s x
    let afterAssume_t : Unit →
        Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
      fun _ =>
        x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
          (x <- SModTr.trans (Γ := Γ) (α := α)
            (β := β) (∅ : specmap.{g+1} «Σ»)
            (Sch.yield_namespace
                (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) N ;;;
              HelpingOn.try_run (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) mn jobs reqid) ;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := Any.t.{g+1}) x) ;;
        k_t x
    let current_s : Citree.{g+1}
        (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
      ⇓cris (⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
          (option_Assume (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) N) ;;;
        ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (Sch.yield_namespace (E := crisE.{g+1} «Σ»)
              («Σ» := «Σ») (α := α) (β := β) N)) ;;;
        x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SAny.t.{g}) ret))) ;;
        k_s x)
    let current_t : Citree.{g+1}
        (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
      ⇓cris (x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (option_Assume (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) N ;;;
          x <- SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                («Σ» := «Σ») (α := α) (β := β) N ;;;
              HelpingOn.try_run (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) mn jobs reqid) ;;
          Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1}) x) ;;
        k_t x)
    have Hstid_src_map_length :
        stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).length := by
      simpa [List.length_map] using Hstid_cur_length
    have Hstid_tgt_map_length :
        stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).length := by
      simpa [List.length_map] using Hstid_cur_length
    have Hin_s :
        ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).set stid current_s)[stid]? =
          some (⇓cris (x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
            (option_Assume (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) N) ;;
            afterAssume_s x)) := by
      simp [List.getElem?_set_self Hstid_src_map_length,
        current_s, afterAssume_s, SBRed.bind, SRed.bind,
        itreeS.bind_bind]
    have Hin_t :
        ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).set stid current_t)[stid]? =
          some (⇓cris (x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
            (option_Assume (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) N) ;;
            afterAssume_t x)) := by
      simp [List.getElem?_set_self Hstid_tgt_map_length,
        current_t, afterAssume_t, SBRed.bind, SRed.bind,
        itreeS.bind_bind]
    have Hafter : ∀ (rt1 rs1 : GRAUR «Σ»), ✓ rs1 →
        ((Own rs1 : iProp «Σ») ⊢ iprop(|==> (Own rt1 ∗
          HelpingResources.HelpAuth reqmap ∗
          HelpingResources.HelpRun reqmap))) →
        gpaco7 (@_gsim.{g+1,g+2,g+2})
          (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
          (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
          (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
            ret_src.2 = ret_tgt.2) smj_top smj_top
          (interpThread
            (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ)
              mn msk jobs ctx rs_s) stid
            (((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 : lmodThread.{g+1} «Σ»))).set stid current_s).set
                stid (⇓cris (afterAssume_s ())))
            (yieldSrcState ths mtid st_ctx, rs1))
          (interpThread
            (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ)
              mn msk jobs ctx rs_t) stid
            (((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.2 : lmodThread.{g+1} «Σ»))).set stid current_t).set
                stid (⇓cris (afterAssume_t ())))
            (yieldTgtState ths mtid st_ctx, rt1)) := by
      intro rt1 rs1 Hrs1 Hr1
      rw [List.set_set, List.set_set]
      let afterYield_s :
          Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
        x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (Ret (E := crisE.{g+1} «Σ»)
              (R := Any.t.{g+1})
              (Any.upcast (T := SAny.t.{g}) ret))) ;;
        k_s x
      let afterYield_t :
          Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
        x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (HelpingOn.try_run (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) mn jobs reqid)) ;;
        k_t x
      refine gsim_Yield_tgt
        (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (r := Bot7) (g := rr)
        (iprop(HelpingResources.HelpAuth reqmap ∗
          HelpingResources.HelpRun reqmap) : iProp «Σ»)
        N
        (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2)
        smj_top smj_top stid stid
        ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
            (⇓cris (afterAssume_s ())))
        ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
            (⇓cris (afterAssume_t ())))
        (HelpingOff.scopes mn) afterYield_s afterYield_t
        ctx st_ctx rs_t rs_s ths mtid mtid rt1 rs1
        WFS WF Hst_src Hst_tgt Hrs1 Hr1 ?_ ?_ ?_ ?_
      · simp [List.getElem?_set_self Hstid_src_map_length,
          afterAssume_s, afterYield_s, SBRed.bind, SRed.bind,
          SRed.ret, itreeS.bind_bind, itreeS.bind_ret_l]
      · simp [List.getElem?_set_self Hstid_tgt_map_length,
          afterAssume_t, afterYield_t, SBRed.bind, SRed.bind,
          SRed.ret, SBRed.ret, itreeS.bind_bind, itreeS.bind_ret_l]
      · rw [List.set_set, List.set_set]
        have Hdone0 :
            PartialMap.get? reqmap reqid =
              some (help_state.Done ret) := by
          exact reqmap_rel_Some reqmap reqid tl stid
            (itr_s, itr_tgt0) (help_state.Done ret) none
            Htl Hreqmap
        let tryRunAfterChoose
            (oret : ULift.{g+2,g+1} (Option SAny.t.{g})) :
            itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
          match oret.down with
          | none =>
              N' <- trigger (E := coreE.{g+1})
                (F := crisE.{g+1} «Σ») HelpNamespace.{g+1}
                (coreE.Choose HelpNamespace.{g+1}) ;;
              arg' <- trigger (E := coreE.{g+1})
                (F := crisE.{g+1} «Σ»)
                (ULift.{g+2,g+1} SAny.t.{g})
                (coreE.Choose (ULift.{g+2,g+1} SAny.t.{g})) ;;
              trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Guarantee (HelpingResources.HelpPend
                  reqid N'.down arg'.down)) ;;;
              ret' <- ITree.iter (fun arg' =>
                Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β) N'.down ;;;
                  SB.sandbox (msk_pure («Σ» := «Σ»))
                    (jobs arg')) arg'.down ;;
              trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume (HelpingResources.HelpDone reqid ret')) ;;;
              Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                (Any.upcast (T := SAny.t.{g}) ret')
          | some ret' =>
              trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Guarantee (HelpingResources.HelpDone reqid ret')) ;;;
              Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                (Any.upcast (T := SAny.t.{g}) ret')
        let k_choose
            (oret : ULift.{g+2,g+1} (Option SAny.t.{g})) :
            Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
          x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β)
              (∅ : specmap.{g+1} «Σ»)
              (tryRunAfterChoose oret)) ;;
          k_t x
        refine gsim_Choose_tgt
          (X := ULift.{g+2,g+1} (Option SAny.t.{g}))
          (k := k_choose)
          (Hi := by
            simp only [List.getElem?_set_self Hstid_tgt_map_length,
              Option.some.injEq, afterYield_t, HelpingOn.try_run,
              k_choose, itreeS.trigger, ITree.trigger]
            rw [SRed.bind]
            rw [SBRed.bind]
            rw [SRed.vis_coreE]
            rw [SBRed.vis]
            simp only [subevent_core_cris_eq, msk_scp, msk_true,
              SB.msk_default, Bool.true_or, Bool.cond_true, crisChoose,
              crisCore, SRed.ret, SBRed.ret, itreeS.bind_bind,
              itreeS.bind_ret_l]
            rfl) ?_
        intro oret
        cases horet : oret.down with
        | none =>
            let afterN2 (N2 : HelpNamespace.{g+1}) :
                itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
              arg2 <- trigger (E := coreE.{g+1})
                (F := crisE.{g+1} «Σ»)
                (ULift.{g+2,g+1} SAny.t.{g})
                (coreE.Choose (ULift.{g+2,g+1} SAny.t.{g})) ;;
              trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Guarantee (HelpingResources.HelpPend
                  reqid N2.down arg2.down)) ;;;
              ret2 <- ITree.iter (fun arg2 =>
                Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β) N2.down ;;;
                  SB.sandbox (msk_pure («Σ» := «Σ»))
                    (jobs arg2)) arg2.down ;;
              trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume (HelpingResources.HelpDone reqid ret2)) ;;;
              Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                (Any.upcast (T := SAny.t.{g}) ret2)
            let k_N2 (N2 : HelpNamespace.{g+1}) :
                Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ») (afterN2 N2)) ;;
              k_t x
            refine gsim_Choose_tgt
              (X := HelpNamespace.{g+1}) (k := k_N2)
              (Hi := by
                simp only [List.set_set]
                simp only [List.getElem?_set_self
                  Hstid_tgt_map_length, Option.some.injEq,
                  k_choose, tryRunAfterChoose, horet,
                  itreeS.trigger, ITree.trigger]
                rw [SRed.bind]
                rw [SBRed.bind]
                rw [SRed.vis_coreE]
                rw [SBRed.vis]
                simp only [subevent_core_cris_eq, msk_scp,
                  msk_true, SB.msk_default, Bool.true_or,
                  Bool.cond_true, crisChoose, crisCore, k_N2,
                  afterN2, SRed.ret, SBRed.ret,
                  itreeS.trigger, ITree.trigger,
                  itreeS.bind_bind, itreeS.bind_ret_l]) ?_
            intro N2
            let afterArg2
                (arg2 : ULift.{g+2,g+1} SAny.t.{g}) :
                itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
              trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Guarantee (HelpingResources.HelpPend
                  reqid N2.down arg2.down)) ;;;
              ret2 <- ITree.iter (fun arg2 =>
                Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β) N2.down ;;;
                  SB.sandbox (msk_pure («Σ» := «Σ»))
                    (jobs arg2)) arg2.down ;;
              trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume (HelpingResources.HelpDone reqid ret2)) ;;;
              Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                (Any.upcast (T := SAny.t.{g}) ret2)
            let k_arg2
                (arg2 : ULift.{g+2,g+1} SAny.t.{g}) :
                Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ») (afterArg2 arg2)) ;;
              k_t x
            refine gsim_Choose_tgt
              (X := ULift.{g+2,g+1} SAny.t.{g}) (k := k_arg2)
              (Hi := by
                simp only [List.set_set]
                simp only [List.getElem?_set_self
                  Hstid_tgt_map_length, Option.some.injEq,
                  k_N2, afterN2, k_arg2, afterArg2,
                  itreeS.trigger, ITree.trigger]
                rw [SRed.bind]
                rw [SBRed.bind]
                rw [SRed.vis_coreE]
                rw [SBRed.vis]
                simp only [subevent_core_cris_eq, msk_scp,
                  msk_true, SB.msk_default, Bool.true_or,
                  Bool.cond_true, crisChoose, crisCore, SRed.ret,
                  SBRed.ret, itreeS.trigger, ITree.trigger,
                  itreeS.bind_bind, itreeS.bind_ret_l]) ?_
            intro arg2
            let afterPend :
                itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
              ret2 <- ITree.iter (fun arg2 =>
                Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β) N2.down ;;;
                  SB.sandbox (msk_pure («Σ» := «Σ»))
                    (jobs arg2)) arg2.down ;;
              trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume (HelpingResources.HelpDone reqid ret2)) ;;;
              Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                (Any.upcast (T := SAny.t.{g}) ret2)
            let k_pend (_ : Unit) :
                Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ») afterPend) ;;
              k_t x
            refine gsim_Guarantee_tgt
              (P := HelpingResources.HelpPend
                reqid N2.down arg2.down)
              (k := k_pend)
              (Hi := by
                simp only [List.set_set]
                simp only [List.getElem?_set_self
                  Hstid_tgt_map_length, Option.some.injEq,
                  k_arg2, afterArg2, k_pend, afterPend,
                  itreeS.trigger, ITree.trigger]
                rw [SRed.bind]
                rw [SBRed.bind]
                rw [SRed.vis_agE]
                rw [SBRed.vis]
                simp only [subevent_ag_cris_eq, msk_scp,
                  msk_true, SB.msk_default, Bool.true_or,
                  Bool.cond_true, crisGuarantee, SRed.ret,
                  SBRed.ret, itreeS.trigger, ITree.trigger,
                  itreeS.bind_bind, itreeS.bind_ret_l]) ?_
            intro rt2 Hupd
            have Hclaim := HelpingResources.res_rel_claim
              reqmap rt1 rs1 reqid N2.down arg2.down rt2
              ⟨Hrs1, Hr1⟩ Hupd.2
            rw [Hdone0] at Hclaim
            cases Hclaim.1
        | some ret0 =>
            let k_done (_ : Unit) :
                Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              k_t (Any.upcast (T := SAny.t.{g}) ret0)
            refine gsim_Guarantee_tgt
              (P := HelpingResources.HelpDone reqid ret0)
              (k := k_done)
              (Hi := by
                rw [List.set_set]
                simp only [List.getElem?_set_self
                  Hstid_tgt_map_length, Option.some.injEq,
                  k_choose, tryRunAfterChoose, horet,
                  itreeS.trigger, ITree.trigger]
                rw [SRed.bind]
                rw [SBRed.bind]
                rw [SRed.vis_agE]
                rw [SBRed.vis]
                simp only [subevent_ag_cris_eq, msk_scp,
                  msk_true, SB.msk_default, Bool.true_or,
                  Bool.cond_true, crisGuarantee, k_done, SRed.ret,
                  SBRed.ret, itreeS.trigger, ITree.trigger,
                  itreeS.bind_bind,
                  itreeS.bind_ret_l]) ?_
            intro rt2 Hupd
            have Hobserve := HelpingResources.res_rel_observe
              reqmap rt1 rs1 reqid ret0 rt2
              ⟨Hrs1, Hr1⟩ Hupd.2
            have Hret : ret0 = ret := by
              rw [Hdone0] at Hobserve
              simpa using Hobserve.1.symm
            subst ret0
            let new_s :
                Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                  Any.t.{g+1} :=
              ⇓cris afterYield_s
            let new_t :
                Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                  Any.t.{g+1} :=
              ⇓cris (k_t (Any.upcast (T := SAny.t.{g}) ret))
            have Hrel_new :
                help_rel (Γ := Γ) (α := α) (β := β)
                  (τ := τ) (mn := mn) (msk := msk)
                  jobs new_s new_t none := by
              have Hafter :
                  afterYield_s =
                    k_s (Any.upcast (T := SAny.t.{g}) ret) := by
                simp [afterYield_s, SRed.ret, SBRed.ret,
                  itreeS.bind_ret_l]
              simpa [new_s, new_t, Hafter] using
                Hkont (Any.upcast (T := SAny.t.{g}) ret)
            have Hreqmap_new :
                reqmap_rel
                  (tl.set stid ((new_s, new_t), none))
                  reqmap := by
              exact reqmap_rel_done tl stid reqid
                (itr_s, itr_tgt0) (new_s, new_t)
                reqmap ret Htl Hreqmap
            simp only [List.set_set]
            refine gsim_yield_namespace_src_none
              (Γ := Γ) (α := α) (β := β) (τ := τ)
              (N := N) (r := Bot7) (gp := rr)
              (RR := fun ret_src ret_tgt :
                threadRet.{g+1} «Σ» =>
                ret_src.2 = ret_tgt.2)
              (p_s := smj_top) (p_t := smj_top)
              (st_s := yieldSrcState ths mtid st_ctx)
              (prog_s := prog_s (Γ := Γ) (α := α)
                (β := β) (τ := τ) mn msk jobs ctx rs_s)
              (tid_s := stid)
              (tp_s :=
                ((tl.map (fun x :
                    (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
                    (⇓cris
                      ((⇓sb(msk_scp (HelpingOff.scopes mn)
                        msk_true)
                        (SModTr.trans (Γ := Γ) (α := α)
                          (β := β)
                          (∅ : specmap.{g+1} «Σ»)
                          (Sch.yield_namespace
                            (E := crisE.{g+1} «Σ»)
                            («Σ» := «Σ») (α := α) (β := β)
                            N))) ;;; afterYield_s))))
              (scp := HelpingOff.scopes mn)
              (cont_s := afterYield_s) (res := rs1)
              (itr_t := interpThread
                (prog_t (Γ := Γ) (α := α) (β := β)
                  (τ := τ) mn msk jobs ctx rs_t)
                stid
                ((tl.map (fun x :
                    (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
                    (⇓cris (k_done ())))
                (yieldTgtState ths mtid st_ctx, rt2)) ?_ ?_
            · simp [List.getElem?_set_self
                Hstid_src_map_length, afterYield_s,
                SRed.bind, SRed.ret, SBRed.bind,
                SBRed.ret, itreeS.bind_bind,
                itreeS.bind_ret_l]
            · rw [List.set_set]
              simpa [new_s, new_t, k_done] using
                Hcontinue_none rt2 rs1 Hobserve.2
                  new_s new_t Hrel_new Hreqmap_new
      · intro Hmtid
        constructor
        · exact Hmtid
        · intro mtid_t1 stid_t1 Hmtid_t1
          refine ⟨mtid_t1, stid_t1, Hmtid_t1, ?_⟩
          intro rt2 rs2 Hrs2 Hr2
          rw [List.set_set, List.set_set]
          let new_s :
              Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                Any.t.{g+1} :=
            ⇓cris (Tau ((⇓sb(msk_scp
              (HelpingOff.scopes mn) msk_true)
              (option_Assume (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) N ;;;
                SModTr.trans (Γ := Γ) (α := α)
                  (β := β) (∅ : specmap.{g+1} «Σ»)
                  (Sch.yield_namespace
                    (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β)
                    N))) ;;; afterYield_s))
          let new_t :
              Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                Any.t.{g+1} :=
            ⇓cris (Tau ((⇓sb(msk_scp
              (HelpingOff.scopes mn) msk_true)
              (option_Assume (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) N ;;;
                SModTr.trans (Γ := Γ) (α := α)
                  (β := β) (∅ : specmap.{g+1} «Σ»)
                  (Sch.yield_namespace
                    (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β)
                    N))) ;;; afterYield_t))
          have Hrel_new :
              help_rel (Γ := Γ) (α := α) (β := β)
                (τ := τ) (mn := mn) (msk := msk)
                jobs new_s new_t
                (some (Sum.inl (reqid,
                  help_state.Done ret, none))) := by
            refine help_rel.help_rel_helpee_done
              (Γ := Γ) (α := α) (β := β) (τ := τ)
              (mn := mn) (msk := msk) (jobs := jobs)
              (N := N) (rid := reqid) (arg := arg)
              (itr_s := new_s)
              (itr_t := new_t) (ktr_s := k_s)
              (ktr_t := k_t) (ret := ret) ?_ ?_ Hkont
            · simp [new_t, afterYield_t, helpee_pend_t,
                SRed.bind, SRed.ret, SBRed.bind,
                SBRed.ret, itreeS.bind_bind,
                itreeS.bind_ret_l]
            · simp [new_s, afterYield_s, SRed.bind,
                option_Assume_sred, SRed.ret,
                SBRed.bind, SBRed.ret,
                itreeS.bind_bind, itreeS.bind_ret_l]
              rfl
          have Hreqmap_new :
              reqmap_rel
                (tl.set stid ((new_s, new_t),
                  some (Sum.inl (reqid,
                    help_state.Done ret, none))))
                reqmap := by
            exact reqmap_rel_id stid (itr_s, itr_tgt0)
              (new_s, new_t)
              (some (Sum.inl (reqid,
                help_state.Done ret, none)))
              tl reqmap Htl Hreqmap
          simpa only [List.set_set] using
            Hcontinue_tag_active rt2 rs2 reqmap
              ⟨Hrs2, Hr2⟩ Hst_tgt new_s new_t
              (some (Sum.inl (reqid,
                help_state.Done ret, none)))
              Hrel_new Hreqmap_new trivial mtid_t1 stid_t1
    have Hsim := gsim_option_Assume_both_view
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
      (r := Bot7) (g := rr)
      (iprop(HelpingResources.HelpAuth reqmap ∗
        HelpingResources.HelpRun reqmap) : iProp «Σ»)
      N
      (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
        ret_src.2 = ret_tgt.2)
      smj_top smj_top
      (yieldSrcState ths mtid st_ctx)
      (yieldTgtState ths mtid st_ctx)
      (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn msk jobs ctx rs_s)
      (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn msk jobs ctx rs_t)
      stid stid
      ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»))).set stid current_s)
      ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»))).set stid current_t)
      (HelpingOff.scopes mn) afterAssume_s afterAssume_t rt rs
      Hin_s Hin_t Hrs Hr Hafter
    simpa [current_s, current_t, afterAssume_s, afterAssume_t,
      SBRed.bind, SRed.bind, itreeS.bind_bind, itreeS.bind_ret_l] using! Hsim

end HelpingOnOff

end
end CRIS
