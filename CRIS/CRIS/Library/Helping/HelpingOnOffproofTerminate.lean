/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofJoin
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off termination continuation

Named helper for Coq split point line 3519.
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
Coq line 3519 `{ (* inner_spawn - continuation *) }` in the baseline comment is
the termination continuation case: unfold `Sch.terminate`, handle scheduler
choices, and continue as an untagged thread.
-/
theorem helping_onoff_case_terminate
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
    (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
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
    (Hsrc_eq :
      itr_s = ⇓cris (x <- ⇓sb(CFilter.msk_filter_out msk
        (msk_real (msk_scp SchI.scopes msk_true)))
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (x_ <- Sch.terminate (E := crisE.{g+1} «Σ») ;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SchUnit.{g}) (ULift.up x_)))) ;;
        ktr_s x))
    (Htgt_eq :
      itr_tgt0 = ⇓cris (x <- ⇓sb(CFilter.msk_filter_out msk
        (msk_real (msk_scp SchI.scopes msk_true)))
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (x_ <- Sch.terminate (E := crisE.{g+1} «Σ») ;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SchUnit.{g}) (ULift.up x_)))) ;;
        ktr_t x))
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
  -- Coq branch `{ (* inner_spawn - continuation *) }` / terminate case.
  have Hcontinue_none :=
    helping_onoff_continue_none
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx reqmap
      CIH Hstid_cur_length Hlookup Hst_src Hst_tgt
  rw [Hsrc_eq] at Htid_src
  rw [Htgt_eq] at Htid_tgt
  unfold Sch.terminate at Htid_src Htid_tgt
  rw [Seal.sealing_eq] at Htid_src Htid_tgt
  rw [unfold_iterC] at Htid_src Htid_tgt
  have Hstid_src_map_length :
      stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»))).length := by
    simpa [List.length_map] using Hstid_cur_length
  have Hstid_tgt_map_length :
      stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»))).length := by
    simpa [List.length_map] using Hstid_cur_length
  refine gsim_tau_src (Hi := by
    simpa [SBRed.bind, SRed.bind, SRed.tau,
      SBRed.tau, itreeS.bind_tau, itreeS.bind_bind]
      using Htid_src) ?_
  refine gsim_tau_tgt (Hi := by
    simpa [SBRed.bind, SRed.bind, SRed.tau,
      SBRed.tau, itreeS.bind_tau, itreeS.bind_bind]
      using Htid_tgt) ?_
  let schedMask : emask.{g+1} «Σ» :=
    CFilter.msk_filter_out msk
      (msk_real (msk_scp SchI.scopes msk_true))
  let terminateRest : Citree.{g+1} (crisE.{g+1} «Σ»)
      Any.t.{g+1} :=
    r <- Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ Unit)
      (Sum.inl ()) ;;
    r <- ITree.on_left r
      (fun i' : Unit =>
        iterC (fun _ : Unit =>
          Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
          Ret (E := crisE.{g+1} «Σ»)
            (R := Unit ⊕ Unit) (Sum.inl ())) i') ;;
    Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
      (Any.upcast (T := SchUnit.{g}) (ULift.up r))
  let callCont_s : Any.t.{g+1} →
      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    fun _ =>
      x <- ⇓sb(schedMask)
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ») terminateRest) ;;
      ktr_s x
  let callCont_t : Any.t.{g+1} →
      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    fun _ =>
      x <- ⇓sb(schedMask)
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ») terminateRest) ;;
      ktr_t x
  let rejectCall : Citree.{g+1} (crisE.{g+1} «Σ»)
      Any.t.{g+1} :=
    crisTake («Σ» := «Σ») (EventProp.{g+1} False)
      (fun h : EventProp.{g+1} False =>
        False.elim
          (C := Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1})
          h.down.down)
  let afterCall_s : Citree.{g+1} (crisE.{g+1} «Σ»)
      Any.t.{g+1} :=
    if fn_name SchHdr.yield.{g} ∈ msk then
      rejectCall
    else
      Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
      callCont_s Sch.yieldArg
  let afterCall_t : Citree.{g+1} (crisE.{g+1} «Σ»)
      Any.t.{g+1} :=
    if fn_name SchHdr.yield.{g} ∈ msk then
      rejectCall
    else
      Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
      callCont_t Sch.yieldArg
  let current_s : Citree.{g+1} (crisE.{g+1} «Σ»)
      Any.t.{g+1} :=
    x <- ⇓sb(schedMask)
      (SModTr.trans (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (Sch.yieldCall (E := crisE.{g+1} «Σ»))) ;;
    callCont_s x
  let current_t : Citree.{g+1} (crisE.{g+1} «Σ»)
      Any.t.{g+1} :=
    x <- ⇓sb(schedMask)
      (SModTr.trans (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (Sch.yieldCall (E := crisE.{g+1} «Σ»))) ;;
    callCont_t x
  have Htid_s_tau2 :
      ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
        (⇓cris current_s))[stid]? =
        some (⇓cris (Tau afterCall_s)) := by
    simp only [List.getElem?_set_self Hstid_src_map_length,
      Option.some.injEq, afterCall_s, callCont_s,
      current_s, terminateRest, schedMask]
    rw [SRed.bind]
    rw [Sch.yieldCall]
    rw [SRed.call]
    rw [SBRed.bind]
    rw [SBRed.tau]
    rw [show PartialMap.get? (∅ : specmap.{g+1} «Σ»).1
        (fname.funid (fn_name SchHdr.yield.{g})) =
          none by
      exact Iris.Std.lookup_empty]
    simp only [SModTr.HoareCall]
    unfold SModTr.triggerCall itreeS.trigger ITree.trigger
    rw [SBRed.vis]
    by_cases Hyieldmsk : fn_name SchHdr.yield.{g} ∈ msk
    · simp [afterCall_s, rejectCall, Hyieldmsk,
        subevent_call_cris_eq, CFilter.msk_filter_out,
        msk_real, msk_scp, SchI.scopes, SchI.v_ths,
        SchI.v_tid, SB.msk_default, bool_decide_False,
        itreeS.bind_tau, itreeS.bind_bind, itreeS.bind_ret_l]
      rw [false_take_vis_bind_eq_crisTake]
    · rw [itreeS.bind_tau]
      simp [afterCall_s, Hyieldmsk, subevent_call_cris_eq,
        CFilter.msk_filter_out, msk_real, msk_scp,
        SchI.scopes, SchI.v_ths, SchI.v_tid,
        SB.msk_default, msk_true, bool_decide_True, SRed.bind,
        SBRed.ret, itreeS.bind_tau, itreeS.bind_bind,
        itreeS.bind_ret_l]
  have Htid_t_tau2 :
      ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
        (⇓cris current_t))[stid]? =
        some (⇓cris (Tau afterCall_t)) := by
    simp only [List.getElem?_set_self Hstid_tgt_map_length,
      Option.some.injEq, afterCall_t, callCont_t,
      current_t, terminateRest, schedMask]
    rw [SRed.bind]
    rw [Sch.yieldCall]
    rw [SRed.call]
    rw [SBRed.bind]
    rw [SBRed.tau]
    rw [show PartialMap.get? (∅ : specmap.{g+1} «Σ»).1
        (fname.funid (fn_name SchHdr.yield.{g})) =
          none by
      exact Iris.Std.lookup_empty]
    simp only [SModTr.HoareCall]
    unfold SModTr.triggerCall itreeS.trigger ITree.trigger
    rw [SBRed.vis]
    by_cases Hyieldmsk : fn_name SchHdr.yield.{g} ∈ msk
    · simp [afterCall_t, rejectCall, Hyieldmsk,
        subevent_call_cris_eq, CFilter.msk_filter_out,
        msk_real, msk_scp, SchI.scopes, SchI.v_ths,
        SchI.v_tid, SB.msk_default, bool_decide_False,
        itreeS.bind_tau, itreeS.bind_bind, itreeS.bind_ret_l]
      rw [false_take_vis_bind_eq_crisTake]
    · rw [itreeS.bind_tau]
      simp [afterCall_t, Hyieldmsk, subevent_call_cris_eq,
        CFilter.msk_filter_out, msk_real, msk_scp,
        SchI.scopes, SchI.v_ths, SchI.v_tid,
        SB.msk_default, msk_true, bool_decide_True, SRed.bind,
        SBRed.ret, itreeS.bind_tau, itreeS.bind_bind,
        itreeS.bind_ret_l]
  refine gsim_tau_src (Hi := by
    simpa [current_s, callCont_s, terminateRest, schedMask,
      SRed.bind, SRed.ret, SBRed.bind, SBRed.ret,
      itreeS.bind_bind, itreeS.bind_ret_l] using Htid_s_tau2) ?_
  refine gsim_tau_tgt (Hi := by
    simpa [current_t, callCont_t, terminateRest, schedMask,
      SRed.bind, SRed.ret, SBRed.bind, SBRed.ret,
      itreeS.bind_bind, itreeS.bind_ret_l] using Htid_t_tau2) ?_
  repeat rw [List.set_set]
  by_cases Hyieldmsk_call :
      fn_name SchHdr.yield.{g} ∈ msk
  · have Htid_s_take :
        ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
          (⇓cris afterCall_s))[stid]? =
          some (⇓cris
            (crisTake («Σ» := «Σ»)
              (EventProp.{g+1} False)
              (fun h : EventProp.{g+1} False =>
                False.elim
                  (C := Citree.{g+1}
                    (crisE.{g+1} «Σ») Any.t.{g+1})
                  h.down.down))) := by
      simp [List.getElem?_set_self Hstid_src_map_length,
        afterCall_s, rejectCall, Hyieldmsk_call]
    refine gsim_Take_src (X := EventProp.{g+1} False)
      (k := fun h : EventProp.{g+1} False =>
        False.elim
          (C := Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1})
          h.down.down) (Hi := Htid_s_take) ?_
    intro h
    exact False.elim h.down.down
  · have Htid_s_call :
        ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
          (⇓cris afterCall_s))[stid]? =
          some (⇓cris
            (crisCall (fn_name SchHdr.yield.{g})
              Sch.yieldArg callCont_s)) := by
      simp [List.getElem?_set_self Hstid_src_map_length,
        afterCall_s, callCont_s, Hyieldmsk_call, Sch.yieldCall,
        crisCall, crisCallCore]
    have Htid_t_call :
        ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
          (⇓cris afterCall_t))[stid]? =
          some (⇓cris
            (crisCall (fn_name SchHdr.yield.{g})
              Sch.yieldArg callCont_t)) := by
      simp [List.getElem?_set_self Hstid_tgt_map_length,
        afterCall_t, callCont_t, Hyieldmsk_call, Sch.yieldCall,
        crisCall, crisCallCore]
    refine gsim_Call_src (Hi := Htid_s_call) ?_
    have Hsrc_callThread :
      callThreadCont
        (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ)
          mn msk jobs ctx rs_s)
        stid
        ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
          (⇓cris afterCall_s))
        (yieldSrcState ths mtid st_ctx, rs)
        (fn_name SchHdr.yield.{g}) Sch.yieldArg callCont_s =
      interpThread
        (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ)
          mn msk jobs ctx rs_s)
        stid
        (((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
          (⇓cris afterCall_s)).set stid
            (x <- (yield (Γ := Γ) (α := α) (β := β)
              (τ := τ) msk) Sch.yieldArg ;;
              Tau (⇓cris (callCont_s x))))
        (yieldSrcState ths mtid st_ctx, rs) := by
      unfold callThreadCont interpThread
      rw [prog_s_yield (Γ := Γ) (α := α) (β := β)
        (τ := τ) (mn := mn) (msk := msk) (jobs := jobs)
        ctx rs_s WFS]
      simp [unwrapU, itreeS.bind_ret_l]
    rw [Hsrc_callThread]
    refine gsim_Call_tgt (Hi := Htid_t_call) ?_
    rw [List.set_set]
    have Htgt_callThread :
      callThreadCont
        (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ)
          mn msk jobs ctx rs_t)
        stid
        ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
          (⇓cris afterCall_t))
        (yieldTgtState ths mtid st_ctx, rt)
        (fn_name SchHdr.yield.{g}) Sch.yieldArg callCont_t =
      interpThread
        (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ)
          mn msk jobs ctx rs_t)
        stid
        (((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
          (⇓cris afterCall_t)).set stid
            (x <- (yield (Γ := Γ) (α := α) (β := β)
              (τ := τ) msk) Sch.yieldArg ;;
              Tau (⇓cris (callCont_t x))))
        (yieldTgtState ths mtid st_ctx, rt) := by
      unfold callThreadCont interpThread
      rw [prog_t_yield (Γ := Γ) (α := α) (β := β)
        (τ := τ) (mn := mn) (msk := msk) (jobs := jobs)
        ctx rs_t WF]
      simp [unwrapU, itreeS.bind_ret_l]
    rw [Htgt_callThread]
    repeat rw [List.set_set]
    let new_s : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
      x <- (yield (Γ := Γ) (α := α) (β := β) (τ := τ)
        msk) Sch.yieldArg ;;
      Tau (⇓cris (callCont_s x))
    let new_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
      x <- (yield (Γ := Γ) (α := α) (β := β) (τ := τ)
        msk) Sch.yieldArg ;;
      Tau (⇓cris (callCont_t x))
    have Hnew_rel :
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) jobs new_s new_t none := by
      refine help_rel.help_rel_call
        (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (ctx := ctx) (rs_s := rs_s) (rs_t := rs_t)
        (fn := fn_name SchHdr.yield.{g})
        (arg := Sch.yieldArg.{g})
        (itr_s := new_s) (itr_t := new_t)
        (ktr_s := fun x => Tau (callCont_s x))
        (ktr_t := fun x => Tau (callCont_t x)) ?_ WF ?_ ?_ ?_
      · right
        refine Iris.Std.elem_of_dom_2 (x := some
          (msk_real (msk_scp SchI.scopes msk_true),
            SModTr.trans_fnsem (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (none,
                cfunU (E := crisE.{g+1} «Σ»)
                  (fn_type SchHdr.yield.{g})
                  (SchI.yield (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β))))) ?_
        letI : concGS «Σ» := concInst (Γ := Γ)
          (α := α) (β := β) (τ := τ)
        simp [SchI.t, SchI.smod, SMod.to_mod,
          Mod.fnsems, SMod.fnsems, SMod.fnsem_to_mod,
          PartialMap.get?, Std.ExtTreeMap.getElem?_map]
        refine ⟨none,
          cfunU (E := crisE.{g+1} «Σ»)
            (fn_type SchHdr.yield.{g})
            (SchI.yield (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β)), ?_, rfl⟩
        change PartialMap.get? (M := GMap fname)
            (SchI.fnsems (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β))
            (fname.funid (fn_name SchHdr.yield.{g})) =
          some (some (msk_real
            (msk_scp SchI.scopes msk_true), none,
            cfunU (E := crisE.{g+1} «Σ»)
              (fn_type SchHdr.yield.{g})
              (SchI.yield (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β))))
        unfold SchI.fnsems
        rw [Iris.Std.lookup_insert_ne (by decide),
          Iris.Std.lookup_insert]
      · simpa [new_s, prog_s_yield (Γ := Γ) (α := α)
          (β := β) (τ := τ) (mn := mn) (msk := msk)
          (jobs := jobs) ctx rs_s WFS, unwrapU,
          itreeS.bind_ret_l, Red.tau]
      · simpa [new_t, prog_t_yield (Γ := Γ) (α := α)
          (β := β) (τ := τ) (mn := mn) (msk := msk)
          (jobs := jobs) ctx rs_t WF, unwrapU,
          itreeS.bind_ret_l, Red.tau]
      · intro ret
        refine help_rel.help_rel_eq
          (Γ := Γ) (α := α) (β := β) (τ := τ)
          (mn := mn) (msk := msk) (jobs := jobs)
          (itr_s := ⇓cris (Tau (callCont_s ret)))
          (itr_t := ⇓cris (Tau (callCont_t ret)))
          (ktr_s := fun _ => callCont_s ret)
          (ktr_t := fun _ => callCont_t ret)
          (itr := Tau (Ret (E := crisE.{g+1} «Σ»)
            (R := Any.t.{g+1}) Sch.yieldArg))
          (msk' := msk_scp [] msk_true) ?_ ?_ ?_ ?_ ?_
        · simp [callCont_s, SBRed.tau, SBRed.ret,
            itreeS.bind_tau, itreeS.bind_ret_l]
        · simp [callCont_t, SBRed.tau, SBRed.ret,
            itreeS.bind_tau, itreeS.bind_ret_l]
        · constructor
          · intro k hk
            exact False.elim (by
              exact bool_decide_eq_true_1 False
                (by simpa [msk_scp, subevent_pg_cris_eq]
                  using hk))
          · intro k v hk
            exact False.elim (by
              exact bool_decide_eq_true_1 False
                (by simpa [msk_scp, subevent_pg_cris_eq]
                  using hk))
        · intro ret0 hret0
          have ho := congrArg observe hret0
          unfold Tau Ret at ho
          simp at ho
        · intro _
          refine help_rel.help_rel_terminate
            (Γ := Γ) (α := α) (β := β) (τ := τ)
            (mn := mn) (msk := msk) (jobs := jobs)
            (itr_s := ⇓cris (callCont_s ret))
            (itr_t := ⇓cris (callCont_t ret))
            (ktr_s := ktr_s) (ktr_t := ktr_t) ?_ ?_ Hkont
          · simp [callCont_s, terminateRest, schedMask,
              Sch.terminate, Seal.sealing_eq, SRed.bind,
              SRed.ret, SBRed.bind, SBRed.ret,
              itreeS.bind_bind, itreeS.bind_ret_l,
              ITree.on_left]
          · simp [callCont_t, terminateRest, schedMask,
              Sch.terminate, Seal.sealing_eq, SRed.bind,
              SRed.ret, SBRed.bind, SBRed.ret,
              itreeS.bind_bind, itreeS.bind_ret_l,
              ITree.on_left]
    exact Hcontinue_none rt rs Hres new_s new_t Hnew_rel
      (reqmap_rel_id stid (itr_s, itr_tgt0) (new_s, new_t)
        none tl reqmap Htl Hreqmap)

end HelpingOnOff

end
end CRIS
