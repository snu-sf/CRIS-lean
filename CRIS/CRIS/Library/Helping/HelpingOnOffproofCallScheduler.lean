/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofBase
public import CRIS.Library.Helping.HelpingOnOffproofCallHelp
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off scheduler-call case

Named helper for scheduler calls inside Coq line 2447.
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
  universe u

  variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
  variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
  variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α]
  variable [hcris : crisG Γ «Σ» α β τ] [hsch : schGS Γ «Σ» α]
variable [hhelp : helpingGS.{g} «Σ»]

  variable (mn : String) (msk : GSet String)
  variable (jobs : SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g}))

  private theorem helping_list_set_append_left {A : Type u} (xs : List A)
      {i : Nat} (h : i < xs.length) (x y : A) :
      (xs ++ [x]).set i y = (xs.set i y) ++ [x] := by
    ext j
    simp [List.getElem?_append, List.getElem?_set, h]

  private theorem helping_join_step_match_order (ths : thpool.{g})
      (jtid : Nat) :
      (match ths[jtid]? with
      | none =>
          Ret (E := crisE.{g+1} «Σ»)
            (R := Unit ⊕ Option SAny.t.{g})
            (Sum.inr none)
      | some (_, some rv) =>
          Ret (E := crisE.{g+1} «Σ»)
            (R := Unit ⊕ Option SAny.t.{g})
            (Sum.inr (some rv))
      | some (_, none) =>
          ccallU (E := crisE.{g+1} «Σ»)
            SchHdr.yield.{g} (ULift.up ()) ;;;
          Ret (E := crisE.{g+1} «Σ»)
            (R := Unit ⊕ Option SAny.t.{g})
            (Sum.inl ())) =
      (match ths[jtid]? with
      | some (_, some rv) =>
          Ret (E := crisE.{g+1} «Σ»)
            (R := Unit ⊕ Option SAny.t.{g})
            (Sum.inr (some rv))
      | some (_, none) =>
          ccallU (E := crisE.{g+1} «Σ»)
            SchHdr.yield.{g} (ULift.up ()) ;;;
          Ret (E := crisE.{g+1} «Σ»)
            (R := Unit ⊕ Option SAny.t.{g})
            (Sum.inl ())
      | none =>
          Ret (E := crisE.{g+1} «Σ»)
            (R := Unit ⊕ Option SAny.t.{g})
            (Sum.inr none)) := by
    cases h : ths[jtid]? with
    | none =>
        simp [h]
    | some p =>
        rcases p with ⟨stid, rv⟩
        cases rv <;> simp [h]

/-!
Coq line 2447 `{ (* call case *) }`, scheduler-domain arm.
-/
theorem helping_onoff_case_call_scheduler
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
    (Hsch :
      fname.funid fn ∈ FinMapDom.dom (Mod.fnsems (SchI.t (Γ := Γ)
        («Σ» := «Σ») (α := α) (β := β))))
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
  -- Coq line 2447 `{ (* call case *) }`, scheduler-domain arm.
  -- Coq branch `{ (* call case *) ... }`.
  have Hcontinue_tag_active :=
    helping_onoff_continue_tag_active
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx
      CIH Hstid_cur_length Hlookup Hst_src
  have Hcontinue_none :=
    helping_onoff_continue_none
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx reqmap
      CIH Hstid_cur_length Hlookup Hst_src Hst_tgt
  have Hcontinue_spawn_ths :=
    helping_onoff_continue_spawn_ths_id
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx reqmap
      itr_s itr_tgt0 CIH Hstid_cur_length Hlookup Htl Hreqmap
  have Hcontinue_call :=
    helping_onoff_continue_call
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s WF rt rs tl mtid stid ths st_ctx reqmap
      itr_s itr_tgt0 CIH Hstid_cur_length Hlookup Hst_src
      Hst_tgt Hres Htl Hreqmap
  rw [Hsrc_eq] at Htid_src
  rw [Htgt_eq] at Htid_tgt
  have WFS_call :
      Mod.wf (mod_src (Γ := Γ) (α := α) (β := β)
        (τ := τ) mn msk jobs ★ ctx_call) := by
    exact wf_src (Γ := Γ) (α := α) (β := β)
      (τ := τ) mn msk jobs ctx_call Hwf
  rcases (dom_sch (Γ := Γ) (α := α) (β := β)
    (τ := τ) (fname.funid fn)).mp Hsch with
    Hinner | Hspawn | Hyield | Hjoin
  · injection Hinner with Hinner'
    cases Hinner'
    have Hstid_src_map_length :
        stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).length := by
      simpa [List.length_map] using Hstid_cur_length
    have Hstid_tgt_map_length :
        stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).length := by
      simpa [List.length_map] using Hstid_cur_length
    let schedMask : emask.{g+1} «Σ» :=
      CFilter.msk_filter_out msk
        (msk_real (msk_scp SchI.scopes msk_true))
    let afterInner_s :
        Citree.{g+1} (crisE.{g+1} «Σ»)
          Any.t.{g+1} :=
      sched_inner_spawn_after (Γ := Γ) (α := α) (β := β) (τ := τ)
        schedMask arg ktr_s
    let afterInner_t :
        Citree.{g+1} (crisE.{g+1} «Σ»)
          Any.t.{g+1} :=
      sched_inner_spawn_after (Γ := Γ) (α := α) (β := β) (τ := τ)
        schedMask arg ktr_t
    have HsrcTau :
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
        some (⇓cris (Tau afterInner_s)) := by
      rw [Htid_src]
      rw [prog_s_inner_spawn (Γ := Γ) (α := α)
        (β := β) (τ := τ) (mn := mn) (msk := msk)
        (jobs := jobs) ctx_call rs_s_call WFS_call]
      simp [afterInner_s, sched_inner_spawn_after, schedMask, inner_spawn,
        unwrapU, SRed.bind, SBRed.bind, SRed.tau,
        SBRed.tau, Red.tau, interpV_tau,
        itreeS.bind_tau, itreeS.bind_bind,
        itreeS.bind_ret_l]
      rw [Red.bind]
    have HtgtTau :
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
        some (⇓cris (Tau afterInner_t)) := by
      rw [Htid_tgt]
      rw [prog_t_inner_spawn (Γ := Γ) (α := α)
        (β := β) (τ := τ) (mn := mn) (msk := msk)
        (jobs := jobs) ctx_call rs_t_call Hwf]
      simp [afterInner_t, sched_inner_spawn_after, schedMask, inner_spawn,
        unwrapU, SRed.bind, SBRed.bind, SRed.tau,
        SBRed.tau, Red.tau, interpV_tau,
        itreeS.bind_tau, itreeS.bind_bind,
        itreeS.bind_ret_l]
      rw [Red.bind]
    refine gsim_tau_src (Hi := HsrcTau) ?_
    refine gsim_tau_tgt (Hi := HtgtTau) ?_
    cases Harg :
        Any.downcast
          (T := String × SAny.t.{g}) arg with
    | none =>
        have HafterInner_s_none :
            afterInner_s =
              crisTake («Σ» := «Σ») (EventProp.{g+1} False)
                (fun h : EventProp.{g+1} False =>
                  False.elim
                    (C := Citree.{g+1}
                      (crisE.{g+1} «Σ») Any.t.{g+1})
                    h.down.down) :=
          sched_inner_spawn_after_bad_arg_eq_crisTake
            (Γ := Γ) (α := α) (β := β) (τ := τ)
            (msk := schedMask) (arg := arg) (k := ktr_s) Harg
        have Htid_s_take :
            ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 : lmodThread.{g+1} «Σ»))).set
              stid (⇓cris afterInner_s))[stid]? =
            some (⇓cris
              (crisTake («Σ» := «Σ»)
                (EventProp.{g+1} False)
                (fun h : EventProp.{g+1} False =>
                  False.elim
                    (C := Citree.{g+1}
                      (crisE.{g+1} «Σ») Any.t.{g+1})
                    h.down.down))) := by
          rw [List.getElem?_set_self Hstid_src_map_length]
          rw [HafterInner_s_none]
        refine gsim_Take_src
          (X := EventProp.{g+1} False)
          (k := fun h : EventProp.{g+1} False =>
            False.elim
              (C := Citree.{g+1}
                (crisE.{g+1} «Σ») Any.t.{g+1})
              h.down.down) (Hi := Htid_s_take) ?_
        intro h
        exact False.elim h.down.down
    | some fnarg =>
        rcases fnarg with ⟨fn_inner, arg_inner⟩
        let innerRest :
            Any.t.{g+1} →
              itree (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
          sched_inner_spawn_pend_rest («Σ» := «Σ»)
        let callCont_s :
            Any.t.{g+1} →
              Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
          fun ret =>
            x <- ⇓sb(schedMask)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β)
                (∅ : specmap.{g+1} «Σ»)
                (innerRest ret)) ;;
            ktr_s x
        let callCont_t :
            Any.t.{g+1} →
              Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
          fun ret =>
            x <- ⇓sb(schedMask)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β)
                (∅ : specmap.{g+1} «Σ»)
                (innerRest ret)) ;;
            ktr_t x
        let rejectCall :
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          crisTake («Σ» := «Σ»)
            (EventProp.{g+1} False)
            (fun h : EventProp.{g+1} False =>
              False.elim
                (C := Citree.{g+1}
                  (crisE.{g+1} «Σ») Any.t.{g+1})
                h.down.down)
        let afterCall_s :
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          if fn_inner ∈ msk then
            rejectCall
          else
            ITree.bind
              (trigger (E := callE.{g+1})
                (F := crisE.{g+1} «Σ»)
                Any.t.{g+1}
                (callE.Call fn_inner
                  (Any.upcast (T := SAny.t.{g})
                    arg_inner)))
              callCont_s
        let afterCall_t :
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          if fn_inner ∈ msk then
            rejectCall
          else
            ITree.bind
              (trigger (E := callE.{g+1})
                (F := crisE.{g+1} «Σ»)
                Any.t.{g+1}
                (callE.Call fn_inner
                  (Any.upcast (T := SAny.t.{g})
                    arg_inner)))
              callCont_t
        have Htid_s_tau2 :
            ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 : lmodThread.{g+1} «Σ»))).set
              stid (⇓cris afterInner_s))[stid]? =
            some (⇓cris (Tau afterCall_s)) := by
          simp only [List.getElem?_set_self
            Hstid_src_map_length, Option.some.injEq,
            afterInner_s, afterCall_s, callCont_s,
            innerRest, sched_inner_spawn_after, schedMask, cfunU, Harg,
            unwrapU, Any.upcast_downcast,
            SchI.inner_spawn, itreeS.bind_ret_l,
            itreeS.bind_bind]
          rw [SRed.bind]
          rw [SBRed.bind]
          rw [itreeS.bind_bind]
          unfold ccallU
          rw [SRed.bind]
          rw [SRed.call]
          rw [SBRed.bind]
          rw [SBRed.tau]
          rw [show PartialMap.get?
              (∅ : specmap.{g+1} «Σ»).1
              (fname.funid
                (fn_name
                  (fnsig fn_inner
                    (fntyp SAny.t.{g}
                      SAny.t.{g})))) = none by
            exact Iris.Std.lookup_empty]
          simp only [SModTr.HoareCall]
          unfold SModTr.triggerCall itreeS.trigger
            ITree.trigger
          rw [SBRed.vis]
          by_cases Hfnmsk : fn_inner ∈ msk
          · simp [afterCall_s, rejectCall, Hfnmsk,
              fnsig, fn_name,
              subevent_call_cris_eq,
              CFilter.msk_filter_out, msk_real,
              msk_scp, SchI.scopes, SB.msk_default,
              bool_decide_False, itreeS.bind_tau,
              itreeS.bind_bind, itreeS.bind_ret_l]
            rw [false_take_vis_bind_eq_crisTake]
          · rw [itreeS.bind_tau]
            simp [afterCall_s, Hfnmsk,
              fnsig, fn_name,
              subevent_call_cris_eq,
              CFilter.msk_filter_out, msk_real,
              msk_scp, SchI.scopes, SB.msk_default,
              msk_true, bool_decide_True,
              crisCall, crisCallCore,
              itreeS.trigger, ITree.trigger,
              itreeS.bind_vis,
              itreeS.bind_ret_l, itreeS.bind_bind,
              sched_inner_spawn_pend_rest,
              unwrapU, SRed.bind, SRed.ret,
            SBRed.bind, SBRed.ret]
            rw [itreeS.bind_tau]
            rw [itreeS.bind_vis]
            rfl
        have Htid_t_tau2 :
            ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.2 : lmodThread.{g+1} «Σ»))).set
              stid (⇓cris afterInner_t))[stid]? =
            some (⇓cris (Tau afterCall_t)) := by
          simp only [List.getElem?_set_self
            Hstid_tgt_map_length, Option.some.injEq,
            afterInner_t, afterCall_t, callCont_t,
            innerRest, sched_inner_spawn_after, schedMask, cfunU, Harg,
            unwrapU, Any.upcast_downcast,
            SchI.inner_spawn, itreeS.bind_ret_l,
            itreeS.bind_bind]
          rw [SRed.bind]
          rw [SBRed.bind]
          rw [itreeS.bind_bind]
          unfold ccallU
          rw [SRed.bind]
          rw [SRed.call]
          rw [SBRed.bind]
          rw [SBRed.tau]
          rw [show PartialMap.get?
              (∅ : specmap.{g+1} «Σ»).1
              (fname.funid
                (fn_name
                  (fnsig fn_inner
                    (fntyp SAny.t.{g}
                      SAny.t.{g})))) = none by
            exact Iris.Std.lookup_empty]
          simp only [SModTr.HoareCall]
          unfold SModTr.triggerCall itreeS.trigger
            ITree.trigger
          rw [SBRed.vis]
          by_cases Hfnmsk : fn_inner ∈ msk
          · simp [afterCall_t, rejectCall, Hfnmsk,
              fnsig, fn_name,
              subevent_call_cris_eq,
              CFilter.msk_filter_out, msk_real,
              msk_scp, SchI.scopes, SB.msk_default,
              bool_decide_False, itreeS.bind_tau,
              itreeS.bind_bind, itreeS.bind_ret_l]
            rw [false_take_vis_bind_eq_crisTake]
          · rw [itreeS.bind_tau]
            simp [afterCall_t, Hfnmsk,
              fnsig, fn_name,
              subevent_call_cris_eq,
              CFilter.msk_filter_out, msk_real,
              msk_scp, SchI.scopes, SB.msk_default,
              msk_true, bool_decide_True,
              crisCall, crisCallCore,
              itreeS.trigger, ITree.trigger,
              itreeS.bind_vis,
              itreeS.bind_ret_l, itreeS.bind_bind,
              sched_inner_spawn_pend_rest,
              unwrapU, SRed.bind, SRed.ret,
            SBRed.bind, SBRed.ret]
            rw [itreeS.bind_tau]
            rw [itreeS.bind_vis]
            rfl
        refine gsim_tau_src (Hi := Htid_s_tau2) ?_
        refine gsim_tau_tgt (Hi := Htid_t_tau2) ?_
        repeat rw [List.set_set]
        by_cases Hfnmsk_call : fn_inner ∈ msk
        · have Htid_s_take :
              ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.1 :
                  lmodThread.{g+1} «Σ»))).set stid
                (⇓cris afterCall_s))[stid]? =
              some (⇓cris
                (crisTake («Σ» := «Σ»)
                  (EventProp.{g+1} False)
                  (fun h : EventProp.{g+1} False =>
                    False.elim
                      (C := Citree.{g+1}
                        (crisE.{g+1} «Σ»)
                        Any.t.{g+1})
                      h.down.down))) := by
            simp [List.getElem?_set_self
              Hstid_src_map_length, afterCall_s,
              rejectCall, Hfnmsk_call]
          refine gsim_Take_src
            (X := EventProp.{g+1} False)
            (k := fun h : EventProp.{g+1} False =>
              False.elim
                (C := Citree.{g+1}
                  (crisE.{g+1} «Σ») Any.t.{g+1})
                h.down.down)
            (Hi := Htid_s_take) ?_
          intro h
          exact False.elim h.down.down
        · have Hrel_tau_next :
              ∀ ret : Any.t.{g+1},
                help_rel (Γ := Γ) (α := α)
                  (β := β) (τ := τ) (mn := mn)
                  (msk := msk) jobs
                  (⇓cris (Tau (callCont_s ret)))
                  (⇓cris (Tau (callCont_t ret)))
                  none := by
            intro ret
            refine help_rel.help_rel_inner_spawn
              (Γ := Γ) (α := α) (β := β)
              (τ := τ) (mn := mn) (msk := msk)
              (jobs := jobs)
              (itr_s := ⇓cris
                (Tau (callCont_s ret)))
              (itr_t := ⇓cris
                (Tau (callCont_t ret)))
              (arg := ret) (ktr_s := ktr_s)
              (ktr_t := ktr_t) ?_ ?_ Hkont
            · simpa [callCont_t, innerRest, schedMask]
                using inner_spawn_pend_eq_tau_sched_rest
                  (Γ := Γ) (α := α) (β := β) (τ := τ)
                  (msk := msk) ret ktr_t
            · simpa [callCont_s, innerRest, schedMask]
                using inner_spawn_pend_eq_tau_sched_rest
                  (Γ := Γ) (α := α) (β := β) (τ := τ)
                  (msk := msk) ret ktr_s
          have HafterCall_s :
              afterCall_s =
                ITree.bind
                  (trigger (E := callE.{g+1})
                    (F := crisE.{g+1} «Σ»)
                    Any.t.{g+1}
                    (callE.Call fn_inner
                      (Any.upcast
                        (T := SAny.t.{g})
                        arg_inner)))
                  callCont_s := by
            simp [afterCall_s, Hfnmsk_call]
          have HafterCall_t :
              afterCall_t =
                ITree.bind
                  (trigger (E := callE.{g+1})
                    (F := crisE.{g+1} «Σ»)
                    Any.t.{g+1}
                    (callE.Call fn_inner
                      (Any.upcast
                        (T := SAny.t.{g})
                        arg_inner)))
                  callCont_t := by
            simp [afterCall_t, Hfnmsk_call]
          rw [HafterCall_s, HafterCall_t]
          simpa [crisCall, crisCallCore]
            using Hcontinue_call fn_inner
              (Any.upcast (T := SAny.t.{g})
                arg_inner)
              callCont_s callCont_t Hrel_tau_next rfl
  · injection Hspawn with Hspawn'
    cases Hspawn'
    have Hstid_src_map_length :
        stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).length := by
      simpa [List.length_map] using Hstid_cur_length
    have Hstid_tgt_map_length :
        stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).length := by
      simpa [List.length_map] using Hstid_cur_length
    let schedMask : emask.{g+1} «Σ» :=
      CFilter.msk_filter_out msk
        (msk_real (msk_scp SchI.scopes msk_true))
    let afterSpawn_s :
        Citree.{g+1} (crisE.{g+1} «Σ»)
          Any.t.{g+1} :=
      x <- ⇓sb(schedMask)
        (SModTr.trans (Γ := Γ) (α := α)
          (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (cfunU (E := crisE.{g+1} «Σ»)
            (fn_type SchHdr.spawn.{g})
            (SchI.spawn («Σ» := «Σ»)) arg)) ;;
      ktr_s x
    let afterSpawn_t :
        Citree.{g+1} (crisE.{g+1} «Σ»)
          Any.t.{g+1} :=
      x <- ⇓sb(schedMask)
        (SModTr.trans (Γ := Γ) (α := α)
          (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (cfunU (E := crisE.{g+1} «Σ»)
            (fn_type SchHdr.spawn.{g})
            (SchI.spawn («Σ» := «Σ»)) arg)) ;;
      ktr_t x
    have HsrcTau :
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
        some (⇓cris (Tau afterSpawn_s)) := by
      rw [Htid_src]
      rw [prog_s_spawn (Γ := Γ) (α := α)
        (β := β) (τ := τ) (mn := mn)
        (msk := msk) (jobs := jobs)
        ctx_call rs_s_call WFS_call]
      simp [afterSpawn_s, spawn, schedMask, unwrapU,
        SRed.bind, SBRed.bind, SRed.tau,
        SBRed.tau, Red.tau, interpV_tau,
        itreeS.bind_tau, itreeS.bind_bind,
        itreeS.bind_ret_l]
      rw [Red.bind]
    have HtgtTau :
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
        some (⇓cris (Tau afterSpawn_t)) := by
      rw [Htid_tgt]
      rw [prog_t_spawn (Γ := Γ) (α := α)
        (β := β) (τ := τ) (mn := mn)
        (msk := msk) (jobs := jobs)
        ctx_call rs_t_call Hwf]
      simp [afterSpawn_t, spawn, schedMask, unwrapU,
        SRed.bind, SBRed.bind, SRed.tau,
        SBRed.tau, Red.tau, interpV_tau,
        itreeS.bind_tau, itreeS.bind_bind,
        itreeS.bind_ret_l]
      rw [Red.bind]
    refine gsim_tau_src (Hi := HsrcTau) ?_
    refine gsim_tau_tgt (Hi := HtgtTau) ?_
    cases Harg :
        Any.downcast (T := String × SAny.t.{g}) arg with
    | none =>
        have HafterSpawn_s_none :
            afterSpawn_s =
              crisTake («Σ» := «Σ») (EventProp.{g+1} False)
                (fun h : EventProp.{g+1} False =>
                  False.elim
                    (C := Citree.{g+1}
                      (crisE.{g+1} «Σ») Any.t.{g+1})
                    h.down.down) :=
          sandbox_spawn_bad_arg_eq_crisTake
            (Γ := Γ) (α := α) (β := β) (τ := τ)
            (msk := schedMask) (arg := arg) (k := ktr_s) Harg
        have Htid_s_take :
            ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 : lmodThread.{g+1} «Σ»))).set
              stid (⇓cris afterSpawn_s))[stid]? =
            some (⇓cris
              (crisTake («Σ» := «Σ»)
                (EventProp.{g+1} False)
                (fun h : EventProp.{g+1} False =>
                  False.elim
                    (C := Citree.{g+1}
                      (crisE.{g+1} «Σ») Any.t.{g+1})
                    h.down.down))) := by
          rw [List.getElem?_set_self Hstid_src_map_length]
          rw [HafterSpawn_s_none]
        refine gsim_Take_src
          (X := EventProp.{g+1} False)
          (k := fun h : EventProp.{g+1} False =>
            False.elim
              (C := Citree.{g+1}
                (crisE.{g+1} «Σ») Any.t.{g+1})
              h.down.down) (Hi := Htid_s_take) ?_
        intro h
        exact False.elim h.down.down
    | some fnarg =>
        rcases fnarg with ⟨fn_inner, arg_inner⟩
        let spawnArgs : Any.t.{g+1} :=
          Any.upcast (T := String × SAny.t.{g})
            (fn_inner, arg_inner)
        let afterThs_s : Any.t.{g+1} →
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          fun v =>
            x <- ⇓sb(schedMask)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (ths0 <- unwrapU
                  (E := crisE.{g+1} «Σ»)
                  (X := thpool.{g})
                  (Any.downcast (T := thpool.{g}) v) ;;
                newStid <- trigger (E := callE.{g+1})
                  (F := crisE.{g+1} «Σ»)
                  EventNat.{g+1}
                  (callE.Spawn (fn_name SchHdr._spawn.{g})
                    spawnArgs) ;;
                cput (E := crisE.{g+1} «Σ»)
                  SchI.v_ths
                  (ths0 ++ [(newStid.down, none)]) ;;;
                Ret (E := crisE.{g+1} «Σ»)
                  (R := Any.t.{g+1})
                  (Any.upcast (T := SchNat.{g})
                    (ULift.up ths0.length)))) ;;
            ktr_s x
        refine gsim_SGet_src (key := SchI.v_ths)
          (k := afterThs_s)
          (prog_s := prog_s (Γ := Γ) (α := α)
            (β := β) (τ := τ) mn msk jobs ctx rs_s)
          (tid_s := stid)
          (st_s := yieldSrcState ths mtid st_ctx)
          (rs_s := rs) (Hin := by
            simp [List.getElem?_set_self
              Hstid_src_map_length, afterSpawn_s,
              afterThs_s, schedMask, spawnArgs, cfunU, Harg,
              SchI.spawn, cgetU, unwrapU,
              Any.upcast_downcast, SRed.ret,
              SBRed.ret, itreeS.bind_ret_l,
              itreeS.bind_bind]
            rw [SRed.bind]
            rw [SRed.pg]
            rw [SBRed.bind]
            unfold itreeS.trigger ITree.trigger
            rw [SBRed.vis]
            simp [CFilter.msk_filter_out, msk_real,
              msk_scp, SB.msk_default,
              subevent_pg_cris_eq, SchI.scopes,
              SchI.v_ths, sf, bool_decide_True,
              crisSGet, unwrapU, itreeS.trigger,
              ITree.trigger, SBRed.ret,
              itreeS.bind_bind])
          Hst_src ?_
        rw [List.set_set]
        have Hths_s :
            stateGetDefault (yieldSrcState ths mtid st_ctx)
                SchI.v_ths =
              Any.upcast (T := thpool.{g}) ths :=
          yieldSrcState_get_v_ths ths mtid st_ctx
            Hst_src
        rw [Hths_s]
        have Hdown_ths :
            Any.downcast (T := thpool.{g})
              (Any.upcast (T := thpool.{g}) ths) =
                some ths := by
          exact Any.upcast_downcast ths
        let afterThs_t : Any.t.{g+1} →
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          fun v =>
            x <- ⇓sb(schedMask)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (ths0 <- unwrapU
                  (E := crisE.{g+1} «Σ»)
                  (X := thpool.{g})
                  (Any.downcast (T := thpool.{g}) v) ;;
                newStid <- trigger (E := callE.{g+1})
                  (F := crisE.{g+1} «Σ»)
                  EventNat.{g+1}
                  (callE.Spawn (fn_name SchHdr._spawn.{g})
                    spawnArgs) ;;
                cput (E := crisE.{g+1} «Σ»)
                  SchI.v_ths
                  (ths0 ++ [(newStid.down, none)]) ;;;
                Ret (E := crisE.{g+1} «Σ»)
                  (R := Any.t.{g+1})
                  (Any.upcast (T := SchNat.{g})
                    (ULift.up ths0.length)))) ;;
            ktr_t x
        refine gsim_SGet_tgt (key := SchI.v_ths)
          (k := afterThs_t)
          (prog_t := prog_t (Γ := Γ) (α := α)
            (β := β) (τ := τ) mn msk jobs ctx rs_t)
          (tid_t := stid)
          (st_t := yieldTgtState ths mtid st_ctx)
          (rs_t := rt) (Hin := by
            simp [List.getElem?_set_self
              Hstid_tgt_map_length, afterSpawn_t,
              afterThs_t, schedMask, spawnArgs, cfunU, Harg,
              SchI.spawn, cgetU, unwrapU,
              Any.upcast_downcast, SRed.ret,
              SBRed.ret, itreeS.bind_ret_l,
              itreeS.bind_bind]
            rw [SRed.bind]
            rw [SRed.pg]
            rw [SBRed.bind]
            unfold itreeS.trigger ITree.trigger
            rw [SBRed.vis]
            simp [CFilter.msk_filter_out, msk_real,
              msk_scp, SB.msk_default,
              subevent_pg_cris_eq, SchI.scopes,
              SchI.v_ths, sf, bool_decide_True,
              crisSGet, unwrapU, itreeS.trigger,
              ITree.trigger, SBRed.ret,
              itreeS.bind_bind])
          Hst_tgt ?_
        rw [List.set_set]
        have Hths_t :
            stateGetDefault
                (yieldTgtState ths mtid st_ctx)
                SchI.v_ths =
              Any.upcast (T := thpool.{g}) ths :=
          yieldTgtState_get_v_ths ths mtid st_ctx Hst_tgt
        rw [Hths_t]
        let nextSpawn_s : Nat →
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          fun newStid =>
            x <- ⇓sb(schedMask)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (cput (E := crisE.{g+1} «Σ»)
                  SchI.v_ths
                  (ths ++ [(newStid, none)]) ;;;
                Ret (E := crisE.{g+1} «Σ»)
                  (R := Any.t.{g+1})
                  (Any.upcast (T := SchNat.{g})
                    (ULift.up ths.length)))) ;;
            ktr_s x
        let nextSpawn_t : Nat →
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          fun newStid =>
            x <- ⇓sb(schedMask)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (cput (E := crisE.{g+1} «Σ»)
                  SchI.v_ths
                  (ths ++ [(newStid, none)]) ;;;
                Ret (E := crisE.{g+1} «Σ»)
                  (R := Any.t.{g+1})
                  (Any.upcast (T := SchNat.{g})
                    (ULift.up ths.length)))) ;;
            ktr_t x
        let rejectSpawn :
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          crisTake («Σ» := «Σ»)
            (EventProp.{g+1} False)
            (fun h : EventProp.{g+1} False =>
              False.elim
                (C := Citree.{g+1}
                  (crisE.{g+1} «Σ»)
                  Any.t.{g+1})
                h.down.down)
        let afterCall_s :
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          if fn_name SchHdr._spawn.{g} ∈ msk then
            rejectSpawn
          else
            crisSpawn (fn_name SchHdr._spawn.{g})
              spawnArgs nextSpawn_s
        let afterCall_t :
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          if fn_name SchHdr._spawn.{g} ∈ msk then
            rejectSpawn
          else
            crisSpawn (fn_name SchHdr._spawn.{g})
              spawnArgs nextSpawn_t
        have Htid_s_tau2 :
            ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 : lmodThread.{g+1} «Σ»))).set
              stid (⇓cris (afterThs_s
                (Any.upcast (T := thpool.{g}) ths))))[stid]? =
            some (⇓cris (Tau afterCall_s)) := by
          simp only [List.getElem?_set_self
            Hstid_src_map_length, Option.some.injEq]
          simp [afterThs_s, afterCall_s, nextSpawn_s,
            rejectSpawn, schedMask, Hdown_ths,
            spawnArgs, unwrapU, Any.upcast_downcast,
            SRed.ret, SBRed.ret, itreeS.bind_bind,
            itreeS.bind_ret_l]
          rw [SRed.bind]
          rw [SRed.spawn]
          simp only [itreeS.bind_tau]
          rw [SBRed.tau]
          simp only [itreeS.bind_tau]
          rw [SBRed.bind]
          simp only [SModTr.HoareSpawn]
          unfold SModTr.triggerSpawn itreeS.trigger
            ITree.trigger
          rw [ite_eq_right (by
            simp : ¬ (∅ : specmap.{g+1} «Σ»).2 = true)]
          rw [SBRed.vis]
          by_cases Hspawnmsk :
              fn_name SchHdr._spawn.{g} ∈ msk
          · simp [Hspawnmsk, afterCall_s,
              rejectSpawn, schedMask,
              CFilter.msk_filter_out, msk_real,
              msk_scp, SchI.scopes, SB.msk_default,
              subevent_call_cris_eq, msk_true,
              bool_decide_False, itreeS.bind_bind,
              itreeS.bind_ret_l]
            rw [false_take_vis_bind_eq_crisTake]
          · simp [Hspawnmsk, afterCall_s,
              nextSpawn_s, schedMask,
              CFilter.msk_filter_out, msk_real,
              msk_scp, SchI.scopes, SB.msk_default,
              subevent_call_cris_eq, msk_true,
              bool_decide_True, crisSpawn, crisCallCore,
              itreeS.trigger, ITree.trigger,
              itreeS.bind_vis, itreeS.bind_ret_l,
              itreeS.bind_bind, SBRed.ret]
        have Htid_t_tau2 :
            ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.2 : lmodThread.{g+1} «Σ»))).set
              stid (⇓cris (afterThs_t
                (Any.upcast (T := thpool.{g}) ths))))[stid]? =
            some (⇓cris (Tau afterCall_t)) := by
          simp only [List.getElem?_set_self
            Hstid_tgt_map_length, Option.some.injEq]
          simp [afterThs_t, afterCall_t, nextSpawn_t,
            rejectSpawn, schedMask, Hdown_ths,
            spawnArgs, unwrapU, Any.upcast_downcast,
            SRed.ret, SBRed.ret, itreeS.bind_bind,
            itreeS.bind_ret_l]
          rw [SRed.bind]
          rw [SRed.spawn]
          simp only [itreeS.bind_tau]
          rw [SBRed.tau]
          simp only [itreeS.bind_tau]
          rw [SBRed.bind]
          simp only [SModTr.HoareSpawn]
          unfold SModTr.triggerSpawn itreeS.trigger
            ITree.trigger
          rw [ite_eq_right (by
            simp : ¬ (∅ : specmap.{g+1} «Σ»).2 = true)]
          rw [SBRed.vis]
          by_cases Hspawnmsk :
              fn_name SchHdr._spawn.{g} ∈ msk
          · simp [Hspawnmsk, afterCall_t,
              rejectSpawn, schedMask,
              CFilter.msk_filter_out, msk_real,
              msk_scp, SchI.scopes, SB.msk_default,
              subevent_call_cris_eq, msk_true,
              bool_decide_False, itreeS.bind_bind,
              itreeS.bind_ret_l]
            rw [false_take_vis_bind_eq_crisTake]
          · simp [Hspawnmsk, afterCall_t,
              nextSpawn_t, schedMask,
              CFilter.msk_filter_out, msk_real,
              msk_scp, SchI.scopes, SB.msk_default,
              subevent_call_cris_eq, msk_true,
              bool_decide_True, crisSpawn, crisCallCore,
              itreeS.trigger, ITree.trigger,
              itreeS.bind_vis, itreeS.bind_ret_l,
              itreeS.bind_bind, SBRed.ret]
        refine gsim_tau_src (Hi := Htid_s_tau2) ?_
        refine gsim_tau_tgt (Hi := Htid_t_tau2) ?_
        repeat rw [List.set_set]
        by_cases Hspawnmsk_call :
            fn_name SchHdr._spawn.{g} ∈ msk
        · have Htid_s_take :
              ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.1 :
                  lmodThread.{g+1} «Σ»))).set stid
                (⇓cris afterCall_s))[stid]? =
              some (⇓cris
                (crisTake («Σ» := «Σ»)
                  (EventProp.{g+1} False)
                  (fun h : EventProp.{g+1} False =>
                    False.elim
                      (C := Citree.{g+1}
                        (crisE.{g+1} «Σ»)
                        Any.t.{g+1})
                      h.down.down))) := by
            simp [List.getElem?_set_self
              Hstid_src_map_length, afterCall_s,
              rejectSpawn, Hspawnmsk_call]
          refine gsim_Take_src
            (X := EventProp.{g+1} False)
            (k := fun h : EventProp.{g+1} False =>
              False.elim
                (C := Citree.{g+1}
                  (crisE.{g+1} «Σ») Any.t.{g+1})
                h.down.down)
            (Hi := Htid_s_take) ?_
          intro h
          exact False.elim h.down.down
        · let srcTp : List (lmodThread.{g+1} «Σ») :=
            (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 : lmodThread.{g+1} «Σ»))).set
              stid (⇓cris afterCall_s)
          let tgtTp : List (lmodThread.{g+1} «Σ») :=
            (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.2 : lmodThread.{g+1} «Σ»))).set
              stid (⇓cris afterCall_t)
          have Hstid_srcTp_length : stid < srcTp.length := by
            simpa [srcTp] using Hstid_src_map_length
          have Hstid_tgtTp_length : stid < tgtTp.length := by
            simpa [tgtTp] using Hstid_tgt_map_length
          have Htid_s_spawn :
              srcTp[stid]? =
                some (⇓cris
                  (crisSpawn (fn_name SchHdr._spawn.{g})
                    spawnArgs nextSpawn_s)) := by
            simp [srcTp, List.getElem?_set_self
              Hstid_src_map_length, afterCall_s,
              Hspawnmsk_call]
          have Htid_t_spawn :
              tgtTp[stid]? =
                some (⇓cris
                  (crisSpawn (fn_name SchHdr._spawn.{g})
                    spawnArgs nextSpawn_t)) := by
            simp [tgtTp, List.getElem?_set_self
              Hstid_tgt_map_length, afterCall_t,
              Hspawnmsk_call]
          have Hprog_s_inner :
              prog_s (Γ := Γ) (α := α) (β := β)
                (τ := τ) mn msk jobs ctx rs_s
                (fn_name SchHdr._spawn.{g}) =
              some (inner_spawn (Γ := Γ) (α := α)
                (β := β) (τ := τ) msk) :=
            prog_s_inner_spawn (Γ := Γ) (α := α)
              (β := β) (τ := τ) (mn := mn) (msk := msk)
              (jobs := jobs) ctx rs_s WFS
          have Hprog_t_inner :
              prog_t (Γ := Γ) (α := α) (β := β)
                (τ := τ) mn msk jobs ctx rs_t
                (fn_name SchHdr._spawn.{g}) =
              some (inner_spawn (Γ := Γ) (α := α)
                (β := β) (τ := τ) msk) :=
            prog_t_inner_spawn (Γ := Γ) (α := α)
              (β := β) (τ := τ) (mn := mn) (msk := msk)
              (jobs := jobs) ctx rs_t WF
          let child_s : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
              Any.t.{g+1} :=
            inner_spawn (Γ := Γ) (α := α) (β := β)
              (τ := τ) msk spawnArgs
          let child_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
              Any.t.{g+1} :=
            inner_spawn (Γ := Γ) (α := α) (β := β)
              (τ := τ) msk spawnArgs
          have Hret_rel :
              ∀ ret : Any.t.{g+1},
                help_rel (Γ := Γ) (α := α) (β := β)
                  (τ := τ) (mn := mn) (msk := msk) jobs
                  (⇓cris (Ret (E := crisE.{g+1} «Σ») ret))
                  (⇓cris (Ret (E := crisE.{g+1} «Σ») ret))
                  none := by
            intro ret
            simpa [Red.ret] using
              (help_rel.help_rel_ret (Γ := Γ) (α := α)
                (β := β) (τ := τ) (mn := mn)
                (msk := msk) (jobs := jobs) ret)
          have Hchild_rel :
              help_rel (Γ := Γ) (α := α) (β := β)
                (τ := τ) (mn := mn) (msk := msk) jobs
                child_s child_t none := by
            refine help_rel.help_rel_call
              (Γ := Γ) (α := α) (β := β)
              (τ := τ) (mn := mn) (msk := msk)
              (jobs := jobs) (ctx := ctx) (rs_s := rs_s) (rs_t := rs_t)
              (fn := fn_name SchHdr._spawn.{g})
              (arg := spawnArgs)
              (itr_s := child_s) (itr_t := child_t)
              (ktr_s := fun ret =>
                Ret (E := crisE.{g+1} «Σ») ret)
              (ktr_t := fun ret =>
                Ret (E := crisE.{g+1} «Σ») ret)
              ?_ WF ?_ ?_ Hret_rel
            · right
              exact (dom_sch (Γ := Γ) (α := α)
                (β := β) (τ := τ)
                (fname.funid (fn_name SchHdr._spawn.{g}))).mpr
                (Or.inl rfl)
            · simpa [child_s, Hprog_s_inner, unwrapU,
                itreeS.bind_ret_l, Red.ret] using
                (itreeS.bind_ret_r child_s).symm
            · simpa [child_t, Hprog_t_inner, unwrapU,
                itreeS.bind_ret_l, Red.ret] using
                (itreeS.bind_ret_r child_t).symm
          refine gsim_Spawn_src (Hi := Htid_s_spawn) ?_
          rw [helping_spawnThreadCont_some
            (prog := prog_s (Γ := Γ) (α := α)
              (β := β) (τ := τ) mn msk jobs ctx rs_s)
            (tid := stid) (tp := srcTp)
            (st := (yieldSrcState ths mtid st_ctx, rs))
            (fn := fn_name SchHdr._spawn.{g})
            (args := spawnArgs) (k := nextSpawn_s)
            (bd := inner_spawn (Γ := Γ) (α := α)
              (β := β) (τ := τ) msk) Hprog_s_inner]
          refine gsim_Spawn_tgt (Hi := Htid_t_spawn) ?_
          rw [helping_spawnThreadCont_some
            (prog := prog_t (Γ := Γ) (α := α)
              (β := β) (τ := τ) mn msk jobs ctx rs_t)
            (tid := stid) (tp := tgtTp)
            (st := (yieldTgtState ths mtid st_ctx,
              rt))
            (fn := fn_name SchHdr._spawn.{g})
            (args := spawnArgs) (k := nextSpawn_t)
            (bd := inner_spawn (Γ := Γ) (α := α)
              (β := β) (τ := τ) msk) Hprog_t_inner]
          let ths' : thpool.{g} := ths ++ [(tl.length, none)]
          let afterPut_s : Unit →
              Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
            fun _ =>
              x <- ⇓sb(schedMask)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (Ret (E := crisE.{g+1} «Σ»)
                    (R := Any.t.{g+1})
                    (Any.upcast (T := SchNat.{g})
                      (ULift.up ths.length)))) ;;
              ktr_s x
          let afterPut_t : Unit →
              Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
            fun _ =>
              x <- ⇓sb(schedMask)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (Ret (E := crisE.{g+1} «Σ»)
                    (R := Any.t.{g+1})
                    (Any.upcast (T := SchNat.{g})
                      (ULift.up ths.length)))) ;;
              ktr_t x
          have Htid_s_put :
              ((srcTp.set stid
                (⇓cris (nextSpawn_s srcTp.length))) ++
                [child_s])[stid]? =
              some (⇓cris
                (crisSPut SchI.v_ths
                  (Any.upcast (T := thpool.{g}) ths')
                  afterPut_s)) := by
            refine Iris.Std.List.lookup_app_l_Some ?_
            simp only [List.getElem?_set_self
              Hstid_srcTp_length, Option.some.injEq]
            simp only [nextSpawn_s, afterPut_s, ths',
              schedMask, srcTp, cput, crisSPut,
              itreeS.trigger, ITree.trigger,
              itreeS.bind_bind, itreeS.bind_ret_l]
            simp [List.length_map, SRed.ret, SBRed.ret,
              itreeS.bind_ret_l, itreeS.bind_bind]
            rw [SRed.bind]
            rw [SRed.vis_pgE]
            simp [SRed.ret, SBRed.bind, SBRed.vis,
              CFilter.msk_filter_out, msk_real, msk_scp,
              SB.msk_default, subevent_pg_cris_eq,
              SchI.scopes, SchI.v_ths, sf,
              bool_decide_True, SBRed.ret,
              itreeS.bind_bind, itreeS.bind_ret_l]
          refine gsim_SPut_src (key := SchI.v_ths)
            (val := Any.upcast (T := thpool.{g}) ths')
            (k := afterPut_s)
            (prog_s := prog_s (Γ := Γ) (α := α)
              (β := β) (τ := τ) mn msk jobs ctx rs_s)
            (tid_s := stid)
            (st_s := yieldSrcState ths mtid st_ctx)
            (rs_s := rs) (Hin := Htid_s_put)
            Hst_src ?_
          have Htid_t_put :
              ((tgtTp.set stid
                (⇓cris (nextSpawn_t tgtTp.length))) ++
                [child_t])[stid]? =
              some (⇓cris
                (crisSPut SchI.v_ths
                  (Any.upcast (T := thpool.{g}) ths')
                  afterPut_t)) := by
            refine Iris.Std.List.lookup_app_l_Some ?_
            simp only [List.getElem?_set_self
              Hstid_tgtTp_length, Option.some.injEq]
            simp only [nextSpawn_t, afterPut_t, ths',
              schedMask, tgtTp, cput, crisSPut,
              itreeS.trigger, ITree.trigger,
              itreeS.bind_bind, itreeS.bind_ret_l]
            simp [List.length_map, SRed.ret, SBRed.ret,
              itreeS.bind_ret_l, itreeS.bind_bind]
            rw [SRed.bind]
            rw [SRed.vis_pgE]
            simp [SRed.ret, SBRed.bind, SBRed.vis,
              CFilter.msk_filter_out, msk_real, msk_scp,
              SB.msk_default, subevent_pg_cris_eq,
              SchI.scopes, SchI.v_ths, sf,
              bool_decide_True, SBRed.ret,
              itreeS.bind_bind, itreeS.bind_ret_l]
          refine gsim_SPut_tgt (key := SchI.v_ths)
            (val := Any.upcast (T := thpool.{g}) ths')
            (k := afterPut_t)
            (prog_t := prog_t (Γ := Γ) (α := α)
              (β := β) (τ := τ) mn msk jobs ctx rs_t)
            (tid_t := stid)
            (st_t := yieldTgtState ths mtid st_ctx)
            (rs_t := rt) (Hin := Htid_t_put)
            Hst_tgt ?_
          have Hsrc_set_append :
              ((srcTp.set stid
                (⇓cris (nextSpawn_s srcTp.length)) ++
                [child_s]).set stid
                (⇓cris (afterPut_s ()))) =
              ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.1 : lmodThread.{g+1} «Σ»))).set
                stid (⇓cris (afterPut_s ()))) ++
                [child_s] := by
              rw [helping_list_set_append_left
                (srcTp.set stid
                  (⇓cris (nextSpawn_s srcTp.length)))
                (by simpa [srcTp] using Hstid_src_map_length)]
              rw [List.set_set]
              simp [srcTp]
          have Htgt_set_append :
              ((tgtTp.set stid
                (⇓cris (nextSpawn_t tgtTp.length)) ++
                [child_t]).set stid
                (⇓cris (afterPut_t ()))) =
              ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.2 : lmodThread.{g+1} «Σ»))).set
                stid (⇓cris (afterPut_t ()))) ++
                [child_t] := by
              rw [helping_list_set_append_left
                (tgtTp.set stid
                  (⇓cris (nextSpawn_t tgtTp.length)))
                (by simpa [tgtTp] using Hstid_tgt_map_length)]
              rw [List.set_set]
              simp [tgtTp]
          rw [Hsrc_set_append, Htgt_set_append]
          have Hst_src' :
              FinMap.map_Forall
                (fun _ (v : Option Any.t.{g+1}) =>
                  v.isSome = true)
                (yieldSrcState ths' mtid st_ctx) := by
            rw [← yieldSrcState_insert_v_ths ths ths'
              mtid st_ctx Hst_src]
            exact map_Forall_insert_some_state
              (yieldSrcState ths mtid st_ctx)
              SchI.v_ths
              (Any.upcast (T := thpool.{g}) ths')
              Hst_src
          have Hst_tgt' :
              FinMap.map_Forall
                (fun _ (v : Option Any.t.{g+1}) =>
                  v.isSome = true)
                (yieldTgtState ths' mtid
                  st_ctx) := by
            rw [← yieldTgtState_insert_v_ths
              ths ths' mtid st_ctx Hst_tgt]
            exact map_Forall_insert_some_state
              (yieldTgtState ths mtid
                st_ctx)
              SchI.v_ths
              (Any.upcast (T := thpool.{g}) ths')
              Hst_tgt
          rw [yieldSrcState_insert_v_ths ths ths'
            mtid st_ctx Hst_src]
          have Hparent_rel :
              help_rel (Γ := Γ) (α := α) (β := β)
                (τ := τ) (mn := mn) (msk := msk) jobs
                (⇓cris (afterPut_s ()))
                (⇓cris (afterPut_t ())) none := by
            simpa [afterPut_s, afterPut_t, schedMask,
              SRed.ret, SBRed.ret, itreeS.bind_ret_l,
              itreeS.bind_bind] using
              Hkont (Any.upcast (T := SchNat.{g})
                (ULift.up ths.length))
          have Hextra_new :
              ∀ (i : Nat)
                  (old_s old_t :
                    Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                      Any.t.{g+1})
                  (old_tag : HelpThreadTag.{g}),
                i ≠ stid →
                tl[i]? =
                  some ((old_s, old_t), old_tag) →
                match old_tag with
                | some (Sum.inl
                    (_, help_state.Pend _ _, _)) =>
                    ∃ (mtid_i : Nat)
                      (ro_i : Option SAny.t.{g}),
                      ths'[mtid_i]? = some (i, ro_i)
                | some (Sum.inl
                    (_, help_state.InProgress, _)) =>
                    ∃ (mtid_i : Nat)
                      (ro_i : Option SAny.t.{g}),
                      ths'[mtid_i]? = some (i, ro_i)
                | _ => True := by
            intro i old_s old_t old_tag Hine Hget
            have Hold := Hlookup i old_s old_t old_tag Hget
            cases old_tag with
            | none => trivial
            | some tag =>
                cases tag with
                | inr helper =>
                    trivial
                | inl triple =>
                    rcases triple with ⟨rid, hst, harg⟩
                    cases hst with
                    | Done ret =>
                        trivial
                    | Pend N arg0 =>
                        rcases Hold.2 with
                          ⟨mtid_i, ro_i, Hmtid_i⟩
                        exact ⟨mtid_i, ro_i,
                          Iris.Std.List.lookup_app_l_Some
                            Hmtid_i⟩
                    | InProgress =>
                        rcases Hold.2 with
                          ⟨mtid_i, ro_i, Hmtid_i⟩
                        exact ⟨mtid_i, ro_i,
                          Iris.Std.List.lookup_app_l_Some
                            Hmtid_i⟩
          simpa [child_s, child_t, ths', List.length_map,
            srcTp, tgtTp] using
            Hcontinue_spawn_ths rt rs Hres ths' Hst_src'
              Hst_tgt' (⇓cris (afterPut_s ()))
              (⇓cris (afterPut_t ())) child_s child_t
              Hparent_rel Hchild_rel Hextra_new
  · injection Hyield with Hyield'
    cases Hyield'
    have Hstid_src_map_length :
        stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).length := by
      simpa [List.length_map] using Hstid_cur_length
    have Hstid_tgt_map_length :
        stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).length := by
      simpa [List.length_map] using Hstid_cur_length
    let schedMask : emask.{g+1} «Σ» :=
      CFilter.msk_filter_out msk
        (msk_real (msk_scp SchI.scopes msk_true))
    let afterYield_s :
        Citree.{g+1} (crisE.{g+1} «Σ»)
          Any.t.{g+1} :=
      x <- ⇓sb(schedMask)
        (SModTr.trans (Γ := Γ) (α := α)
          (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (cfunU (E := crisE.{g+1} «Σ»)
            (fn_type SchHdr.yield.{g})
            (SchI.yield (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β)) arg)) ;;
      ktr_s x
    let afterYield_t :
        Citree.{g+1} (crisE.{g+1} «Σ»)
          Any.t.{g+1} :=
      x <- ⇓sb(schedMask)
        (SModTr.trans (Γ := Γ) (α := α)
          (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (cfunU (E := crisE.{g+1} «Σ»)
            (fn_type SchHdr.yield.{g})
            (SchI.yield (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β)) arg)) ;;
      ktr_t x
    have HsrcTau :
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
        some (⇓cris (Tau afterYield_s)) := by
      rw [Htid_src]
      rw [prog_s_yield (Γ := Γ) (α := α)
        (β := β) (τ := τ) (mn := mn)
        (msk := msk) (jobs := jobs)
        ctx_call rs_s_call WFS_call]
      simp [afterYield_s, yield, schedMask, unwrapU,
        SRed.bind, SBRed.bind, SRed.tau,
        SBRed.tau, Red.tau, interpV_tau,
        itreeS.bind_tau, itreeS.bind_bind,
        itreeS.bind_ret_l]
      rw [Red.bind]
    have HtgtTau :
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
        some (⇓cris (Tau afterYield_t)) := by
      rw [Htid_tgt]
      rw [prog_t_yield (Γ := Γ) (α := α)
        (β := β) (τ := τ) (mn := mn)
        (msk := msk) (jobs := jobs)
        ctx_call rs_t_call Hwf]
      simp [afterYield_t, yield, schedMask, unwrapU,
        SRed.bind, SBRed.bind, SRed.tau,
        SBRed.tau, Red.tau, interpV_tau,
        itreeS.bind_tau, itreeS.bind_bind,
        itreeS.bind_ret_l]
      rw [Red.bind]
    refine gsim_tau_src (Hi := HsrcTau) ?_
    refine gsim_tau_tgt (Hi := HtgtTau) ?_
    cases Harg :
        Any.downcast (T := SchUnit.{g}) arg with
    | none =>
        have Htid_s_take :
            ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 : lmodThread.{g+1} «Σ»))).set
              stid (⇓cris afterYield_s))[stid]? =
            some (⇓cris
              (crisTake («Σ» := «Σ»)
                (EventProp.{g+1} False)
                (fun h : EventProp.{g+1} False =>
                  False.elim
                    (C := Citree.{g+1}
                      (crisE.{g+1} «Σ») Any.t.{g+1})
                    h.down.down))) := by
          simp only [List.getElem?_set_self
            Hstid_src_map_length, Option.some.injEq,
            afterYield_s, schedMask, cfunU, Harg,
            unwrapU, itreeS.bind_bind]
          rw [SRed.bind]
          rw [SBRed.bind]
          rw [smod_impossibleU_eq (Γ := Γ) (α := α)
            (β := β) (sp := (∅ : specmap.{g+1} «Σ»))]
          rw [sandbox_impossibleU_eq
            (msk := CFilter.msk_filter_out msk
              (msk_real (msk_scp SchI.scopes msk_true)))]
          rw [impossibleU_bind]
          unfold impossibleU crisTake crisCore
          rw [crisTake_false_bind_eq]
        refine gsim_Take_src
          (X := EventProp.{g+1} False)
          (k := fun h : EventProp.{g+1} False =>
            False.elim
              (C := Citree.{g+1}
                (crisE.{g+1} «Σ») Any.t.{g+1})
              h.down.down) (Hi := Htid_s_take) ?_
        intro h
        exact False.elim h.down.down
    | some unitArg =>
        let unitAny : Any.t.{g+1} :=
          Any.upcast (T := SchUnit.{g}) (ULift.up ())
        let schedYieldAfterThs : thpool.{g} →
            itree (crisE.{g+1} «Σ») SchUnit.{g} :=
          fun ths0 =>
            tid <- trigger (E := callE.{g+1})
              (F := crisE.{g+1} «Σ»)
              EventNat.{g+1} callE.GetTid ;;
            mtid0 <- cgetU (E := crisE.{g+1} «Σ»)
              (T := SchNat.{g}) SchI.v_tid ;;
            (match ths0[mtid0.down]? with
            | some (stid0, _) =>
                if stid0 = tid.down then
                  Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
                else
                  triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
            | none =>
                triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
            p <- choose_index (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) ths0 ;;
            cput (E := crisE.{g+1} «Σ») SchI.v_tid
              (ULift.up p.1 : SchNat.{g}) ;;;
            trigger (E := callE.{g+1})
              (F := crisE.{g+1} «Σ»)
              EventUnit.{g+1} (callE.Yield p.2) ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := SchUnit.{g}) (ULift.up ())
        let schedYieldAfterThsAny_s :
            Any.t.{g+1} →
              Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
          fun v =>
            x <- ⇓sb(schedMask)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (vret <-
                  (ths0 <- unwrapU
                    (E := crisE.{g+1} «Σ»)
                    (X := thpool.{g})
                    (Any.downcast (T := thpool.{g})
                      v) ;;
                  schedYieldAfterThs ths0) ;;
                Ret (E := crisE.{g+1} «Σ»)
                  (R := Any.t.{g+1})
                  (Any.upcast (T := SchUnit.{g})
                    vret))) ;;
            ktr_s x
        let schedYieldAfterThsAny_t :
            Any.t.{g+1} →
              Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
          fun v =>
            x <- ⇓sb(schedMask)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (vret <-
                  (ths0 <- unwrapU
                    (E := crisE.{g+1} «Σ»)
                    (X := thpool.{g})
                    (Any.downcast (T := thpool.{g})
                      v) ;;
                  schedYieldAfterThs ths0) ;;
                Ret (E := crisE.{g+1} «Σ»)
                  (R := Any.t.{g+1})
                  (Any.upcast (T := SchUnit.{g})
                    vret))) ;;
            ktr_t x
        refine gsim_SGet_src (key := SchI.v_ths)
          (k := schedYieldAfterThsAny_s)
          (st_s := yieldSrcState ths mtid st_ctx)
          (rs_s := rs) (Hin := ?_) Hst_src ?_
        · simp [List.getElem?_set_self
            Hstid_src_map_length, afterYield_s,
            schedMask, cfunU, SchI.yield,
            cgetU, Harg, unwrapU, itreeS.bind_ret_l,
            itreeS.bind_bind]
          rw [SRed.bind]
          rw [SRed.pg]
          rw [SBRed.bind]
          unfold itreeS.trigger ITree.trigger
          rw [SBRed.vis]
          simp [CFilter.msk_filter_out, msk_real,
            msk_scp, SB.msk_default,
            subevent_pg_cris_eq, SchI.scopes,
            SchI.v_ths, sf, bool_decide_True,
            crisSGet, schedYieldAfterThsAny_s,
            schedYieldAfterThs, unwrapU, cgetU,
            itreeS.trigger, ITree.trigger,
            SBRed.ret, itreeS.bind_bind,
            itreeS.bind_ret_l]
          rw [itreeS.bind_vis]
          rw [itreeS.bind_vis]
          rfl
        · rw [List.set_set]
          refine gsim_SGet_tgt (key := SchI.v_ths)
            (k := schedYieldAfterThsAny_t)
            (st_t := yieldTgtState ths mtid st_ctx)
            (rs_t := rt) (Hin := ?_) Hst_tgt ?_
          · simp [List.getElem?_set_self
              Hstid_tgt_map_length, afterYield_t,
              schedMask, cfunU, SchI.yield,
              cgetU, Harg, unwrapU, itreeS.bind_ret_l,
              itreeS.bind_bind]
            rw [SRed.bind]
            rw [SRed.pg]
            rw [SBRed.bind]
            unfold itreeS.trigger ITree.trigger
            rw [SBRed.vis]
            simp [CFilter.msk_filter_out, msk_real,
              msk_scp, SB.msk_default,
              subevent_pg_cris_eq, SchI.scopes,
              SchI.v_ths, sf, bool_decide_True,
              crisSGet, schedYieldAfterThsAny_t,
              schedYieldAfterThs, unwrapU, cgetU,
              itreeS.trigger, ITree.trigger,
              SBRed.ret, itreeS.bind_bind,
              itreeS.bind_ret_l]
            rw [itreeS.bind_vis]
            rw [itreeS.bind_vis]
            rfl
          · repeat rw [List.set_set]
            have Hths_s :
                stateGetDefault (yieldSrcState ths mtid st_ctx)
                  SchI.v_ths =
                  Any.upcast (T := thpool.{g}) ths :=
              yieldSrcState_get_v_ths ths mtid st_ctx Hst_src
            have Hths_t :
                stateGetDefault (yieldTgtState ths mtid st_ctx)
                  SchI.v_ths =
                  Any.upcast (T := thpool.{g}) ths :=
              yieldTgtState_get_v_ths ths mtid st_ctx Hst_tgt
            rw [Hths_s]
            let afterGetTid_s :
                Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              x <- ⇓sb(schedMask)
                (ITree.bind (SModTr.HoareGetTid («Σ» := «Σ»)
                  (∅ : specmap.{g+1} «Σ»).2 none)
                  (fun tid : EventNat.{g+1} =>
                    SModTr.trans (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (vret <-
                        (mtid0 <- cgetU (E := crisE.{g+1} «Σ»)
                          (T := SchNat.{g}) SchI.v_tid ;;
                        (match ths[mtid0.down]? with
                        | some (stid0, _) =>
                            if stid0 = tid.down then
                              Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
                            else
                              triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
                        | none =>
                            triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
                        p <- choose_index (Γ := Γ) («Σ» := «Σ»)
                          (α := α) (β := β) ths ;;
                        cput (E := crisE.{g+1} «Σ») SchI.v_tid
                          (ULift.up p.1 : SchNat.{g}) ;;;
                        trigger (E := callE.{g+1})
                          (F := crisE.{g+1} «Σ»)
                          EventUnit.{g+1} (callE.Yield p.2) ;;;
                        Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g})
                          (ULift.up ())) ;;
                      Ret (E := crisE.{g+1} «Σ»)
                        (R := Any.t.{g+1})
                        (Any.upcast (T := SchUnit.{g}) vret)))) ;;
              ktr_s x
            let afterGetTid_t :
                Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              x <- ⇓sb(schedMask)
                (ITree.bind (SModTr.HoareGetTid («Σ» := «Σ»)
                  (∅ : specmap.{g+1} «Σ»).2 none)
                  (fun tid : EventNat.{g+1} =>
                    SModTr.trans (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (vret <-
                        (mtid0 <- cgetU (E := crisE.{g+1} «Σ»)
                          (T := SchNat.{g}) SchI.v_tid ;;
                        (match ths[mtid0.down]? with
                        | some (stid0, _) =>
                            if stid0 = tid.down then
                              Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
                            else
                              triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
                        | none =>
                            triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
                        p <- choose_index (Γ := Γ) («Σ» := «Σ»)
                          (α := α) (β := β) ths ;;
                        cput (E := crisE.{g+1} «Σ») SchI.v_tid
                          (ULift.up p.1 : SchNat.{g}) ;;;
                        trigger (E := callE.{g+1})
                          (F := crisE.{g+1} «Σ»)
                          EventUnit.{g+1} (callE.Yield p.2) ;;;
                        Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g})
                          (ULift.up ())) ;;
                      Ret (E := crisE.{g+1} «Σ»)
                        (R := Any.t.{g+1})
                        (Any.upcast (T := SchUnit.{g}) vret)))) ;;
              ktr_t x
            have Htid_s_gettid_tau :
                ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
                  (⇓cris (schedYieldAfterThsAny_s
                    (Any.upcast (T := thpool.{g}) ths))))[stid]? =
                  some (⇓cris (Tau afterGetTid_s)) := by
              simp [List.getElem?_set_self
                Hstid_src_map_length, Hths_s,
                schedYieldAfterThsAny_s, schedYieldAfterThs,
                schedMask, Any.upcast_downcast, unwrapU,
                itreeS.bind_ret_l, itreeS.bind_bind,
                afterGetTid_s]
              rw [SRed.bind]
              rw [SRed.gettid]
              simp [SBRed.bind, SBRed.tau,
                itreeS.bind_tau]
            have Htid_t_gettid_tau :
                ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
                  (⇓cris (schedYieldAfterThsAny_t
                    (Any.upcast (T := thpool.{g}) ths))))[stid]? =
                  some (⇓cris (Tau afterGetTid_t)) := by
              simp [List.getElem?_set_self
                Hstid_tgt_map_length, Hths_t,
                schedYieldAfterThsAny_t, schedYieldAfterThs,
                schedMask, Any.upcast_downcast, unwrapU,
                itreeS.bind_ret_l, itreeS.bind_bind,
                afterGetTid_t]
              rw [SRed.bind]
              rw [SRed.gettid]
              simp [SBRed.bind, SBRed.tau,
                itreeS.bind_tau]
            refine gsim_tau_src (Hi := Htid_s_gettid_tau) ?_
            rw [List.set_set]
            refine gsim_tau_tgt (Hi := Htid_t_gettid_tau) ?_
            rw [List.set_set]
            let afterTid_s (tid : Nat) :
                Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              x <- ⇓sb(schedMask)
                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (vret <-
                    (mtid0 <- cgetU (E := crisE.{g+1} «Σ»)
                      (T := SchNat.{g}) SchI.v_tid ;;
                    (match ths[mtid0.down]? with
                    | some (stid0, _) =>
                        if stid0 = tid then
                          Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
                        else
                          triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
                    | none =>
                        triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
                    p <- choose_index (Γ := Γ) («Σ» := «Σ»)
                      (α := α) (β := β) ths ;;
                    cput (E := crisE.{g+1} «Σ») SchI.v_tid
                      (ULift.up p.1 : SchNat.{g}) ;;;
                    trigger (E := callE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      EventUnit.{g+1} (callE.Yield p.2) ;;;
                    Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g})
                      (ULift.up ())) ;;
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := Any.t.{g+1})
                    (Any.upcast (T := SchUnit.{g}) vret))) ;;
              ktr_s x
            let afterTid_t (tid : Nat) :
                Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              x <- ⇓sb(schedMask)
                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (vret <-
                    (mtid0 <- cgetU (E := crisE.{g+1} «Σ»)
                      (T := SchNat.{g}) SchI.v_tid ;;
                    (match ths[mtid0.down]? with
                    | some (stid0, _) =>
                        if stid0 = tid then
                          Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
                        else
                          triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
                    | none =>
                        triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
                    p <- choose_index (Γ := Γ) («Σ» := «Σ»)
                      (α := α) (β := β) ths ;;
                    cput (E := crisE.{g+1} «Σ») SchI.v_tid
                      (ULift.up p.1 : SchNat.{g}) ;;;
                    trigger (E := callE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      EventUnit.{g+1} (callE.Yield p.2) ;;;
                    Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g})
                      (ULift.up ())) ;;
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := Any.t.{g+1})
                    (Any.upcast (T := SchUnit.{g}) vret))) ;;
              ktr_t x
            have Htid_s_gettid :
                ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
                  (⇓cris afterGetTid_s))[stid]? =
                  some (⇓cris (crisGetTid afterTid_s)) := by
              simp [List.getElem?_set_self
                Hstid_src_map_length, afterGetTid_s,
                afterTid_s, schedMask, SRed.gettid,
                SModTr.HoareGetTid, SModTr.triggerGetTid,
                SBRed.bind, SBRed.vis, itreeS.bind_tau,
                CFilter.msk_filter_out, msk_real,
                msk_scp, SB.msk_default,
                subevent_call_cris_eq, SchI.scopes,
                itreeS.bind_bind, itreeS.bind_ret_l,
                crisGetTid, crisCallCore,
                itreeS.trigger, ITree.trigger]
              have hmask : msk_true EventNat.{g+1}
                  (sum1.inr1 (sum1.inl1 callE.GetTid) :
                    crisE.{g+1} «Σ» EventNat.{g+1}) = true := rfl
              simp [hmask, SBRed.ret]
            have Htid_t_gettid :
                ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
                  (⇓cris afterGetTid_t))[stid]? =
                  some (⇓cris (crisGetTid afterTid_t)) := by
              simp [List.getElem?_set_self
                Hstid_tgt_map_length, afterGetTid_t,
                afterTid_t, schedMask, SRed.gettid,
                SModTr.HoareGetTid, SModTr.triggerGetTid,
                SBRed.bind, SBRed.vis, itreeS.bind_tau,
                CFilter.msk_filter_out, msk_real,
                msk_scp, SB.msk_default,
                subevent_call_cris_eq, SchI.scopes,
                itreeS.bind_bind, itreeS.bind_ret_l,
                crisGetTid, crisCallCore,
                itreeS.trigger, ITree.trigger]
              have hmask : msk_true EventNat.{g+1}
                  (sum1.inr1 (sum1.inl1 callE.GetTid) :
                    crisE.{g+1} «Σ» EventNat.{g+1}) = true := rfl
              simp [hmask, SBRed.ret]
            refine gsim_GetTid_src (k := afterTid_s)
              (Hi := Htid_s_gettid) ?_
            refine gsim_GetTid_tgt (k := afterTid_t)
              (Hi := Htid_t_gettid) ?_
            let afterVtid_s (tid : Nat) :
                Any.t.{g+1} →
                  Citree.{g+1} (crisE.{g+1} «Σ»)
                    Any.t.{g+1} :=
              fun v =>
                x <- ⇓sb(schedMask)
                  (SModTr.trans (Γ := Γ) (α := α) (β := β)
                    (∅ : specmap.{g+1} «Σ»)
                    (vret <-
                      (mtid0 <- unwrapU (E := crisE.{g+1} «Σ»)
                        (X := SchNat.{g})
                        (Any.downcast (T := SchNat.{g}) v) ;;
                      (match ths[mtid0.down]? with
                      | some (stid0, _) =>
                          if stid0 = tid then
                            Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
                          else
                            triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
                      | none =>
                          triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
                      p <- choose_index (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) ths ;;
                      cput (E := crisE.{g+1} «Σ») SchI.v_tid
                        (ULift.up p.1 : SchNat.{g}) ;;;
                      trigger (E := callE.{g+1})
                        (F := crisE.{g+1} «Σ»)
                        EventUnit.{g+1} (callE.Yield p.2) ;;;
                      Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g})
                        (ULift.up ())) ;;
                    Ret (E := crisE.{g+1} «Σ»)
                      (R := Any.t.{g+1})
                      (Any.upcast (T := SchUnit.{g}) vret))) ;;
                ktr_s x
            let afterVtid_t (tid : Nat) :
                Any.t.{g+1} →
                  Citree.{g+1} (crisE.{g+1} «Σ»)
                    Any.t.{g+1} :=
              fun v =>
                x <- ⇓sb(schedMask)
                  (SModTr.trans (Γ := Γ) (α := α) (β := β)
                    (∅ : specmap.{g+1} «Σ»)
                    (vret <-
                      (mtid0 <- unwrapU (E := crisE.{g+1} «Σ»)
                        (X := SchNat.{g})
                        (Any.downcast (T := SchNat.{g}) v) ;;
                      (match ths[mtid0.down]? with
                      | some (stid0, _) =>
                          if stid0 = tid then
                            Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
                          else
                            triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
                      | none =>
                          triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
                      p <- choose_index (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) ths ;;
                      cput (E := crisE.{g+1} «Σ») SchI.v_tid
                        (ULift.up p.1 : SchNat.{g}) ;;;
                      trigger (E := callE.{g+1})
                        (F := crisE.{g+1} «Σ»)
                        EventUnit.{g+1} (callE.Yield p.2) ;;;
                      Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g})
                        (ULift.up ())) ;;
                    Ret (E := crisE.{g+1} «Σ»)
                      (R := Any.t.{g+1})
                      (Any.upcast (T := SchUnit.{g}) vret))) ;;
                ktr_t x
            have Htid_s_sget :
                (((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
                  (⇓cris afterGetTid_s)).set stid
                  (⇓cris (afterTid_s stid)))[stid]? =
                  some (⇓cris
                    (crisSGet SchI.v_tid (afterVtid_s stid))) := by
              simp [List.getElem?_set_self
                Hstid_src_map_length, afterTid_s,
                afterVtid_s, schedMask, cgetU,
                itreeS.bind_bind, itreeS.bind_ret_l]
              rw [SRed.bind]
              rw [SRed.pg]
              rw [SBRed.bind]
              unfold itreeS.trigger ITree.trigger
              rw [SBRed.vis]
              simp [CFilter.msk_filter_out, msk_real,
                msk_scp, SB.msk_default,
                subevent_pg_cris_eq, SchI.scopes,
                SchI.v_tid, sf, bool_decide_True,
                crisSGet, unwrapU, itreeS.trigger,
                ITree.trigger, SBRed.ret, itreeS.bind_bind]
            have Htid_t_sget :
                (((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
                  (⇓cris afterGetTid_t)).set stid
                  (⇓cris (afterTid_t stid)))[stid]? =
                  some (⇓cris
                    (crisSGet SchI.v_tid (afterVtid_t stid))) := by
              simp [List.getElem?_set_self
                Hstid_tgt_map_length, afterTid_t,
                afterVtid_t, schedMask, cgetU,
                itreeS.bind_bind, itreeS.bind_ret_l]
              rw [SRed.bind]
              rw [SRed.pg]
              rw [SBRed.bind]
              unfold itreeS.trigger ITree.trigger
              rw [SBRed.vis]
              simp [CFilter.msk_filter_out, msk_real,
                msk_scp, SB.msk_default,
                subevent_pg_cris_eq, SchI.scopes,
                SchI.v_tid, sf, bool_decide_True,
                crisSGet, unwrapU, itreeS.trigger,
                ITree.trigger, SBRed.ret, itreeS.bind_bind]
            refine gsim_SGet_src (key := SchI.v_tid)
              (k := afterVtid_s stid)
              (st_s := yieldSrcState ths mtid st_ctx)
              (rs_s := rs) (Hin := Htid_s_sget)
              Hst_src ?_
            refine gsim_SGet_tgt (key := SchI.v_tid)
              (k := afterVtid_t stid)
              (st_t := yieldTgtState ths mtid st_ctx)
              (rs_t := rt) (Hin := Htid_t_sget)
              Hst_tgt ?_
            repeat rw [List.set_set]
            have Hvtid_s :
                stateGetDefault (yieldSrcState ths mtid st_ctx)
                  SchI.v_tid =
                Any.upcast (T := SchNat.{g}) (ULift.up mtid) :=
              yieldSrcState_get_v_tid ths mtid st_ctx Hst_src
            have Hvtid_t :
                stateGetDefault (yieldTgtState ths mtid st_ctx)
                  SchI.v_tid =
                Any.upcast (T := SchNat.{g}) (ULift.up mtid) :=
              yieldTgtState_get_v_tid ths mtid st_ctx Hst_tgt
            rw [Hvtid_s]
            simp [afterVtid_s, afterVtid_t, schedMask,
              Any.upcast_downcast, unwrapU, itreeS.bind_ret_l,
              itreeS.bind_bind]
            have Hdown_mtid :
                Any.downcast (T := SchNat.{g})
                  (Any.upcast (T := SchNat.{g})
                    (ULift.up mtid : SchNat.{g})) =
                some (ULift.up mtid : SchNat.{g}) := by
              exact Any.upcast_downcast
                (ULift.up mtid : SchNat.{g})
            rw [Hdown_mtid]
            rw [itreeS.bind_ret_l
              (x := (ULift.up mtid : SchNat.{g}))]
            cases hmtid : ths[mtid]? with
            | none =>
                refine gsim_Take_src (X := EventProp.{g+1} False)
                  (k := fun h : EventProp.{g+1} False =>
                    False.elim h.down.down) (Hi := ?_) ?_
                · simp only [List.getElem?_set_self
                    Hstid_src_map_length, Option.some.injEq]
                  simp [triggerUB, unwrapU, impossibleU_bind]
                  rw [smod_impossibleU_eq (Γ := Γ) (α := α)
                    (β := β) (sp := (∅ : specmap.{g+1} «Σ»))]
                  rw [sandbox_impossibleU_eq (msk := schedMask)]
                  rw [impossibleU_bind]
                  unfold impossibleU crisTake crisCore
                  rfl
                · intro h
                  exact False.elim h.down.down
            | some cur =>
                rcases cur with ⟨stid_cur, ro_cur⟩
                by_cases Hstid_cur : stid_cur = stid
                · subst stid_cur
                  simp [hmtid]
                  let k_chooseIndex_s :
                      chooseIndexPayload.{g} ths →
                        Citree.{g+1} (crisE.{g+1} «Σ»)
                          Any.t.{g+1} :=
                    fun p =>
                      x <- ⇓sb(schedMask)
                        (SModTr.trans (Γ := Γ) (α := α)
                          (β := β)
                          (∅ : specmap.{g+1} «Σ»)
                          (vret <-
                            ((cput (E := crisE.{g+1} «Σ»)
                                SchI.v_tid
                                (ULift.up p.down.val.1 : SchNat.{g})
                              : itree (crisE.{g+1} «Σ») Unit) ;;;
                              trigger (E := callE.{g+1})
                                (F := crisE.{g+1} «Σ»)
                                EventUnit.{g+1}
                                (callE.Yield p.down.val.2) ;;;
                              Ret (E := crisE.{g+1} «Σ»)
                                (R := SchUnit.{g})
                                (ULift.up ())) ;;
                            Ret (E := crisE.{g+1} «Σ»)
                              (R := Any.t.{g+1})
                              (Any.upcast
                                (T := SchUnit.{g}) vret))) ;;
                      ktr_s x
                  let k_chooseIndex_t :
                      chooseIndexPayload.{g} ths →
                        Citree.{g+1} (crisE.{g+1} «Σ»)
                          Any.t.{g+1} :=
                    fun p =>
                      x <- ⇓sb(schedMask)
                        (SModTr.trans (Γ := Γ) (α := α)
                          (β := β)
                          (∅ : specmap.{g+1} «Σ»)
                          (vret <-
                            ((cput (E := crisE.{g+1} «Σ»)
                                SchI.v_tid
                                (ULift.up p.down.val.1 : SchNat.{g})
                              : itree (crisE.{g+1} «Σ») Unit) ;;;
                              trigger (E := callE.{g+1})
                                (F := crisE.{g+1} «Σ»)
                                EventUnit.{g+1}
                                (callE.Yield p.down.val.2) ;;;
                              Ret (E := crisE.{g+1} «Σ»)
                                (R := SchUnit.{g})
                                (ULift.up ())) ;;
                            Ret (E := crisE.{g+1} «Σ»)
                              (R := Any.t.{g+1})
                              (Any.upcast
                                (T := SchUnit.{g}) vret))) ;;
                      ktr_t x
                  refine gsim_Choose_tgt
                    (X := chooseIndexPayload.{g} ths)
                    (k := k_chooseIndex_t) (Hi := ?_) ?_
                  · simp only [List.getElem?_set_self
                      Hstid_tgt_map_length, Option.some.injEq]
                    simp only [k_chooseIndex_t, choose_index,
                      crisChoose, crisCore, cput,
                      itreeS.trigger, ITree.trigger,
                      itreeS.bind_bind, itreeS.bind_ret_l]
                    rw [SRed.bind]
                    rw [SRed.vis_coreE]
                    rw [SBRed.bind]
                    rw [SBRed.vis]
                    simp [schedMask, CFilter.msk_filter_out,
                      msk_real, msk_scp, SB.msk_default,
                      subevent_core_cris_eq, SchI.scopes,
                      bool_decide_True, SRed.ret, SBRed.ret,
                      subevent_pg_cris_eq, SchI.v_tid, sf]
                    rw [itreeS.bind_bind]
                  · intro p_next
                    rw [List.set_set]
                    cases p_next with
                    | up p_next =>
                    cases p_next with
                    | mk pair_next Hmtid_next =>
                    cases pair_next with
                    | mk mtid_next stid_next =>
                    refine gsim_Choose_src
                      (X := chooseIndexPayload.{g} ths)
                      (k := k_chooseIndex_s) (Hi := ?_) ?_
                    · simp only [List.getElem?_set_self
                        Hstid_src_map_length, Option.some.injEq]
                      simp only [k_chooseIndex_s, choose_index,
                        crisChoose, crisCore, cput,
                        itreeS.trigger, ITree.trigger,
                        itreeS.bind_bind, itreeS.bind_ret_l]
                      rw [SRed.bind]
                      rw [SBRed.bind]
                      simp only [ite_true]
                      rw [SRed.ret]
                      rw [SBRed.ret]
                      simp only [itreeS.bind_ret_l]
                      rw [SRed.bind]
                      rw [SRed.vis_coreE]
                      rw [SBRed.bind]
                      rw [SBRed.vis]
                      simp [schedMask, CFilter.msk_filter_out,
                        msk_real, msk_scp, SB.msk_default,
                        subevent_core_cris_eq, SchI.scopes,
                        bool_decide_True, SRed.ret, SBRed.ret,
                        subevent_pg_cris_eq, SchI.v_tid, sf]
                      rw [itreeS.bind_bind]
                    · refine ⟨ULift.up
                        ⟨(mtid_next, stid_next), Hmtid_next⟩, ?_⟩
                      rw [List.set_set]
                      let k_afterSPut_s : Unit →
                          Citree.{g+1} (crisE.{g+1} «Σ»)
                            Any.t.{g+1} :=
                        fun _ =>
                          x <- ⇓sb(schedMask)
                            (SModTr.trans (Γ := Γ) (α := α)
                              (β := β)
                              (∅ : specmap.{g+1} «Σ»)
                              (vret <-
                                ((Ret (E := crisE.{g+1} «Σ»)
                                    (R := Unit) ()) ;;;
                                  trigger (E := callE.{g+1})
                                    (F := crisE.{g+1} «Σ»)
                                    EventUnit.{g+1}
                                    (callE.Yield stid_next) ;;;
                                  Ret (E := crisE.{g+1} «Σ»)
                                    (R := SchUnit.{g})
                                    (ULift.up ())) ;;
                                Ret (E := crisE.{g+1} «Σ»)
                                  (R := Any.t.{g+1})
                                  (Any.upcast
                                    (T := SchUnit.{g}) vret))) ;;
                          ktr_s x
                      let k_afterSPut_t : Unit →
                          Citree.{g+1} (crisE.{g+1} «Σ»)
                            Any.t.{g+1} :=
                        fun _ =>
                          x <- ⇓sb(schedMask)
                            (SModTr.trans (Γ := Γ) (α := α)
                              (β := β)
                              (∅ : specmap.{g+1} «Σ»)
                              (vret <-
                                ((Ret (E := crisE.{g+1} «Σ»)
                                    (R := Unit) ()) ;;;
                                  trigger (E := callE.{g+1})
                                    (F := crisE.{g+1} «Σ»)
                                    EventUnit.{g+1}
                                    (callE.Yield stid_next) ;;;
                                  Ret (E := crisE.{g+1} «Σ»)
                                    (R := SchUnit.{g})
                                    (ULift.up ())) ;;
                                Ret (E := crisE.{g+1} «Σ»)
                                  (R := Any.t.{g+1})
                                  (Any.upcast
                                    (T := SchUnit.{g}) vret))) ;;
                          ktr_t x
                      refine gsim_SPut_src (key := SchI.v_tid)
                        (val := Any.upcast (T := SchNat.{g})
                          (ULift.up mtid_next))
                        (k := k_afterSPut_s)
                        (st_s := yieldSrcState ths mtid st_ctx)
                        (rs_s := rs) (Hin := ?_) Hst_src ?_
                      · simp only [List.getElem?_set_self
                          Hstid_src_map_length, Option.some.injEq]
                        simp only [k_chooseIndex_s,
                          k_afterSPut_s, cput, crisSPut,
                          itreeS.trigger, ITree.trigger,
                          itreeS.bind_bind,
                          itreeS.bind_ret_l]
                        rw [SRed.bind]
                        rw [SRed.vis_pgE]
                        simp [SRed.ret, SBRed.bind, SBRed.vis,
                          schedMask, CFilter.msk_filter_out,
                          msk_real, msk_scp, SB.msk_default,
                          subevent_pg_cris_eq, SchI.scopes,
                          SchI.v_tid, sf, bool_decide_True,
                          SBRed.ret, itreeS.bind_bind]
                      · refine gsim_SPut_tgt (key := SchI.v_tid)
                          (val := Any.upcast (T := SchNat.{g})
                            (ULift.up mtid_next))
                          (k := k_afterSPut_t)
                          (st_t := yieldTgtState ths
                            mtid st_ctx)
                          (rs_t := rt) (Hin := ?_) Hst_tgt ?_
                        · simp only [List.getElem?_set_self
                            Hstid_tgt_map_length, Option.some.injEq]
                          simp only [k_chooseIndex_t,
                            k_afterSPut_t, cput, crisSPut,
                            itreeS.trigger, ITree.trigger,
                            itreeS.bind_bind,
                            itreeS.bind_ret_l]
                          rw [SRed.bind]
                          rw [SRed.vis_pgE]
                          simp [SRed.ret, SBRed.bind, SBRed.vis,
                            schedMask, CFilter.msk_filter_out,
                            msk_real, msk_scp, SB.msk_default,
                            subevent_pg_cris_eq, SchI.scopes,
                            SchI.v_tid, sf, bool_decide_True,
                            SBRed.ret, itreeS.bind_bind]
                        · repeat rw [List.set_set]
                          let afterSchedYield_s :
                              Citree.{g+1} (crisE.{g+1} «Σ»)
                                Any.t.{g+1} :=
                            x <- ⇓sb(schedMask)
                              (vret <- (ITree.bind
                                (SModTr.triggerYield
                                  («Σ» := «Σ») stid_next)
                                (fun _ : EventUnit.{g+1} =>
                                  Ret (E := crisE.{g+1} «Σ»)
                                    (R := SchUnit.{g})
                                    (ULift.up ()))) ;;
                                Ret (E := crisE.{g+1} «Σ»)
                                  (R := Any.t.{g+1})
                                  (Any.upcast
                                    (T := SchUnit.{g}) vret)) ;;
                            ktr_s x
                          let afterSchedYield_t :
                              Citree.{g+1} (crisE.{g+1} «Σ»)
                                Any.t.{g+1} :=
                            x <- ⇓sb(schedMask)
                              (vret <- (ITree.bind
                                (SModTr.triggerYield
                                  («Σ» := «Σ») stid_next)
                                (fun _ : EventUnit.{g+1} =>
                                  Ret (E := crisE.{g+1} «Σ»)
                                    (R := SchUnit.{g})
                                    (ULift.up ()))) ;;
                                Ret (E := crisE.{g+1} «Σ»)
                                  (R := Any.t.{g+1})
                                  (Any.upcast
                                    (T := SchUnit.{g}) vret)) ;;
                            ktr_t x
                          have Htid_s_afterSPut_tau :
                              ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                (x.1.1 : lmodThread.{g+1} «Σ»))).set
                                stid (⇓cris (k_afterSPut_s ())))[stid]? =
                                some (⇓cris
                                  (Tau afterSchedYield_s)) := by
                            simp [List.getElem?_set_self
                              Hstid_src_map_length, k_afterSPut_s,
                              afterSchedYield_s, schedMask,
                              SRed.bind, SRed.ret, SRed.yield,
                              SModTr.HoareYield, SBRed.bind,
                              SBRed.tau, itreeS.bind_tau,
                              itreeS.bind_bind, itreeS.bind_ret_l]
                          have Htid_t_afterSPut_tau :
                              ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                (x.1.2 : lmodThread.{g+1} «Σ»))).set
                                stid (⇓cris (k_afterSPut_t ())))[stid]? =
                                some (⇓cris
                                  (Tau afterSchedYield_t)) := by
                            simp [List.getElem?_set_self
                              Hstid_tgt_map_length, k_afterSPut_t,
                              afterSchedYield_t, schedMask,
                              SRed.bind, SRed.ret, SRed.yield,
                              SModTr.HoareYield, SBRed.bind,
                              SBRed.tau, itreeS.bind_tau,
                              itreeS.bind_bind, itreeS.bind_ret_l]
                          refine gsim_tau_src
                            (Hi := Htid_s_afterSPut_tau) ?_
                          rw [List.set_set]
                          refine gsim_tau_tgt
                            (Hi := Htid_t_afterSPut_tau) ?_
                          rw [List.set_set]
                          let k_afterYield_s : Unit →
                              Citree.{g+1} (crisE.{g+1} «Σ»)
                                Any.t.{g+1} :=
                            fun _ => ktr_s unitAny
                          let k_afterYield_t : Unit →
                              Citree.{g+1} (crisE.{g+1} «Σ»)
                                Any.t.{g+1} :=
                            fun _ => ktr_t unitAny
                          have Htid_s_yield :
                              ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                (x.1.1 : lmodThread.{g+1} «Σ»))).set
                                stid (⇓cris afterSchedYield_s))[stid]? =
                                some (⇓cris
                                  (crisYield stid_next
                                    k_afterYield_s)) := by
                            simp [List.getElem?_set_self
                              Hstid_src_map_length,
                              afterSchedYield_s, k_afterYield_s,
                              unitAny, schedMask,
                              SModTr.triggerYield, crisYield,
                              crisCallCore, itreeS.trigger,
                              ITree.trigger, SBRed.bind,
                              SBRed.vis, SBRed.ret,
                              CFilter.msk_filter_out, msk_real,
                              msk_scp, subevent_call_cris_eq,
                              SchI.scopes, msk_true,
                              SB.msk_default, Bool.true_or,
                              itreeS.bind_bind,
                              itreeS.bind_ret_l]
                          have Htid_t_yield :
                              ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                (x.1.2 : lmodThread.{g+1} «Σ»))).set
                                stid (⇓cris afterSchedYield_t))[stid]? =
                                some (⇓cris
                                  (crisYield stid_next
                                    k_afterYield_t)) := by
                            simp [List.getElem?_set_self
                              Hstid_tgt_map_length,
                              afterSchedYield_t, k_afterYield_t,
                              unitAny, schedMask,
                              SModTr.triggerYield, crisYield,
                              crisCallCore, itreeS.trigger,
                              ITree.trigger, SBRed.bind,
                              SBRed.vis, SBRed.ret,
                              CFilter.msk_filter_out, msk_real,
                              msk_scp, subevent_call_cris_eq,
                              SchI.scopes, msk_true,
                              SB.msk_default, Bool.true_or,
                              itreeS.bind_bind,
                              itreeS.bind_ret_l]
                          refine gsim_Yield_src
                            (tid_s2 := stid_next)
                            (Hi := Htid_s_yield) ?_
                          rw [List.set_set]
                          refine CRIS.gsim_Yield_tgt
                            (tid_t2 := stid_next)
                            (Hi := Htid_t_yield) ?_
                          rw [List.set_set]
                          rw [yieldSrcState_insert_v_tid
                            (ths := ths) (mtid0 := mtid)
                            (mtid1 := mtid_next)
                            (st_ctx := st_ctx) Hst_src]
                          simpa [k_afterYield_s, k_afterYield_t,
                            unitAny] using
                            Hcontinue_tag_active rt rs reqmap Hres
                              Hst_tgt
                              (⇓cris (ktr_s unitAny))
                              (⇓cris (ktr_t unitAny)) none
                              (Hkont unitAny)
                              (reqmap_rel_id stid
                                (itr_s, itr_tgt0)
                                ((⇓cris (ktr_s unitAny)),
                                  (⇓cris (ktr_t unitAny)))
                                none tl reqmap Htl Hreqmap)
                              trivial mtid_next stid_next
                · refine gsim_Take_src (X := EventProp.{g+1} False)
                    (k := fun h : EventProp.{g+1} False =>
                      False.elim h.down.down) (Hi := ?_) ?_
                  · simp only [List.getElem?_set_self
                      Hstid_src_map_length, Option.some.injEq]
                    rw [ite_eq_right Hstid_cur]
                    simp [triggerUB, unwrapU, impossibleU_bind]
                    rw [smod_impossibleU_eq (Γ := Γ) (α := α)
                      (β := β) (sp := (∅ : specmap.{g+1} «Σ»))]
                    rw [sandbox_impossibleU_eq (msk := schedMask)]
                    rw [impossibleU_bind]
                    unfold impossibleU crisTake crisCore
                    rfl
                  · intro h
                    exact False.elim h.down.down
  · injection Hjoin with Hjoin'
    cases Hjoin'
    have Hstid_src_map_length :
        stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).length := by
      simpa [List.length_map] using Hstid_cur_length
    have Hstid_tgt_map_length :
        stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).length := by
      simpa [List.length_map] using Hstid_cur_length
    let schedMask : emask.{g+1} «Σ» :=
      CFilter.msk_filter_out msk
        (msk_real (msk_scp SchI.scopes msk_true))
    let afterJoin_s :
        Citree.{g+1} (crisE.{g+1} «Σ»)
          Any.t.{g+1} :=
      x <- ⇓sb(schedMask)
        (SModTr.trans (Γ := Γ) (α := α)
          (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (cfunU (E := crisE.{g+1} «Σ»)
            (fn_type SchHdr.join.{g})
            (SchI.join («Σ» := «Σ»)) arg)) ;;
      ktr_s x
    let afterJoin_t :
        Citree.{g+1} (crisE.{g+1} «Σ»)
          Any.t.{g+1} :=
      x <- ⇓sb(schedMask)
        (SModTr.trans (Γ := Γ) (α := α)
          (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (cfunU (E := crisE.{g+1} «Σ»)
            (fn_type SchHdr.join.{g})
            (SchI.join («Σ» := «Σ»)) arg)) ;;
      ktr_t x
    have HsrcTau :
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
        some (⇓cris (Tau afterJoin_s)) := by
      rw [Htid_src]
      rw [prog_s_join (Γ := Γ) (α := α)
        (β := β) (τ := τ) (mn := mn)
        (msk := msk) (jobs := jobs)
        ctx_call rs_s_call WFS_call]
      simp [afterJoin_s, join, schedMask, unwrapU,
        SRed.bind, SBRed.bind, SRed.tau,
        SBRed.tau, Red.tau, interpV_tau,
        itreeS.bind_tau, itreeS.bind_bind,
        itreeS.bind_ret_l]
      rw [Red.bind]
    have HtgtTau :
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
        some (⇓cris (Tau afterJoin_t)) := by
      rw [Htid_tgt]
      rw [prog_t_join (Γ := Γ) (α := α)
        (β := β) (τ := τ) (mn := mn)
        (msk := msk) (jobs := jobs)
        ctx_call rs_t_call Hwf]
      simp [afterJoin_t, join, schedMask, unwrapU,
        SRed.bind, SBRed.bind, SRed.tau,
        SBRed.tau, Red.tau, interpV_tau,
        itreeS.bind_tau, itreeS.bind_bind,
        itreeS.bind_ret_l]
      rw [Red.bind]
    refine gsim_tau_src (Hi := HsrcTau) ?_
    refine gsim_tau_tgt (Hi := HtgtTau) ?_
    cases Harg :
        Any.downcast (T := SchNat.{g}) arg with
    | none =>
        have Htid_s_take :
            ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 : lmodThread.{g+1} «Σ»))).set
              stid (⇓cris afterJoin_s))[stid]? =
            some (⇓cris
              (crisTake («Σ» := «Σ»)
                (EventProp.{g+1} False)
                (fun h : EventProp.{g+1} False =>
                  False.elim
                    (C := Citree.{g+1}
                      (crisE.{g+1} «Σ») Any.t.{g+1})
                    h.down.down))) := by
          simp only [List.getElem?_set_self
            Hstid_src_map_length, Option.some.injEq,
            afterJoin_s, schedMask, cfunU, Harg,
            unwrapU, itreeS.bind_bind]
          rw [SRed.bind]
          rw [SBRed.bind]
          rw [smod_impossibleU_eq (Γ := Γ) (α := α)
            (β := β) (sp := (∅ : specmap.{g+1} «Σ»))]
          rw [sandbox_impossibleU_eq (msk := schedMask)]
          rw [impossibleU_bind]
          unfold impossibleU crisTake crisCore
          rw [crisTake_false_bind_eq]
        refine gsim_Take_src
          (X := EventProp.{g+1} False)
          (k := fun h : EventProp.{g+1} False =>
            False.elim
              (C := Citree.{g+1}
                (crisE.{g+1} «Σ») Any.t.{g+1})
              h.down.down) (Hi := Htid_s_take) ?_
        intro h
        exact False.elim h.down.down
    | some joinedTid =>
        let joinTid : Nat := joinedTid.down
        let joinStep :
            Unit →
              itree (crisE.{g+1} «Σ»)
                (Unit ⊕ Option SAny.t.{g}) :=
          fun _ =>
            ths <- cgetU (E := crisE.{g+1} «Σ»)
              (T := thpool.{g}) SchI.v_ths ;;
            match ths[joinTid]? with
            | none =>
                Ret (E := crisE.{g+1} «Σ»)
                  (R := Unit ⊕ Option SAny.t.{g})
                  (Sum.inr none)
            | some (_, some rv) =>
                Ret (E := crisE.{g+1} «Σ»)
                  (R := Unit ⊕ Option SAny.t.{g})
                  (Sum.inr (some rv))
            | some (_, none) =>
                ccallU (E := crisE.{g+1} «Σ»)
                  SchHdr.yield.{g} (ULift.up ()) ;;;
                Ret (E := crisE.{g+1} «Σ»)
                  (R := Unit ⊕ Option SAny.t.{g})
                  (Sum.inl ())
        let afterIterTau_s :
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          r <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (cgetU (E := crisE.{g+1} «Σ»)
                (T := thpool.{g}) SchI.v_ths)) ;;
          r <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (match r[joinTid]? with
              | none =>
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := Unit ⊕ Option SAny.t.{g})
                    (Sum.inr none)
              | some (_, some rv) =>
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := Unit ⊕ Option SAny.t.{g})
                    (Sum.inr (some rv))
              | some (_, none) =>
                  ccallU (E := crisE.{g+1} «Σ»)
                    SchHdr.yield.{g} (ULift.up ()) ;;;
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := Unit ⊕ Option SAny.t.{g})
                    (Sum.inl ()))) ;;
          r <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (ITree.on_left r
                (fun i' : Unit =>
                  iterC joinStep i'))) ;;
          ktr_s (Any.upcast
            (T := Option SAny.t.{g}) r)
        let afterIterTau_t :
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          r <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (cgetU (E := crisE.{g+1} «Σ»)
                (T := thpool.{g}) SchI.v_ths)) ;;
          r <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (match r[joinTid]? with
              | none =>
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := Unit ⊕ Option SAny.t.{g})
                    (Sum.inr none)
              | some (_, some rv) =>
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := Unit ⊕ Option SAny.t.{g})
                    (Sum.inr (some rv))
              | some (_, none) =>
                  ccallU (E := crisE.{g+1} «Σ»)
                    SchHdr.yield.{g} (ULift.up ()) ;;;
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := Unit ⊕ Option SAny.t.{g})
                    (Sum.inl ()))) ;;
          r <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (ITree.on_left r
                (fun i' : Unit =>
                  iterC joinStep i'))) ;;
          ktr_t (Any.upcast
            (T := Option SAny.t.{g}) r)
        refine gsim_tau_src (k := afterIterTau_s)
          (Hi := by
          simp only [List.getElem?_set_self
            Hstid_src_map_length, Option.some.injEq]
          simp only [afterJoin_s, Harg, unwrapU,
            Any.upcast_downcast, schedMask,
            cfunU, itreeS.bind_bind, itreeS.bind_ret_l]
          rw [SRed.bind]
          rw [SBRed.bind]
          unfold SchI.join
          rw [unfold_iterC]
          simp [afterIterTau_s, joinStep, joinTid,
            SRed.bind, SBRed.bind,
            SRed.tau, SBRed.tau, SRed.ret, SBRed.ret,
            itreeS.bind_tau, itreeS.bind_bind,
            itreeS.bind_ret_l]
          rfl) ?_
        refine gsim_tau_tgt (k := afterIterTau_t)
          (Hi := by
          simp only [List.getElem?_set_self
            Hstid_tgt_map_length, Option.some.injEq]
          simp only [afterJoin_t, Harg, unwrapU,
            Any.upcast_downcast, schedMask,
            cfunU, itreeS.bind_bind, itreeS.bind_ret_l]
          rw [SRed.bind]
          rw [SBRed.bind]
          unfold SchI.join
          rw [unfold_iterC]
          simp [afterIterTau_t, joinStep, joinTid,
            SRed.bind, SBRed.bind,
            SRed.tau, SBRed.tau, SRed.ret, SBRed.ret,
            itreeS.bind_tau, itreeS.bind_bind,
            itreeS.bind_ret_l]
          rfl) ?_
        repeat rw [List.set_set]
        let afterThs_s : Any.t.{g+1} →
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          fun v =>
            ths0 <- ⇓sb(schedMask)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (unwrapU (E := crisE.{g+1} «Σ»)
                  (X := thpool.{g})
                  (Any.downcast (T := thpool.{g})
                    v))) ;;
            x3 <- ⇓sb(schedMask)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (r <- match ths0[joinTid]? with
                  | none =>
                      Ret (E := crisE.{g+1} «Σ»)
                        (R := Unit ⊕ Option SAny.t.{g})
                        (Sum.inr none)
                  | some (_, some rv) =>
                      Ret (E := crisE.{g+1} «Σ»)
                        (R := Unit ⊕ Option SAny.t.{g})
                        (Sum.inr (some rv))
                  | some (_, none) =>
                      ccallU (E := crisE.{g+1} «Σ»)
                        SchHdr.yield.{g}
                        (ULift.up ()) ;;;
                      Ret (E := crisE.{g+1} «Σ»)
                        (R := Unit ⊕ Option SAny.t.{g})
                        (Sum.inl ()) ;;
                  ITree.on_left r
                    (fun i' : Unit =>
                      iterC joinStep i'))) ;;
            x <- ⇓sb(schedMask)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (Ret (E := crisE.{g+1} «Σ»)
                  (R := Any.t.{g+1})
                  (Any.upcast
                    (T := Option SAny.t.{g}) x3))) ;;
            ktr_s x
        refine gsim_SGet_src (key := SchI.v_ths)
          (k := afterThs_s)
          (prog_s := prog_s (Γ := Γ) (α := α)
            (β := β) (τ := τ) mn msk jobs ctx rs_s)
          (tid_s := stid)
          (st_s := yieldSrcState ths mtid st_ctx)
          (rs_s := rs) (Hin := by
            simp [List.getElem?_set_self
              Hstid_src_map_length, afterThs_s,
              afterIterTau_s, joinStep, schedMask, cgetU,
              SRed.ret, SBRed.ret, itreeS.bind_ret_l,
              itreeS.bind_bind]
            rw [SRed.bind]
            rw [SRed.pg]
            rw [SBRed.bind]
            unfold itreeS.trigger ITree.trigger
            rw [SBRed.vis]
            simp [CFilter.msk_filter_out, msk_real,
              msk_scp, SB.msk_default,
              subevent_pg_cris_eq, SchI.scopes,
              SchI.v_ths, sf, bool_decide_True,
              crisSGet, unwrapU, itreeS.trigger,
              ITree.trigger, SBRed.ret,
              itreeS.bind_bind]
            rw [itreeS.bind_vis]
            conv_rhs => rw [itreeS.bind_vis]
            simp [itreeS.bind_ret_l,
              itreeS.bind_bind, SRed.bind,
              SBRed.bind, SRed.ret, SBRed.ret])
          Hst_src ?_
        rw [List.set_set]
        have Hths_s :
            stateGetDefault
                (yieldSrcState ths mtid st_ctx)
                SchI.v_ths =
              Any.upcast (T := thpool.{g}) ths :=
          yieldSrcState_get_v_ths ths mtid st_ctx
            Hst_src
        rw [Hths_s]
        have Hdown_ths :
            Any.downcast (T := thpool.{g})
              (Any.upcast (T := thpool.{g}) ths) =
                some ths := by
          exact Any.upcast_downcast ths
        let afterThs_t : Any.t.{g+1} →
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          fun v =>
            ths0 <- ⇓sb(schedMask)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (unwrapU (E := crisE.{g+1} «Σ»)
                  (X := thpool.{g})
                  (Any.downcast (T := thpool.{g})
                    v))) ;;
            x3 <- ⇓sb(schedMask)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (r <- match ths0[joinTid]? with
                  | none =>
                      Ret (E := crisE.{g+1} «Σ»)
                        (R := Unit ⊕ Option SAny.t.{g})
                        (Sum.inr none)
                  | some (_, some rv) =>
                      Ret (E := crisE.{g+1} «Σ»)
                        (R := Unit ⊕ Option SAny.t.{g})
                        (Sum.inr (some rv))
                  | some (_, none) =>
                      ccallU (E := crisE.{g+1} «Σ»)
                        SchHdr.yield.{g}
                        (ULift.up ()) ;;;
                      Ret (E := crisE.{g+1} «Σ»)
                        (R := Unit ⊕ Option SAny.t.{g})
                        (Sum.inl ()) ;;
                  ITree.on_left r
                    (fun i' : Unit =>
                      iterC joinStep i'))) ;;
            x <- ⇓sb(schedMask)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (Ret (E := crisE.{g+1} «Σ»)
                  (R := Any.t.{g+1})
                  (Any.upcast
                    (T := Option SAny.t.{g}) x3))) ;;
            ktr_t x
        refine gsim_SGet_tgt (key := SchI.v_ths)
          (k := afterThs_t)
          (prog_t := prog_t (Γ := Γ) (α := α)
            (β := β) (τ := τ) mn msk jobs ctx rs_t)
          (tid_t := stid)
          (st_t := yieldTgtState ths mtid
            st_ctx)
          (rs_t := rt) (Hin := by
            simp [List.getElem?_set_self
              Hstid_tgt_map_length, afterThs_t,
              afterIterTau_t, joinStep, schedMask, cgetU,
              SRed.ret, SBRed.ret, itreeS.bind_ret_l,
              itreeS.bind_bind]
            rw [SRed.bind]
            rw [SRed.pg]
            rw [SBRed.bind]
            unfold itreeS.trigger ITree.trigger
            rw [SBRed.vis]
            simp [CFilter.msk_filter_out, msk_real,
              msk_scp, SB.msk_default,
              subevent_pg_cris_eq, SchI.scopes,
              SchI.v_ths, sf, bool_decide_True,
              crisSGet, unwrapU, itreeS.trigger,
              ITree.trigger, SBRed.ret,
              itreeS.bind_bind]
            rw [itreeS.bind_vis]
            conv_rhs => rw [itreeS.bind_vis]
            simp [itreeS.bind_ret_l,
              itreeS.bind_bind, SRed.bind,
              SBRed.bind, SRed.ret, SBRed.ret])
          Hst_tgt ?_
        rw [List.set_set]
        have Hths_t :
            stateGetDefault
                (yieldTgtState ths mtid st_ctx)
                SchI.v_ths =
              Any.upcast (T := thpool.{g}) ths :=
          yieldTgtState_get_v_ths ths mtid st_ctx Hst_tgt
        rw [Hths_t]
        simp [afterThs_s, afterThs_t, Hdown_ths,
          unwrapU, Any.upcast_downcast, SRed.ret,
          SBRed.ret, itreeS.bind_bind,
          itreeS.bind_ret_l]
        cases Hret : ths[joinTid]? with
        | none =>
            let retv : Any.t.{g+1} :=
              Any.upcast (T := Option SAny.t.{g})
                (none : Option SAny.t.{g})
            have Hrel_new :
                help_rel (Γ := Γ) (α := α) (β := β)
                  (τ := τ) (mn := mn) (msk := msk)
                  jobs (⇓cris (ktr_s retv))
                  (⇓cris (ktr_t retv)) none :=
              Hkont retv
            have Hreqmap_new :
                reqmap_rel
                  (tl.set stid
                    (((⇓cris (ktr_s retv)),
                      (⇓cris (ktr_t retv))), none))
                  reqmap :=
              reqmap_rel_id stid (itr_s, itr_tgt0)
                ((⇓cris (ktr_s retv)),
                  (⇓cris (ktr_t retv))) none tl reqmap
                Htl Hreqmap
            rw [Hdown_ths]
            rw [SRed.ret]
            rw [SBRed.ret]
            rw [itreeS.bind_ret_l]
            rw [SRed.bind]
            rw [SBRed.bind]
            rw [Hret]
            simp [ITree.on_left]
            rw [SRed.ret]
            rw [SBRed.ret]
            rw [itreeS.bind_ret_l]
            rw [SRed.ret]
            rw [SBRed.ret]
            rw [itreeS.bind_ret_l]
            rw [SRed.ret]
            rw [SBRed.ret]
            rw [itreeS.bind_ret_l]
            simp [Hret, retv, SRed.ret, SBRed.ret,
              SRed.bind, SBRed.bind, Red.ret,
              itreeS.bind_bind, itreeS.bind_ret_l,
              ITree.on_left, unwrapU,
              Any.upcast_downcast]
            simpa [afterThs_s, afterThs_t, retv,
              schedMask, joinStep, joinTid, Hdown_ths,
              Hret, unwrapU, Any.upcast_downcast,
              SRed.bind, SBRed.bind, SRed.ret,
              SBRed.ret, Red.ret, itreeS.bind_bind,
              itreeS.bind_ret_l, ITree.on_left]
              using Hcontinue_none rt rs Hres
                (⇓cris (ktr_s retv)) (⇓cris (ktr_t retv))
                Hrel_new Hreqmap_new
        | some th_entry =>
            rcases th_entry with ⟨joined_stid, rv_opt⟩
            cases rv_opt with
            | some rv =>
                let retv : Any.t.{g+1} :=
                  Any.upcast
                    (T := Option SAny.t.{g})
                    (some rv)
                have Hrel_new :
                    help_rel (Γ := Γ) (α := α)
                      (β := β) (τ := τ) (mn := mn)
                      (msk := msk) jobs
                      (⇓cris (ktr_s retv))
                      (⇓cris (ktr_t retv)) none :=
                  Hkont retv
                have Hreqmap_new :
                    reqmap_rel
                      (tl.set stid
                        (((⇓cris (ktr_s retv)),
                          (⇓cris (ktr_t retv))), none))
                      reqmap :=
                  reqmap_rel_id stid (itr_s, itr_tgt0)
                    ((⇓cris (ktr_s retv)),
                      (⇓cris (ktr_t retv))) none tl reqmap
                    Htl Hreqmap
                rw [Hdown_ths]
                rw [SRed.ret]
                rw [SBRed.ret]
                rw [itreeS.bind_ret_l]
                rw [SRed.bind]
                rw [SBRed.bind]
                rw [Hret]
                simp [ITree.on_left]
                rw [SRed.ret]
                rw [SBRed.ret]
                rw [itreeS.bind_ret_l]
                rw [SRed.ret]
                rw [SBRed.ret]
                rw [itreeS.bind_ret_l]
                rw [SRed.ret]
                rw [SBRed.ret]
                rw [itreeS.bind_ret_l]
                simp [Hret, retv, SRed.ret, SBRed.ret,
                  SRed.bind, SBRed.bind, Red.ret,
                  itreeS.bind_bind, itreeS.bind_ret_l,
                  ITree.on_left, unwrapU,
                  Any.upcast_downcast]
                simpa [afterThs_s, afterThs_t, retv,
                  schedMask, joinStep, joinTid, Hdown_ths,
                  Hret, unwrapU, Any.upcast_downcast,
                  SRed.bind, SBRed.bind, SRed.ret,
                  SBRed.ret, Red.ret, itreeS.bind_bind,
                  itreeS.bind_ret_l, ITree.on_left]
                  using Hcontinue_none rt rs Hres
                    (⇓cris (ktr_s retv))
                    (⇓cris (ktr_t retv)) Hrel_new
                    Hreqmap_new
            | none =>
                let callCont_s : Any.t.{g+1} →
                    Citree.{g+1} (crisE.{g+1} «Σ»)
                      Any.t.{g+1} :=
                  fun ret =>
                    x <- ⇓sb(schedMask)
                      (SModTr.trans (Γ := Γ)
                        (α := α) (β := β)
                        (∅ : specmap.{g+1} «Σ»)
                        (_arg' <- unwrapU
                          (E := crisE.{g+1} «Σ»)
                          (X := SchUnit.{g})
                          (Any.downcast
                            (T := SchUnit.{g})
                            ret) ;;
                        x3 <- iterC joinStep () ;;
                        Ret (E := crisE.{g+1} «Σ»)
                          (R := Any.t.{g+1})
                          (Any.upcast
                            (T := Option SAny.t.{g})
                            x3))) ;;
                    ktr_s x
                let callCont_t : Any.t.{g+1} →
                    Citree.{g+1} (crisE.{g+1} «Σ»)
                      Any.t.{g+1} :=
                  fun ret =>
                    x <- ⇓sb(schedMask)
                      (SModTr.trans (Γ := Γ)
                        (α := α) (β := β)
                        (∅ : specmap.{g+1} «Σ»)
                        (_arg' <- unwrapU
                          (E := crisE.{g+1} «Σ»)
                          (X := SchUnit.{g})
                          (Any.downcast
                            (T := SchUnit.{g})
                            ret) ;;
                        x3 <- iterC joinStep () ;;
                        Ret (E := crisE.{g+1} «Σ»)
                          (R := Any.t.{g+1})
                          (Any.upcast
                            (T := Option SAny.t.{g})
                            x3))) ;;
                    ktr_t x
                let rejectCall :
                    Citree.{g+1} (crisE.{g+1} «Σ»)
                      Any.t.{g+1} :=
                  crisTake («Σ» := «Σ»)
                    (EventProp.{g+1} False)
                    (fun h : EventProp.{g+1} False =>
                      False.elim
                        (C := Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          Any.t.{g+1})
                        h.down.down)
                let afterCall_s :
                    Citree.{g+1} (crisE.{g+1} «Σ»)
                      Any.t.{g+1} :=
                  if fn_name SchHdr.yield.{g} ∈ msk then
                    rejectCall
                  else
                    crisCall (fn_name SchHdr.yield.{g})
                      Sch.yieldArg callCont_s
                let afterCall_t :
                    Citree.{g+1} (crisE.{g+1} «Σ»)
                      Any.t.{g+1} :=
                  if fn_name SchHdr.yield.{g} ∈ msk then
                    rejectCall
                  else
                    crisCall (fn_name SchHdr.yield.{g})
                      Sch.yieldArg callCont_t
                have Htid_s_tau2 :
                    ((tl.map
                      (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                        (x.1.1 :
                          lmodThread.{g+1} «Σ»))).set
                      stid
                      (⇓cris (afterThs_s
                        (Any.upcast
                          (T := thpool.{g}) ths))))[stid]? =
                      some (⇓cris (Tau afterCall_s)) := by
                  simp only [List.getElem?_set_self
                    Hstid_src_map_length,
                    Option.some.injEq]
                  simp [afterThs_s, afterCall_s,
                    callCont_s, rejectCall, joinStep,
                    schedMask, Hdown_ths, Hret,
                    unwrapU, Any.upcast_downcast,
                    ccallU, SRed.ret, SBRed.ret,
                    itreeS.bind_bind,
                    itreeS.bind_ret_l]
                  rw [SRed.bind]
                  rw [SRed.call]
                  rw [SBRed.bind]
                  rw [SBRed.tau]
                  rw [show PartialMap.get?
                      (∅ : specmap.{g+1} «Σ»).1
                      (fname.funid
                        (fn_name SchHdr.yield.{g})) =
                        none by
                    exact Iris.Std.lookup_empty]
                  simp only [SModTr.HoareCall]
                  unfold SModTr.triggerCall
                    itreeS.trigger ITree.trigger
                  rw [SBRed.vis]
                  by_cases Hyieldmsk :
                      fn_name SchHdr.yield.{g} ∈ msk
                  · simp [Hyieldmsk,
                      subevent_call_cris_eq,
                      CFilter.msk_filter_out,
                      msk_real, msk_scp, SchI.scopes,
                      SchI.v_ths, SchI.v_tid,
                      SB.msk_default,
                      bool_decide_False,
                      itreeS.bind_tau,
                      itreeS.bind_bind,
                      itreeS.bind_ret_l]
                    rw [false_take_vis_bind_eq_crisTake]
                  · simp [Hyieldmsk,
                      subevent_call_cris_eq,
                      CFilter.msk_filter_out,
                      msk_real, msk_scp, SchI.scopes,
                      SchI.v_ths, SchI.v_tid,
                      SB.msk_default, msk_true,
                      bool_decide_True, crisCall,
                      crisCallCore, itreeS.bind_bind,
                      itreeS.bind_ret_l]
                    rw [itreeS.bind_tau]
                    simp [itreeS.trigger, ITree.trigger,
                      itreeS.bind_vis,
                      itreeS.bind_ret_l,
                      itreeS.bind_bind, unwrapU,
                      ITree.on_left, SRed.bind,
                      SRed.ret, SBRed.bind,
                      SBRed.ret, Sch.yieldArg,
                      subevent_call_cris_eq]
                have Htid_t_tau2 :
                    ((tl.map
                      (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                        (x.1.2 :
                          lmodThread.{g+1} «Σ»))).set
                      stid
                      (⇓cris (afterThs_t
                        (Any.upcast
                          (T := thpool.{g}) ths))))[stid]? =
                      some (⇓cris (Tau afterCall_t)) := by
                  simp only [List.getElem?_set_self
                    Hstid_tgt_map_length,
                    Option.some.injEq]
                  simp [afterThs_t, afterCall_t,
                    callCont_t, rejectCall, joinStep,
                    schedMask, Hdown_ths, Hret,
                    unwrapU, Any.upcast_downcast,
                    ccallU, SRed.ret, SBRed.ret,
                    itreeS.bind_bind,
                    itreeS.bind_ret_l]
                  rw [SRed.bind]
                  rw [SRed.call]
                  rw [SBRed.bind]
                  rw [SBRed.tau]
                  rw [show PartialMap.get?
                      (∅ : specmap.{g+1} «Σ»).1
                      (fname.funid
                        (fn_name SchHdr.yield.{g})) =
                        none by
                    exact Iris.Std.lookup_empty]
                  simp only [SModTr.HoareCall]
                  unfold SModTr.triggerCall
                    itreeS.trigger ITree.trigger
                  rw [SBRed.vis]
                  by_cases Hyieldmsk :
                      fn_name SchHdr.yield.{g} ∈ msk
                  · simp [Hyieldmsk,
                      subevent_call_cris_eq,
                      CFilter.msk_filter_out,
                      msk_real, msk_scp, SchI.scopes,
                      SchI.v_ths, SchI.v_tid,
                      SB.msk_default,
                      bool_decide_False,
                      itreeS.bind_tau,
                      itreeS.bind_bind,
                      itreeS.bind_ret_l]
                    rw [false_take_vis_bind_eq_crisTake]
                  · simp [Hyieldmsk,
                      subevent_call_cris_eq,
                      CFilter.msk_filter_out,
                      msk_real, msk_scp, SchI.scopes,
                      SchI.v_ths, SchI.v_tid,
                      SB.msk_default, msk_true,
                      bool_decide_True, crisCall,
                      crisCallCore, itreeS.bind_bind,
                      itreeS.bind_ret_l]
                    rw [itreeS.bind_tau]
                    simp [itreeS.trigger, ITree.trigger,
                      itreeS.bind_vis,
                      itreeS.bind_ret_l,
                      itreeS.bind_bind, unwrapU,
                      ITree.on_left, SRed.bind,
                      SRed.ret, SBRed.bind,
                      SBRed.ret, Sch.yieldArg,
                      subevent_call_cris_eq]
                refine gsim_tau_src (Hi := by
                  simpa [afterThs_s, Hdown_ths, unwrapU,
                    Any.upcast_downcast, SRed.bind,
                    SBRed.bind, SRed.ret, SBRed.ret,
                    itreeS.bind_bind,
                    itreeS.bind_ret_l, Hret,
                    ITree.on_left] using
                    Htid_s_tau2) ?_
                refine gsim_tau_tgt (Hi := by
                  simpa [afterThs_t, Hdown_ths, unwrapU,
                    Any.upcast_downcast, SRed.bind,
                    SBRed.bind, SRed.ret, SBRed.ret,
                    itreeS.bind_bind,
                    itreeS.bind_ret_l, Hret,
                    ITree.on_left] using
                    Htid_t_tau2) ?_
                repeat rw [List.set_set]
                by_cases Hyieldmsk_call :
                    fn_name SchHdr.yield.{g} ∈ msk
                · have Htid_s_take :
                      ((tl.map
                        (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                          (x.1.1 :
                            lmodThread.{g+1} «Σ»))).set
                        stid (⇓cris afterCall_s))[stid]? =
                        some (⇓cris
                          (crisTake («Σ» := «Σ»)
                            (EventProp.{g+1} False)
                            (fun h :
                              EventProp.{g+1} False =>
                              False.elim
                                (C := Citree.{g+1}
                                  (crisE.{g+1} «Σ»)
                                  Any.t.{g+1})
                                h.down.down))) := by
                    simp [List.getElem?_set_self
                      Hstid_src_map_length, afterCall_s,
                      rejectCall, Hyieldmsk_call]
                  refine gsim_Take_src
                    (X := EventProp.{g+1} False)
                    (k := fun h :
                      EventProp.{g+1} False =>
                      False.elim
                        (C := Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          Any.t.{g+1})
                        h.down.down) (Hi := Htid_s_take)
                    ?_
                  intro h
                  exact False.elim h.down.down
                · have Htid_s_call :
                      ((tl.map
                        (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                          (x.1.1 :
                            lmodThread.{g+1} «Σ»))).set
                        stid (⇓cris afterCall_s))[stid]? =
                        some (⇓cris
                          (crisCall
                            (fn_name SchHdr.yield.{g})
                            Sch.yieldArg
                            callCont_s)) := by
                    simp [List.getElem?_set_self
                      Hstid_src_map_length, afterCall_s,
                      Hyieldmsk_call]
                  have Htid_t_call :
                      ((tl.map
                        (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                          (x.1.2 :
                            lmodThread.{g+1} «Σ»))).set
                        stid (⇓cris afterCall_t))[stid]? =
                        some (⇓cris
                          (crisCall
                            (fn_name SchHdr.yield.{g})
                            Sch.yieldArg
                            callCont_t)) := by
                    simp [List.getElem?_set_self
                      Hstid_tgt_map_length, afterCall_t,
                      Hyieldmsk_call]
                  refine gsim_Call_src (Hi := Htid_s_call)
                    ?_
                  have Hsrc_callThread :
                    callThreadCont
                      (prog_s (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn msk jobs
                        ctx rs_s)
                      stid
                      ((tl.map
                        (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                          (x.1.1 :
                            lmodThread.{g+1} «Σ»))).set
                        stid (⇓cris afterCall_s))
                      (yieldSrcState ths mtid st_ctx,
                        rs)
                      (fn_name SchHdr.yield.{g})
                      Sch.yieldArg callCont_s =
                    interpThread
                      (prog_s (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn msk jobs
                        ctx rs_s)
                      stid
                      (((tl.map
                        (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                          (x.1.1 :
                            lmodThread.{g+1} «Σ»))).set
                        stid (⇓cris afterCall_s)).set stid
                          (ITree.bind
                            ((yield (Γ := Γ)
                              (α := α) (β := β)
                              (τ := τ) msk)
                              Sch.yieldArg)
                            (fun x :
                              lmodThreadRet.{g+1} =>
                              Tau (⇓cris
                                (callCont_s x)))))
                      (yieldSrcState ths mtid st_ctx,
                        rs) := by
                    unfold callThreadCont interpThread
                    rw [prog_s_yield (Γ := Γ)
                      (α := α) (β := β) (τ := τ)
                      (mn := mn) (msk := msk)
                      (jobs := jobs) ctx rs_s WFS]
                    simp [unwrapU, itreeS.bind_ret_l]
                  rw [Hsrc_callThread]
                  refine gsim_Call_tgt (Hi := Htid_t_call)
                    ?_
                  rw [List.set_set]
                  have Htgt_callThread :
                    callThreadCont
                      (prog_t (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn msk jobs
                        ctx rs_t)
                      stid
                      ((tl.map
                        (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                          (x.1.2 :
                            lmodThread.{g+1} «Σ»))).set
                        stid (⇓cris afterCall_t))
                      (yieldTgtState ths mtid
                        st_ctx, rt)
                      (fn_name SchHdr.yield.{g})
                      Sch.yieldArg callCont_t =
                    interpThread
                      (prog_t (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn msk jobs
                        ctx rs_t)
                      stid
                      (((tl.map
                        (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                          (x.1.2 :
                            lmodThread.{g+1} «Σ»))).set
                        stid (⇓cris afterCall_t)).set stid
                          (ITree.bind
                            ((yield (Γ := Γ)
                              (α := α) (β := β)
                              (τ := τ) msk)
                              Sch.yieldArg)
                            (fun x :
                              lmodThreadRet.{g+1} =>
                              Tau (⇓cris
                                (callCont_t x)))))
                      (yieldTgtState ths mtid
                        st_ctx, rt) := by
                    unfold callThreadCont interpThread
                    rw [prog_t_yield (Γ := Γ)
                      (α := α) (β := β) (τ := τ)
                      (mn := mn) (msk := msk)
                      (jobs := jobs) ctx rs_t WF]
                    simp [unwrapU, itreeS.bind_ret_l]
                  rw [Htgt_callThread]
                  repeat rw [List.set_set]
                  let new_s :
                      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                        Any.t.{g+1} :=
                    ITree.bind
                      ((yield (Γ := Γ) (α := α)
                        (β := β) (τ := τ) msk)
                        Sch.yieldArg)
                      (fun x : lmodThreadRet.{g+1} =>
                        Tau (⇓cris (callCont_s x)))
                  let new_t :
                      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                        Any.t.{g+1} :=
                    ITree.bind
                      ((yield (Γ := Γ) (α := α)
                        (β := β) (τ := τ) msk)
                        Sch.yieldArg)
                      (fun x : lmodThreadRet.{g+1} =>
                        Tau (⇓cris (callCont_t x)))
                  have Hnew_rel :
                      help_rel (Γ := Γ) (α := α)
                        (β := β) (τ := τ) (mn := mn)
                        (msk := msk) jobs new_s new_t
                        none := by
                    refine help_rel.help_rel_call
                      (Γ := Γ) (α := α) (β := β)
                      (τ := τ) (mn := mn) (msk := msk)
                      (jobs := jobs) (ctx := ctx)
                      (rs_s := rs_s) (rs_t := rs_t)
                      (fn := fn_name SchHdr.yield.{g})
                      (arg := Sch.yieldArg.{g})
                      (itr_s := new_s) (itr_t := new_t)
                      (ktr_s := fun x =>
                        Tau (callCont_s x))
                      (ktr_t := fun x =>
                        Tau (callCont_t x)) ?_ WF ?_ ?_ ?_
                    · right
                      refine Iris.Std.elem_of_dom_2
                        (x := some
                          (msk_real
                            (msk_scp SchI.scopes
                              msk_true),
                            SModTr.trans_fnsem
                              (Γ := Γ) (α := α)
                              (β := β)
                              (∅ : specmap.{g+1} «Σ»)
                              (none,
                                cfunU
                                  (E := crisE.{g+1} «Σ»)
                                  (fn_type
                                    SchHdr.yield.{g})
                                  (SchI.yield (Γ := Γ)
                                    («Σ» := «Σ»)
                                    (α := α)
                                    (β := β))))) ?_
                      letI : concGS «Σ» :=
                        concInst (Γ := Γ) (α := α)
                          (β := β) (τ := τ)
                      simp [SchI.t, SchI.smod, SMod.to_mod,
                        Mod.fnsems, SMod.fnsems,
                        SMod.fnsem_to_mod, PartialMap.get?,
                        Std.ExtTreeMap.getElem?_map]
                      refine ⟨none,
                        cfunU
                          (E := crisE.{g+1} «Σ»)
                          (fn_type SchHdr.yield.{g})
                          (SchI.yield (Γ := Γ)
                            («Σ» := «Σ») (α := α)
                            (β := β)), ?_, rfl⟩
                      change PartialMap.get?
                          (M := GMap fname)
                          (SchI.fnsems (Γ := Γ)
                            («Σ» := «Σ») (α := α)
                            (β := β))
                          (fname.funid
                            (fn_name SchHdr.yield.{g})) =
                        some (some (msk_real
                          (msk_scp SchI.scopes msk_true),
                          none,
                          cfunU
                            (E := crisE.{g+1} «Σ»)
                            (fn_type SchHdr.yield.{g})
                            (SchI.yield (Γ := Γ)
                              («Σ» := «Σ») (α := α)
                              (β := β))))
                      unfold SchI.fnsems
                      rw [Iris.Std.lookup_insert_ne
                        (by decide),
                        Iris.Std.lookup_insert]
                    · simpa [new_s,
                        prog_s_yield (Γ := Γ)
                          (α := α) (β := β) (τ := τ)
                          (mn := mn) (msk := msk)
                          (jobs := jobs) ctx rs_s WFS,
                        unwrapU, itreeS.bind_ret_l,
                        Red.tau]
                    · simpa [new_t,
                        prog_t_yield (Γ := Γ)
                          (α := α) (β := β) (τ := τ)
                          (mn := mn) (msk := msk)
                          (jobs := jobs) ctx rs_t WF,
                        unwrapU, itreeS.bind_ret_l,
                        Red.tau]
                    · intro ret
                      refine help_rel.help_rel_join
                        (Γ := Γ) (α := α) (β := β)
                        (τ := τ) (mn := mn) (msk := msk)
                        (jobs := jobs)
                        (itr_s := ⇓cris
                          (Tau (callCont_s ret)))
                        (itr_t := ⇓cris
                          (Tau (callCont_t ret)))
                        (arg := ret) (ktr_s := ktr_s)
                        (ktr_t := ktr_t) (tid := joinTid)
                        ?_ ?_ Hkont
                      · simp [join_pend, callCont_t,
                          schedMask, joinStep,
                          helping_join_step_match_order,
                          SBRed.tau,
                          itreeS.bind_tau,
                          itreeS.bind_bind]
                        rfl
                      · simp [join_pend, callCont_s,
                          schedMask, joinStep,
                          helping_join_step_match_order,
                          SBRed.tau,
                          itreeS.bind_tau,
                          itreeS.bind_bind]
                        rfl
                  exact Hcontinue_none rt rs Hres new_s new_t
                    Hnew_rel
                    (reqmap_rel_id stid
                      (itr_s, itr_tgt0) (new_s, new_t)
                      none tl reqmap Htl Hreqmap)

end HelpingOnOff

end
end CRIS
