/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofBeingHelped
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off helper-thread case

Named helper for Rocq HEAD split point line 1847.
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
Rocq HEAD line 1847 `{ (* 4. InProgress helper thread *) }`: locate the helpee through
`reqmap_rel`, simulate helper execution/freezing, and re-enter the invariant.
-/
theorem helping_onoff_case_helper_inprogress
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
    (arg : SAny.t.{g}) (N_helper N_helpee : Option Namespace) (rid : Nat)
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
      tl[stid]? = some ((itr_s, itr_tgt0), some (Sum.inr (rid, (arg, N_helpee)))))
    (Hreqmap : reqmap_rel tl reqmap)
    (Htid_src :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? = some itr_s)
    (Htid_tgt :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? = some itr_tgt0)
    (Hsrc_eq :
      itr_s = ⇓cris (Tau (x <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N_helper ;;;
            Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N_helper ;;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SchUnit.{g}) (ULift.up ()))));;
        ktr_s x)))
    (Htgt_eq :
      itr_tgt0 = helper_inprogress_t (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn jobs N_helper N_helpee arg rid ktr_t)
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
  -- Coq branch `{ (* 4. InProgress helper thread *) ... }`.
  have Hrs : ✓ rs := Hres.1
  have Hr : (Own rs : iProp «Σ») ⊢
      iprop(|==> (Own rt ∗ HelpingResources.HelpAuth reqmap ∗
        HelpingResources.HelpRun reqmap)) := Hres.2
  rw [Hsrc_eq] at Htid_src
  rw [Htgt_eq] at Htid_tgt
  refine gsim_tau_src (Hi := by
    simpa [HelpingOn.scopes, HelpingOff.scopes,
      SBRed.bind, SRed.bind, SRed.tau, SBRed.tau,
      itreeS.bind_tau, itreeS.bind_bind]
      using Htid_src) ?_
  refine gsim_tau_tgt (Hi := by
    simpa [helper_inprogress_t] using Htid_tgt) ?_
  have Hhelper_tag :
      (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        item.2))[stid]? =
        some (some (Sum.inr
          (rid, (arg, N_helpee)))) := by
    rw [List.getElem?_map, Htl]
    rfl
  rcases Hreqmap with
    ⟨Hnodup_reqmap,
      ⟨f, Hf_inj, Hf_some, Hf_match⟩,
      Hreq_lookup, Hreq_pend⟩
  have Hfstid_exists :
      ∃ stid_helpee, f stid = some stid_helpee := by
    exact (Hf_some stid).mpr
      ⟨(rid, (arg, N_helpee)), Hhelper_tag⟩
  rcases Hfstid_exists with ⟨stid_helpee, Hfstid⟩
  have Hhelpee_tag :
      (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        item.2))[stid_helpee]? =
        some (some (Sum.inl (rid,
          help_state.InProgress,
          some (arg, N_helpee)))) :=
    Hf_match stid stid_helpee rid
      (arg, N_helpee) Hfstid Hhelper_tag
  cases hhelpee :
      tl[stid_helpee]? with
  | none =>
      rw [List.getElem?_map, hhelpee] at Hhelpee_tag
      simp at Hhelpee_tag
  | some helpee_item =>
      rcases helpee_item with
        ⟨⟨helpee_s, helpee_t⟩, helpee_tag⟩
      have Hhelpee_lookup :
          tl[stid_helpee]? =
            some ((helpee_s, helpee_t), helpee_tag) :=
        hhelpee
      rw [List.getElem?_map, Hhelpee_lookup] at Hhelpee_tag
      simp at Hhelpee_tag
      subst helpee_tag
      have Hhelpee_tag_lookup :
          (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            item.2))[stid_helpee]? =
            some (some (Sum.inl (rid,
              help_state.InProgress,
              some (arg, N_helpee)))) := by
        rw [List.getElem?_map, Hhelpee_lookup]
        rfl
      have Hstid_helpee_rel :=
        Hlookup stid_helpee helpee_s helpee_t
          (some (Sum.inl (rid,
            help_state.InProgress,
            some (arg, N_helpee))))
          Hhelpee_lookup
      rcases Hstid_helpee_rel with
        ⟨Hhelpee_rel, Hhelpee_active⟩
      rcases Hhelpee_active with
        ⟨mtid_helpee, ro_helpee, Hmtid_helpee⟩
      have Hstid_src_map_length :
          stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 :
              lmodThread.{g+1} «Σ»))).length := by
        simpa [List.length_map] using
          Hstid_cur_length
      have Hstid_tgt_map_length :
          stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 :
              lmodThread.{g+1} «Σ»))).length := by
        simpa [List.length_map] using
          Hstid_cur_length
      let afterHelperAssume_s : Unit →
          Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
        fun _ =>
          x <- ⇓sb(msk_scp (HelpingOn.scopes mn)
            msk_true)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (Ret (E := crisE.{g+1} «Σ»)
                (R := Any.t.{g+1})
                (Any.upcast (T := SchUnit.{g})
                  (ULift.up ())))) ;;
          ktr_s x
      let helperSrcForAssume :
          Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
            Any.t.{g+1} :=
        ⇓cris
          (x <- ⇓sb(msk_scp (HelpingOn.scopes mn)
            msk_true)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (option_Assume (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) N_helper ;;;
              Sch.yield_namespace
                (E := crisE.{g+1} «Σ»)
                («Σ» := «Σ») (α := α) (β := β)
                N_helper)) ;;
          afterHelperAssume_s x)
      let helperSrcNorm :
          Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
            Any.t.{g+1} :=
        ⇓cris
            ((⇓sb(msk_scp (HelpingOn.scopes mn)
              msk_true)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (option_Assume (Γ := Γ)
                  («Σ» := «Σ») (α := α) (β := β)
                  N_helper))) ;;;
            (⇓sb(msk_scp (HelpingOn.scopes mn)
              msk_true)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (Sch.yield_namespace
                  (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β)
                  N_helper))) ;;;
            x <- ⇓sb(msk_scp (HelpingOn.scopes mn)
              msk_true)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (Ret (E := crisE.{g+1} «Σ»)
                  (R := Any.t.{g+1})
                  (Any.upcast (T := SchUnit.{g})
                    (ULift.up ())))) ;;
            ktr_s x)
      have Hhelper_src_norm :
          helperSrcNorm = helperSrcForAssume := by
        simp [helperSrcNorm, helperSrcForAssume,
          afterHelperAssume_s, SRed.bind,
          option_Assume_sred, SBRed.bind,
          SRed.ret, SBRed.ret, itreeS.bind_bind,
          itreeS.bind_ret_l]
      refine gsim_option_Assume_Guarantee_src
        (Γ := Γ) (α := α) (β := β) (τ := τ)
        (r := Bot7) (gp := rr) (N := N_helper)
        (RR := fun ret_src ret_tgt :
          threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2)
        (p_s := smj_top) (p_t := smj_top)
        (st_s := yieldSrcState ths mtid st_ctx)
        (prog_s := prog_s (Γ := Γ) (α := α)
          (β := β) (τ := τ) mn msk jobs ctx rs_s)
        (tid_s := stid)
        (tp_s := ((tl.map
          (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 :
              lmodThread.{g+1} «Σ»))).set stid
          helperSrcNorm))
        (scp := HelpingOn.scopes mn)
        (k_s := afterHelperAssume_s)
        (res := rs) _ ?_ ?_
      · simp [List.getElem?_set_self
          Hstid_src_map_length,
          helperSrcNorm, afterHelperAssume_s,
          option_Assume_sred, SBRed.bind, SRed.bind,
          SRed.ret, SBRed.ret, itreeS.bind_bind,
          itreeS.bind_ret_l]
      · rw [List.set_set]
        let afterCall_s :
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
            x <- ⇓sb(msk_scp (HelpingOn.scopes mn)
              msk_true)
              (option_Assume (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) N_helper ;;;
                SModTr.trans (Γ := Γ) (α := α)
                  (β := β) (∅ : specmap.{g+1} «Σ»)
                  (Sch.yield_namespace
                    (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β)
                    N_helper)) ;;
            afterHelperAssume_s x
        let callCont_s : Any.t.{g+1} →
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          fun _ =>
            x <- ⇓sb(msk_scp (HelpingOn.scopes mn)
              msk_true)
              (option_Assume (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) N_helper ;;;
                SModTr.trans (Γ := Γ) (α := α)
                  (β := β) (∅ : specmap.{g+1} «Σ»)
                  (Sch.yield_namespace
                    (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β)
                    N_helper)) ;;
            afterHelperAssume_s x
        have Htid_s_call :
            ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 :
                lmodThread.{g+1} «Σ»))).set stid
              (⇓cris afterCall_s))[stid]? =
              some (⇓cris
                (crisCall (fn_name SchHdr.yield.{g})
                  Sch.yieldArg callCont_s)) := by
          simp only [List.getElem?_set_self
            Hstid_src_map_length, Option.some.injEq,
            afterCall_s, callCont_s]
          rw [Sch.yieldCall]
        refine gsim_Call_src (Hi := Htid_s_call) ?_
        have Hsrc_callThread :
            callThreadCont
              (prog_s (Γ := Γ) (α := α) (β := β)
                (τ := τ) mn msk jobs ctx rs_s)
              stid
              ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.1 :
                  lmodThread.{g+1} «Σ»))).set stid
                (⇓cris afterCall_s))
              (yieldSrcState ths mtid st_ctx, rs)
              (fn_name SchHdr.yield.{g})
              Sch.yieldArg callCont_s =
            interpThread
              (prog_s (Γ := Γ) (α := α) (β := β)
                (τ := τ) mn msk jobs ctx rs_s)
              stid
              (((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.1 :
                  lmodThread.{g+1} «Σ»))).set stid
                (⇓cris afterCall_s)).set stid
                (ITree.bind
                  ((yield (Γ := Γ) (α := α)
                    (β := β) (τ := τ) msk)
                    Sch.yieldArg)
                  (fun x : lmodThreadRet.{g+1} =>
                    Tau (⇓cris (callCont_s x)))))
              (yieldSrcState ths mtid st_ctx,
                rs) := by
          unfold callThreadCont interpThread
          rw [prog_s_yield (Γ := Γ) (α := α)
            (β := β) (τ := τ) (mn := mn)
            (msk := msk) (jobs := jobs) ctx rs_s WFS]
          simp [unwrapU, itreeS.bind_ret_l]
        rw [Hsrc_callThread]
        rw [List.set_set]
        let yieldAfter_s :
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          x <- ⇓sb(CFilter.msk_filter_out msk
              (msk_real
                (msk_scp SchI.scopes msk_true)))
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (cfunU (E := crisE.{g+1} «Σ»)
                (fn_type SchHdr.yield.{g})
                (SchI.yield (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β))
                Sch.yieldArg)) ;;
          Tau (callCont_s x)
        let tpYieldCall_s :
            List (lmodThread.{g+1} «Σ») :=
          (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 :
              lmodThread.{g+1} «Σ»))).set stid
            (ITree.bind
              ((yield (Γ := Γ) (α := α)
                (β := β) (τ := τ) msk)
                Sch.yieldArg)
              (fun x : lmodThreadRet.{g+1} =>
                Tau (⇓cris (callCont_s x))))
        have Htid_s_yield_tau :
            tpYieldCall_s[stid]? =
              some (⇓cris (Tau yieldAfter_s)) := by
          simp [List.getElem?_set_self
            Hstid_src_map_length, tpYieldCall_s,
            yieldAfter_s, yield, SBRed.tau,
            crisTrans_tau, itreeS.bind_tau,
            itreeS.bind_bind]
          congr
          unfold crisTrans
          rw [Red.bind]
          simp [Red.tau]
        refine gsim_tau_src
          (Hi := Htid_s_yield_tau) ?_
        rw [List.set_set]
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
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := Unit) ()
                else
                  triggerUB (E := crisE.{g+1} «Σ»)
                    (A := Unit)
            | none =>
                triggerUB (E := crisE.{g+1} «Σ»)
                  (A := Unit)) ;;;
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
            x <- ⇓sb(CFilter.msk_filter_out msk
                (msk_real
                  (msk_scp SchI.scopes msk_true)))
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
            Tau (callCont_s x)
        refine gsim_SGet_src (key := SchI.v_ths)
          (k := schedYieldAfterThsAny_s)
          (st_s := yieldSrcState ths mtid st_ctx)
          (rs_s := rs) (Hin := by
            simp [List.getElem?_set_self
              Hstid_src_map_length, yieldAfter_s,
              cfunU, Sch.yieldArg, SchI.yield,
              cgetU, Any.upcast_downcast, unwrapU,
              itreeS.bind_ret_l, itreeS.bind_bind]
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
            rfl)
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
        let afterGetTid_s :
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          x <- ⇓sb(CFilter.msk_filter_out msk
              (msk_real
                (msk_scp SchI.scopes msk_true)))
            (ITree.bind
              (SModTr.HoareGetTid («Σ» := «Σ»)
                (∅ : specmap.{g+1} «Σ»).2 none)
              (fun tid : EventNat.{g+1} =>
                SModTr.trans (Γ := Γ) (α := α)
                  (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (vret <-
                    (mtid0 <- cgetU
                      (E := crisE.{g+1} «Σ»)
                      (T := SchNat.{g}) SchI.v_tid ;;
                    (match ths[mtid0.down]? with
                    | some (stid0, _) =>
                        if stid0 = tid.down then
                          Ret (E := crisE.{g+1} «Σ»)
                            (R := Unit) ()
                        else
                          triggerUB
                            (E := crisE.{g+1} «Σ»)
                            (A := Unit)
                    | none =>
                        triggerUB
                          (E := crisE.{g+1} «Σ»)
                          (A := Unit)) ;;;
                    p <- choose_index (Γ := Γ)
                      («Σ» := «Σ») (α := α) (β := β)
                      ths ;;
                    cput (E := crisE.{g+1} «Σ»)
                      SchI.v_tid
                      (ULift.up p.1 : SchNat.{g}) ;;;
                    trigger (E := callE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      EventUnit.{g+1}
                      (callE.Yield p.2) ;;;
                    Ret (E := crisE.{g+1} «Σ»)
                      (R := SchUnit.{g}) (ULift.up ())) ;;
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := Any.t.{g+1})
                    (Any.upcast (T := SchUnit.{g})
                      vret)))) ;;
          Tau (callCont_s x)
        let tpAfterSGet_s :
            List (lmodThread.{g+1} «Σ») :=
          (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 :
              lmodThread.{g+1} «Σ»))).set stid
            (⇓cris (schedYieldAfterThsAny_s
              (Any.upcast (T := thpool.{g}) ths)))
        have Htid_s_gettid_tau :
            tpAfterSGet_s[stid]? =
              some (⇓cris (Tau afterGetTid_s)) := by
          simp [List.getElem?_set_self
            Hstid_src_map_length, tpAfterSGet_s, Hths_s,
            schedYieldAfterThsAny_s,
            schedYieldAfterThs, Any.upcast_downcast,
            unwrapU, itreeS.bind_ret_l,
            itreeS.bind_bind, afterGetTid_s]
          rw [SRed.bind]
          rw [SRed.gettid]
          simp [SBRed.bind, SBRed.tau,
            itreeS.bind_tau]
        refine gsim_tau_src
          (Hi := Htid_s_gettid_tau) ?_
        rw [List.set_set]
        let afterTid_s (tid : Nat) :
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          x <- ⇓sb(CFilter.msk_filter_out msk
              (msk_real
                (msk_scp SchI.scopes msk_true)))
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (vret <-
                (mtid0 <- cgetU
                  (E := crisE.{g+1} «Σ»)
                  (T := SchNat.{g}) SchI.v_tid ;;
                (match ths[mtid0.down]? with
                | some (stid0, _) =>
                    if stid0 = tid then
                      Ret (E := crisE.{g+1} «Σ»)
                        (R := Unit) ()
                    else
                      triggerUB
                        (E := crisE.{g+1} «Σ»)
                        (A := Unit)
                | none =>
                    triggerUB (E := crisE.{g+1} «Σ»)
                      (A := Unit)) ;;;
                p <- choose_index (Γ := Γ)
                  («Σ» := «Σ») (α := α) (β := β)
                  ths ;;
                cput (E := crisE.{g+1} «Σ»)
                  SchI.v_tid
                  (ULift.up p.1 : SchNat.{g}) ;;;
                trigger (E := callE.{g+1})
                  (F := crisE.{g+1} «Σ»)
                  EventUnit.{g+1}
                  (callE.Yield p.2) ;;;
                Ret (E := crisE.{g+1} «Σ»)
                  (R := SchUnit.{g}) (ULift.up ())) ;;
              Ret (E := crisE.{g+1} «Σ»)
                (R := Any.t.{g+1})
                (Any.upcast (T := SchUnit.{g})
                  vret))) ;;
          Tau (callCont_s x)
        let tpAfterGetTidTau_s :
            List (lmodThread.{g+1} «Σ») :=
          (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 :
              lmodThread.{g+1} «Σ»))).set stid
            (⇓cris afterGetTid_s)
        have Htid_s_gettid :
            tpAfterGetTidTau_s[stid]? =
              some (⇓cris (crisGetTid afterTid_s)) := by
          simp [List.getElem?_set_self
            Hstid_src_map_length, tpAfterGetTidTau_s,
            afterGetTid_s,
            afterTid_s, SRed.gettid,
            SModTr.HoareGetTid,
            SModTr.triggerGetTid, SBRed.bind,
            SBRed.vis, itreeS.bind_tau,
            CFilter.msk_filter_out, msk_real,
            msk_scp, SB.msk_default,
            subevent_call_cris_eq, SchI.scopes,
            itreeS.bind_bind, itreeS.bind_ret_l,
            crisGetTid, crisCallCore, itreeS.trigger,
            ITree.trigger]
          have hmask : msk_true EventNat.{g+1}
              (sum1.inr1 (sum1.inl1 callE.GetTid) :
                crisE.{g+1} «Σ» EventNat.{g+1}) =
              true := rfl
          simp [hmask, SBRed.ret]
        refine gsim_GetTid_src (k := afterTid_s)
          (Hi := Htid_s_gettid) ?_
        rw [List.set_set]
        let afterVtid_s (tid : Nat) :
            Any.t.{g+1} →
              Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
          fun v =>
            x <- ⇓sb(CFilter.msk_filter_out msk
                (msk_real
                  (msk_scp SchI.scopes msk_true)))
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (vret <-
                  (mtid0 <- unwrapU
                    (E := crisE.{g+1} «Σ»)
                    (X := SchNat.{g})
                    (Any.downcast (T := SchNat.{g})
                      v) ;;
                  (match ths[mtid0.down]? with
                  | some (stid0, _) =>
                      if stid0 = tid then
                        Ret (E := crisE.{g+1} «Σ»)
                          (R := Unit) ()
                      else
                        triggerUB
                          (E := crisE.{g+1} «Σ»)
                          (A := Unit)
                  | none =>
                      triggerUB
                        (E := crisE.{g+1} «Σ»)
                        (A := Unit)) ;;;
                  p <- choose_index (Γ := Γ)
                    («Σ» := «Σ») (α := α) (β := β)
                    ths ;;
                  cput (E := crisE.{g+1} «Σ»)
                    SchI.v_tid
                    (ULift.up p.1 : SchNat.{g}) ;;;
                  trigger (E := callE.{g+1})
                    (F := crisE.{g+1} «Σ»)
                    EventUnit.{g+1}
                    (callE.Yield p.2) ;;;
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := SchUnit.{g}) (ULift.up ())) ;;
                Ret (E := crisE.{g+1} «Σ»)
                  (R := Any.t.{g+1})
                  (Any.upcast (T := SchUnit.{g})
                    vret))) ;;
            Tau (callCont_s x)
        have Htid_s_sget :
            (((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 :
                lmodThread.{g+1} «Σ»))).set stid
              (⇓cris (afterTid_s stid))))[stid]? =
              some (⇓cris
                (crisSGet SchI.v_tid
                  (afterVtid_s stid))) := by
          simp [List.getElem?_set_self
            Hstid_src_map_length, afterTid_s,
            afterVtid_s, cgetU, itreeS.bind_bind,
            itreeS.bind_ret_l]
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
            ITree.trigger, SBRed.ret,
            itreeS.bind_bind]
        refine gsim_SGet_src (key := SchI.v_tid)
          (k := afterVtid_s stid)
          (st_s := yieldSrcState ths mtid st_ctx)
          (rs_s := rs) (Hin := Htid_s_sget)
          Hst_src ?_
        rw [List.set_set]
        have Hvtid_s :
            stateGetDefault
                (yieldSrcState ths mtid st_ctx)
                SchI.v_tid =
              Any.upcast (T := SchNat.{g})
                (ULift.up mtid) :=
          yieldSrcState_get_v_tid ths mtid st_ctx
            Hst_src
        rw [Hvtid_s]
        simp [afterVtid_s, Any.upcast_downcast,
          unwrapU, itreeS.bind_ret_l,
          itreeS.bind_bind]
        have Hdown_s :
            Any.downcast (T := SchNat.{g})
              (Any.upcast (T := SchNat.{g})
                (ULift.up mtid : SchNat.{g})) =
              some (ULift.up mtid : SchNat.{g}) := by
          exact Any.upcast_downcast
            (ULift.up mtid : SchNat.{g})
        rw [Hdown_s]
        rw [itreeS.bind_ret_l
          (x := (ULift.up mtid : SchNat.{g}))]
        cases hmtid_s : ths[mtid]? with
        | none =>
            refine gsim_Take_src
              (X := EventProp.{g+1} False)
              (k := fun h : EventProp.{g+1} False =>
                False.elim
                  (C := Citree.{g+1}
                    (crisE.{g+1} «Σ») Any.t.{g+1})
                  h.down.down) (Hi := ?_) ?_
            · simp only [List.getElem?_set_self
                Hstid_src_map_length,
                Option.some.injEq]
              simp [triggerUB, unwrapU,
                impossibleU_bind]
              rw [smod_impossibleU_eq (Γ := Γ)
                (α := α) (β := β)
                (sp := (∅ : specmap.{g+1} «Σ»))]
              rw [sandbox_impossibleU_eq
                (msk := CFilter.msk_filter_out msk
                  (msk_real
                    (msk_scp SchI.scopes msk_true)))]
              rw [impossibleU_bind]
              unfold impossibleU crisTake crisCore
              rfl
            · intro h
              exact False.elim h.down.down
        | some entry =>
            cases entry with
            | mk stid_cur ro_cur =>
                by_cases Hstid_cur : stid_cur = stid
                · subst stid_cur
                  simp [hmtid_s]
                  have Hmtid_helpee' :
                      (List.map Prod.fst ths)[mtid_helpee]? =
                        some stid_helpee := by
                    rw [List.getElem?_map,
                      Hmtid_helpee]
                    rfl
                  let k_chooseIndex_s :
                      chooseIndexPayload.{g} ths →
                        Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          Any.t.{g+1} :=
                    fun p =>
                      x <- ⇓sb(CFilter.msk_filter_out
                          msk
                          (msk_real
                            (msk_scp SchI.scopes
                              msk_true)))
                        (SModTr.trans (Γ := Γ)
                          (α := α) (β := β)
                          (∅ : specmap.{g+1} «Σ»)
                          (vret <-
                            ((cput
                                  (E := crisE.{g+1}
                                    «Σ»)
                                  SchI.v_tid
                                  (ULift.up
                                    p.down.val.1 :
                                    SchNat.{g})
                                : itree
                                    (crisE.{g+1} «Σ»)
                                    Unit) ;;;
                              trigger
                                (E := callE.{g+1})
                                (F := crisE.{g+1} «Σ»)
                                EventUnit.{g+1}
                                (callE.Yield
                                  p.down.val.2) ;;;
                              Ret
                                (E := crisE.{g+1} «Σ»)
                                (R := SchUnit.{g})
                                (ULift.up ())) ;;
                            Ret
                              (E := crisE.{g+1} «Σ»)
                              (R := Any.t.{g+1})
                              (Any.upcast
                                (T := SchUnit.{g})
                                vret))) ;;
                      Tau (callCont_s x)
                  repeat rw [ite_eq_left rfl]
                  refine gsim_Choose_src
                    (X := chooseIndexPayload.{g} ths)
                    (k := k_chooseIndex_s)
                    (Hi := ?_) ?_
                  · simp only [List.getElem?_set_self
                      Hstid_src_map_length,
                      Option.some.injEq]
                    simp only [k_chooseIndex_s,
                      choose_index, crisChoose,
                      crisCore, cput,
                      itreeS.trigger, ITree.trigger,
                      itreeS.bind_bind,
                      itreeS.bind_ret_l]
                    rw [SRed.bind]
                    rw [SRed.vis_coreE]
                    rw [SBRed.bind]
                    rw [SBRed.vis]
                    simp [CFilter.msk_filter_out,
                      msk_real, msk_scp,
                      SB.msk_default,
                      subevent_core_cris_eq,
                      SchI.scopes, bool_decide_True,
                      SRed.ret, SBRed.ret,
                      subevent_pg_cris_eq,
                      SchI.v_tid, sf]
                    rw [itreeS.bind_bind]
                  · refine ⟨ULift.up
                      ⟨(mtid_helpee, stid_helpee),
                        Hmtid_helpee'⟩, ?_⟩
                    rw [List.set_set]
                    let k_afterSPut_s :
                        Unit →
                          Citree.{g+1}
                            (crisE.{g+1} «Σ»)
                            Any.t.{g+1} :=
                      fun _ =>
                        x <- ⇓sb(
                            CFilter.msk_filter_out msk
                              (msk_real
                                (msk_scp SchI.scopes
                                  msk_true)))
                          (SModTr.trans (Γ := Γ)
                            (α := α) (β := β)
                            (∅ : specmap.{g+1} «Σ»)
                            (vret <-
                              ((Ret
                                    (E := crisE.{g+1}
                                      «Σ»)
                                    (R := Unit) ()) ;;;
                                trigger
                                  (E := callE.{g+1})
                                  (F := crisE.{g+1}
                                    «Σ»)
                                  EventUnit.{g+1}
                                  (callE.Yield
                                    stid_helpee) ;;;
                                Ret
                                  (E := crisE.{g+1}
                                    «Σ»)
                                  (R := SchUnit.{g})
                                  (ULift.up ())) ;;
                              Ret
                                (E := crisE.{g+1}
                                  «Σ»)
                                (R := Any.t.{g+1})
                                (Any.upcast
                                  (T := SchUnit.{g})
                                  vret))) ;;
                        Tau (callCont_s x)
                    refine gsim_SPut_src
                      (key := SchI.v_tid)
                      (val := Any.upcast
                        (T := SchNat.{g})
                        (ULift.up mtid_helpee))
                      (k := k_afterSPut_s)
                      (st_s := yieldSrcState ths mtid
                        st_ctx)
                      (rs_s := rs) (Hin := ?_)
                      Hst_src ?_
                    · simp only [List.getElem?_set_self
                        Hstid_src_map_length,
                        Option.some.injEq]
                      simp only [k_chooseIndex_s,
                        k_afterSPut_s, cput, crisSPut,
                        itreeS.trigger, ITree.trigger,
                        itreeS.bind_bind,
                        itreeS.bind_ret_l]
                      rw [SRed.bind]
                      rw [SRed.vis_pgE]
                      simp [SRed.ret, SBRed.bind,
                        SBRed.vis,
                        CFilter.msk_filter_out,
                        msk_real, msk_scp,
                        SB.msk_default,
                        subevent_pg_cris_eq,
                        SchI.scopes, SchI.v_tid, sf,
                        bool_decide_True, SBRed.ret,
                        itreeS.bind_bind]
                    · rw [List.set_set]
                      let afterYield_s :
                          Citree.{g+1}
                            (crisE.{g+1} «Σ»)
                            Any.t.{g+1} :=
                        x <- ⇓sb(
                            CFilter.msk_filter_out msk
                              (msk_real
                                (msk_scp SchI.scopes
                                  msk_true)))
                          (vret <- (ITree.bind
                            (SModTr.triggerYield
                              («Σ» := «Σ»)
                              stid_helpee)
                            (fun _ : EventUnit.{g+1} =>
                              Ret
                                (E := crisE.{g+1}
                                  «Σ»)
                                (R := SchUnit.{g})
                                (ULift.up ()))) ;;
                            Ret
                              (E := crisE.{g+1} «Σ»)
                              (R := Any.t.{g+1})
                              (Any.upcast
                                (T := SchUnit.{g})
                                vret)) ;;
                        Tau (callCont_s x)
                      have Htid_s_afterSPut_tau :
                          ((tl.map
                            (fun x :
                              (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                              (x.1.1 :
                                lmodThread.{g+1}
                                  «Σ»))).set stid
                            (⇓cris
                              (k_afterSPut_s ())))[stid]? =
                            some
                              (⇓cris
                                (Tau afterYield_s)) := by
                        simp [List.getElem?_set_self
                          Hstid_src_map_length,
                          k_afterSPut_s, afterYield_s,
                          SRed.bind, SRed.ret,
                          SRed.yield,
                          SModTr.HoareYield,
                          SBRed.bind, SBRed.tau,
                          itreeS.bind_tau,
                          itreeS.bind_bind,
                          itreeS.bind_ret_l]
                      refine gsim_tau_src
                        (Hi := Htid_s_afterSPut_tau)
                        ?_
                      rw [List.set_set]
                      let k_afterYield_s :
                          Unit →
                            Citree.{g+1}
                              (crisE.{g+1} «Σ»)
                              Any.t.{g+1} :=
                        fun _ => Tau (callCont_s
                          (Any.upcast
                            (T := SchUnit.{g})
                            (ULift.up ())))
                      have Htid_s_yield :
                          ((tl.map
                            (fun x :
                              (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                              (x.1.1 :
                                lmodThread.{g+1}
                                  «Σ»))).set stid
                            (⇓cris afterYield_s))[stid]? =
                            some
                              (⇓cris
                                (crisYield
                                  stid_helpee
                                  k_afterYield_s)) := by
                        simp [List.getElem?_set_self
                          Hstid_src_map_length,
                          afterYield_s,
                          k_afterYield_s,
                          SModTr.triggerYield,
                          crisYield, crisCallCore,
                          itreeS.trigger,
                          ITree.trigger, SBRed.bind,
                          SBRed.vis, SBRed.ret,
                          CFilter.msk_filter_out,
                          msk_real, msk_scp,
                          subevent_call_cris_eq,
                          SchI.scopes, msk_true,
                          SB.msk_default,
                          Bool.true_or,
                          itreeS.bind_bind,
                          itreeS.bind_ret_l]
                      refine gsim_Yield_src
                        (tid_s2 := stid_helpee)
                        (Hi := Htid_s_yield) ?_
                      rw [List.set_set]
                      rw [yieldSrcState_insert_v_tid
                        (ths := ths) (mtid0 := mtid)
                        (mtid1 := mtid_helpee)
                        (st_ctx := st_ctx) Hst_src]
                      simp [k_afterYield_s, callCont_s]
                      have Hstid_ne_helpee :
                          stid ≠ stid_helpee := by
                        intro h
                        subst stid_helpee
                        have Htag_from_lookup :
                            (List.map
                              (fun item :
                                (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                item.2) tl)[stid]? =
                              some (some (Sum.inl
                                (rid,
                                  help_state.InProgress,
                                  some
                                    (arg,
                                      N_helpee)))) := by
                          rw [List.getElem?_map,
                            Hhelpee_lookup]
                          rfl
                        rw [Hhelper_tag] at Htag_from_lookup
                        simp at Htag_from_lookup
                      cases Hhelpee_rel
                      rename_i jobarg ktr_s_helpee
                        ktr_t_helpee Hkont_helpee
                        Htgt_helpee_eq
                        Hsrc_helpee_eq
                      let afterHelpeeTau_s :
                          Citree.{g+1}
                            (crisE.{g+1} «Σ»)
                            Any.t.{g+1} :=
                        ret <- ⇓sb(msk_scp
                          (HelpingOff.scopes mn)
                          msk_true)
                          (option_Assume (Γ := Γ)
                              («Σ» := «Σ») (α := α)
                              (β := β) N_helpee ;;;
                            SModTr.trans (Γ := Γ)
                              (α := α) (β := β)
                              (∅ : specmap.{g+1} «Σ»)
                              (Sch.yield_namespace
                                  (E := crisE.{g+1}
                                    «Σ») («Σ» := «Σ»)
                                  (α := α) (β := β)
                                  N_helpee ;;;
                                ret <- SB.sandbox
                                  (msk_pure
                                    («Σ» := «Σ»))
                                  (jobs arg) ;;
                                ret <- match ret with
                                  | Sum.inl arg1 =>
                                      Tau (ITree.iter
                                        (fun arg =>
                                          Sch.yield_namespace
                                            (E := crisE.{g+1}
                                              «Σ»)
                                            («Σ» := «Σ»)
                                            (α := α)
                                            (β := β)
                                            N_helpee ;;;
                                          SB.sandbox
                                            (msk_pure
                                              («Σ» := «Σ»))
                                            (jobs arg))
                                        arg1)
                                  | Sum.inr ret =>
                                      Ret
                                        (E := crisE.{g+1}
                                          «Σ»)
                                        (R := SAny.t.{g})
                                        ret ;;
                                Sch.yield_namespace
                                  (E := crisE.{g+1}
                                    «Σ») («Σ» := «Σ»)
                                  (α := α) (β := β)
                                  N_helpee ;;;
                                Ret (E := crisE.{g+1}
                                    «Σ»)
                                  (R := SAny.t.{g})
                                  ret)) ;;
                        ktr_s_helpee
                          (Any.upcast (T := SAny.t.{g})
                            ret)
                      refine gsim_tau_src
                        (k := afterHelpeeTau_s)
                        (Hi := by
                        rw [List.getElem?_set_ne
                          Hstid_ne_helpee]
                        rw [List.getElem?_map,
                          Hhelpee_lookup]
                        simp [Hsrc_helpee_eq,
                          helpee_inprogress_s,
                          afterHelpeeTau_s]
                        rfl) ?_
                      let afterAssume_helpee_s : Unit →
                          Citree.{g+1}
                            (crisE.{g+1} «Σ»)
                            Any.t.{g+1} :=
                        fun _ =>
                          ret <- ⇓sb(msk_scp
                            (HelpingOff.scopes mn)
                            msk_true)
                            (SModTr.trans (Γ := Γ)
                              (α := α) (β := β)
                              (∅ : specmap.{g+1} «Σ»)
                              (Sch.yield_namespace
                                  (E := crisE.{g+1}
                                    «Σ») («Σ» := «Σ»)
                                  (α := α) (β := β)
                                  N_helpee ;;;
                                ret <- SB.sandbox
                                  (msk_pure
                                    («Σ» := «Σ»))
                                  (jobs arg) ;;
                                ret <- match ret with
                                  | Sum.inl arg1 =>
                                      Tau (ITree.iter
                                        (fun arg =>
                                          Sch.yield_namespace
                                            (E := crisE.{g+1}
                                              «Σ»)
                                            («Σ» := «Σ»)
                                            (α := α)
                                            (β := β)
                                            N_helpee ;;;
                                          SB.sandbox
                                            (msk_pure
                                              («Σ» := «Σ»))
                                            (jobs arg))
                                        arg1)
                                  | Sum.inr ret =>
                                      Ret
                                        (E := crisE.{g+1}
                                          «Σ»)
                                        (R := SAny.t.{g})
                                        ret ;;
                                Sch.yield_namespace
                                  (E := crisE.{g+1}
                                    «Σ») («Σ» := «Σ»)
                                  (α := α) (β := β)
                                  N_helpee ;;;
                                Ret (E := crisE.{g+1}
                                    «Σ»)
                                  (R := SAny.t.{g})
                                  ret)) ;;
                          ktr_s_helpee
                            (Any.upcast (T := SAny.t.{g})
                              ret)
                      let afterAssume_helper_t : Unit →
                          Citree.{g+1}
                            (crisE.{g+1} «Σ»)
                            Any.t.{g+1} :=
                        fun _ =>
                          ⇓sb(msk_scp
                            (HelpingOff.scopes mn)
                            msk_true)
                            (SModTr.trans (Γ := Γ)
                              (α := α) (β := β)
                              (∅ : specmap.{g+1} «Σ»)
                              (Sch.yield_namespace
                                  (E := crisE.{g+1}
                                    «Σ») («Σ» := «Σ»)
                                  (α := α) (β := β)
                                  N_helpee ;;;
                                ret <- SB.sandbox
                                  (msk_pure
                                    («Σ» := «Σ»))
                                  (jobs arg) ;;
                                ret <- match ret with
                                  | Sum.inl arg1 =>
                                      Tau (ITree.iter
                                        (fun arg =>
                                          Sch.yield_namespace
                                            (E := crisE.{g+1}
                                              «Σ»)
                                            («Σ» := «Σ»)
                                            (α := α)
                                            (β := β)
                                            N_helpee ;;;
                                          SB.sandbox
                                            (msk_pure
                                              («Σ» := «Σ»))
                                            (jobs arg))
                                        arg1)
                                  | Sum.inr ret =>
                                      Ret
                                        (E := crisE.{g+1}
                                          «Σ»)
                                        (R := SAny.t.{g})
                                        ret ;;
                                option_Guarantee
                                  (Γ := Γ) («Σ» := «Σ»)
                                  (α := α) (β := β)
                                  N_helpee ;;;
                                  option_Assume
                                    (Γ := Γ)
                                    («Σ» := «Σ»)
                                    (α := α) (β := β)
                                    N_helper ;;;
                                    trigger
                                      (E := agE.{g+1} «Σ»)
                                      (F := crisE.{g+1} «Σ»)
                                      EventUnit.{g+1}
                                      (agE.Assume
                                        (HelpingResources.HelpDone
                                          rid ret)))) ;;;
                          ktr_t
                            (Any.upcast
                              (T := SchUnit.{g})
                              (ULift.up ()))
                      let current_t :
                          Citree.{g+1}
                            (lmodE.{g+1} (GRAUR «Σ»))
                            Any.t.{g+1} :=
                        ⇓cris
                          (x <- ⇓sb(msk_scp
                            (HelpingOff.scopes mn)
                            msk_true)
                            (option_Assume (Γ := Γ)
                                («Σ» := «Σ»)
                                (α := α) (β := β)
                                N_helpee ;;;
                              SModTr.trans (Γ := Γ)
                                (α := α) (β := β)
                                (∅ : specmap.{g+1}
                                  «Σ»)
                                (Sch.yield_namespace
                                    (E := crisE.{g+1}
                                      «Σ»)
                                    («Σ» := «Σ»)
                                    (α := α) (β := β)
                                    N_helpee ;;;
                                  ret <- SB.sandbox
                                    (msk_pure
                                      («Σ» := «Σ»))
                                    (jobs arg) ;;
                                  ret <- match ret with
                                    | Sum.inl arg1 =>
                                        Tau
                                          (ITree.iter
                                            (fun arg =>
                                              Sch.yield_namespace
                                                (E := crisE.{g+1}
                                                  «Σ»)
                                                («Σ» := «Σ»)
                                                (α := α)
                                                (β := β)
                                                N_helpee ;;;
                                              SB.sandbox
                                                (msk_pure
                                                  («Σ» := «Σ»))
                                                (jobs
                                                  arg))
                                            arg1)
                                    | Sum.inr ret =>
                                        Ret
                                          (E := crisE.{g+1}
                                            «Σ»)
                                          (R := SAny.t.{g})
                                          ret ;;
                                  option_Guarantee
                                    (Γ := Γ)
                                    («Σ» := «Σ»)
                                    (α := α)
                                    (β := β)
                                    N_helpee ;;;
                                    option_Assume
                                      (Γ := Γ)
                                      («Σ» := «Σ»)
                                      (α := α)
                                      (β := β)
                                      N_helper ;;;
                                      trigger
                                        (E := agE.{g+1} «Σ»)
                                        (F := crisE.{g+1} «Σ»)
                                        EventUnit.{g+1}
                                        (agE.Assume
                                          (HelpingResources.HelpDone
                                            rid ret)))) ;;
                            ktr_t
                              (Any.upcast
                                (T := SchUnit.{g})
                                (ULift.up ())))
                      let helperAfterYield_s :
                          Citree.{g+1}
                            (lmodE.{g+1} (GRAUR «Σ»))
                            Any.t.{g+1} :=
                        ⇓cris (Tau
                          (x <- ⇓sb(msk_scp
                              (HelpingOff.scopes mn)
                              msk_true)
                            (option_Assume (Γ := Γ)
                                («Σ» := «Σ»)
                                (α := α) (β := β)
                                N_helper ;;;
                              SModTr.trans (Γ := Γ)
                                (α := α) (β := β)
                                (∅ : specmap.{g+1}
                                  «Σ»)
                                (
                              Sch.yield_namespace
                                (E := crisE.{g+1}
                                  «Σ»)
                                («Σ» := «Σ»)
                                (α := α) (β := β)
                                N_helper)) ;;
                            afterHelperAssume_s x))
                      let srcPoolAfterHelper :
                          List (lmodThread.{g+1}
                            «Σ») :=
                        (tl.map
                          (fun x :
                            (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                            (x.1.1 :
                              lmodThread.{g+1}
                                «Σ»))).set stid
                          helperAfterYield_s
                      have Hstid_helpee_length :
                          stid_helpee < tl.length := by
                        exact
                          (List.getElem?_eq_some_iff.mp
                            Hhelpee_lookup).1
                      have Hstid_helpee_src_map_length :
                          stid_helpee <
                            (tl.map
                              (fun x :
                                (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                (x.1.1 :
                                  lmodThread.{g+1}
                                    «Σ»))).length := by
                        simpa [List.length_map] using
                          Hstid_helpee_length
                      have
                          Hstid_helpee_src_set_length :
                          stid_helpee <
                            srcPoolAfterHelper.length := by
                        simpa [srcPoolAfterHelper,
                          List.length_set] using
                          Hstid_helpee_src_map_length
                      refine gsim_option_Assume_both_view
                        (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) (τ := τ)
                        (r := Bot7) (g := rr)
                        (iprop(HelpingResources.HelpAuth reqmap ∗
                          HelpingResources.HelpRun reqmap) : iProp «Σ»)
                        N_helpee
                        (fun ret_src ret_tgt :
                            threadRet.{g+1} «Σ» =>
                          ret_src.2 = ret_tgt.2)
                        smj_top smj_top
                        (yieldSrcState ths
                          mtid_helpee st_ctx)
                        (yieldTgtState ths mtid st_ctx)
                        (prog_s (Γ := Γ) (α := α)
                          (β := β) (τ := τ)
                          mn msk jobs ctx rs_s)
                        (prog_t (Γ := Γ) (α := α)
                          (β := β) (τ := τ)
                          mn msk jobs ctx rs_t)
                        stid_helpee stid
                        (srcPoolAfterHelper.set
                          stid_helpee
                          (⇓cris afterHelpeeTau_s))
                        ((tl.map
                          (fun x :
                            (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                            (x.1.2 :
                              lmodThread.{g+1}
                                «Σ»))).set stid
                          current_t)
                        (HelpingOff.scopes mn)
                        afterAssume_helpee_s
                        afterAssume_helper_t rt rs ?_ ?_
                        Hrs Hr ?_
                      · simp [List.getElem?_set_self
                          Hstid_helpee_src_set_length,
                          afterHelpeeTau_s,
                          afterAssume_helpee_s,
                          SBRed.bind, SRed.bind,
                          itreeS.bind_bind]
                      · simp [List.getElem?_set_self
                          Hstid_tgt_map_length,
                          current_t,
                          afterAssume_helper_t,
                          SBRed.bind, SRed.bind,
                          itreeS.bind_bind]
                      · intro rt1 rs1 Hrs1 Hr1
                        rw [List.set_set,
                          List.set_set]
                        let afterYield_helpee_s :
                            Citree.{g+1}
                              (crisE.{g+1} «Σ»)
                              Any.t.{g+1} :=
                          ret <- ⇓sb(msk_scp
                            (HelpingOff.scopes mn)
                            msk_true)
                            (SModTr.trans (Γ := Γ)
                              (α := α) (β := β)
                              (∅ : specmap.{g+1} «Σ»)
                              (ret <- SB.sandbox
                                  (msk_pure
                                    («Σ» := «Σ»))
                                  (jobs arg) ;;
                                ret <- match ret with
                                  | Sum.inl arg1 =>
                                      Tau (ITree.iter
                                        (fun arg =>
                                          Sch.yield_namespace
                                            (E := crisE.{g+1}
                                              «Σ»)
                                            («Σ» := «Σ»)
                                            (α := α)
                                            (β := β)
                                            N_helpee ;;;
                                          SB.sandbox
                                            (msk_pure
                                              («Σ» := «Σ»))
                                            (jobs arg))
                                        arg1)
                                  | Sum.inr ret =>
                                      Ret
                                        (E := crisE.{g+1}
                                          «Σ»)
                                        (R := SAny.t.{g})
                                        ret ;;
                                Sch.yield_namespace
                                  (E := crisE.{g+1}
                                    «Σ») («Σ» := «Σ»)
                                  (α := α) (β := β)
                                  N_helpee ;;;
                                Ret (E := crisE.{g+1}
                                    «Σ»)
                                  (R := SAny.t.{g})
                                  ret)) ;;
                          ktr_s_helpee
                            (Any.upcast (T := SAny.t.{g})
                              ret)
                        let afterYield_helper_t :
                            Citree.{g+1}
                              (crisE.{g+1} «Σ»)
                              Any.t.{g+1} :=
                          ⇓sb(msk_scp
                            (HelpingOff.scopes mn)
                            msk_true)
                            (SModTr.trans (Γ := Γ)
                              (α := α) (β := β)
                              (∅ : specmap.{g+1} «Σ»)
                              (ret <- SB.sandbox
                                  (msk_pure
                                    («Σ» := «Σ»))
                                  (jobs arg) ;;
                                ret <- match ret with
                                  | Sum.inl arg1 =>
                                      Tau (ITree.iter
                                        (fun arg =>
                                          Sch.yield_namespace
                                            (E := crisE.{g+1}
                                              «Σ»)
                                            («Σ» := «Σ»)
                                            (α := α)
                                            (β := β)
                                            N_helpee ;;;
                                          SB.sandbox
                                            (msk_pure
                                              («Σ» := «Σ»))
                                            (jobs arg))
                                        arg1)
                                  | Sum.inr ret =>
                                      Ret
                                        (E := crisE.{g+1}
                                          «Σ»)
                                        (R := SAny.t.{g})
                                        ret ;;
                                option_Guarantee
                                  (Γ := Γ) («Σ» := «Σ»)
                                  (α := α) (β := β)
                                  N_helpee ;;;
                                  option_Assume
                                    (Γ := Γ)
                                    («Σ» := «Σ»)
                                    (α := α) (β := β)
                                    N_helper ;;;
                                    trigger
                                      (E := agE.{g+1} «Σ»)
                                      (F := crisE.{g+1} «Σ»)
                                      EventUnit.{g+1}
                                      (agE.Assume
                                        (HelpingResources.HelpDone
                                          rid ret)))) ;;;
                          ktr_t
                            (Any.upcast
                              (T := SchUnit.{g})
                              (ULift.up ()))
                        have Hst_src_helpee :
                            FinMap.map_Forall
                              (fun _ (v :
                                  Option Any.t.{g+1}) =>
                                v.isSome = true)
                              (yieldSrcState ths
                                mtid_helpee st_ctx) := by
                          rw [← yieldSrcState_insert_v_tid
                            (ths := ths) (mtid0 := mtid)
                            (mtid1 := mtid_helpee)
                            (st_ctx := st_ctx)
                            Hst_src]
                          intro k v Hv
                          by_cases hk : SchI.v_tid = k
                          · subst k
                            rw [Iris.Std.lookup_insert]
                              at Hv
                            simp at Hv
                            subst v
                            rfl
                          · rw [Iris.Std.lookup_insert_ne
                              hk] at Hv
                            exact Hst_src k v Hv
                        refine gsim_Yield_tgt (Γ := Γ) («Σ» := «Σ»)
                          (α := α) (β := β) (τ := τ)
                          (mn := mn) (msk := msk)
                          (jobs := jobs) (r := Bot7)
                          (g := rr)
                          (iprop(HelpingResources.HelpAuth reqmap ∗
                            HelpingResources.HelpRun reqmap) : iProp «Σ»)
                          N_helpee
                          (fun ret_src ret_tgt :
                              threadRet.{g+1} «Σ» =>
                            ret_src.2 = ret_tgt.2)
                          smj_top smj_top
                          stid_helpee stid
                          (srcPoolAfterHelper.set
                            stid_helpee
                            (⇓cris
                              (afterAssume_helpee_s ())))
                          ((tl.map
                            (fun x :
                              (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                              (x.1.2 :
                                lmodThread.{g+1}
                                  «Σ»))).set stid
                            (⇓cris
                              (afterAssume_helper_t ())))
                          (HelpingOff.scopes mn)
                          afterYield_helpee_s
                          afterYield_helper_t ctx st_ctx
                          rs_t rs_s ths mtid_helpee mtid rt1 rs1
                          WFS WF Hst_src_helpee
                          Hst_tgt Hrs1 Hr1 ?_ ?_ ?_ ?_
                        · simp [List.getElem?_set_self
                            Hstid_helpee_src_set_length,
                            afterAssume_helpee_s,
                            afterYield_helpee_s,
                            SBRed.bind, SRed.bind,
                            itreeS.bind_bind]
                        · simp [List.getElem?_set_self
                            Hstid_tgt_map_length,
                            afterAssume_helper_t,
                            afterYield_helper_t,
                            SBRed.bind, SRed.bind,
                            itreeS.bind_bind]
                        · exact
                            by
                              rw [List.set_set,
                                List.set_set]
                              let yieldThenJob_s :
                                  Citree.{g+1}
                                    (lmodE.{g+1} (GRAUR «Σ»))
                                    Any.t.{g+1} :=
                                ⇓cris
                                  ((⇓sb(msk_scp
                                    (HelpingOff.scopes
                                      mn) msk_true)
                                    (SModTr.trans
                                      (Γ := Γ)
                                      (α := α)
                                      (β := β)
                                      (∅ :
                                        specmap.{g+1}
                                          «Σ»)
                                      (Sch.yield_namespace
                                        (E := crisE.{g+1}
                                          «Σ»)
                                        («Σ» := «Σ»)
                                        (α := α)
                                        (β := β)
                                        N_helpee))) ;;;
                                  afterYield_helpee_s)
                              let tgtPool :
                                  List
                                    (lmodThread.{g+1}
                                      «Σ») :=
                                tl.map
                                  (fun x :
                                    (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                    (x.1.2 :
                                      lmodThread.{g+1}
                                        «Σ»))
                              refine
                                gsim_yield_namespace_src_none
                                  (Γ := Γ) (α := α)
                                  (β := β) (τ := τ)
                                  (N := N_helpee)
                                  (r := Bot7) (gp := rr)
                                  (RR := fun ret_src
                                      ret_tgt :
                                      threadRet.{g+1}
                                        «Σ» =>
                                    ret_src.2 =
                                      ret_tgt.2)
                                  (p_s := smj_top)
                                  (p_t := smj_top)
                                  (st_s :=
                                    yieldSrcState ths
                                      mtid_helpee
                                      st_ctx)
                                  (prog_s := prog_s
                                    (Γ := Γ) (α := α)
                                    (β := β) (τ := τ)
                                    mn msk jobs ctx rs_s)
                                  (tid_s := stid_helpee)
                                  (tp_s :=
                                    srcPoolAfterHelper.set
                                      stid_helpee
                                      yieldThenJob_s)
                                  (scp :=
                                    HelpingOff.scopes mn)
                                  (cont_s :=
                                    afterYield_helpee_s)
                                  (res := rs1)
                                  (itr_t :=
                                    interpThread
                                      (prog_t (Γ := Γ)
                                        (α := α)
                                        (β := β)
                                        (τ := τ) mn msk
                                        jobs ctx rs_t)
                                      stid
                                      (tgtPool.set stid
                                        (⇓cris
                                          afterYield_helper_t))
                                      (yieldTgtState ths mtid
                                        st_ctx, rt1))
                                  ?_ ?_
                              · simp
                                  [List.getElem?_set_self
                                    Hstid_helpee_src_set_length,
                                    yieldThenJob_s]
                              · rw [List.set_set]
                                let jobK_s_direct
                                    (ret :
                                      SAny.t.{g} ⊕
                                        SAny.t.{g}) :
                                    Citree.{g+1}
                                      (crisE.{g+1}
                                        «Σ»)
                                      Any.t.{g+1} :=
                                  ret' <- ⇓sb(msk_scp
                                    (HelpingOff.scopes
                                      mn) msk_true)
                                    (SModTr.trans
                                      (Γ := Γ)
                                      (α := α)
                                      (β := β)
                                      (∅ :
                                        specmap.{g+1}
                                          «Σ»)
                                      (ret' <-
                                        match ret with
                                        | Sum.inl arg1 =>
                                            Tau
                                              (ITree.iter
                                                (fun arg =>
                                                  Sch.yield_namespace
                                                    (E := crisE.{g+1}
                                                      «Σ»)
                                                    («Σ» := «Σ»)
                                                    (α := α)
                                                    (β := β)
                                                    N_helpee ;;;
                                                  SB.sandbox
                                                    (msk_pure
                                                      («Σ» := «Σ»))
                                                    (jobs
                                                      arg))
                                                arg1)
                                        | Sum.inr ret =>
                                            Ret
                                              (E := crisE.{g+1}
                                                «Σ»)
                                              (R := SAny.t.{g})
                                              ret ;;
                                        Sch.yield_namespace
                                          (E := crisE.{g+1}
                                            «Σ»)
                                          («Σ» := «Σ»)
                                          (α := α)
                                          (β := β)
                                          N_helpee ;;;
                                        Ret
                                          (E := crisE.{g+1}
                                            «Σ»)
                                          (R := SAny.t.{g})
                                          ret')) ;;
                                  ktr_s_helpee
                                    (Any.upcast
                                      (T := SAny.t.{g})
                                      ret')
                                let jobK_t_direct
                                    (ret :
                                      SAny.t.{g} ⊕
                                        SAny.t.{g}) :
                                    Citree.{g+1}
                                      (crisE.{g+1}
                                        «Σ»)
                                      Any.t.{g+1} :=
                                  (⇓sb(msk_scp
                                    (HelpingOff.scopes
                                      mn) msk_true)
                                    (SModTr.trans
                                      (Γ := Γ)
                                      (α := α)
                                      (β := β)
                                      (∅ :
                                        specmap.{g+1}
                                          «Σ»)
                                      (ret1 <-
                                        ITree.on_left ret
                                          (fun arg =>
                                            Tau
                                              (ITree.iter
                                                (fun arg =>
                                                  Sch.yield_namespace
                                                    (E := crisE.{g+1}
                                                      «Σ»)
                                                    («Σ» := «Σ»)
                                                    (α := α)
                                                    (β := β)
                                                    N_helpee ;;;
                                                  SB.sandbox
                                                    (msk_pure
                                                      («Σ» := «Σ»))
                                                    (jobs
                                                      arg))
                                                arg)) ;;
                                        option_Guarantee
                                          (Γ := Γ)
                                          («Σ» := «Σ»)
                                          (α := α)
                                          (β := β)
                                          N_helpee ;;;
                                          option_Assume
                                            (Γ := Γ)
                                            («Σ» := «Σ»)
                                            (α := α)
                                            (β := β)
                                            N_helper ;;;
                                            trigger
                                              (E := agE.{g+1} «Σ»)
                                              (F := crisE.{g+1} «Σ»)
                                              EventUnit.{g+1}
                                              (agE.Assume
                                                (HelpingResources.HelpDone
                                                  rid ret1))))) ;;;
                                    ktr_t
                                      (Any.upcast
                                        (T := SchUnit.{g})
                                        (ULift.up ()))
                                have Hsrc_job_direct :
                                    afterYield_helpee_s =
                                      (x <- ⇓sb(msk_scp
                                        (HelpingOn.scopes
                                          mn) msk_true)
                                        (SModTr.trans
                                          (Γ := Γ)
                                          (α := α)
                                          (β := β)
                                          (∅ :
                                            specmap.{g+1}
                                              «Σ»)
                                          (SB.sandbox
                                            (msk_pure
                                              («Σ» := «Σ»))
                                            (jobs
                                              arg))) ;;
                                        jobK_s_direct x) := by
                                  simp [afterYield_helpee_s,
                                    jobK_s_direct,
                                    HelpingOn.scopes,
                                    HelpingOff.scopes,
                                    SRed.bind,
                                    SRed.ret,
                                    SBRed.bind,
                                    SBRed.ret,
                                    Red.bind,
                                    itreeS.bind_bind,
                                    itreeS.bind_ret_l,
                                    ITree.on_left]
                                have Htgt_job_direct :
                                    afterYield_helper_t =
                                      (x <- ⇓sb(msk_scp
                                        (HelpingOff.scopes
                                          mn) msk_true)
                                        (SModTr.trans
                                          (Γ := Γ)
                                          (α := α)
                                          (β := β)
                                          (∅ :
                                            specmap.{g+1}
                                              «Σ»)
                                          (SB.sandbox
                                            (msk_pure
                                              («Σ» := «Σ»))
                                            (jobs
                                              arg))) ;;
                                        jobK_t_direct x) := by
                                  simp [afterYield_helper_t,
                                    jobK_t_direct,
                                    HelpingOn.scopes,
                                    HelpingOff.scopes,
                                    SRed.bind,
                                    SRed.ret,
                                    SBRed.bind,
                                    SBRed.ret,
                                    Red.bind,
                                    itreeS.bind_bind,
                                    itreeS.bind_ret_l,
                                    ITree.on_left]
                                  congr
                                  funext _
                                  congr
                                  rename_i ret
                                  cases ret <;> rfl
                                rw [Hsrc_job_direct,
                                  Htgt_job_direct]
                                refine GSimAux.gsim_flag
                                  (p_s1 := smj_bot)
                                  (p_t1 := smj_bot)
                                  (p_s := smj_top)
                                  (p_t := smj_top)
                                  (smj_le_bot smj_top)
                                  (smj_le_bot smj_top)
                                  ?_
                                refine gsim_jobs_both_view
                                  (Γ := Γ) («Σ» := «Σ») (α := α)
                                  (β := β) (τ := τ)
                                  (r := Bot7) (g := rr)
                                  (iprop(HelpingResources.HelpAuth reqmap ∗
                                    HelpingResources.HelpRun reqmap) : iProp «Σ»)
                                  (job := jobs arg)
                                  (RR := fun ret_src
                                      ret_tgt :
                                      threadRet.{g+1}
                                        «Σ» =>
                                    ret_src.2 =
                                      ret_tgt.2)
                                  (st_s :=
                                    yieldSrcState ths
                                      mtid_helpee
                                      st_ctx)
                                  (st_t :=
                                    yieldTgtState ths mtid
                                      st_ctx)
                                  (prog_s := prog_s
                                    (Γ := Γ) (α := α)
                                    (β := β) (τ := τ)
                                    mn msk jobs ctx rs_s)
                                  (prog_t := prog_t
                                    (Γ := Γ) (α := α)
                                    (β := β) (τ := τ)
                                    mn msk jobs ctx rs_t)
                                  (tid_s := stid_helpee)
                                  (tid_t := stid)
                                  (tp_s :=
                                    srcPoolAfterHelper)
                                  (tp_t := tgtPool)
                                  (sp := (∅ :
                                    specmap.{g+1}
                                      «Σ»))
                                  (k_s :=
                                    jobK_s_direct)
                                  (k_t :=
                                    jobK_t_direct)
                                  (res_t := rt1)
                                  (res_s := rs1)
                                  (mn := mn)
                                  Hstid_helpee_src_set_length
                                  Hstid_tgt_map_length
                                  Hrs1 Hr1 ?_
                                intro rt2 rs2 ret Hrs2 Hr2
                                let progS :
                                    lmodProg.{g+1} «Σ» :=
                                  prog_s (Γ := Γ) (α := α)
                                    (β := β) (τ := τ) mn msk
                                    jobs ctx rs_s
                                let progT :
                                    lmodProg.{g+1} «Σ» :=
                                  prog_t (Γ := Γ) (α := α)
                                    (β := β) (τ := τ) mn msk
                                    jobs ctx rs_t
                                have Hfinish_done :
                                    ∀ (gp :
                                        GSimRel.{g+1,g+2,g+2}),
                                      rr <7== gp →
                                        ∀ (rtj rsj :
                                            GRAUR «Σ»)
                                          (retd :
                                            SAny.t.{g}),
                                          ✓ rsj →
                                          ((Own rsj : iProp «Σ») ⊢
                                            iprop(|==> (Own rtj ∗
                                              HelpingResources.HelpAuth reqmap ∗
                                              HelpingResources.HelpRun reqmap))) →
                                            gpaco7
                                              (@_gsim.{g+1,g+2,g+2})
                                              (cpn7
                                                (@_gsim.{g+1,g+2,g+2}))
                                              Bot7 gp
                                              (threadRet.{g+1}
                                                «Σ»)
                                              (threadRet.{g+1}
                                                «Σ»)
                                              (fun ret_src
                                                  ret_tgt :
                                                  threadRet.{g+1}
                                                    «Σ» =>
                                                ret_src.2 =
                                                  ret_tgt.2)
                                              smj_bot
                                              smj_bot
                                              (interpThread
                                                progS
                                                stid_helpee
                                                (srcPoolAfterHelper.set
                                                  stid_helpee
                                                  (⇓cris
                                                    (jobK_s_direct
                                                      (Sum.inr
                                                        retd))))
                                                (yieldSrcState
                                                  ths
                                                  mtid_helpee
                                                  st_ctx,
                                                  rsj))
                                              (interpThread
                                                progT stid
                                                (tgtPool.set
                                                  stid
                                                  (⇓cris
                                                    (jobK_t_direct
                                                      (Sum.inr
                                                      retd))))
                                                (yieldTgtState
                                                  ths mtid
                                                  st_ctx,
                                                  rtj)) := by
                                  intro gp LEgp rtj rsj retd Hrsj Hrj
                                  have HtpT_len :
                                      stid < tgtPool.length := by
                                    simpa [tgtPool] using
                                      Hstid_tgt_map_length
                                  let cont_helpee_done_s :
                                      Citree.{g+1}
                                        (crisE.{g+1}
                                          «Σ»)
                                        Any.t.{g+1} :=
                                    ktr_s_helpee
                                      (Any.upcast
                                        (T := SAny.t.{g})
                                        retd)
                                  have Hsrc_done :
                                      (srcPoolAfterHelper.set
                                        stid_helpee
                                        (⇓cris
                                          (jobK_s_direct
                                            (Sum.inr
                                              retd))))[stid_helpee]? =
                                        some (⇓cris
                                          ((⇓sb(msk_scp
                                            (HelpingOff.scopes
                                              mn)
                                            msk_true)
                                            (SModTr.trans
                                              (Γ := Γ)
                                              (α := α)
                                              (β := β)
                                              (∅ :
                                                specmap.{g+1}
                                                  «Σ»)
                                              (Sch.yield_namespace
                                                (E :=
                                                  crisE.{g+1}
                                                    «Σ»)
                                                («Σ» := «Σ»)
                                                (α := α)
                                                (β := β)
                                                N_helpee))) ;;;
                                            cont_helpee_done_s)) := by
                                    simp
                                      [List.getElem?_set_self
                                        Hstid_helpee_src_set_length,
                                        jobK_s_direct,
                                        cont_helpee_done_s,
                                        SRed.bind,
                                        SRed.ret,
                                        SBRed.bind,
                                        SBRed.ret,
                                        itreeS.bind_bind,
                                        itreeS.bind_ret_l]
                                  rw [yield_namespace_unfold]
                                    at Hsrc_done
                                  let yieldBody :
                                      itree
                                        (crisE.{g+1}
                                          «Σ») Unit :=
                                    b <- Sch.choose_optbool
                                      (E := crisE.{g+1}
                                        «Σ») ;;
                                    match b.down with
                                    | none =>
                                        Ret
                                          (E :=
                                            crisE.{g+1}
                                              «Σ»)
                                          (R := Unit) ()
                                    | some false =>
                                        Sch.yield_namespace
                                          (E :=
                                            crisE.{g+1}
                                              «Σ»)
                                          («Σ» := «Σ»)
                                          (α := α)
                                          (β := β)
                                          N_helpee
                                    | some true =>
                                        option_Guarantee
                                          (Γ := Γ)
                                          («Σ» := «Σ»)
                                          (α := α)
                                          (β := β)
                                          N_helpee ;;;
                                        Sch.yieldCall
                                          (E :=
                                            crisE.{g+1}
                                              «Σ») ;;;
                                        option_Assume
                                          (Γ := Γ)
                                          («Σ» := «Σ»)
                                          (α := α)
                                          (β := β)
                                          N_helpee ;;;
                                        Sch.yield_namespace
                                          (E :=
                                            crisE.{g+1}
                                              «Σ»)
                                          («Σ» := «Σ»)
                                          (α := α)
                                          (β := β)
                                          N_helpee
                                  let afterTau_done_s :
                                      Citree.{g+1}
                                        (crisE.{g+1}
                                          «Σ»)
                                        Any.t.{g+1} :=
                                    ⇓sb(msk_scp
                                      (HelpingOff.scopes mn)
                                      msk_true)
                                      (SModTr.trans
                                        (Γ := Γ)
                                        (α := α)
                                        (β := β)
                                        (∅ :
                                          specmap.{g+1}
                                            «Σ»)
                                        yieldBody) ;;;
                                    cont_helpee_done_s
                                  have Htid_tau_done_s :
                                      (srcPoolAfterHelper.set
                                        stid_helpee
                                        (⇓cris
                                          (jobK_s_direct
                                            (Sum.inr
                                              retd))))[stid_helpee]? =
                                        some
                                          (⇓cris
                                            (Tau
                                              afterTau_done_s)) := by
                                    simpa only
                                      [SRed.tau,
                                        SBRed.tau,
                                        itreeS.bind_tau,
                                        yieldBody,
                                        afterTau_done_s]
                                      using! Hsrc_done
                                  refine gsim_tau_src
                                    (k := afterTau_done_s)
                                    (Hi :=
                                      Htid_tau_done_s)
                                    ?_
                                  rw [List.set_set]
                                  let k_choose_done_s
                                      (b :
                                        SchOptBool.{g+1}) :
                                      Citree.{g+1}
                                        (crisE.{g+1}
                                          «Σ»)
                                        Any.t.{g+1} :=
                                    ⇓sb(msk_scp
                                      (HelpingOff.scopes mn)
                                      msk_true)
                                      (SModTr.trans
                                        (Γ := Γ)
                                        (α := α)
                                        (β := β)
                                        (∅ :
                                          specmap.{g+1}
                                            «Σ»)
                                        (match b.down with
                                        | none =>
                                            Ret
                                              (E :=
                                                crisE.{g+1}
                                                  «Σ»)
                                              (R := Unit)
                                              ()
                                        | some false =>
                                            Sch.yield_namespace
                                              (E :=
                                                crisE.{g+1}
                                                  «Σ»)
                                              («Σ» := «Σ»)
                                              (α := α)
                                              (β := β)
                                              N_helpee
                                        | some true =>
                                            option_Guarantee
                                              (Γ := Γ)
                                              («Σ» := «Σ»)
                                              (α := α)
                                              (β := β)
                                              N_helpee ;;;
                                            Sch.yieldCall
                                              (E :=
                                                crisE.{g+1}
                                                  «Σ») ;;;
                                            option_Assume
                                              (Γ := Γ)
                                              («Σ» := «Σ»)
                                              (α := α)
                                              (β := β)
                                              N_helpee ;;;
                                            Sch.yield_namespace
                                              (E :=
                                                crisE.{g+1}
                                                  «Σ»)
                                              («Σ» := «Σ»)
                                              (α := α)
                                              (β := β)
                                              N_helpee)) ;;;
                                    cont_helpee_done_s
                                  have Htid_choose_done_s :
                                      (srcPoolAfterHelper.set
                                        stid_helpee
                                        (⇓cris
                                          afterTau_done_s))[stid_helpee]? =
                                        some (⇓cris
                                          (crisChoose
                                            SchOptBool.{g+1}
                                            k_choose_done_s)) := by
                                    simp only
                                      [List.getElem?_set_self
                                        Hstid_helpee_src_set_length,
                                        Option.some.injEq,
                                        afterTau_done_s,
                                        yieldBody,
                                        k_choose_done_s,
                                        Sch.choose_optbool,
                                        itreeS.trigger,
                                        ITree.trigger]
                                    rw [SRed.bind]
                                    rw [SRed.vis_coreE]
                                    rw [SBRed.bind]
                                    rw [SBRed.vis]
                                    simp only
                                      [subevent_core_cris_eq,
                                        msk_scp,
                                        msk_true,
                                        SB.msk_default,
                                        Bool.true_or,
                                        Bool.cond_true,
                                        crisChoose,
                                        crisCore,
                                        SRed.ret,
                                        SBRed.ret,
                                        itreeS.bind_bind,
                                        itreeS.bind_ret_l]
                                    rfl
                                  refine gsim_Choose_src
                                    (X :=
                                      SchOptBool.{g+1})
                                    (k :=
                                      k_choose_done_s)
                                    (Hi :=
                                      Htid_choose_done_s)
                                    ?_
                                  refine ⟨ULift.up
                                    (some true :
                                      Option Bool), ?_⟩
                                  rw [List.set_set]
                                  let afterGuarantee_s :
                                      Unit →
                                        Citree.{g+1}
                                          (crisE.{g+1}
                                            «Σ»)
                                          Any.t.{g+1} :=
                                    fun _ =>
                                      x <- ⇓sb(msk_scp
                                        (HelpingOff.scopes
                                          mn) msk_true)
                                        (SModTr.trans
                                          (Γ := Γ)
                                          (α := α)
                                          (β := β)
                                          (∅ :
                                            specmap.{g+1}
                                              «Σ»)
                                          (Sch.yieldCall
                                            (E :=
                                              crisE.{g+1}
                                                «Σ») ;;;
                                          option_Assume
                                            (Γ := Γ)
                                            («Σ» := «Σ»)
                                            (α := α)
                                            (β := β)
                                            N_helpee ;;;
                                          Sch.yield_namespace
                                            (E :=
                                              crisE.{g+1}
                                                «Σ»)
                                            («Σ» := «Σ»)
                                            (α := α)
                                            (β := β)
                                            N_helpee)) ;;
                                      cont_helpee_done_s
                                  let afterGuarantee_t :
                                      Unit →
                                        Citree.{g+1}
                                          (crisE.{g+1}
                                            «Σ»)
                                          Any.t.{g+1} :=
                                    fun _ =>
                                      x <- ⇓sb(msk_scp
                                        (HelpingOff.scopes
                                          mn) msk_true)
                                        (SModTr.trans
                                          (Γ := Γ)
                                          (α := α)
                                          (β := β)
                                          (∅ :
                                            specmap.{g+1}
                                              «Σ»)
                                          (option_Assume
                                            (Γ := Γ)
                                            («Σ» := «Σ»)
                                            (α := α)
                                            (β := β)
                                            N_helper ;;;
                                          trigger
                                            (E := agE.{g+1} «Σ»)
                                            (F := crisE.{g+1} «Σ»)
                                            EventUnit.{g+1}
                                            (agE.Assume
                                              (HelpingResources.HelpDone
                                                rid retd)) ;;;
                                          Ret
                                            (E :=
                                              crisE.{g+1}
                                                «Σ»)
                                            (R :=
                                              Any.t.{g+1})
                                            (Any.upcast
                                              (T :=
                                                SchUnit.{g})
                                              (ULift.up
                                                ())))) ;;
                                      ktr_t x
                                  refine
                                    gsim_option_Guarantee_both_view
                                      (Γ := Γ) («Σ» := «Σ»)
                                      (α := α)
                                      (β := β)
                                      (τ := τ)
                                      (r := Bot7)
                                      (g := gp)
                                      (iprop(HelpingResources.HelpAuth reqmap ∗
                                        HelpingResources.HelpRun reqmap) : iProp «Σ»)
                                      N_helpee
                                      (fun ret_src
                                          ret_tgt :
                                          threadRet.{g+1}
                                            «Σ» =>
                                        ret_src.2 =
                                          ret_tgt.2)
                                      smj_top smj_bot
                                      (yieldSrcState ths
                                        mtid_helpee
                                        st_ctx)
                                      (yieldTgtState ths mtid
                                        st_ctx)
                                      progS progT
                                      stid_helpee stid
                                      (srcPoolAfterHelper.set
                                        stid_helpee
                                        (⇓cris
                                          (k_choose_done_s
                                            (ULift.up
                                              (some true :
                                                Option Bool)))))
                                      (tgtPool.set stid
                                        (⇓cris
                                          (jobK_t_direct
                                            (Sum.inr
                                              retd))))
                                      (HelpingOff.scopes mn)
                                      afterGuarantee_s
                                      afterGuarantee_t
                                      rtj rsj ?_ ?_ Hrsj Hrj
                                      ?_
                                  · simp
                                      [List.getElem?_set_self
                                        Hstid_helpee_src_set_length,
                                        k_choose_done_s,
                                        afterGuarantee_s,
                                        SRed.bind,
                                        option_Guarantee_sred,
                                        SBRed.bind,
                                        itreeS.bind_bind]
                                  · simp
                                      [List.getElem?_set_self
                                        HtpT_len,
                                        jobK_t_direct,
                                        afterGuarantee_t,
                                        SRed.bind,
                                        SRed.ret,
                                        option_Guarantee_sred,
                                        SBRed.bind,
                                        SBRed.ret,
                                        itreeS.bind_bind,
                                        itreeS.bind_ret_l,
                                        ITree.on_left]
                                  · intro rt3 rs3 Hrs3 Hr3
                                    rw [List.set_set,
                                      List.set_set]
                                    let callCont_helpee_s :
                                        Any.t.{g+1} →
                                          Citree.{g+1}
                                            (crisE.{g+1}
                                              «Σ»)
                                            Any.t.{g+1} :=
                                      fun _ =>
                                        x <- ⇓sb(msk_scp
                                          (HelpingOff.scopes
                                            mn) msk_true)
                                          (option_Assume
                                            (Γ := Γ)
                                            («Σ» := «Σ»)
                                            (α := α)
                                            (β := β)
                                            N_helpee ;;;
                                          SModTr.trans
                                            (Γ := Γ)
                                            (α := α)
                                            (β := β)
                                            (∅ :
                                              specmap.{g+1}
                                                «Σ»)
                                            (Sch.yield_namespace
                                              (E :=
                                                crisE.{g+1}
                                                  «Σ»)
                                              («Σ» := «Σ»)
                                              (α := α)
                                              (β := β)
                                              N_helpee)) ;;
                                        cont_helpee_done_s
                                    let afterCall_helpee_s :
                                        Citree.{g+1}
                                          (crisE.{g+1}
                                            «Σ»)
                                          Any.t.{g+1} :=
                                      Sch.yieldCall
                                        (E := crisE.{g+1}
                                          «Σ») ;;;
                                      callCont_helpee_s
                                        (Any.upcast
                                          (T :=
                                            SchUnit.{g})
                                          (ULift.up ()))
                                    have Htid_tau_call_s :
                                        (srcPoolAfterHelper.set
                                          stid_helpee
                                          (⇓cris
                                            (afterGuarantee_s
                                              ())))[stid_helpee]? =
                                          some
                                            (⇓cris
                                              (Tau
                                                afterCall_helpee_s)) := by
                                      simp only
                                        [List.getElem?_set_self
                                          Hstid_helpee_src_set_length,
                                          Option.some.injEq,
                                          afterGuarantee_s,
                                          afterCall_helpee_s,
                                          callCont_helpee_s]
                                      rw [SRed.bind]
                                      rw [Sch.yieldCall]
                                      rw [SRed.call]
                                      rw [SBRed.bind]
                                      rw [SBRed.tau]
                                      rw [itreeS.bind_tau]
                                      rw [show PartialMap.get?
                                          (∅ :
                                            specmap.{g+1}
                                              «Σ»).1
                                          (fname.funid
                                            (fn_name
                                              SchHdr.yield.{g})) =
                                          none by
                                        exact
                                          Iris.Std.lookup_empty]
                                      simp only
                                        [SModTr.HoareCall]
                                      unfold
                                        SModTr.triggerCall
                                        itreeS.trigger
                                        ITree.trigger
                                      rw [SBRed.vis]
                                      rw [itreeS.bind_tau]
                                      simp only
                                        [subevent_call_cris_eq,
                                          msk_scp,
                                          msk_true,
                                          SB.msk_default,
                                          Bool.true_or,
                                          Bool.cond_true,
                                          SRed.bind,
                                          option_Assume_sred,
                                          SBRed.ret,
                                          itreeS.bind_bind]
                                    refine gsim_tau_src
                                      (k :=
                                        afterCall_helpee_s)
                                      (Hi :=
                                        Htid_tau_call_s)
                                      ?_
                                    rw [List.set_set]
                                    have Htid_call_helpee_s :
                                        (srcPoolAfterHelper.set
                                          stid_helpee
                                          (⇓cris
                                            afterCall_helpee_s))[stid_helpee]? =
                                          some (⇓cris
                                            (crisCall
                                              (fn_name
                                                SchHdr.yield.{g})
                                              Sch.yieldArg
                                              callCont_helpee_s)) := by
                                      simp only
                                        [List.getElem?_set_self
                                          Hstid_helpee_src_set_length,
                                          Option.some.injEq,
                                          afterCall_helpee_s,
                                          callCont_helpee_s]
                                      rw [Sch.yieldCall]
                                    refine gsim_Call_src
                                      (Hi :=
                                        Htid_call_helpee_s)
                                      ?_
                                    have Hsrc_callThread_helpee :
                                        callThreadCont
                                          progS
                                          stid_helpee
                                          (srcPoolAfterHelper.set
                                            stid_helpee
                                            (⇓cris
                                              afterCall_helpee_s))
                                          (yieldSrcState
                                            ths
                                            mtid_helpee
                                            st_ctx,
                                            rs3)
                                          (fn_name
                                            SchHdr.yield.{g})
                                          Sch.yieldArg
                                          callCont_helpee_s =
                                          interpThread
                                            progS
                                            stid_helpee
                                            ((srcPoolAfterHelper.set
                                              stid_helpee
                                              (⇓cris
                                                afterCall_helpee_s)).set
                                              stid_helpee
                                              (ITree.bind
                                                ((yield
                                                  (Γ := Γ)
                                                  (α := α)
                                                  (β := β)
                                                  (τ := τ)
                                                  msk)
                                                  Sch.yieldArg)
                                                (fun x :
                                                  lmodThreadRet.{g+1} =>
                                                  Tau
                                                    (⇓cris
                                                      (callCont_helpee_s
                                                        x)))))
                                            (yieldSrcState
                                              ths
                                              mtid_helpee
                                              st_ctx,
                                              rs3) := by
                                      unfold callThreadCont
                                        interpThread
                                      dsimp [progS]
                                      rw [prog_s_yield
                                        (Γ := Γ)
                                        (α := α)
                                        (β := β)
                                        (τ := τ)
                                        (mn := mn)
                                        (msk := msk)
                                        (jobs := jobs)
                                        ctx rs_s WFS]
                                      simp [unwrapU,
                                        itreeS.bind_ret_l]
                                    rw [Hsrc_callThread_helpee]
                                    rw [List.set_set]
                                    let yieldAfter_helpee_s :
                                        Citree.{g+1}
                                          (crisE.{g+1}
                                            «Σ»)
                                          Any.t.{g+1} :=
                                      x <- ⇓sb(
                                          CFilter.msk_filter_out
                                            msk
                                            (msk_real
                                              (msk_scp
                                                SchI.scopes
                                                msk_true)))
                                        (SModTr.trans
                                          (Γ := Γ)
                                          (α := α)
                                          (β := β)
                                          (∅ :
                                            specmap.{g+1}
                                              «Σ»)
                                          (cfunU
                                            (E :=
                                              crisE.{g+1}
                                                «Σ»)
                                            (fn_type
                                              SchHdr.yield.{g})
                                            (SchI.yield
                                              (Γ := Γ)
                                              («Σ» := «Σ»)
                                              (α := α)
                                              (β := β))
                                            Sch.yieldArg)) ;;
                                      Tau
                                        (callCont_helpee_s
                                          x)
                                    have Htid_yield_tau_helpee :
                                        (srcPoolAfterHelper.set
                                          stid_helpee
                                          (ITree.bind
                                            ((yield
                                              (Γ := Γ)
                                              (α := α)
                                              (β := β)
                                              (τ := τ)
                                              msk)
                                              Sch.yieldArg)
                                            (fun x :
                                              lmodThreadRet.{g+1} =>
                                              Tau
                                                (⇓cris
                                                  (callCont_helpee_s
                                                    x)))))[stid_helpee]? =
                                          some
                                            (⇓cris
                                              (Tau
                                                yieldAfter_helpee_s)) := by
                                      simp
                                        [List.getElem?_set_self
                                          Hstid_helpee_src_set_length,
                                          yieldAfter_helpee_s,
                                          yield,
                                          SBRed.tau,
                                          crisTrans_tau,
                                          itreeS.bind_tau,
                                          itreeS.bind_bind]
                                      congr
                                      unfold crisTrans
                                      rw [Red.bind]
                                      simp [Red.tau]
                                    refine gsim_tau_src
                                      (Hi :=
                                        Htid_yield_tau_helpee)
                                      ?_
                                    rw [List.set_set]
                                    let schedYieldAfterThs_helpee :
                                        thpool.{g} →
                                          itree
                                            (crisE.{g+1}
                                              «Σ»)
                                            SchUnit.{g} :=
                                      fun ths0 =>
                                        tid <- trigger
                                          (E := callE.{g+1})
                                          (F :=
                                            crisE.{g+1}
                                              «Σ»)
                                          EventNat.{g+1}
                                          callE.GetTid ;;
                                        mtid0 <- cgetU
                                          (E :=
                                            crisE.{g+1}
                                              «Σ»)
                                          (T :=
                                            SchNat.{g})
                                          SchI.v_tid ;;
                                        (match ths0[mtid0.down]? with
                                        | some (stid0, _) =>
                                            if stid0 =
                                                tid.down then
                                              Ret
                                                (E :=
                                                  crisE.{g+1}
                                                    «Σ»)
                                                (R := Unit)
                                                ()
                                            else
                                              triggerUB
                                                (E :=
                                                  crisE.{g+1}
                                                    «Σ»)
                                                (A := Unit)
                                        | none =>
                                            triggerUB
                                              (E :=
                                                crisE.{g+1}
                                                  «Σ»)
                                              (A := Unit)) ;;;
                                        p <- choose_index
                                          (Γ := Γ)
                                          («Σ» := «Σ»)
                                          (α := α)
                                          (β := β)
                                          ths0 ;;
                                        cput
                                          (E :=
                                            crisE.{g+1}
                                              «Σ»)
                                          SchI.v_tid
                                          (ULift.up p.1 :
                                            SchNat.{g}) ;;;
                                        trigger
                                          (E := callE.{g+1})
                                          (F :=
                                            crisE.{g+1}
                                              «Σ»)
                                          EventUnit.{g+1}
                                          (callE.Yield
                                            p.2) ;;;
                                        Ret
                                          (E := crisE.{g+1}
                                            «Σ»)
                                          (R := SchUnit.{g})
                                          (ULift.up ())
                                    let schedYieldAfterThsAny_helpee :
                                        Any.t.{g+1} →
                                          Citree.{g+1}
                                            (crisE.{g+1}
                                              «Σ»)
                                            Any.t.{g+1} :=
                                      fun v =>
                                        x <- ⇓sb(
                                            CFilter.msk_filter_out
                                              msk
                                              (msk_real
                                                (msk_scp
                                                  SchI.scopes
                                                  msk_true)))
                                          (SModTr.trans
                                            (Γ := Γ)
                                            (α := α)
                                            (β := β)
                                            (∅ :
                                              specmap.{g+1}
                                                «Σ»)
                                            (vret <-
                                              (ths0 <- unwrapU
                                                (E :=
                                                  crisE.{g+1}
                                                    «Σ»)
                                                (X :=
                                                  thpool.{g})
                                                (Any.downcast
                                                  (T :=
                                                    thpool.{g})
                                                  v) ;;
                                              schedYieldAfterThs_helpee
                                                ths0) ;;
                                            Ret
                                              (E :=
                                                crisE.{g+1}
                                                  «Σ»)
                                              (R :=
                                                Any.t.{g+1})
                                              (Any.upcast
                                                (T :=
                                                  SchUnit.{g})
                                                vret))) ;;
                                        Tau
                                          (callCont_helpee_s
                                            x)
                                    refine gsim_SGet_src
                                      (key := SchI.v_ths)
                                      (k :=
                                        schedYieldAfterThsAny_helpee)
                                      (st_s :=
                                        yieldSrcState ths
                                          mtid_helpee
                                          st_ctx)
                                      (rs_s := rs3)
                                      (Hin := by
                                        simp
                                          [List.getElem?_set_self
                                            Hstid_helpee_src_set_length,
                                            yieldAfter_helpee_s,
                                            cfunU,
                                            Sch.yieldArg,
                                            SchI.yield,
                                            cgetU,
                                            Any.upcast_downcast,
                                            unwrapU,
                                            itreeS.bind_ret_l,
                                            itreeS.bind_bind]
                                        rw [SRed.bind]
                                        rw [SRed.pg]
                                        rw [SBRed.bind]
                                        unfold itreeS.trigger
                                          ITree.trigger
                                        rw [SBRed.vis]
                                        simp
                                          [CFilter.msk_filter_out,
                                            msk_real,
                                            msk_scp,
                                            SB.msk_default,
                                            subevent_pg_cris_eq,
                                            SchI.scopes,
                                            SchI.v_ths,
                                            sf,
                                            bool_decide_True,
                                            crisSGet,
                                            schedYieldAfterThsAny_helpee,
                                            schedYieldAfterThs_helpee,
                                            unwrapU,
                                            cgetU,
                                            itreeS.trigger,
                                            ITree.trigger,
                                            SBRed.ret,
                                            itreeS.bind_bind,
                                            itreeS.bind_ret_l]
                                        rw [itreeS.bind_vis]
                                        rw [itreeS.bind_vis]
                                        rfl)
                                      Hst_src_helpee ?_
                                    rw [List.set_set]
                                    have Hths_helpee :
                                        stateGetDefault
                                            (yieldSrcState
                                              ths
                                              mtid_helpee
                                              st_ctx)
                                            SchI.v_ths =
                                          Any.upcast
                                            (T :=
                                              thpool.{g})
                                            ths :=
                                      yieldSrcState_get_v_ths
                                        ths mtid_helpee
                                        st_ctx
                                        Hst_src_helpee
                                    rw [Hths_helpee]
                                    let afterGetTid_helpee_s :
                                        Citree.{g+1}
                                          (crisE.{g+1}
                                            «Σ»)
                                          Any.t.{g+1} :=
                                      x <- ⇓sb(
                                          CFilter.msk_filter_out
                                            msk
                                            (msk_real
                                              (msk_scp
                                                SchI.scopes
                                                msk_true)))
                                        (ITree.bind
                                          (SModTr.HoareGetTid
                                            («Σ» := «Σ»)
                                            (∅ :
                                              specmap.{g+1}
                                                «Σ»).2
                                            none)
                                          (fun tid :
                                              EventNat.{g+1} =>
                                            SModTr.trans
                                              (Γ := Γ)
                                              (α := α)
                                              (β := β)
                                              (∅ :
                                                specmap.{g+1}
                                                  «Σ»)
                                              (vret <-
                                                (mtid0 <- cgetU
                                                  (E :=
                                                    crisE.{g+1}
                                                      «Σ»)
                                                  (T :=
                                                    SchNat.{g})
                                                  SchI.v_tid ;;
                                                (match ths[mtid0.down]? with
                                                | some
                                                    (stid0,
                                                      _) =>
                                                    if stid0 =
                                                        tid.down then
                                                      Ret
                                                        (E :=
                                                          crisE.{g+1}
                                                            «Σ»)
                                                        (R :=
                                                          Unit)
                                                        ()
                                                    else
                                                      triggerUB
                                                        (E :=
                                                          crisE.{g+1}
                                                            «Σ»)
                                                        (A :=
                                                          Unit)
                                                | none =>
                                                    triggerUB
                                                      (E :=
                                                        crisE.{g+1}
                                                          «Σ»)
                                                      (A :=
                                                        Unit)) ;;;
                                                p <- choose_index
                                                  (Γ := Γ)
                                                  («Σ» := «Σ»)
                                                  (α := α)
                                                  (β := β)
                                                  ths ;;
                                                cput
                                                  (E :=
                                                    crisE.{g+1}
                                                      «Σ»)
                                                  SchI.v_tid
                                                  (ULift.up
                                                    p.1 :
                                                    SchNat.{g}) ;;;
                                                trigger
                                                  (E :=
                                                    callE.{g+1})
                                                  (F :=
                                                    crisE.{g+1}
                                                      «Σ»)
                                                  EventUnit.{g+1}
                                                  (callE.Yield
                                                    p.2) ;;;
                                                Ret
                                                  (E :=
                                                    crisE.{g+1}
                                                      «Σ»)
                                                  (R :=
                                                    SchUnit.{g})
                                                  (ULift.up
                                                    ())) ;;
                                              Ret
                                                (E :=
                                                  crisE.{g+1}
                                                    «Σ»)
                                                (R :=
                                                  Any.t.{g+1})
                                                (Any.upcast
                                                  (T :=
                                                    SchUnit.{g})
                                                  vret)))) ;;
                                      Tau (callCont_helpee_s x)
                                    have Htid_gettid_tau_helpee :
                                        (srcPoolAfterHelper.set
                                          stid_helpee
                                          (⇓cris
                                            (schedYieldAfterThsAny_helpee
                                              (Any.upcast
                                                (T :=
                                                  thpool.{g})
                                                ths))))[stid_helpee]? =
                                          some
                                            (⇓cris
                                              (Tau
                                                afterGetTid_helpee_s)) := by
                                      simp
                                        [List.getElem?_set_self
                                          Hstid_helpee_src_set_length,
                                          Hths_helpee,
                                          schedYieldAfterThsAny_helpee,
                                          schedYieldAfterThs_helpee,
                                          Any.upcast_downcast,
                                          unwrapU,
                                          itreeS.bind_ret_l,
                                          itreeS.bind_bind,
                                          afterGetTid_helpee_s]
                                      rw [SRed.bind]
                                      rw [SRed.gettid]
                                      simp [SBRed.bind,
                                        SBRed.tau,
                                        itreeS.bind_tau]
                                    refine gsim_tau_src
                                      (Hi :=
                                        Htid_gettid_tau_helpee)
                                      ?_
                                    rw [List.set_set]
                                    let afterTid_helpee_s
                                        (tid : Nat) :
                                        Citree.{g+1}
                                          (crisE.{g+1}
                                            «Σ»)
                                          Any.t.{g+1} :=
                                      x <- ⇓sb(
                                          CFilter.msk_filter_out
                                            msk
                                            (msk_real
                                              (msk_scp
                                                SchI.scopes
                                                msk_true)))
                                        (SModTr.trans
                                          (Γ := Γ)
                                          (α := α)
                                          (β := β)
                                          (∅ :
                                            specmap.{g+1}
                                              «Σ»)
                                          (vret <-
                                            (mtid0 <- cgetU
                                              (E :=
                                                crisE.{g+1}
                                                  «Σ»)
                                              (T :=
                                                SchNat.{g})
                                              SchI.v_tid ;;
                                            (match ths[mtid0.down]? with
                                            | some
                                                (stid0,
                                                  _) =>
                                                if stid0 =
                                                    tid then
                                                  Ret
                                                    (E :=
                                                      crisE.{g+1}
                                                        «Σ»)
                                                    (R := Unit)
                                                    ()
                                                else
                                                  triggerUB
                                                    (E :=
                                                      crisE.{g+1}
                                                        «Σ»)
                                                    (A :=
                                                      Unit)
                                            | none =>
                                                triggerUB
                                                  (E :=
                                                    crisE.{g+1}
                                                      «Σ»)
                                                  (A :=
                                                    Unit)) ;;;
                                            p <- choose_index
                                              (Γ := Γ)
                                              («Σ» := «Σ»)
                                              (α := α)
                                              (β := β)
                                              ths ;;
                                            cput
                                              (E :=
                                                crisE.{g+1}
                                                  «Σ»)
                                              SchI.v_tid
                                              (ULift.up
                                                p.1 :
                                                SchNat.{g}) ;;;
                                            trigger
                                              (E :=
                                                callE.{g+1})
                                              (F :=
                                                crisE.{g+1}
                                                  «Σ»)
                                              EventUnit.{g+1}
                                              (callE.Yield
                                                p.2) ;;;
                                            Ret
                                              (E :=
                                                crisE.{g+1}
                                                  «Σ»)
                                              (R :=
                                                SchUnit.{g})
                                              (ULift.up
                                                ())) ;;
                                          Ret
                                            (E :=
                                              crisE.{g+1}
                                                «Σ»)
                                            (R :=
                                              Any.t.{g+1})
                                            (Any.upcast
                                              (T :=
                                                SchUnit.{g})
                                              vret))) ;;
                                      Tau
                                        (callCont_helpee_s
                                          x)
                                    have Htid_gettid_helpee :
                                        (srcPoolAfterHelper.set
                                          stid_helpee
                                          (⇓cris
                                            afterGetTid_helpee_s))[stid_helpee]? =
                                          some
                                            (⇓cris
                                              (crisGetTid
                                                afterTid_helpee_s)) := by
                                      simp
                                        [List.getElem?_set_self
                                          Hstid_helpee_src_set_length,
                                          afterGetTid_helpee_s,
                                          afterTid_helpee_s,
                                          SRed.bind,
                                          SRed.gettid,
                                          SBRed.bind,
                                          SBRed.vis,
                                          CFilter.msk_filter_out,
                                          msk_real,
                                          msk_scp,
                                          SB.msk_default,
                                          subevent_call_cris_eq,
                                          SchI.scopes,
                                          SModTr.HoareGetTid,
                                          SModTr.triggerGetTid,
                                          crisGetTid,
                                          crisCallCore,
                                          itreeS.trigger,
                                          ITree.trigger,
                                          itreeS.bind_bind,
                                          itreeS.bind_ret_l]
                                      have hmask :
                                          msk_true
                                              EventNat.{g+1}
                                              (sum1.inr1
                                                (sum1.inl1
                                                  callE.GetTid) :
                                                crisE.{g+1}
                                                  «Σ»
                                                  EventNat.{g+1}) =
                                            true := rfl
                                      simp [hmask, SBRed.ret]
                                    refine gsim_GetTid_src
                                      (k :=
                                        afterTid_helpee_s)
                                      (Hi :=
                                        Htid_gettid_helpee)
                                      ?_
                                    rw [List.set_set]
                                    let afterVtid_helpee_s
                                        (tid : Nat) :
                                        Any.t.{g+1} →
                                          Citree.{g+1}
                                            (crisE.{g+1}
                                              «Σ»)
                                            Any.t.{g+1} :=
                                      fun v =>
                                        x <- ⇓sb(
                                            CFilter.msk_filter_out
                                              msk
                                              (msk_real
                                                (msk_scp
                                                  SchI.scopes
                                                  msk_true)))
                                          (SModTr.trans
                                            (Γ := Γ)
                                            (α := α)
                                            (β := β)
                                            (∅ :
                                              specmap.{g+1}
                                                «Σ»)
                                            (vret <-
                                              (mtid0 <-
                                                unwrapU
                                                  (E :=
                                                    crisE.{g+1}
                                                      «Σ»)
                                                  (X :=
                                                    SchNat.{g})
                                                  (Any.downcast
                                                    (T :=
                                                      SchNat.{g})
                                                    v) ;;
                                                (match
                                                    ths[mtid0.down]?
                                                with
                                                | some
                                                    (stid0,
                                                      _) =>
                                                    if stid0 =
                                                        tid then
                                                      Ret
                                                        (E :=
                                                          crisE.{g+1}
                                                            «Σ»)
                                                        (R :=
                                                          Unit)
                                                        ()
                                                    else
                                                      triggerUB
                                                        (E :=
                                                          crisE.{g+1}
                                                            «Σ»)
                                                        (A :=
                                                          Unit)
                                                | none =>
                                                    triggerUB
                                                      (E :=
                                                        crisE.{g+1}
                                                          «Σ»)
                                                      (A :=
                                                        Unit)) ;;;
                                                p <- choose_index
                                                  (Γ := Γ)
                                                  («Σ» := «Σ»)
                                                  (α := α)
                                                  (β := β)
                                                  ths ;;
                                                cput
                                                  (E :=
                                                    crisE.{g+1}
                                                      «Σ»)
                                                  SchI.v_tid
                                                  (ULift.up
                                                    p.1 :
                                                    SchNat.{g}) ;;;
                                                trigger
                                                  (E :=
                                                    callE.{g+1})
                                                  (F :=
                                                    crisE.{g+1}
                                                      «Σ»)
                                                  EventUnit.{g+1}
                                                  (callE.Yield
                                                    p.2) ;;;
                                                Ret
                                                  (E :=
                                                    crisE.{g+1}
                                                      «Σ»)
                                                  (R :=
                                                    SchUnit.{g})
                                                  (ULift.up
                                                    ())) ;;
                                              Ret
                                                (E :=
                                                  crisE.{g+1}
                                                    «Σ»)
                                                (R :=
                                                  Any.t.{g+1})
                                                (Any.upcast
                                                  (T :=
                                                    SchUnit.{g})
                                                  vret))) ;;
                                        Tau
                                          (callCont_helpee_s
                                            x)
                                    have Htid_s_sget_helpee :
                                        (srcPoolAfterHelper.set
                                          stid_helpee
                                          (⇓cris
                                            (afterTid_helpee_s
                                              stid_helpee)))[stid_helpee]? =
                                          some
                                            (⇓cris
                                              (crisSGet
                                                SchI.v_tid
                                                (afterVtid_helpee_s
                                                  stid_helpee))) := by
                                      simp
                                        [List.getElem?_set_self
                                          Hstid_helpee_src_set_length,
                                          afterTid_helpee_s,
                                          afterVtid_helpee_s,
                                          cgetU,
                                          itreeS.bind_bind,
                                          itreeS.bind_ret_l]
                                      rw [SRed.bind]
                                      rw [SRed.pg]
                                      rw [SBRed.bind]
                                      unfold itreeS.trigger
                                        ITree.trigger
                                      rw [SBRed.vis]
                                      simp
                                        [CFilter.msk_filter_out,
                                          msk_real,
                                          msk_scp,
                                          SB.msk_default,
                                          subevent_pg_cris_eq,
                                          SchI.scopes,
                                          SchI.v_tid,
                                          sf,
                                          bool_decide_True,
                                          crisSGet,
                                          unwrapU,
                                          itreeS.trigger,
                                          ITree.trigger,
                                          SBRed.ret,
                                          itreeS.bind_bind]
                                    refine gsim_SGet_src
                                      (key :=
                                        SchI.v_tid)
                                      (k :=
                                        afterVtid_helpee_s
                                          stid_helpee)
                                      (st_s :=
                                        yieldSrcState
                                          ths
                                          mtid_helpee
                                          st_ctx)
                                      (rs_s := rs3)
                                      (prog_s :=
                                        progS)
                                      (tid_s :=
                                        stid_helpee)
                                      (tp_s :=
                                        srcPoolAfterHelper.set
                                          stid_helpee
                                          (⇓cris
                                            (afterTid_helpee_s
                                              stid_helpee)))
                                      (Hin :=
                                        Htid_s_sget_helpee)
                                      Hst_src_helpee
                                      ?_
                                    rw [List.set_set]
                                    have Hvtid_helpee :
                                        stateGetDefault
                                            (yieldSrcState
                                              ths
                                              mtid_helpee
                                              st_ctx)
                                            SchI.v_tid =
                                          Any.upcast
                                            (T :=
                                              SchNat.{g})
                                            (ULift.up
                                              mtid_helpee) :=
                                      yieldSrcState_get_v_tid
                                        ths
                                        mtid_helpee
                                        st_ctx
                                        Hst_src_helpee
                                    rw [Hvtid_helpee]
                                    simp
                                      [afterVtid_helpee_s,
                                        Any.upcast_downcast,
                                        unwrapU,
                                        itreeS.bind_ret_l,
                                        itreeS.bind_bind]
                                    have Hdown_helpee :
                                        Any.downcast
                                            (T :=
                                              SchNat.{g})
                                            (Any.upcast
                                              (T :=
                                                SchNat.{g})
                                              (ULift.up
                                                mtid_helpee :
                                                SchNat.{g})) =
                                          some
                                            (ULift.up
                                              mtid_helpee :
                                              SchNat.{g}) := by
                                      exact
                                        Any.upcast_downcast
                                          (ULift.up
                                            mtid_helpee :
                                            SchNat.{g})
                                    rw [Hdown_helpee]
                                    rw [itreeS.bind_ret_l
                                      (x :=
                                        (ULift.up
                                          mtid_helpee :
                                          SchNat.{g}))]
                                    have Hmtid_helper' :
                                        (List.map Prod.fst
                                          ths)[mtid]? =
                                          some stid := by
                                      rw [List.getElem?_map,
                                        hmtid_s]
                                      rfl
                                    let k_chooseIndex_helpee_s :
                                        chooseIndexPayload.{g}
                                            ths →
                                          Citree.{g+1}
                                            (crisE.{g+1}
                                              «Σ»)
                                            Any.t.{g+1} :=
                                      fun p =>
                                        x <- ⇓sb(
                                            CFilter.msk_filter_out
                                              msk
                                              (msk_real
                                                (msk_scp
                                                  SchI.scopes
                                                  msk_true)))
                                          (SModTr.trans
                                            (Γ := Γ)
                                            (α := α)
                                            (β := β)
                                            (∅ :
                                              specmap.{g+1}
                                                «Σ»)
                                            (vret <-
                                              ((cput
                                                  (E :=
                                                    crisE.{g+1}
                                                      «Σ»)
                                                  SchI.v_tid
                                                  (ULift.up
                                                    p.down.val.1 :
                                                    SchNat.{g})
                                                : itree
                                                    (crisE.{g+1}
                                                      «Σ»)
                                                    Unit) ;;;
                                                trigger
                                                  (E :=
                                                    callE.{g+1})
                                                  (F :=
                                                    crisE.{g+1}
                                                      «Σ»)
                                                  EventUnit.{g+1}
                                                  (callE.Yield
                                                    p.down.val.2) ;;;
                                                Ret
                                                  (E :=
                                                    crisE.{g+1}
                                                      «Σ»)
                                                  (R :=
                                                    SchUnit.{g})
                                                  (ULift.up
                                                    ())) ;;
                                              Ret
                                                (E :=
                                                  crisE.{g+1}
                                                    «Σ»)
                                                (R :=
                                                  Any.t.{g+1})
                                                (Any.upcast
                                                  (T :=
                                                    SchUnit.{g})
                                                  vret))) ;;
                                        Tau
                                          (callCont_helpee_s
                                            x)
                                    refine gsim_Choose_src
                                      (X :=
                                        chooseIndexPayload.{g}
                                          ths)
                                      (k :=
                                        k_chooseIndex_helpee_s)
                                      (Hi := ?_) ?_
                                    · simp only
                                        [List.getElem?_set_self
                                          Hstid_helpee_src_set_length,
                                          Option.some.injEq]
                                      simp
                                        [Hmtid_helpee,
                                          k_chooseIndex_helpee_s,
                                          choose_index,
                                          crisChoose,
                                          crisCore,
                                          cput,
                                          itreeS.trigger,
                                          ITree.trigger,
                                          itreeS.bind_bind,
                                          itreeS.bind_ret_l,
                                          SRed.bind,
                                          SRed.ret,
                                          SBRed.bind,
                                          SBRed.ret,
                                          CFilter.msk_filter_out,
                                          msk_real,
                                          msk_scp,
                                          SB.msk_default,
                                          subevent_pg_cris_eq,
                                          SchI.scopes,
                                          SchI.v_tid,
                                          sf,
                                          bool_decide_True]
                                      rw [SRed.vis_coreE]
                                      simp [SBRed.ret, SRed.ret,
                                        itreeS.bind_ret_l,
                                        itreeS.bind_bind]
                                      rw [SBRed.vis]
                                      simp [SB.msk_default,
                                        subevent_core_cris_eq,
                                        SBRed.ret,
                                        itreeS.bind_ret_l,
                                        itreeS.bind_bind]
                                    · refine ⟨ULift.up
                                          ⟨(mtid, stid),
                                            Hmtid_helper'⟩,
                                        ?_⟩
                                      rw [List.set_set]
                                      let k_afterSPut_helpee_s :
                                          Unit →
                                            Citree.{g+1}
                                              (crisE.{g+1}
                                                «Σ»)
                                              Any.t.{g+1} :=
                                        fun _ =>
                                          x <- ⇓sb(
                                              CFilter.msk_filter_out
                                                msk
                                                (msk_real
                                                  (msk_scp
                                                    SchI.scopes
                                                    msk_true)))
                                            (SModTr.trans
                                              (Γ := Γ)
                                              (α := α)
                                              (β := β)
                                              (∅ :
                                                specmap.{g+1}
                                                  «Σ»)
                                              (vret <-
                                                ((Ret
                                                      (E :=
                                                        crisE.{g+1}
                                                          «Σ»)
                                                      (R :=
                                                        Unit)
                                                      ()) ;;;
                                                  trigger
                                                    (E :=
                                                      callE.{g+1})
                                                    (F :=
                                                      crisE.{g+1}
                                                        «Σ»)
                                                    EventUnit.{g+1}
                                                    (callE.Yield
                                                      stid) ;;;
                                                  Ret
                                                    (E :=
                                                      crisE.{g+1}
                                                        «Σ»)
                                                    (R :=
                                                      SchUnit.{g})
                                                    (ULift.up
                                                      ())) ;;
                                                Ret
                                                  (E :=
                                                    crisE.{g+1}
                                                      «Σ»)
                                                  (R :=
                                                    Any.t.{g+1})
                                                  (Any.upcast
                                                    (T :=
                                                      SchUnit.{g})
                                                    vret))) ;;
                                          Tau
                                            (callCont_helpee_s
                                              x)
                                      refine gsim_SPut_src
                                        (key :=
                                          SchI.v_tid)
                                        (val :=
                                          Any.upcast
                                            (T :=
                                              SchNat.{g})
                                            (ULift.up
                                              mtid))
                                        (k :=
                                          k_afterSPut_helpee_s)
                                        (st_s :=
                                          yieldSrcState
                                            ths
                                            mtid_helpee
                                            st_ctx)
                                        (rs_s :=
                                          rs3)
                                        (prog_s :=
                                          progS)
                                        (tid_s :=
                                          stid_helpee)
                                        (Hin := ?_)
                                        Hst_src_helpee
                                        ?_
                                      · simp only
                                          [List.getElem?_set_self
                                            Hstid_helpee_src_set_length,
                                            Option.some.injEq]
                                        simp only
                                          [k_chooseIndex_helpee_s,
                                            k_afterSPut_helpee_s,
                                            cput,
                                            crisSPut,
                                            itreeS.trigger,
                                            ITree.trigger,
                                            itreeS.bind_bind,
                                            itreeS.bind_ret_l]
                                        rw [SRed.bind]
                                        rw [SRed.vis_pgE]
                                        simp
                                          [SRed.ret,
                                            SBRed.bind,
                                            SBRed.vis,
                                            CFilter.msk_filter_out,
                                            msk_real,
                                            msk_scp,
                                            SB.msk_default,
                                            subevent_pg_cris_eq,
                                            SchI.scopes,
                                            SchI.v_tid,
                                            sf,
                                            bool_decide_True,
                                            SBRed.ret,
                                            itreeS.bind_bind]
                                      · rw [List.set_set]
                                        let afterSchedYield_helpee_s :
                                            Citree.{g+1}
                                              (crisE.{g+1}
                                                «Σ»)
                                              Any.t.{g+1} :=
                                          x <- ⇓sb(
                                              CFilter.msk_filter_out
                                                msk
                                                (msk_real
                                                  (msk_scp
                                                    SchI.scopes
                                                    msk_true)))
                                            (vret <- (ITree.bind
                                              (SModTr.triggerYield
                                                («Σ» :=
                                                  «Σ»)
                                                stid)
                                              (fun _ :
                                                  EventUnit.{g+1} =>
                                                Ret
                                                  (E :=
                                                    crisE.{g+1}
                                                      «Σ»)
                                                  (R :=
                                                    SchUnit.{g})
                                                  (ULift.up
                                                    ()))) ;;
                                              Ret
                                                (E :=
                                                  crisE.{g+1}
                                                    «Σ»)
                                                (R :=
                                                  Any.t.{g+1})
                                                (Any.upcast
                                                  (T :=
                                                    SchUnit.{g})
                                                  vret)) ;;
                                          Tau
                                            (callCont_helpee_s
                                              x)
                                        have Htid_s_afterSPut_tau_helpee :
                                            (srcPoolAfterHelper.set
                                              stid_helpee
                                              (⇓cris
                                                (k_afterSPut_helpee_s
                                                  ())))[stid_helpee]? =
                                              some
                                                (⇓cris
                                                  (Tau
                                                    afterSchedYield_helpee_s)) := by
                                          simp
                                            [List.getElem?_set_self
                                              Hstid_helpee_src_set_length,
                                              k_afterSPut_helpee_s,
                                              afterSchedYield_helpee_s,
                                              SRed.bind,
                                              SRed.ret,
                                              SRed.yield,
                                              SModTr.HoareYield,
                                              SBRed.bind,
                                              SBRed.tau,
                                              itreeS.bind_tau,
                                              itreeS.bind_bind,
                                              itreeS.bind_ret_l]
                                        refine gsim_tau_src
                                          (Hi :=
                                            Htid_s_afterSPut_tau_helpee)
                                          ?_
                                        rw [List.set_set]
                                        let k_afterSchedYield_helpee_s :
                                            Unit →
                                              Citree.{g+1}
                                                (crisE.{g+1}
                                                  «Σ»)
                                                Any.t.{g+1} :=
                                          fun _ =>
                                            Tau
                                              (callCont_helpee_s
                                                (Any.upcast
                                                  (T :=
                                                    SchUnit.{g})
                                                  (ULift.up
                                                    ())))
                                        have Htid_s_yield_helpee :
                                            (srcPoolAfterHelper.set
                                              stid_helpee
                                              (⇓cris
                                                afterSchedYield_helpee_s))[stid_helpee]? =
                                              some
                                                (⇓cris
                                                  (crisYield
                                                    stid
                                                    k_afterSchedYield_helpee_s)) := by
                                          simp
                                            [List.getElem?_set_self
                                              Hstid_helpee_src_set_length,
                                              afterSchedYield_helpee_s,
                                              k_afterSchedYield_helpee_s,
                                              SModTr.triggerYield,
                                              crisYield,
                                              crisCallCore,
                                              itreeS.trigger,
                                              ITree.trigger,
                                              SBRed.bind,
                                              SBRed.vis,
                                              SBRed.ret,
                                              CFilter.msk_filter_out,
                                              msk_real,
                                              msk_scp,
                                              subevent_call_cris_eq,
                                              SchI.scopes,
                                              msk_true,
                                              SB.msk_default,
                                              Bool.true_or,
                                              itreeS.bind_bind,
                                              itreeS.bind_ret_l]
                                        refine gsim_Yield_src
                                          (tid_s2 :=
                                            stid)
                                          (Hi :=
                                            Htid_s_yield_helpee)
                                          ?_
                                        rw [List.set_set]
                                        rw [yieldSrcState_insert_v_tid
                                          (ths := ths)
                                          (mtid0 :=
                                            mtid_helpee)
                                          (mtid1 :=
                                            mtid)
                                          (st_ctx :=
                                            st_ctx)
                                          Hst_src_helpee]
                                        simp
                                          [k_afterSchedYield_helpee_s,
                                            callCont_helpee_s]
                                        let helpeeDone_s :
                                            Citree.{g+1}
                                              (lmodE.{g+1} (GRAUR «Σ»))
                                              Any.t.{g+1} :=
                                          ⇓cris
                                            (Tau
                                              ((⇓sb(msk_scp
                                                (HelpingOff.scopes
                                                  mn)
                                                msk_true)
                                                (option_Assume
                                                  (Γ := Γ)
                                                  («Σ» := «Σ»)
                                                  (α := α)
                                                  (β := β)
                                                  N_helpee ;;;
                                                  SModTr.trans
                                                    (Γ := Γ)
                                                    (α := α)
                                                    (β := β)
                                                    (∅ :
                                                      specmap.{g+1}
                                                        «Σ»)
                                                    (Sch.yield_namespace
                                                      (E := crisE.{g+1}
                                                        «Σ»)
                                                      («Σ» := «Σ»)
                                                      (α := α)
                                                      (β := β)
                                                      N_helpee))) ;;;
                                                cont_helpee_done_s))
                                        let srcPoolDoneHelpee :
                                            List
                                              (lmodThread.{g+1}
                                                «Σ») :=
                                          srcPoolAfterHelper.set
                                            stid_helpee
                                            helpeeDone_s
                                        have Hstid_src_done_length :
                                            stid <
                                              srcPoolDoneHelpee.length := by
                                          simpa
                                            [srcPoolDoneHelpee,
                                              srcPoolAfterHelper,
                                              List.length_set]
                                            using
                                              Hstid_src_map_length
                                        have Htid_helper_tau :
                                            srcPoolDoneHelpee[stid]? =
                                              some
                                                (⇓cris
                                                  (Tau
                                                    (x <- ⇓sb(msk_scp
                                                        (HelpingOff.scopes
                                                          mn)
                                                        msk_true)
                                                        (option_Assume
                                                          (Γ := Γ)
                                                          («Σ» := «Σ»)
                                                          (α := α)
                                                          (β := β)
                                                          N_helper ;;;
                                                          SModTr.trans
                                                            (Γ := Γ)
                                                            (α := α)
                                                            (β := β)
                                                            (∅ :
                                                              specmap.{g+1}
                                                                «Σ»)
                                                            (Sch.yield_namespace
                                                              (E := crisE.{g+1}
                                                                «Σ»)
                                                              («Σ» := «Σ»)
                                                              (α := α)
                                                              (β := β)
                                                              N_helper)) ;;
                                                      afterHelperAssume_s
                                                        x))) := by
                                          dsimp [srcPoolDoneHelpee]
                                          rw [List.getElem?_set_ne
                                            (by
                                              intro h
                                              exact
                                                Hstid_ne_helpee
                                                  h.symm)]
                                          rw [List.getElem?_set_self
                                            Hstid_src_map_length]
                                        refine gsim_tau_src
                                          (k :=
                                            x <- ⇓sb(msk_scp
                                                (HelpingOff.scopes
                                                  mn)
                                                msk_true)
                                                (option_Assume
                                                  (Γ := Γ)
                                                  («Σ» := «Σ»)
                                                  (α := α)
                                                  (β := β)
                                                  N_helper ;;;
                                                  SModTr.trans
                                                    (Γ := Γ)
                                                    (α := α)
                                                    (β := β)
                                                    (∅ :
                                                      specmap.{g+1}
                                                        «Σ»)
                                                    (Sch.yield_namespace
                                                      (E := crisE.{g+1}
                                                        «Σ»)
                                                      («Σ» := «Σ»)
                                                      (α := α)
                                                      (β := β)
                                                      N_helper)) ;;
                                              afterHelperAssume_s
                                                x)
                                          (Hi := Htid_helper_tau)
                                          ?_
                                        let afterAssume_helper_s :
                                            Unit →
                                              Citree.{g+1}
                                                (crisE.{g+1}
                                                  «Σ»)
                                                Any.t.{g+1} :=
                                          fun _ =>
                                            x <- ⇓sb(msk_scp
                                              (HelpingOff.scopes
                                                mn)
                                              msk_true)
                                              (SModTr.trans
                                                (Γ := Γ)
                                                (α := α)
                                                (β := β)
                                                (∅ :
                                                  specmap.{g+1}
                                                    «Σ»)
                                                (Sch.yield_namespace
                                                  (E := crisE.{g+1}
                                                    «Σ»)
                                                  («Σ» := «Σ»)
                                                  (α := α)
                                                  (β := β)
                                                  N_helper)) ;;
                                            afterHelperAssume_s
                                              x
                                        let afterAssume_helper_t :
                                            Unit →
                                              Citree.{g+1}
                                                (crisE.{g+1}
                                                  «Σ»)
                                                Any.t.{g+1} :=
                                          fun _ =>
                                            x <- ⇓sb(msk_scp
                                              (HelpingOff.scopes
                                                mn)
                                              msk_true)
                                              (SModTr.trans
                                                (Γ := Γ)
                                                (α := α)
                                                (β := β)
                                                (∅ :
                                                  specmap.{g+1}
                                                    «Σ»)
                                                (trigger
                                                  (E := agE.{g+1} «Σ»)
                                                  (F := crisE.{g+1} «Σ»)
                                                  EventUnit.{g+1}
                                                  (agE.Assume
                                                    (HelpingResources.HelpDone
                                                      rid retd)) ;;;
                                                Ret
                                                  (E := crisE.{g+1}
                                                    «Σ»)
                                                  (R :=
                                                    Any.t.{g+1})
                                                  (Any.upcast
                                                    (T := SchUnit.{g})
                                                    (ULift.up
                                                      ())))) ;;
                                            ktr_t x
                                        refine
                                          gsim_option_Assume_both_view
                                            (Γ := Γ)
                                            («Σ» := «Σ»)
                                            (α := α)
                                            (β := β)
                                            (τ := τ)
                                            (r := Bot7)
                                            (g := gp)
                                            (iprop(HelpingResources.HelpAuth reqmap ∗
                                              HelpingResources.HelpRun reqmap) : iProp «Σ»)
                                            N_helper
                                            (fun ret_src
                                                ret_tgt :
                                                threadRet.{g+1}
                                                  «Σ» =>
                                              ret_src.2 =
                                                ret_tgt.2)
                                            smj_top
                                            smj_bot
                                            (yieldSrcState
                                              ths mtid
                                              st_ctx)
                                            (yieldTgtState
                                              ths mtid
                                              st_ctx)
                                            progS progT
                                            stid stid
                                            (srcPoolDoneHelpee.set
                                              stid
                                              (⇓cris
                                                (x <- ⇓sb(msk_scp
                                                    (HelpingOff.scopes
                                                      mn)
                                                    msk_true)
                                                    (option_Assume
                                                      (Γ := Γ)
                                                      («Σ» := «Σ»)
                                                      (α := α)
                                                      (β := β)
                                                      N_helper ;;;
                                                      SModTr.trans
                                                        (Γ := Γ)
                                                        (α := α)
                                                        (β := β)
                                                        (∅ :
                                                          specmap.{g+1}
                                                            «Σ»)
                                                        (Sch.yield_namespace
                                                          (E := crisE.{g+1}
                                                            «Σ»)
                                                          («Σ» := «Σ»)
                                                          (α := α)
                                                          (β := β)
                                                          N_helper)) ;;
                                                  afterHelperAssume_s
                                                    x)))
                                            (tgtPool.set
                                              stid
                                              (⇓cris
                                                (afterGuarantee_t
                                                  ())))
                                            (HelpingOff.scopes
                                              mn)
                                            afterAssume_helper_s
                                            afterAssume_helper_t
                                            rt3 rs3 ?_ ?_
                                            Hrs3 Hr3 ?_
                                        · simp
                                            [List.getElem?_set_self
                                              Hstid_src_done_length,
                                              afterAssume_helper_s,
                                              SBRed.bind,
                                              SRed.bind,
                                              option_Assume_sred,
                                              itreeS.bind_bind]
                                        · simp
                                            [List.getElem?_set_self
                                              HtpT_len,
                                              afterGuarantee_t,
                                              afterAssume_helper_t,
                                              SBRed.bind,
                                              SRed.bind,
                                              option_Assume_sred,
                                              itreeS.bind_bind]
                                        · intro rt4 rs4 Hrs4 Hr4
                                          rw [List.set_set]
                                          have Hinprogress :
                                              PartialMap.get? reqmap rid =
                                                some help_state.InProgress := by
                                            exact Hreq_lookup stid_helpee rid
                                              help_state.InProgress
                                              (some (arg, N_helpee))
                                              Hhelpee_tag_lookup
                                          rcases HelpingResources.res_rel_publish
                                              reqmap rt4 rs4 rid retd Hinprogress
                                              ⟨Hrs4, Hr4⟩ with
                                            ⟨rt5, Hrt5, Hupd5, Hres5⟩
                                          let k_done (_ : Unit) :
                                              Citree.{g+1}
                                                (crisE.{g+1} «Σ»)
                                                Any.t.{g+1} :=
                                            ktr_t
                                              (Any.upcast
                                                (T := SchUnit.{g})
                                                (ULift.up ()))
                                          refine gsim_Assume_tgt
                                            (P := HelpingResources.HelpDone
                                              rid retd)
                                            (k := k_done)
                                            (Hi := by
                                              rw [List.set_set]
                                              simp only
                                                [List.getElem?_set_self
                                                  HtpT_len,
                                                  Option.some.injEq,
                                                  afterAssume_helper_t,
                                                  k_done,
                                                  itreeS.trigger,
                                                  ITree.trigger,
                                                  SRed.ret,
                                                  SBRed.ret,
                                                  itreeS.bind_ret_l]
                                              rw [SRed.bind]
                                              rw [SBRed.bind]
                                              rw [SRed.vis_agE]
                                              rw [SBRed.vis]
                                              simp only
                                                [subevent_ag_cris_eq,
                                                  msk_scp,
                                                  msk_true,
                                                  SB.msk_default,
                                                  Bool.true_or,
                                                  Bool.cond_true,
                                                  crisAssume,
                                                  SRed.ret,
                                                  SBRed.ret,
                                                  itreeS.bind_bind,
                                                  itreeS.bind_ret_l]
                                              unfold itreeS.trigger
                                              rw [itreeS.bind_trigger]
                                              rw [itreeS.bind_vis]
                                              simp only [itreeS.bind_ret_l]
                                              rw [subevent_ag_cris_eq]
                                              ) ?_
                                          refine ⟨rt5, Hrt5, Hupd5, ?_⟩
                                          simp only [List.set_set]
                                          let reqmap_done :
                                              GMap Nat help_state.{g} :=
                                            PartialMap.insert reqmap rid
                                              (help_state.Done retd)
                                          refine
                                            gsim_yield_namespace_src_none
                                              (Γ := Γ)
                                              (α := α)
                                              (β := β)
                                              (τ := τ)
                                              (N :=
                                                N_helper)
                                              (r := Bot7)
                                              (gp := gp)
                                              (RR :=
                                                fun ret_src
                                                    ret_tgt :
                                                    threadRet.{g+1}
                                                      «Σ» =>
                                                  ret_src.2 =
                                                    ret_tgt.2)
                                              (p_s :=
                                                smj_top)
                                              (p_t :=
                                                smj_top)
                                              (st_s :=
                                                yieldSrcState
                                                  ths
                                                  mtid
                                                  st_ctx)
                                              (prog_s :=
                                                progS)
                                              (tid_s :=
                                                stid)
                                              (tp_s :=
                                                (srcPoolDoneHelpee.set
                                                  stid
                                                  (⇓cris
                                                    (afterAssume_helper_s
                                                      ()))))
                                              (scp :=
                                                HelpingOff.scopes
                                                  mn)
                                              (cont_s :=
                                                afterHelperAssume_s
                                                  ())
                                              (res :=
                                                rs4)
                                              (itr_t :=
                                                interpThread
                                                  progT
                                                  stid
                                                  (tgtPool.set stid
                                                    (⇓cris
                                                      (ktr_t
                                                        (Any.upcast
                                                          (T := SchUnit.{g})
                                                          (ULift.up ())))))
                                                  (yieldTgtState
                                                    ths
                                                    mtid
                                                    st_ctx,
                                                    rt5))
                                              ?_ ?_
                                          · simp
                                              [List.getElem?_set_self
                                                Hstid_src_done_length,
                                                afterAssume_helper_s,
                                                SBRed.bind,
                                                SRed.bind,
                                                SRed.ret,
                                                itreeS.bind_bind,
                                                itreeS.bind_ret_l]
                                          · rw [List.set_set]
                                            have HafterHelperAssume_s :
                                                afterHelperAssume_s
                                                    () =
                                                  ktr_s
                                                    (Any.upcast
                                                      (T := SchUnit.{g})
                                                      (ULift.up
                                                        ())) := by
                                              simp
                                                [afterHelperAssume_s,
                                                  SRed.ret,
                                                  SBRed.ret,
                                                  itreeS.bind_ret_l]
                                            rw [HafterHelperAssume_s]
                                            exact
                                              by
                                                let unitAny :
                                                    Any.t.{g+1} :=
                                                  Any.upcast
                                                    (T := SchUnit.{g})
                                                    (ULift.up ())
                                                let new_helper_s :
                                                    Citree.{g+1}
                                                      (lmodE.{g+1} (GRAUR «Σ»))
                                                      Any.t.{g+1} :=
                                                  ⇓cris
                                                    (ktr_s unitAny)
                                                let new_helper_t :
                                                    Citree.{g+1}
                                                      (lmodE.{g+1} (GRAUR «Σ»))
                                                      Any.t.{g+1} :=
                                                  ⇓cris
                                                    (ktr_t unitAny)
                                                let new_helpee_s :
                                                    Citree.{g+1}
                                                      (lmodE.{g+1} (GRAUR «Σ»))
                                                      Any.t.{g+1} :=
                                                  helpeeDone_s
                                                let new_helpee_t :
                                                    Citree.{g+1}
                                                      (lmodE.{g+1} (GRAUR «Σ»))
                                                      Any.t.{g+1} :=
                                                  helpee_t
                                                let done_tag :
                                                    HelpThreadTag.{g} :=
                                                  some
                                                    (Sum.inl
                                                      (rid,
                                                        help_state.Done
                                                          retd,
                                                        none))
                                                let tl_done :
                                                    List
                                                      (HelpThreadPair.{g} («Σ» := «Σ»)) :=
                                                  (tl.set
                                                      stid_helpee
                                                      ((new_helpee_s,
                                                          new_helpee_t),
                                                        done_tag)).set
                                                    stid
                                                    ((new_helper_s,
                                                        new_helper_t),
                                                      none)
                                                have Hhelper_rel_new :
                                                    help_rel
                                                      (Γ := Γ)
                                                      (α := α)
                                                      (β := β)
                                                      (τ := τ)
                                                      (mn := mn)
                                                      (msk := msk)
                                                      jobs
                                                      new_helper_s
                                                      new_helper_t
                                                      none := by
                                                  simpa
                                                    [new_helper_s,
                                                      new_helper_t,
                                                      unitAny]
                                                    using
                                                      Hkont
                                                        unitAny
                                                have Hhelpee_rel_done :
                                                    help_rel
                                                      (Γ := Γ)
                                                      (α := α)
                                                      (β := β)
                                                      (τ := τ)
                                                      (mn := mn)
                                                      (msk := msk)
                                                      jobs
                                                      new_helpee_s
                                                      new_helpee_t
                                                      done_tag := by
                                                  dsimp
                                                    [new_helpee_s,
                                                      new_helpee_t,
                                                      done_tag]
                                                  refine
                                                    help_rel.help_rel_helpee_done
                                                      (Γ := Γ)
                                                      (α := α)
                                                      (β := β)
                                                      (τ := τ)
                                                      (mn := mn)
                                                      (msk := msk)
                                                      (jobs := jobs)
                                                      (N := N_helpee)
                                                      (rid := rid)
                                                      (arg := jobarg)
                                                      (itr_s :=
                                                        helpeeDone_s)
                                                      (itr_t :=
                                                        helpee_t)
                                                      (ktr_s :=
                                                        ktr_s_helpee)
                                                      (ktr_t :=
                                                        ktr_t_helpee)
                                                      (ret := retd)
                                                      ?_ ?_
                                                      Hkont_helpee
                                                  · exact Htgt_helpee_eq
                                                  · simp
                                                      [helpeeDone_s,
                                                        cont_helpee_done_s,
                                                        HelpingOn.scopes,
                                                        HelpingOff.scopes,
                                                        SRed.bind,
                                                        option_Assume_sred,
                                                        SRed.ret,
                                                        SBRed.bind,
                                                        SBRed.ret,
                                                        itreeS.bind_bind,
                                                        itreeS.bind_ret_l]
                                                have Hhelpee_tag :
                                                    (tl.map
                                                        (fun item :
                                                          (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                                          item.2))[stid_helpee]? =
                                                      some
                                                        (some
                                                          (Sum.inl
                                                            (rid,
                                                              help_state.InProgress,
                                                              some
                                                                (arg,
                                                                  N_helpee)))) := by
                                                  simp
                                                    [List.getElem?_map,
                                                      Hhelpee_lookup]
                                                have Hreqmap_base :
                                                    reqmap_rel
                                                      tl
                                                      reqmap := by
                                                  exact
                                                    ⟨Hnodup_reqmap,
                                                      ⟨f,
                                                        Hf_inj,
                                                        Hf_some,
                                                        Hf_match⟩,
                                                      Hreq_lookup,
                                                      Hreq_pend⟩
                                                have Hreqmap_done :
                                                    reqmap_rel
                                                      tl_done
                                                      reqmap_done := by
                                                  exact
                                                    reqmap_rel_inprogress_done
                                                      tl
                                                      reqmap
                                                      stid
                                                      stid_helpee
                                                      rid
                                                      (arg,
                                                        N_helpee)
                                                      retd
                                                      (new_helper_s,
                                                        new_helper_t)
                                                      (new_helpee_s,
                                                        new_helpee_t)
                                                      Hhelper_tag
                                                      Hhelpee_tag
                                                      Hreqmap_base
                                                      ⟨f,
                                                        Hf_inj,
                                                        Hf_some,
                                                        Hf_match,
                                                        Hfstid⟩
                                                have Hres_done :
                                                    HelpingResources.res_rel
                                                      (hhelp := hhelp)
                                                      reqmap_done rt5 rs4 := by
                                                  simpa [reqmap_done] using Hres5
                                                have Hlookup_done :
                                                    ∀ (i :
                                                        Nat)
                                                      (old_s
                                                        old_t :
                                                        Citree.{g+1}
                                                          (lmodE.{g+1} (GRAUR «Σ»))
                                                          Any.t.{g+1})
                                                      (old_tag :
                                                        HelpThreadTag.{g}),
                                                      tl_done[i]? =
                                                          some
                                                            ((old_s,
                                                              old_t),
                                                              old_tag) →
                                                        help_rel
                                                            (Γ := Γ)
                                                            (α := α)
                                                            (β := β)
                                                            (τ := τ)
                                                            (mn := mn)
                                                            (msk := msk)
                                                            jobs
                                                            old_s
                                                            old_t
                                                            old_tag ∧
                                                          match old_tag with
                                                          | some
                                                              (Sum.inl
                                                                (_,
                                                                  help_state.Pend
                                                                    _
                                                                    _,
                                                                  _))
                                                          | some
                                                              (Sum.inl
                                                                (_,
                                                                  help_state.InProgress,
                                                                  _)) =>
                                                              ∃ (mtid_i :
                                                                Nat)
                                                                (ro_i :
                                                                  Option
                                                                    SAny.t.{g}),
                                                                ths[mtid_i]? =
                                                                  some
                                                                    (i,
                                                                      ro_i)
                                                          | _ =>
                                                              True := by
                                                  intro i old_s old_t old_tag
                                                    Hget
                                                  by_cases Hi : i = stid
                                                  · subst i
                                                    have Hlen :
                                                        stid <
                                                          (tl.set
                                                            stid_helpee
                                                            ((new_helpee_s,
                                                              new_helpee_t),
                                                              done_tag)).length := by
                                                      simpa
                                                        [List.length_set]
                                                        using
                                                          Hstid_cur_length
                                                    dsimp
                                                      [tl_done]
                                                      at Hget
                                                    rw [List.getElem?_set_self
                                                      Hlen] at Hget
                                                    simp at Hget
                                                    rcases Hget with
                                                      ⟨⟨h_s,
                                                          h_t⟩,
                                                        h_tag⟩
                                                    cases h_s
                                                    cases h_t
                                                    cases h_tag
                                                    exact
                                                      ⟨Hhelper_rel_new,
                                                        trivial⟩
                                                  · by_cases Hhelpee_i :
                                                      i = stid_helpee
                                                    · subst i
                                                      dsimp
                                                        [tl_done]
                                                        at Hget
                                                      rw [List.getElem?_set_ne
                                                        Hstid_ne_helpee] at Hget
                                                      rw [List.getElem?_set_self
                                                        Hstid_helpee_length] at Hget
                                                      simp at Hget
                                                      rcases Hget with
                                                        ⟨⟨h_s,
                                                            h_t⟩,
                                                          h_tag⟩
                                                      cases h_s
                                                      cases h_t
                                                      cases h_tag
                                                      exact
                                                        ⟨Hhelpee_rel_done,
                                                          trivial⟩
                                                    · have Hget_old :
                                                        tl[i]? =
                                                          some
                                                            ((old_s,
                                                              old_t),
                                                              old_tag) := by
                                                        dsimp
                                                          [tl_done]
                                                          at Hget
                                                        rw [List.getElem?_set_ne
                                                          (by
                                                            intro h
                                                            exact
                                                              Hi
                                                                h.symm)] at Hget
                                                        rw [List.getElem?_set_ne
                                                          (by
                                                            intro h
                                                            exact
                                                              Hhelpee_i
                                                                h.symm)] at Hget
                                                        exact
                                                          Hget
                                                      exact
                                                        Hlookup
                                                          i
                                                          old_s
                                                          old_t
                                                          old_tag
                                                          Hget_old
                                                have Hsrc_map_done :
                                                    tl_done.map
                                                        (fun x :
                                                          (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                                          (x.1.1 :
                                                            lmodThread.{g+1}
                                                              «Σ»)) =
                                                      srcPoolDoneHelpee.set
                                                        stid
                                                        new_helper_s := by
                                                  dsimp
                                                    [tl_done,
                                                      new_helper_s,
                                                      new_helpee_s,
                                                      srcPoolDoneHelpee,
                                                      srcPoolAfterHelper]
                                                  rw [helpThreadPair_map_set_src,
                                                    helpThreadPair_map_set_src]
                                                  rw [list_set_left_overwritten_of_ne
                                                    (l :=
                                                      tl.map
                                                        (fun x :
                                                          (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                                          (x.1.1 :
                                                            lmodThread.{g+1}
                                                              «Σ»)))
                                                    (i := stid)
                                                    (j := stid_helpee)
                                                    (a :=
                                                      helperAfterYield_s)
                                                    (b :=
                                                      helpeeDone_s)
                                                    (c :=
                                                      ⇓cris
                                                        (ktr_s
                                                          unitAny))
                                                    Hstid_ne_helpee]
                                                have Htgt_helpee_get :
                                                    tgtPool[stid_helpee]? =
                                                      some
                                                        new_helpee_t := by
                                                  simp
                                                    [tgtPool,
                                                      new_helpee_t,
                                                      List.getElem?_map,
                                                      Hhelpee_lookup]
                                                have Htgt_set_helpee :
                                                    tgtPool.set
                                                        stid_helpee
                                                        new_helpee_t =
                                                      tgtPool :=
                                                  list_set_eq_self_of_getElem?_eq_some
                                                    tgtPool
                                                    stid_helpee
                                                    new_helpee_t
                                                    Htgt_helpee_get
                                                have Htgt_map_done :
                                                    tl_done.map
                                                        (fun x :
                                                          (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                                          (x.1.2 :
                                                            lmodThread.{g+1}
                                                              «Σ»)) =
                                                      tgtPool.set
                                                        stid
                                                        new_helper_t := by
                                                  dsimp
                                                    [tl_done,
                                                      new_helper_t,
                                                      new_helpee_t]
                                                  rw [helpThreadPair_map_set_tgt,
                                                    helpThreadPair_map_set_tgt]
                                                  change
                                                    (tgtPool.set
                                                          stid_helpee
                                                          new_helpee_t).set
                                                        stid
                                                        new_helper_t =
                                                      tgtPool.set
                                                        stid
                                                        new_helper_t
                                                  rw [Htgt_set_helpee]
                                                exact
                                                  Paco.gpaco7_mon
                                                    (by
                                                      rw [← Hsrc_map_done,
                                                        ← Htgt_map_done]
                                                      apply
                                                        Paco.gpaco7_step
                                                          (gf_mon :=
                                                            gsim_mon)
                                                      apply
                                                        _gsim.gsim_progress
                                                          (ps0 :=
                                                            smj_mid)
                                                          (pt0 :=
                                                            smj_mid)
                                                      · gbase
                                                        apply
                                                          CIH
                                                        refine
                                                          ⟨rfl,
                                                            rfl,
                                                            HEq.rfl,
                                                            rt5,
                                                            rs4,
                                                            smj_mid,
                                                            smj_mid,
                                                            tl_done,
                                                            mtid,
                                                            stid,
                                                            ths,
                                                            st_ctx,
                                                            reqmap_done,
                                                            rfl,
                                                            rfl,
                                                            HEq.rfl,
                                                            HEq.rfl,
                                                            Hreqmap_done,
                                                            Hlookup_done,
                                                            Hst_src,
                                                            Hst_tgt,
                                                            Hres_done⟩
                                                      · exact
                                                          smj_lt_mid_top
                                                      · exact
                                                          smj_lt_mid_top)
                                                    (by
                                                      intro R0 R1 RR0 ps0
                                                        pt0 isrc itgt h
                                                      exact h)
                                                    LEgp
                                cases ret with
                                | inl arg1 =>
                                    let jobLoop_s
                                        (argj :
                                          SAny.t.{g}) :
                                        Citree.{g+1}
                                          (crisE.{g+1}
                                            «Σ»)
                                          Any.t.{g+1} :=
                                      r <- ⇓sb(msk_scp
                                        (HelpingOff.scopes
                                          mn) msk_true)
                                        (SModTr.trans
                                          (Γ := Γ)
                                          (α := α)
                                          (β := β)
                                          (∅ :
                                            specmap.{g+1}
                                              «Σ»)
                                          (ITree.iter
                                            (fun arg =>
                                              Sch.yield_namespace
                                                (E :=
                                                  crisE.{g+1}
                                                    «Σ»)
                                                («Σ» := «Σ»)
                                                (α := α)
                                                (β := β)
                                                N_helpee ;;;
                                              SB.sandbox
                                                (msk_pure
                                                  («Σ» := «Σ»))
                                                (jobs arg))
                                            argj)) ;;
                                      (⇓sb(msk_scp
                                        (HelpingOff.scopes
                                          mn) msk_true)
                                        (SModTr.trans
                                          (Γ := Γ)
                                          (α := α)
                                          (β := β)
                                          (∅ :
                                            specmap.{g+1}
                                              «Σ»)
                                          (Sch.yield_namespace
                                            (E :=
                                              crisE.{g+1}
                                                «Σ»)
                                            («Σ» := «Σ»)
                                            (α := α)
                                            (β := β)
                                            N_helpee))) ;;;
                                      ktr_s_helpee
                                        (Any.upcast
                                          (T := SAny.t.{g})
                                          r)
                                    let jobLoop_t
                                        (argj :
                                          SAny.t.{g}) :
                                        Citree.{g+1}
                                          (crisE.{g+1}
                                            «Σ»)
                                          Any.t.{g+1} :=
                                      x <- ⇓sb(msk_scp
                                        (HelpingOff.scopes
                                          mn) msk_true)
                                        (SModTr.trans
                                          (Γ := Γ)
                                          (α := α)
                                          (β := β)
                                          (∅ :
                                            specmap.{g+1}
                                              «Σ»)
                                          (ret' <- ITree.iter
                                            (fun arg =>
                                              Sch.yield_namespace
                                                (E :=
                                                  crisE.{g+1}
                                                    «Σ»)
                                                («Σ» := «Σ»)
                                                (α := α)
                                                (β := β)
                                                N_helpee ;;;
                                              SB.sandbox
                                                (msk_pure
                                                  («Σ» := «Σ»))
                                                (jobs arg))
                                            argj ;;
                                          option_Guarantee
                                            (Γ := Γ)
                                            («Σ» := «Σ»)
                                            (α := α)
                                            (β := β)
                                            N_helpee ;;;
                                            option_Assume
                                              (Γ := Γ)
                                              («Σ» := «Σ»)
                                              (α := α)
                                              (β := β)
                                              N_helper ;;;
                                              trigger
                                                (E := agE.{g+1} «Σ»)
                                                (F := crisE.{g+1} «Σ»)
                                                EventUnit.{g+1}
                                                (agE.Assume
                                                  (HelpingResources.HelpDone
                                                    rid ret')) ;;;
                                              Ret
                                                (E := crisE.{g+1} «Σ»)
                                                (R := Any.t.{g+1})
                                                (Any.upcast
                                                  (T := SchUnit.{g})
                                                  (ULift.up ())))) ;;
                                      ktr_t x
                                    let jobLoopRel :
                                        GSimRel.{g+1,g+2,g+2} :=
                                      fun R_src R_tgt RR'
                                          ps' pt' itr_src'
                                          itr_tgt' =>
                                        ∃ hRsrc : R_src =
                                            threadRet.{g+1}
                                              «Σ»,
                                        ∃ hRtgt : R_tgt =
                                            threadRet.{g+1}
                                              «Σ»,
                                        HEq RR'
                                          (fun ret_src ret_tgt :
                                              threadRet.{g+1}
                                                «Σ» =>
                                            ret_src.2 =
                                              ret_tgt.2) ∧
                                        ∃ (rtj rsj : GRAUR «Σ»)
                                          (argj : SAny.t.{g}),
                                          ps' = smj_bot ∧
                                          pt' = smj_bot ∧
                                          HEq itr_src'
                                            (interpThread
                                              progS
                                              stid_helpee
                                              (srcPoolAfterHelper.set
                                                stid_helpee
                                                (⇓cris
                                                  (jobLoop_s
                                                    argj)))
                                              (yieldSrcState ths
                                                mtid_helpee
                                                st_ctx,
                                                rsj)) ∧
                                          HEq itr_tgt'
                                            (interpThread
                                              progT stid
                                              (tgtPool.set
                                                stid
                                                (⇓cris
                                                  (jobLoop_t
                                                    argj)))
                                              (yieldTgtState
                                                ths mtid st_ctx,
                                                rtj)) ∧
                                          ✓ rsj ∧
                                          ((Own rsj : iProp «Σ») ⊢
                                            iprop(|==> (Own rtj ∗
                                              HelpingResources.HelpAuth reqmap ∗
                                              HelpingResources.HelpRun reqmap)))
                                    refine gsim_tau_src
                                      (k := jobLoop_s arg1)
                                      (Hi := by
                                        simp
                                          [List.getElem?_set_self
                                            Hstid_helpee_src_set_length,
                                            srcPoolAfterHelper,
                                            jobLoop_s,
                                            jobK_s_direct,
                                            SRed.bind,
                                            SRed.tau,
                                            SRed.ret,
                                            SBRed.bind,
                                            SBRed.tau,
                                            SBRed.ret,
                                            itreeS.bind_tau,
                                            itreeS.bind_bind,
                                            itreeS.bind_ret_l,
                                            ITree.on_left])
                                      ?_
                                    refine gsim_tau_tgt
                                      (k := jobLoop_t arg1)
                                      (Hi := by
                                        simp
                                          [List.getElem?_set_self
                                            Hstid_tgt_map_length,
                                            tgtPool,
                                            jobLoop_t,
                                            jobK_t_direct,
                                            SRed.bind,
                                            SRed.tau,
                                            SRed.ret,
                                            SBRed.bind,
                                            SBRed.tau,
                                            SBRed.ret,
                                            itreeS.bind_tau,
                                            itreeS.bind_bind,
                                            itreeS.bind_ret_l,
                                            ITree.on_left])
                                      ?_
                                    rw [List.set_set,
                                      List.set_set]
                                    refine GSimAux.gsim_flag
                                      (p_s1 := smj_bot)
                                      (p_t1 := smj_bot)
                                      (p_s := smj_top)
                                      (p_t := smj_top)
                                      (smj_le_bot smj_top)
                                      (smj_le_bot smj_top)
                                      ?_
                                    gcofix CIH2 using
                                      (Paco.gpaco7_cofix (gf_mon := gsim_mon)) with rr2
                                    case l =>
                                      exact jobLoopRel
                                    case a =>
                                      refine ⟨rfl, rfl,
                                        HEq.rfl, rt2, rs2, arg1,
                                        rfl, rfl, HEq.rfl,
                                        HEq.rfl, Hrs2, Hr2⟩
                                    case obg =>
                                      rename_i LEg
                                      intro R_src R_tgt RR'
                                        ps' pt' itr_src'
                                        itr_tgt' Hrel_loop
                                      rcases Hrel_loop with
                                        ⟨hRsrc, hRtgt, hRR,
                                          rtj, rsj, argj, hps,
                                          hpt, hsrc, htgt,
                                          Hrsj, Hrj⟩
                                      cases hRsrc
                                      cases hRtgt
                                      cases hRR
                                      cases hps
                                      cases hpt
                                      cases hsrc
                                      cases htgt
                                      let loopAfterTau_s :
                                          Citree.{g+1}
                                            (crisE.{g+1}
                                              «Σ»)
                                            Any.t.{g+1} :=
                                        jobLoop_s argj
                                      let loopAfterTau_t :
                                          Citree.{g+1}
                                            (crisE.{g+1}
                                              «Σ»)
                                            Any.t.{g+1} :=
                                        jobLoop_t argj
                                      let loopAfterYield_s :
                                          Citree.{g+1}
                                            (crisE.{g+1}
                                              «Σ»)
                                            Any.t.{g+1} :=
                                        ret' <- ⇓sb(msk_scp
                                          (HelpingOff.scopes
                                            mn) msk_true)
                                          (SModTr.trans
                                            (Γ := Γ)
                                            (α := α)
                                            (β := β)
                                            (∅ :
                                              specmap.{g+1}
                                                «Σ»)
                                            (SB.sandbox
                                              (msk_pure
                                                («Σ» := «Σ»))
                                              (jobs argj))) ;;
                                        jobK_s_direct ret'
                                      let loopAfterYield_t :
                                          Citree.{g+1}
                                            (crisE.{g+1}
                                              «Σ»)
                                            Any.t.{g+1} :=
                                        ret' <- ⇓sb(msk_scp
                                          (HelpingOff.scopes
                                            mn) msk_true)
                                          (SModTr.trans
                                            (Γ := Γ)
                                            (α := α)
                                            (β := β)
                                            (∅ :
                                              specmap.{g+1}
                                                «Σ»)
                                            (SB.sandbox
                                              (msk_pure
                                                («Σ» := «Σ»))
                                              (jobs argj))) ;;
                                        jobK_t_direct ret'
                                      refine gsim_Yield_tgt
                                        (Γ := Γ) («Σ» := «Σ») (α := α)
                                        (β := β) (τ := τ)
                                        (mn := mn)
                                        (msk := msk)
                                        (jobs := jobs)
                                        (r := Bot7)
                                        (g := rr2)
                                        (iprop(HelpingResources.HelpAuth reqmap ∗
                                          HelpingResources.HelpRun reqmap) : iProp «Σ»)
                                        N_helpee
                                        (fun ret_src
                                            ret_tgt :
                                            threadRet.{g+1}
                                              «Σ» =>
                                          ret_src.2 =
                                            ret_tgt.2)
                                        smj_bot smj_bot
                                        stid_helpee stid
                                        (srcPoolAfterHelper.set
                                          stid_helpee
                                          (⇓cris
                                            loopAfterTau_s))
                                        (tgtPool.set stid
                                          (⇓cris
                                            loopAfterTau_t))
                                        (HelpingOff.scopes mn)
                                        loopAfterYield_s
                                        loopAfterYield_t
                                        ctx st_ctx rs_t rs_s ths
                                        mtid_helpee mtid
                                        rtj rsj WFS WF
                                        Hst_src_helpee
                                        Hst_tgt Hrsj Hrj
                                        ?_ ?_ ?_ ?_
                                      · rw [List.getElem?_set_self
                                          Hstid_helpee_src_set_length]
                                        simp only
                                          [Option.some.injEq,
                                            loopAfterTau_s]
                                        change
                                          ⇓cris (jobLoop_s
                                            argj) =
                                            ⇓cris
                                              ((⇓sb(msk_scp
                                                (HelpingOff.scopes
                                                  mn)
                                                msk_true)
                                                (SModTr.trans
                                                  (Γ := Γ)
                                                  (α := α)
                                                  (β := β)
                                                  (∅ :
                                                    specmap.{g+1}
                                                      «Σ»)
                                                  (Sch.yield_namespace
                                                    (E :=
                                                      crisE.{g+1}
                                                        «Σ»)
                                                    («Σ» := «Σ»)
                                                    (α := α)
                                                    (β := β)
                                                    N_helpee))) ;;;
                                              loopAfterYield_s)
                                        dsimp [jobLoop_s,
                                          loopAfterYield_s]
                                        rw [itreeS.unfold_iter]
                                        simp [SRed.bind,
                                          SRed.ret,
                                          SBRed.bind,
                                          SBRed.ret,
                                          Red.bind,
                                          itreeS.bind_bind,
                                          itreeS.bind_ret_l,
                                          ITree.on_left,
                                          match_sum_eq_on_left,
                                          Bind.bind,
                                          jobK_s_direct]
                                        convert rfl
                                        rename_i lr
                                        cases lr <;> rfl
                                      · rw [List.getElem?_set_self
                                          Hstid_tgt_map_length]
                                        dsimp [loopAfterTau_t,
                                          loopAfterYield_t,
                                          jobLoop_t,
                                          jobK_t_direct]
                                        rw [itreeS.unfold_iter]
                                        simp [SRed.bind,
                                          SRed.ret,
                                          SBRed.bind,
                                          SBRed.ret,
                                          itreeS.bind_bind,
                                          itreeS.bind_ret_l,
                                          ITree.on_left]
                                      · rw [List.set_set,
                                          List.set_set]
                                        refine
                                          gsim_yield_namespace_src_none
                                            (Γ := Γ)
                                            (α := α)
                                            (β := β)
                                            (τ := τ)
                                            (r := Bot7)
                                            (gp := rr2)
                                            N_helpee
                                            (fun ret_src
                                                ret_tgt :
                                                threadRet.{g+1}
                                                  «Σ» =>
                                              ret_src.2 =
                                                ret_tgt.2)
                                            smj_top smj_top
                                            (yieldSrcState
                                              ths
                                              mtid_helpee
                                              st_ctx)
                                            progS
                                            stid_helpee
                                            (srcPoolAfterHelper.set
                                              stid_helpee
                                              (⇓cris
                                                ((⇓sb(msk_scp
                                                  (HelpingOff.scopes
                                                    mn)
                                                  msk_true)
                                                  (SModTr.trans
                                                    (Γ := Γ)
                                                    (α := α)
                                                    (β := β)
                                                    (∅ :
                                                      specmap.{g+1}
                                                        «Σ»)
                                                    (Sch.yield_namespace
                                                      (E :=
                                                        crisE.{g+1}
                                                          «Σ»)
                                                      («Σ» := «Σ»)
                                                      (α := α)
                                                      (β := β)
                                                      N_helpee))) ;;;
                                                  loopAfterYield_s)))
                                            (HelpingOff.scopes
                                              mn)
                                            loopAfterYield_s
                                            rsj
                                            (interpThread
                                              progT stid
                                              (tgtPool.set
                                                stid
                                                (⇓cris
                                                  loopAfterYield_t))
                                              (yieldTgtState
                                                ths mtid st_ctx,
                                                rtj))
                                            ?_ ?_
                                        · rw [List.getElem?_set_self
                                            Hstid_helpee_src_set_length]
                                        · rw [List.set_set]
                                          have Hsrc_loop_job :
                                              loopAfterYield_s =
                                                (r <- ⇓sb(msk_scp
                                                  (HelpingOn.scopes
                                                    mn)
                                                  msk_true)
                                                  (SModTr.trans
                                                    (Γ := Γ)
                                                    (α := α)
                                                    (β := β)
                                                    (∅ :
                                                      specmap.{g+1}
                                                        «Σ»)
                                                    (SB.sandbox
                                                      (msk_pure
                                                        («Σ» := «Σ»))
                                                      (jobs
                                                        argj))) ;;
                                                  jobK_s_direct
                                                    r) := by
                                            simp
                                              [loopAfterYield_s,
                                                jobK_s_direct,
                                                HelpingOn.scopes,
                                                HelpingOff.scopes,
                                                SRed.bind,
                                                SRed.ret,
                                                SBRed.bind,
                                                SBRed.ret,
                                                Red.bind,
                                                itreeS.bind_bind,
                                                itreeS.bind_ret_l,
                                                ITree.on_left]
                                          have Htgt_loop_job :
                                              loopAfterYield_t =
                                                (r <- ⇓sb(msk_scp
                                                  (HelpingOff.scopes
                                                    mn)
                                                  msk_true)
                                                  (SModTr.trans
                                                    (Γ := Γ)
                                                    (α := α)
                                                    (β := β)
                                                    (∅ :
                                                      specmap.{g+1}
                                                        «Σ»)
                                                    (SB.sandbox
                                                      (msk_pure
                                                        («Σ» := «Σ»))
                                                      (jobs
                                                        argj))) ;;
                                                  jobK_t_direct
                                                    r) := by
                                            simp
                                              [loopAfterYield_t,
                                                jobK_t_direct,
                                                HelpingOn.scopes,
                                                HelpingOff.scopes,
                                                SRed.bind,
                                                SRed.ret,
                                                SBRed.bind,
                                                SBRed.ret,
                                                Red.bind,
                                                itreeS.bind_bind,
                                                itreeS.bind_ret_l,
                                                ITree.on_left]
                                          rw [Hsrc_loop_job,
                                            Htgt_loop_job]
                                          refine
                                            GSimAux.gsim_flag
                                              (p_s1 :=
                                                smj_bot)
                                              (p_t1 :=
                                                smj_bot)
                                              (p_s :=
                                                smj_top)
                                              (p_t :=
                                                smj_top)
                                              (smj_le_bot smj_top)
                                              (smj_le_bot smj_top)
                                              ?_
                                          refine gsim_jobs_both_view
                                            (Γ := Γ)
                                            («Σ» := «Σ»)
                                            (α := α)
                                            (β := β)
                                            (τ := τ)
                                            (r := Bot7)
                                            (g := rr2)
                                            (iprop(HelpingResources.HelpAuth reqmap ∗
                                              HelpingResources.HelpRun reqmap) : iProp «Σ»)
                                            (job :=
                                              jobs argj)
                                            (RR := fun ret_src
                                                ret_tgt :
                                                threadRet.{g+1}
                                                  «Σ» =>
                                              ret_src.2 =
                                                ret_tgt.2)
                                            (st_s :=
                                              yieldSrcState
                                                ths
                                                mtid_helpee
                                                st_ctx)
                                            (st_t :=
                                              yieldTgtState
                                                ths mtid
                                                st_ctx)
                                            (prog_s := progS)
                                            (prog_t := progT)
                                            (tid_s :=
                                              stid_helpee)
                                            (tid_t := stid)
                                            (tp_s :=
                                              srcPoolAfterHelper)
                                            (tp_t :=
                                              tgtPool)
                                            (sp := (∅ :
                                              specmap.{g+1}
                                                «Σ»))
                                            (k_s :=
                                              jobK_s_direct)
                                            (k_t :=
                                              jobK_t_direct)
                                            (res_t := rtj)
                                            (res_s := rsj)
                                            (mn := mn)
                                            Hstid_helpee_src_set_length
                                            Hstid_tgt_map_length
                                            Hrsj Hrj ?_
                                          intro rt4 rs4 ret4
                                            Hrs4 Hr4
                                          cases ret4 with
                                          | inl arg4 =>
                                              let loopAfterTau_s4 :
                                                  Citree.{g+1}
                                                    (crisE.{g+1}
                                                      «Σ»)
                                                    Any.t.{g+1} :=
                                                jobLoop_s
                                                  arg4
                                              let loopAfterTau_t4 :
                                                  Citree.{g+1}
                                                    (crisE.{g+1}
                                                      «Σ»)
                                                    Any.t.{g+1} :=
                                                jobLoop_t
                                                  arg4
                                              refine
                                                gsim_tau_src
                                                  (k :=
                                                    loopAfterTau_s4)
                                                  (Hi := by
                                                    simp
                                                      [List.getElem?_set_self
                                                        Hstid_helpee_src_set_length,
                                                        srcPoolAfterHelper,
                                                        loopAfterTau_s4,
                                                        jobLoop_s,
                                                        jobK_s_direct,
                                                        SRed.bind,
                                                        SRed.tau,
                                                        SRed.ret,
                                                        SBRed.bind,
                                                        SBRed.tau,
                                                        SBRed.ret,
                                                        itreeS.bind_tau,
                                                        itreeS.bind_bind,
                                                        itreeS.bind_ret_l,
                                                        ITree.on_left])
                                                  ?_
                                              refine
                                                gsim_tau_tgt
                                                  (k :=
                                                    loopAfterTau_t4)
                                                  (Hi := by
                                                    simp
                                                      [List.getElem?_set_self
                                                        Hstid_tgt_map_length,
                                                        tgtPool,
                                                        loopAfterTau_t4,
                                                        jobLoop_t,
                                                        jobK_t_direct,
                                                        SRed.bind,
                                                        SRed.tau,
                                                        SRed.ret,
                                                        SBRed.bind,
                                                        SBRed.tau,
                                                        SBRed.ret,
                                                        itreeS.bind_tau,
                                                        itreeS.bind_bind,
                                                        itreeS.bind_ret_l,
                                                        ITree.on_left])
                                                  ?_
                                              rw [List.set_set,
                                                List.set_set]
                                              apply
                                                Paco.gpaco7_step
                                                  (gf_mon :=
                                                    gsim_mon)
                                              apply
                                                _gsim.gsim_progress
                                                  (ps0 :=
                                                    smj_bot)
                                                  (pt0 :=
                                                    smj_bot)
                                              · gbase
                                                apply CIH2
                                                refine
                                                  ⟨rfl,
                                                    rfl,
                                                    HEq.rfl,
                                                    rt4,
                                                    rs4,
                                                    arg4,
                                                    rfl,
                                                    rfl,
                                                    HEq.rfl,
                                                    HEq.rfl,
                                                    Hrs4,
                                                    Hr4⟩
                                              · rfl
                                              · rfl
                                          | inr ret4 =>
                                              exact
                                                Hfinish_done
                                                  rr2 LEg
                                                  rt4 rs4 ret4
                                                  Hrs4 Hr4
                                      · intro Hmtid
                                        constructor
                                        · rw [List.getElem?_map,
                                            hmtid_s]
                                          rfl
                                        · intro mtid_t1
                                            stid_t1
                                            Hmtid_t1
                                          refine ⟨mtid_t1,
                                            stid_t1,
                                            Hmtid_t1, ?_⟩
                                          intro rt2 rs2 Hrs2 Hr2
                                          rw [List.set_set,
                                            List.set_set]
                                          let helperLoop_s :
                                              Citree.{g+1}
                                                (lmodE.{g+1} (GRAUR «Σ»))
                                                Any.t.{g+1} :=
                                            helperAfterYield_s
                                          let helperLoop_t :
                                              Citree.{g+1}
                                                (lmodE.{g+1} (GRAUR «Σ»))
                                                Any.t.{g+1} :=
                                            ⇓cris
                                              (Tau
                                                ((⇓sb(msk_scp
                                                  (HelpingOff.scopes
                                                    mn)
                                                  msk_true)
                                                  (option_Assume
                                                    (Γ := Γ)
                                                    («Σ» := «Σ»)
                                                    (α := α)
                                                    (β := β)
                                                    N_helpee ;;;
                                                    SModTr.trans
                                                      (Γ := Γ)
                                                      (α := α)
                                                      (β := β)
                                                      (∅ :
                                                        specmap.{g+1}
                                                          «Σ»)
                                                      (Sch.yield_namespace
                                                        (E :=
                                                          crisE.{g+1}
                                                            «Σ»)
                                                        («Σ» := «Σ»)
                                                        (α := α)
                                                        (β := β)
                                                        N_helpee))) ;;;
                                                  loopAfterYield_t))
                                          let helpeeLoop_s :
                                              Citree.{g+1}
                                                (lmodE.{g+1} (GRAUR «Σ»))
                                                Any.t.{g+1} :=
                                            ⇓cris
                                              (Tau
                                                ((⇓sb(msk_scp
                                                  (HelpingOff.scopes
                                                    mn)
                                                  msk_true)
                                                  (option_Assume
                                                    (Γ := Γ)
                                                    («Σ» := «Σ»)
                                                    (α := α)
                                                    (β := β)
                                                    N_helpee ;;;
                                                    SModTr.trans
                                                      (Γ := Γ)
                                                      (α := α)
                                                      (β := β)
                                                      (∅ :
                                                        specmap.{g+1}
                                                          «Σ»)
                                                      (Sch.yield_namespace
                                                        (E :=
                                                          crisE.{g+1}
                                                            «Σ»)
                                                        («Σ» := «Σ»)
                                                        (α := α)
                                                        (β := β)
                                                        N_helpee))) ;;;
                                                  loopAfterYield_s))
                                          let helpeeLoop_t :
                                              Citree.{g+1}
                                                (lmodE.{g+1} (GRAUR «Σ»))
                                                Any.t.{g+1} :=
                                            helpee_t
                                          let helperLoopTag :
                                              HelpThreadTag.{g} :=
                                            some
                                              (Sum.inr
                                                (rid,
                                                  (argj,
                                                    N_helpee)))
                                          let helpeeLoopTag :
                                              HelpThreadTag.{g} :=
                                            some
                                              (Sum.inl
                                                (rid,
                                                  help_state.InProgress,
                                                  some
                                                    (argj,
                                                      N_helpee)))
                                          let tl_loop :
                                              List
                                                (HelpThreadPair.{g} («Σ» := «Σ»)) :=
                                            (tl.set
                                                stid_helpee
                                                ((helpeeLoop_s,
                                                    helpeeLoop_t),
                                                  helpeeLoopTag)).set
                                              stid
                                              ((helperLoop_s,
                                                  helperLoop_t),
                                                helperLoopTag)
                                          have Hhelper_rel_loop :
                                              help_rel
                                                (Γ := Γ)
                                                (α := α)
                                                (β := β)
                                                (τ := τ)
                                                (mn := mn)
                                                (msk := msk)
                                                jobs
                                                helperLoop_s
                                                helperLoop_t
                                                helperLoopTag := by
                                            dsimp
                                              [helperLoop_s,
                                                helperLoop_t,
                                                helperLoopTag]
                                            refine
                                              help_rel.help_rel_helper_inprogress
                                                (Γ := Γ)
                                                (α := α)
                                                (β := β)
                                                (τ := τ)
                                                (mn := mn)
                                                (msk := msk)
                                                (jobs := jobs)
                                                (arg := argj)
                                                (N_helper :=
                                                  N_helper)
                                                (N_helpee :=
                                                  N_helpee)
                                                (rid := rid)
                                                (itr_s :=
                                                  helperAfterYield_s)
                                                (itr_t :=
                                                  ⇓cris
                                                    (Tau
                                                      ((⇓sb(msk_scp
                                                        (HelpingOff.scopes
                                                          mn)
                                                        msk_true)
                                                        (option_Assume
                                                          (Γ := Γ)
                                                          («Σ» := «Σ»)
                                                          (α := α)
                                                          (β := β)
                                                          N_helpee ;;;
                                                          SModTr.trans
                                                            (Γ := Γ)
                                                            (α := α)
                                                            (β := β)
                                                            (∅ :
                                                              specmap.{g+1}
                                                                «Σ»)
                                                            (Sch.yield_namespace
                                                              (E :=
                                                                crisE.{g+1}
                                                                  «Σ»)
                                                              («Σ» := «Σ»)
                                                              (α := α)
                                                              (β := β)
                                                              N_helpee))) ;;;
                                                        loopAfterYield_t)))
                                                (ktr_s := ktr_s)
                                                (ktr_t := ktr_t)
                                                ?_ ?_ Hkont
                                            · simp
                                                [helperAfterYield_s,
                                                  afterHelperAssume_s,
                                                  HelpingOn.scopes,
                                                  HelpingOff.scopes,
                                                  SRed.bind,
                                                  option_Assume_sred,
                                                  SRed.ret,
                                                  SBRed.bind,
                                                  SBRed.ret,
                                                  itreeS.bind_bind,
                                                  itreeS.bind_ret_l]
                                            · simp
                                                [helper_inprogress_t,
                                                  loopAfterYield_t,
                                                  jobK_t_direct,
                                                  HelpingOn.scopes,
                                                  HelpingOff.scopes,
                                                  SRed.bind,
                                                  SRed.ret,
                                                  SBRed.bind,
                                                  SBRed.ret,
                                                  itreeS.bind_bind,
                                                  itreeS.bind_ret_l,
                                                  ITree.on_left]
                                              congr
                                              funext _
                                              congr
                                              funext _
                                              congr
                                              funext ret
                                              congr
                                              cases ret <;> rfl
                                          have Hhelpee_rel_loop :
                                              help_rel
                                                (Γ := Γ)
                                                (α := α)
                                                (β := β)
                                                (τ := τ)
                                                (mn := mn)
                                                (msk := msk)
                                                jobs
                                                helpeeLoop_s
                                                helpeeLoop_t
                                                helpeeLoopTag := by
                                            dsimp
                                              [helpeeLoop_s,
                                                helpeeLoop_t,
                                                helpeeLoopTag]
                                            refine
                                              help_rel.help_rel_helpee_inprogress
                                                (Γ := Γ)
                                                (α := α)
                                                (β := β)
                                                (τ := τ)
                                                (mn := mn)
                                                (msk := msk)
                                                (jobs := jobs)
                                                (arg := argj)
                                                (jobarg := jobarg)
                                                (N := N_helpee)
                                                (rid := rid)
                                                (itr_s :=
                                                  ⇓cris
                                                    (Tau
                                                      ((⇓sb(msk_scp
                                                        (HelpingOff.scopes
                                                          mn)
                                                        msk_true)
                                                        (option_Assume
                                                          (Γ := Γ)
                                                          («Σ» := «Σ»)
                                                          (α := α)
                                                          (β := β)
                                                          N_helpee ;;;
                                                          SModTr.trans
                                                            (Γ := Γ)
                                                            (α := α)
                                                            (β := β)
                                                            (∅ :
                                                              specmap.{g+1}
                                                                «Σ»)
                                                            (Sch.yield_namespace
                                                              (E :=
                                                                crisE.{g+1}
                                                                  «Σ»)
                                                              («Σ» := «Σ»)
                                                              (α := α)
                                                              (β := β)
                                                              N_helpee))) ;;;
                                                        loopAfterYield_s)))
                                                (itr_t := helpee_t)
                                                (ktr_s :=
                                                  ktr_s_helpee)
                                                (ktr_t :=
                                                  ktr_t_helpee)
                                                ?_ ?_
                                                Hkont_helpee
                                            · simp
                                                [helpee_inprogress_s,
                                                  loopAfterYield_s,
                                                  jobK_s_direct,
                                                  HelpingOn.scopes,
                                                  HelpingOff.scopes,
                                                  SRed.bind,
                                                  option_Assume_sred,
                                                  SRed.ret,
                                                  SBRed.bind,
                                                  SBRed.ret,
                                                  Red.bind,
                                                  itreeS.bind_bind,
                                                  itreeS.bind_ret_l,
                                                  ITree.on_left]
                                              rfl
                                            · exact
                                                Htgt_helpee_eq
                                          have Hhelpee_tag :
                                              (tl.map
                                                  (fun item :
                                                    (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                                    item.2))[stid_helpee]? =
                                                some
                                                  (some
                                                    (Sum.inl
                                                      (rid,
                                                        help_state.InProgress,
                                                        some
                                                          (arg,
                                                            N_helpee)))) := by
                                            simp
                                              [List.getElem?_map,
                                                Hhelpee_lookup]
                                          have Hreqmap_base :
                                              reqmap_rel
                                                tl
                                                reqmap := by
                                            exact
                                              ⟨Hnodup_reqmap,
                                                ⟨f,
                                                  Hf_inj,
                                                  Hf_some,
                                                  Hf_match⟩,
                                                Hreq_lookup,
                                                Hreq_pend⟩
                                          have Hreq_inprogress :
                                              PartialMap.get?
                                                  reqmap
                                                  rid =
                                                some
                                                  help_state.InProgress :=
                                            Hreq_lookup
                                              stid_helpee
                                              rid
                                              help_state.InProgress
                                              (some
                                                (arg,
                                                  N_helpee))
                                              Hhelpee_tag
                                          have Hreqmap_loop_insert :
                                              reqmap_rel
                                                tl_loop
                                                (PartialMap.insert
                                                  reqmap
                                                  rid
                                                  help_state.InProgress) := by
                                            dsimp
                                              [tl_loop,
                                                helperLoopTag,
                                                helpeeLoopTag]
                                            exact
                                              reqmap_rel_id_2
                                                tl
                                                reqmap
                                                stid
                                                stid_helpee
                                                rid
                                                (arg,
                                                  N_helpee)
                                                (argj,
                                                  N_helpee)
                                                (helperLoop_s,
                                                  helperLoop_t)
                                                (helpeeLoop_s,
                                                  helpeeLoop_t)
                                                Hhelper_tag
                                                Hhelpee_tag
                                                Hreqmap_base
                                                ⟨f,
                                                  Hf_inj,
                                                  Hf_some,
                                                  Hf_match,
                                                  Hfstid⟩
                                          have Hreqmap_loop :
                                              reqmap_rel
                                                tl_loop
                                                reqmap := by
                                            exact
                                              reqmap_rel_of_map_equiv
                                                tl_loop
                                                (PartialMap.insert
                                                  reqmap
                                                  rid
                                                  help_state.InProgress)
                                                reqmap
                                                (PartialMap.equiv.symm
                                                  _
                                                  _
                                                  (Iris.Std.insert_id
                                                    Hreq_inprogress))
                                                Hreqmap_loop_insert
                                          have Hlookup_loop :
                                              ∀ (i :
                                                  Nat)
                                                (old_s
                                                  old_t :
                                                  Citree.{g+1}
                                                    (lmodE.{g+1} (GRAUR «Σ»))
                                                    Any.t.{g+1})
                                                (old_tag :
                                                  HelpThreadTag.{g}),
                                                tl_loop[i]? =
                                                    some
                                                      ((old_s,
                                                        old_t),
                                                        old_tag) →
                                                  help_rel
                                                      (Γ := Γ)
                                                      (α := α)
                                                      (β := β)
                                                      (τ := τ)
                                                      (mn := mn)
                                                      (msk := msk)
                                                      jobs
                                                      old_s
                                                      old_t
                                                      old_tag ∧
                                                    match old_tag with
                                                    | some
                                                        (Sum.inl
                                                          (_,
                                                            help_state.Pend
                                                              _
                                                              _,
                                                            _))
                                                    | some
                                                        (Sum.inl
                                                          (_,
                                                            help_state.InProgress,
                                                            _)) =>
                                                        ∃ (mtid_i :
                                                          Nat)
                                                          (ro_i :
                                                            Option
                                                              SAny.t.{g}),
                                                          ths[mtid_i]? =
                                                            some
                                                              (i,
                                                                ro_i)
                                                    | _ => True := by
                                            intro i old_s
                                              old_t old_tag
                                              Hget
                                            by_cases Hi :
                                                i = stid
                                            · subst i
                                              dsimp
                                                [tl_loop]
                                                at Hget
                                              have Hstid_loop_length :
                                                  stid <
                                                    (tl.set
                                                        stid_helpee
                                                        ((helpeeLoop_s,
                                                            helpeeLoop_t),
                                                          helpeeLoopTag)).length := by
                                                simpa
                                                  [List.length_set]
                                                  using
                                                    Hstid_cur_length
                                              rw [List.getElem?_set_self
                                                Hstid_loop_length] at Hget
                                              simp at Hget
                                              rcases Hget with
                                                ⟨⟨h_s,
                                                    h_t⟩,
                                                  h_tag⟩
                                              cases h_s
                                              cases h_t
                                              cases h_tag
                                              exact
                                                ⟨Hhelper_rel_loop,
                                                  trivial⟩
                                            · by_cases Hhelpee_i :
                                                i =
                                                  stid_helpee
                                              · subst i
                                                dsimp
                                                  [tl_loop]
                                                  at Hget
                                                rw [List.getElem?_set_ne
                                                  Hstid_ne_helpee] at Hget
                                                rw [List.getElem?_set_self
                                                  Hstid_helpee_length] at Hget
                                                simp at Hget
                                                rcases Hget with
                                                  ⟨⟨h_s,
                                                      h_t⟩,
                                                    h_tag⟩
                                                cases h_s
                                                cases h_t
                                                cases h_tag
                                                exact
                                                  ⟨Hhelpee_rel_loop,
                                                    ⟨mtid_helpee,
                                                      ro_helpee,
                                                      Hmtid_helpee⟩⟩
                                              · have Hget_old :
                                                  tl[i]? =
                                                    some
                                                      ((old_s,
                                                        old_t),
                                                        old_tag) := by
                                                  dsimp
                                                    [tl_loop]
                                                    at Hget
                                                  rw [List.getElem?_set_ne
                                                    (by
                                                      intro h
                                                      exact
                                                        Hi
                                                          h.symm)] at Hget
                                                  rw [List.getElem?_set_ne
                                                    (by
                                                      intro h
                                                      exact
                                                        Hhelpee_i
                                                          h.symm)] at Hget
                                                  exact
                                                    Hget
                                                exact
                                                  Hlookup
                                                    i
                                                    old_s
                                                    old_t
                                                    old_tag
                                                    Hget_old
                                          have Hst_src_loop :
                                              FinMap.map_Forall
                                                (fun _ (v :
                                                  Option
                                                    Any.t.{g+1}) =>
                                                  v.isSome =
                                                    true)
                                                (yieldSrcState
                                                  ths
                                                  mtid_t1
                                                  st_ctx) := by
                                            rw [← yieldSrcState_insert_v_tid
                                              ths mtid
                                              mtid_t1
                                              st_ctx
                                              Hst_src]
                                            exact
                                              map_Forall_insert_some_state
                                                (yieldSrcState
                                                  ths mtid
                                                  st_ctx)
                                                SchI.v_tid
                                                (Any.upcast
                                                  (T :=
                                                    SchNat.{g})
                                                  (ULift.up
                                                    mtid_t1))
                                                Hst_src
                                          have Hst_tgt_loop :
                                              FinMap.map_Forall
                                                (fun _ (v :
                                                  Option Any.t.{g+1}) =>
                                                  v.isSome = true)
                                                (yieldTgtState ths mtid_t1
                                                  st_ctx) := by
                                            exact Hst_src_loop
                                          have Hsrc_map_loop :
                                              tl_loop.map
                                                  (fun x :
                                                    (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                                    (x.1.1 :
                                                      lmodThread.{g+1}
                                                        «Σ»)) =
                                                srcPoolAfterHelper.set
                                                  stid_helpee
                                                  helpeeLoop_s := by
                                            dsimp
                                              [tl_loop,
                                                srcPoolAfterHelper,
                                                helperLoop_s]
                                            rw [helpThreadPair_map_set_src,
                                              helpThreadPair_map_set_src]
                                            rw [list_set_comm_of_ne
                                              (l :=
                                                tl.map
                                                  (fun x :
                                                    (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                                    (x.1.1 :
                                                      lmodThread.{g+1}
                                                        «Σ»)))
                                              (i :=
                                                stid_helpee)
                                              (j := stid)
                                              (a :=
                                                helpeeLoop_s)
                                              (b :=
                                                helperAfterYield_s)
                                              (by
                                                intro h
                                                exact
                                                  Hstid_ne_helpee
                                                    h.symm)]
                                          have Htgt_helpee_get :
                                              tgtPool[stid_helpee]? =
                                                some
                                                  helpeeLoop_t := by
                                            simp
                                              [tgtPool,
                                                helpeeLoop_t,
                                                List.getElem?_map,
                                                Hhelpee_lookup]
                                          have Htgt_set_helpee :
                                              tgtPool.set
                                                  stid_helpee
                                                  helpeeLoop_t =
                                                tgtPool :=
                                            list_set_eq_self_of_getElem?_eq_some
                                              tgtPool
                                              stid_helpee
                                              helpeeLoop_t
                                              Htgt_helpee_get
                                          have Htgt_map_loop :
                                              tl_loop.map
                                                  (fun x :
                                                    (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                                    (x.1.2 :
                                                      lmodThread.{g+1}
                                                        «Σ»)) =
                                                tgtPool.set
                                                  stid
                                                  helperLoop_t := by
                                            dsimp
                                              [tl_loop,
                                                helperLoop_t,
                                                helpeeLoop_t]
                                            rw [helpThreadPair_map_set_tgt,
                                              helpThreadPair_map_set_tgt]
                                            change
                                              (tgtPool.set
                                                    stid_helpee
                                                    helpeeLoop_t).set
                                                  stid
                                                  helperLoop_t =
                                                tgtPool.set
                                                  stid
                                                  helperLoop_t
                                            rw [Htgt_set_helpee]
                                          exact
                                            Paco.gpaco7_mon
                                              (by
                                                rw [← Hsrc_map_loop,
                                                  ← Htgt_map_loop]
                                                apply
                                                  Paco.gpaco7_step
                                                    (gf_mon :=
                                                      gsim_mon)
                                                apply
                                                  _gsim.gsim_progress
                                                    (ps0 :=
                                                      smj_mid)
                                                    (pt0 :=
                                                      smj_mid)
                                                · gbase
                                                  apply
                                                    CIH
                                                  refine
                                                    ⟨rfl,
                                                      rfl,
                                                      HEq.rfl,
                                                      rt2,
                                                      rs2,
                                                      smj_mid,
                                                      smj_mid,
                                                      tl_loop,
                                                      mtid_t1,
                                                      stid_t1,
                                                      ths,
                                                      st_ctx,
                                                      reqmap,
                                                      rfl,
                                                      rfl,
                                                      HEq.rfl,
                                                      HEq.rfl,
                                                      Hreqmap_loop,
                                                      Hlookup_loop,
                                                      Hst_src_loop,
                                                      Hst_tgt_loop,
                                                      ⟨Hrs2, Hr2⟩⟩
                                                · exact
                                                    smj_lt_mid_top
                                                · exact
                                                    smj_lt_mid_top)
                                              (by
                                                intro R0
                                                  R1 RR0
                                                  ps0 pt0
                                                  isrc itgt h
                                                exact h)
                                              LEg
                                | inr ret1 =>
                                    exact
                                      Hfinish_done rr
                                        (by
                                          intro R0 R1
                                            RR0 ps0 pt0
                                            isrc itgt h
                                          exact h)
                                        rt2 rs2 ret1 Hrs2 Hr2
                        · exact
                            by
                              intro Hmtid_helpee_map
                              constructor
                              · simp [List.getElem?_map,
                                  hmtid_s]
                              · intro mtid_t1 stid_t1
                                  Hmtid_t1
                                refine ⟨mtid_t1,
                                  stid_t1, Hmtid_t1,
                                  ?_⟩
                                intro rt2 rs2 Hrs2 Hr2
                                rw [List.set_set,
                                  List.set_set]
                                let helperLoop_s :
                                    Citree.{g+1}
                                      (lmodE.{g+1} (GRAUR «Σ»))
                                      Any.t.{g+1} :=
                                  helperAfterYield_s
                                let helperLoop_t :
                                    Citree.{g+1}
                                      (lmodE.{g+1} (GRAUR «Σ»))
                                      Any.t.{g+1} :=
                                  ⇓cris
                                    (Tau
                                      ((⇓sb(msk_scp
                                        (HelpingOff.scopes
                                          mn)
                                        msk_true)
                                        (option_Assume
                                          (Γ := Γ)
                                          («Σ» := «Σ»)
                                          (α := α)
                                          (β := β)
                                          N_helpee ;;;
                                          SModTr.trans
                                            (Γ := Γ)
                                            (α := α)
                                            (β := β)
                                            (∅ :
                                              specmap.{g+1}
                                                «Σ»)
                                            (Sch.yield_namespace
                                              (E :=
                                                crisE.{g+1}
                                                  «Σ»)
                                              («Σ» := «Σ»)
                                              (α := α)
                                              (β := β)
                                              N_helpee))) ;;;
                                        afterYield_helper_t))
                                let helpeeLoop_s :
                                    Citree.{g+1}
                                      (lmodE.{g+1} (GRAUR «Σ»))
                                      Any.t.{g+1} :=
                                  ⇓cris
                                    (Tau
                                      ((⇓sb(msk_scp
                                        (HelpingOff.scopes
                                          mn)
                                        msk_true)
                                        (option_Assume
                                          (Γ := Γ)
                                          («Σ» := «Σ»)
                                          (α := α)
                                          (β := β)
                                          N_helpee ;;;
                                          SModTr.trans
                                            (Γ := Γ)
                                            (α := α)
                                            (β := β)
                                            (∅ :
                                              specmap.{g+1}
                                                «Σ»)
                                            (Sch.yield_namespace
                                              (E :=
                                                crisE.{g+1}
                                                  «Σ»)
                                              («Σ» := «Σ»)
                                              (α := α)
                                              (β := β)
                                              N_helpee))) ;;;
                                        afterYield_helpee_s))
                                let helpeeLoop_t :
                                    Citree.{g+1}
                                      (lmodE.{g+1} (GRAUR «Σ»))
                                      Any.t.{g+1} :=
                                  helpee_t
                                let helperLoopTag :
                                    HelpThreadTag.{g} :=
                                  some
                                    (Sum.inr
                                      (rid, arg,
                                        N_helpee))
                                let helpeeLoopTag :
                                    HelpThreadTag.{g} :=
                                  some
                                    (Sum.inl
                                      (rid,
                                        help_state.InProgress,
                                        some
                                          (arg,
                                            N_helpee)))
                                let tl_loop :
                                    List
                                      (HelpThreadPair.{g} («Σ» := «Σ»)) :=
                                  (tl.set stid_helpee
                                    ((helpeeLoop_s,
                                        helpeeLoop_t),
                                      helpeeLoopTag)).set
                                    stid
                                    ((helperLoop_s,
                                        helperLoop_t),
                                      helperLoopTag)
                                have Hhelper_rel_loop :
                                    help_rel
                                      (Γ := Γ)
                                      (α := α)
                                      (β := β)
                                      (τ := τ)
                                      (mn := mn)
                                      (msk := msk)
                                      jobs
                                      helperLoop_s
                                      helperLoop_t
                                      helperLoopTag := by
                                  dsimp
                                    [helperLoop_s,
                                      helperLoop_t,
                                      helperLoopTag]
                                  refine
                                    help_rel.help_rel_helper_inprogress
                                      (Γ := Γ)
                                      (α := α)
                                      (β := β)
                                      (τ := τ)
                                      (mn := mn)
                                      (msk := msk)
                                      (jobs := jobs)
                                      (arg := arg)
                                      (N_helper :=
                                        N_helper)
                                      (N_helpee :=
                                        N_helpee)
                                      (rid := rid)
                                      (itr_s :=
                                        helperAfterYield_s)
                                      (itr_t :=
                                        ⇓cris
                                          (Tau
                                            ((⇓sb(msk_scp
                                              (HelpingOff.scopes
                                                mn)
                                              msk_true)
                                              (option_Assume
                                                (Γ := Γ)
                                                («Σ» := «Σ»)
                                                (α := α)
                                                (β := β)
                                                N_helpee ;;;
                                                SModTr.trans
                                                  (Γ := Γ)
                                                  (α := α)
                                                  (β := β)
                                                  (∅ :
                                                    specmap.{g+1}
                                                      «Σ»)
                                                  (Sch.yield_namespace
                                                    (E :=
                                                      crisE.{g+1}
                                                        «Σ»)
                                                    («Σ» := «Σ»)
                                                    (α := α)
                                                    (β := β)
                                                    N_helpee))) ;;;
                                              afterYield_helper_t)))
                                      (ktr_s := ktr_s)
                                      (ktr_t := ktr_t)
                                      ?_ ?_ Hkont
                                  · simp
                                      [helperAfterYield_s,
                                        afterHelperAssume_s,
                                        HelpingOn.scopes,
                                        HelpingOff.scopes,
                                        SRed.bind,
                                        option_Assume_sred,
                                        SRed.ret,
                                        SBRed.bind,
                                        SBRed.ret,
                                        itreeS.bind_bind,
                                        itreeS.bind_ret_l]
                                  · simp
                                      [helper_inprogress_t,
                                        afterYield_helper_t,
                                        HelpingOn.scopes,
                                        HelpingOff.scopes,
                                        SRed.bind,
                                        SRed.ret,
                                        SBRed.bind,
                                        SBRed.ret,
                                        itreeS.bind_bind,
                                        itreeS.bind_ret_l,
                                        ITree.on_left]
                                    rfl
                                have Hhelpee_rel_loop :
                                    help_rel
                                      (Γ := Γ)
                                      (α := α)
                                      (β := β)
                                      (τ := τ)
                                      (mn := mn)
                                      (msk := msk)
                                      jobs
                                      helpeeLoop_s
                                      helpeeLoop_t
                                      helpeeLoopTag := by
                                  dsimp
                                    [helpeeLoop_s,
                                      helpeeLoop_t,
                                      helpeeLoopTag]
                                  refine
                                    help_rel.help_rel_helpee_inprogress
                                      (Γ := Γ)
                                      (α := α)
                                      (β := β)
                                      (τ := τ)
                                      (mn := mn)
                                      (msk := msk)
                                      (jobs := jobs)
                                      (arg := arg)
                                      (jobarg := jobarg)
                                      (N :=
                                        N_helpee)
                                      (rid := rid)
                                      (itr_s :=
                                        ⇓cris
                                          (Tau
                                            ((⇓sb(msk_scp
                                              (HelpingOff.scopes
                                                mn)
                                              msk_true)
                                              (option_Assume
                                                (Γ := Γ)
                                                («Σ» := «Σ»)
                                                (α := α)
                                                (β := β)
                                                N_helpee ;;;
                                                SModTr.trans
                                                  (Γ := Γ)
                                                  (α := α)
                                                  (β := β)
                                                  (∅ :
                                                    specmap.{g+1}
                                                      «Σ»)
                                                  (Sch.yield_namespace
                                                    (E :=
                                                      crisE.{g+1}
                                                        «Σ»)
                                                    («Σ» := «Σ»)
                                                    (α := α)
                                                    (β := β)
                                                    N_helpee))) ;;;
                                              afterYield_helpee_s)))
                                      (itr_t :=
                                        helpee_t)
                                      (ktr_s :=
                                        ktr_s_helpee)
                                      (ktr_t :=
                                        ktr_t_helpee)
                                      ?_ ?_
                                      Hkont_helpee
                                  · simp
                                      [helpee_inprogress_s,
                                        afterYield_helpee_s,
                                        HelpingOn.scopes,
                                        HelpingOff.scopes,
                                        SRed.bind,
                                        option_Assume_sred,
                                        SRed.ret,
                                        SBRed.bind,
                                        SBRed.ret,
                                        Red.bind,
                                        itreeS.bind_bind,
                                        itreeS.bind_ret_l,
                                        ITree.on_left]
                                    rfl
                                  · exact
                                      Htgt_helpee_eq
                                have Hhelpee_tag :
                                    (tl.map
                                        (fun item :
                                          (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                          item.2))[stid_helpee]? =
                                      some
                                        (some
                                          (Sum.inl
                                            (rid,
                                              help_state.InProgress,
                                              some
                                                (arg,
                                                  N_helpee)))) := by
                                  simp
                                    [List.getElem?_map,
                                      Hhelpee_lookup]
                                have Hreqmap_base :
                                    reqmap_rel tl
                                      reqmap := by
                                  exact
                                    ⟨Hnodup_reqmap,
                                      ⟨f, Hf_inj,
                                        Hf_some,
                                        Hf_match⟩,
                                      Hreq_lookup,
                                      Hreq_pend⟩
                                have Hreq_inprogress :
                                    PartialMap.get?
                                        reqmap
                                        rid =
                                      some
                                        help_state.InProgress :=
                                  Hreq_lookup
                                    stid_helpee
                                    rid
                                    help_state.InProgress
                                    (some
                                      (arg,
                                        N_helpee))
                                    Hhelpee_tag
                                have Hreqmap_loop_insert :
                                    reqmap_rel
                                      tl_loop
                                      (PartialMap.insert
                                        reqmap
                                        rid
                                        help_state.InProgress) := by
                                  dsimp
                                    [tl_loop,
                                      helperLoopTag,
                                      helpeeLoopTag]
                                  exact
                                    reqmap_rel_id_2
                                      tl reqmap
                                      stid
                                      stid_helpee
                                      rid
                                      (arg,
                                        N_helpee)
                                      (arg,
                                        N_helpee)
                                      (helperLoop_s,
                                        helperLoop_t)
                                      (helpeeLoop_s,
                                        helpeeLoop_t)
                                      Hhelper_tag
                                      Hhelpee_tag
                                      Hreqmap_base
                                      ⟨f, Hf_inj,
                                        Hf_some,
                                        Hf_match,
                                        Hfstid⟩
                                have Hreqmap_loop :
                                    reqmap_rel
                                      tl_loop
                                      reqmap := by
                                  exact
                                    reqmap_rel_of_map_equiv
                                      tl_loop
                                      (PartialMap.insert
                                        reqmap
                                        rid
                                        help_state.InProgress)
                                      reqmap
                                      (PartialMap.equiv.symm
                                        _ _
                                        (Iris.Std.insert_id
                                          Hreq_inprogress))
                                      Hreqmap_loop_insert
                                have Hlookup_loop :
                                    ∀ (i : Nat)
                                      (old_s old_t :
                                        Citree.{g+1}
                                          (lmodE.{g+1} (GRAUR «Σ»))
                                          Any.t.{g+1})
                                      (old_tag :
                                        HelpThreadTag.{g}),
                                      tl_loop[i]? =
                                          some
                                            ((old_s,
                                              old_t),
                                              old_tag) →
                                        help_rel
                                            (Γ := Γ)
                                            (α := α)
                                            (β := β)
                                            (τ := τ)
                                            (mn := mn)
                                            (msk := msk)
                                            jobs
                                            old_s
                                            old_t
                                            old_tag ∧
                                          match old_tag with
                                          | some
                                              (Sum.inl
                                                (_,
                                                  help_state.Pend
                                                    _
                                                    _,
                                                  _))
                                          | some
                                              (Sum.inl
                                                (_,
                                                  help_state.InProgress,
                                                  _)) =>
                                              ∃ (mtid_i :
                                                Nat)
                                                (ro_i :
                                                  Option
                                                    SAny.t.{g}),
                                                ths[mtid_i]? =
                                                  some
                                                    (i,
                                                      ro_i)
                                          | _ => True := by
                                  intro i old_s
                                    old_t old_tag
                                    Hget
                                  by_cases Hi :
                                      i = stid
                                  · subst i
                                    dsimp
                                      [tl_loop]
                                      at Hget
                                    have Hstid_loop_length :
                                        stid <
                                          (tl.set
                                              stid_helpee
                                              ((helpeeLoop_s,
                                                  helpeeLoop_t),
                                                helpeeLoopTag)).length := by
                                      simpa
                                        [List.length_set]
                                        using
                                          Hstid_cur_length
                                    rw [List.getElem?_set_self
                                      Hstid_loop_length] at Hget
                                    simp at Hget
                                    rcases Hget with
                                      ⟨⟨h_s,
                                          h_t⟩,
                                        h_tag⟩
                                    cases h_s
                                    cases h_t
                                    cases h_tag
                                    exact
                                      ⟨Hhelper_rel_loop,
                                        trivial⟩
                                  · by_cases Hhelpee_i :
                                      i =
                                        stid_helpee
                                    · subst i
                                      dsimp
                                        [tl_loop]
                                        at Hget
                                      rw [List.getElem?_set_ne
                                        Hstid_ne_helpee] at Hget
                                      rw [List.getElem?_set_self
                                        Hstid_helpee_length] at Hget
                                      simp at Hget
                                      rcases Hget with
                                        ⟨⟨h_s,
                                            h_t⟩,
                                          h_tag⟩
                                      cases h_s
                                      cases h_t
                                      cases h_tag
                                      exact
                                        ⟨Hhelpee_rel_loop,
                                          ⟨mtid_helpee,
                                            ro_helpee,
                                            Hmtid_helpee⟩⟩
                                    · have Hget_old :
                                        tl[i]? =
                                          some
                                            ((old_s,
                                              old_t),
                                              old_tag) := by
                                        dsimp
                                          [tl_loop]
                                          at Hget
                                        rw [List.getElem?_set_ne
                                          (by
                                            intro h
                                            exact
                                              Hi
                                                h.symm)] at Hget
                                        rw [List.getElem?_set_ne
                                          (by
                                            intro h
                                            exact
                                              Hhelpee_i
                                                h.symm)] at Hget
                                        exact Hget
                                      exact
                                        Hlookup i
                                          old_s
                                          old_t
                                          old_tag
                                          Hget_old
                                have Hst_src_loop :
                                    FinMap.map_Forall
                                      (fun _ (v :
                                        Option
                                          Any.t.{g+1}) =>
                                        v.isSome =
                                          true)
                                      (yieldSrcState
                                        ths
                                        mtid_t1
                                        st_ctx) := by
                                  rw [← yieldSrcState_insert_v_tid
                                    ths mtid
                                    mtid_t1
                                    st_ctx
                                    Hst_src]
                                  exact
                                    map_Forall_insert_some_state
                                      (yieldSrcState
                                        ths mtid
                                        st_ctx)
                                      SchI.v_tid
                                      (Any.upcast
                                        (T :=
                                          SchNat.{g})
                                        (ULift.up
                                          mtid_t1))
                                      Hst_src
                                have Hst_tgt_loop :
                                    FinMap.map_Forall
                                      (fun _ (v : Option Any.t.{g+1}) =>
                                        v.isSome = true)
                                      (yieldTgtState ths mtid_t1 st_ctx) := by
                                  exact Hst_src_loop
                                have Hsrc_map_loop :
                                    tl_loop.map
                                        (fun x :
                                          (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                          (x.1.1 :
                                            lmodThread.{g+1}
                                              «Σ»)) =
                                      srcPoolAfterHelper.set
                                        stid_helpee
                                        helpeeLoop_s := by
                                  dsimp
                                    [tl_loop,
                                      srcPoolAfterHelper,
                                      helperLoop_s]
                                  rw [helpThreadPair_map_set_src,
                                    helpThreadPair_map_set_src]
                                  rw [list_set_comm_of_ne
                                    (l :=
                                      tl.map
                                        (fun x :
                                          (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                          (x.1.1 :
                                            lmodThread.{g+1}
                                              «Σ»)))
                                    (i :=
                                      stid_helpee)
                                    (j := stid)
                                    (a :=
                                      helpeeLoop_s)
                                    (b :=
                                      helperAfterYield_s)
                                    (by
                                      intro h
                                      exact
                                        Hstid_ne_helpee
                                          h.symm)]
                                have Htgt_helpee_get :
                                    (tl.map
                                        (fun x :
                                          (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                          (x.1.2 :
                                            lmodThread.{g+1}
                                              «Σ»)))[stid_helpee]? =
                                      some
                                        helpeeLoop_t := by
                                  simp
                                    [helpeeLoop_t,
                                      List.getElem?_map,
                                      Hhelpee_lookup]
                                have Htgt_set_helpee :
                                    (tl.map
                                        (fun x :
                                          (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                          (x.1.2 :
                                            lmodThread.{g+1}
                                              «Σ»))).set
                                        stid_helpee
                                        helpeeLoop_t =
                                      tl.map
                                        (fun x :
                                          (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                          (x.1.2 :
                                            lmodThread.{g+1}
                                              «Σ»)) :=
                                  list_set_eq_self_of_getElem?_eq_some
                                    _
                                    stid_helpee
                                    helpeeLoop_t
                                    Htgt_helpee_get
                                have Htgt_map_loop :
                                    tl_loop.map
                                        (fun x :
                                          (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                          (x.1.2 :
                                            lmodThread.{g+1}
                                              «Σ»)) =
                                      (tl.map
                                          (fun x :
                                            (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                                            (x.1.2 :
                                              lmodThread.{g+1}
                                                «Σ»))).set
                                        stid
                                        helperLoop_t := by
                                  dsimp
                                    [tl_loop,
                                      helperLoop_t,
                                      helpeeLoop_t]
                                  rw [helpThreadPair_map_set_tgt,
                                    helpThreadPair_map_set_tgt]
                                  change
                                    (((tl.map
                                                fun x =>
                                                  x.1.2).set
                                              stid_helpee
                                              helpeeLoop_t).set
                                          stid
                                          helperLoop_t) =
                                      (tl.map
                                          fun x =>
                                            x.1.2).set
                                        stid
                                        helperLoop_t
                                  rw [Htgt_set_helpee]
                                exact
                                  Paco.gpaco7_mon
                                    (by
                                      rw [← Hsrc_map_loop,
                                        ← Htgt_map_loop]
                                      apply
                                        Paco.gpaco7_step
                                          (gf_mon :=
                                            gsim_mon)
                                      apply
                                        _gsim.gsim_progress
                                          (ps0 :=
                                            smj_mid)
                                          (pt0 :=
                                            smj_mid)
                                      · gbase
                                        apply CIH
                                        refine
                                          ⟨rfl,
                                            rfl,
                                            HEq.rfl,
                                            rt2,
                                            rs2,
                                            smj_mid,
                                            smj_mid,
                                            tl_loop,
                                            mtid_t1,
                                            stid_t1,
                                            ths,
                                            st_ctx,
                                            reqmap,
                                            rfl,
                                            rfl,
                                            HEq.rfl,
                                            HEq.rfl,
                                            Hreqmap_loop,
                                            Hlookup_loop,
                                            Hst_src_loop,
                                            Hst_tgt_loop,
                                            ⟨Hrs2, Hr2⟩⟩
                                      · exact
                                          smj_lt_mid_top
                                      · exact
                                          smj_lt_mid_top)
                                    (by
                                      intro R0 R1
                                        RR0 ps0 pt0
                                        isrc itgt h
                                      exact h)
                                    (by
                                      intro R0 R1
                                        RR0 ps0 pt0
                                        isrc itgt h
                                      exact h)
                · refine gsim_Take_src
                    (X := EventProp.{g+1} False)
                    (k := fun h :
                        EventProp.{g+1} False =>
                      False.elim
                        (C := Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          Any.t.{g+1})
                        h.down.down) (Hi := ?_) ?_
                  · simp only [List.getElem?_set_self
                      Hstid_src_map_length,
                      Option.some.injEq]
                    rw [ite_eq_right Hstid_cur]
                    simp [triggerUB, unwrapU,
                      impossibleU_bind]
                    rw [smod_impossibleU_eq
                      (Γ := Γ) (α := α) (β := β)
                      (sp := (∅ :
                        specmap.{g+1} «Σ»))]
                    rw [sandbox_impossibleU_eq
                      (msk := CFilter.msk_filter_out
                        msk
                        (msk_real
                          (msk_scp SchI.scopes
                            msk_true)))]
                    rw [impossibleU_bind]
                    unfold impossibleU crisTake crisCore
                    rfl
                  · intro h
                    exact False.elim h.down.down

end HelpingOnOff

end
end CRIS
