/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofInnerSpawn
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off join continuation

Named helper for Coq split point line 3420.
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
Coq line 3420 `{ (* join - continuation *) }`: simulate `join_pend`, splitting
on return/loop/none outcomes, then continue through the untagged invariant.
-/
theorem helping_onoff_case_join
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
    (arg : Any.t.{g+1})
    (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
    (tid : Nat)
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
    (Htgt_eq :
      itr_tgt0 = join_pend (Γ := Γ) (α := α) (β := β) (τ := τ)
        (msk := msk) arg tid ktr_t)
    (Hsrc_eq :
      itr_s = join_pend (Γ := Γ) (α := α) (β := β) (τ := τ)
        (msk := msk) arg tid ktr_s)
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
  -- Coq branch `{ (* join - continuation *) ... }`.
  have Hcontinue_none :=
    helping_onoff_continue_none
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx reqmap
      CIH Hstid_cur_length Hlookup Hst_src Hst_tgt
  rw [Hsrc_eq] at Htid_src
  rw [Htgt_eq] at Htid_tgt
  unfold join_pend at Htid_src Htid_tgt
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
  cases Harg : Any.downcast (T := SchUnit.{g}) arg with
  | none =>
      refine gsim_Take_src
        (X := EventProp.{g+1} False)
        (k := fun h : EventProp.{g+1} False =>
          False.elim
            (C := Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1})
            h.down.down) (Hi := by
          simp [List.getElem?_set_self
            Hstid_src_map_length, Harg, unwrapU,
            impossibleU_bind,
            smod_impossibleU_eq (Γ := Γ) (α := α)
              (β := β)
              (sp := (∅ : specmap.{g+1} «Σ»)),
            sandbox_impossibleU_eq
              (msk := CFilter.msk_filter_out msk
                (msk_real
                  (msk_scp SchI.scopes msk_true))),
            impossibleU_bind, impossibleU_eq_crisTake]) ?_
      intro h
      exact False.elim h.down.down
  | some arg' =>
      let schedMask : emask.{g+1} «Σ» :=
        CFilter.msk_filter_out msk
          (msk_real (msk_scp SchI.scopes msk_true))
      let joinStep :
          Unit →
            itree (crisE.{g+1} «Σ»)
              (Unit ⊕ Option SAny.t.{g}) :=
        fun _ =>
          ths <- cgetU (E := crisE.{g+1} «Σ»)
            (T := thpool.{g}) SchI.v_ths ;;
          match ths[tid]? with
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
                (Sum.inr none)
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
            (match r[tid]? with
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
                  (Sum.inr none))) ;;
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
            (match r[tid]? with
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
                  (Sum.inr none))) ;;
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
        simp only [Harg, unwrapU,
          Any.upcast_downcast, schedMask]
        rw [unfold_iterC]
        simp [afterIterTau_s, joinStep, SRed.bind,
          SBRed.bind, SRed.tau, SBRed.tau,
          SRed.ret, SBRed.ret, itreeS.bind_tau,
          itreeS.bind_bind, itreeS.bind_ret_l]
        rfl) ?_
      refine gsim_tau_tgt (k := afterIterTau_t)
        (Hi := by
        simp only [List.getElem?_set_self
          Hstid_tgt_map_length, Option.some.injEq]
        simp only [Harg, unwrapU,
          Any.upcast_downcast, schedMask]
        rw [unfold_iterC]
        simp [afterIterTau_t, joinStep, SRed.bind,
          SBRed.bind, SRed.tau, SBRed.tau,
          SRed.ret, SBRed.ret, itreeS.bind_tau,
          itreeS.bind_bind, itreeS.bind_ret_l]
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
              (r <- match ths0[tid]? with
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
                      (Sum.inl ())
                | none =>
                    Ret (E := crisE.{g+1} «Σ»)
                      (R := Unit ⊕ Option SAny.t.{g})
                      (Sum.inr none) ;;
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
              (r <- match ths0[tid]? with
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
                      (Sum.inl ())
                | none =>
                    Ret (E := crisE.{g+1} «Σ»)
                      (R := Unit ⊕ Option SAny.t.{g})
                      (Sum.inr none) ;;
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
      cases Hret : ths[tid]? with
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
            schedMask, joinStep, Hdown_ths, Hret,
            unwrapU, Any.upcast_downcast, SRed.bind,
            SBRed.bind, SRed.ret, SBRed.ret, Red.ret,
            itreeS.bind_bind,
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
                schedMask, joinStep, Hdown_ths, Hret,
                unwrapU, Any.upcast_downcast,
                SRed.bind, SBRed.bind, SRed.ret,
                SBRed.ret, Red.ret,
                itreeS.bind_bind, itreeS.bind_ret_l,
                ITree.on_left]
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
                        (x <- (yield (Γ := Γ)
                          (α := α) (β := β)
                          (τ := τ) msk) Sch.yieldArg ;;
                          Tau (⇓cris (callCont_s x))))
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
                        (x <- (yield (Γ := Γ)
                          (α := α) (β := β)
                          (τ := τ) msk) Sch.yieldArg ;;
                          Tau (⇓cris (callCont_t x))))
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
                  x <- (yield (Γ := Γ) (α := α)
                    (β := β) (τ := τ) msk) Sch.yieldArg ;;
                  Tau (⇓cris (callCont_s x))
                let new_t :
                    Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                      Any.t.{g+1} :=
                  x <- (yield (Γ := Γ) (α := α)
                    (β := β) (τ := τ) msk) Sch.yieldArg ;;
                  Tau (⇓cris (callCont_t x))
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
                      (ktr_t := ktr_t) (tid := tid)
                      ?_ ?_ Hkont
                    · simp [join_pend, callCont_t,
                        schedMask, joinStep, SBRed.tau,
                        itreeS.bind_tau,
                        itreeS.bind_bind]
                      rfl
                    · simp [join_pend, callCont_s,
                        schedMask, joinStep, SBRed.tau,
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
