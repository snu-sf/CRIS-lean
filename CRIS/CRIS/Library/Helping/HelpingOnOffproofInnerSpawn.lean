/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofCall
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off inner-spawn continuation

Named helper for Coq split point line 3348.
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
Coq line 3348 `{ (* inner spawn - continuation *) }`: update the scheduler
thread pool after `inner_spawn_pend` and continue with the new spawned thread.
-/
theorem helping_onoff_case_inner_spawn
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
      itr_tgt0 = inner_spawn_pend (Γ := Γ) (α := α) (β := β) (τ := τ)
        (msk := msk) arg ktr_t)
    (Hsrc_eq :
      itr_s = inner_spawn_pend (Γ := Γ) (α := α) (β := β) (τ := τ)
        (msk := msk) arg ktr_s)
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
  -- Coq branch `{ (* inner spawn - continuation *) ... }`.
  have Hcontinue_none_ths :=
    helping_onoff_continue_none_ths
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx reqmap
      CIH Hstid_cur_length Hlookup
  rw [Hsrc_eq] at Htid_src
  rw [Htgt_eq] at Htid_tgt
  unfold inner_spawn_pend at Htid_src Htid_tgt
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
  cases Harg : Any.downcast (T := SAny.t.{g}) arg with
  | none =>
      refine gsim_Take_src
        (X := EventProp.{g+1} False)
        (k := fun h : EventProp.{g+1} False =>
          False.elim
            (C := Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1})
            h.down.down) (Hi := by
          simp [List.getElem?_set_self Hstid_src_map_length,
            Harg, unwrapU, impossibleU_bind,
            smod_impossibleU_eq (Γ := Γ) (α := α)
              (β := β) (sp := (∅ : specmap.{g+1} «Σ»)),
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
      let afterThs_s : Any.t.{g+1} →
          Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
        fun v =>
          ths0 <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (unwrapU
                  (E := crisE.{g+1} «Σ»)
                  (X := thpool.{g})
                  (Any.downcast (T := thpool.{g})
                    v))) ;;
          tid <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (cgetU
                  (E := crisE.{g+1} «Σ»)
                  (T := SchNat.{g}) SchI.v_tid)) ;;
          r <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (match ths0[tid.down]? with
                | some (stid0, _) =>
                    cput (E := crisE.{g+1} «Σ»)
                      SchI.v_ths
                      (ths0.set tid.down
                        (stid0, some arg')) ;;;
                    Sch.terminate
                      (E := crisE.{g+1} «Σ»)
                | none =>
                    triggerUB
                      (E := crisE.{g+1} «Σ»)
                      (A := Unit))) ;;
          x <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (Ret (E := crisE.{g+1} «Σ»)
                (R := Any.t.{g+1})
                (Any.upcast (T := SchUnit.{g})
                  (ULift.up r)))) ;;
          ktr_s x
      refine gsim_SGet_src (key := SchI.v_ths)
        (k := afterThs_s)
        (prog_s := prog_s (Γ := Γ) (α := α)
          (β := β) (τ := τ) mn msk jobs ctx rs_s)
        (tid_s := stid)
        (st_s := yieldSrcState ths mtid st_ctx)
        (rs_s := rs) (Hin := by
          simp [List.getElem?_set_self
            Hstid_src_map_length, Harg, unwrapU,
            Any.upcast_downcast, afterThs_s, cgetU,
            schedMask,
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
          simp [itreeS.bind_ret_l, itreeS.bind_bind,
            SRed.bind, SBRed.bind, SRed.ret, SBRed.ret]
          rfl)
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
      let afterTid_s : Any.t.{g+1} →
          Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
        fun v =>
          tid <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (unwrapU
                (E := crisE.{g+1} «Σ»)
                (X := SchNat.{g})
                (Any.downcast (T := SchNat.{g})
                  v))) ;;
          r <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (match ths[tid.down]? with
                | some (stid0, _) =>
                    cput (E := crisE.{g+1} «Σ»)
                      SchI.v_ths
                      (ths.set tid.down
                        (stid0, some arg')) ;;;
                    Sch.terminate
                      (E := crisE.{g+1} «Σ»)
                | none =>
                    triggerUB
                      (E := crisE.{g+1} «Σ»)
                      (A := Unit))) ;;
          x <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (Ret (E := crisE.{g+1} «Σ»)
                (R := Any.t.{g+1})
                (Any.upcast (T := SchUnit.{g})
                  (ULift.up r)))) ;;
          ktr_s x
      refine gsim_SGet_src (key := SchI.v_tid)
        (k := afterTid_s)
        (prog_s := prog_s (Γ := Γ) (α := α)
          (β := β) (τ := τ) mn msk jobs ctx rs_s)
        (tid_s := stid)
        (st_s := yieldSrcState ths mtid st_ctx)
        (rs_s := rs) (Hin := by
          simp [List.getElem?_set_self
            Hstid_src_map_length, afterThs_s,
            afterTid_s, schedMask, Hdown_ths,
            unwrapU, cgetU, SRed.ret, SBRed.ret,
            itreeS.bind_ret_l, itreeS.bind_bind]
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
          )
        Hst_src ?_
      rw [List.set_set]
      let afterThs_t : Any.t.{g+1} →
          Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
        fun v =>
          ths0 <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (unwrapU
                  (E := crisE.{g+1} «Σ»)
                  (X := thpool.{g})
                  (Any.downcast (T := thpool.{g})
                    v))) ;;
          tid <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (cgetU
                  (E := crisE.{g+1} «Σ»)
                  (T := SchNat.{g}) SchI.v_tid)) ;;
          r <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (match ths0[tid.down]? with
                | some (stid0, _) =>
                    cput (E := crisE.{g+1} «Σ»)
                      SchI.v_ths
                      (ths0.set tid.down
                        (stid0, some arg')) ;;;
                    Sch.terminate
                      (E := crisE.{g+1} «Σ»)
                | none =>
                    triggerUB
                      (E := crisE.{g+1} «Σ»)
                      (A := Unit))) ;;
          x <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (Ret (E := crisE.{g+1} «Σ»)
                (R := Any.t.{g+1})
                (Any.upcast (T := SchUnit.{g})
                  (ULift.up r)))) ;;
          ktr_t x
      refine gsim_SGet_tgt (key := SchI.v_ths)
        (k := afterThs_t)
        (prog_t := prog_t (Γ := Γ) (α := α)
          (β := β) (τ := τ) mn msk jobs ctx rs_t)
        (tid_t := stid)
        (st_t := yieldTgtState ths mtid st_ctx)
        (rs_t := rt) (Hin := by
          simp [List.getElem?_set_self
            Hstid_tgt_map_length, Harg, unwrapU,
            Any.upcast_downcast, afterThs_t, cgetU,
            schedMask, SRed.ret, SBRed.ret,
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
            crisSGet, unwrapU, itreeS.trigger,
            ITree.trigger, SBRed.ret,
            itreeS.bind_bind]
          rw [itreeS.bind_vis]
          conv_rhs => rw [itreeS.bind_vis]
          simp [itreeS.bind_ret_l, itreeS.bind_bind,
            SRed.bind, SBRed.bind, SRed.ret, SBRed.ret]
          rfl)
        Hst_tgt ?_
      rw [List.set_set]
      have Hths_t :
          stateGetDefault
              (yieldTgtState ths mtid st_ctx)
              SchI.v_ths =
            Any.upcast (T := thpool.{g}) ths :=
        yieldTgtState_get_v_ths ths mtid st_ctx Hst_tgt
      rw [Hths_t]
      let afterTid_t : Any.t.{g+1} →
          Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
        fun v =>
          tid <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (unwrapU
                (E := crisE.{g+1} «Σ»)
                (X := SchNat.{g})
                (Any.downcast (T := SchNat.{g})
                  v))) ;;
          r <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (match ths[tid.down]? with
                | some (stid0, _) =>
                    cput (E := crisE.{g+1} «Σ»)
                      SchI.v_ths
                      (ths.set tid.down
                        (stid0, some arg')) ;;;
                    Sch.terminate
                      (E := crisE.{g+1} «Σ»)
                | none =>
                    triggerUB
                      (E := crisE.{g+1} «Σ»)
                      (A := Unit))) ;;
          x <- ⇓sb(schedMask)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (Ret (E := crisE.{g+1} «Σ»)
                (R := Any.t.{g+1})
                (Any.upcast (T := SchUnit.{g})
                  (ULift.up r)))) ;;
          ktr_t x
      refine gsim_SGet_tgt (key := SchI.v_tid)
        (k := afterTid_t)
        (prog_t := prog_t (Γ := Γ) (α := α)
          (β := β) (τ := τ) mn msk jobs ctx rs_t)
        (tid_t := stid)
        (st_t := yieldTgtState ths mtid st_ctx)
        (rs_t := rt) (Hin := by
          simp [List.getElem?_set_self
            Hstid_tgt_map_length, afterThs_t,
            afterTid_t, schedMask, Hdown_ths,
            unwrapU, cgetU, SRed.ret, SBRed.ret,
            itreeS.bind_ret_l, itreeS.bind_bind]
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
          )
        Hst_tgt ?_
      rw [List.set_set]
      have Htid_s :
          stateGetDefault (yieldSrcState ths mtid st_ctx)
              SchI.v_tid =
            Any.upcast (T := SchNat.{g})
              (ULift.up mtid) :=
        yieldSrcState_get_v_tid ths mtid st_ctx
          Hst_src
      have Htid_t :
          stateGetDefault
              (yieldTgtState ths mtid st_ctx)
              SchI.v_tid =
            Any.upcast (T := SchNat.{g})
              (ULift.up mtid) :=
        yieldTgtState_get_v_tid ths mtid st_ctx Hst_tgt
      rw [Htid_s]
      have Hdown_tid :
          Any.downcast (T := SchNat.{g})
            (Any.upcast (T := SchNat.{g})
              (ULift.up mtid : SchNat.{g})) =
              some (ULift.up mtid : SchNat.{g}) := by
        exact Any.upcast_downcast
          (ULift.up mtid : SchNat.{g})
      cases Hmtid : ths[mtid]? with
      | none =>
          refine gsim_Take_src
            (X := EventProp.{g+1} False)
            (k := fun h : EventProp.{g+1} False =>
              False.elim
                (C := Citree.{g+1}
                  (crisE.{g+1} «Σ») Any.t.{g+1})
                h.down.down) (Hi := by
              simp [List.getElem?_set_self
                Hstid_src_map_length, afterTid_s,
                schedMask, Hdown_tid, Hmtid,
                unwrapU, triggerUB,
                impossibleU_bind,
                smod_impossibleU_eq (Γ := Γ)
                  (α := α) (β := β)
                  (sp := (∅ : specmap.{g+1} «Σ»)),
                sandbox_impossibleU_eq
                  (msk := schedMask),
                impossibleU_bind,
                impossibleU_eq_crisTake,
                SRed.ret, SBRed.ret,
                itreeS.bind_ret_l,
                itreeS.bind_bind]) ?_
          intro h
          exact False.elim h.down.down
      | some th_entry =>
          rcases th_entry with ⟨stid0, ro0⟩
          let ths' : thpool.{g} :=
            ths.set mtid (stid0, some arg')
          let afterPut_s : Unit →
              Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
            fun _ =>
              r <- ⇓sb(schedMask)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (Sch.terminate
                    (E := crisE.{g+1} «Σ»))) ;;
              x <- ⇓sb(schedMask)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (Ret (E := crisE.{g+1} «Σ»)
                    (R := Any.t.{g+1})
                    (Any.upcast (T := SchUnit.{g})
                      (ULift.up r)))) ;;
              ktr_s x
          refine gsim_SPut_src (key := SchI.v_ths)
            (val := Any.upcast (T := thpool.{g})
              ths')
            (k := afterPut_s)
            (prog_s := prog_s (Γ := Γ) (α := α)
              (β := β) (τ := τ) mn msk jobs ctx rs_s)
            (tid_s := stid)
            (st_s := yieldSrcState ths mtid st_ctx)
            (rs_s := rs) (Hin := by
              simp only [List.getElem?_set_self
                Hstid_src_map_length,
                Option.some.injEq]
              simp only [afterTid_s, afterPut_s,
                ths', schedMask, Hdown_tid, Hmtid,
                unwrapU, cput, crisSPut,
                itreeS.trigger, ITree.trigger,
                itreeS.bind_bind,
                itreeS.bind_ret_l]
              simp [Hmtid, SRed.ret, SBRed.ret,
                itreeS.bind_ret_l,
                itreeS.bind_bind]
              rw [SRed.bind]
              rw [SRed.vis_pgE]
              simp [SRed.ret, SBRed.bind, SBRed.vis,
                CFilter.msk_filter_out, msk_real,
                msk_scp, SB.msk_default,
                subevent_pg_cris_eq, SchI.scopes,
                SchI.v_ths, sf, bool_decide_True,
                SBRed.ret, itreeS.bind_bind])
            Hst_src ?_
          let afterPut_t : Unit →
              Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
            fun _ =>
              r <- ⇓sb(schedMask)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (Sch.terminate
                    (E := crisE.{g+1} «Σ»))) ;;
              x <- ⇓sb(schedMask)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (Ret (E := crisE.{g+1} «Σ»)
                    (R := Any.t.{g+1})
                    (Any.upcast (T := SchUnit.{g})
                      (ULift.up r)))) ;;
              ktr_t x
          refine gsim_SPut_tgt (key := SchI.v_ths)
            (val := Any.upcast (T := thpool.{g})
              ths')
            (k := afterPut_t)
            (prog_t := prog_t (Γ := Γ) (α := α)
              (β := β) (τ := τ) mn msk jobs ctx rs_t)
            (tid_t := stid)
            (st_t := yieldTgtState ths mtid
              st_ctx)
            (rs_t := rt) (Hin := by
              simp only [List.getElem?_set_self
                Hstid_tgt_map_length,
                Option.some.injEq]
              simp only [afterTid_t, afterPut_t,
                ths', schedMask, Hdown_tid, Hmtid,
                unwrapU, cput, crisSPut,
                itreeS.trigger, ITree.trigger,
                itreeS.bind_bind,
                itreeS.bind_ret_l]
              simp [Hmtid, SRed.ret, SBRed.ret,
                itreeS.bind_ret_l,
                itreeS.bind_bind]
              rw [SRed.bind]
              rw [SRed.vis_pgE]
              simp [SRed.ret, SBRed.bind, SBRed.vis,
                CFilter.msk_filter_out, msk_real,
                msk_scp, SB.msk_default,
                subevent_pg_cris_eq, SchI.scopes,
                SchI.v_ths, sf, bool_decide_True,
                SBRed.ret, itreeS.bind_bind])
            Hst_tgt ?_
          repeat rw [List.set_set]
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
          have Hrel_new :
              help_rel (Γ := Γ) (α := α) (β := β)
                (τ := τ) (mn := mn) (msk := msk)
                jobs (⇓cris (afterPut_s ()))
                (⇓cris (afterPut_t ())) none := by
            refine help_rel.help_rel_terminate
              (Γ := Γ) (α := α) (β := β)
              (τ := τ) (mn := mn) (msk := msk)
              (jobs := jobs)
              (itr_s := ⇓cris (afterPut_s ()))
              (itr_t := ⇓cris (afterPut_t ()))
              (ktr_s := ktr_s) (ktr_t := ktr_t)
              ?_ ?_ Hkont
            · simp [afterPut_s, schedMask, SRed.bind,
                SRed.ret, SBRed.bind, SBRed.ret,
                itreeS.bind_bind, itreeS.bind_ret_l]
            · simp [afterPut_t, schedMask, SRed.bind,
                SRed.ret, SBRed.bind, SBRed.ret,
                itreeS.bind_bind, itreeS.bind_ret_l]
          have Hreqmap_new :
              reqmap_rel
                (tl.set stid
                  (((⇓cris (afterPut_s ())),
                    (⇓cris (afterPut_t ()))), none))
                reqmap :=
            reqmap_rel_id stid (itr_s, itr_tgt0)
              ((⇓cris (afterPut_s ())),
                (⇓cris (afterPut_t ()))) none tl
              reqmap Htl Hreqmap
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
            have Hold := Hlookup i old_s old_t
              old_tag Hget
            cases old_tag with
            | none => trivial
            | some tag =>
                cases tag with
                | inr helper =>
                    trivial
                | inl triple =>
                    rcases triple with
                      ⟨rid, hst, harg⟩
                    cases hst with
                    | Done ret =>
                        trivial
                    | Pend N arg0 =>
                        rcases Hold.2 with
                          ⟨mtid_i, ro_i, Hmtid_i⟩
                        by_cases Heq :
                            mtid_i = mtid
                        · subst mtid_i
                          have Hmtid_len :
                              mtid < ths.length :=
                            Iris.Std.List.lookup_lt_Some
                              Hmtid_i
                          have Hsame := Hmtid
                          rw [Hmtid_i] at Hsame
                          simp at Hsame
                          rcases Hsame with
                            ⟨rfl, _⟩
                          refine ⟨mtid, some arg', ?_⟩
                          simp [ths',
                            List.getElem?_set_self
                              Hmtid_len]
                        · refine ⟨mtid_i, ro_i, ?_⟩
                          dsimp [ths']
                          rw [List.getElem?_set_ne
                            (by
                              intro h
                              exact Heq h.symm)]
                          exact Hmtid_i
                    | InProgress =>
                        rcases Hold.2 with
                          ⟨mtid_i, ro_i, Hmtid_i⟩
                        by_cases Heq :
                            mtid_i = mtid
                        · subst mtid_i
                          have Hmtid_len :
                              mtid < ths.length :=
                            Iris.Std.List.lookup_lt_Some
                              Hmtid_i
                          have Hsame := Hmtid
                          rw [Hmtid_i] at Hsame
                          simp at Hsame
                          rcases Hsame with
                            ⟨rfl, _⟩
                          refine ⟨mtid, some arg', ?_⟩
                          simp [ths',
                            List.getElem?_set_self
                              Hmtid_len]
                        · refine ⟨mtid_i, ro_i, ?_⟩
                          dsimp [ths']
                          rw [List.getElem?_set_ne
                            (by
                              intro h
                              exact Heq h.symm)]
                          exact Hmtid_i
          exact Hcontinue_none_ths rt rs Hres ths'
            Hst_src' Hst_tgt'
            (⇓cris (afterPut_s ()))
            (⇓cris (afterPut_t ())) Hrel_new
            Hreqmap_new Hextra_new

end HelpingOnOff

end
end CRIS
