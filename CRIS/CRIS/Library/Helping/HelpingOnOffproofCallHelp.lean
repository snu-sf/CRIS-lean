/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofBase
public import CRIS.Library.Helping.HelpingOnOffproofCallRun
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off call Helping.help case

Named helper for the `Helping.help` subcase inside Rocq HEAD line 2726.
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
Rocq HEAD line 2726 `{ (* call case *) }`, `Helping.help` arm.
-/
theorem helping_onoff_case_call_help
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
    (Hhelp : fname.funid fn = fname.funid (Helping.help mn))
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
  -- Rocq HEAD line 2726 `{ (* call case *) }`, `Helping.help` arm.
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
  injection Hhelp with Hhelp'
  cases Hhelp'
  rw [prog_s_help (Γ := Γ) (α := α)
    (β := β) (τ := τ) (mn := mn) (msk := msk)
    (jobs := jobs) ctx_call rs_s_call WFS_call]
    at Htid_src
  rw [prog_t_help (Γ := Γ) (α := α)
    (β := β) (τ := τ) (mn := mn) (msk := msk)
    (jobs := jobs) ctx_call rs_t_call Hwf]
    at Htid_tgt
  let afterHelpTau_s :
      Citree.{g+1} (crisE.{g+1} «Σ»)
        Any.t.{g+1} :=
    x <- ⇓sb(msk_scp (HelpingOff.scopes mn)
      msk_true)
      (SModTr.trans (Γ := Γ) (α := α)
        (β := β) (∅ : specmap.{g+1} «Σ»)
        (HelpingOff.help (Γ := Γ) (α := α)
          (β := β) arg)) ;;
    ktr_s x
  refine gsim_tau_src (k := afterHelpTau_s)
    (Hi := by
      simpa [afterHelpTau_s, help_s, SBRed.bind,
        SRed.bind, SRed.tau, SBRed.tau,
        itreeS.bind_tau, itreeS.bind_bind,
        unwrapU, itreeS.bind_ret_l, Red.bind,
        Red.tau]
        using Htid_src) ?_
  let afterHelpTau_t :
      Citree.{g+1} (crisE.{g+1} «Σ»)
        Any.t.{g+1} :=
    x <- ⇓sb(msk_scp (HelpingOff.scopes mn)
      msk_true)
      (SModTr.trans (Γ := Γ) (α := α)
        (β := β) (∅ : specmap.{g+1} «Σ»)
        (HelpingOn.help (Γ := Γ) (α := α)
          (β := β) mn jobs arg)) ;;
    ktr_t x
  refine gsim_tau_tgt (k := afterHelpTau_t)
    (Hi := by
      simpa [afterHelpTau_t, help_t, SBRed.bind,
        SRed.bind, SRed.tau, SBRed.tau,
        itreeS.bind_tau, itreeS.bind_bind,
        unwrapU, itreeS.bind_ret_l, Red.bind,
        Red.tau]
        using Htid_tgt) ?_
  have Hstid_src_map_length :
      stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»))).length := by
    simpa [List.length_map] using Hstid_cur_length
  have Hstid_tgt_map_length :
      stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»))).length := by
    simpa [List.length_map] using Hstid_cur_length
  cases Harg :
      Any.downcast (T := HelpNamespace.{g}) arg with
  | none =>
      refine gsim_Take_src
        (X := EventProp.{g+1} False)
        (k := fun h : EventProp.{g+1} False =>
          False.elim
            (C := Citree.{g+1}
              (crisE.{g+1} «Σ») Any.t.{g+1})
            h.down.down) (Hi := by
          simp only [List.getElem?_set_self
            Hstid_src_map_length,
            Option.some.injEq]
          dsimp [afterHelpTau_s]
          rw [show
            SModTr.trans (Γ := Γ) (α := α)
              (β := β)
              (∅ : specmap.{g+1} «Σ»)
              (HelpingOff.help (Γ := Γ)
                (α := α) (β := β) arg) =
            impossibleU (E := crisE.{g+1} «Σ»)
              (A := Any.t.{g+1}) by
            simp [HelpingOff.help, Harg, unwrapU,
              impossibleU_bind,
              smod_impossibleU_eq (Γ := Γ)
                (α := α) (β := β)
                (sp := (∅ : specmap.{g+1} «Σ»))]]
          rw [sandbox_impossibleU_eq
            (msk := msk_scp (HelpingOff.scopes mn)
              msk_true)]
          rw [impossibleU_bind]
          rw [impossibleU_eq_crisTake])
        ?_
      intro h
      exact False.elim h.down.down
  | some Nhelper =>
      let unitAny : Any.t.{g+1} :=
        Any.upcast (T := SchUnit.{g}) (ULift.up ())
      let afterReqid_t :
          EventNat.{g+1} →
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
        fun rid0 =>
          x <- ⇓sb(msk_scp (HelpingOff.scopes mn)
            msk_true)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β)
              (∅ : specmap.{g+1} «Σ»)
              (Nhelpee0 <- trigger (E := coreE.{g+1})
                  (F := crisE.{g+1} «Σ»)
                  HelpNamespace.{g+1}
                  (coreE.Choose HelpNamespace.{g+1}) ;;
              arghelp0 <- trigger (E := coreE.{g+1})
                  (F := crisE.{g+1} «Σ»)
                  (ULift.{g+2,g+1} SAny.t.{g})
                  (coreE.Choose
                    (ULift.{g+2,g+1} SAny.t.{g})) ;;
              trigger (E := agE.{g+1} «Σ»)
                  (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                  (agE.Guarantee (HelpingResources.HelpPend
                    rid0.down Nhelpee0.down arghelp0.down)) ;;;
              option_Guarantee (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) Nhelper.down ;;;
              option_Assume (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) Nhelpee0.down ;;;
              ret <- ITree.iter (fun arghelp =>
                Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β)
                    Nhelpee0.down ;;;
                  SB.sandbox (msk_pure («Σ» := «Σ»))
                    (jobs arghelp)) arghelp0.down ;;
              option_Guarantee (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) Nhelpee0.down ;;;
              option_Assume (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) Nhelper.down ;;;
              trigger (E := agE.{g+1} «Σ»)
                  (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                  (agE.Assume (HelpingResources.HelpDone
                    rid0.down ret)) ;;;
              Ret (E := crisE.{g+1} «Σ»)
                (R := Any.t.{g+1}) unitAny)) ;;
          ktr_t x
      refine gsim_Choose_tgt
        (X := EventNat.{g+1})
        (k := afterReqid_t) (Hi := by
          simp only [List.getElem?_set_self
            Hstid_tgt_map_length,
            Option.some.injEq]
          dsimp [afterHelpTau_t, afterReqid_t]
          simp only [HelpingOn.help, Harg,
            unwrapU, SRed.ret, SBRed.ret,
            itreeS.bind_ret_l, unitAny,
            afterReqid_t, itreeS.trigger, ITree.trigger]
          rw [SRed.bind]
          rw [SBRed.bind]
          rw [SRed.vis_coreE]
          rw [SBRed.vis]
          simp only [subevent_core_cris_eq, msk_scp,
            msk_true, SB.msk_default, Bool.true_or,
            Bool.cond_true, crisChoose, crisCore, SRed.ret,
            SBRed.ret, itreeS.trigger, ITree.trigger,
            itreeS.bind_bind,
            itreeS.bind_ret_l])
        ?_
      intro rid0
      let rid : Nat := rid0.down
      rw [List.set_set]
      let afterNhelpee_t (Nhelpee0 : HelpNamespace.{g+1}) :
          Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
        x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (arghelp0 <- trigger (E := coreE.{g+1})
                (F := crisE.{g+1} «Σ»)
                (ULift.{g+2,g+1} SAny.t.{g})
                (coreE.Choose (ULift.{g+2,g+1} SAny.t.{g})) ;;
            trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Guarantee (HelpingResources.HelpPend
                  rid Nhelpee0.down arghelp0.down)) ;;;
            option_Guarantee (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) Nhelper.down ;;;
            option_Assume (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) Nhelpee0.down ;;;
            ret <- ITree.iter (fun arghelp =>
              Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β)
                  Nhelpee0.down ;;;
                SB.sandbox (msk_pure («Σ» := «Σ»))
                  (jobs arghelp)) arghelp0.down ;;
            option_Guarantee (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) Nhelpee0.down ;;;
            option_Assume (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) Nhelper.down ;;;
            trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume (HelpingResources.HelpDone rid ret)) ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := Any.t.{g+1}) unitAny)) ;;
        ktr_t x
      refine gsim_Choose_tgt
        (X := HelpNamespace.{g+1}) (k := afterNhelpee_t)
        (Hi := by
          simp only [List.getElem?_set_self
            Hstid_tgt_map_length, Option.some.injEq,
            afterReqid_t, afterNhelpee_t, rid,
            itreeS.trigger, ITree.trigger]
          rw [SRed.bind]
          rw [SBRed.bind]
          rw [SRed.vis_coreE]
          rw [SBRed.vis]
          simp only [subevent_core_cris_eq, msk_scp,
            msk_true, SB.msk_default, Bool.true_or,
            Bool.cond_true, crisChoose, crisCore, SRed.ret,
            SBRed.ret, itreeS.trigger, ITree.trigger,
            itreeS.bind_bind,
            itreeS.bind_ret_l]) ?_
      intro Nhelpee0
      let Nhelpee : Option Namespace := Nhelpee0.down
      rw [List.set_set]
      let afterArghelp_t
          (arghelp0 : ULift.{g+2,g+1} SAny.t.{g}) :
          Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
        x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Guarantee (HelpingResources.HelpPend
                  rid Nhelpee arghelp0.down)) ;;;
            option_Guarantee (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) Nhelper.down ;;;
            option_Assume (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) Nhelpee ;;;
            ret <- ITree.iter (fun arghelp =>
              Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β) Nhelpee ;;;
                SB.sandbox (msk_pure («Σ» := «Σ»))
                  (jobs arghelp)) arghelp0.down ;;
            option_Guarantee (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) Nhelpee ;;;
            option_Assume (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) Nhelper.down ;;;
            trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume (HelpingResources.HelpDone rid ret)) ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := Any.t.{g+1}) unitAny)) ;;
        ktr_t x
      refine gsim_Choose_tgt
        (X := ULift.{g+2,g+1} SAny.t.{g})
        (k := afterArghelp_t)
        (Hi := by
          simp only [List.getElem?_set_self
            Hstid_tgt_map_length, Option.some.injEq,
            afterNhelpee_t, afterArghelp_t,
            Nhelpee, rid, itreeS.trigger, ITree.trigger]
          rw [SRed.bind]
          rw [SBRed.bind]
          rw [SRed.vis_coreE]
          rw [SBRed.vis]
          simp only [subevent_core_cris_eq, msk_scp,
            msk_true, SB.msk_default, Bool.true_or,
            Bool.cond_true, crisChoose, crisCore, SRed.ret,
            SBRed.ret, itreeS.trigger, ITree.trigger,
            itreeS.bind_bind,
            itreeS.bind_ret_l]) ?_
      intro arghelp0
      let arghelp : SAny.t.{g} := arghelp0.down
      rw [List.set_set]
      let afterPend_t (_ : Unit) :
          Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
        x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (option_Guarantee (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) Nhelper.down ;;;
            option_Assume (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) Nhelpee ;;;
            ret <- ITree.iter (fun arghelp =>
              Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β) Nhelpee ;;;
                SB.sandbox (msk_pure («Σ» := «Σ»))
                  (jobs arghelp)) arghelp ;;
            option_Guarantee (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) Nhelpee ;;;
            option_Assume (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) Nhelper.down ;;;
            trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume (HelpingResources.HelpDone rid ret)) ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := Any.t.{g+1}) unitAny)) ;;
        ktr_t x
      refine gsim_Guarantee_tgt
        (P := HelpingResources.HelpPend rid Nhelpee arghelp)
        (k := afterPend_t)
        (Hi := by
          simp only [List.getElem?_set_self
            Hstid_tgt_map_length, Option.some.injEq,
            afterArghelp_t, afterPend_t, arghelp,
            Nhelpee, rid, itreeS.trigger, ITree.trigger]
          rw [SRed.bind]
          rw [SBRed.bind]
          rw [SRed.vis_agE]
          rw [SBRed.vis]
          simp only [subevent_ag_cris_eq, msk_scp,
            msk_true, SB.msk_default, Bool.true_or,
            Bool.cond_true, crisGuarantee, SRed.ret,
            SBRed.ret, itreeS.trigger, ITree.trigger,
            itreeS.bind_bind,
            itreeS.bind_ret_l]) ?_
      intro rt0 Hupd
      rcases Hupd with ⟨Hrt0, Hclaim⟩
      rcases HelpingResources.res_rel_claim
          reqmap rt rs rid Nhelpee arghelp rt0 Hres Hclaim with
        ⟨Hrid, Hres0⟩
      have Hrs0 := Hres0.1
      have Hr0 := Hres0.2
      rw [List.set_set]
      rcases reqmap_rel_Some_2 tl reqmap
                  rid Nhelpee arghelp Hreqmap Hrid with
                ⟨stid_helpee, helpee_s,
                  helpee_t, Hhelpee⟩
      have Hhelpee_lookup :=
        Hlookup stid_helpee helpee_s
          helpee_t
          (some (Sum.inl
            (rid,
              help_state.Pend Nhelpee
                arghelp, none)))
          Hhelpee
      rcases Hhelpee_lookup with
        ⟨Hhelpee_rel, Hhelpee_active⟩
      rcases Hhelpee_active with
        ⟨mtid_helpee, ro_helpee,
          Hthshelpee⟩
      have Hstid_helpee_length :
          stid_helpee < tl.length :=
        Iris.Std.List.lookup_lt_Some
          Hhelpee
      have Hstid_ne_helpee :
          stid ≠ stid_helpee := by
        intro h
        subst stid_helpee
        rw [Htl] at Hhelpee
        simp at Hhelpee
      have Hstid_helpee_ne :
          stid_helpee ≠ stid :=
        fun h => Hstid_ne_helpee h.symm
      let reqmap_ip :
          GMap Nat help_state.{g} :=
        PartialMap.insert reqmap rid
          help_state.InProgress
      let afterGuarantee_t : Unit →
          Citree.{g+1}
            (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
        fun _ =>
          x <- ⇓sb(msk_scp
            (HelpingOff.scopes mn)
            msk_true)
            (SModTr.trans (Γ := Γ)
              (α := α) (β := β)
              (∅ : specmap.{g+1} «Σ»)
              (option_Assume (Γ := Γ)
                («Σ» := «Σ») (α := α)
                (β := β) Nhelpee ;;;
              ret <- ITree.iter
                (fun arg =>
                  Sch.yield_namespace
                    (E := crisE.{g+1}
                      «Σ»)
                    («Σ» := «Σ»)
                    (α := α) (β := β)
                    Nhelpee ;;;
                  SB.sandbox
                    (msk_pure («Σ» := «Σ»))
                    (jobs arg)) arghelp ;;
              option_Guarantee (Γ := Γ)
                («Σ» := «Σ») (α := α)
                (β := β) Nhelpee ;;;
              option_Assume (Γ := Γ)
                («Σ» := «Σ») (α := α)
                (β := β) Nhelper.down ;;;
              trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ»)
                EventUnit.{g+1}
                (agE.Assume
                  (HelpingResources.HelpDone
                    rid ret)) ;;;
              Ret (E := crisE.{g+1} «Σ»)
                (R := Any.t.{g+1})
                unitAny)) ;;
          ktr_t x
      refine
        gsim_yield_namespace_src_true_guarantee_tgt
          (Γ := Γ) (α := α) (β := β)
          (τ := τ) (N := Nhelper.down)
          (Priv := iprop(HelpingResources.HelpAuth reqmap_ip ∗
            HelpingResources.HelpRun reqmap_ip))
          (r := Bot7) (gp := rr)
          (RR := fun ret_src ret_tgt :
            threadRet.{g+1} «Σ» =>
            ret_src.2 = ret_tgt.2)
          (p_s := smj_top)
          (p_t := smj_top)
          (st_s := yieldSrcState ths
            mtid st_ctx)
          (st_t := yieldTgtState ths mtid st_ctx)
          (prog_s := prog_s (Γ := Γ)
            (α := α) (β := β) (τ := τ)
            mn msk jobs ctx rs_s)
          (prog_t := prog_t (Γ := Γ)
            (α := α) (β := β) (τ := τ)
            mn msk jobs ctx rs_t)
          (tid_s := stid)
          (tid_t := stid)
          (tp_s := ((tl.map
            (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 :
                lmodThread.{g+1}
                  «Σ»))).set stid
            (⇓cris afterHelpTau_s)))
          (tp_t := ((tl.map
            (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.2 :
                lmodThread.{g+1}
                  «Σ»))).set stid
            (⇓cris (afterPend_t ()))))
          (scp := HelpingOff.scopes mn)
          (cont_s := ktr_s unitAny)
          (cont_t := afterGuarantee_t)
          (res_t := rt0) (res_s := rs)
          ?_ ?_ Hrs0 Hr0 ?_
      · simp [List.getElem?_set_self
          Hstid_src_map_length,
          afterHelpTau_s,
          HelpingOff.help, Harg, unwrapU,
          unitAny, SRed.bind, SRed.ret,
          SBRed.bind, SBRed.ret,
          itreeS.bind_bind,
          itreeS.bind_ret_l]
      · simp [List.getElem?_set_self
          Hstid_tgt_map_length,
          afterPend_t, afterGuarantee_t,
          unitAny, SRed.bind, SRed.ret,
          option_Guarantee_sred,
          SBRed.bind, SBRed.ret,
          itreeS.bind_bind,
          itreeS.bind_ret_l]
      · intro rt1 rs1 Hrs1 Hr1
        rw [List.set_set, List.set_set]
        let callCont_helper_s :
            Any.t.{g+1} →
              Citree.{g+1}
                (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
          fun _ =>
            x <- ⇓sb(msk_scp
              (HelpingOff.scopes mn)
              msk_true)
              (option_Assume (Γ := Γ)
                  («Σ» := «Σ») (α := α)
                  (β := β) Nhelper.down ;;;
                SModTr.trans (Γ := Γ)
                  (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (Sch.yield_namespace
                    (E := crisE.{g+1}
                      «Σ»)
                    («Σ» := «Σ»)
                    (α := α) (β := β)
                    Nhelper.down)) ;;
            ktr_s unitAny
        let afterCall_helper_s :
            Citree.{g+1}
              (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          Sch.yieldCall
            (E := crisE.{g+1} «Σ») ;;;
          callCont_helper_s unitAny
        have Htid_tau_call_helper_s :
            ((tl.map
              (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.1 :
                  lmodThread.{g+1}
                    «Σ»))).set stid
              (⇓cris
                ((⇓sb(msk_scp
                  (HelpingOff.scopes mn)
                  msk_true)
                  (SModTr.trans
                    (Γ := Γ) (α := α)
                    (β := β)
                    (∅ : specmap.{g+1}
                      «Σ»)
                    (Sch.yieldCall
                      (E := crisE.{g+1}
                        «Σ») ;;;
                      option_Assume
                        (Γ := Γ)
                        («Σ» := «Σ»)
                        (α := α) (β := β)
                        Nhelper.down ;;;
                      Sch.yield_namespace
                        (E := crisE.{g+1}
                          «Σ»)
                        («Σ» := «Σ»)
                        (α := α) (β := β)
                        Nhelper.down))) ;;;
                  ktr_s unitAny)))[stid]? =
              some
                (⇓cris
                  (Tau
                    afterCall_helper_s)) := by
          simp only [List.getElem?_set_self
            Hstid_src_map_length,
            Option.some.injEq,
            afterCall_helper_s,
            callCont_helper_s]
          rw [SRed.bind]
          rw [Sch.yieldCall]
          rw [SRed.call]
          rw [SBRed.bind]
          rw [SBRed.tau]
          rw [itreeS.bind_tau]
          rw [show PartialMap.get?
              (∅ : specmap.{g+1} «Σ»).1
              (fname.funid
                (fn_name
                  SchHdr.yield.{g})) =
              none by
            exact Iris.Std.lookup_empty]
          simp only [SModTr.HoareCall]
          unfold SModTr.triggerCall
            itreeS.trigger ITree.trigger
          rw [SBRed.vis]
          rw [itreeS.bind_tau]
          simp only [subevent_call_cris_eq,
            msk_scp, msk_true,
            SB.msk_default,
            Bool.true_or, Bool.cond_true,
            SRed.bind,
            option_Assume_sred,
            SBRed.ret, itreeS.bind_bind]
        refine gsim_tau_src
          (k := afterCall_helper_s)
          (Hi :=
            Htid_tau_call_helper_s) ?_
        rw [List.set_set]
        have Htid_call_helper_s :
            ((tl.map
              (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.1 :
                  lmodThread.{g+1}
                    «Σ»))).set stid
              (⇓cris
                afterCall_helper_s))[stid]? =
              some (⇓cris
                (crisCall
                  (fn_name
                    SchHdr.yield.{g})
                  Sch.yieldArg
                  callCont_helper_s)) := by
          simp only [List.getElem?_set_self
            Hstid_src_map_length,
            Option.some.injEq,
            afterCall_helper_s,
            callCont_helper_s]
          rw [Sch.yieldCall]
        refine
          gsim_sch_yield_call_src_to
            (Γ := Γ) (α := α) (β := β)
            (τ := τ) (mn := mn)
            (msk := msk) (jobs := jobs)
            (r := Bot7) (gp := rr)
            (RR := fun ret_src ret_tgt :
              threadRet.{g+1} «Σ» =>
              ret_src.2 = ret_tgt.2)
            (p_s := smj_top)
            (p_t := smj_top)
            (ctx := ctx) (rs := rs_s)
            (st_ctx := st_ctx)
            (ths := ths) (mtid := mtid)
            (tid_s := stid)
            (mtid_next := mtid_helpee)
            (tid_next := stid_helpee)
            (ro_next := ro_helpee)
            (tp_s := (tl.map
              (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.1 :
                  lmodThread.{g+1}
                    «Σ»))).set stid
              (⇓cris afterCall_helper_s))
            (st_t := (yieldTgtState ths mtid st_ctx,
              rt1))
            (prog_t := prog_t (Γ := Γ)
              (α := α) (β := β) (τ := τ)
              mn msk jobs ctx rs_t)
            (tid_t := stid)
            (tp_t := (tl.map
              (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.2 :
                  lmodThread.{g+1}
                    «Σ»))).set stid
              (⇓cris (afterGuarantee_t ())))
            (callCont_s :=
              callCont_helper_s)
            (res := rs1)
            WFS Hst_src Hrs1
            Hthshelpee
            Htid_call_helper_s ?_
        intro ro_cur Hths_cur
        rw [List.set_set]
        let srcPoolAfterHelper :
            List (lmodThread.{g+1} «Σ») :=
          (tl.map
            (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 :
                lmodThread.{g+1}
                  «Σ»))).set stid
            (⇓cris (Tau
              (callCont_helper_s
                unitAny)))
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
        have Hstid_helpee_src_set_length :
            stid_helpee <
              srcPoolAfterHelper.length := by
          simpa [srcPoolAfterHelper,
            List.length_set] using
            Hstid_helpee_src_map_length
        cases Hhelpee_rel with
        | help_rel_helpee_pend
            _ _ _ _ _ ktr_s_helpee
            ktr_t_helpee Hsrc_helpee_eq
            Htgt_helpee_eq
            Hkont_helpee =>
          let afterHelpeeTau_s :
              Citree.{g+1}
                (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
            ret <- ⇓sb(msk_scp
              (HelpingOff.scopes mn)
              msk_true)
              (option_Assume (Γ := Γ)
                  («Σ» := «Σ»)
                  (α := α) (β := β)
                  Nhelpee ;;;
                SModTr.trans (Γ := Γ)
                  (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (Sch.yield_namespace
                    (E := crisE.{g+1}
                      «Σ»)
                    («Σ» := «Σ»)
                    (α := α) (β := β)
                    Nhelpee ;;;
                  ret <- SB.sandbox
                    (msk_pure
                      («Σ» := «Σ»))
                    (jobs arghelp) ;;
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
                              Nhelpee ;;;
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
                      «Σ»)
                    («Σ» := «Σ»)
                    (α := α) (β := β)
                    Nhelpee ;;;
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
              rw [List.getElem?_set_ne Hstid_ne_helpee]
              rw [List.getElem?_map, Hhelpee]
              simp [Hsrc_helpee_eq,
                helpee_inprogress_s,
                afterHelpeeTau_s]
              rfl) ?_
          let afterAssume_helpee_s :
              Unit →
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
                      «Σ»)
                    («Σ» := «Σ»)
                    (α := α) (β := β)
                    Nhelpee ;;;
                  ret <- SB.sandbox
                    (msk_pure
                      («Σ» := «Σ»))
                    (jobs arghelp) ;;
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
                              Nhelpee ;;;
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
                      «Σ»)
                    («Σ» := «Σ»)
                    (α := α) (β := β)
                    Nhelpee ;;;
                  Ret (E := crisE.{g+1}
                      «Σ»)
                    (R := SAny.t.{g})
                    ret)) ;;
              ktr_s_helpee
                (Any.upcast
                  (T := SAny.t.{g}) ret)
          let afterAssume_helper_t :
              Unit →
                Citree.{g+1}
                  (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
            fun _ =>
              x <- ⇓sb(msk_scp
                (HelpingOff.scopes mn)
                msk_true)
                (SModTr.trans (Γ := Γ)
                  (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (ret <- ITree.iter
                    (fun arg =>
                      Sch.yield_namespace
                        (E := crisE.{g+1}
                          «Σ»)
                        («Σ» := «Σ»)
                        (α := α) (β := β)
                        Nhelpee ;;;
                      SB.sandbox
                        (msk_pure
                          («Σ» := «Σ»))
                        (jobs arg))
                    arghelp ;;
                  option_Guarantee
                    (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β)
                    Nhelpee ;;;
                  option_Assume
                    (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β)
                    Nhelper.down ;;;
                  trigger (E := agE.{g+1} «Σ»)
                    (F := crisE.{g+1} «Σ»)
                    EventUnit.{g+1}
                    (agE.Assume
                      (HelpingResources.HelpDone
                        rid ret)) ;;;
                  Ret (E := crisE.{g+1}
                      «Σ»)
                    (R := Any.t.{g+1})
                    unitAny)) ;;
              ktr_t x
          refine gsim_option_Assume_both_view
            (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ)
            (r := Bot7) (g := rr)
            (Priv := iprop(HelpingResources.HelpAuth reqmap_ip ∗
              HelpingResources.HelpRun reqmap_ip))
            Nhelpee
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
              (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.2 :
                  lmodThread.{g+1}
                    «Σ»))).set stid
              (⇓cris (afterGuarantee_t ())))
            (HelpingOff.scopes mn)
            afterAssume_helpee_s
            afterAssume_helper_t rt1 rs1
            ?_ ?_ Hrs1 Hr1 ?_
          · simp [List.getElem?_set_self
              Hstid_helpee_src_set_length,
              afterHelpeeTau_s,
              afterAssume_helpee_s,
              SBRed.bind, SRed.bind,
              option_Assume_sred,
              itreeS.bind_bind]
          · simp [List.getElem?_set_self
              Hstid_tgt_map_length,
              afterGuarantee_t,
              afterAssume_helper_t,
              unitAny, SBRed.bind,
              SRed.bind,
              option_Assume_sred,
              itreeS.bind_bind]
          · intro rt2 rs2 Hrs2 Hr2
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
                    (jobs arghelp) ;;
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
                              Nhelpee ;;;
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
                      «Σ»)
                    («Σ» := «Σ»)
                    (α := α) (β := β)
                    Nhelpee ;;;
                  Ret (E := crisE.{g+1}
                      «Σ»)
                    (R := SAny.t.{g})
                    ret)) ;;
              ktr_s_helpee
                (Any.upcast
                  (T := SAny.t.{g}) ret)
            let afterYield_helper_t :
                Citree.{g+1}
                  (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              x <- ⇓sb(msk_scp
                (HelpingOff.scopes mn)
                msk_true)
                (SModTr.trans (Γ := Γ)
                  (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (ret <- SB.sandbox
                    (msk_pure
                      («Σ» := «Σ»))
                    (jobs arghelp) ;;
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
                              Nhelpee ;;;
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
                    Nhelpee ;;;
                  option_Assume
                    (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β)
                    Nhelper.down ;;;
                  trigger (E := agE.{g+1} «Σ»)
                    (F := crisE.{g+1} «Σ»)
                    EventUnit.{g+1}
                    (agE.Assume
                      (HelpingResources.HelpDone
                        rid ret)) ;;;
                  Ret (E := crisE.{g+1}
                      «Σ»)
                    (R := Any.t.{g+1})
                    unitAny)) ;;
              ktr_t x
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
              exact
                map_Forall_insert_some_state
                  (yieldSrcState ths mtid
                    st_ctx)
                  SchI.v_tid
                  (Any.upcast
                    (T := SchNat.{g})
                    (ULift.up
                      mtid_helpee))
                  Hst_src
            refine gsim_Yield_tgt
              (Γ := Γ) (α := α) (β := β)
              (τ := τ) (mn := mn)
              (msk := msk) (jobs := jobs)
              (r := Bot7) (g := rr)
              (Priv := iprop(HelpingResources.HelpAuth reqmap_ip ∗
                HelpingResources.HelpRun reqmap_ip))
              (N := Nhelpee)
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
              afterYield_helper_t
              ctx st_ctx rs_t rs_s ths
              mtid_helpee mtid rt2 rs2
              WFS WF Hst_src_helpee Hst_tgt
              Hrs2 Hr2 ?_ ?_ ?_ ?_
            · simp [List.getElem?_set_self
                Hstid_helpee_src_set_length,
                afterAssume_helpee_s,
                afterYield_helpee_s,
                SBRed.bind, SRed.bind,
                itreeS.bind_bind]
            · rw [List.getElem?_set_self
                Hstid_tgt_map_length]
              dsimp [afterAssume_helper_t,
                afterYield_helper_t]
              rw [itreeS.unfold_iter]
              simp [SRed.bind, SRed.ret,
                SBRed.bind, SBRed.ret,
                Red.bind,
                itreeS.bind_bind,
                itreeS.bind_ret_l,
                ITree.on_left]
              congr
              funext _
              congr
              funext _
              congr
              rename_i _ ret
              cases ret <;> rfl
            · rw [List.set_set,
                List.set_set]
              let yieldThenJob_s :
                  Citree.{g+1}
                    (lmodE.{g+1} (GRAUR «Σ»))
                    Any.t.{g+1} :=
                ⇓cris
                  ((⇓sb(msk_scp
                    (HelpingOff.scopes mn)
                    msk_true)
                    (SModTr.trans
                      (Γ := Γ) (α := α)
                      (β := β)
                      (∅ : specmap.{g+1}
                        «Σ»)
                      (Sch.yield_namespace
                        (E := crisE.{g+1}
                          «Σ»)
                        («Σ» := «Σ»)
                        (α := α) (β := β)
                        Nhelpee))) ;;;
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
                  (N := Nhelpee)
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
                      mtid_helpee st_ctx)
                  (prog_s := prog_s
                    (Γ := Γ) (α := α)
                    (β := β) (τ := τ) mn
                    msk jobs ctx rs_s)
                  (tid_s := stid_helpee)
                  (tp_s :=
                    srcPoolAfterHelper.set
                      stid_helpee
                      yieldThenJob_s)
                  (scp :=
                    HelpingOff.scopes mn)
                  (cont_s :=
                    afterYield_helpee_s)
                  (res := rs2)
                  (itr_t :=
                    interpThread
                      (prog_t (Γ := Γ)
                        (α := α) (β := β)
                        (τ := τ) mn msk
                        jobs ctx rs_t)
                      stid
                      (tgtPool.set stid
                        (⇓cris
                          afterYield_helper_t))
                      (yieldTgtState ths mtid
                        st_ctx, rt2))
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
                      (crisE.{g+1} «Σ»)
                      Any.t.{g+1} :=
                  ret' <- ⇓sb(msk_scp
                    (HelpingOff.scopes mn)
                    msk_true)
                    (SModTr.trans
                      (Γ := Γ) (α := α)
                      (β := β)
                      (∅ : specmap.{g+1}
                        «Σ»)
                      (ret' <-
                        match ret with
                        | Sum.inl arg1 =>
                            Tau
                              (ITree.iter
                                (fun arg =>
                                  Sch.yield_namespace
                                    (E :=
                                      crisE.{g+1}
                                        «Σ»)
                                    («Σ» := «Σ»)
                                    (α := α)
                                    (β := β)
                                    Nhelpee ;;;
                                  SB.sandbox
                                    (msk_pure
                                      («Σ» :=
                                        «Σ»))
                                    (jobs arg))
                                arg1)
                        | Sum.inr ret =>
                            Ret
                              (E :=
                                crisE.{g+1}
                                  «Σ»)
                              (R := SAny.t.{g})
                              ret ;;
                        Sch.yield_namespace
                          (E := crisE.{g+1}
                            «Σ»)
                          («Σ» := «Σ»)
                          (α := α) (β := β)
                          Nhelpee ;;;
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
                      (crisE.{g+1} «Σ»)
                      Any.t.{g+1} :=
                  x <- ⇓sb(msk_scp
                    (HelpingOff.scopes mn)
                    msk_true)
                    (SModTr.trans
                      (Γ := Γ) (α := α)
                      (β := β)
                      (∅ : specmap.{g+1}
                        «Σ»)
                      (ret1 <-
                        ITree.on_left ret
                          (fun arg =>
                            Tau
                              (ITree.iter
                                (fun arg =>
                                  Sch.yield_namespace
                                    (E :=
                                      crisE.{g+1}
                                        «Σ»)
                                    («Σ» := «Σ»)
                                    (α := α)
                                    (β := β)
                                    Nhelpee ;;;
                                  SB.sandbox
                                    (msk_pure
                                      («Σ» :=
                                        «Σ»))
                                    (jobs arg))
                                arg)) ;;
                        option_Guarantee
                          (Γ := Γ)
                          («Σ» := «Σ»)
                          (α := α) (β := β)
                          Nhelpee ;;;
                        option_Assume
                          (Γ := Γ)
                          («Σ» := «Σ»)
                          (α := α) (β := β)
                          Nhelper.down ;;;
                        trigger (E := agE.{g+1} «Σ»)
                          (F := crisE.{g+1} «Σ»)
                          EventUnit.{g+1}
                          (agE.Assume
                            (HelpingResources.HelpDone
                              rid ret1)) ;;;
                        Ret
                          (E := crisE.{g+1}
                            «Σ»)
                          (R := Any.t.{g+1})
                          unitAny)) ;;
                  ktr_t x
                have Hsrc_job_direct :
                    afterYield_helpee_s =
                      (x <- ⇓sb(msk_scp
                        (HelpingOn.scopes mn)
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
                              arghelp))) ;;
                        jobK_s_direct x) := by
                  simp [afterYield_helpee_s,
                    jobK_s_direct,
                    HelpingOn.scopes,
                    HelpingOff.scopes,
                    SRed.bind, SRed.ret,
                    SBRed.bind, SBRed.ret,
                    Red.bind,
                    itreeS.bind_bind,
                    itreeS.bind_ret_l,
                    ITree.on_left]
                have Htgt_job_direct :
                    afterYield_helper_t =
                      (x <- ⇓sb(msk_scp
                        (HelpingOff.scopes mn)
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
                              arghelp))) ;;
                        jobK_t_direct x) := by
                  simp [afterYield_helper_t,
                    jobK_t_direct,
                    HelpingOn.scopes,
                    HelpingOff.scopes,
                    SRed.bind, SRed.ret,
                    SBRed.bind, SBRed.ret,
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
                  (Γ := Γ) (α := α)
                  (β := β) (τ := τ)
                  (r := Bot7) (g := rr)
                  (iprop(HelpingResources.HelpAuth reqmap_ip ∗
                    HelpingResources.HelpRun reqmap_ip) : iProp «Σ»)
                  (job := jobs arghelp)
                  (RR := fun ret_src
                      ret_tgt :
                      threadRet.{g+1}
                        «Σ» =>
                    ret_src.2 =
                      ret_tgt.2)
                  (st_s :=
                    yieldSrcState ths
                      mtid_helpee st_ctx)
                  (st_t :=
                    yieldTgtState ths mtid st_ctx)
                  (prog_s := prog_s
                    (Γ := Γ) (α := α)
                    (β := β) (τ := τ) mn
                    msk jobs ctx rs_s)
                  (prog_t := prog_t
                    (Γ := Γ) (α := α)
                    (β := β) (τ := τ) mn
                    msk jobs ctx rs_t)
                  (tid_s := stid_helpee)
                  (tid_t := stid)
                  (tp_s :=
                    srcPoolAfterHelper)
                  (tp_t := tgtPool)
                  (sp := (∅ :
                    specmap.{g+1} «Σ»))
                  (k_s := jobK_s_direct)
                  (k_t := jobK_t_direct)
                  (res_t := rt2) (res_s := rs2)
                  (mn := mn)
                  Hstid_helpee_src_set_length
                  Hstid_tgt_map_length
                  Hrs2 Hr2 ?_
                intro rt3 rs3 ret Hrs3 Hr3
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
                              HelpingResources.HelpAuth reqmap_ip ∗
                              HelpingResources.HelpRun reqmap_ip))) →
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
                                Nhelpee))) ;;;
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
                          Nhelpee
                    | some true =>
                        option_Guarantee
                          (Γ := Γ)
                          («Σ» := «Σ»)
                          (α := α)
                          (β := β)
                          Nhelpee ;;;
                        Sch.yieldCall
                          (E :=
                            crisE.{g+1}
                              «Σ») ;;;
                        option_Assume
                          (Γ := Γ)
                          («Σ» := «Σ»)
                          (α := α)
                          (β := β)
                          Nhelpee ;;;
                        Sch.yield_namespace
                          (E :=
                            crisE.{g+1}
                              «Σ»)
                          («Σ» := «Σ»)
                          (α := α)
                          (β := β)
                          Nhelpee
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
                              Nhelpee
                        | some true =>
                            option_Guarantee
                              (Γ := Γ)
                              («Σ» := «Σ»)
                              (α := α)
                              (β := β)
                              Nhelpee ;;;
                            Sch.yieldCall
                              (E :=
                                crisE.{g+1}
                                  «Σ») ;;;
                            option_Assume
                              (Γ := Γ)
                              («Σ» := «Σ»)
                              (α := α)
                              (β := β)
                              Nhelpee ;;;
                            Sch.yield_namespace
                              (E :=
                                crisE.{g+1}
                                  «Σ»)
                              («Σ» := «Σ»)
                              (α := α)
                              (β := β)
                              Nhelpee)) ;;;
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
                            Nhelpee ;;;
                          Sch.yield_namespace
                            (E :=
                              crisE.{g+1}
                                «Σ»)
                            («Σ» := «Σ»)
                            (α := α)
                            (β := β)
                            Nhelpee)) ;;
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
                            Nhelper.down ;;;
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
                      (iprop(HelpingResources.HelpAuth reqmap_ip ∗
                        HelpingResources.HelpRun reqmap_ip) : iProp «Σ»)
                      Nhelpee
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
                        ITree.on_left,
                        unitAny]
                  · intro rt4 rs4 Hrs4 Hr4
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
                            Nhelpee ;;;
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
                              Nhelpee)) ;;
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
                            rs4)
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
                              (x <- (yield
                                (Γ := Γ)
                                (α := α)
                                (β := β)
                                (τ := τ)
                                msk)
                                Sch.yieldArg ;;
                              Tau
                                (⇓cris
                                  (callCont_helpee_s
                                    x))))
                            (yieldSrcState
                              ths
                              mtid_helpee
                              st_ctx,
                              rs4) := by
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
                          (x <- (yield
                            (Γ := Γ)
                            (α := α)
                            (β := β)
                            (τ := τ)
                            msk)
                            Sch.yieldArg ;;
                          Tau
                            (⇓cris
                              (callCont_helpee_s
                                x))))[stid_helpee]? =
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
                      (rs_s := rs4)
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
                        (tid <- SModTr.HoareGetTid
                          («Σ» := «Σ»)
                          (∅ :
                            specmap.{g+1}
                              «Σ»).2
                          none ;;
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
                                  vret))) ;;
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
                      (rs_s := rs4)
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
                        Hths_cur]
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
                        [Hthshelpee,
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
                          rs4)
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
                            (vret <- (SModTr.triggerYield
                                («Σ» :=
                                  «Σ»)
                                stid ;;;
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
                                  Nhelpee ;;;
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
                                      Nhelpee))) ;;;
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
                        let afterHelperAssume_s :
                            Unit →
                              Citree.{g+1}
                                (crisE.{g+1}
                                  «Σ»)
                                Any.t.{g+1} :=
                          fun _ =>
                            ktr_s unitAny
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
                                          Nhelper.down ;;;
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
                                              Nhelper.down)) ;;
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
                                  Nhelper.down ;;;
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
                                      Nhelper.down)) ;;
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
                                  Nhelper.down)) ;;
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
                            (iprop(HelpingResources.HelpAuth reqmap_ip ∗
                              HelpingResources.HelpRun reqmap_ip) : iProp «Σ»)
                            Nhelper.down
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
                                      Nhelper.down ;;;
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
                                          Nhelper.down)) ;;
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
                            rt4 rs4 ?_ ?_
                            Hrs4 Hr4 ?_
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
                        · intro rt5 rs5 Hrs5 Hr5
                          rw [List.set_set]
                          have Hinprogress :
                              PartialMap.get? reqmap_ip rid =
                                some help_state.InProgress := by
                            dsimp [reqmap_ip]
                            exact Iris.Std.lookup_insert
                          rcases HelpingResources.res_rel_publish
                              reqmap_ip rt5 rs5 rid retd Hinprogress
                              ⟨Hrs5, Hr5⟩ with
                            ⟨rt6, Hrt6, Hupd6, Hres6⟩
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
                              rw [subevent_ag_cris_eq]) ?_
                          refine ⟨rt6, Hrt6, Hupd6, ?_⟩
                          simp only [List.set_set]
                          let reqmap_done :
                              GMap Nat help_state.{g} :=
                            PartialMap.insert reqmap_ip rid
                              (help_state.Done retd)
                          refine
                            gsim_yield_namespace_src_none
                              (Γ := Γ)
                              (α := α)
                              (β := β)
                              (τ := τ)
                              (N :=
                                Nhelper.down)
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
                                rs5)
                              (itr_t :=
                                interpThread
                                  progT
                                  stid
                                  (tgtPool.set
                                    stid
                                    (⇓cris
                                      (ktr_t
                                        (Any.upcast
                                          (T := SchUnit.{g})
                                          (ULift.up
                                            ())))))
                                  (yieldTgtState
                                    ths
                                    mtid
                                    st_ctx,
                                    rt6))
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
                                  unitAny,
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
                                      (N := Nhelpee)
                                      (rid := rid)
                                      (arg := arghelp)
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
                                have Hreqmap_done :
                                    reqmap_rel
                                      tl_done
                                      reqmap_done := by
                                  dsimp
                                    [tl_done,
                                      reqmap_done,
                                      reqmap_ip]
                                  exact
                                    reqmap_rel_pend_inprogress_done
                                      tl
                                      reqmap
                                      stid
                                      stid_helpee
                                      rid
                                      Nhelpee
                                      arghelp
                                      arghelp
                                      retd
                                      (itr_s,
                                        itr_tgt0)
                                      (new_helper_s,
                                        new_helper_t)
                                      (helpee_s,
                                        helpee_t)
                                      (new_helpee_s,
                                        new_helpee_t)
                                      Htl
                                      Hhelpee
                                      Hreqmap
                                have Hres_done :
                                    HelpingResources.res_rel
                                      (hhelp := hhelp)
                                      reqmap_done rt6 rs5 := by
                                  simpa [reqmap_done] using Hres6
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
                                      ⇓cris
                                        (Tau
                                          (callCont_helper_s
                                            unitAny)))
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
                                      List.getElem?_map]
                                  exact
                                    ⟨helpee_s,
                                      some
                                        (Sum.inl
                                          (rid,
                                            help_state.Pend
                                              Nhelpee
                                              arghelp,
                                            none)),
                                      Hhelpee⟩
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
                                            rt6,
                                            rs5,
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
                                Nhelpee ;;;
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
                            Nhelpee))) ;;;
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
                                Nhelpee ;;;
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
                            Nhelpee ;;;
                            option_Assume
                              (Γ := Γ)
                              («Σ» := «Σ»)
                              (α := α)
                              (β := β)
                              Nhelper.down ;;;
                              trigger
                                (E := agE.{g+1} «Σ»)
                                (F := crisE.{g+1} «Σ»)
                                EventUnit.{g+1}
                                (agE.Assume
                                  (HelpingResources.HelpDone
                                    rid ret')) ;;;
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
                              HelpingResources.HelpAuth reqmap_ip ∗
                              HelpingResources.HelpRun reqmap_ip)))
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
                            ITree.on_left,
                            unitAny])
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
                            ITree.on_left,
                            unitAny])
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
                        HEq.rfl, rt3, rs3, arg1,
                        rfl, rfl, HEq.rfl,
                        HEq.rfl, Hrs3, Hr3⟩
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
                        (iprop(HelpingResources.HelpAuth reqmap_ip ∗
                          HelpingResources.HelpRun reqmap_ip) : iProp «Σ»)
                        Nhelpee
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
                                    Nhelpee))) ;;;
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
                          ITree.on_left,
                          unitAny]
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
                            Nhelpee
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
                                      Nhelpee))) ;;;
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
                            (iprop(HelpingResources.HelpAuth reqmap_ip ∗
                              HelpingResources.HelpRun reqmap_ip) : iProp «Σ»)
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
                                        ITree.on_left,
                                        unitAny])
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
                                        ITree.on_left,
                                        unitAny])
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
                            Hths_cur]
                          rfl
                        · intro mtid_t1
                            stid_t1
                            Hmtid_t1
                          refine ⟨mtid_t1,
                            stid_t1,
                            Hmtid_t1, ?_⟩
                          intro rt3 rs3 Hrs3 Hr3
                          rw [List.set_set,
                            List.set_set]
                          let helperLoop_s :
                              Citree.{g+1}
                                (lmodE.{g+1} (GRAUR «Σ»))
                                Any.t.{g+1} :=
                            ⇓cris
                              (Tau
                                (callCont_helper_s
                                  unitAny))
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
                                    Nhelpee ;;;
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
                                        Nhelpee))) ;;;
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
                                    Nhelpee ;;;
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
                                        Nhelpee))) ;;;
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
                                    Nhelpee)))
                          let helpeeLoopTag :
                              HelpThreadTag.{g} :=
                            some
                              (Sum.inl
                                (rid,
                                  help_state.InProgress,
                                  some
                                    (argj,
                                      Nhelpee)))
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
                                  Nhelper.down)
                                (N_helpee :=
                                  Nhelpee)
                                (rid := rid)
                                (itr_s :=
                                  ⇓cris
                                    (Tau
                                      (callCont_helper_s
                                        unitAny)))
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
                                          Nhelpee ;;;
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
                                              Nhelpee))) ;;;
                                        loopAfterYield_t)))
                                (ktr_s := ktr_s)
                                (ktr_t := ktr_t)
                                ?_ ?_ Hkont
                            · simp
                                [callCont_helper_s,
                                  unitAny,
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
                                  unitAny,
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
                                (jobarg := arghelp)
                                (N := Nhelpee)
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
                                          Nhelpee ;;;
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
                                              Nhelpee))) ;;;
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
                          have Hreqmap_loop :
                              reqmap_rel
                                tl_loop
                                reqmap_ip := by
                            dsimp
                              [tl_loop,
                                helperLoopTag,
                                helpeeLoopTag,
                                reqmap_ip]
                            exact
                              reqmap_rel_pend_inprogress
                                tl reqmap
                                stid
                                stid_helpee
                                rid
                                Nhelpee
                                arghelp
                                argj
                                (itr_s,
                                  itr_tgt0)
                                (helperLoop_s,
                                  helperLoop_t)
                                (helpee_s,
                                  helpee_t)
                                (helpeeLoop_s,
                                  helpeeLoop_t)
                                Htl
                                Hhelpee
                                Hreqmap
                          have Hlookup_base :
                              ∀ (i :
                                  Nat)
                                (old_s
                                  old_t :
                                  Citree.{g+1}
                                    (lmodE.{g+1} (GRAUR «Σ»))
                                    Any.t.{g+1})
                                (old_tag :
                                  HelpThreadTag.{g}),
                                tl[i]? =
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
                                    helpTagActive
                                      ths i
                                      old_tag := by
                            intro i old_s
                              old_t old_tag
                              Hget
                            simpa
                              [helpTagActive]
                              using!
                                Hlookup
                                  i old_s
                                  old_t
                                  old_tag
                                  Hget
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
                                    helpTagActive
                                      ths i
                                      old_tag := by
                            dsimp
                              [tl_loop]
                            exact
                              help_lookup_set_two
                                (Γ := Γ)
                                (α := α)
                                (β := β)
                                (τ := τ)
                                (mn := mn)
                                (msk := msk)
                                (jobs := jobs)
                                tl ths
                                stid_helpee
                                stid
                                helpeeLoop_s
                                helpeeLoop_t
                                helperLoop_s
                                helperLoop_t
                                helpeeLoopTag
                                helperLoopTag
                                Hstid_helpee_length
                                Hstid_cur_length
                                Hstid_helpee_ne
                                Hlookup_base
                                Hhelpee_rel_loop
                                (by
                                  exact
                                    ⟨mtid_helpee,
                                      ro_helpee,
                                      Hthshelpee⟩)
                                Hhelper_rel_loop
                                (by
                                  simp
                                    [helpTagActive,
                                      helperLoopTag])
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
                                  Option
                                    Any.t.{g+1}) =>
                                  v.isSome =
                                    true)
                                (yieldTgtState
                                  ths
                                  mtid_t1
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
                                helperLoop_s)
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
                                Hhelpee]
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
                                      rt3,
                                      rs3,
                                      smj_mid,
                                      smj_mid,
                                      tl_loop,
                                      mtid_t1,
                                      stid_t1,
                                      ths,
                                      st_ctx,
                                      reqmap_ip,
                                      rfl,
                                      rfl,
                                      HEq.rfl,
                                      HEq.rfl,
                                      Hreqmap_loop,
                                      Hlookup_loop,
                                      Hst_src_loop,
                                      Hst_tgt_loop,
                                      ⟨Hrs3, Hr3⟩⟩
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
                        rt3 rs3 ret1 Hrs3 Hr3
            · intro Hmtid
              constructor
              · rw [List.getElem?_map,
                  Hths_cur]
                rfl
              · intro mtid_t1 stid_t1
                  Hmtid_t1
                refine ⟨mtid_t1, stid_t1,
                  Hmtid_t1, ?_⟩
                intro rt3 rs3 Hrs3 Hr3
                rw [List.set_set,
                  List.set_set]
                let helperLoop_s :
                    Citree.{g+1}
                      (lmodE.{g+1} (GRAUR «Σ»))
                      Any.t.{g+1} :=
                  ⇓cris
                    (Tau
                      (callCont_helper_s
                        unitAny))
                let helperLoop_t :
                    Citree.{g+1}
                      (lmodE.{g+1} (GRAUR «Σ»))
                      Any.t.{g+1} :=
                  ⇓cris
                    (Tau
                      ((⇓sb(msk_scp
                        (HelpingOff.scopes
                          mn) msk_true)
                        (option_Assume
                          (Γ := Γ)
                          («Σ» := «Σ»)
                          (α := α)
                          (β := β)
                          Nhelpee ;;;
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
                              Nhelpee))) ;;;
                      afterYield_helper_t))
                let helpeeLoop_s :
                    Citree.{g+1}
                      (lmodE.{g+1} (GRAUR «Σ»))
                      Any.t.{g+1} :=
                  ⇓cris
                    (Tau
                      ((⇓sb(msk_scp
                        (HelpingOff.scopes
                          mn) msk_true)
                        (option_Assume
                          (Γ := Γ)
                          («Σ» := «Σ»)
                          (α := α)
                          (β := β)
                          Nhelpee ;;;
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
                              Nhelpee))) ;;;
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
                      (rid,
                        (arghelp,
                          Nhelpee)))
                let helpeeLoopTag :
                    HelpThreadTag.{g} :=
                  some
                    (Sum.inl
                      (rid,
                        help_state.InProgress,
                        some
                          (arghelp,
                            Nhelpee)))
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
                      jobs helperLoop_s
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
                      (arg := arghelp)
                      (N_helper :=
                        Nhelper.down)
                      (N_helpee :=
                        Nhelpee)
                      (rid := rid)
                      (itr_s :=
                        ⇓cris
                          (Tau
                            (callCont_helper_s
                              unitAny)))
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
                                Nhelpee ;;;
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
                                    Nhelpee))) ;;;
                            afterYield_helper_t)))
                      (ktr_s := ktr_s)
                      (ktr_t := ktr_t)
                      ?_ ?_ Hkont
                  · simp
                      [callCont_helper_s,
                        unitAny,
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
                        unitAny,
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
                      jobs helpeeLoop_s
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
                      (arg := arghelp)
                      (jobarg := arghelp)
                      (N := Nhelpee)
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
                                Nhelpee ;;;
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
                                    Nhelpee))) ;;;
                            afterYield_helpee_s)))
                      (itr_t := helpee_t)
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
                have Hreqmap_loop :
                    reqmap_rel tl_loop
                      reqmap_ip := by
                  dsimp
                    [tl_loop,
                      helperLoopTag,
                      helpeeLoopTag,
                      reqmap_ip]
                  exact
                    reqmap_rel_pend_inprogress
                      tl reqmap stid
                      stid_helpee
                      rid Nhelpee
                      arghelp arghelp
                      (itr_s, itr_tgt0)
                      (helperLoop_s,
                        helperLoop_t)
                      (helpee_s,
                        helpee_t)
                      (helpeeLoop_s,
                        helpeeLoop_t)
                      Htl Hhelpee
                      Hreqmap
                have Hlookup_base :
                    ∀ (i : Nat)
                      (old_s old_t :
                        Citree.{g+1}
                          (lmodE.{g+1} (GRAUR «Σ»))
                          Any.t.{g+1})
                      (old_tag :
                        HelpThreadTag.{g}),
                      tl[i]? =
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
                          jobs old_s
                          old_t old_tag ∧
                        helpTagActive ths
                          i old_tag := by
                  intro i old_s old_t
                    old_tag Hget
                  simpa [helpTagActive]
                    using!
                      Hlookup i old_s
                        old_t old_tag
                        Hget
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
                          jobs old_s
                          old_t old_tag ∧
                          helpTagActive ths
                            i old_tag := by
                  dsimp [tl_loop]
                  exact
                    help_lookup_set_two
                      (Γ := Γ)
                      (α := α)
                      (β := β)
                      (τ := τ)
                      (mn := mn)
                      (msk := msk)
                      (jobs := jobs)
                      tl ths
                      stid_helpee stid
                      helpeeLoop_s
                      helpeeLoop_t
                      helperLoop_s
                      helperLoop_t
                      helpeeLoopTag
                      helperLoopTag
                      Hstid_helpee_length
                      Hstid_cur_length
                      Hstid_helpee_ne
                      Hlookup_base
                      Hhelpee_rel_loop
                      (by
                        exact
                          ⟨mtid_helpee,
                            ro_helpee,
                            Hthshelpee⟩)
                      Hhelper_rel_loop
                      (by
                        simp
                          [helpTagActive,
                            helperLoopTag])
                have Hst_src_loop :
                    FinMap.map_Forall
                      (fun _ (v :
                        Option
                          Any.t.{g+1}) =>
                        v.isSome = true)
                      (yieldSrcState ths
                        mtid_t1
                        st_ctx) := by
                  rw [← yieldSrcState_insert_v_tid
                    ths mtid mtid_t1
                    st_ctx Hst_src]
                  exact
                    map_Forall_insert_some_state
                      (yieldSrcState ths
                        mtid st_ctx)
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
                        Option
                          Any.t.{g+1}) =>
                        v.isSome = true)
                      (yieldTgtState ths
                        mtid_t1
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
                      srcPoolAfterHelper]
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
                    (i := stid_helpee)
                    (j := stid)
                    (a := helpeeLoop_s)
                    (b := helperLoop_s)
                    Hstid_helpee_ne]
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
                have Htgt_helpee_get :
                    tgtPool[stid_helpee]? =
                      some helpeeLoop_t := by
                  simp
                    [tgtPool,
                      helpeeLoop_t,
                      List.getElem?_map,
                      Hhelpee]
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
                      tgtPool.set stid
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
                    tgtPool.set stid
                      helperLoop_t
                  rw [Htgt_set_helpee]
                rw [← Hsrc_map_loop,
                  ← Htgt_map_loop]
                apply
                  Paco.gpaco7_step
                    (gf_mon :=
                      gsim_mon)
                apply
                  _gsim.gsim_progress
                    (ps0 := smj_mid)
                    (pt0 := smj_mid)
                · gbase
                  apply CIH
                  refine
                    ⟨rfl, rfl,
                      HEq.rfl, rt3,
                      rs3,
                      smj_mid,
                      smj_mid,
                      tl_loop,
                      mtid_t1,
                      stid_t1, ths,
                      st_ctx,
                      reqmap_ip, rfl,
                      rfl, HEq.rfl,
                      HEq.rfl,
                      Hreqmap_loop,
                      Hlookup_loop,
                      Hst_src_loop,
                      Hst_tgt_loop,
                      ⟨Hrs3, Hr3⟩⟩
                · exact
                    smj_lt_mid_top
                · exact
                    smj_lt_mid_top
end HelpingOnOff

end
end CRIS
