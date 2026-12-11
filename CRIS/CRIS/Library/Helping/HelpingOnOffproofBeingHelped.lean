/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofContext
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off in-progress helped case

Named helper for the Rocq HEAD line-1684 subcase.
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
Remaining subcase of Rocq HEAD line 1684 `{ (* 2. InProgress client *) }`, where the
client is already being helped and the target pending path either observes the
request map or freezes.
-/
theorem helping_onoff_case_inprogress_being_helped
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
    (arg jobarg : SAny.t.{g}) (N : Option Namespace) (rid : Nat)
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
      tl[stid]? = some ((itr_s, itr_tgt0), some (Sum.inl (rid, help_state.InProgress, some (arg, N)))))
    (Hreqmap : reqmap_rel tl reqmap)
    (Hextra :
      ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
        ths[mtid_i]? = some (stid, ro_i))
    (Htid_src :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? = some itr_s)
    (Htid_tgt :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? = some itr_tgt0)
    (Hsrc_eq :
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn jobs N arg ktr_s)
    (Htgt_eq :
      itr_tgt0 = helpee_pend_t (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn jobs N rid jobarg ktr_t)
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
  -- Coq branch `{ (* 2. InProgress client / 2.2 being helped *) ... }`.
  have Hrs : ✓ rs := Hres.1
  have Hr : (Own rs : iProp «Σ») ⊢
      iprop(|==> (Own rt ∗ HelpingResources.HelpAuth reqmap ∗
        HelpingResources.HelpRun reqmap)) := Hres.2
  have Hcontinue_tag_active :=
    helping_onoff_continue_tag_active
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx
      CIH Hstid_cur_length Hlookup Hst_src
  rw [Hsrc_eq] at Htid_src
  rw [Htgt_eq] at Htid_tgt
  refine gsim_tau_src (Hi := by
    simpa [helpee_inprogress_s] using Htid_src) ?_
  refine gsim_tau_tgt (Hi := by
    simpa [helpee_pend_t] using Htid_tgt) ?_
  let afterAssume_s : Unit →
      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    fun _ =>
      ret <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            ret <- SB.sandbox (msk_pure («Σ» := «Σ»))
              (jobs arg) ;;
            ret <- match ret with
              | Sum.inl arg1 =>
                  Tau (ITree.iter (fun arg =>
                    Sch.yield_namespace
                      (E := crisE.{g+1} «Σ»)
                      («Σ» := «Σ») (α := α) (β := β)
                      N ;;;
                    SB.sandbox (msk_pure («Σ» := «Σ»))
                      (jobs arg)) arg1)
              | Sum.inr ret =>
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := SAny.t.{g}) ret ;;
            Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := SAny.t.{g}) ret)) ;;
      ktr_s (Any.upcast (T := SAny.t.{g}) ret)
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
              (α := α) (β := β) mn jobs rid) ;;
          Ret (E := crisE.{g+1} «Σ»)
            (R := Any.t.{g+1}) x) ;;
      ktr_t x
  let current_s : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
    ⇓cris (ret <- ⇓sb(msk_scp (HelpingOff.scopes mn)
      msk_true)
        (option_Assume (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) N ;;;
          SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (Sch.yield_namespace
                (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) N ;;;
              ret <- SB.sandbox
                (msk_pure («Σ» := «Σ»)) (jobs arg) ;;
              ret <- match ret with
                | Sum.inl arg1 =>
                    Tau (ITree.iter (fun arg =>
                      Sch.yield_namespace
                        (E := crisE.{g+1} «Σ»)
                        («Σ» := «Σ») (α := α) (β := β)
                        N ;;;
                      SB.sandbox (msk_pure («Σ» := «Σ»))
                        (jobs arg)) arg1)
                | Sum.inr ret =>
                    Ret (E := crisE.{g+1} «Σ»)
                      (R := SAny.t.{g}) ret ;;
              Sch.yield_namespace
                (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) N ;;;
              Ret (E := crisE.{g+1} «Σ»)
                (R := SAny.t.{g}) ret)) ;;
      ktr_s (Any.upcast (T := SAny.t.{g}) ret))
  let current_t :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
    ⇓cris (x <- ⇓sb(msk_scp
        (HelpingOff.scopes mn) msk_true)
      (option_Assume (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) N ;;;
        x <- SModTr.trans (Γ := Γ) (α := α)
          (β := β) (∅ : specmap.{g+1} «Σ»)
          (Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            HelpingOn.try_run (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) mn jobs rid) ;;
        Ret (E := crisE.{g+1} «Σ»)
          (R := Any.t.{g+1}) x) ;;
      ktr_t x)
  have Hstid_src_map_length :
      stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»))).length := by
    simpa [List.length_map] using Hstid_cur_length
  have Hstid_tgt_map_length :
      stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»))).length := by
    simpa [List.length_map] using Hstid_cur_length
  refine gsim_option_Assume_both_view (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) (r := Bot7) (g := rr)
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
      (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
      current_s)
    ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
      (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
      current_t)
    (HelpingOff.scopes mn) afterAssume_s afterAssume_t
    rt rs ?_ ?_ Hrs Hr ?_
  · simp [List.getElem?_set_self Hstid_src_map_length,
      current_s, afterAssume_s, SBRed.bind, SRed.bind,
      itreeS.bind_bind]
  · simp [List.getElem?_set_self Hstid_tgt_map_length,
      current_t, afterAssume_t, SBRed.bind, SRed.bind,
      itreeS.bind_bind]
  · intro rt1 rs1 Hrs1 Hr1
    rw [List.set_set, List.set_set]
    let afterYield_s :
        Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
      ret <- ⇓sb(msk_scp (HelpingOff.scopes mn)
        msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (ret <- SB.sandbox
            (msk_pure («Σ» := «Σ»)) (jobs arg) ;;
            ret <- match ret with
              | Sum.inl arg1 =>
                  Tau (ITree.iter (fun arg =>
                    Sch.yield_namespace
                      (E := crisE.{g+1} «Σ»)
                      («Σ» := «Σ») (α := α) (β := β)
                      N ;;;
                    SB.sandbox (msk_pure («Σ» := «Σ»))
                      (jobs arg)) arg1)
              | Sum.inr ret =>
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := SAny.t.{g}) ret ;;
            Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := SAny.t.{g}) ret)) ;;
      ktr_s (Any.upcast (T := SAny.t.{g}) ret)
    let afterYield_t :
        Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
      x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (HelpingOn.try_run (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) mn jobs rid)) ;;
      ktr_t x
    refine gsim_Yield_tgt (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β)
      (τ := τ) (mn := mn) (msk := msk)
      (jobs := jobs) (r := Bot7) (g := rr)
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
      ctx st_ctx rs_t rs_s ths mtid mtid rt1 rs1 WFS WF
      Hst_src Hst_tgt Hrs1 Hr1 ?_ ?_ ?_ ?_
    · simp [List.getElem?_set_self Hstid_src_map_length,
        afterAssume_s, afterYield_s, SBRed.bind,
        SRed.bind, itreeS.bind_bind]
    · simp [List.getElem?_set_self Hstid_tgt_map_length,
        afterAssume_t, afterYield_t, SRed.bind, SRed.ret,
        SBRed.bind, SBRed.ret, itreeS.bind_bind,
        itreeS.bind_ret_l]
    · rw [List.set_set, List.set_set]
      have Hinprogress0 :
          PartialMap.get? reqmap rid =
            some help_state.InProgress := by
        exact reqmap_rel_Some reqmap rid tl stid
          (itr_s, itr_tgt0) help_state.InProgress
          (some (arg, N)) Htl Hreqmap
      let tryRunAfterChoose
          (oret : ULift.{g+2,g+1} (Option SAny.t.{g})) :
          itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
        match oret.down with
        | none =>
            N2 <- trigger (E := coreE.{g+1})
              (F := crisE.{g+1} «Σ») HelpNamespace.{g+1}
              (coreE.Choose HelpNamespace.{g+1}) ;;
            arg2 <- trigger (E := coreE.{g+1})
              (F := crisE.{g+1} «Σ»)
              (ULift.{g+2,g+1} SAny.t.{g})
              (coreE.Choose (ULift.{g+2,g+1} SAny.t.{g})) ;;
            trigger (E := agE.{g+1} «Σ»)
              (F := crisE.{g+1} «Σ») EventUnit.{g+1}
              (agE.Guarantee (HelpingResources.HelpPend
                rid N2.down arg2.down)) ;;;
            ret2 <- ITree.iter (fun arg2 =>
              Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β) N2.down ;;;
                SB.sandbox (msk_pure («Σ» := «Σ»))
                  (jobs arg2)) arg2.down ;;
            trigger (E := agE.{g+1} «Σ»)
              (F := crisE.{g+1} «Σ») EventUnit.{g+1}
              (agE.Assume (HelpingResources.HelpDone rid ret2)) ;;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SAny.t.{g}) ret2)
        | some ret2 =>
            trigger (E := agE.{g+1} «Σ»)
              (F := crisE.{g+1} «Σ») EventUnit.{g+1}
              (agE.Guarantee
                (HelpingResources.HelpDone rid ret2)) ;;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SAny.t.{g}) ret2)
      let k_choose
          (oret : ULift.{g+2,g+1} (Option SAny.t.{g})) :
          Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
        x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (tryRunAfterChoose oret)) ;;
        ktr_t x
      refine gsim_Choose_tgt
        (X := ULift.{g+2,g+1} (Option SAny.t.{g}))
        (k := k_choose)
        (Hi := by
          simp only [List.getElem?_set_self
            Hstid_tgt_map_length, Option.some.injEq,
            afterYield_t, HelpingOn.try_run, k_choose,
            itreeS.trigger, ITree.trigger]
          rw [SRed.bind]
          rw [SBRed.bind]
          rw [SRed.vis_coreE]
          rw [SBRed.vis]
          simp only [subevent_core_cris_eq, msk_scp,
            msk_true, SB.msk_default, Bool.true_or, Bool.cond_true,
            crisChoose, crisCore, SRed.ret, SBRed.ret,
            itreeS.bind_bind, itreeS.bind_ret_l]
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
                rid N2.down arg2.down)) ;;;
            ret2 <- ITree.iter (fun arg2 =>
              Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β) N2.down ;;;
                SB.sandbox (msk_pure («Σ» := «Σ»))
                  (jobs arg2)) arg2.down ;;
            trigger (E := agE.{g+1} «Σ»)
              (F := crisE.{g+1} «Σ») EventUnit.{g+1}
              (agE.Assume (HelpingResources.HelpDone rid ret2)) ;;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SAny.t.{g}) ret2)
          let k_N2 (N2 : HelpNamespace.{g+1}) :
              Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
            x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g+1} «Σ») (afterN2 N2)) ;;
            ktr_t x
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
                rid N2.down arg2.down)) ;;;
            ret2 <- ITree.iter (fun arg2 =>
              Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β) N2.down ;;;
                SB.sandbox (msk_pure («Σ» := «Σ»))
                  (jobs arg2)) arg2.down ;;
            trigger (E := agE.{g+1} «Σ»)
              (F := crisE.{g+1} «Σ») EventUnit.{g+1}
              (agE.Assume (HelpingResources.HelpDone rid ret2)) ;;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SAny.t.{g}) ret2)
          let k_arg2
              (arg2 : ULift.{g+2,g+1} SAny.t.{g}) :
              Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
            x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g+1} «Σ») (afterArg2 arg2)) ;;
            ktr_t x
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
              (agE.Assume (HelpingResources.HelpDone rid ret2)) ;;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SAny.t.{g}) ret2)
          let k_pend (_ : Unit) :
              Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
            x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g+1} «Σ») afterPend) ;;
            ktr_t x
          refine gsim_Guarantee_tgt
            (P := HelpingResources.HelpPend
              rid N2.down arg2.down)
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
            reqmap rt1 rs1 rid N2.down arg2.down rt2
            ⟨Hrs1, Hr1⟩ Hupd.2
          rw [Hinprogress0] at Hclaim
          cases Hclaim.1
      | some ret0 =>
          let k_done (_ : Unit) :
              Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
            ktr_t (Any.upcast (T := SAny.t.{g}) ret0)
          refine gsim_Guarantee_tgt
            (P := HelpingResources.HelpDone rid ret0)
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
                itreeS.bind_bind, itreeS.bind_ret_l]) ?_
          intro rt2 Hupd
          have Hobserve := HelpingResources.res_rel_observe
            reqmap rt1 rs1 rid ret0 rt2
            ⟨Hrs1, Hr1⟩ Hupd.2
          rw [Hinprogress0] at Hobserve
          cases Hobserve.1
    · intro Hmtid
      constructor
      · exact Hmtid
      · intro mtid_t1 stid_t1 Hmtid_t1
        refine ⟨mtid_t1, stid_t1, Hmtid_t1, ?_⟩
        intro rt2 rs2 Hrs2 Hr2
        rw [List.set_set, List.set_set]
        let new_s :
            Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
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
            Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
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
              (some (Sum.inl (rid,
                help_state.InProgress, some (arg, N)))) := by
          refine help_rel.help_rel_helpee_inprogress
            (Γ := Γ) (α := α) (β := β) (τ := τ)
            (mn := mn) (msk := msk) (jobs := jobs)
            (arg := arg) (jobarg := jobarg)
            (N := N) (rid := rid)
            (itr_s := new_s) (itr_t := new_t)
            (ktr_s := ktr_s) (ktr_t := ktr_t) ?_ ?_ Hkont
          · simp [new_s, afterYield_s,
              helpee_inprogress_s, SRed.bind,
              SBRed.bind, itreeS.bind_bind,
              itreeS.bind_ret_l]
            rfl
          · simp [new_t, afterYield_t, helpee_pend_t,
              SRed.bind, SRed.ret, SBRed.bind,
              SBRed.ret, itreeS.bind_bind,
              itreeS.bind_ret_l]
        have Hreqmap_new :
            reqmap_rel
              (tl.set stid ((new_s, new_t),
                some (Sum.inl (rid,
                  help_state.InProgress,
                  some (arg, N)))))
              reqmap := by
          exact reqmap_rel_id stid (itr_s, itr_tgt0)
            (new_s, new_t)
            (some (Sum.inl (rid,
              help_state.InProgress, some (arg, N))))
            tl reqmap Htl Hreqmap
        exact Hcontinue_tag_active rt2 rs2 reqmap
          ⟨Hrs2, Hr2⟩ Hst_tgt new_s new_t
          (some (Sum.inl (rid,
            help_state.InProgress, some (arg, N))))
          Hrel_new Hreqmap_new Hextra mtid_t1
          stid_t1

end HelpingOnOff

end
end CRIS
