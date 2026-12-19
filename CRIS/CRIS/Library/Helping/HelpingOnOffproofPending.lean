/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofContinue
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off pending-client case

Pending client branch of `library/helping/HelpingOnOffOwner.v` (lines 165–349).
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

open owner_phase thread_role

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
The pending client follows the Rocq proof in five steps.

1. Expose the matching source `helpee_inprogress_s` and target `helpee_pend_t`.
2. Synchronize the outer option-assume and scheduler yield.
3. Read the target request map and use `reqmap_rel` to find the pending request.
4. Move the request through `Pend → InProgress`, run the job loop, then write
   `Done ret` when the job returns.
5. After every scheduler switch, re-enter the Paco invariant through
   `helping_onoff_continue_tag_active` with the updated tag/request-map relation.
-/
/-- Shared by the active client and the exit branch of the prehelp loop. -/
theorem helping_onoff_try_run_pending
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (WF : Mod.wf
      (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (WFS : Mod.wf
      (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (rt1 rs1 : GRAUR «Σ»)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (reqmap : GMap Nat help_state.{g})
    (itr_s itr_tgt0 : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (phase : owner_phase) (N : Option Namespace) (reqid : Nat)
    (arg : SAny.t.{g})
    (k_s k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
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
          thread_role_wf stid ths i old_tag)
    (Hst_src :
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldSrcState ths mtid st_ctx))
    (Hst_tgt :
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldTgtState ths mtid st_ctx))
    (Hrs1 : ✓ rs1)
    (Hr1 : (Own rs1 : iProp «Σ») ⊢ iprop(|==> (Own rt1 ∗
      HelpingResources.HelpAuth reqmap ∗ HelpingResources.HelpRun reqmap)))
    (Htl :
      tl[stid]? =
        some ((itr_s, itr_tgt0),
          some (ThreadOwner phase (reqid, help_state.Pend N arg, (none, none)))))
    (Hreqmap : reqmap_rel tl reqmap)
    (Hkont :
      ∀ ret : Any.t.{g+1},
        help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
          (mn := mn) (msk := msk) jobs
          (⇓cris (k_s ret)) (⇓cris (k_t ret)) none) :
    let afterYield_s :
        Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
      ret0 <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (ret0 <- SB.sandbox (msk_pure («Σ» := «Σ»))
              (jobs arg) ;;
            ret0 <- match ret0 with
              | Sum.inl arg1 =>
                  Tau (ITree.iter (fun arg1 =>
                    Sch.yield_namespace
                      (E := crisE.{g+1} «Σ»)
                      («Σ» := «Σ») (α := α) (β := β) N ;;;
                    SB.sandbox (msk_pure («Σ» := «Σ»))
                      (jobs arg1)) arg1)
              | Sum.inr ret0 =>
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := SAny.t.{g}) ret0 ;;
            Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := SAny.t.{g}) ret0)) ;;
      k_s (Any.upcast (T := SAny.t.{g}) ret0)
    let afterYield_t :
        Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
      x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (HelpingOn.try_run (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) mn jobs reqid)) ;;
      k_t x
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
      (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
        ret_src.2 = ret_tgt.2) smj_top smj_top
      (interpThread
        (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
        stid
        ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
          (⇓cris (⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
              (Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                («Σ» := «Σ») (α := α) (β := β) N)) ;;; afterYield_s)))
        (yieldSrcState ths mtid st_ctx, rs1))
      (interpThread
        (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
        stid
        ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).set stid (⇓cris afterYield_t))
        (yieldTgtState ths mtid st_ctx, rt1)) := by
  intro afterYield_s afterYield_t
  have Hstid_src_map_length :
      stid < (tl.map (fun x :
        (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).length := by
    simpa [List.length_map] using Hstid_cur_length
  have Hstid_tgt_map_length :
      stid < (tl.map (fun x :
        (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).length := by
    simpa [List.length_map] using Hstid_cur_length
  have Hcontinue_tag_active :=
    helping_onoff_continue_tag_active
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx
      HCIH Hstid_cur_length Hlookup Hst_src
  have Hpending0 :
      PartialMap.get? reqmap reqid =
        some (help_state.Pend N arg) := by
    exact reqmap_rel_Some reqmap reqid tl stid
      (itr_s, itr_tgt0) phase (help_state.Pend N arg) (none, none)
      Htl Hreqmap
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
    | some ret2 =>
        trigger (E := agE.{g+1} «Σ»)
          (F := crisE.{g+1} «Σ») EventUnit.{g+1}
          (agE.Guarantee
            (HelpingResources.HelpDone reqid ret2)) ;;;
        Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
          (Any.upcast (T := SAny.t.{g}) ret2)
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
      rw [Hpending0] at Hclaim
      have Hvalues := Hclaim.1
      simp only [Option.some.injEq,
        help_state.Pend.injEq] at Hvalues
      rcases Hvalues with ⟨HN, Harg⟩
      subst N
      subst arg
      let N : Option Namespace := N2.down
      let arg : SAny.t.{g} := arg2.down
      simp only [List.set_set]
      let reqmap_ip : GMap Nat help_state.{g} :=
        PartialMap.insert reqmap reqid
          help_state.InProgress
      have Hres2 : HelpingResources.res_rel
          (hhelp := hhelp) reqmap_ip rt2 rs1 := by
        simpa [reqmap_ip] using Hclaim.2
      have Hrs2 : ✓ rs1 := Hres2.1
      have Hr2 : (Own rs1 : iProp «Σ») ⊢
          iprop(|==> (Own rt2 ∗
            HelpingResources.HelpAuth reqmap_ip ∗
            HelpingResources.HelpRun reqmap_ip)) := Hres2.2
      let afterInnerYield_t :
          Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
        x <- ⇓sb(msk_scp (HelpingOff.scopes mn)
          msk_true)
          (SModTr.trans (Γ := Γ) (α := α)
            (β := β) (∅ : specmap.{g+1} «Σ»)
            (ret2 <- SB.sandbox
                (msk_pure («Σ» := «Σ»)) (jobs arg) ;;
              ret2 <- ITree.on_left ret2 (fun arg1 =>
                Tau (ITree.iter (fun arg1 =>
                  Sch.yield_namespace
                    (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β)
                    N ;;;
                  SB.sandbox (msk_pure («Σ» := «Σ»))
                    (jobs arg1)) arg1)) ;;
              trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume
                  (HelpingResources.HelpDone reqid ret2)) ;;;
              Ret (E := crisE.{g+1} «Σ»)
                (R := Any.t.{g+1})
                (Any.upcast (T := SAny.t.{g}) ret2))) ;;
        k_t x
      refine gsim_Yield_tgt
        (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) (mn := mn) (msk := msk)
        (jobs := jobs) (r := Bot7) (g := rr)
        (iprop(HelpingResources.HelpAuth reqmap_ip ∗
          HelpingResources.HelpRun reqmap_ip) : iProp «Σ»)
        N
        (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2)
        smj_top smj_top stid stid
        ((tl.map (fun x :
            (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
            (⇓cris ((⇓sb(msk_scp
              (HelpingOff.scopes mn) msk_true)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (Sch.yield_namespace
                  (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β)
                  N))) ;;; afterYield_s)))
        ((tl.map (fun x :
            (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
            (⇓cris (k_pend ())))
        (HelpingOff.scopes mn)
        afterYield_s afterInnerYield_t
        ctx st_ctx rs_t rs_s ths mtid mtid rt2 rs1
        WFS WF Hst_src Hst_tgt Hrs2 Hr2 ?_ ?_ ?_ ?_
      · simp [List.getElem?_set_self
          Hstid_src_map_length]
      · simp [List.getElem?_set_self
          Hstid_tgt_map_length, k_pend, afterPend,
          afterInnerYield_t, N, arg, SRed.bind, SBRed.bind,
          itreeS.bind_bind]
        rw [itreeS.unfold_iter]
        simp [SRed.bind, SRed.ret, SBRed.bind,
          SBRed.ret, itreeS.bind_bind,
          itreeS.bind_ret_l]
      · rw [List.set_set, List.set_set]
        refine gsim_yield_namespace_src_none
          (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) (r := Bot7) (gp := rr) N
          (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
            ret_src.2 = ret_tgt.2)
          smj_top smj_top
          (yieldSrcState ths mtid st_ctx)
          (prog_s (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn msk jobs ctx rs_s)
          stid
          ((tl.map (fun x :
              (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
              (⇓cris ((⇓sb(msk_scp
                (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β) (∅ : specmap.{g+1} «Σ»)
                  (Sch.yield_namespace
                    (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β)
                    N))) ;;; afterYield_s)))
          (HelpingOff.scopes mn) afterYield_s rs1
          (interpThread
            (prog_t (Γ := Γ) (α := α) (β := β)
              (τ := τ) mn msk jobs ctx rs_t)
            stid
            ((tl.map (fun x :
                (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
                (⇓cris afterInnerYield_t))
            (yieldTgtState ths mtid st_ctx, rt2))
          (by simp [List.getElem?_set_self
            Hstid_src_map_length]) ?_
        rw [List.set_set]
        let jobK_s_direct
            (ret : SAny.t.{g} ⊕ SAny.t.{g}) :
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          ret' <- ⇓sb(msk_scp
            (HelpingOff.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (ret' <- match ret with
                | Sum.inl arg1 =>
                    Tau (ITree.iter (fun arg1 =>
                      Sch.yield_namespace
                        (E := crisE.{g+1} «Σ»)
                        («Σ» := «Σ») (α := α) (β := β)
                        N ;;;
                      SB.sandbox
                        (msk_pure («Σ» := «Σ»))
                        (jobs arg1)) arg1)
                | Sum.inr ret' =>
                    Ret (E := crisE.{g+1} «Σ»)
                      (R := SAny.t.{g}) ret' ;;
              Sch.yield_namespace
                (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) N ;;;
              Ret (E := crisE.{g+1} «Σ»)
                (R := SAny.t.{g}) ret')) ;;
          k_s (Any.upcast (T := SAny.t.{g}) ret')
        let jobK_t_direct
            (ret : SAny.t.{g} ⊕ SAny.t.{g}) :
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          x <- ⇓sb(msk_scp
            (HelpingOff.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β) (∅ : specmap.{g+1} «Σ»)
              (ret' <- ITree.on_left ret (fun arg1 =>
                Tau (ITree.iter (fun arg1 =>
                  Sch.yield_namespace
                    (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β)
                    N ;;;
                  SB.sandbox (msk_pure («Σ» := «Σ»))
                    (jobs arg1)) arg1)) ;;
              trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume
                  (HelpingResources.HelpDone reqid ret')) ;;;
              Ret (E := crisE.{g+1} «Σ»)
                (R := Any.t.{g+1})
                (Any.upcast (T := SAny.t.{g}) ret'))) ;;
          k_t x
        have Hsrc_job_direct :
            afterYield_s =
              (x <- ⇓sb(msk_scp
                (HelpingOn.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β) (∅ : specmap.{g+1} «Σ»)
                  (SB.sandbox (msk_pure («Σ» := «Σ»))
                    (jobs arg))) ;;
              jobK_s_direct x) := by
          simp [afterYield_s, jobK_s_direct, N, arg,
            HelpingOn.scopes, HelpingOff.scopes,
            SRed.bind, SRed.ret, SBRed.bind,
            SBRed.ret, Red.bind, itreeS.bind_bind,
            itreeS.bind_ret_l, ITree.on_left]
        have Htgt_job_direct :
            afterInnerYield_t =
              (x <- ⇓sb(msk_scp
                (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β) (∅ : specmap.{g+1} «Σ»)
                  (SB.sandbox (msk_pure («Σ» := «Σ»))
                    (jobs arg))) ;;
              jobK_t_direct x) := by
          simp [afterInnerYield_t, jobK_t_direct, N, arg,
            HelpingOn.scopes, HelpingOff.scopes,
            SRed.bind, SRed.ret, SBRed.bind,
            SBRed.ret, Red.bind, itreeS.bind_bind,
            itreeS.bind_ret_l, ITree.on_left]
        rw [Hsrc_job_direct, Htgt_job_direct]
        refine GSimAux.gsim_flag (p_s1 := smj_bot)
          (p_t1 := smj_bot) (p_s := smj_top)
          (p_t := smj_top)
          (smj_le_bot smj_top)
          (smj_le_bot smj_top) ?_
        refine gsim_jobs_both_view
          (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) (r := Bot7) (g := rr)
          (iprop(HelpingResources.HelpAuth reqmap_ip ∗
            HelpingResources.HelpRun reqmap_ip) : iProp «Σ»)
          (job := jobs arg)
          (RR := fun ret_src ret_tgt :
            threadRet.{g+1} «Σ» =>
            ret_src.2 = ret_tgt.2)
          (st_s := yieldSrcState ths mtid st_ctx)
          (st_t := yieldTgtState ths mtid st_ctx)
          (prog_s := prog_s (Γ := Γ) (α := α)
            (β := β) (τ := τ) mn msk jobs ctx rs_s)
          (prog_t := prog_t (Γ := Γ) (α := α)
            (β := β) (τ := τ) mn msk jobs ctx rs_t)
          (tid_s := stid) (tid_t := stid)
          (tp_s := tl.map (fun x :
              (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»)))
          (tp_t := tl.map (fun x :
              (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»)))
          (sp := (∅ : specmap.{g+1} «Σ»))
          (k_s := jobK_s_direct)
          (k_t := jobK_t_direct)
          (res_t := rt2) (res_s := rs1) (mn := mn)
          Hstid_src_map_length Hstid_tgt_map_length
          Hrs2 Hr2 ?_
        intro rt3 rs3 ret Hrs3 Hr3
        let progS : lmodProg.{g+1} «Σ» :=
          prog_s (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn msk jobs ctx rs_s
        let progT : lmodProg.{g+1} «Σ» :=
          prog_t (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn msk jobs ctx rs_t
        let tpS : List (lmodThread.{g+1} «Σ») :=
          tl.map (fun x :
              (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))
        let tpT : List (lmodThread.{g+1} «Σ») :=
          tl.map (fun x :
              (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»))
        have Hfinish : ∀ (rt1 rs1 : GRAUR «Σ»)
            (ret1 : SAny.t.{g}), ✓ rs1 →
            ((Own rs1 : iProp «Σ») ⊢
              iprop(|==> (Own rt1 ∗
                HelpingResources.HelpAuth reqmap_ip ∗
                HelpingResources.HelpRun reqmap_ip))) →
            gpaco7 (@_gsim.{g+1,g+2,g+2})
              (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
              (threadRet.{g+1} «Σ»)
              (threadRet.{g+1} «Σ»)
              (fun ret_src ret_tgt :
                threadRet.{g+1} «Σ» =>
                ret_src.2 = ret_tgt.2)
              smj_bot smj_bot
              (interpThread progS stid
                (tpS.set stid (⇓cris
                  (jobK_s_direct (Sum.inr ret1))))
                (yieldSrcState ths mtid st_ctx, rs1))
              (interpThread progT stid
                (tpT.set stid (⇓cris
                  (jobK_t_direct (Sum.inr ret1))))
                (yieldTgtState ths mtid st_ctx, rt1)) := by
          intro rt1 rs1 ret1 Hrs1 Hr1
          let cont_s_done :
              Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
            k_s (Any.upcast (T := SAny.t.{g}) ret1)
          refine gsim_yield_namespace_src_none
            (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) (r := Bot7) (gp := rr) N
            (fun ret_src ret_tgt :
              threadRet.{g+1} «Σ» =>
              ret_src.2 = ret_tgt.2)
            smj_bot smj_bot
            (yieldSrcState ths mtid st_ctx)
            progS stid
            (tpS.set stid (⇓cris
              (jobK_s_direct (Sum.inr ret1))))
            (HelpingOff.scopes mn) cont_s_done rs1
            (interpThread progT stid
              (tpT.set stid (⇓cris
                (jobK_t_direct (Sum.inr ret1))))
              (yieldTgtState ths mtid st_ctx, rt1))
            (by
              simp [List.getElem?_set_self
                Hstid_src_map_length, tpS,
                jobK_s_direct, cont_s_done,
                SRed.bind, SRed.ret, SBRed.bind,
                SBRed.ret, itreeS.bind_bind,
                itreeS.bind_ret_l]) ?_
          rw [List.set_set]
          have Hip : PartialMap.get? reqmap_ip reqid =
              some help_state.InProgress := by
            dsimp [reqmap_ip]
            exact Iris.Std.lookup_insert
          rcases HelpingResources.res_rel_publish
              reqmap_ip rt1 rs1 reqid ret1 Hip
              ⟨Hrs1, Hr1⟩ with
            ⟨rt4, Hrt4, Hupd4, Hres4⟩
          let k_done (_ : Unit) :
              Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
            k_t (Any.upcast (T := SAny.t.{g}) ret1)
          refine gsim_Assume_tgt
            (P := HelpingResources.HelpDone reqid ret1)
            (k := k_done)
            (Hi := by
              simp only [List.getElem?_set_self
                Hstid_tgt_map_length, Option.some.injEq,
                tpT, jobK_t_direct, k_done,
                ITree.on_left, itreeS.trigger,
                ITree.trigger, SRed.ret, SBRed.ret,
                itreeS.bind_ret_l]
              rw [SRed.bind]
              rw [SBRed.bind]
              rw [SRed.vis_agE]
              rw [SBRed.vis]
              simp only [subevent_ag_cris_eq, msk_scp,
                msk_true, SB.msk_default, Bool.true_or,
                Bool.cond_true, crisAssume, SRed.ret, SBRed.ret,
                itreeS.bind_bind,
                itreeS.bind_ret_l]
              rfl) ?_
          refine ⟨rt4, Hrt4, Hupd4, ?_⟩
          rw [List.set_set]
          let new_s :
              Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                Any.t.{g+1} :=
            ⇓cris (k_s
              (Any.upcast (T := SAny.t.{g}) ret1))
          let new_t :
              Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                Any.t.{g+1} :=
            ⇓cris (k_t
              (Any.upcast (T := SAny.t.{g}) ret1))
          have Hrel_new :
              help_rel (Γ := Γ) (α := α) (β := β)
                (τ := τ) (mn := mn) (msk := msk)
                jobs new_s new_t none := by
            simpa [new_s, new_t] using
              Hkont (Any.upcast
                (T := SAny.t.{g}) ret1)
          let reqmap_done : GMap Nat help_state.{g} :=
            PartialMap.insert reqmap reqid
              (help_state.Done ret1)
          let reqmap_done_ip : GMap Nat help_state.{g} :=
            PartialMap.insert reqmap_ip reqid
              (help_state.Done ret1)
          have Hreqmap_done :
              reqmap_rel
                (tl.set stid ((new_s, new_t), none))
                reqmap_done := by
            exact reqmap_rel_done_2 tl stid reqid
              (help_state.Pend N arg)
              (itr_s, itr_tgt0) (new_s, new_t)
              reqmap ret1 phase Htl Hreqmap
          have Hreqmap_new :
              reqmap_rel
                (tl.set stid ((new_s, new_t), none))
                reqmap_done_ip := by
            refine reqmap_rel_of_map_equiv
              (tl.set stid ((new_s, new_t), none))
              reqmap_done reqmap_done_ip ?_
              Hreqmap_done
            dsimp [reqmap_done_ip, reqmap_done,
              reqmap_ip]
            exact Iris.Std.insert_insert
          simpa [progS, progT, tpS, tpT, new_s,
            new_t, k_done] using
            Hcontinue_tag_active rt4 rs1
              reqmap_done_ip Hres4 Hst_tgt
              new_s new_t none Hrel_new Hreqmap_new
              mtid stid trivial
        cases ret with
        | inl arg1 =>
            let jobLoop_s (arg1 : SAny.t.{g}) :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              ret1 <- ⇓sb(msk_scp
                (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β) (∅ : specmap.{g+1} «Σ»)
                  (ITree.iter (fun arg1 =>
                    Sch.yield_namespace
                      (E := crisE.{g+1} «Σ»)
                      («Σ» := «Σ») (α := α) (β := β)
                      N ;;;
                    SB.sandbox (msk_pure («Σ» := «Σ»))
                      (jobs arg1)) arg1)) ;;
              (⇓sb(msk_scp (HelpingOff.scopes mn)
                msk_true)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β) (∅ : specmap.{g+1} «Σ»)
                  (Sch.yield_namespace
                    (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β)
                    N))) ;;;
              k_s (Any.upcast (T := SAny.t.{g}) ret1)
            let jobLoop_t (arg1 : SAny.t.{g}) :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              x <- ⇓sb(msk_scp
                (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β) (∅ : specmap.{g+1} «Σ»)
                  (ret1 <- ITree.iter (fun arg1 =>
                    Sch.yield_namespace
                      (E := crisE.{g+1} «Σ»)
                      («Σ» := «Σ») (α := α) (β := β)
                      N ;;;
                    SB.sandbox (msk_pure («Σ» := «Σ»))
                      (jobs arg1)) arg1 ;;
                  trigger (E := agE.{g+1} «Σ»)
                    (F := crisE.{g+1} «Σ»)
                    EventUnit.{g+1}
                    (agE.Assume
                      (HelpingResources.HelpDone
                        reqid ret1)) ;;;
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := Any.t.{g+1})
                    (Any.upcast (T := SAny.t.{g}) ret1))) ;;
              k_t x
            let jobLoopRel : GSimRel.{g+1,g+2,g+2} :=
              fun R_src R_tgt RR' ps' pt' itr_src'
                  itr_tgt' =>
                ∃ hRsrc : R_src =
                    threadRet.{g+1} «Σ»,
                ∃ hRtgt : R_tgt =
                    threadRet.{g+1} «Σ»,
                HEq RR'
                  (fun ret_src ret_tgt :
                    threadRet.{g+1} «Σ» =>
                    ret_src.2 = ret_tgt.2) ∧
                ∃ (rt1 rs1 : GRAUR «Σ»)
                  (arg1 : SAny.t.{g}),
                  ps' = smj_bot ∧ pt' = smj_bot ∧
                  HEq itr_src'
                    (interpThread progS stid
                      (tpS.set stid
                        (⇓cris (jobLoop_s arg1)))
                      (yieldSrcState ths mtid st_ctx,
                        rs1)) ∧
                  HEq itr_tgt'
                    (interpThread progT stid
                      (tpT.set stid
                        (⇓cris (jobLoop_t arg1)))
                      (yieldTgtState ths mtid st_ctx,
                        rt1)) ∧
                  ✓ rs1 ∧
                  ((Own rs1 : iProp «Σ») ⊢
                    iprop(|==> (Own rt1 ∗
                      HelpingResources.HelpAuth reqmap_ip ∗
                      HelpingResources.HelpRun reqmap_ip)))
            refine gsim_tau_src (k := jobLoop_s arg1)
              (Hi := by
                simp [List.getElem?_set_self
                  Hstid_src_map_length, tpS,
                  jobLoop_s, jobK_s_direct, SRed.bind,
                  SRed.tau, SRed.ret, SBRed.bind,
                  SBRed.tau, SBRed.ret,
                  itreeS.bind_tau, itreeS.bind_bind,
                  itreeS.bind_ret_l, ITree.on_left]) ?_
            refine gsim_tau_tgt (k := jobLoop_t arg1)
              (Hi := by
                simp [List.getElem?_set_self
                  Hstid_tgt_map_length, tpT,
                  jobLoop_t, jobK_t_direct, SRed.bind,
                  SRed.tau, SRed.ret, SBRed.bind,
                  SBRed.tau, SBRed.ret,
                  itreeS.bind_tau, itreeS.bind_bind,
                  itreeS.bind_ret_l, ITree.on_left]) ?_
            rw [List.set_set, List.set_set]
            refine GSimAux.gsim_flag
              (p_s1 := smj_bot) (p_t1 := smj_bot)
              (p_s := smj_top) (p_t := smj_top)
              (smj_le_bot smj_top)
              (smj_le_bot smj_top) ?_
            gcofix CIH2 using
              (Paco.gpaco7_cofix (gf_mon := gsim_mon)) with rr2
            case l =>
              exact jobLoopRel
            case a =>
              refine ⟨rfl, rfl, HEq.rfl, rt3, rs3,
                arg1, rfl, rfl, HEq.rfl, HEq.rfl,
                Hrs3, Hr3⟩
            case obg =>
              rename_i LEg
              intro R_src R_tgt RR' ps' pt' itr_src'
                itr_tgt' Hrel_loop
              rcases Hrel_loop with
                ⟨hRsrc, hRtgt, hRR, rt1, rs1, arg1,
                  hps, hpt, hsrc, htgt, Hrs1, Hr1⟩
              cases hRsrc
              cases hRtgt
              cases hRR
              cases hps
              cases hpt
              cases hsrc
              cases htgt
              let loopAfterYield_s :
                  Citree.{g+1} (crisE.{g+1} «Σ»)
                    Any.t.{g+1} :=
                ret1 <- ⇓sb(msk_scp
                  (HelpingOff.scopes mn) msk_true)
                  (SModTr.trans (Γ := Γ) (α := α)
                    (β := β) (∅ : specmap.{g+1} «Σ»)
                    (SB.sandbox
                      (msk_pure («Σ» := «Σ»))
                      (jobs arg1))) ;;
                jobK_s_direct ret1
              let loopAfterYield_t :
                  Citree.{g+1} (crisE.{g+1} «Σ»)
                    Any.t.{g+1} :=
                ret1 <- ⇓sb(msk_scp
                  (HelpingOff.scopes mn) msk_true)
                  (SModTr.trans (Γ := Γ) (α := α)
                    (β := β) (∅ : specmap.{g+1} «Σ»)
                    (SB.sandbox
                      (msk_pure («Σ» := «Σ»))
                      (jobs arg1))) ;;
                jobK_t_direct ret1
              refine gsim_Yield_tgt
                (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) (mn := mn)
                (msk := msk) (jobs := jobs)
                (r := Bot7) (g := rr2)
                (iprop(HelpingResources.HelpAuth reqmap_ip ∗
                  HelpingResources.HelpRun reqmap_ip) :
                  iProp «Σ»)
                N
                (fun ret_src ret_tgt :
                  threadRet.{g+1} «Σ» =>
                  ret_src.2 = ret_tgt.2)
                smj_bot smj_bot stid stid
                (tpS.set stid (⇓cris (jobLoop_s arg1)))
                (tpT.set stid (⇓cris (jobLoop_t arg1)))
                (HelpingOff.scopes mn)
                loopAfterYield_s loopAfterYield_t
                ctx st_ctx rs_t rs_s ths mtid mtid
                rt1 rs1 WFS WF Hst_src Hst_tgt
                Hrs1 Hr1 ?_ ?_ ?_ ?_
              · rw [List.getElem?_set_self
                  Hstid_src_map_length]
                simp only [Option.some.injEq]
                change ⇓cris (jobLoop_s arg1) =
                  ⇓cris ((⇓sb(msk_scp
                    (HelpingOff.scopes mn) msk_true)
                    (SModTr.trans (Γ := Γ) (α := α)
                      (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (Sch.yield_namespace
                        (E := crisE.{g+1} «Σ»)
                        («Σ» := «Σ») (α := α)
                        (β := β) N))) ;;;
                    loopAfterYield_s)
                dsimp [jobLoop_s, loopAfterYield_s]
                rw [itreeS.unfold_iter]
                simp [SRed.bind, SRed.ret, SBRed.bind,
                  SBRed.ret, Red.bind,
                  itreeS.bind_bind,
                  itreeS.bind_ret_l, ITree.on_left,
                  match_sum_eq_on_left, Bind.bind,
                  jobK_s_direct]
                convert rfl
                rename_i lr
                cases lr <;> rfl
              · rw [List.getElem?_set_self
                  Hstid_tgt_map_length]
                dsimp [jobLoop_t, loopAfterYield_t,
                  jobK_t_direct]
                rw [itreeS.unfold_iter]
                simp [SRed.bind, SRed.ret, SBRed.bind,
                  SBRed.ret, itreeS.bind_bind,
                  itreeS.bind_ret_l, ITree.on_left]
              · rw [List.set_set, List.set_set]
                refine gsim_yield_namespace_src_none
                  (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β) (τ := τ)
                  (r := Bot7) (gp := rr2) N
                  (fun ret_src ret_tgt :
                    threadRet.{g+1} «Σ» =>
                    ret_src.2 = ret_tgt.2)
                  smj_top smj_top
                  (yieldSrcState ths mtid st_ctx)
                  progS stid
                  (tpS.set stid
                    (⇓cris ((⇓sb(msk_scp
                      (HelpingOff.scopes mn) msk_true)
                      (SModTr.trans (Γ := Γ) (α := α)
                        (β := β)
                        (∅ : specmap.{g+1} «Σ»)
                        (Sch.yield_namespace
                          (E := crisE.{g+1} «Σ»)
                          («Σ» := «Σ») (α := α)
                          (β := β) N))) ;;;
                      loopAfterYield_s)))
                  (HelpingOff.scopes mn)
                  loopAfterYield_s rs1
                  (interpThread progT stid
                    (tpT.set stid
                      (⇓cris loopAfterYield_t))
                    (yieldTgtState ths mtid st_ctx,
                      rt1))
                  (by
                    rw [List.getElem?_set_self
                      Hstid_src_map_length]) ?_
                rw [List.set_set]
                have Hsrc_loop_job :
                    loopAfterYield_s =
                      (ret1 <- ⇓sb(msk_scp
                        (HelpingOn.scopes mn) msk_true)
                        (SModTr.trans (Γ := Γ)
                          (α := α) (β := β)
                          (∅ : specmap.{g+1} «Σ»)
                          (SB.sandbox
                            (msk_pure («Σ» := «Σ»))
                            (jobs arg1))) ;;
                      jobK_s_direct ret1) := by
                  simp [loopAfterYield_s,
                    jobK_s_direct, HelpingOn.scopes,
                    HelpingOff.scopes, SRed.bind,
                    SRed.ret, SBRed.bind, SBRed.ret,
                    Red.bind, itreeS.bind_bind,
                    itreeS.bind_ret_l, ITree.on_left]
                have Htgt_loop_job :
                    loopAfterYield_t =
                      (ret1 <- ⇓sb(msk_scp
                        (HelpingOff.scopes mn) msk_true)
                        (SModTr.trans (Γ := Γ)
                          (α := α) (β := β)
                          (∅ : specmap.{g+1} «Σ»)
                          (SB.sandbox
                            (msk_pure («Σ» := «Σ»))
                            (jobs arg1))) ;;
                      jobK_t_direct ret1) := by
                  simp [loopAfterYield_t,
                    jobK_t_direct, HelpingOn.scopes,
                    HelpingOff.scopes, SRed.bind,
                    SRed.ret, SBRed.bind, SBRed.ret,
                    Red.bind, itreeS.bind_bind,
                    itreeS.bind_ret_l, ITree.on_left]
                rw [Hsrc_loop_job, Htgt_loop_job]
                refine GSimAux.gsim_flag
                  (p_s1 := smj_bot) (p_t1 := smj_bot)
                  (p_s := smj_top) (p_t := smj_top)
                  (smj_le_bot smj_top)
                  (smj_le_bot smj_top) ?_
                refine gsim_jobs_both_view
                  (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β) (τ := τ)
                  (r := Bot7) (g := rr2)
                  (iprop(HelpingResources.HelpAuth
                      reqmap_ip ∗
                    HelpingResources.HelpRun reqmap_ip) :
                    iProp «Σ»)
                  (job := jobs arg1)
                  (RR := fun ret_src ret_tgt :
                    threadRet.{g+1} «Σ» =>
                    ret_src.2 = ret_tgt.2)
                  (st_s := yieldSrcState ths mtid st_ctx)
                  (st_t := yieldTgtState ths mtid st_ctx)
                  (prog_s := progS) (prog_t := progT)
                  (tid_s := stid) (tid_t := stid)
                  (tp_s := tpS) (tp_t := tpT)
                  (sp := (∅ : specmap.{g+1} «Σ»))
                  (k_s := jobK_s_direct)
                  (k_t := jobK_t_direct)
                  (res_t := rt1) (res_s := rs1)
                  (mn := mn) Hstid_src_map_length
                  Hstid_tgt_map_length Hrs1 Hr1 ?_
                intro rt4 rs4 ret4 Hrs4 Hr4
                cases ret4 with
                | inl arg4 =>
                    refine gsim_tau_src
                      (k := jobLoop_s arg4)
                      (Hi := by
                        simp [List.getElem?_set_self
                          Hstid_src_map_length, tpS,
                          jobLoop_s, jobK_s_direct,
                          SRed.bind, SRed.tau, SRed.ret,
                          SBRed.bind, SBRed.tau,
                          SBRed.ret, itreeS.bind_tau,
                          itreeS.bind_bind,
                          itreeS.bind_ret_l,
                          ITree.on_left]) ?_
                    refine gsim_tau_tgt
                      (k := jobLoop_t arg4)
                      (Hi := by
                        simp [List.getElem?_set_self
                          Hstid_tgt_map_length, tpT,
                          jobLoop_t, jobK_t_direct,
                          SRed.bind, SRed.tau, SRed.ret,
                          SBRed.bind, SBRed.tau,
                          SBRed.ret, itreeS.bind_tau,
                          itreeS.bind_bind,
                          itreeS.bind_ret_l,
                          ITree.on_left]) ?_
                    rw [List.set_set, List.set_set]
                    apply Paco.gpaco7_step
                      (gf_mon := gsim_mon)
                    apply _gsim.gsim_progress
                      (ps0 := smj_bot) (pt0 := smj_bot)
                    · gbase
                      apply CIH2
                      refine ⟨rfl, rfl, HEq.rfl,
                        rt4, rs4, arg4, rfl, rfl,
                        HEq.rfl, HEq.rfl, Hrs4, Hr4⟩
                    · rfl
                    · rfl
                | inr ret4 =>
                    exact Paco.gpaco7_mon
                      (Hfinish rt4 rs4 ret4 Hrs4 Hr4)
                      (by
                        intro R0 R1 RR0 ps0 pt0 isrc
                          itgt h
                        exact h)
                      LEg
              · intro Hmtid
                constructor
                · exact Hmtid
                · intro mtid_t1 stid_t1 Hmtid_t1
                  refine ⟨mtid_t1, stid_t1,
                    Hmtid_t1, ?_⟩
                  intro rt4 rs4 Hrs4 Hr4
                  rw [List.set_set, List.set_set]
                  let new_s :
                      Citree.{g+1}
                        (lmodE.{g+1} (GRAUR «Σ»))
                        Any.t.{g+1} :=
                    ⇓cris (Tau ((⇓sb(msk_scp
                      (HelpingOff.scopes mn) msk_true)
                      (option_Assume (Γ := Γ)
                        («Σ» := «Σ») (α := α) (β := β)
                        N ;;;
                        SModTr.trans (Γ := Γ) (α := α)
                          (β := β)
                          (∅ : specmap.{g+1} «Σ»)
                          (Sch.yield_namespace
                            (E := crisE.{g+1} «Σ»)
                            («Σ» := «Σ») (α := α)
                            (β := β) N))) ;;;
                      loopAfterYield_s))
                  let new_t :
                      Citree.{g+1}
                        (lmodE.{g+1} (GRAUR «Σ»))
                        Any.t.{g+1} :=
                    ⇓cris (Tau ((⇓sb(msk_scp
                      (HelpingOff.scopes mn) msk_true)
                      (option_Assume (Γ := Γ)
                        («Σ» := «Σ») (α := α) (β := β)
                        N ;;;
                        SModTr.trans (Γ := Γ) (α := α)
                          (β := β)
                          (∅ : specmap.{g+1} «Σ»)
                          (Sch.yield_namespace
                            (E := crisE.{g+1} «Σ»)
                            («Σ» := «Σ») (α := α)
                            (β := β) N))) ;;;
                      loopAfterYield_t))
                  have Hrel_new :
                      help_rel (Γ := Γ) (α := α)
                        (β := β) (τ := τ) (mn := mn)
                        (msk := msk) jobs new_s new_t
                        (some (ThreadOwner OwnerActive (reqid,
                          help_state.InProgress,
                          (none, none)))) := by
                    refine help_rel.help_rel_job_loop
                      (Γ := Γ) (α := α) (β := β)
                      (τ := τ) (mn := mn) (msk := msk)
                      (jobs := jobs) (arg := arg1)
                      (N := N) (rid := reqid)
                      (itr_s := new_s) (itr_t := new_t)
                      (ktr_s := k_s) (ktr_t := k_t)
                      ?_ ?_ Hkont
                    · simp [new_s, loopAfterYield_s,
                        jobK_s_direct,
                        helpee_inprogress_s,
                        SRed.bind, SRed.ret,
                        SBRed.bind, SBRed.ret,
                        itreeS.bind_bind,
                        itreeS.bind_ret_l,
                        ITree.on_left]
                      rfl
                    · simp [new_t, loopAfterYield_t,
                        jobK_t_direct,
                        helpee_inprogress_t,
                        SRed.bind, SRed.ret,
                        SBRed.bind, SBRed.ret,
                        itreeS.bind_bind,
                        itreeS.bind_ret_l,
                        ITree.on_left]
                      congr
                      funext _
                      congr
                      funext _
                      congr
                      funext _
                      congr
                      rename_i _ _ ret1
                      cases ret1 <;> rfl
                  have Hreqmap_new :
                      reqmap_rel
                        (tl.set stid ((new_s, new_t),
                          some (ThreadOwner OwnerActive (reqid,
                            help_state.InProgress,
                            (none, none)))))
                        reqmap_ip := by
                    exact reqmap_rel_pend tl reqmap stid
                      (itr_s, itr_tgt0) (new_s, new_t)
                      reqid help_state.InProgress N arg none phase OwnerActive
                      Htl Hreqmap
                  exact Paco.gpaco7_mon
                    (Hcontinue_tag_active rt4 rs4
                      reqmap_ip ⟨Hrs4, Hr4⟩ Hst_tgt
                      new_s new_t
                      (some (ThreadOwner OwnerActive (reqid,
                        help_state.InProgress, (none, none))))
                      Hrel_new Hreqmap_new
                      mtid_t1 stid_t1 trivial)
                    (by
                      intro R0 R1 RR0 ps0 pt0 isrc
                        itgt h
                      exact h)
                    LEg
        | inr ret1 => exact Hfinish rt3 rs3 ret1 Hrs3 Hr3
      · intro Hmtid
        constructor
        · exact Hmtid
        · intro mtid_t1 stid_t1 Hmtid_t1
          refine ⟨mtid_t1, stid_t1, Hmtid_t1, ?_⟩
          intro rt4 rs4 Hrs4 Hr4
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
                    N))) ;;; afterInnerYield_t))
          have Hrel_new :
              help_rel (Γ := Γ) (α := α) (β := β)
                (τ := τ) (mn := mn) (msk := msk)
                jobs new_s new_t
                (some (ThreadOwner OwnerActive (reqid,
                  help_state.InProgress, (none, none)))) := by
            refine help_rel.help_rel_job_loop
              (Γ := Γ) (α := α) (β := β) (τ := τ)
              (mn := mn) (msk := msk) (jobs := jobs)
              (arg := arg) (N := N) (rid := reqid)
              (itr_s := new_s) (itr_t := new_t)
              (ktr_s := k_s) (ktr_t := k_t) ?_ ?_
              Hkont
            · simp [new_s, afterYield_s,
                helpee_inprogress_s, SRed.bind,
                SBRed.bind, itreeS.bind_bind,
                itreeS.bind_ret_l]
              rfl
            · simp [new_t, afterInnerYield_t,
                helpee_inprogress_t, SRed.bind,
                SRed.ret, SBRed.bind, SBRed.ret,
                itreeS.bind_bind,
                itreeS.bind_ret_l, ITree.on_left]
              congr
              funext _
              congr
              funext _
              congr
              funext _
              congr
              rename_i _ _ ret1
              cases ret1 <;> rfl
          have Hreqmap_new :
              reqmap_rel
                (tl.set stid ((new_s, new_t),
                  some (ThreadOwner OwnerActive (reqid,
                    help_state.InProgress, (none, none)))))
                reqmap_ip := by
            exact reqmap_rel_pend tl reqmap stid
              (itr_s, itr_tgt0) (new_s, new_t)
              reqid help_state.InProgress N arg none phase OwnerActive
              Htl Hreqmap
          exact Hcontinue_tag_active rt4 rs4
            reqmap_ip ⟨Hrs4, Hr4⟩ Hst_tgt
            new_s new_t
            (some (ThreadOwner OwnerActive (reqid,
              help_state.InProgress, (none, none))))
            Hrel_new Hreqmap_new mtid_t1
            stid_t1 trivial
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
            itreeS.bind_bind, itreeS.bind_ret_l]) ?_
      intro rt2 Hupd
      have Hobserve := HelpingResources.res_rel_observe
        reqmap rt1 rs1 reqid ret0 rt2
        ⟨Hrs1, Hr1⟩ Hupd.2
      rw [Hpending0] at Hobserve
      cases Hobserve.1

theorem helping_onoff_case_pending_client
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
    (N : Option Namespace) (reqid : Nat) (arg : SAny.t.{g})
    (k_s k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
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
          thread_role_wf stid ths i old_tag)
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
          some (ThreadOwner OwnerActive (reqid, help_state.Pend N arg, (none, none)))))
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
        mn jobs N arg k_s)
    (Htgt_eq :
      itr_tgt0 = helpee_pend_t (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn jobs N reqid arg k_t)
    (Hkont :
      ∀ ret : Any.t.{g+1},
        help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
          (mn := mn) (msk := msk) jobs
          (⇓cris (k_s ret)) (⇓cris (k_t ret)) none) :
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
      (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
        ret_src.2 = ret_tgt.2) ps pt
      (interpThread
        (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ)
          mn msk jobs ctx rs_s)
        stid
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»)))
        (yieldSrcState ths mtid st_ctx, rs))
      (interpThread
        (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ)
          mn msk jobs ctx rs_t)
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
  rw [Hsrc_eq] at Htid_src
  rw [Htgt_eq] at Htid_tgt
  refine gsim_tau_src (Hi := by
    simpa [helpee_inprogress_s] using Htid_src) ?_
  refine gsim_tau_tgt (Hi := by
    simpa [helpee_pend_t] using Htid_tgt) ?_
  let afterAssume_s : Unit →
      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    fun _ =>
      ret0 <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            ret0 <- SB.sandbox (msk_pure («Σ» := «Σ»))
              (jobs arg) ;;
            ret0 <- match ret0 with
              | Sum.inl arg1 =>
                  Tau (ITree.iter (fun arg1 =>
                    Sch.yield_namespace
                      (E := crisE.{g+1} «Σ»)
                      («Σ» := «Σ») (α := α) (β := β) N ;;;
                    SB.sandbox (msk_pure («Σ» := «Σ»))
                      (jobs arg1)) arg1)
              | Sum.inr ret0 =>
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := SAny.t.{g}) ret0 ;;
            Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := SAny.t.{g}) ret0)) ;;
      k_s (Any.upcast (T := SAny.t.{g}) ret0)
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
  let current_s :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
    ⇓cris (ret0 <- ⇓sb(msk_scp
        (HelpingOff.scopes mn) msk_true)
      (option_Assume (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) N ;;;
        SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            ret0 <- SB.sandbox (msk_pure («Σ» := «Σ»))
              (jobs arg) ;;
            ret0 <- match ret0 with
              | Sum.inl arg1 =>
                  Tau (ITree.iter (fun arg1 =>
                    Sch.yield_namespace
                      (E := crisE.{g+1} «Σ»)
                      («Σ» := «Σ») (α := α) (β := β) N ;;;
                    SB.sandbox (msk_pure («Σ» := «Σ»))
                      (jobs arg1)) arg1)
              | Sum.inr ret0 =>
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := SAny.t.{g}) ret0 ;;
            Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := SAny.t.{g}) ret0)) ;;
      k_s (Any.upcast (T := SAny.t.{g}) ret0))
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
              (α := α) (β := β) mn jobs reqid) ;;
        Ret (E := crisE.{g+1} «Σ»)
          (R := Any.t.{g+1}) x) ;;
      k_t x)
  have Hstid_src_map_length :
      stid < (tl.map (fun x :
        (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).length := by
    simpa [List.length_map] using Hstid_cur_length
  have Hstid_tgt_map_length :
      stid < (tl.map (fun x :
        (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).length := by
    simpa [List.length_map] using Hstid_cur_length
  have Hin_s :
      ((tl.map (fun x :
          (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»))).set stid current_s)[stid]? =
        some (⇓cris (x <- ⇓sb(msk_scp
          (HelpingOff.scopes mn) msk_true)
          (option_Assume (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) N) ;;
          afterAssume_s x)) := by
    simp [List.getElem?_set_self Hstid_src_map_length,
      current_s, afterAssume_s, SBRed.bind, SRed.bind,
      itreeS.bind_bind]
  have Hin_t :
      ((tl.map (fun x :
          (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»))).set stid current_t)[stid]? =
        some (⇓cris (x <- ⇓sb(msk_scp
          (HelpingOff.scopes mn) msk_true)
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
          (((tl.map (fun x :
              (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
              current_s).set stid (⇓cris (afterAssume_s ())))
          (yieldSrcState ths mtid st_ctx, rs1))
        (interpThread
          (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ)
            mn msk jobs ctx rs_t) stid
          (((tl.map (fun x :
              (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
              current_t).set stid (⇓cris (afterAssume_t ())))
          (yieldTgtState ths mtid st_ctx, rt1)) := by
    intro rt1 rs1 Hrs1 Hr1
    rw [List.set_set, List.set_set]
    let afterYield_s :
        Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
      ret0 <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (ret0 <- SB.sandbox (msk_pure («Σ» := «Σ»))
              (jobs arg) ;;
            ret0 <- match ret0 with
              | Sum.inl arg1 =>
                  Tau (ITree.iter (fun arg1 =>
                    Sch.yield_namespace
                      (E := crisE.{g+1} «Σ»)
                      («Σ» := «Σ») (α := α) (β := β) N ;;;
                    SB.sandbox (msk_pure («Σ» := «Σ»))
                      (jobs arg1)) arg1)
              | Sum.inr ret0 =>
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := SAny.t.{g}) ret0 ;;
            Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := SAny.t.{g}) ret0)) ;;
      k_s (Any.upcast (T := SAny.t.{g}) ret0)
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
      ((tl.map (fun x :
          (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
          (⇓cris (afterAssume_s ())))
      ((tl.map (fun x :
          (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
          (⇓cris (afterAssume_t ())))
      (HelpingOff.scopes mn) afterYield_s afterYield_t
      ctx st_ctx rs_t rs_s ths mtid mtid rt1 rs1
      WFS WF Hst_src Hst_tgt Hrs1 Hr1 ?_ ?_ ?_ ?_
    · simp [List.getElem?_set_self Hstid_src_map_length,
        afterAssume_s, afterYield_s, SBRed.bind,
        SRed.bind, itreeS.bind_bind]
    · simp [List.getElem?_set_self Hstid_tgt_map_length,
        afterAssume_t, afterYield_t, SBRed.bind,
        SRed.bind, SRed.ret, SBRed.ret,
        itreeS.bind_bind, itreeS.bind_ret_l]
    · rw [List.set_set, List.set_set]
      exact helping_onoff_try_run_pending (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn msk jobs rr ctx rs_t rs_s WF WFS rt1 rs1 tl mtid stid ths
        st_ctx reqmap itr_s itr_tgt0 OwnerActive N reqid arg k_s k_t
        HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt Hrs1 Hr1 Htl Hreqmap Hkont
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
              (some (ThreadOwner OwnerActive (reqid,
                help_state.Pend N arg, (none, none)))) := by
          refine help_rel.help_rel_helpee_pend
            (Γ := Γ) (α := α) (β := β) (τ := τ)
            (mn := mn) (msk := msk) (jobs := jobs)
            (N := N) (reqid := reqid) (arg := arg)
            (itr_s := new_s) (itr_t := new_t)
            (k_s := k_s) (k_t := k_t) ?_ ?_ Hkont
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
                some (ThreadOwner OwnerActive (reqid,
                  help_state.Pend N arg, (none, none)))))
              reqmap := by
          exact reqmap_rel_id stid (itr_s, itr_tgt0)
            (new_s, new_t)
            (some (ThreadOwner OwnerActive (reqid,
              help_state.Pend N arg, (none, none))))
            tl reqmap Htl Hreqmap
        exact Hcontinue_tag_active rt2 rs2 reqmap
          ⟨Hrs2, Hr2⟩ Hst_tgt new_s new_t
          (some (ThreadOwner OwnerActive (reqid,
            help_state.Pend N arg, (none, none))))
          Hrel_new Hreqmap_new mtid_t1 stid_t1 Hextra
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
    ((tl.map (fun x :
        (HelpThreadPair.{g} («Σ» := «Σ»)) =>
      (x.1.1 : lmodThread.{g+1} «Σ»))).set stid current_s)
    ((tl.map (fun x :
        (HelpThreadPair.{g} («Σ» := «Σ»)) =>
      (x.1.2 : lmodThread.{g+1} «Σ»))).set stid current_t)
    (HelpingOff.scopes mn) afterAssume_s afterAssume_t
    rt rs Hin_s Hin_t Hrs Hr Hafter
  simpa [current_s, current_t, afterAssume_s,
    afterAssume_t, helpee_inprogress_s, helpee_pend_t,
    SBRed.bind, SRed.bind, itreeS.bind_bind,
    itreeS.bind_ret_l] using! Hsim

end HelpingOnOff

end
end CRIS
