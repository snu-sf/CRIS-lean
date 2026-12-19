/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffOwnerSelf
public import CRIS.Library.Helping.HelpingOnOffOwnerForeign
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # An owner making a help call during prehelp

The owner may observe a completed request, claim its own request,
or claim a different request. This is the `help_rel_owner_prehelp_help_owned`
branch of `helping_sim_owner` in `library/helping/HelpingOnOffOwner.v`.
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

open owner_phase thread_role

local notation "CE" => crisE «Σ»
local notation "CT" => itree CE Any.t
local notation "MS" => msk_scp (HelpingOff.scopes mn) msk_true
local notation "TR" => SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap «Σ»)
local notation "YN" => Sch.yield_namespace (E := CE) («Σ» := «Σ») (α := α) (β := β)
local notation "AG" => option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
local notation "AA" => option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
local notation "unitVal" => Any.upcast (T := SchUnit) (ULift.up ())

open HelpingAux HelpingOnOffAux HelpingResources

local notation "CO" => concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
local notation "ownerArg" => fun (N : Option Namespace) =>
  Any.upcast (T := HelpNamespace) (ULift.up N)
local notation "CONT" => Any.t → CT
local notation "startT" => ForeignJob.start_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "loopT" => owner_prehelp_loop_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs

/-- Return from the call, then restart the prehelp loop. -/
private def prehelpCallK (N : Option Namespace) (rid : Nat) (k_t : CONT)
    (_ : Any.t.{g+1}) : CT :=
  letI : concGS «Σ» := CO
  ret <- ⇓sb(MS) (TR (Tau
    (HelpingOn.prehelp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn N ;;;
      HelpingOn.try_run (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn jobs rid))) ;;
  k_t ret

local notation "callK" => prehelpCallK (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs

private theorem prehelpCallEq (N : Option Namespace) (rid : Nat) (k_t : CONT) :
    owner_prehelp_help_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N rid k_t =
    ⇓cris (Tau (crisCall (Helping.help mn) (ownerArg N) (callK N rid k_t))) := by
  unfold owner_prehelp_help_t prehelpCallK
  rw [SRed.bind, SRed.call, SBRed.bind, SBRed.tau, itreeS.bind_tau]
  rw [show PartialMap.get? (∅ : specmap.{g+1} «Σ»).1 (fname.funid (Helping.help mn)) =
    none by exact Iris.Std.lookup_empty]
  simp only [SModTr.HoareCall]
  unfold SModTr.triggerCall itreeS.trigger ITree.trigger
  rw [SBRed.vis, itreeS.bind_tau]
  simp only [subevent_call_cris_eq, msk_scp, msk_true, SB.msk_default, Bool.true_or,
    Bool.cond_true, SBRed.ret, itreeS.bind_bind, crisCall, itreeS.trigger, ITree.trigger]
  rfl

private def prehelpPick (N : Option Namespace) (k : CONT) (rid : EventNat.{g+1})
    (oret : ULift.{g+2,g+1} (Option SAny.t.{g})) : CT :=
  match oret.down with
  | some ret => crisGuarantee (HelpDone rid.down ret) (fun _ => k unitVal)
  | none =>
    crisChoose HelpNamespace.{g+1} (fun N' =>
      crisChoose (ULift.{g+2,g+1} SAny.t.{g}) (fun arg' =>
        crisGuarantee (HelpPend rid.down N'.down arg'.down) (fun _ =>
          startT N N'.down rid.down arg'.down k)))

local notation "pickT" => prehelpPick (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs

private theorem helpBodyEq (N : Option Namespace) (k : CONT) :
    ITree.bind (help_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs (ownerArg N))
      (fun x => Tau (⇓cris (k x))) =
      ⇓cris (Tau (crisChoose EventNat.{g+1} (fun rid =>
        crisChoose (ULift.{g+2,g+1} (Option SAny.t.{g})) (pickT N (fun x => Tau (k x)) rid)))) := by
  unfold help_t
  simp only [← crisTrans_tau, ← Red.bind, SBRed.tau, itreeS.bind_tau]
  simp only [HelpingOn.help, Any.upcast_downcast, unwrapU, itreeS.bind_ret_l]
  simp only [SRed.bind, SBRed.bind, SRed.vis_coreE, SRed.ret, itreeS.trigger, ITree.trigger]
  simp only [SBRed.vis, SBRed.ret, subevent_core_cris_eq, msk_scp, msk_true, SB.msk_default,
    Bool.true_or, Bool.cond_true, crisChoose, crisCore, itreeS.bind_bind,
    itreeS.bind_ret_l]
  simp only [itreeS.trigger, ITree.trigger, subevent_core_cris_eq]
  congr 1
  congr 1
  congr 1
  funext rid
  congr 1
  funext oret
  rcases oret with ⟨_ | ret⟩
  · simp only [prehelpPick, ForeignJob.start_t, itreeS.trigger, ITree.trigger, ← subevent_core_cris_eq]
    simp only [SRed.bind, SBRed.bind, SRed.vis_coreE, SRed.vis_agE, SRed.ret]
    simp only [SBRed.vis, SBRed.ret, subevent_core_cris_eq, subevent_ag_cris_eq,
      msk_scp, msk_true, SB.msk_default, Bool.true_or, Bool.cond_true, crisChoose,
      crisCore, crisGuarantee, itreeS.trigger, ITree.trigger, itreeS.bind_bind, itreeS.bind_ret_l]
    rfl
  · simp only [prehelpPick, SRed.bind, SBRed.bind, SRed.vis_agE, SRed.ret]
    simp only [SBRed.vis, SBRed.ret, subevent_ag_cris_eq, msk_scp, msk_true, SB.msk_default,
      Bool.true_or, Bool.cond_true, crisGuarantee, itreeS.trigger, ITree.trigger,
      itreeS.bind_bind, itreeS.bind_ret_l]

private theorem gsim_yield_namespace_src_retry (N : Option Namespace)
    {r gp : GSimRel.{g+1,g+2,g+2}}
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (p_s p_t : smj) (st_s : GMap key (Option Any.t.{g+1}))
    (prog_s : lmodProg.{g+1} «Σ»)
    (tid_s : Nat) (tp_s : List (lmodThread.{g+1} «Σ»))
    (scp : List String)
    (cont_s : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (res : GRAUR «Σ») (itr_t : Citree.{g+1} coreE.{g+1} (threadRet.{g+1} «Σ»)) :
    tp_s[tid_s]? =
      some (⇓cris (⇓sb(msk_scp scp msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) N)) ;;;
        cont_s)) →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r gp
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_top p_t
      (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (⇓sb(msk_scp scp msk_true) (TR (YN N)) ;;; cont_s))) (st_s, res))
      itr_t →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r gp
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s (st_s, res)) itr_t := by
  intro Htid Hk
  rw [yield_namespace_unfold] at Htid
  let k_choose (b : SchOptBool.{g+1}) :
      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    ⇓sb(msk_scp scp msk_true)
      (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
        (match b.down with
        | none => Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
        | some false =>
            Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N
        | some true =>
            option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
            Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
            option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
            Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N)) ;;;
    cont_s
  let k_tau : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    crisChoose SchOptBool.{g+1} k_choose
  have Htid_tau : tp_s[tid_s]? = some (⇓cris (Tau k_tau)) := by
    simp only [SRed.bind, SRed.tau, Sch.choose_optbool, itreeS.trigger,
      ITree.trigger, itreeS.bind_ret_l, k_tau, k_choose] at Htid ⊢
    rw [SBRed.tau] at Htid
    rw [itreeS.bind_tau] at Htid
    rw [SBRed.bind] at Htid
    rw [SRed.vis_coreE] at Htid
    rw [SBRed.vis] at Htid
    simp only [subevent_core_cris_eq, msk_scp, msk_true, SB.msk_default,
      Bool.true_or, Bool.cond_true, SRed.ret, SBRed.ret, itreeS.bind_bind] at Htid
    simpa only using! Htid
  refine gsim_tau_src (Hi := Htid_tau) ?_
  have Hlen_s : tid_s < tp_s.length := Iris.Std.List.lookup_lt_Some Htid
  refine gsim_Choose_src (X := SchOptBool.{g+1}) (k := k_choose) (Hi := by
    simp [List.getElem?_set_self Hlen_s, k_tau]) ?_
  refine ⟨ULift.up (some false : Option Bool), ?_⟩
  rw [List.set_set]
  exact Hk


local notation "afterS" =>
  owner_self_after_assume_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "afterT" =>
  owner_self_after_assume_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "job" => owner_helping_job_itr (Γ := Γ) (α := α) (β := β) jobs
local notation "jobK" => owner_helping_job_k (Γ := Γ) (α := α) (β := β) (τ := τ) mn
local notation "ownS" =>
  helpee_inprogress_owned_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "retEq" => (fun x y : threadRet «Σ» => Prod.snd x = Prod.snd y)

private theorem selfLoopSource (N : Option Namespace) (arg : SAny.t.{g}) (k_s : CONT) :
    (⇓sb(MS) (TR (YN N)) ;;;
     ret <- ⇓sb(MS) (TR (job N arg)) ;;
     jobK N k_s ret) = afterS N arg k_s := by
  unfold owner_self_after_assume_s
  rw [itreeS.unfold_iter]
  simp only [owner_helping_job_itr, owner_helping_job_k, SRed.bind, SBRed.bind,
    SRed.ret, SBRed.ret, itreeS.bind_bind, itreeS.bind_ret_l, ITree.on_left,
    yield_namespace_tau_step (α := α) (β := β)]
  congr 1
  funext _
  congr 1
  funext x
  cases x <;> rfl

private theorem selfLoopTarget (N : Option Namespace) (arg : SAny.t.{g})
    (rid : Nat) (k : CONT) :
    startT N N rid arg k = (⇓sb(MS) (AG N) ;;;
      ⇓sb(MS) (AA N) ;;; afterT N arg rid k) := by
  simp only [ForeignJob.start_t, owner_self_after_assume_t, SRed.bind, SBRed.bind,
    SRed.ret, SBRed.ret, itreeS.bind_bind, itreeS.bind_ret_l,
    option_Guarantee_sred (τ := τ), option_Assume_sred (τ := τ)]
  rfl

/-- The request owner chooses itself at the scheduler switch after the claim.
Once both sides assume the same namespace, the ordinary self-help loop applies. -/
private theorem prehelpSelfClaim
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (WFS : Mod.wf (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (ps : smj) (rt rs : GRAUR «Σ»)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (reqmap : GMap Nat help_state.{g})
    (N : Option Namespace) (rid : Nat) (arg : SAny.t.{g}) (k_s k : CONT)
    (Hst_src : FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldSrcState ths mtid st_ctx))
    (Hres : res_rel (hhelp := hhelp) reqmap rt rs)
    (Hs : (tl.map (fun x => x.1.1))[stid]? = some (ownS N arg k_s))
    (K : ∀ rt' rs', res_rel (hhelp := hhelp) reqmap rt' rs' →
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») retEq smj_top smj_top
        (interpThread (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
          stid ((tl.map (fun x => x.1.1)).set stid (⇓cris (afterS N arg k_s)))
          (yieldSrcState ths mtid st_ctx, rs'))
        (interpThread (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
          stid ((tl.map (fun x => x.1.2)).set stid (⇓cris (afterT N arg rid k)))
          (yieldTgtState ths mtid st_ctx, rt'))) :
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») retEq ps smj_top
      (interpThread (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
        stid (tl.map (fun x => x.1.1)) (yieldSrcState ths mtid st_ctx, rs))
      (interpThread (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
        stid ((tl.map (fun x => x.1.2)).set stid (⇓cris (startT N N rid arg k)))
        (yieldTgtState ths mtid st_ctx, rt)) := by
  have hsrc := Iris.Std.List.lookup_lt_Some Hs
  have htgt : stid < (tl.map (fun x => x.1.2)).length := by simpa using hsrc
  let priv : iProp «Σ» := iprop(HelpAuth reqmap ∗ HelpRun reqmap)
  let tail : CT := ret <- ⇓sb(MS) (TR (job N arg)) ;; jobK N k_s ret
  let tgt : CT := ⇓sb(MS) (AA N) ;;; afterT N arg rid k
  refine gsim_yield_namespace_src_true_guarantee_tgt
    (Γ := Γ) (α := α) (β := β) (τ := τ)
    priv N retEq ps smj_top _ _ _ _ stid stid _ _ (HelpingOff.scopes mn)
    tail (fun _ => tgt) rt rs Hs ?_ Hres.1 Hres.2 ?_
  · rw [List.getElem?_set_self htgt, selfLoopTarget]
  intro rt3 rs3 Hrs3 Hr3
  rw [List.set_set]
  let callCont : CONT := fun _ => ⇓sb(MS) (AA N ;;; TR (YN N)) ;;; tail
  refine gsim_tau_src (k := Sch.yieldCall (E := CE) ;;; callCont unitVal)
    (Hi := ?_) ?_
  · rw [List.getElem?_set_self hsrc]
    exact congrArg (fun t : CT => some (⇓cris t))
      (ForeignJob.switch_call (Γ := Γ) (α := α) (β := β) (τ := τ) mn N tail)
  rw [List.set_set]
  refine gsim_sch_yield_call_src_to_of_current (Γ := Γ) (α := α) (β := β) (τ := τ)
    mn msk jobs retEq smj_top smj_top ctx rs_s st_ctx ths mtid stid mtid stid _ _ _ _ _
    callCont rs3 WFS Hst_src Hrs3 ?_ ?_ ?_
  · intro ro hro
    rw [List.getElem?_map, hro]
    rfl
  · rw [List.getElem?_set_self hsrc, Sch.yieldCall]
  intro ro_cur hmtid
  rw [List.set_set]
  refine gsim_tau_src (k := callCont unitVal) (Hi := List.getElem?_set_self hsrc) ?_
  rw [List.set_set]
  refine gsim_option_Assume_both_view (Γ := Γ) (α := α) (β := β) (τ := τ)
    priv N retEq smj_top smj_top _ _ _ _ stid stid _ _ (HelpingOff.scopes mn)
    (fun _ => afterS N arg k_s) (fun _ => afterT N arg rid k)
    rt3 rs3 ?_ ?_ Hrs3 Hr3 ?_
  · rw [List.getElem?_set_self hsrc]
    unfold callCont tail
    rw [SBRed.bind, itreeS.bind_bind, selfLoopSource]
  · exact List.getElem?_set_self htgt
  intro rt4 rs4 Hrs4 Hr4
  rw [List.set_set, List.set_set]
  exact K rt4 rs4 ⟨Hrs4, Hr4⟩

theorem helping_onoff_case_owner_prehelp_help_owned
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (WF : Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (WFS : Mod.wf (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (ps pt : smj) (rt rs : GRAUR «Σ»)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (reqmap : GMap Nat help_state.{g})
    (itr_s itr_s_owned itr_t : lmodThread.{g+1} «Σ»)
    (N : Option Namespace) (rid : Nat) (st : help_state.{g}) (incoming : Option help_payload.{g})
    (k_s k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
    (HCIH :
      helpingOnOffRel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2) ctx rs_t rs_s <7= rr)
    (Hlookup :
      ∀ (i : Nat) (old_s old_t : lmodThread.{g+1} «Σ») (old_tag : HelpThreadTag.{g}),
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
    (Hreqmap : reqmap_rel tl reqmap)
    (Htl : tl[stid]? = some ((itr_s_owned, itr_t),
      some (.ThreadOwner .OwnerPrehelp (rid, st, (incoming, none)))))
    (Hres : HelpingResources.res_rel (hhelp := hhelp) reqmap rt rs)
    (Hview : owner_helping_view (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn jobs rid N k_s st incoming itr_s itr_s_owned)
    (Htgt_eq : itr_t = owner_prehelp_help_t (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn jobs N rid k_t)
    (Hkont : ∀ ret, help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) jobs (⇓cris (k_s ret)) (⇓cris (k_t ret)) none) :
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
      (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
        ret_src.2 = ret_tgt.2) ps pt
      (interpThread (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
        stid (tl.map (fun x => x.1.1)) (yieldSrcState ths mtid st_ctx, rs))
      (interpThread (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
        stid (tl.map (fun x => x.1.2)) (yieldTgtState ths mtid st_ctx, rt)) := by
  have hlen : stid < tl.length := Iris.Std.List.lookup_lt_Some Htl
  have htgt : stid < (tl.map (fun x => x.1.2)).length := by simpa using hlen
  have hsrc : stid < (tl.map (fun x => x.1.1)).length := by simpa using hlen
  have hs : (tl.map (fun x => x.1.1))[stid]? = some itr_s_owned := by
    rw [List.getElem?_map, Htl]
    rfl
  have ht : (tl.map (fun x => x.1.2))[stid]? =
      some (⇓cris (Tau (crisCall (Helping.help mn) (ownerArg N) (callK N rid k_t)))) := by
    rw [List.getElem?_map, Htl, Htgt_eq, prehelpCallEq]
    rfl
  refine gsim_tau_tgt (Hi := ht) ?_
  refine gsim_Call_tgt (fn := Helping.help mn) (args := ownerArg N)
    (k := callK N rid k_t) (Hi := List.getElem?_set_self htgt) ?_
  rw [helping_callThreadCont_some (Hfn := prog_t_help (Γ := Γ) (α := α) (β := β)
    (τ := τ) mn msk jobs ctx rs_t WF), List.set_set, helpBodyEq]
  let k : CONT := fun x => Tau (callK N rid k_t x)
  have hk : (⇓cris (k unitVal)) = loopT N rid k_t := by rfl
  let afterRid (r : EventNat.{g+1}) :=
    crisChoose (ULift.{g+2,g+1} (Option SAny.t.{g})) (pickT N k r)
  refine gsim_tau_tgt (k := crisChoose EventNat.{g+1} afterRid)
    (Hi := List.getElem?_set_self htgt) ?_
  rw [List.set_set]
  refine gsim_Choose_tgt EventNat.{g+1} (k := afterRid)
    (Hi := List.getElem?_set_self htgt) ?_
  intro r
  rw [List.set_set]
  refine gsim_Choose_tgt (ULift.{g+2,g+1} (Option SAny.t.{g})) (k := pickT N k r)
    (Hi := List.getElem?_set_self htgt) ?_
  intro oret
  rw [List.set_set]
  rcases oret with ⟨_ | ret⟩
  case some =>
    -- Observe a published result. The owner retries the suspended yield.
    refine gsim_Guarantee_tgt (P := HelpDone r.down ret) (k := fun _ => k unitVal)
      (Hi := List.getElem?_set_self htgt) ?_
    intro rt2 hrt2
    have Hres2 := (res_rel_observe reqmap rt rs r.down ret rt2 Hres hrt2.2).2
    rw [List.set_set]
    obtain ⟨A, itr, k_owned, howned, _⟩ :=
      owner_helping_view_owned_unfold mn jobs rid N k_s st incoming itr_s itr_s_owned Hview
    let tail : CT := x <- ⇓sb(MS) (TR itr) ;; k_owned x
    have hfull : itr_s_owned = ⇓cris (⇓sb(MS) (TR (YN N)) ;;; tail) := by
      rw [howned, crisTrans_tau]
      exact (interp_sandbox_yield_namespace_bind (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn N itr k_owned).symm
    refine gsim_yield_namespace_src_retry (Γ := Γ) (α := α) (β := β) (τ := τ)
      N _ _ _ _ _ _ _ (HelpingOff.scopes mn) tail _ _ ?_ ?_
    · exact hs.trans (congrArg some hfull)
    · rw [← hfull]
      refine helping_onoff_continue_tag_active mn msk jobs rr ctx rs_t rs_s
        tl mtid stid ths st_ctx HCIH hlen Hlookup Hst_src rt2 rs reqmap Hres2 Hst_tgt
        _ _ _ ?_ (reqmap_rel_id stid _ _ _ tl reqmap Htl Hreqmap) mtid stid ⟨rfl, trivial⟩
      exact .help_rel_owner_prehelp_loop_owned rid N k_s st incoming itr_s _ _ k_t Hview hk Hkont
  let nextArg (N' : HelpNamespace.{g+1}) (arg : ULift.{g+2,g+1} SAny.t.{g}) :=
    crisGuarantee (HelpPend r.down N'.down arg.down)
      (fun _ => startT N N'.down r.down arg.down k)
  refine gsim_Choose_tgt HelpNamespace.{g+1}
    (k := fun N' => crisChoose (ULift.{g+2,g+1} SAny.t.{g}) (nextArg N'))
    (Hi := List.getElem?_set_self htgt) ?_
  intro N'
  rw [List.set_set]
  refine gsim_Choose_tgt (ULift.{g+2,g+1} SAny.t.{g}) (k := nextArg N')
    (Hi := List.getElem?_set_self htgt) ?_
  intro arg
  rw [List.set_set]
  refine gsim_Guarantee_tgt (P := HelpPend r.down N'.down arg.down)
    (k := fun _ => startT N N'.down r.down arg.down k) (Hi := List.getElem?_set_self htgt) ?_
  intro rt2 hrt2
  obtain ⟨Hclaim, Hres2⟩ := res_rel_claim reqmap rt rs r.down N'.down arg.down rt2 Hres hrt2.2
  rw [List.set_set]
  by_cases Hself : r.down = rid
  · -- Claim the owner's own pending request.
    rw [Hself] at Hclaim Hres2 ⊢
    have Hroot := reqmap_rel_Some reqmap rid tl stid _ _ _ _ Htl Hreqmap
    rw [Hroot] at Hclaim
    have hpend := Option.some.inj Hclaim
    rcases N' with ⟨nh⟩
    rcases arg with ⟨a⟩
    cases Hview with
    | owner_helping_inprogress => cases hpend
    | owner_helping_done => cases hpend
    | owner_helping_pend arg_s =>
      obtain ⟨hN, ha⟩ := help_state.Pend.inj hpend
      change N = nh at hN
      change arg_s = a at ha
      subst nh a
      let reqmap' := PartialMap.insert reqmap rid (help_state.InProgress : help_state.{g})
      refine prehelpSelfClaim (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn msk jobs rr ctx rs_t rs_s WFS ps rt2 rs tl mtid stid ths st_ctx
        reqmap' N rid arg_s k_s k Hst_src Hres2 hs ?_
      intro rt4 rs4 Hres4
      -- Expose the same loop invariant as the resumed self-help branch.
      let src := helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg_s k_s
      let tgt := helper_inprogress_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N N arg_s rid k
      let tag : HelpThreadTag.{g} :=
        some (ThreadOwner OwnerPrehelpResume (rid, .InProgress, (none, none)))
      let tl' := tl.set stid ((src, tgt), tag)
      have hdone : ∀ ret itr_s', itr_s' = helpee_done_owned_s
          (Γ := Γ) (α := α) (β := β) (τ := τ) mn N ret k_s →
          help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
            (mn := mn) (msk := msk) jobs itr_s' (⇓cris (k unitVal))
            (some (ThreadOwner OwnerPrehelpResume (rid, .Done ret, (none, none)))) := by
        intro ret itr_s' h
        exact .help_rel_owner_prehelp_loop_done_owned N rid _ _ k_s k_t ret h hk Hkont
      have hrel : help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
          (mn := mn) (msk := msk) jobs src tgt tag :=
        .help_rel_owner_helper_inprogress arg_s N rid _ _ k_s k rfl rfl hdone
      have hlookup' : ∀ (i : Nat) (s t : lmodThread.{g+1} «Σ») (old : HelpThreadTag.{g}),
          tl'[i]? = some ((s, t), old) →
          help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
            (mn := mn) (msk := msk) jobs s t old ∧ thread_role_wf stid ths i old := by
        intro i s t old h
        by_cases hi : stid = i
        · subst i
          rw [show tl'[stid]? = some ((src, tgt), tag) from List.getElem?_set_self hlen] at h
          cases h
          exact ⟨hrel, trivial⟩
        · unfold tl' at h
          rw [List.getElem?_set_ne hi] at h
          exact Hlookup i s t old h
      have hreq' : reqmap_rel tl' reqmap' :=
        reqmap_rel_pend tl reqmap stid _ (src, tgt) rid .InProgress N arg_s none
          OwnerPrehelp OwnerPrehelpResume Htl Hreqmap
      have hsim := helping_onoff_owner_helper_loop (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn msk jobs rr ctx rs_t rs_s WF WFS rt4 rs4 tl' mtid stid ths st_ctx reqmap'
        src tgt arg_s N rid k_s k HCIH (by simpa [tl'] using hlen) hlookup' Hst_src Hst_tgt
        Hres4 (List.getElem?_set_self hlen) hreq' hdone
      unfold tl' at hsim
      rw [helpThreadPair_map_set_src, helpThreadPair_map_set_tgt,
        List.set_set, List.set_set] at hsim
      exact hsim
  · -- Claim a different request, preserving this owner's view until return.
    refine helping_onoff_owner_foreign_start (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn msk jobs rr ctx rs_t rs_s WF WFS ps smj_top rt2 rs tl mtid stid ths st_ctx reqmap
      itr_s itr_s_owned itr_t N rid st incoming N'.down r.down arg.down k_s k
      HCIH Hlookup Hst_src Hst_tgt Hreqmap Htl Hres2 Hself Hclaim Hview ?_
    intro st' incoming' before' owned' hview'
    exact .help_rel_owner_prehelp_loop_owned rid N k_s st' incoming' before' _ _ k_t
      hview' hk Hkont

end HelpingOnOff
end
end CRIS
