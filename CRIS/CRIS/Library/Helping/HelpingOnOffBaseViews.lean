/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffBaseCore
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Views of a request owner during prehelp

Port of the owner definitions and view lemmas in `library/helping/HelpingOnOffBase.v`.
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

local notation "Eₒ" => crisE «Σ»
local notation "OwnerThread" =>
  Citree (lmodE (GRAUR «Σ»)) Any.t
local notation "OwnerCont" => Any.t → itree Eₒ Any.t
local notation "mskₒ" => msk_scp (HelpingOn.scopes mn) msk_true
local notation "transₒ" =>
  SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap «Σ»)
local notation "assumeₒ" => option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
local notation "yieldₒ" => Sch.yield_namespace (E := Eₒ) («Σ» := «Σ») (α := α) (β := β)
local notation "concₒ" => concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
local notation "prehelpₒ" => HelpingOn.prehelp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
local notation "prehelpStepₒ" =>
  HelpingOn.prehelp_step (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
local notation "tryRunₒ" => HelpingOn.try_run (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn jobs
local notation "chooseBoolₒ" =>
  trigger (E := coreE) (F := Eₒ) (ULift Bool)
    (coreE.Choose (ULift Bool))
local notation "unitₒ" => Any.upcast (T := SchUnit) (ULift.up ())

@[rocq_alias HelpingOnOff.owner_prehelp_t]
def owner_prehelp_t (N : Option Namespace) (reqid : Nat) (ktr : OwnerCont) : OwnerThread :=
  letI : concGS «Σ» := concₒ
  ⇓cris (Tau (ret <- ⇓sb(mskₒ)
    (assumeₒ N ;;; transₒ (prehelpₒ N ;;; tryRunₒ reqid)) ;;
    ktr ret))

@[rocq_alias HelpingOnOff.owner_prehelp_resume_t]
def owner_prehelp_resume_t (N : Option Namespace) (reqid : Nat) (ktr : OwnerCont) : OwnerThread :=
  letI : concGS «Σ» := concₒ
  ⇓cris (Tau (⇓sb(mskₒ) (assumeₒ N ;;; transₒ (yieldₒ N)) ;;;
    again <- ⇓sb(mskₒ) (transₒ chooseBoolₒ) ;;
    lr <- ⇓sb(mskₒ) (transₒ
      (if again.down then
         selected <- chooseBoolₒ ;;
         (if selected.down then
            trigger (E := callE.{g+1}) (F := Eₒ) Any.t.{g+1}
              (callE.Call (Helping.help mn) (Any.upcast (T := HelpNamespace.{g}) (ULift.up N)))
          else Tau (Ret (E := Eₒ) (R := Any.t.{g+1}) unitₒ)) ;;;
         Ret (E := Eₒ) (R := Unit ⊕ Unit) (Sum.inl ())
       else Ret (E := Eₒ) (R := Unit ⊕ Unit) (Sum.inr ()))) ;;
    ⇓sb(mskₒ) (transₒ
      (match lr with
      | Sum.inl l => Tau (ITree.iter (prehelpStepₒ N) l)
      | Sum.inr r => Ret (E := Eₒ) (R := Unit) r)) ;;;
    ret <- ⇓sb(mskₒ) (transₒ (tryRunₒ reqid)) ;;
    ktr ret))

@[rocq_alias HelpingOnOff.owner_prehelp_loop_t]
def owner_prehelp_loop_t (N : Option Namespace) (reqid : Nat) (ktr : OwnerCont) : OwnerThread :=
  letI : concGS «Σ» := concₒ
  ⇓cris (Tau (ret <- ⇓sb(mskₒ)
    (transₒ (Tau (prehelpₒ N ;;; tryRunₒ reqid))) ;;
    ktr ret))

@[rocq_alias HelpingOnOff.owner_prehelp_help_t]
def owner_prehelp_help_t (N : Option Namespace) (reqid : Nat) (ktr : OwnerCont) : OwnerThread :=
  letI : concGS «Σ» := concₒ
  ⇓cris (ret <- ⇓sb(mskₒ) (transₒ
    (trigger (E := callE.{g+1}) (F := Eₒ) Any.t.{g+1}
      (callE.Call (Helping.help mn) (Any.upcast (T := HelpNamespace.{g}) (ULift.up N))) ;;;
      Tau (prehelpₒ N ;;; tryRunₒ reqid))) ;;
    ktr ret)

/-- Continuation of the first choice in `HelpingOn.try_run`. -/
def owner_try_run_k (reqid : Nat) (oret : ULift.{g+2,g+1} (Option SAny.t.{g})) :
    itree Eₒ Any.t.{g+1} :=
  match oret.down with
  | none =>
      N <- trigger (E := coreE.{g+1}) (F := Eₒ)
        HelpNamespace.{g+1} (coreE.Choose HelpNamespace.{g+1}) ;;
      arg <- trigger (E := coreE.{g+1}) (F := Eₒ)
        (ULift.{g+2,g+1} SAny.t.{g})
        (coreE.Choose (ULift.{g+2,g+1} SAny.t.{g})) ;;
      trigger (E := agE.{g+1} «Σ») (F := Eₒ) EventUnit.{g+1}
        (agE.Guarantee (HelpPend reqid N.down arg.down)) ;;;
      ret <- ITree.iter (fun arg =>
        Sch.yield_namespace (E := Eₒ) («Σ» := «Σ») (α := α)
          (β := β) N.down ;;;
        SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg)) arg.down ;;
      trigger (E := agE.{g+1} «Σ») (F := Eₒ) EventUnit.{g+1}
        (agE.Assume (HelpDone reqid ret)) ;;;
      Ret (E := Eₒ) (R := Any.t.{g+1})
        (Any.upcast (T := SAny.t.{g}) ret)
  | some ret =>
      trigger (E := agE.{g+1} «Σ») (F := Eₒ) EventUnit.{g+1}
        (agE.Guarantee (HelpDone reqid ret)) ;;;
      Ret (E := Eₒ) (R := Any.t.{g+1})
        (Any.upcast (T := SAny.t.{g}) ret)

local notation "tryRunKₒ" => owner_try_run_k (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) jobs
local notation "loopₒ" => owner_prehelp_loop_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "chooseRetₒ" => trigger (E := coreE) (F := Eₒ)
  (ULift (Option SAny.t)) (coreE.Choose (ULift (Option SAny.t)))

@[rocq_alias HelpingOnOff.owner_prehelp_loop_t_unfold]
theorem owner_prehelp_loop_t_unfold (N : Option Namespace) (reqid : Nat) (ktr : OwnerCont) :
    letI : concGS «Σ» := concₒ
    loopₒ N reqid ktr =
      ⇓cris (Tau (⇓sb(mskₒ) (transₒ (Tau (prehelpₒ N))) ;;;
        oret <- ⇓sb(mskₒ) (transₒ chooseRetₒ) ;;
        ret <- ⇓sb(mskₒ) (transₒ (tryRunKₒ reqid oret)) ;;
        ktr ret)) := by
  simp only [owner_prehelp_loop_t, HelpingOn.try_run, SRed.tau, SBRed.tau,
    itreeS.bind_tau, SRed.bind, SBRed.bind, itreeS.bind_bind]
  rfl

@[rocq_alias HelpingOnOff.helpee_done_s]
def helpee_done_s (N : Option Namespace) (ret : SAny.t.{g}) (ktr : OwnerCont) : OwnerThread :=
  letI : concGS «Σ» := concₒ
  ⇓cris (Tau (x <- ⇓sb(mskₒ)
    (transₒ (assumeₒ N ;;; yieldₒ N) ;;;
      Ret (E := Eₒ) (R := Any.t.{g+1}) (Any.upcast ret)) ;;
    ktr x))

@[rocq_alias HelpingOnOff.helpee_done_owned_s]
def helpee_done_owned_s (N : Option Namespace) (ret : SAny.t.{g}) (ktr : OwnerCont) : OwnerThread :=
  letI : concGS «Σ» := concₒ
  ⇓cris (x <- ⇓sb(mskₒ)
    (transₒ (yieldₒ N ;;; Ret (E := Eₒ) (R := Any.t.{g+1}) (Any.upcast ret))) ;;
    ktr x)

@[rocq_alias HelpingOnOff.yield_namespace_step]
def yield_namespace_step (N : Option Namespace) : itree Eₒ Unit :=
  b <- Sch.choose_optbool (E := Eₒ) ;;
  match b.down with
  | none => Ret (E := Eₒ) (R := Unit) ()
  | some false => yieldₒ N
  | some true =>
      option_Guarantee («Σ» := «Σ») (α := α) (β := β) N ;;;
      Sch.yieldCall (E := Eₒ) ;;;
      assumeₒ N ;;;
      yieldₒ N

local notation "yieldStepₒ" =>
  yield_namespace_step (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)

theorem yield_namespace_tau_step (N : Option Namespace) :
    yieldₒ N = Tau (yieldStepₒ N) :=
  yield_namespace_unfold (α := α) (β := β) N

@[rocq_alias HelpingOnOff.owner_helping_job_itr]
def owner_helping_job_itr (N : Option Namespace) (arg : SAny.t.{g}) : itree Eₒ SAny.t.{g} :=
  ret <- SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg) ;;
  match ret with
  | Sum.inl arg1 => Tau (ITree.iter (fun arg =>
      Tau (yieldStepₒ N) ;;; SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg)) arg1)
  | Sum.inr ret => Ret (E := Eₒ) (R := SAny.t.{g}) ret

@[rocq_alias HelpingOnOff.owner_helping_job_k]
def owner_helping_job_k (N : Option Namespace) (ktr : OwnerCont) (ret : SAny.t.{g}) :
    itree Eₒ Any.t.{g+1} :=
  letI : concGS «Σ» := concₒ
  x <- ⇓sb(mskₒ) (transₒ
    (Tau (yieldStepₒ N) ;;; Ret (E := Eₒ) (R := Any.t.{g+1}) (Any.upcast ret))) ;;
  ktr x

local notation "jobₒ" => owner_helping_job_itr (Γ := Γ) (α := α) (β := β) jobs
local notation "jobKₒ" =>
  owner_helping_job_k (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn

@[rocq_alias HelpingOnOff.helpee_inprogress_owned_s]
def helpee_inprogress_owned_s (N : Option Namespace) (arg : SAny.t.{g}) (ktr : OwnerCont) :
    OwnerThread :=
  letI : concGS «Σ» := concₒ
  ⇓cris (⇓sb(mskₒ) (transₒ (yieldₒ N)) ;;;
    ret <- ⇓sb(mskₒ) (transₒ (jobₒ N arg)) ;;
    jobKₒ N ktr ret)

@[rocq_alias HelpingOnOff.helpee_inprogress_resume_s]
def helpee_inprogress_resume_s (N : Option Namespace) (arg : SAny.t.{g}) (ktr : OwnerCont) :
    OwnerThread :=
  letI : concGS «Σ» := concₒ
  ⇓cris (Tau (⇓sb(mskₒ)
    (r <- Ret (E := Eₒ) (R := Any.t.{g+1}) unitₒ ;;
      transₒ (Ret (E := Eₒ) (R := Any.t.{g+1}) r ;;; assumeₒ N ;;; yieldₒ N)) ;;;
    ret <- ⇓sb(mskₒ) (transₒ (jobₒ N arg)) ;;
    jobKₒ N ktr ret))

local notation "inprogressₒ" =>
  helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "inprogressResumeₒ" =>
  helpee_inprogress_resume_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs

@[rocq_alias HelpingOnOff.helpee_inprogress_resume_s_eq]
theorem helpee_inprogress_resume_s_eq (N : Option Namespace) (arg : SAny.t.{g}) (ktr : OwnerCont) :
    inprogressResumeₒ N arg ktr = inprogressₒ N arg ktr := by
  simp only [helpee_inprogress_resume_s, helpee_inprogress_s, owner_helping_job_itr,
    owner_helping_job_k, SRed.bind, SBRed.bind, SRed.ret, SBRed.ret, itreeS.bind_bind,
    itreeS.bind_ret_l, HelpingAux.option_Assume_sred (τ := τ)]
  simp only [yield_namespace_tau_step (α := α) (β := β)]
  rfl

local notation "inprogressOwnedₒ" =>
  helpee_inprogress_owned_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "doneₒ" =>
  helpee_done_s (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
local notation "doneOwnedₒ" =>
  helpee_done_owned_s (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn

@[rocq_alias HelpingOnOff.owner_helping_view]
inductive owner_helping_view (reqid : Nat) (N : Option Namespace) (ktr : OwnerCont) :
    help_state.{g} → Option help_payload.{g} → OwnerThread → OwnerThread → Prop
  | owner_helping_pend (arg : SAny.t.{g}) :
      owner_helping_view reqid N ktr (help_state.Pend N arg) none
        (inprogressₒ N arg ktr) (inprogressOwnedₒ N arg ktr)
  | owner_helping_inprogress (arg : SAny.t.{g}) :
      owner_helping_view reqid N ktr help_state.InProgress (some (reqid, arg, N))
        (inprogressₒ N arg ktr) (inprogressOwnedₒ N arg ktr)
  | owner_helping_done (ret : SAny.t.{g}) :
      owner_helping_view reqid N ktr (help_state.Done ret) none
        (doneₒ N ret ktr) (doneOwnedₒ N ret ktr)

attribute [rocq_alias HelpingOnOff.owner_helping_pend] owner_helping_view.owner_helping_pend
attribute [rocq_alias HelpingOnOff.owner_helping_inprogress] owner_helping_view.owner_helping_inprogress
attribute [rocq_alias HelpingOnOff.owner_helping_done] owner_helping_view.owner_helping_done

@[rocq_alias HelpingOnOff.prehelp_step_normal]
def prehelp_step_normal (N : Option Namespace) (_ : Unit) : itree Eₒ (Unit ⊕ Unit) :=
  Tau (yieldStepₒ N) ;;;
  again <- chooseBoolₒ ;;
  if again.down then
    selected <- chooseBoolₒ ;;
    (if selected.down then
       trigger (E := callE.{g+1}) (F := Eₒ) Any.t.{g+1}
         (callE.Call (Helping.help mn) (Any.upcast (T := HelpNamespace.{g}) (ULift.up N)))
     else Tau (Ret (E := Eₒ) (R := Any.t.{g+1}) unitₒ)) ;;;
    Ret (E := Eₒ) (R := Unit ⊕ Unit) (Sum.inl ())
  else Ret (E := Eₒ) (R := Unit ⊕ Unit) (Sum.inr ())

local notation "normalStepₒ" =>
  prehelp_step_normal (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn

@[rocq_alias HelpingOnOff.prehelp_step_unfold]
theorem prehelp_step_unfold (N : Option Namespace) (u : Unit) :
    prehelpStepₒ N u = normalStepₒ N u := by
  rw [HelpingOn.prehelp_step, prehelp_step_normal, yield_namespace_tau_step]

@[rocq_alias HelpingOnOff.prehelp_step_unfold_fun]
theorem prehelp_step_unfold_fun (N : Option Namespace) :
    prehelpStepₒ N = normalStepₒ N :=
  funext (prehelp_step_unfold (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn N)

@[rocq_alias HelpingOnOff.owner_prehelp_loop_normal_t]
def owner_prehelp_loop_normal_t (N : Option Namespace) (reqid : Nat) (ktr : OwnerCont) :
    itree Eₒ Any.t.{g+1} :=
  letI : concGS «Σ» := concₒ
  Tau (⇓sb(mskₒ) (transₒ (Tau (ITree.iter (normalStepₒ N) ()))) ;;;
    oret <- ⇓sb(mskₒ) (transₒ chooseRetₒ) ;;
    ret <- ⇓sb(mskₒ) (transₒ (tryRunKₒ reqid oret)) ;;
    ktr ret)

@[rocq_alias HelpingOnOff.owner_prehelp_loop_normal_t_eq]
theorem owner_prehelp_loop_normal_t_eq (N : Option Namespace) (reqid : Nat) (ktr : OwnerCont) :
    ⇓cris (owner_prehelp_loop_normal_t (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn jobs N reqid ktr) = loopₒ N reqid ktr := by
  rw [owner_prehelp_loop_t_unfold, owner_prehelp_loop_normal_t, HelpingOn.prehelp,
    prehelp_step_unfold_fun]

@[rocq_alias HelpingOnOff.helpee_done_owned_s_unfold]
theorem helpee_done_owned_s_unfold (N : Option Namespace) (ret : SAny.t.{g}) (ktr : OwnerCont) :
    letI : concGS «Σ» := concₒ
    doneOwnedₒ N ret ktr =
      ⇓cris (Tau (x <- ⇓sb(mskₒ) (transₒ
        (yieldStepₒ N ;;; Ret (E := Eₒ) (R := Any.t.{g+1}) (Any.upcast ret))) ;;
        ktr x)) := by
  simp only [helpee_done_owned_s, yield_namespace_tau_step, SRed.bind, SBRed.bind,
    SRed.tau, SBRed.tau, itreeS.bind_bind, itreeS.bind_tau]

@[rocq_alias HelpingOnOff.interp_sandbox_yield_namespace_unfold]
theorem interp_sandbox_yield_namespace_unfold (N : Option Namespace) {R : Type r}
    (k : Unit → itree Eₒ R) :
    letI : concGS «Σ» := concₒ
    ModTr.trans R (x <- ⇓sb(mskₒ) (transₒ (yieldₒ N)) ;; k x) =
      Tau (ModTr.trans R (x <- ⇓sb(mskₒ) (transₒ (yieldStepₒ N)) ;; k x)) := by
  rw [yield_namespace_tau_step, SRed.tau, SBRed.tau, itreeS.bind_tau, Red.tau]

@[rocq_alias HelpingOnOff.interp_sandbox_yield_namespace_bind]
theorem interp_sandbox_yield_namespace_bind (N : Option Namespace) {A : Type u} {R : Type r}
    (itr : itree Eₒ A) (k : A → itree Eₒ R) :
    letI : concGS «Σ» := concₒ
    ModTr.trans R (⇓sb(mskₒ) (transₒ (yieldₒ N)) ;;;
      x <- ⇓sb(mskₒ) (transₒ itr) ;; k x) =
      Tau (ModTr.trans R (x <- ⇓sb(mskₒ) (transₒ (yieldStepₒ N ;;; itr)) ;; k x)) := by
  simp only [yield_namespace_tau_step, SRed.tau, SBRed.tau, SRed.bind, SBRed.bind,
    itreeS.bind_tau, itreeS.bind_bind, Red.tau]

@[rocq_alias HelpingOnOff.helpee_done_owned_s_after_assume]
theorem helpee_done_owned_s_after_assume (N : Option Namespace) (ret : SAny.t.{g})
    (ktr : OwnerCont) :
    letI : concGS «Σ» := concₒ
    doneOwnedₒ N ret ktr =
      ⇓cris (⇓sb(mskₒ) (transₒ (yieldₒ N)) ;;;
        x <- ⇓sb(mskₒ) (Ret (E := Eₒ) (R := Any.t.{g+1}) (Any.upcast ret)) ;;
        ktr x) := by
  simp only [helpee_done_owned_s, SRed.bind, SBRed.bind, SRed.ret, SBRed.ret,
    itreeS.bind_bind, itreeS.bind_ret_l]

/- Rocq's cumulative universe for the existential result type contains both
`SAny.t` and `Any.t`. In Lean we lift the job result when packaging the tail,
then project it in the continuation. -/
def owner_job_lift (N : Option Namespace) (arg : SAny.t.{g}) :
    itree Eₒ (ULift.{g+2,g+1} SAny.t.{g}) :=
  x <- jobₒ N arg ;;
  Ret (E := Eₒ) (R := ULift.{g+2,g+1} SAny.t.{g}) (ULift.up x)

def owner_job_lift_k (N : Option Namespace) (ktr : OwnerCont)
    (x : ULift.{g+2,g+1} SAny.t.{g}) : itree Eₒ Any.t.{g+1} :=
  jobKₒ N ktr x.down

local notation "liftJobₒ" => owner_job_lift (Γ := Γ) (α := α) (β := β) jobs
local notation "liftKₒ" =>
  owner_job_lift_k (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn

theorem owner_job_lift_bind (N : Option Namespace) (arg : SAny.t.{g}) (ktr : OwnerCont) :
    letI : concGS «Σ» := concₒ
    (x <- ⇓sb(mskₒ) (transₒ (liftJobₒ N arg)) ;; liftKₒ N ktr x) =
      (x <- ⇓sb(mskₒ) (transₒ (jobₒ N arg)) ;; jobKₒ N ktr x) := by
  simp only [owner_job_lift, owner_job_lift_k, SRed.bind, SBRed.bind, SRed.ret,
    SBRed.ret, itreeS.bind_bind, itreeS.bind_ret_l]

@[rocq_alias HelpingOnOff.owner_helping_tail_view]
inductive owner_helping_tail_view (reqid : Nat) (N : Option Namespace) (ktr : OwnerCont) :
    help_state.{g} → Option help_payload.{g} →
      ∀ A : Type (g+2), itree Eₒ A → (A → itree Eₒ Any.t.{g+1}) → Prop
  | owner_helping_tail_pend (arg : SAny.t.{g}) :
      owner_helping_tail_view reqid N ktr (help_state.Pend N arg) none
        (ULift.{g+2,g+1} SAny.t.{g}) (liftJobₒ N arg) (liftKₒ N ktr)
  | owner_helping_tail_inprogress (arg : SAny.t.{g}) :
      owner_helping_tail_view reqid N ktr help_state.InProgress (some (reqid, arg, N))
        (ULift.{g+2,g+1} SAny.t.{g}) (liftJobₒ N arg) (liftKₒ N ktr)
  | owner_helping_tail_done (ret : SAny.t.{g}) :
      owner_helping_tail_view reqid N ktr (help_state.Done ret) none Any.t.{g+1}
        (Ret (E := Eₒ) (R := Any.t.{g+1}) (Any.upcast ret)) ktr

attribute [rocq_alias HelpingOnOff.owner_helping_tail_pend]
  owner_helping_tail_view.owner_helping_tail_pend
attribute [rocq_alias HelpingOnOff.owner_helping_tail_inprogress]
  owner_helping_tail_view.owner_helping_tail_inprogress
attribute [rocq_alias HelpingOnOff.owner_helping_tail_done]
  owner_helping_tail_view.owner_helping_tail_done

local notation "viewₒ" =>
  owner_helping_view (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "tailₒ" =>
  owner_helping_tail_view (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs

theorem helpee_inprogress_s_before (N : Option Namespace) (arg : SAny.t.{g}) (ktr : OwnerCont) :
    letI : concGS «Σ» := concₒ
    inprogressₒ N arg ktr = ⇓cris (Tau (x <- ⇓sb(mskₒ)
      (assumeₒ N ;;; transₒ (yieldₒ N ;;; liftJobₒ N arg)) ;;
      liftKₒ N ktr x)) := by
  rw [← helpee_inprogress_resume_s_eq]
  simp only [helpee_inprogress_resume_s, SRed.bind, SBRed.bind,
    itreeS.bind_bind, itreeS.bind_ret_l, HelpingAux.option_Assume_sred (τ := τ),
    owner_job_lift_bind]

theorem helpee_inprogress_s_owned (N : Option Namespace) (arg : SAny.t.{g}) (ktr : OwnerCont) :
    letI : concGS «Σ» := concₒ
    inprogressOwnedₒ N arg ktr = ⇓cris (Tau (x <- ⇓sb(mskₒ)
      (transₒ (yieldStepₒ N ;;; liftJobₒ N arg)) ;;
      liftKₒ N ktr x)) := by
  rw [helpee_inprogress_owned_s, ← owner_job_lift_bind, crisTrans_tau]
  exact interp_sandbox_yield_namespace_bind (Γ := Γ) (α := α) (β := β) (τ := τ)
    mn N (liftJobₒ N arg) (liftKₒ N ktr)

@[rocq_alias HelpingOnOff.owner_helping_view_unfold]
theorem owner_helping_view_unfold (reqid : Nat) (N : Option Namespace) (ktr : OwnerCont)
    (st : help_state.{g}) (incoming : Option help_payload.{g})
    (itr_s_before itr_s_owned : OwnerThread) :
    letI : concGS «Σ» := concₒ
    viewₒ reqid N ktr st incoming itr_s_before itr_s_owned →
    ∃ (A : Type (g+2)) (itr : itree Eₒ A) (k_owned : A → itree Eₒ Any.t.{g+1}),
      itr_s_before = ⇓cris (Tau (x <- ⇓sb(mskₒ)
        (assumeₒ N ;;; transₒ (yieldₒ N ;;; itr)) ;;
        k_owned x)) ∧
      itr_s_owned = ⇓cris (Tau (x <- ⇓sb(mskₒ) (transₒ (yieldStepₒ N ;;; itr)) ;;
        k_owned x)) ∧
      tailₒ reqid N ktr st incoming A itr k_owned := by
  intro h
  cases h with
  | owner_helping_pend arg =>
      exact ⟨_, _, _, helpee_inprogress_s_before (τ := τ) mn jobs N arg ktr,
        helpee_inprogress_s_owned (τ := τ) mn jobs N arg ktr, .owner_helping_tail_pend arg⟩
  | owner_helping_inprogress arg =>
      exact ⟨_, _, _, helpee_inprogress_s_before (τ := τ) mn jobs N arg ktr,
        helpee_inprogress_s_owned (τ := τ) mn jobs N arg ktr, .owner_helping_tail_inprogress arg⟩
  | owner_helping_done ret =>
      refine ⟨_, _, _, ?_, helpee_done_owned_s_unfold (τ := τ) mn N ret ktr,
        .owner_helping_tail_done ret⟩
      simp only [helpee_done_s, SRed.bind, SBRed.bind, SRed.ret, SBRed.ret,
        itreeS.bind_bind, itreeS.bind_ret_l, HelpingAux.option_Assume_sred (τ := τ)]

@[rocq_alias HelpingOnOff.owner_helping_view_owned_unfold]
theorem owner_helping_view_owned_unfold (reqid : Nat) (N : Option Namespace) (ktr : OwnerCont)
    (st : help_state.{g}) (incoming : Option help_payload.{g})
    (itr_s_before itr_s_owned : OwnerThread) :
    letI : concGS «Σ» := concₒ
    viewₒ reqid N ktr st incoming itr_s_before itr_s_owned →
    ∃ (A : Type (g+2)) (itr : itree Eₒ A) (k_owned : A → itree Eₒ Any.t.{g+1}),
      itr_s_owned = ⇓cris (Tau (x <- ⇓sb(mskₒ) (transₒ (yieldStepₒ N ;;; itr)) ;;
        k_owned x)) ∧
      tailₒ reqid N ktr st incoming A itr k_owned := by
  intro h
  obtain ⟨A, itr, k, _, howned, htail⟩ :=
    owner_helping_view_unfold mn jobs reqid N ktr st incoming itr_s_before itr_s_owned h
  exact ⟨A, itr, k, howned, htail⟩

end HelpingOnOff

end
end CRIS
