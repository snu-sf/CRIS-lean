/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! Contract calls preserve the shared state invariant and transfer the specified resources.
Port of the pinned `proofmode/ClightPlusHoareCall.v`, using Lean's state ownership interface.
-/

namespace ClightPlus
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
noncomputable section
universe rs rt

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [STATE : stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
variable {R_s : Type rs} {R_t : Type rt} (Ep : CoPset × CoPset) (g : isim_rel.{0,rs,rt} «Σ»)
variable (RR : retr_type.{0,rs,rt} «Σ» R_s R_t) (ps pt : Bool)

@[rocq_alias wsim_hoare_call_src]
theorem wsim_hoare_call_src
    (k_src : Any.t.{0} → itree (crisE.{0} «Σ») R_s)
    (k_tgt : Any.t.{0} → itree (crisE.{0} «Σ») R_t)
    (fn : String) (varg arg : Any.t.{0}) (fspo : Option (fspec_rel «Σ»))
    (fsp : fspec.{0} «Σ») (meta_arg : fsp.«meta») (SPEC : fspo = fsp_some fsp) :
    iprop(fsp.precond meta_arg varg arg ∗ Ist ∗
      (∀ vret ret, fsp.postcond meta_arg vret ret ∗ Ist -∗
        wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true true
          (k_src vret) (k_tgt ret))) ⊢
    wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
      (ITree.bind (SModTr.HoareCall fspo none fn varg) k_src)
      (ITree.bind (SModTr.triggerCall fn arg) k_tgt) := by
  subst fspo
  iintro ⟨PRE, IST, CONT⟩
  simp only [fsp_some, SModTr.HoareCall, SModTr.omask_check, if_true]
  cNormS
  cForceS meta_arg
  cForceS arg
  cNormS
  iapply wsim_guarantee_src
  isplitl [PRE]
  · iexact PRE
  · cNormS
    cNormT
    cCall [IST] as (ret) IST
    cNormS
    iapply wsim_take_src
    iintro %vret
    cNormS
    iapply wsim_assume_src
    iintro POST
    cNormS
    iapply CONT $$ %vret %ret
    iframe

@[rocq_alias wsim_hoare_call_simple_src]
theorem wsim_hoare_call_simple_src
    (k_src : Any.t.{0} → itree (crisE.{0} «Σ») R_s)
    (k_tgt : Any.t.{0} → itree (crisE.{0} «Σ») R_t)
    (fn : String) (arg : Any.t.{0}) (fspo : Option (fspec_rel «Σ»))
    {X : Type} (PQ : X → (Any.t.{0} → iProp «Σ») × (Any.t.{0} → iProp «Σ»))
    (meta_arg : X) (SPEC : fspo = fsp_some (fspec_simple PQ)) :
    iprop((PQ meta_arg).1 arg ∗ Ist ∗
      (∀ ret, (PQ meta_arg).2 ret ∗ Ist -∗
        wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true true
          (k_src ret) (k_tgt ret))) ⊢
    wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
      (ITree.bind (SModTr.HoareCall fspo none fn arg) k_src)
      (ITree.bind (SModTr.triggerCall fn arg) k_tgt) := by
  iintro ⟨PRE, IST, CONT⟩
  iapply wsim_hoare_call_src fl_s fl_t Ist Ep g RR ps pt
    k_src k_tgt fn arg arg fspo (fspec_simple PQ) meta_arg SPEC
  isplitl [PRE]
  · iunfold fspec_simple, fspec_mk
    isplitl []
    · ipure_intro; rfl
    · iexact PRE
  · isplitl [IST]
    · iexact IST
    · iintro %vret %ret ⟨POST, IST⟩
      iunfold fspec_simple, fspec_mk in POST
      icases POST with ⟨%EQ, POST⟩
      subst vret
      iapply CONT $$ %ret
      iframe

end

open Lean Meta Elab Tactic in
/-- Recover the concrete argument of the normalized target call. -/
meta def hoareCallArgument : TacticM (TSyntax `term) := do
  let parts ← CRIS.getWsimGoalParts
  let target ← instantiateMVars parts.tgtProg
  let some call := target.find? (fun e => e.isAppOf ``callE.Call) |
    throwError "cHoareCallS: normalize the target to a call first"
  CRIS.wExprToTermSyntax call.getAppArgs.back!

open Lean Elab Tactic in
elab "_cHoareCallArg" : tactic => do
  let arg ← hoareCallArgument
  evalTactic (← `(tactic| cForceS $arg))

open Lean
/-- Contract-call wrapper. The precondition is the first goal; the continuation
receives the postcondition and the unchanged shared-state invariant. -/
macro "cHoareCallS" metaArg:term " with " "[" hyps:ident* "]"
    " as " "(" ret:rcasesPat ")" post:ident ist:ident : tactic => do
  let postIntro ← `(introPat| $post:ident)
  let postSel ← `(selPat| $post:ident)
  let postPM ← `(pmTerm| $post:ident)
  let postCases ← `(Iris.ProofMode.icasesPatAlts| $post:ident)
  `(tactic| (
    cNormS; cNormT
    try simp only [fsp_some, SModTr.HoareCall, SModTr.omask_check]
    cForceS $metaArg
    _cHoareCallArg
    cNormS
    iapply wsim_guarantee_src
    isplitl [$hyps*]
    iunfold fspec_simple, fspec_mk
    isplitl []
    ipure_intro
    rfl
    rotate_left
    cNormS; cNormT
    cCall [$ist] as ($ret) $ist
    cNormS
    iapply wsim_take_src
    iintro %vret
    cNormS
    iapply wsim_assume_src
    iintro $postIntro
    iunfold fspec_simple, fspec_mk in $postSel
    icases $postPM:pmTerm with ⟨%RET_EQ, $postCases⟩
    subst vret
    cNormS; cNormT
    rotate_right
  ))
end ClightPlus
