/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffBaseViews
public meta import Iris.Std.RocqPorting
@[expose] public section

/-! # Exposing the two prehelp choices

Normal forms shared by ordinary and owner threads in the helping simulation.
-/
namespace CRIS

open itreeS
open Paco
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
open scoped CRIS
open scoped PartialMap

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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

local notation "prehelpArg" => (ULift Bool)
local notation "prehelpBody" => itree Eₒ Any.t

def prehelpAfterSelect (N : Option Namespace) (rid : Nat) (ktr : OwnerCont)
    (selected : prehelpArg) : prehelpBody :=
  letI : concGS «Σ» := concₒ
  if selected.down then
    x <- ⇓sb(mskₒ) (transₒ
      (trigger (E := callE.{g+1}) (F := Eₒ) Any.t.{g+1}
        (callE.Call (Helping.help mn) (Any.upcast (T := HelpNamespace.{g}) (ULift.up N))) ;;;
       Tau (prehelpₒ N ;;; tryRunₒ rid))) ;;
    ktr x
  else
    Tau (x <- ⇓sb(mskₒ) (transₒ (Tau (prehelpₒ N ;;; tryRunₒ rid))) ;;
      ktr x)

local notation "afterSelectₒ" =>
  prehelpAfterSelect (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs

def prehelpAfterAgain (N : Option Namespace) (rid : Nat) (ktr : OwnerCont)
    (again : prehelpArg) : prehelpBody :=
  letI : concGS «Σ» := concₒ
  if again.down then crisChoose prehelpArg (afterSelectₒ N rid ktr)
  else
    x <- ⇓sb(mskₒ) (transₒ (tryRunₒ rid)) ;;
    ktr x

local notation "afterAgainₒ" =>
  prehelpAfterAgain (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs

def prehelpAfterYield (N : Option Namespace) (rid : Nat) (ktr : OwnerCont) : prehelpBody :=
  crisChoose prehelpArg (afterAgainₒ N rid ktr)

local notation "afterYieldₒ" =>
  prehelpAfterYield (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs

private theorem prehelp_choose_bool :
    letI : concGS «Σ» := concₒ
    (⇓sb(mskₒ) (transₒ chooseBoolₒ)) = chooseBoolₒ := by
  simp only [itreeS.trigger, ITree.trigger]
  rw [SRed.vis_coreE, SBRed.vis]
  simp only [subevent_core_cris_eq, msk_scp, msk_true, SB.msk_default, Bool.true_or,
    Bool.cond_true, SRed.ret, SBRed.ret]

private theorem prehelp_choice_eq (N : Option Namespace) (reqid : Nat) (ktr : OwnerCont) :
    letI : concGS «Σ» := concₒ
    (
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
    ktr ret) = afterYieldₒ N reqid ktr := by
  dsimp only [prehelpAfterYield]
  rw [prehelp_choose_bool]
  unfold crisChoose crisCore
  congr
  funext again
  cases again with
  | up b =>
    cases b
    · simp [prehelpAfterAgain, SRed.ret, SBRed.ret, itreeS.bind_ret_l]
    · simp only [prehelpAfterAgain, ite_true, SRed.bind, SBRed.bind, itreeS.bind_bind,
        crisChoose, crisCore, SRed.ret, SBRed.ret, itreeS.bind_ret_l]
      rw [prehelp_choose_bool]
      congr
      funext selected
      rcases selected with ⟨_|_⟩ <;>
        simp [prehelpAfterSelect, HelpingOn.prehelp, SRed.tau, SBRed.tau, SRed.bind,
          SBRed.bind, SRed.ret, SBRed.ret, itreeS.bind_bind, itreeS.bind_ret_l, itreeS.bind_tau]

theorem owner_prehelp_resume_choice (N : Option Namespace) (rid : Nat) (ktr : OwnerCont) :
    letI : concGS «Σ» := concₒ
    owner_prehelp_resume_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N rid ktr =
      ⇓cris (Tau (⇓sb(mskₒ) (assumeₒ N ;;; transₒ (yieldₒ N)) ;;;
        afterYieldₒ N rid ktr)) := by
  rw [← prehelp_choice_eq]
  rfl

theorem prehelp_yield_choice (N : Option Namespace) (rid : Nat) (ktr : OwnerCont) :
    letI : concGS «Σ» := concₒ
    (x <- ⇓sb(mskₒ) (transₒ (prehelpₒ N ;;; tryRunₒ rid)) ;; ktr x) =
      (⇓sb(mskₒ) (transₒ (yieldₒ N)) ;;; afterYieldₒ N rid ktr) := by
  rw [← prehelp_choice_eq]
  rw [HelpingOn.prehelp, itreeS.unfold_iter]
  simp only [HelpingOn.prehelp_step, SRed.bind, SBRed.bind, itreeS.bind_bind,
    SRed.ret, SBRed.ret, itreeS.bind_ret_l, ITree.on_left]
  congr
  funext _
  congr
  funext _
  congr
  funext lr
  cases lr <;> rfl
