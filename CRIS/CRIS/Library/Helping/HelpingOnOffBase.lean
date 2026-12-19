/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffBaseViews
public import CRIS.Library.Helping.HelpingOnOffBaseRequests
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping simulation invariant and thread relation

Lean port of `library/helping/HelpingOnOffBase.v`.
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

open owner_phase thread_role


local notation "OwnerThread" => lmodThread «Σ»
local notation "OwnerCont" => Any.t → itree (crisE «Σ») Any.t
local notation "unitₒ" => Any.upcast (T := SchUnit) (ULift.up ())

@[rocq_alias HelpingOnOff.help_rel]
inductive help_rel :
    Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} →
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} →
      HelpThreadTag.{g} → Prop
  | help_rel_ret (ret : Any.t.{g+1}) :
      help_rel (Ret ret) (Ret ret) none
  | help_rel_eq (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
      (itr : itree (crisE.{g+1} «Σ») Any.t.{g+1}) (msk' : emask.{g+1} «Σ») :
      itr_s = ⇓cris (x <- SB.sandbox msk' itr ;; ktr_s x) →
      itr_t = ⇓cris (x <- SB.sandbox msk' itr ;; ktr_t x) →
      msk_ctx mn msk' →
      (∀ ret, itr ≠ Ret ret) →
      (∀ ret : Any.t.{g+1}, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t none
  | help_rel_job_loop (arg : SAny.t.{g}) (N : Option Namespace) (rid : Nat)
      (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg ktr_s →
      itr_t = helpee_inprogress_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg rid ktr_t →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t (some (ThreadOwner OwnerActive (rid, help_state.InProgress, (none, none))))
  | help_rel_helpee_inprogress (arg jobarg : SAny.t.{g}) (N : Option Namespace)
      (rid : Nat)
      (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg ktr_s →
      itr_t = helpee_pend_t (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn jobs N rid jobarg ktr_t →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t (some (ThreadOwner OwnerActive (rid, help_state.InProgress, (some (rid, arg, N), none))))
  | help_rel_helper_inprogress (arg : SAny.t.{g}) (N_helper N_helpee : Option Namespace)
      (rid : Nat) (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
      itr_s = ⇓cris (Tau (x <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N_helper ;;;
            Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α)
              (β := β) N_helper ;;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SchUnit.{g}) (ULift.up ())))) ;;
        ktr_s x)) →
      itr_t = helper_inprogress_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
        N_helper N_helpee arg rid ktr_t →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t (some (ThreadHelper (rid, (arg, N_helpee))))
  | help_rel_owner_helper_inprogress (arg : SAny.t.{g}) (N : Option Namespace) (rid : Nat)
      (itr_s itr_t : OwnerThread) (ktr_s ktr_t : OwnerCont) :
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg ktr_s →
      itr_t = helper_inprogress_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N N arg rid ktr_t →
      (∀ ret itr_s', itr_s' = helpee_done_owned_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn N ret ktr_s →
        help_rel itr_s' (⇓cris (ktr_t unitₒ))
          (some (ThreadOwner OwnerPrehelpResume (rid, .Done ret, (none, none))))) →
      help_rel itr_s itr_t (some (ThreadOwner OwnerPrehelpResume
        (rid, .InProgress, (none, none))))
  | help_rel_owner_foreign_helper_inprogress
      (owner_rid : Nat) (owner_state : help_state.{g}) (owner_incoming : Option help_payload.{g})
      (owner_N : Option Namespace) (owner_ktr : OwnerCont)
      (help_rid : Nat) (help_arg : SAny.t.{g}) (help_N : Option Namespace)
      (itr_s itr_s_owned itr_t : OwnerThread) (ktr_t : OwnerCont) :
      help_rid ≠ owner_rid →
      owner_helping_view (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs owner_rid owner_N owner_ktr
        owner_state owner_incoming itr_s itr_s_owned →
      itr_t = helper_inprogress_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs owner_N help_N help_arg help_rid ktr_t →
      (∀ owner_state' owner_incoming' itr_s' itr_s_owned',
        owner_helping_view (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs owner_rid owner_N owner_ktr
          owner_state' owner_incoming' itr_s' itr_s_owned' →
        help_rel itr_s_owned' (⇓cris (ktr_t unitₒ))
          (some (ThreadOwner OwnerPrehelp (owner_rid, owner_state', (owner_incoming', none))))) →
      help_rel itr_s itr_t (some (ThreadOwner OwnerPrehelpResume
        (owner_rid, owner_state, (owner_incoming, some (help_rid, help_arg, help_N)))))
  | help_rel_helpee_done (N : Option Namespace) (rid : Nat) (arg : SAny.t.{g})
      (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
      (ret : SAny.t.{g}) :
      itr_t = helpee_pend_t (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn jobs N rid arg ktr_t →
      itr_s = helpee_done_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn N ret ktr_s →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t (some (ThreadOwner OwnerActive (rid, help_state.Done ret, (none, none))))
  | help_rel_helpee_pend (N : Option Namespace) (reqid : Nat) (arg : SAny.t.{g})
      (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (k_s k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg k_s →
      itr_t = helpee_pend_t (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn jobs N reqid arg k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) none) →
      help_rel itr_s itr_t (some (ThreadOwner OwnerActive (reqid, help_state.Pend N arg, (none, none))))
  | help_rel_owner_prehelp (N : Option Namespace) (reqid : Nat) (arg : SAny.t.{g})
      (itr_s itr_t : OwnerThread) (k_s k_t : OwnerCont) :
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg k_s →
      itr_t = owner_prehelp_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) none) →
      help_rel itr_s itr_t (some (ThreadOwner OwnerPrehelp
        (reqid, .Pend N arg, (none, none))))
  | help_rel_owner_prehelp_resume (N : Option Namespace) (reqid : Nat) (arg : SAny.t.{g})
      (itr_s itr_t : OwnerThread) (k_s k_t : OwnerCont) :
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg k_s →
      itr_t = owner_prehelp_resume_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) none) →
      help_rel itr_s itr_t (some (ThreadOwner OwnerPrehelpResume
        (reqid, .Pend N arg, (none, none))))
  | help_rel_owner_prehelp_resume_inprogress (N : Option Namespace) (reqid : Nat) (arg : SAny.t.{g})
      (itr_s itr_t : OwnerThread) (k_s k_t : OwnerCont) :
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg k_s →
      itr_t = owner_prehelp_resume_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) none) →
      help_rel itr_s itr_t (some (ThreadOwner OwnerPrehelpResume
        (reqid, .InProgress, (some (reqid, arg, N), none))))
  | help_rel_owner_prehelp_resume_done (N : Option Namespace) (reqid : Nat)
      (itr_s itr_t : OwnerThread) (k_s k_t : OwnerCont) (ret : SAny.t.{g}) :
      itr_s = helpee_done_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn N ret k_s →
      itr_t = owner_prehelp_resume_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) none) →
      help_rel itr_s itr_t (some (ThreadOwner OwnerPrehelpResume
        (reqid, .Done ret, (none, none))))
  | help_rel_owner_prehelp_loop (N : Option Namespace) (reqid : Nat) (arg : SAny.t.{g})
      (itr_s itr_t : OwnerThread) (k_s k_t : OwnerCont) :
      False →
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg k_s →
      itr_t = owner_prehelp_loop_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) none) →
      help_rel itr_s itr_t (some (ThreadOwner OwnerPrehelpResume
        (reqid, .Pend N arg, (none, none))))
  | help_rel_owner_prehelp_loop_inprogress (N : Option Namespace) (reqid : Nat) (arg : SAny.t.{g})
      (itr_s itr_t : OwnerThread) (k_s k_t : OwnerCont) :
      False →
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg k_s →
      itr_t = owner_prehelp_loop_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) none) →
      help_rel itr_s itr_t (some (ThreadOwner OwnerPrehelpResume
        (reqid, .InProgress, (some (reqid, arg, N), none))))
  | help_rel_owner_prehelp_loop_done (N : Option Namespace) (reqid : Nat)
      (itr_s itr_t : OwnerThread) (k_s k_t : OwnerCont) (ret : SAny.t.{g}) :
      False →
      itr_s = helpee_done_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn N ret k_s →
      itr_t = owner_prehelp_loop_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) none) →
      help_rel itr_s itr_t (some (ThreadOwner OwnerPrehelpResume
        (reqid, .Done ret, (none, none))))
  | help_rel_owner_prehelp_loop_done_owned (N : Option Namespace) (reqid : Nat)
      (itr_s itr_t : OwnerThread) (k_s k_t : OwnerCont) (ret : SAny.t.{g}) :
      itr_s = helpee_done_owned_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn N ret k_s →
      itr_t = owner_prehelp_loop_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) none) →
      help_rel itr_s itr_t (some (ThreadOwner OwnerPrehelpResume
        (reqid, .Done ret, (none, none))))
  | help_rel_owner_prehelp_loop_owned (reqid : Nat) (N : Option Namespace) (k_s : OwnerCont)
      (owner_state : help_state.{g}) (owner_incoming : Option help_payload.{g})
      (itr_s_before itr_s itr_t : OwnerThread) (k_t : OwnerCont) :
      owner_helping_view (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs reqid N k_s owner_state owner_incoming itr_s_before itr_s →
      itr_t = owner_prehelp_loop_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) none) →
      help_rel itr_s itr_t
        (some (ThreadOwner OwnerPrehelp (reqid, owner_state, (owner_incoming, none))))
  | help_rel_owner_prehelp_help_owned (reqid : Nat) (N : Option Namespace) (k_s : OwnerCont)
      (owner_state : help_state.{g}) (owner_incoming : Option help_payload.{g})
      (itr_s_before itr_s_owned itr_s itr_t : OwnerThread) (k_t : OwnerCont) :
      owner_helping_view (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs reqid N k_s owner_state owner_incoming
        itr_s_before itr_s_owned →
      itr_s_owned = itr_s →
      itr_t = owner_prehelp_help_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) none) →
      help_rel itr_s itr_t
        (some (ThreadOwner OwnerPrehelp (reqid, owner_state, (owner_incoming, none))))
  | help_rel_call (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (ktr_t ktr_s : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
      (ctx : Mod.t.{g+1} «Σ») (rs_s rs_t : GRAUR «Σ»)
      (fn : String) (arg : Any.t.{g+1}) :
      (fname.funid fn ∈ FinMapDom.dom (Mod.fnsems (HelpingOn.t (Γ := Γ) (α := α)
        (β := β) mn jobs)) ∨
        fname.funid fn ∈ FinMapDom.dom (Mod.fnsems (SchI.t (Γ := Γ)
          («Σ» := «Σ») (α := α) (β := β)))) →
      Mod.wf ((HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs ★
          CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))) ★ ctx) →
      itr_s = (bd <- unwrapU (E := (lmodE.{g+1} (GRAUR «Σ»)))
          ((prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s) fn) ;;
        x <- bd arg ;; ⇓cris (ktr_s x)) →
      itr_t = (bd <- unwrapU (E := (lmodE.{g+1} (GRAUR «Σ»)))
          ((prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t) fn) ;;
        x <- bd arg ;; ⇓cris (ktr_t x)) →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t none
  | help_rel_inner_spawn (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (arg : Any.t.{g+1})
      (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
      itr_t = inner_spawn_pend (Γ := Γ) (α := α) (β := β) (τ := τ)
        (msk := msk) arg ktr_t →
      itr_s = inner_spawn_pend (Γ := Γ) (α := α) (β := β) (τ := τ)
        (msk := msk) arg ktr_s →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t none
  | help_rel_join (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (arg : Any.t.{g+1})
      (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
      (tid : Nat) :
      itr_t = join_pend (Γ := Γ) (α := α) (β := β) (τ := τ)
        (msk := msk) arg tid ktr_t →
      itr_s = join_pend (Γ := Γ) (α := α) (β := β) (τ := τ)
        (msk := msk) arg tid ktr_s →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t none
  | help_rel_terminate (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
      itr_s = ⇓cris (x <- ⇓sb(CFilter.msk_filter_out msk
        (msk_real (msk_scp SchI.scopes msk_true)))
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (x_ <- Sch.terminate (E := crisE.{g+1} «Σ») ;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SchUnit.{g}) (ULift.up x_)))) ;;
        ktr_s x) →
      itr_t = ⇓cris (x <- ⇓sb(CFilter.msk_filter_out msk
        (msk_real (msk_scp SchI.scopes msk_true)))
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (x_ <- Sch.terminate (E := crisE.{g+1} «Σ») ;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SchUnit.{g}) (ULift.up x_)))) ;;
        ktr_t x) →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t none

attribute [rocq_alias HelpingOnOff.help_rel_ret] help_rel.help_rel_ret
attribute [rocq_alias HelpingOnOff.help_rel_eq] help_rel.help_rel_eq
attribute [rocq_alias HelpingOnOff.help_rel_job_loop] help_rel.help_rel_job_loop
attribute [rocq_alias HelpingOnOff.help_rel_helpee_inprogress] help_rel.help_rel_helpee_inprogress
attribute [rocq_alias HelpingOnOff.help_rel_helper_inprogress] help_rel.help_rel_helper_inprogress
attribute [rocq_alias HelpingOnOff.help_rel_owner_helper_inprogress] help_rel.help_rel_owner_helper_inprogress
attribute [rocq_alias HelpingOnOff.help_rel_owner_foreign_helper_inprogress] help_rel.help_rel_owner_foreign_helper_inprogress
attribute [rocq_alias HelpingOnOff.help_rel_helpee_done] help_rel.help_rel_helpee_done
attribute [rocq_alias HelpingOnOff.help_rel_helpee_pend] help_rel.help_rel_helpee_pend
attribute [rocq_alias HelpingOnOff.help_rel_owner_prehelp] help_rel.help_rel_owner_prehelp
attribute [rocq_alias HelpingOnOff.help_rel_owner_prehelp_resume] help_rel.help_rel_owner_prehelp_resume
attribute [rocq_alias HelpingOnOff.help_rel_owner_prehelp_resume_inprogress] help_rel.help_rel_owner_prehelp_resume_inprogress
attribute [rocq_alias HelpingOnOff.help_rel_owner_prehelp_resume_done] help_rel.help_rel_owner_prehelp_resume_done
attribute [rocq_alias HelpingOnOff.help_rel_owner_prehelp_loop] help_rel.help_rel_owner_prehelp_loop
attribute [rocq_alias HelpingOnOff.help_rel_owner_prehelp_loop_inprogress] help_rel.help_rel_owner_prehelp_loop_inprogress
attribute [rocq_alias HelpingOnOff.help_rel_owner_prehelp_loop_done] help_rel.help_rel_owner_prehelp_loop_done
attribute [rocq_alias HelpingOnOff.help_rel_owner_prehelp_loop_done_owned] help_rel.help_rel_owner_prehelp_loop_done_owned
attribute [rocq_alias HelpingOnOff.help_rel_owner_prehelp_loop_owned] help_rel.help_rel_owner_prehelp_loop_owned
attribute [rocq_alias HelpingOnOff.help_rel_owner_prehelp_help_owned] help_rel.help_rel_owner_prehelp_help_owned
attribute [rocq_alias HelpingOnOff.help_rel_call] help_rel.help_rel_call
attribute [rocq_alias HelpingOnOff.help_rel_inner_spawn] help_rel.help_rel_inner_spawn
attribute [rocq_alias HelpingOnOff.help_rel_join] help_rel.help_rel_join
attribute [rocq_alias HelpingOnOff.help_rel_terminate] help_rel.help_rel_terminate

theorem help_rel_tau_of
    {ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}} :
    (∀ ret, help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) jobs (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
    ∀ ret, help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) jobs
      (⇓cris (Tau (ktr_s ret))) (⇓cris (Tau (ktr_t ret))) none := by
  intro Hkont ret
  refine help_rel.help_rel_eq
    (Γ := Γ) (α := α) (β := β) (τ := τ)
    (mn := mn) (msk := msk) (jobs := jobs)
    (itr_s := ⇓cris (Tau (ktr_s ret)))
    (itr_t := ⇓cris (Tau (ktr_t ret)))
    (ktr_s := fun _ => ktr_s ret)
    (ktr_t := fun _ => ktr_t ret)
    (itr := Tau (Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1}) ret))
    (msk' := msk_scp [] msk_true) ?_ ?_ ?_ ?_ ?_
  · simp [SBRed.tau, SBRed.ret, itreeS.bind_tau, itreeS.bind_ret_l]
  · simp [SBRed.tau, SBRed.ret, itreeS.bind_tau, itreeS.bind_ret_l]
  · constructor
    · intro k hk
      exact False.elim (by
        exact bool_decide_eq_true_1 False
          (by simpa [msk_scp, subevent_pg_cris_eq] using hk))
    · intro k v hk
      exact False.elim (by
        exact bool_decide_eq_true_1 False
          (by simpa [msk_scp, subevent_pg_cris_eq] using hk))
  · intro ret0 hret0
    have ho := congrArg observe hret0
    unfold Tau Ret at ho
    simp at ho
  · intro _
    exact Hkont ret

theorem help_lookup_set_two {current : Nat}
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (ths : thpool.{g})
    (i1 i2 : Nat)
    (src1 tgt1 src2 tgt2 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (tag1 tag2 : HelpThreadTag.{g}) :
    i1 < tl.length →
    i2 < tl.length →
    i1 ≠ i2 →
    (∀ (i : Nat) (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
        (tag : HelpThreadTag.{g}),
      tl[i]? = some ((itr_s, itr_t), tag) →
        help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) (mn := mn) (msk := msk)
          jobs itr_s itr_t tag ∧ helpTagActive current ths i tag) →
    help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) (mn := mn) (msk := msk)
      jobs src1 tgt1 tag1 →
    helpTagActive current ths i1 tag1 →
    help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) (mn := mn) (msk := msk)
      jobs src2 tgt2 tag2 →
    helpTagActive current ths i2 tag2 →
    ∀ (i : Nat) (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
        (tag : HelpThreadTag.{g}),
      ((tl.set i1 ((src1, tgt1), tag1)).set i2
        ((src2, tgt2), tag2))[i]? = some ((itr_s, itr_t), tag) →
        help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) (mn := mn) (msk := msk)
          jobs itr_s itr_t tag ∧ helpTagActive current ths i tag := by
  intro Hi1 Hi2 Hne Hlookup Hrel1 Hactive1 Hrel2 Hactive2 i itr_s itr_t tag Hget
  by_cases hi2 : i = i2
  · subst i
    have Hi2' : i2 < (tl.set i1 ((src1, tgt1), tag1)).length := by
      simpa [List.length_set] using Hi2
    rw [List.getElem?_set_self Hi2'] at Hget
    cases Hget
    exact ⟨Hrel2, Hactive2⟩
  · by_cases hi1 : i = i1
    · subst i
      rw [List.getElem?_set_ne (by intro h; exact Hne h.symm)] at Hget
      rw [List.getElem?_set_self Hi1] at Hget
      cases Hget
      exact ⟨Hrel1, Hactive1⟩
    · rw [List.getElem?_set_ne (by intro h; exact hi2 h.symm)] at Hget
      rw [List.getElem?_set_ne (by intro h; exact hi1 h.symm)] at Hget
      exact Hlookup i itr_s itr_t tag Hget

def helpingOnOffRel
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ») :
    GSimRel.{g+1,g+2,g+2} :=
  fun R_src R_tgt RR' ps pt itr_src itr_tgt =>
    ∃ hRsrc : R_src = threadRet.{g+1} «Σ»,
    ∃ hRtgt : R_tgt = threadRet.{g+1} «Σ»,
    HEq RR' RR ∧
    ∃ (res_t res_s : GRAUR «Σ») (p_s p_t : smj)
      (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat)
      (ths : thpool.{g}) (st_ctx : GMap key (Option Any.t.{g+1}))
      (reqmap : GMap Nat help_state.{g}),
      ps = p_s ∧ pt = p_t ∧
      HEq itr_src
        (@interpThread.{g+1} «Σ»
          (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ)
            mn msk jobs ctx rs_s) stid
          (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»)))
          (yieldSrcState ths mtid st_ctx, res_s)) ∧
      HEq itr_tgt
        (@interpThread.{g+1} «Σ»
          (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ)
            mn msk jobs ctx rs_t) stid
          (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»)))
          (yieldTgtState ths mtid st_ctx, res_t)) ∧
      reqmap_rel tl reqmap ∧
      (∀ (i : Nat) (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
          (no : HelpThreadTag.{g}), tl[i]? = some ((itr_s, itr_t), no) →
        help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) (mn := mn) (msk := msk)
          jobs itr_s itr_t no ∧
        thread_role_wf stid ths i no) ∧
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) => v.isSome = true)
        (yieldSrcState ths mtid st_ctx) ∧
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) => v.isSome = true)
        (yieldTgtState ths mtid st_ctx) ∧
      HelpingResources.res_rel (hhelp := hhelp) reqmap res_t res_s

theorem helpee_done_s_eq_old (N : Option Namespace) (ret : SAny.t.{g}) (ktr_s : OwnerCont) :
      helpee_done_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn N ret ktr_s = ⇓cris (Tau (x <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
            Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α)
              (β := β) N ;;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SAny.t.{g}) ret))) ;;
        ktr_s x)) := by
  simp only [helpee_done_s, SRed.bind, SRed.ret, itreeS.bind_bind]

@[rocq_alias HelpingOnOff.helpee_pending_view]
inductive helpee_pending_view (N : Option Namespace) (reqid : Nat) (arg : SAny.t.{g})
    (itr_s itr_t : OwnerThread) : Option help_payload.{g} → owner_phase → Prop
  | helpee_pending_runnable (outgoing : Option help_payload.{g}) (phase : owner_phase)
      (k_s : OwnerCont) :
      phase ≠ OwnerPrehelp →
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg k_s →
      (∀ arg' itr_s', itr_s' = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg' k_s →
        help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs itr_s' itr_t (some (ThreadOwner phase
          (reqid, .InProgress, (some (reqid, arg', N), outgoing))))) →
      (∀ ret itr_s', itr_s' = helpee_done_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn N ret k_s →
        help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs itr_s' itr_t
          (some (ThreadOwner phase (reqid, .Done ret, (none, outgoing))))) →
      helpee_pending_view N reqid arg itr_s itr_t outgoing phase
  | helpee_pending_current (k_s : OwnerCont) :
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg k_s →
      helpee_pending_view N reqid arg itr_s itr_t none OwnerPrehelp
  | helpee_pending_current_owned (k_s : OwnerCont) :
      itr_s = helpee_inprogress_owned_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg k_s →
      helpee_pending_view N reqid arg itr_s itr_t none OwnerPrehelp
  | helpee_pending_current_help :
      helpee_pending_view N reqid arg itr_s itr_t none OwnerPrehelp

attribute [rocq_alias HelpingOnOff.helpee_pending_runnable] helpee_pending_view.helpee_pending_runnable
attribute [rocq_alias HelpingOnOff.helpee_pending_current] helpee_pending_view.helpee_pending_current
attribute [rocq_alias HelpingOnOff.helpee_pending_current_owned] helpee_pending_view.helpee_pending_current_owned
attribute [rocq_alias HelpingOnOff.helpee_pending_current_help] helpee_pending_view.helpee_pending_current_help

@[rocq_alias HelpingOnOff.help_rel_helpee_pending_steps]
theorem help_rel_helpee_pending_steps (phase : owner_phase) (N : Option Namespace)
    (reqid : Nat) (arg : SAny.t.{g}) (incoming outgoing : Option help_payload.{g})
    (itr_s itr_t : OwnerThread) :
    help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs itr_s itr_t
      (some (ThreadOwner phase (reqid, .Pend N arg, (incoming, outgoing)))) →
    incoming = none ∧ helpee_pending_view (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs N reqid arg itr_s itr_t outgoing phase := by
  intro h
  cases h with
  | help_rel_helpee_pend _ _ arg _ _ ks kt hs ht hk =>
      refine ⟨rfl, ?_⟩
      refine .helpee_pending_runnable _ _ ks (by intro he; cases he) hs ?_ ?_
      · intro a t h
        exact .help_rel_helpee_inprogress a arg N reqid t _ ks kt h ht hk
      · intro ret t h
        exact .help_rel_helpee_done N reqid arg t _ ks kt ret ht h hk
  | help_rel_owner_foreign_helper_inprogress _ _ _ _ ks hr ha hn _ _ _ kt hne hv ht hk =>
      cases hv
      refine ⟨rfl, ?_⟩
      refine .helpee_pending_runnable _ _ ks (by intro he; cases he) rfl ?_ ?_
      · intro a t h
        subst t
        exact .help_rel_owner_foreign_helper_inprogress _ _ _ _ ks hr ha hn _ _ _ kt
          hne (.owner_helping_inprogress a) ht hk
      · intro ret t h
        subst t
        exact .help_rel_owner_foreign_helper_inprogress _ _ _ _ ks hr ha hn _ _ _ kt
          hne (.owner_helping_done ret) ht hk
  | help_rel_owner_prehelp_resume _ _ _ _ _ ks kt hs ht hk =>
      refine ⟨rfl, ?_⟩
      refine .helpee_pending_runnable _ _ ks (by intro he; cases he) hs ?_ ?_
      · intro a t h
        exact .help_rel_owner_prehelp_resume_inprogress N reqid a t _ ks kt h ht hk
      · intro ret t h
        exact .help_rel_owner_prehelp_resume_done N reqid t _ ks kt ret h ht hk
  | help_rel_owner_prehelp_loop => contradiction
  | help_rel_owner_prehelp_loop_owned _ _ ks _ _ _ _ _ _ hv _ _ =>
      cases hv
      refine ⟨rfl, ?_⟩
      exact .helpee_pending_current_owned ks rfl
  | help_rel_owner_prehelp_help_owned _ _ ks _ _ _ _ _ _ _ hv _ _ _ =>
      cases hv
      refine ⟨rfl, ?_⟩
      exact .helpee_pending_current_help
  | help_rel_owner_prehelp _ _ _ _ _ ks kt hs ht hk =>
      exact ⟨rfl, .helpee_pending_current ks hs⟩

@[rocq_alias HelpingOnOff.helpee_incoming_view]
inductive helpee_incoming_view (N : Option Namespace) (reqid : Nat) (arg : SAny.t.{g})
    (itr_s itr_t : OwnerThread) : Option help_payload.{g} → owner_phase → Prop
  | helpee_incoming_runnable (outgoing : Option help_payload.{g}) (phase : owner_phase)
      (k_s : OwnerCont) :
      phase ≠ OwnerPrehelp →
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg k_s →
      (∀ arg' itr_s', itr_s' = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg' k_s →
        help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs itr_s' itr_t (some (ThreadOwner phase
          (reqid, .InProgress, (some (reqid, arg', N), outgoing))))) →
      (∀ ret itr_s', itr_s' = helpee_done_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn N ret k_s →
        help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs itr_s' itr_t
          (some (ThreadOwner phase (reqid, .Done ret, (none, outgoing))))) →
      helpee_incoming_view N reqid arg itr_s itr_t outgoing phase
  | helpee_incoming_current_owned (k_s : OwnerCont) :
      itr_s = helpee_inprogress_owned_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg k_s →
      helpee_incoming_view N reqid arg itr_s itr_t none OwnerPrehelp
  | helpee_incoming_current_help :
      helpee_incoming_view N reqid arg itr_s itr_t none OwnerPrehelp

attribute [rocq_alias HelpingOnOff.helpee_incoming_runnable] helpee_incoming_view.helpee_incoming_runnable
attribute [rocq_alias HelpingOnOff.helpee_incoming_current_owned] helpee_incoming_view.helpee_incoming_current_owned
attribute [rocq_alias HelpingOnOff.helpee_incoming_current_help] helpee_incoming_view.helpee_incoming_current_help

@[rocq_alias HelpingOnOff.help_rel_helpee_incoming_steps]
theorem help_rel_helpee_incoming_steps (phase : owner_phase) (N : Option Namespace)
    (reqid : Nat) (arg : SAny.t.{g}) (outgoing : Option help_payload.{g})
    (itr_s itr_t : OwnerThread) :
    help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs itr_s itr_t
      (some (ThreadOwner phase (reqid, .InProgress, (some (reqid, arg, N), outgoing)))) →
    helpee_incoming_view (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs N reqid arg itr_s itr_t outgoing phase := by
  intro h
  cases h with
  | help_rel_helpee_inprogress _ jobarg _ _ _ _ ks kt hs ht hk =>
      refine .helpee_incoming_runnable _ _ ks (by intro he; cases he) hs ?_ ?_
      · intro a t h
        exact .help_rel_helpee_inprogress a jobarg N reqid t _ ks kt h ht hk
      · intro ret t h
        exact .help_rel_helpee_done N reqid jobarg t _ ks kt ret ht h hk
  | help_rel_owner_foreign_helper_inprogress _ _ _ _ ks hr ha hn _ _ _ kt hne hv ht hk =>
      cases hv
      refine .helpee_incoming_runnable _ _ ks (by intro he; cases he) rfl ?_ ?_
      · intro a t h
        subst t
        exact .help_rel_owner_foreign_helper_inprogress _ _ _ _ ks hr ha hn _ _ _ kt
          hne (.owner_helping_inprogress a) ht hk
      · intro ret t h
        subst t
        exact .help_rel_owner_foreign_helper_inprogress _ _ _ _ ks hr ha hn _ _ _ kt
          hne (.owner_helping_done ret) ht hk
  | help_rel_owner_prehelp_resume_inprogress _ _ _ _ _ ks kt hs ht hk =>
      refine .helpee_incoming_runnable _ _ ks (by intro he; cases he) hs ?_ ?_
      · intro a t h
        exact .help_rel_owner_prehelp_resume_inprogress N reqid a t _ ks kt h ht hk
      · intro ret t h
        exact .help_rel_owner_prehelp_resume_done N reqid t _ ks kt ret h ht hk
  | help_rel_owner_prehelp_loop_inprogress => contradiction
  | help_rel_owner_prehelp_loop_owned _ _ ks _ _ _ _ _ _ hv _ _ =>
      cases hv
      exact .helpee_incoming_current_owned ks rfl
  | help_rel_owner_prehelp_help_owned _ _ ks _ _ _ _ _ _ _ hv _ _ _ =>
      cases hv
      exact .helpee_incoming_current_help

@[rocq_alias HelpingOnOff.helping_onoff_wf_src]
theorem helping_onoff_wf_src (ctx : Mod.t.{g+1} «Σ») :
    Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
      Mod.wf (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) :=
  wf_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx

@[rocq_alias HelpingOnOff.helping_gsim_rel]
abbrev helping_gsim_rel := GSimRel.{g+1,g+2,g+2}

@[rocq_alias HelpingOnOff.helping_sim_inv]
def helping_sim_inv (rt rs : GRAUR «Σ»)
    (st_src st_tgt : GMap key (Option Any.t.{g+1}))
    (tp_src tp_tgt : thsState.{g+1} «Σ») : Prop :=
  ∃ (tl : HelpThreads «Σ») (mtid stid : Nat) (ths : thpool.{g})
      (st_ctx : GMap key (Option Any.t.{g+1})) (reqmap : GMap Nat help_state.{g}),
    st_src = yieldSrcState ths mtid st_ctx ∧
    st_tgt = yieldTgtState ths mtid st_ctx ∧
    tp_src = (stid, tl.map (fun x => x.1.1)) ∧
    tp_tgt = (stid, tl.map (fun x => x.1.2)) ∧
    reqmap_rel tl reqmap ∧
    (∀ (i : Nat) itr_s itr_t no, tl[i]? = some ((itr_s, itr_t), no) →
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs itr_s itr_t no ∧ thread_role_wf stid ths i no) ∧
    FinMap.map_Forall (fun _ v => v.isSome = true) st_src ∧
    FinMap.map_Forall (fun _ v => v.isSome = true) st_tgt ∧
    HelpingResources.res_rel (hhelp := hhelp) reqmap rt rs

@[rocq_alias HelpingOnOff.helping_sim_coind]
def helping_sim_coind (ctx : Mod.t.{g+1} «Σ») (r : helping_gsim_rel.{g})
    (rt rs : GRAUR «Σ») (st_src st_tgt : GMap key (Option Any.t.{g+1}))
    (tp_src tp_tgt : thsState.{g+1} «Σ») (f_t f_s : smj) : Prop :=
  r (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
    (fun r_s r_t => r_s.2 = r_t.2) f_s f_t
    (interpThread (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs) tp_src.1 tp_src.2 (st_src, rs))
    (interpThread (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rt) tp_tgt.1 tp_tgt.2 (st_tgt, rt))

@[rocq_alias HelpingOnOff.helping_sim_goal]
def helping_sim_goal (ctx : Mod.t.{g+1} «Σ») (r : helping_gsim_rel.{g})
    (rt rs : GRAUR «Σ») (st_src st_tgt : GMap key (Option Any.t.{g+1}))
    (tp_src tp_tgt : thsState.{g+1} «Σ») (f_t f_s : smj) : Prop :=
  helping_sim_coind (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx
    (gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 r)
    rt rs st_src st_tgt tp_src tp_tgt f_t f_s

theorem prog_s_res (ctx : Mod.t.{g+1} «Σ») (rs₀ rs : GRAUR «Σ») :
    prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs₀ = prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs := rfl

theorem prog_t_res (ctx : Mod.t.{g+1} «Σ») (rt₀ rt : GRAUR «Σ») :
    prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rt₀ = prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rt := rfl

/-- The heterogeneous Paco relation packages exactly the Rocq invariant.
Only the state component of a local module depends on the initial resource. -/
theorem helping_sim_coind_iff (ctx : Mod.t.{g+1} «Σ») (rt₀ rs₀ : GRAUR «Σ»)
    (r : helping_gsim_rel.{g}) :
    (helpingOnOffRel (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs (fun x y => x.2 = y.2) ctx rt₀ rs₀ <7= r) ↔
    ∀ rt rs s t ts tt ft fs, helping_sim_inv (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs rt rs s t ts tt →
      helping_sim_coind (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx r rt rs s t ts tt ft fs := by
  constructor
  · intro cih rt rs s t ts tt ft fs inv
    obtain ⟨tl, mtid, stid, ths, st_ctx, reqmap, rfl, rfl, rfl, rfl,
      hr, hl, hs, ht, hres⟩ := inv
    unfold helping_sim_coind
    rw [prog_s_res (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs rs₀, prog_t_res (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rt rt₀]
    apply cih
    exact ⟨rfl, rfl, HEq.rfl, rt, rs, fs, ft, tl, mtid, stid, ths, st_ctx, reqmap,
      rfl, rfl, HEq.rfl, HEq.rfl, hr, hl, hs, ht, hres⟩
  · intro cih R_s R_t RR ps pt itr_src itr_tgt rel
    obtain ⟨hRsrc, hRtgt, hRR, rt, rs, fs, ft, tl, mtid, stid, ths, st_ctx, reqmap,
      hps, hpt, hsrc, htgt, hr, hl, hs, ht, hres⟩ := rel
    cases hRsrc
    cases hRtgt
    cases hRR
    cases hps
    cases hpt
    cases hsrc
    cases htgt
    have co := cih rt rs (yieldSrcState ths mtid st_ctx) (yieldTgtState ths mtid st_ctx)
      (stid, tl.map (fun x => x.1.1)) (stid, tl.map (fun x => x.1.2)) pt ps
      ⟨tl, mtid, stid, ths, st_ctx, reqmap, rfl, rfl, rfl, rfl, hr, hl, hs, ht, hres⟩
    unfold helping_sim_coind at co
    rw [prog_s_res (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs rs₀, prog_t_res (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rt rt₀] at co
    exact co

end HelpingOnOff

end
end CRIS
