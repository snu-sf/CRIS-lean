/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofPrehelpChoice
public import CRIS.Library.Helping.HelpingOnOffproofPending
public import CRIS.Library.Helping.HelpingOnOffproofBeingHelped
public import CRIS.Library.Helping.HelpingOnOffproofDone
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off request owner

The prehelp loop and resume cases in `library/helping/HelpingOnOffOwner.v`.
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
local notation "afterYieldₒ" =>
  prehelpAfterYield (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "afterAgainₒ" =>
  prehelpAfterAgain (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "afterSelectₒ" =>
  prehelpAfterSelect (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "viewₒ" => owner_helping_view (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "resumeₒ" =>
  owner_prehelp_resume_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "loopₒ" =>
  owner_prehelp_loop_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "helpₒ" =>
  owner_prehelp_help_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "relationₒ" =>
  help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) (mn := mn) (msk := msk) jobs

private def ownerBefore (N : Option Namespace) (k : itree Eₒ Any.t.{g+1}) : OwnerThread :=
  letI : concGS «Σ» := concₒ
  ⇓cris (Tau (⇓sb(mskₒ) (assumeₒ N ;;; transₒ (yieldₒ N)) ;;; k))

private def ownerYield (N : Option Namespace) (k : itree Eₒ Any.t.{g+1}) : itree Eₒ Any.t.{g+1} :=
  letI : concGS «Σ» := concₒ
  ⇓sb(mskₒ) (transₒ (yieldₒ N)) ;;; k

local notation "beforeₒ" => ownerBefore (Γ := Γ) (α := α) (β := β) (τ := τ) mn
local notation "ownedₒ" => ownerYield (Γ := Γ) (α := α) (β := β) (τ := τ) mn

private theorem owner_helping_view_yield (rid : Nat) (N : Option Namespace)
    (k_s : OwnerCont) (st : help_state.{g}) (incoming : Option help_payload.{g})
    (before owned : OwnerThread)
    (Hview : viewₒ rid N k_s st incoming before owned) :
    ∃ tail : itree Eₒ Any.t.{g+1},
      before = beforeₒ N tail ∧ owned = ⇓cris (ownedₒ N tail) := by
  obtain ⟨A, itr, k, hbefore, howned, _⟩ :=
    owner_helping_view_unfold mn jobs rid N k_s st incoming before owned Hview
  refine ⟨(x <- ⇓sb(mskₒ) (transₒ itr) ;; k x), ?_, ?_⟩
  · simp only [hbefore, ownerBefore, SRed.bind, SBRed.bind, itreeS.bind_bind]
  · rw [howned, crisTrans_tau]
    exact (interp_sandbox_yield_namespace_bind (Γ := Γ) (α := α) (β := β)
      (τ := τ) mn N itr k).symm

theorem owner_prehelp_fresh (N : Option Namespace) (rid : Nat) (k_t : OwnerCont) :
    owner_prehelp_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N rid k_t =
      resumeₒ N rid k_t := by
  rw [owner_prehelp_t, owner_prehelp_resume_choice]
  simp only [SBRed.bind, itreeS.bind_bind, prehelp_yield_choice (τ := τ)]

private theorem owner_prehelp_loop_start (N : Option Namespace) (rid : Nat) (k_t : OwnerCont) :
    loopₒ N rid k_t = ⇓cris (Tau (Tau (ownedₒ N (afterYieldₒ N rid k_t)))) := by
  rw [owner_prehelp_loop_t, ownerYield]
  simp only [SRed.tau, SBRed.tau, itreeS.bind_tau, prehelp_yield_choice (τ := τ)]

private theorem owner_helping_view_resume (rid : Nat) (N : Option Namespace)
    (k_s k_t : OwnerCont) (st : help_state.{g}) (incoming : Option help_payload.{g})
    (before owned : OwnerThread)
    (Hview : viewₒ rid N k_s st incoming before owned)
    (Hkont : ∀ ret, relationₒ (⇓cris (k_s ret)) (⇓cris (k_t ret)) none) :
    relationₒ before (resumeₒ N rid k_t)
      (some (ThreadOwner OwnerPrehelpResume (rid, st, (incoming, none)))) := by
  cases Hview with
  | owner_helping_pend arg =>
      exact .help_rel_owner_prehelp_resume N rid arg _ _ k_s k_t rfl rfl Hkont
  | owner_helping_inprogress arg =>
      exact .help_rel_owner_prehelp_resume_inprogress N rid arg _ _ k_s k_t rfl rfl Hkont
  | owner_helping_done ret =>
      exact .help_rel_owner_prehelp_resume_done N rid _ _ k_s k_t ret rfl rfl Hkont

private theorem owner_set_unchanged {A : Type u} (xs : List A) {i : Nat} {x : A}
    (h : xs[i]? = some x) : xs.set i x = xs := by
  apply List.ext_getElem?
  intro j
  by_cases e : i = j
  · subst j
    exact (List.getElem?_set_self (Iris.Std.List.lookup_lt_Some h)).trans h.symm
  · exact List.getElem?_set_ne e

private theorem owner_job_after_yield (N : Option Namespace) (arg : SAny.t.{g})
    (k_s : OwnerCont) :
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
    helpee_inprogress_owned_s (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn jobs N arg k_s = ⇓cris (ownedₒ N afterYield_s) := by
  simp only [helpee_inprogress_owned_s, ownerYield, HelpingOn.scopes, HelpingOff.scopes,
    owner_helping_job_itr, owner_helping_job_k, yield_namespace_tau_step,
    SRed.bind, SBRed.bind, SRed.ret, SBRed.ret, itreeS.bind_bind, itreeS.bind_ret_l]
  rfl

private theorem owner_done_after_yield (N : Option Namespace) (ret : SAny.t.{g})
    (k_s : OwnerCont) :
    let afterYield_s :
        Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
      x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (Ret (E := crisE.{g+1} «Σ»)
            (R := Any.t.{g+1})
            (Any.upcast (T := SAny.t.{g}) ret))) ;;
      k_s x
    helpee_done_owned_s (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn N ret k_s = ⇓cris (ownedₒ N afterYield_s) := by
  simp only [helpee_done_owned_s, ownerYield, HelpingOn.scopes, HelpingOff.scopes,
    SRed.bind, SBRed.bind, SRed.ret, SBRed.ret, itreeS.bind_bind, itreeS.bind_ret_l]

section OwnerPrehelp

variable (rr : GSimRel.{g+1,g+2,g+2})
variable (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
variable (WF : Mod.wf
  (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
variable (WFS : Mod.wf
  (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
variable (tl : HelpThreads «Σ») (mtid stid : Nat) (ths : thpool.{g})
variable (st_ctx : GMap key (Option Any.t.{g+1}))
variable (reqmap : GMap Nat help_state.{g})
variable (itr_s itr_t : lmodThread.{g+1} «Σ») (phase : owner_phase)
variable (rid : Nat) (N : Option Namespace) (k_s k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
variable (st : help_state.{g}) (incoming : Option help_payload.{g})
variable (before owned : lmodThread.{g+1} «Σ»)

local notation "RRₒ" =>
  (fun ret_src ret_tgt : threadRet «Σ» => Prod.snd ret_src = Prod.snd ret_tgt)
local notation "srcₒ" => (List.map (fun x : HelpThreadPair («Σ» := «Σ») =>
  (Prod.fst (Prod.fst x) : lmodThread «Σ»)) tl)
local notation "tgtₒ" => (List.map (fun x : HelpThreadPair («Σ» := «Σ») =>
  (Prod.snd (Prod.fst x) : lmodThread «Σ»)) tl)
local notation "progSₒ" =>
  prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s
local notation "progTₒ" =>
  prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t
local notation "privₒ" =>
  (iprop(HelpingResources.HelpAuth reqmap ∗ HelpingResources.HelpRun reqmap) : iProp «Σ»)

variable (HCIH : helpingOnOffRel (Γ := Γ) (α := α) (β := β) (τ := τ)
  (mn := mn) (msk := msk) (jobs := jobs) (fun x y : threadRet.{g+1} «Σ» => x.2 = y.2) ctx rs_t rs_s <7= rr)
variable (Hstid_cur_length : stid < tl.length)
variable (Hlookup : ∀ (i : Nat) (s t : lmodThread.{g+1} «Σ») (tag : HelpThreadTag.{g}),
  tl[i]? = some ((s, t), tag) → help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
    (mn := mn) (msk := msk) jobs s t tag ∧ thread_role_wf stid ths i tag)
variable (Hst_src : FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
  v.isSome = true) (yieldSrcState ths mtid st_ctx))
variable (Hst_tgt : FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
  v.isSome = true) (yieldTgtState ths mtid st_ctx))
variable (Htl : tl[stid]? =
  some ((itr_s, itr_t), some (ThreadOwner phase (rid, st, (incoming, none)))))
variable (Hreqmap : reqmap_rel tl reqmap)
variable (Hview : owner_helping_view (Γ := Γ) (α := α) (β := β) (τ := τ)
  mn jobs rid N k_s st incoming before owned)
variable (Hkont : ∀ ret : Any.t.{g+1}, help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
  (mn := mn) (msk := msk) jobs (⇓cris (k_s ret)) (⇓cris (k_t ret)) none)

include WF WFS HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt Htl Hreqmap Hview Hkont

private theorem owner_prehelp_choice (rt rs : GRAUR «Σ»)
    (Hres : HelpingResources.res_rel (hhelp := hhelp) reqmap rt rs) :
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RRₒ smj_top smj_top
      (interpThread progSₒ stid ((srcₒ).set stid owned)
        (yieldSrcState ths mtid st_ctx, rs))
      (interpThread progTₒ stid ((tgtₒ).set stid (⇓cris (afterYieldₒ N rid k_t)))
        (yieldTgtState ths mtid st_ctx, rt)) := by
  have ht : stid < (tgtₒ).length := by simpa using Hstid_cur_length
  refine gsim_Choose_tgt (ULift.{g+2,0} Bool) (k := afterAgainₒ N rid k_t)
    (List.getElem?_set_self ht) ?_
  rintro ⟨again⟩
  rw [List.set_set]
  cases again with
  | true =>
      refine gsim_Choose_tgt (ULift.{g+2,0} Bool) (k := afterSelectₒ N rid k_t)
        (List.getElem?_set_self ht) ?_
      rintro ⟨selected⟩
      rw [List.set_set]
      let next := ⇓cris (afterSelectₒ N rid k_t (ULift.up selected))
      refine helping_onoff_continue_tag_active mn msk jobs rr ctx rs_t rs_s
        tl mtid stid ths st_ctx HCIH Hstid_cur_length Hlookup Hst_src rt rs reqmap
        Hres Hst_tgt owned next (some (ThreadOwner OwnerPrehelp
          (rid, st, (incoming, none)))) ?_ ?_ mtid stid ⟨rfl, trivial⟩
      · cases selected with
        | true =>
            exact .help_rel_owner_prehelp_help_owned rid N k_s st incoming before owned
              owned _ k_t Hview rfl rfl Hkont
        | false =>
            exact .help_rel_owner_prehelp_loop_owned rid N k_s st incoming before owned
              _ k_t Hview rfl Hkont
      · exact reqmap_rel_owner_phase tl reqmap stid _ _ phase OwnerPrehelp _ Htl Hreqmap
  | false =>
      -- A final prehelp yield exposes exactly the same try_run as an active owner.
      cases Hview with
      | owner_helping_pend arg =>
          rw [owner_job_after_yield]
          exact helping_onoff_try_run_pending mn msk jobs rr ctx rs_t rs_s WF WFS rt rs tl
              mtid stid ths st_ctx reqmap itr_s itr_t phase N rid arg k_s k_t HCIH
              Hstid_cur_length Hlookup Hst_src Hst_tgt Hres.1 Hres.2 Htl Hreqmap Hkont
      | owner_helping_inprogress arg =>
          rw [owner_job_after_yield]
          exact helping_onoff_try_run_incoming mn msk jobs rr ctx rs_t rs_s WF WFS rt rs tl
              mtid stid ths st_ctx reqmap itr_s itr_t phase N rid arg k_s k_t HCIH
              Hstid_cur_length Hlookup Hst_src Hst_tgt Hres.1 Hres.2 Htl Hreqmap Hkont
      | owner_helping_done ret =>
          rw [owner_done_after_yield]
          exact helping_onoff_try_run_done mn msk jobs rr ctx rs_t rs_s WF WFS rt rs tl
              mtid stid ths st_ctx reqmap itr_s itr_t phase N rid ret k_s k_t HCIH
              Hstid_cur_length Hlookup Hst_src Hst_tgt Hres.1 Hres.2 Htl Hreqmap Hkont

private theorem owner_prehelp_yield (tail : itree Eₒ Any.t.{g+1})
    (Hbefore : before = beforeₒ N tail)
    (Howned : owned = ⇓cris (ownedₒ N tail))
    (p_s : smj) (rt rs : GRAUR «Σ»)
    (Hres : HelpingResources.res_rel (hhelp := hhelp) reqmap rt rs) :
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RRₒ p_s smj_top
      (interpThread progSₒ stid ((srcₒ).set stid owned)
        (yieldSrcState ths mtid st_ctx, rs))
      (interpThread progTₒ stid ((tgtₒ).set stid (⇓cris (ownedₒ N (afterYieldₒ N rid k_t))))
        (yieldTgtState ths mtid st_ctx, rt)) := by
  have hs : stid < (srcₒ).length := by simpa using Hstid_cur_length
  have ht : stid < (tgtₒ).length := by simpa using Hstid_cur_length
  refine gsim_Yield_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs privₒ N
    RRₒ p_s smj_top stid stid _ _ (HelpingOn.scopes mn) tail (afterYieldₒ N rid k_t)
    ctx st_ctx rs_t rs_s ths mtid mtid rt rs WFS WF Hst_src Hst_tgt Hres.1 Hres.2 ?_ ?_ ?_ ?_
  · rw [List.getElem?_set_self hs, Howned]
    rfl
  · exact List.getElem?_set_self ht
  · rw [List.set_set, List.set_set]
    have Hchoice := owner_prehelp_choice mn msk jobs rr ctx rs_t rs_s WF WFS tl mtid stid ths
      st_ctx reqmap itr_s itr_t phase rid N k_s k_t st incoming before owned
      HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt Htl Hreqmap Hview Hkont rt rs Hres
    rw [Howned] at Hchoice
    exact Hchoice
  · intro Hmtid
    refine ⟨Hmtid, ?_⟩
    intro mtid' stid' Hmtid'
    refine ⟨mtid', stid', Hmtid', ?_⟩
    intro rt' rs' Hrs' Hr'
    rw [List.set_set, List.set_set]
    have Hresume := owner_helping_view_resume mn msk jobs rid N k_s k_t st incoming
      before owned Hview Hkont
    have Hwf : thread_role_wf stid' ths stid
        (some (ThreadOwner OwnerPrehelpResume (rid, st, (incoming, none)))) := by
      rw [List.getElem?_map] at Hmtid
      obtain ⟨⟨i, ro⟩, Hget, rfl⟩ := Option.map_eq_some_iff.mp Hmtid
      cases Hview with
      | owner_helping_pend _ | owner_helping_inprogress _ => exact ⟨mtid, ro, Hget⟩
      | owner_helping_done _ => trivial
    have Hnext := helping_onoff_continue_tag_active mn msk jobs rr ctx rs_t rs_s
      tl mtid stid ths st_ctx HCIH Hstid_cur_length Hlookup Hst_src rt' rs' reqmap
      ⟨Hrs', Hr'⟩ Hst_tgt before (resumeₒ N rid k_t)
      (some (ThreadOwner OwnerPrehelpResume (rid, st, (incoming, none)))) Hresume
      (reqmap_rel_owner_phase tl reqmap stid _ _ phase OwnerPrehelpResume _ Htl Hreqmap)
      mtid' stid' Hwf
    rw [Hbefore, owner_prehelp_resume_choice] at Hnext
    exact Hnext

/-- All owner states that enter or resume prehelp share one yield. The loop case
already owns the namespace. A fresh or resumed client first assumes it. -/
theorem helping_onoff_case_owner_prehelp (ps pt : smj) (rt rs : GRAUR «Σ»)
    (Hres : HelpingResources.res_rel (hhelp := hhelp) reqmap rt rs)
    (Htid_src : (srcₒ)[stid]? = some itr_s)
    (Htid_tgt : (tgtₒ)[stid]? = some itr_t)
    (Hentry : (itr_s = before ∧ itr_t = resumeₒ N rid k_t) ∨
      (itr_s = owned ∧ itr_t = loopₒ N rid k_t)) :
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RRₒ ps pt
      (interpThread progSₒ stid srcₒ (yieldSrcState ths mtid st_ctx, rs))
      (interpThread progTₒ stid tgtₒ (yieldTgtState ths mtid st_ctx, rt)) := by
  have hs : stid < (srcₒ).length := by simpa using Hstid_cur_length
  have ht : stid < (tgtₒ).length := by simpa using Hstid_cur_length
  obtain ⟨tail, Hbefore, Howned⟩ := owner_helping_view_yield mn jobs rid N k_s st incoming
    before owned Hview
  have Hyield := owner_prehelp_yield mn msk jobs rr ctx rs_t rs_s WF WFS tl mtid stid ths
    st_ctx reqmap itr_s itr_t phase rid N k_s k_t st incoming before owned
    HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt Htl Hreqmap Hview Hkont tail Hbefore Howned
  rcases Hentry with ⟨Hsrc, Htgt⟩ | ⟨Hsrc, Htgt⟩
  · rw [Hsrc, Hbefore, ownerBefore] at Htid_src
    rw [Htgt, owner_prehelp_resume_choice] at Htid_tgt
    refine gsim_tau_src Htid_src ?_
    refine gsim_tau_tgt Htid_tgt ?_
    refine gsim_option_Assume_both_view (Γ := Γ) (α := α) (β := β) (τ := τ)
      privₒ N RRₒ smj_top smj_top _ _ progSₒ progTₒ stid stid _ _
      (HelpingOn.scopes mn) (fun _ => ownedₒ N tail)
      (fun _ => ownedₒ N (afterYieldₒ N rid k_t)) rt rs ?_ ?_ Hres.1 Hres.2 ?_
    · rw [List.getElem?_set_self hs]
      simp only [ownerYield, SBRed.bind, itreeS.bind_bind]
    · rw [List.getElem?_set_self ht]
      simp only [ownerYield, SBRed.bind, itreeS.bind_bind]
    · intro rt' rs' Hrs' Hr'
      rw [List.set_set, List.set_set, ← Howned]
      exact Hyield smj_top rt' rs' ⟨Hrs', Hr'⟩
  · rw [Hsrc] at Htid_src
    rw [Htgt, owner_prehelp_loop_start] at Htid_tgt
    refine gsim_tau_tgt Htid_tgt ?_
    refine gsim_tau_tgt (List.getElem?_set_self ht) ?_
    have Hstep := Hyield ps rt rs Hres
    rw [owner_set_unchanged _ Htid_src] at Hstep
    rw [List.set_set]
    exact Hstep

end OwnerPrehelp

end HelpingOnOff

end
end CRIS
