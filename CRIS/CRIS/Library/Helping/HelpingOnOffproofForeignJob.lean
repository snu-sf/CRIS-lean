/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffBaseViews
public meta import Iris.Std.RocqPorting
@[expose] public section

/-! # Running a foreign job during prehelp

The two branches in `HelpingOnOffOwner.v` share the scheduler switch, the job loop,
and the publication of the result. Their callbacks update different thread roles.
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
namespace ForeignJob

universe g
universe r

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α]
variable [hcris : crisG Γ «Σ» α β τ] [hsch : schGS Γ «Σ» α]
variable [hhelp : helpingGS.{g} «Σ»]

variable (mn : String) (msk : GSet String)
variable (jobs : SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g}))



open HelpingOnOffAux HelpingResources HelpingAux

local notation "Eₒ" => crisE «Σ»
abbrev cont («Σ» : GRA.{g+2}) := Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}
local notation "Cont" => cont «Σ»
abbrev body («Σ» : GRA.{g+2}) := itree (crisE.{g+1} «Σ») Any.t.{g+1}
local notation "Body" => body «Σ»
local notation "Thread" => lmodThread «Σ»
local notation "unitₒ" => Any.upcast (T := SchUnit) (ULift.up ())
local notation "specₒ" => (∅ : specmap «Σ»)
local notation "maskₒ" => msk_scp (HelpingOn.scopes mn) msk_true
local notation "transₒ" => SModTr.trans (Γ := Γ) (α := α) (β := β) specₒ
local notation "assumeₒ" => option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
local notation "guaranteeₒ" => option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
local notation "yieldₒ" => Sch.yield_namespace (E := Eₒ) («Σ» := «Σ») (α := α) (β := β)
local notation "concₒ" => concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
local notation "retEq" => (fun x y : threadRet «Σ» => Prod.snd x = Prod.snd y)
local notation "sim" => gpaco7 (@_gsim) (cpn7 (@_gsim)) Bot7

/-- The owner runs on the target while its helpee runs on the source. -/
structure Context where
  ctx : Mod.t.{g+1} «Σ»
  rs_t : GRAUR «Σ»
  rs_s : GRAUR «Σ»
  ths : thpool.{g}
  st : GMap key (Option Any.t.{g+1})
  mtid : Nat
  tid : Nat
  mtid' : Nat
  tid' : Nat
  N : Option Namespace
  N' : Option Namespace
  rid : Nat
  reqmap : GMap Nat help_state.{g}
  tp_s : List Thread
  tp_t : List Thread
  owner : Body
  target : Cont
  client : Cont

variable (C : Context («Σ» := «Σ»))

local notation "progS" => prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs (Context.ctx C) (Context.rs_s C)
local notation "progT" => prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs (Context.ctx C) (Context.rs_t C)
local notation "mainS" => yieldSrcState (Context.ths C) (Context.mtid C) (Context.st C)
local notation "mainT" => yieldTgtState (Context.ths C) (Context.mtid C) (Context.st C)
local notation "otherS" => yieldSrcState (Context.ths C) (Context.mtid' C) (Context.st C)
local notation "priv" => (iprop(HelpAuth (hhelp := hhelp) (Context.reqmap C) ∗ HelpRun (Context.reqmap C)) : iProp «Σ»)
local notation "wf" => FinMap.map_Forall (fun _ (v : Option Any.t) => Option.isSome v = true)

/-- The first target thread following the claim of a pending request. -/
def start_t (N N' : Option Namespace) (rid : Nat) (arg : SAny.t.{g}) (k : Cont) : Body :=
  letI : concGS «Σ» := concₒ
  x <- ⇓sb(maskₒ) (transₒ (guaranteeₒ N ;;; assumeₒ N' ;;;
    ret <- ITree.iter (fun arg => yieldₒ N' ;;;
      SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg)) arg ;;
    guaranteeₒ N' ;;; assumeₒ N ;;;
    trigger (E := agE.{g+1} «Σ») (F := Eₒ) EventUnit.{g+1} (agE.Assume (HelpDone rid ret)) ;;;
    Ret (E := Eₒ) (R := Any.t.{g+1}) unitₒ)) ;;
  k x

def owned_s (N : Option Namespace) (k : Body) : Thread :=
  letI : concGS «Σ» := concₒ
  ⇓cris (⇓sb(maskₒ) (transₒ (yieldₒ N)) ;;; k)

def waiting_s (N : Option Namespace) (k : Body) : Thread :=
  letI : concGS «Σ» := concₒ
  ⇓cris (Tau (⇓sb(maskₒ) (assumeₒ N ;;; transₒ (yieldₒ N)) ;;; k))

local notation "waitS" => waiting_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn
local notation "ownedS" => owned_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn
local notation "startT" => start_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "helpT" => helper_inprogress_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "workS" => helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "doneS" => helpee_done_s (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
local notation "doneT" => (⇓cris ((Context.target C) unitₒ))

def finish (rr : GSimRel.{g+1,g+2,g+2}) : Prop :=
  ∀ (ro : Option SAny.t.{g}), C.ths[C.mtid]? = some (C.tid, ro) →
    ∀ (ret : SAny.t.{g}) (rt rs : GRAUR «Σ»),
      res_rel (hhelp := hhelp) (PartialMap.insert C.reqmap C.rid (.Done ret)) rt rs →
      sim rr (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») retEq smj_top smj_top
        (interpThread progS C.tid
          ((C.tp_s.set C.tid' (doneS C.N' ret C.client)).set C.tid (ownedS C.N C.owner))
          (mainS, rs))
        (interpThread progT C.tid (C.tp_t.set C.tid doneT) (mainT, rt))

def freeze (rr : GSimRel.{g+1,g+2,g+2}) : Prop :=
  ∀ (ro : Option SAny.t.{g}), C.ths[C.mtid]? = some (C.tid, ro) →
    ∀ (arg : SAny.t.{g}) (mtid₁ tid₁ : Nat),
      (C.ths.map Prod.fst)[mtid₁]? = some tid₁ →
      ∀ (rt rs : GRAUR «Σ»), res_rel (hhelp := hhelp) C.reqmap rt rs →
      sim rr (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») retEq smj_top smj_top
        (interpThread progS tid₁
          ((C.tp_s.set C.tid (waitS C.N C.owner)).set C.tid' (workS C.N' arg C.client))
          (yieldSrcState C.ths mtid₁ C.st, rs))
        (interpThread progT tid₁
          (C.tp_t.set C.tid (helpT C.N C.N' arg C.rid C.target))
          (yieldTgtState C.ths mtid₁ C.st, rt))


structure Ready : Prop where
  wf_s : Mod.wf (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ C.ctx)
  wf_t : Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ C.ctx)
  state_s : wf mainS
  state_t : wf mainT
  slot : C.tid < C.tp_s.length
  slot_t : C.tid < C.tp_t.length
  slot' : C.tid' < C.tp_s.length
  different : C.tid' ≠ C.tid
  schedule : ∃ ro, C.ths[C.mtid']? = some (C.tid', ro)
  running : PartialMap.get? C.reqmap C.rid = some help_state.InProgress

local notation "ready" => Ready (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs C
local notation "onFinish" => finish (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs C
local notation "onFreeze" => freeze (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs C

theorem sourceValid (ok : ready) (n : Nat) : wf (yieldSrcState C.ths n C.st) := by
  rw [← yieldSrcState_insert_v_tid C.ths C.mtid n C.st ok.state_s]
  exact map_Forall_insert_some_state _ _ _ ok.state_s

/-- The source scheduler call hidden by translation and sandboxing. -/
theorem switch_call (N : Option Namespace) (k : Body) :
    (⇓sb(maskₒ) (transₒ (Sch.yieldCall (E := Eₒ) ;;; assumeₒ N ;;; yieldₒ N)) ;;; k) =
      Tau (Sch.yieldCall (E := Eₒ) ;;; ⇓sb(maskₒ) (assumeₒ N ;;; transₒ (yieldₒ N)) ;;; k) := by
  rw [SRed.bind, Sch.yieldCall, SRed.call, SBRed.bind, SBRed.tau, itreeS.bind_tau]
  rw [show PartialMap.get? specₒ.1 (fname.funid (fn_name SchHdr.yield.{g})) =
      none by exact Iris.Std.lookup_empty]
  simp only [SModTr.HoareCall]
  unfold SModTr.triggerCall itreeS.trigger ITree.trigger
  rw [SBRed.vis, itreeS.bind_tau]
  simp only [subevent_call_cris_eq, msk_scp, msk_true, SB.msk_default,
    Bool.true_or, Bool.cond_true, SRed.bind, option_Assume_sred (τ := τ),
    SBRed.ret, itreeS.bind_bind]

local notation "switchCall" => switch_call (Γ := Γ) (α := α) (β := β) (τ := τ) mn

private theorem switch_to
    {rr : GSimRel.{g+1,g+2,g+2}} (ok : ready)
    (m i m' i' : Nat) {ro' : Option SAny.t.{g}} (hro : C.ths[m']? = some (i', ro'))
    (N : Option Namespace) (k : Body) (tp tp' : List Thread)
    (pt : smj) (rt rs : GRAUR «Σ») (v : ✓ rs) (len : i < tp.length)
    (K : ∀ ro : Option SAny.t.{g}, C.ths[m]? = some (i, ro) →
      sim rr (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») retEq smj_top pt
        (interpThread progS i' (tp.set i (waitS N k)) (yieldSrcState C.ths m' C.st, rs))
        (interpThread progT C.tid tp' (mainT, rt))) :
    sim rr (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») retEq smj_top pt
      (interpThread progS i (tp.set i (⇓cris (
        Sch.yieldCall (E := Eₒ) ;;; ⇓sb(maskₒ) (assumeₒ N ;;; transₒ (yieldₒ N)) ;;; k)))
        (yieldSrcState C.ths m C.st, rs))
      (interpThread progT C.tid tp' (mainT, rt)) := by
  let contCall : Cont := fun _ => ⇓sb(maskₒ) (assumeₒ N ;;; transₒ (yieldₒ N)) ;;; k
  refine gsim_sch_yield_call_src_to (Γ := Γ) (α := α) (β := β) (τ := τ)
    mn msk jobs retEq _ _ C.ctx C.rs_s C.st C.ths m i m' i' ro' _ _ _ _ _
      contCall rs ok.wf_s (sourceValid mn msk jobs C ok m) v hro ?_ ?_
  · rw [List.getElem?_set_self len, Sch.yieldCall]
  · intro ro h
    rw [List.set_set]
    exact K ro h



local notation "pool" => (List.set (Context.tp_s C) (Context.tid C)
  (waitS (Context.N C) (Context.owner C)))
local notation "cb" => switch_to (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs C
local notation "ownCall" => Sch.yieldCall (E := Eₒ)
local notation "resultₒ" => fun (ret : SAny.t) => Context.client C (Any.upcast ret)
local notation "resultT" => Context.target C unitₒ
local notation "assumeT" => fun (ret : SAny.t) =>
  crisAssume (HelpDone (Context.rid C) ret) (fun _ => resultT)

private theorem complete
    {rr : GSimRel.{g+1,g+2,g+2}} (ok : ready)
    {ro : Option SAny.t.{g}} (curr : C.ths[C.mtid]? = some (C.tid, ro))
    (ret : SAny.t.{g}) (rt rs : GRAUR «Σ») (Hres : res_rel (hhelp := hhelp) C.reqmap rt rs)
    (K : onFinish rr) :
    sim rr (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») retEq smj_bot smj_bot
      (interpThread progS C.tid' ((pool).set C.tid' (ownedS C.N' (resultₒ ret))) (otherS, rs))
      (interpThread progT C.tid (C.tp_t.set C.tid (⇓cris (
        ⇓sb(maskₒ) (guaranteeₒ C.N') ;;; ⇓sb(maskₒ) (assumeₒ C.N) ;;; assumeT ret)))
        (mainT, rt)) := by
  have len : C.tid' < (pool).length := by simpa using ok.slot'
  let rest_t : Body := ⇓sb(maskₒ) (assumeₒ C.N) ;;; assumeT ret
  refine gsim_yield_namespace_src_true_guarantee_tgt (Γ := Γ) (α := α) (β := β) (τ := τ)
    priv C.N' retEq _ _ _ _ _ _ _ _ _ _ (HelpingOn.scopes mn) (resultₒ ret)
    (fun _ => rest_t) rt rs ?_ ?_ Hres.1 Hres.2 ?_
  · rw [List.getElem?_set_self len]
    rfl
  · rw [List.getElem?_set_self ok.slot_t]
  intro rt₁ rs₁ v update
  rw [List.set_set, List.set_set, switchCall]
  refine gsim_tau_src (Hi := List.getElem?_set_self len) ?_
  rw [List.set_set]
  refine cb ok C.mtid' C.tid' C.mtid C.tid curr C.N' (resultₒ ret) pool _
    smj_bot rt₁ rs₁ v len ?_
  intro _ _
  rw [list_set_comm_of_ne _ _ _ (Ne.symm ok.different)]
  have client_done : waitS C.N' (resultₒ ret) = doneS C.N' ret C.client := by
    simp only [waiting_s, helpee_done_s, SRed.bind, SBRed.bind,
      option_Assume_sred (τ := τ), itreeS.bind_bind, SBRed.ret, itreeS.bind_ret_l]
  rw [client_done]
  have len₀ : C.tid < (C.tp_s.set C.tid' (doneS C.N' ret C.client)).length := by
    simpa using ok.slot
  refine gsim_tau_src (k := ⇓sb(maskₒ) (assumeₒ C.N ;;; transₒ (yieldₒ C.N)) ;;; C.owner)
    (Hi := List.getElem?_set_self len₀) ?_
  rw [List.set_set]
  refine gsim_option_Assume_both_view (Γ := Γ) (α := α) (β := β) (τ := τ)
    priv C.N retEq _ _ _ _ _ _ _ _ _ _ (HelpingOn.scopes mn)
    (fun _ => ⇓sb(maskₒ) (transₒ (yieldₒ C.N)) ;;; C.owner)
    (fun _ => assumeT ret) rt₁ rs₁ ?_ ?_ v update ?_
  · simp only [List.getElem?_set_self len₀, SBRed.bind, itreeS.bind_bind]
  · rw [List.getElem?_set_self ok.slot_t]
  intro rt₂ rs₂ v₂ update₂
  rw [List.set_set, List.set_set]
  rcases res_rel_publish C.reqmap rt₂ rs₂ C.rid ret ok.running ⟨v₂, update₂⟩ with
    ⟨rt₃, v₃, publish, next⟩
  refine gsim_Assume_tgt (P := HelpDone C.rid ret) (k := fun _ => resultT)
    (Hi := List.getElem?_set_self ok.slot_t) ⟨rt₃, v₃, publish, ?_⟩
  rw [List.set_set]
  exact K ro curr ret rt₃ rs₂ next



private def step (arg : SAny.t.{g}) :
    itree Eₒ (SAny.t.{g} ⊕ SAny.t.{g}) :=
  yieldₒ C.N' ;;; SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg)

local notation "jobStep" => step (Γ := Γ) (α := α) (β := β) jobs C

private def next (x : SAny.t.{g} ⊕ SAny.t.{g}) : itree Eₒ SAny.t.{g} :=
  match x with
  | .inl arg => Tau (ITree.iter jobStep arg)
  | .inr ret => Ret (E := Eₒ) (R := SAny.t.{g}) ret

local notation "jobNext" => next (Γ := Γ) (α := α) (β := β) jobs C

private def kS (x : SAny.t.{g} ⊕ SAny.t.{g}) : Body :=
  letI : concGS «Σ» := concₒ
  ret <- ⇓sb(maskₒ) (transₒ (jobNext x)) ;;
  ⇓sb(maskₒ) (transₒ (yieldₒ C.N')) ;;; resultₒ ret

private def kT (x : SAny.t.{g} ⊕ SAny.t.{g}) : Body :=
  letI : concGS «Σ» := concₒ
  ret <- ⇓sb(maskₒ) (transₒ (jobNext x)) ;;
  ⇓sb(maskₒ) (guaranteeₒ C.N') ;;; ⇓sb(maskₒ) (assumeₒ C.N) ;;; assumeT ret

private def afterYield (k : SAny.t.{g} ⊕ SAny.t.{g} → Body) (arg : SAny.t.{g}) : Body :=
  letI : concGS «Σ» := concₒ
  x <- ⇓sb(maskₒ) (transₒ (SB.sandbox msk_pure (jobs arg))) ;; k x

local notation "srcK" => kS (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs C
local notation "tgtK" => kT (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs C
local notation "job" => afterYield (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "afterS" => job srcK
local notation "afterT" => job tgtK

private def loopBody (k : SAny.t.{g} ⊕ SAny.t.{g} → Body) (arg : SAny.t.{g}) : Body :=
  letI : concGS «Σ» := concₒ
  ⇓sb(maskₒ) (transₒ (yieldₒ C.N')) ;;; job k arg

local notation "loopK" => loopBody (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs C
local notation "srcLoop" => loopK srcK
local notation "tgtLoop" => loopK tgtK

private theorem unrollS (arg : SAny.t.{g}) :
    srcK (.inl arg) = Tau (srcLoop arg) := by
  dsimp [kS, next, loopBody, afterYield]
  rw [itreeS.unfold_iter]
  simp only [SRed.tau, SBRed.tau, itreeS.bind_tau, step, SRed.bind, SBRed.bind,
    itreeS.bind_bind, ITree.on_left]
  convert rfl
  rename_i lr
  cases lr <;> rfl

private theorem unrollT (arg : SAny.t.{g}) :
    tgtK (.inl arg) = Tau (tgtLoop arg) := by
  dsimp [kT, next, loopBody, afterYield]
  rw [itreeS.unfold_iter]
  simp only [SRed.tau, SBRed.tau, itreeS.bind_tau, step, SRed.bind, SBRed.bind,
    itreeS.bind_bind, ITree.on_left]
  convert rfl
  rename_i lr
  cases lr <;> rfl

private theorem freezeS (arg : SAny.t.{g}) :
    waitS C.N' (afterS arg) = workS C.N' arg C.client := by
  simp only [waiting_s, helpee_inprogress_s, afterYield, kS, next, SRed.bind,
    SBRed.bind, SRed.ret, SBRed.ret, itreeS.bind_bind, itreeS.bind_ret_l]

  rfl

private theorem publish_eq (ret : SAny.t.{g}) :
    (⇓sb(maskₒ) (transₒ (trigger (E := agE.{g+1} «Σ») (F := Eₒ) EventUnit.{g+1}
      (agE.Assume (HelpDone C.rid ret)))) ;;; resultT) = assumeT ret := by
  unfold itreeS.trigger ITree.trigger
  rw [SRed.vis_agE, SBRed.vis]
  simp only [subevent_ag_cris_eq, msk_scp, msk_true, SB.msk_default,
    Bool.true_or, Bool.cond_true, crisAssume, SRed.ret, SBRed.ret]
  unfold itreeS.trigger
  rw [itreeS.bind_trigger, itreeS.bind_vis]
  simp only [itreeS.bind_ret_l]
  rw [subevent_ag_cris_eq]

private theorem freezeT (arg : SAny.t.{g}) :
    waitS C.N' (afterT arg) = helpT C.N C.N' arg C.rid C.target := by
  simp only [waiting_s, helper_inprogress_t, afterYield, kT, next, SRed.bind,
    SBRed.bind, itreeS.bind_bind,
    option_Assume_sred (τ := τ), option_Guarantee_sred (τ := τ)]
  simp only [← publish_eq (τ := τ) mn C]
  rfl


private def loopRel : GSimRel.{g+1,g+2,g+2} :=
  fun R S RR ps pt s t =>
    ∃ _ : R = threadRet.{g+1} «Σ», ∃ _ : S = threadRet.{g+1} «Σ»,
    HEq RR retEq ∧ ∃ (rt rs : GRAUR «Σ») (arg : SAny.t.{g}),
      ps = smj_bot ∧ pt = smj_bot ∧
      HEq s (interpThread progS C.tid' ((pool).set C.tid' (⇓cris (srcLoop arg))) (otherS, rs)) ∧
      HEq t (interpThread progT C.tid (C.tp_t.set C.tid (⇓cris (tgtLoop arg))) (mainT, rt)) ∧
      res_rel (hhelp := hhelp) C.reqmap rt rs

/-- Coinduct over iterations. A scheduler switch freezes both thread roles.
A finished iteration returns to the owner and publishes the completed job. -/
private theorem run_loop
    {rr : GSimRel.{g+1,g+2,g+2}} (ok : ready)
    {ro : Option SAny.t.{g}} (curr : C.ths[C.mtid]? = some (C.tid, ro))
    (arg : SAny.t.{g}) (rt rs : GRAUR «Σ») (Hres : res_rel (hhelp := hhelp) C.reqmap rt rs)
    (Done : onFinish rr) (Freeze : onFreeze rr) :
    sim rr (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») retEq smj_bot smj_bot
      (interpThread progS C.tid' ((pool).set C.tid' (⇓cris (srcLoop arg))) (otherS, rs))
      (interpThread progT C.tid (C.tp_t.set C.tid (⇓cris (tgtLoop arg))) (mainT, rt)) := by
  have len : C.tid' < (pool).length := by simpa using ok.slot'
  gcofix CIH using (Paco.gpaco7_cofix (gf_mon := gsim_mon)) with rr₂
  case l =>
    exact loopRel (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs C
  case a => exact ⟨rfl, rfl, HEq.rfl, rt, rs, arg, rfl, rfl, HEq.rfl, HEq.rfl, Hres⟩
  case obg =>
    rename_i LEg
    intro R S RR ps pt s t h
    rcases h with ⟨rfl, rfl, hRR, rt₁, rs₁, arg₁, rfl, rfl, hs, ht, v₁, u₁⟩
    cases hRR
    cases hs
    cases ht
    refine gsim_Yield_tgt (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn msk jobs priv C.N' retEq _ _ _ _ _ _ (HelpingOn.scopes mn)
      (afterS arg₁) (afterT arg₁) C.ctx C.st C.rs_t C.rs_s C.ths C.mtid' C.mtid
      rt₁ rs₁ ok.wf_s ok.wf_t (sourceValid mn msk jobs C ok C.mtid')
      ok.state_t v₁ u₁ (List.getElem?_set_self len) (List.getElem?_set_self ok.slot_t) ?_ ?_
    · rw [List.set_set, List.set_set]
      refine gsim_yield_namespace_src_none (Γ := Γ) (α := α) (β := β) (τ := τ)
        C.N' retEq _ _ _ _ _ _ (HelpingOn.scopes mn) (afterS arg₁)
        rs₁ _ (List.getElem?_set_self len) ?_
      rw [List.set_set]
      refine GSimAux.gsim_flag (smj_le_bot smj_top) (smj_le_bot smj_top) ?_
      refine gsim_jobs_both_view (Γ := Γ) (α := α) (β := β) (τ := τ)
        priv (jobs arg₁) retEq _ _ _ _ _ _ _ _ specₒ srcK tgtK rt₁ rs₁ mn
        len ok.slot_t v₁ u₁ ?_
      intro rt₂ rs₂ output v₂ u₂
      cases output with
      | inl arg₂ =>
          rw [unrollS, unrollT]
          refine gsim_tau_src (Hi := List.getElem?_set_self len) ?_
          refine gsim_tau_tgt (Hi := List.getElem?_set_self ok.slot_t) ?_
          rw [List.set_set, List.set_set]
          apply Paco.gpaco7_step (gf_mon := gsim_mon)
          apply _gsim.gsim_progress (ps0 := smj_bot) (pt0 := smj_bot)
          · gbase
            apply CIH
            exact ⟨rfl, rfl, HEq.rfl, rt₂, rs₂, arg₂, rfl, rfl, HEq.rfl, HEq.rfl, v₂, u₂⟩
          · rfl
          · rfl
      | inr ret =>
          simp only [kS, kT, next, SRed.ret, SBRed.ret, itreeS.bind_ret_l]
          rw [SRed.ret, SBRed.ret, itreeS.bind_ret_l]
          exact Paco.gpaco7_mon (complete mn msk jobs C ok curr ret rt₂ rs₂ ⟨v₂, u₂⟩ Done)
            (fun _ _ _ _ _ _ _ h => h) LEg
    · intro _
      constructor
      · rw [List.getElem?_map, curr]
        rfl
      intro mtid₁ tid₁ slot
      refine ⟨mtid₁, tid₁, slot, ?_⟩
      intro rt₂ rs₂ v₂ u₂
      rw [List.set_set, List.set_set]
      have h := Freeze ro curr arg₁ mtid₁ tid₁ slot rt₂ rs₂ ⟨v₂, u₂⟩
      rw [← freezeS, ← freezeT] at h
      exact Paco.gpaco7_mon h (fun _ _ _ _ _ _ _ h => h) LEg



local notation "startK" => fun (arg : SAny.t) =>
  ⇓sb(maskₒ) (assumeₒ (Context.N' C)) ;;; tgtLoop arg

private theorem after_claim (arg : SAny.t.{g}) :
    startT C.N C.N' C.rid arg C.target =
      (⇓sb(maskₒ) (guaranteeₒ C.N) ;;; startK arg) := by
  dsimp [start_t, loopBody, afterYield, kT, next]
  rw [itreeS.unfold_iter]
  simp only [SRed.bind, SBRed.bind, itreeS.bind_bind, option_Guarantee_sred (τ := τ),
    option_Assume_sred (τ := τ), SRed.ret, SBRed.ret, itreeS.bind_ret_l, ITree.on_left]
  simp only [← publish_eq (τ := τ) mn C]
  convert rfl
  rename_i lr
  cases lr <;> rfl

/-- The owner has called the scheduler. Resume the client on the source
and run the matching loop on the target. -/
private theorem enter
    {rr : GSimRel.{g+1,g+2,g+2}} (ok : ready)
    (arg : SAny.t.{g}) (rt rs : GRAUR «Σ») (pt : smj)
    (Hs : C.tp_s[C.tid']? = some (workS C.N' arg C.client))
    (Hres : res_rel (hhelp := hhelp) C.reqmap rt rs)
    (Done : onFinish rr) (Freeze : onFreeze rr) :
    sim rr (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») retEq smj_top pt
      (interpThread progS C.tid (C.tp_s.set C.tid (⇓cris (
        Sch.yieldCall (E := Eₒ) ;;; ⇓sb(maskₒ) (assumeₒ C.N ;;; transₒ (yieldₒ C.N)) ;;; C.owner)))
        (mainS, rs))
      (interpThread progT C.tid (C.tp_t.set C.tid (⇓cris (startK arg))) (mainT, rt)) := by
  rcases ok.schedule with ⟨ro', slot'⟩
  refine cb ok C.mtid C.tid C.mtid' C.tid' slot' C.N C.owner C.tp_s _
    pt rt rs Hres.1 ok.slot ?_
  intro ro curr
  have len : C.tid' < (pool).length := by simpa using ok.slot'
  rw [← freezeS] at Hs
  refine gsim_tau_src
    (k := ⇓sb(maskₒ) (assumeₒ C.N' ;;; transₒ (yieldₒ C.N')) ;;; afterS arg)
    (Hi := by rw [List.getElem?_set_ne (Ne.symm ok.different), Hs]; rfl) ?_
  refine gsim_option_Assume_both_view (Γ := Γ) (α := α) (β := β) (τ := τ)
    priv C.N' retEq _ _ _ _ _ _ _ _ _ _ (HelpingOn.scopes mn)
    (fun _ => srcLoop arg) (fun _ => tgtLoop arg) rt rs ?_ ?_ Hres.1 Hres.2 ?_
  · rw [List.getElem?_set_self len, SBRed.bind, itreeS.bind_bind]
    rfl
  · rw [List.getElem?_set_self ok.slot_t]
  intro rt₁ rs₁ v₁ u₁
  rw [List.set_set, List.set_set]
  refine GSimAux.gsim_flag (smj_le_bot smj_top) (smj_le_bot pt) ?_
  exact run_loop mn msk jobs C ok curr arg rt₁ rs₁ ⟨v₁, u₁⟩ Done Freeze

/-- Dispatch a newly claimed foreign request to the owner's helper. -/
theorem run_start
    {rr : GSimRel.{g+1,g+2,g+2}} (ok : ready)
    (arg : SAny.t.{g}) (rt rs : GRAUR «Σ») (ps pt : smj)
    (Hs : C.tp_s[C.tid']? = some (workS C.N' arg C.client))
    (Howner : C.tp_s[C.tid]? = some (ownedS C.N C.owner))
    (Hres : res_rel (hhelp := hhelp) C.reqmap rt rs)
    (Done : onFinish rr) (Freeze : onFreeze rr) :
    sim rr (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») retEq ps pt
      (interpThread progS C.tid C.tp_s (mainS, rs))
      (interpThread progT C.tid
        (C.tp_t.set C.tid (⇓cris (startT C.N C.N' C.rid arg C.target))) (mainT, rt)) := by
  rw [after_claim]
  refine gsim_yield_namespace_src_true_guarantee_tgt (Γ := Γ) (α := α) (β := β) (τ := τ)
    priv C.N retEq _ _ _ _ _ _ _ _ _ _ (HelpingOn.scopes mn)
    C.owner (fun _ => startK arg) rt rs Howner
    (List.getElem?_set_self ok.slot_t) Hres.1 Hres.2 ?_
  intro rt₁ rs₁ v₁ u₁
  rw [List.set_set, switchCall]
  refine gsim_tau_src (Hi := List.getElem?_set_self ok.slot) ?_
  rw [List.set_set]
  exact enter mn msk jobs C ok arg rt₁ rs₁ pt Hs ⟨v₁, u₁⟩ Done Freeze

/-- Resume from the suspended helper and its paired client. -/
theorem run_resume
    {rr : GSimRel.{g+1,g+2,g+2}} (ok : ready)
    (arg : SAny.t.{g}) (rt rs : GRAUR «Σ») (ps pt : smj)
    (Hs : C.tp_s[C.tid']? = some (workS C.N' arg C.client))
    (Howner : C.tp_s[C.tid]? = some (waitS C.N C.owner))
    (Ht : C.tp_t[C.tid]? = some (helpT C.N C.N' arg C.rid C.target))
    (Hres : res_rel (hhelp := hhelp) C.reqmap rt rs)
    (Done : onFinish rr) (Freeze : onFreeze rr) :
    sim rr (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») retEq ps pt
      (interpThread progS C.tid C.tp_s (mainS, rs))
      (interpThread progT C.tid C.tp_t (mainT, rt)) := by
  rw [← freezeT] at Ht
  refine gsim_tau_src (k := ⇓sb(maskₒ) (assumeₒ C.N ;;; transₒ (yieldₒ C.N)) ;;; C.owner)
    (Hi := Howner) ?_
  refine gsim_tau_tgt (k := startK arg)
    (Hi := by simpa only [waiting_s, loopBody, SBRed.bind, itreeS.bind_bind] using Ht) ?_
  refine gsim_option_Assume_Guarantee_src (Γ := Γ) (α := α) (β := β) (τ := τ)
    C.N retEq _ _ _ _ _ _ (HelpingOn.scopes mn) (fun _ => C.owner) rs _ ?_ ?_
  · rw [List.getElem?_set_self ok.slot, SRed.bind, option_Assume_sred (τ := τ)]
  rw [List.set_set]
  exact enter mn msk jobs C ok arg rt rs smj_top Hs Hres Done Freeze


end ForeignJob
end HelpingOnOff

end
end CRIS
