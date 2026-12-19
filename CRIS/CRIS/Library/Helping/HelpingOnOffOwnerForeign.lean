/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofForeignJob
public import CRIS.Library.Helping.HelpingOnOffproofContinue
public meta import Iris.Std.RocqPorting
@[expose] public section

/-! # Foreign request branches of the owner simulation

Port of `library/helping/HelpingOnOffOwner.v`, lines 1353–1777 and 2772–3211.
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

open owner_phase thread_role ForeignJob

local notation "Eₒ" => crisE «Σ»
local notation "Cont" => ForeignJob.cont «Σ»
local notation "Thread" => lmodThread «Σ»
local notation "unitₒ" => Any.upcast (T := SchUnit) (ULift.up ())
local notation "maskₒ" => msk_scp (HelpingOn.scopes mn) msk_true
local notation "transₒ" => SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap «Σ»)
local notation "concₒ" => concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
local notation "retEq" => (fun x y : threadRet «Σ» => Prod.snd x = Prod.snd y)
local notation "sim" => gpaco7 (@_gsim) (cpn7 (@_gsim)) Bot7
local notation "rel" => help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs
local notation "viewₒ" => owner_helping_view (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "waitS" => waiting_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn
local notation "ownedS" => owned_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn
local notation "helpT" => helper_inprogress_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "workS" => helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
local notation "doneS" => helpee_done_s (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
local notation "progS" => prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs
local notation "progT" => prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs
local notation "wf" => FinMap.map_Forall (fun _ (v : Option Any.t) => Option.isSome v = true)

/-- The same continuation is suspended on the source when the owner lends the processor
to the client, and resumed when that client completes. -/
theorem owner_foreign_cont (rid : Nat) (N : Option Namespace) (k : Cont)
    (st : help_state.{g}) (incoming : Option help_payload.{g}) (s owned : Thread)
    (H : viewₒ rid N k st incoming s owned) :
    ∃ cont : ForeignJob.body «Σ», s = waitS N cont ∧ owned = ownedS N cont := by
  let : concGS «Σ» := concₒ
  obtain ⟨A, itr, tail, hs, ho, _⟩ :=
    owner_helping_view_unfold (τ := τ) mn jobs rid N k st incoming s owned H
  refine ⟨(x <- ⇓sb(maskₒ) (transₒ itr) ;; tail x), ?_, ?_⟩
  · rw [hs]
    simp only [waiting_s, SRed.bind, SBRed.bind, itreeS.bind_bind]
  · rw [ho]
    simp only [owned_s, yield_namespace_tau_step (α := α) (β := β), SRed.tau, SBRed.tau,
      itreeS.bind_tau, SRed.bind, SBRed.bind, itreeS.bind_bind]

/-- Both completion and suspension update exactly two threads. The target's
client stays unchanged because its helper is the one executing the job. -/
private theorem owner_restart_pair
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (tl : HelpThreads «Σ») (mtid stid client : Nat) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (HCIH : helpingOnOffRel (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn msk jobs retEq ctx rs_t rs_s <7= rr)
    (Hlookup : ∀ i s t tag, tl[i]? = some ((s, t), tag) →
      rel s t tag ∧ thread_role_wf stid ths i tag)
    (Hst : wf (yieldSrcState ths mtid st_ctx))
    (ne : client ≠ stid) (len : stid < tl.length)
    (s₀ t₀ : Thread) (tag₀ : HelpThreadTag.{g}) (old : tl[client]? = some ((s₀, t₀), tag₀))
    (s' s t : Thread) (tag' tag : HelpThreadTag.{g})
    (cur tid : Nat) (reqmap : GMap Nat help_state.{g}) (rt rs : GRAUR «Σ»)
    (Hres : HelpingResources.res_rel (hhelp := hhelp) reqmap rt rs)
    (Hnew : reqmap_rel ((tl.set client ((s', t₀), tag')).set stid ((s, t), tag)) reqmap)
    (Hclient : rel s' t₀ tag') (Wclient : thread_role_wf tid ths client tag')
    (Howner : rel s t tag) (Wowner : thread_role_wf tid ths stid tag) :
    sim rr (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») retEq smj_top smj_top
      (interpThread (progS ctx rs_s) tid
        (((tl.map (fun x => x.1.1)).set client s').set stid s)
        (yieldSrcState ths cur st_ctx, rs))
      (interpThread (progT ctx rs_t) tid
        ((tl.map (fun x => x.1.2)).set stid t) (yieldTgtState ths cur st_ctx, rt)) := by
  have valid : wf (yieldSrcState ths cur st_ctx) := by
    rw [← yieldSrcState_insert_v_tid ths mtid cur st_ctx Hst]
    exact map_Forall_insert_some_state _ _ _ Hst
  have len' := Iris.Std.List.lookup_lt_Some old
  apply Paco.gpaco7_step (gf_mon := gsim_mon)
  apply _gsim.gsim_progress (ps0 := smj_mid) (pt0 := smj_mid)
  · gbase
    apply HCIH
    refine ⟨rfl, rfl, HEq.rfl, rt, rs, smj_mid, smj_mid,
      (tl.set client ((s', t₀), tag')).set stid ((s, t), tag), cur, tid, ths,
      st_ctx, reqmap, rfl, rfl, ?_, ?_, Hnew, ?_, valid, valid, Hres⟩
    · rw [helpThreadPair_map_set_src, helpThreadPair_map_set_src]
    · rw [helpThreadPair_map_set_tgt, helpThreadPair_map_set_tgt]
      rw [list_set_eq_self_of_getElem?_eq_some _ client t₀ (by rw [List.getElem?_map, old]; rfl)]
    · exact help_lookup_set_two_switch mn msk jobs tl ths client stid tid
        s' t₀ s t tag' tag len' len ne Hlookup Hclient Wclient Howner Wowner
  · rfl
  · rfl


private def ownerContext (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (tl : HelpThreads «Σ») (ths : thpool.{g}) (st_ctx : GMap key (Option Any.t.{g+1}))
    (mtid stid mtid' client : Nat)
    (N N' : Option Namespace) (rid' : Nat) (reqmap : GMap Nat help_state.{g})
    (cont_s : ForeignJob.body «Σ») (k_t k' : Cont) : ForeignJob.Context («Σ» := «Σ») :=
  ⟨ctx, rs_t, rs_s, ths, st_ctx, mtid, stid, mtid', client, N, N', rid', reqmap,
    tl.map (fun x => x.1.1), tl.map (fun x => x.1.2), cont_s, k_t, k'⟩

private theorem owner_callbacks
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (WF : Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (WFS : Mod.wf (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (tl : HelpThreads «Σ») (mtid stid : Nat) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (HCIH : helpingOnOffRel (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn msk jobs retEq ctx rs_t rs_s <7= rr)
    (Hlookup : ∀ i s t tag, tl[i]? = some ((s, t), tag) →
      rel s t tag ∧ thread_role_wf stid ths i tag)
    (Hst : wf (yieldSrcState ths mtid st_ctx))
    (Hst' : wf (yieldTgtState ths mtid st_ctx))
    (reqmap : GMap Nat help_state.{g}) (N : Option Namespace) (rid : Nat)
    (st : help_state.{g}) (incoming : Option help_payload.{g})
    (k_s k_t : Cont) (cont_s : ForeignJob.body «Σ»)
    (Hview : viewₒ rid N k_s st incoming (waitS N cont_s) (ownedS N cont_s))
    (Hkont : ∀ st' incoming' s' owned', viewₒ rid N k_s st' incoming' s' owned' →
      rel owned' (⇓cris (k_t unitₒ)) (some (.ThreadOwner .OwnerPrehelp (rid, st', (incoming', none)))))
    (N' : Option Namespace) (rid' mtid' client : Nat)
    (Hforeign : rid' ≠ rid) (Hrunning : PartialMap.get? reqmap rid' = some .InProgress)
    (ne : client ≠ stid) (len : stid < tl.length)
    (scheduled : ∃ ro, ths[mtid']? = some (client, ro))
    (s₀ t₀ : Thread) (tag₀ : HelpThreadTag.{g}) (old : tl[client]? = some ((s₀, t₀), tag₀))
    (phase : owner_phase) (outgoing : Option help_payload.{g}) (k' : Cont)
    (noncurrent : phase ≠ OwnerPrehelp)
    (Hclaim : ∀ arg s', s' = workS N' arg k' →
      rel s' t₀ (some (.ThreadOwner phase (rid', .InProgress, (some (rid', arg, N'), outgoing)))))
    (Hdone : ∀ ret s', s' = doneS N' ret k' →
      rel s' t₀ (some (.ThreadOwner phase (rid', .Done ret, (none, outgoing)))))
    (Done : ∀ (ret : SAny.t.{g}) (helper helpee : HelpTrees «Σ»),
      reqmap_rel ((tl.set client (helpee, some (ThreadOwner phase
        (rid', .Done ret, (none, outgoing))))).set stid (helper, some (ThreadOwner OwnerPrehelp
          (rid, st, (incoming, none))))) (PartialMap.insert reqmap rid' (.Done ret)))
    (Freeze : ∀ (arg : SAny.t.{g}) (helper helpee : HelpTrees «Σ»),
      reqmap_rel ((tl.set client (helpee, some (ThreadOwner phase
        (rid', .InProgress, (some (rid', arg, N'), outgoing))))).set stid
          (helper, some (ThreadOwner OwnerPrehelpResume
            (rid, st, (incoming, some (rid', arg, N')))))) reqmap) :
    let C := ownerContext ctx rs_t rs_s tl ths st_ctx mtid stid mtid' client N N' rid'
      reqmap cont_s k_t k'
    ForeignJob.Ready (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs C ∧
      ForeignJob.finish (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs C rr ∧
      ForeignJob.freeze (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs C rr := by
  let restart := owner_restart_pair mn msk jobs rr ctx rs_t rs_s tl mtid stid client
    ths st_ctx HCIH Hlookup Hst ne len s₀ t₀ tag₀ old
  refine ⟨⟨WFS, WF, Hst, Hst', ?_, ?_, ?_, ne, scheduled, Hrunning⟩, ?_, ?_⟩
  · simpa only [ownerContext, List.length_map] using len
  · simpa only [ownerContext, List.length_map] using len
  · simpa only [ownerContext, List.length_map] using Iris.Std.List.lookup_lt_Some old
  · intro ro curr ret rt rs hres
    exact restart _ _ _ _ _ mtid stid _ rt rs hres (Done ret _ _)
      (Hdone ret _ rfl)
      (thread_role_wf_owner_done_nonprehelp _ _ _ _ _ _ _ noncurrent)
      (Hkont _ _ _ _ Hview) ⟨rfl, trivial⟩
  · intro ro curr arg cur tid slot rt rs hres
    dsimp only [ownerContext] at curr ⊢
    rw [list_set_comm_of_ne _ _ _ (Ne.symm ne)]
    have Hrole : thread_role_wf tid ths stid (some (ThreadOwner OwnerPrehelpResume
        (rid, st, (incoming, some (rid', arg, N'))))) := by
      cases st with
      | Pend => exact ⟨mtid, ro, curr⟩
      | InProgress =>
          cases incoming with
          | none => trivial
          | some => exact ⟨mtid, ro, curr⟩
      | Done => trivial
    exact restart _ _ _ _ _ cur tid _ rt rs hres (Freeze arg _ _)
      (Hclaim arg _ rfl)
      (thread_role_wf_claimed _ _ _ _ _ _ _ _ noncurrent ⟨mtid', scheduled⟩)
      (.help_rel_owner_foreign_helper_inprogress _ _ _ _ k_s _ arg _ _ _ _ k_t
        Hforeign Hview rfl Hkont) Hrole



/-- HelpingOnOffOwner.v, lines 1353–1777. Claim a pending foreign request,
then either publish the answer or freeze a pair of linked roles. -/
theorem helping_onoff_owner_foreign_start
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
    (N_help : Option Namespace) (rid_help : Nat) (arg_help : SAny.t.{g})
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
    (Hres : HelpingResources.res_rel (hhelp := hhelp)
      (PartialMap.insert reqmap rid_help help_state.InProgress) rt rs)
    (Hforeign : rid_help ≠ rid)
    (Hclaim : PartialMap.get? reqmap rid_help = some (help_state.Pend N_help arg_help))
    (Hview : owner_helping_view (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn jobs rid N k_s st incoming itr_s itr_s_owned)
    (Hkont : ∀ st' incoming' itr_s' itr_s_owned',
      owner_helping_view (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn jobs rid N k_s st' incoming' itr_s' itr_s_owned' →
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) (mn := mn) (msk := msk) jobs
        itr_s_owned' (⇓cris (k_t (Any.upcast (T := SchUnit.{g}) (ULift.up ()))))
        (some (.ThreadOwner .OwnerPrehelp (rid, st', (incoming', none))))) :
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
      (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
        ret_src.2 = ret_tgt.2) ps pt
      (interpThread (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
        stid (tl.map (fun x => x.1.1)) (yieldSrcState ths mtid st_ctx, rs))
      (interpThread (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
        stid ((tl.map (fun x => x.1.2)).set stid (⇓cris
          (ForeignJob.start_t (Γ := Γ) (α := α) (β := β) (τ := τ)
            mn jobs N N_help rid_help arg_help k_t)))
        (yieldTgtState ths mtid st_ctx, rt)) := by
  obtain ⟨cont_s, rfl, rfl⟩ := owner_foreign_cont mn jobs rid N k_s st incoming _ _ Hview
  obtain ⟨client, s', t', phase, inc, outgoing, hc⟩ :=
    reqmap_rel_Some_2 tl reqmap rid_help N_help arg_help Hreqmap Hclaim
  obtain ⟨hc_rel, hc_wf⟩ := Hlookup _ _ _ _ hc
  have ne : client ≠ stid := by
    intro h
    subst client
    have hit := owner_at_lookup _ _ _ _ hc
    rw [owner_at_lookup _ _ _ _ Htl] at hit
    exact Hforeign (congrArg Prod.fst (Option.some.inj hit.symm))
  have scheduled : ∃ (m : Nat) (ro : Option SAny.t.{g}), ths[m]? = some (client, ro) := by
    cases phase with
    | OwnerPrehelp => exact False.elim (ne hc_wf.1)
    | _ => exact hc_wf
  obtain ⟨mtid', ro', slot'⟩ := scheduled
  obtain ⟨rfl, pending⟩ := help_rel_helpee_pending_steps mn msk jobs
    phase N_help rid_help arg_help inc outgoing s' t' hc_rel
  cases pending with
  | helpee_pending_current | helpee_pending_current_owned | helpee_pending_current_help =>
      exact False.elim (ne hc_wf.1)
  | helpee_pending_runnable _ _ k' noncurrent src claim done =>
      subst s'
      let updated := PartialMap.insert reqmap rid_help help_state.InProgress
      have callbacks := owner_callbacks mn msk jobs rr ctx rs_t rs_s WF WFS tl mtid stid ths
        st_ctx HCIH Hlookup Hst_src Hst_tgt updated N rid st incoming k_s k_t cont_s Hview Hkont
        N_help rid_help mtid' client Hforeign Iris.Std.lookup_insert ne
        (Iris.Std.List.lookup_lt_Some Htl) ⟨ro', slot'⟩ _ _ _ hc phase outgoing k' noncurrent
        claim done
      have result := callbacks (by
        intro ret helper helpee
        refine reqmap_rel_of_map_equiv _ (PartialMap.insert reqmap rid_help (.Done ret))
          _ Iris.Std.insert_insert ?_
        refine reqmap_rel_owner_phase _ _ stid (ownedS N cont_s, itr_t) helper
          OwnerPrehelp OwnerPrehelp
          (rid, st, incoming, none) ?_ ?_
        · rw [List.getElem?_set_ne ne]
          exact Htl
        · exact reqmap_rel_pend tl reqmap client _ helpee rid_help (.Done ret)
            N_help arg_help outgoing phase phase hc Hreqmap) (by
        intro arg helper helpee
        exact reqmap_rel_owner_pend_inprogress tl reqmap stid client rid st rid_help N_help
          arg_help (arg, N_help) _ helper _ helpee OwnerPrehelp OwnerPrehelpResume phase phase
          incoming outgoing Hforeign Htl hc Hreqmap)
      refine ForeignJob.run_start mn msk jobs _ result.1 arg_help rt rs ps pt ?_ ?_ Hres
        result.2.1 result.2.2
      · simp [ownerContext, hc]
      · simp [ownerContext, Htl]

/-- HelpingOnOffOwner.v, lines 2772–3211. Find the linked client and
resume the foreign request at its saved argument. -/
theorem helping_onoff_owner_foreign_resume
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
    (N_help : Option Namespace) (rid_help : Nat) (arg_help : SAny.t.{g})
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
    (Htl : tl[stid]? = some ((itr_s, itr_t),
      some (.ThreadOwner .OwnerPrehelpResume (rid, st, (incoming, some (rid_help, arg_help, N_help))))))
    (Hres : HelpingResources.res_rel (hhelp := hhelp)
      reqmap rt rs)
    (Hforeign : rid_help ≠ rid)
    (Htgt_eq : itr_t = helper_inprogress_t (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn jobs N N_help arg_help rid_help k_t)
    (Hview : owner_helping_view (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn jobs rid N k_s st incoming itr_s itr_s_owned)
    (Hkont : ∀ st' incoming' itr_s' itr_s_owned',
      owner_helping_view (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn jobs rid N k_s st' incoming' itr_s' itr_s_owned' →
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) (mn := mn) (msk := msk) jobs
        itr_s_owned' (⇓cris (k_t (Any.upcast (T := SchUnit.{g}) (ULift.up ()))))
        (some (.ThreadOwner .OwnerPrehelp (rid, st', (incoming', none))))) :
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
      (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
        ret_src.2 = ret_tgt.2) ps pt
      (interpThread (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
        stid (tl.map (fun x => x.1.1)) (yieldSrcState ths mtid st_ctx, rs))
      (interpThread (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
        stid (tl.map (fun x => x.1.2))
        (yieldTgtState ths mtid st_ctx, rt)) := by
  obtain ⟨cont_s, rfl, rfl⟩ := owner_foreign_cont mn jobs rid N k_s st incoming _ _ Hview
  obtain ⟨f, inj, dom, link_match⟩ := Hreqmap.2.1
  have here : helper_at tl stid = some (rid_help, arg_help, N_help) :=
    helper_at_lookup _ _ _ _ Htl
  obtain ⟨client, linked⟩ := (dom stid).2 ⟨_, here⟩
  have hlink : helper_link tl stid client := ⟨f, inj, dom, link_match, linked⟩
  obtain ⟨outgoing, hit⟩ := link_match stid client rid_help (arg_help, N_help) linked here
  obtain ⟨⟨s', t'⟩, phase, hc⟩ := owner_at_Some_inv _ _ _ hit
  have running : PartialMap.get? reqmap rid_help = some help_state.InProgress :=
    Hreqmap.2.2.1 client _ _ _ hit
  obtain ⟨hc_rel, hc_wf⟩ := Hlookup _ _ _ _ hc
  have ne : client ≠ stid := by
    intro h
    subst client
    have howner := owner_at_lookup _ _ _ _ Htl
    rw [howner] at hit
    exact Hforeign (congrArg Prod.fst (Option.some.inj hit.symm))
  have hincoming := help_rel_helpee_incoming_steps mn msk jobs
    phase N_help rid_help arg_help outgoing s' t' hc_rel
  cases hincoming with
  | helpee_incoming_current_owned | helpee_incoming_current_help =>
      exact False.elim (ne hc_wf.1)
  | helpee_incoming_runnable _ _ k' noncurrent src claim done =>
      subst s'
      have scheduled : ∃ (m : Nat) (ro : Option SAny.t.{g}), ths[m]? = some (client, ro) := by
        cases phase with
        | OwnerPrehelp => exact False.elim (ne hc_wf.1)
        | _ => exact hc_wf
      obtain ⟨mtid', ro', slot'⟩ := scheduled
      have result := owner_callbacks mn msk jobs rr ctx rs_t rs_s WF WFS tl mtid stid ths
        st_ctx HCIH Hlookup Hst_src Hst_tgt reqmap N rid st incoming k_s k_t cont_s Hview Hkont
        N_help rid_help mtid' client Hforeign running ne
        (Iris.Std.List.lookup_lt_Some Htl) ⟨ro', slot'⟩ _ _ _ hc phase outgoing k' noncurrent claim done
        (fun ret helper helpee => reqmap_rel_owner_inprogress_done tl reqmap stid client rid st
          rid_help (arg_help, N_help) ret _ helper _ helpee OwnerPrehelpResume OwnerPrehelp phase
          incoming outgoing Hforeign Htl hc Hreqmap hlink)
        (fun arg helper helpee => reqmap_rel_of_map_equiv _ _ _
          (PartialMap.equiv.symm _ _ (Iris.Std.insert_id running))
          (reqmap_rel_owner_id_2 tl reqmap stid client rid st
          rid_help (arg_help, N_help) (arg, N_help) _ helper _ helpee OwnerPrehelpResume phase
          incoming outgoing Hforeign Htl hc Hreqmap hlink))
      refine ForeignJob.run_resume mn msk jobs _ result.1 arg_help rt rs ps pt ?_ ?_ ?_ Hres
        result.2.1 result.2.2
      · simp [ownerContext, hc]
      · simp [ownerContext, Htl]
      · simp [ownerContext, Htl, Htgt_eq]


end HelpingOnOff

end
end CRIS
