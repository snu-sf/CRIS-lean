/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofContinue
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # A request owner helping its own job

The `help_rel_owner_helper_inprogress` branch of `helping_sim_owner` in
`library/helping/HelpingOnOffOwner.v`.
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

def owner_self_after_assume_s (N : Option Namespace) (arg : SAny.t.{g})
    (ktr_s : Any.t.{g+1} → CT) : CT :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  ret <- ⇓sb(MS) (TR (ITree.iter (fun arg =>
    YN N ;;; SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg)) arg)) ;;
  ⇓sb(MS) (TR (YN N)) ;;;
  ktr_s (Any.upcast (T := SAny.t.{g}) ret)

def owner_self_after_assume_t (N : Option Namespace) (arg : SAny.t.{g}) (rid : Nat)
    (ktr_t : Any.t.{g+1} → CT) : CT :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  ret <- ⇓sb(MS) (TR (ITree.iter (fun arg =>
    YN N ;;; SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg)) arg)) ;;
  ⇓sb(MS) (AG N) ;;;
  ⇓sb(MS) (AA N) ;;;
  ⇓sb(MS) (TR (trigger (E := agE.{g+1} «Σ») (F := CE) EventUnit.{g+1}
    (agE.Assume (HelpDone rid ret)))) ;;;
  ktr_t unitVal

theorem helping_onoff_owner_helper_loop
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (WF : Mod.wf
      (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (WFS : Mod.wf
      (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (rt rs : GRAUR «Σ»)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (reqmap : GMap Nat help_state.{g})
    (itr_s itr_tgt0 : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (arg : SAny.t.{g}) (N : Option Namespace) (rid : Nat)
    (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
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
          some (ThreadOwner OwnerPrehelpResume (rid, help_state.InProgress, (none, none)))))
    (Hreqmap : reqmap_rel tl reqmap)
    (Hkont : ∀ ret itr_s', itr_s' = helpee_done_owned_s
        (Γ := Γ) (α := α) (β := β) (τ := τ) mn N ret ktr_s →
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) jobs itr_s'
        (⇓cris (ktr_t (Any.upcast (T := SchUnit.{g}) (ULift.up ()))))
        (some (ThreadOwner OwnerPrehelpResume (rid, .Done ret, (none, none))))) :
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
      (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
        ret_src.2 = ret_tgt.2) smj_top smj_top
      (interpThread
        (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
        stid
        ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).set stid (⇓cris (owner_self_after_assume_s (Γ := Γ) (α := α)
          (β := β) (τ := τ) mn jobs N arg ktr_s)))
        (yieldSrcState ths mtid st_ctx, rs))
      (interpThread
        (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
        stid
        ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).set stid (⇓cris (owner_self_after_assume_t (Γ := Γ) (α := α)
          (β := β) (τ := τ) mn jobs N arg rid ktr_t)))
        (yieldTgtState ths mtid st_ctx, rt)) := by
  let progS := prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s
  let progT := prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t
  let tpS := tl.map (fun x => x.1.1)
  let tpT := tl.map (fun x => x.1.2)
  let RR := fun x y : threadRet.{g+1} «Σ» => x.2 = y.2
  let priv : iProp «Σ» := iprop(HelpingResources.HelpAuth reqmap ∗ HelpingResources.HelpRun reqmap)
  let loopS := owner_self_after_assume_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N
  let loopT := owner_self_after_assume_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N
  let job := fun a => YN N ;;; SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs a)
  let jobK (x : SAny.t.{g} ⊕ SAny.t.{g}) : itree CE SAny.t.{g} :=
    ITree.on_left x (fun a => Tau (ITree.iter job a))
  let yieldN : itree CE Unit := ⇓sb(MS) (TR (YN N))
  let postS (ret : SAny.t.{g}) : CT :=
    yieldN ;;; ktr_s (Any.upcast (T := SAny.t.{g}) ret)
  let doneT (ret : SAny.t.{g}) : CT :=
    ⇓sb(MS) (TR (trigger (E := agE.{g+1} «Σ») (F := CE) EventUnit.{g+1}
      (agE.Assume (HelpDone rid ret)))) ;;;
    ktr_t unitVal
  let postT (ret : SAny.t.{g}) : CT :=
    ⇓sb(MS) (AG N) ;;; ⇓sb(MS) (AA N) ;;; doneT ret
  let ks x : CT := r <- ⇓sb(MS) (TR (jobK x)) ;; postS r
  let kt x : CT := r <- ⇓sb(MS) (TR (jobK x)) ;; postT r
  let runS a : CT := x <- ⇓sb(MS) (TR (SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs a))) ;; ks x
  let runT a : CT := x <- ⇓sb(MS) (TR (SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs a))) ;; kt x
  have hs : stid < tpS.length := by simpa [tpS] using Hstid_cur_length
  have ht : stid < tpT.length := by simpa [tpT] using Hstid_cur_length
  have Hcontinue :=
    helping_onoff_continue_tag_active (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx HCIH Hstid_cur_length Hlookup Hst_src
  let loopRel : GSimRel.{g+1,g+2,g+2} := fun R₁ R₂ RR' ps pt src tgt =>
    R₁ = threadRet.{g+1} «Σ» ∧ R₂ = threadRet.{g+1} «Σ» ∧ HEq RR' RR ∧
    ∃ (rt' rs' : GRAUR «Σ») (a : SAny.t.{g}), ps = smj_bot ∧ pt = smj_bot ∧
      HEq src (interpThread progS stid (tpS.set stid (⇓cris (loopS a ktr_s)))
        (yieldSrcState ths mtid st_ctx, rs')) ∧
      HEq tgt (interpThread progT stid (tpT.set stid (⇓cris (loopT a rid ktr_t)))
        (yieldTgtState ths mtid st_ctx, rt')) ∧
      HelpingResources.res_rel (hhelp := hhelp) reqmap rt' rs'
  refine GSimAux.gsim_flag (p_s1 := smj_bot) (p_t1 := smj_bot)
    (smj_le_bot smj_top) (smj_le_bot smj_top) ?_
  gcofix CIH2 using (Paco.gpaco7_cofix (gf_mon := gsim_mon)) with rr2
  case l => exact loopRel
  case a => exact ⟨rfl, rfl, HEq.rfl, rt, rs, arg, rfl, rfl, HEq.rfl, HEq.rfl, Hres⟩
  case obg =>
    rename_i LEg
    intro R₁ R₂ RR' ps pt src tgt Hloop
    rcases Hloop with ⟨h₁, h₂, hRR, rt1, rs1, a, hps, hpt, hsrc, htgt, Hrs1, Hr1⟩
    cases h₁
    cases h₂
    cases hRR
    cases hps
    cases hpt
    cases hsrc
    cases htgt
    refine gsim_Yield_tgt (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs) (r := Bot7) (g := rr2)
      priv N RR smj_bot smj_bot stid stid
      (tpS.set stid (⇓cris (loopS a ktr_s)))
      (tpT.set stid (⇓cris (loopT a rid ktr_t)))
      (HelpingOff.scopes mn) (runS a) (runT a)
      ctx st_ctx rs_t rs_s ths mtid mtid rt1 rs1 WFS WF
      Hst_src Hst_tgt Hrs1 Hr1 ?_ ?_ ?_ ?_
    · rw [List.getElem?_set_self hs]
      unfold loopS owner_self_after_assume_s
      rw [itreeS.unfold_iter]
      simp only [runS, ks, jobK, job, postS, yieldN, SRed.bind, SBRed.bind, itreeS.bind_bind,
        ITree.on_left]
    · rw [List.getElem?_set_self ht]
      unfold loopT owner_self_after_assume_t
      rw [itreeS.unfold_iter]
      simp only [runT, kt, jobK, job, postT, doneT, SRed.bind, SBRed.bind, itreeS.bind_bind,
        ITree.on_left]
    · rw [List.set_set, List.set_set]
      refine gsim_yield_namespace_src_none (Γ := Γ) (α := α) (β := β) (τ := τ)
        N RR smj_top smj_top _ _ _ _ (HelpingOff.scopes mn) (runS a) _ _ ?_ ?_
      · rw [List.getElem?_set_self hs]
      rw [List.set_set]
      refine GSimAux.gsim_flag (p_s1 := smj_bot) (p_t1 := smj_bot)
        (smj_le_bot smj_top) (smj_le_bot smj_top) ?_
      refine gsim_jobs_both_view (Γ := Γ) (α := α) (β := β) (τ := τ)
        priv (jobs a) RR _ _ progS progT stid stid tpS tpT
        (∅ : specmap.{g+1} «Σ») ks kt rt1 rs1 mn hs ht Hrs1 Hr1 ?_
      intro rt2 rs2 result Hrs2 Hr2
      cases result with
      | inl a' =>
          refine gsim_tau_src (k := loopS a' ktr_s) (Hi := ?_) ?_
          · rw [List.getElem?_set_self hs]
            simp only [loopS, owner_self_after_assume_s, ks, jobK, job, postS, yieldN, ITree.on_left,
              SRed.tau, SBRed.tau, itreeS.bind_tau]
          refine gsim_tau_tgt (k := loopT a' rid ktr_t) (Hi := ?_) ?_
          · rw [List.getElem?_set_self ht]
            simp only [loopT, owner_self_after_assume_t, kt, jobK, job, postT, doneT, ITree.on_left,
              SRed.tau, SBRed.tau, itreeS.bind_tau]
          rw [List.set_set, List.set_set]
          apply Paco.gpaco7_step (gf_mon := gsim_mon)
          apply _gsim.gsim_progress (ps0 := smj_bot) (pt0 := smj_bot)
          · gbase
            apply CIH2
            exact ⟨rfl, rfl, HEq.rfl, rt2, rs2, a', rfl, rfl, HEq.rfl, HEq.rfl, Hrs2, Hr2⟩
          · rfl
          · rfl
      | inr ret =>
          refine gsim_yield_namespace_src_true_guarantee_tgt
            (Γ := Γ) (α := α) (β := β) (τ := τ) priv N RR smj_bot smj_bot
            _ _ progS progT stid stid _ _ (HelpingOff.scopes mn)
            (ktr_s (Any.upcast (T := SAny.t.{g}) ret))
            (fun _ => ⇓sb(MS) (AA N) ;;; doneT ret) rt2 rs2 ?_ ?_ Hrs2 Hr2 ?_
          · rw [List.getElem?_set_self hs]
            simp only [ks, postS, yieldN, jobK, ITree.on_left, SRed.ret, SBRed.ret, itreeS.bind_ret_l]
          · rw [List.getElem?_set_self ht]
            simp only [kt, postT, jobK, ITree.on_left, SRed.ret, SBRed.ret, itreeS.bind_ret_l]
          intro rt3 rs3 Hrs3 Hr3
          rw [List.set_set, List.set_set]
          let callCont (_ : Any.t.{g+1}) : CT := ⇓sb(MS) (AA N) ;;; postS ret
          let call : CT := Sch.yieldCall (E := CE) ;;; callCont unitVal
          refine gsim_tau_src (k := call) (Hi := ?_) ?_
          · rw [List.getElem?_set_self hs]
            unfold call callCont postS yieldN
            rw [SRed.bind, Sch.yieldCall, SRed.call, SBRed.bind, SBRed.tau, itreeS.bind_tau]
            rw [show PartialMap.get? (∅ : specmap.{g+1} «Σ»).1
                (fname.funid (fn_name SchHdr.yield)) = none by exact Iris.Std.lookup_empty]
            simp only [SModTr.HoareCall]
            unfold SModTr.triggerCall itreeS.trigger ITree.trigger
            rw [SBRed.vis, itreeS.bind_tau]
            simp only [subevent_call_cris_eq, msk_scp, msk_true, SB.msk_default,
              Bool.true_or, Bool.cond_true, SRed.bind, option_Assume_sred (τ := τ),
              SBRed.bind, SBRed.ret, itreeS.bind_bind]
          rw [List.set_set]
          refine gsim_sch_yield_call_src_to_of_current
            (Γ := Γ) (α := α) (β := β) (τ := τ) (mn := mn) (msk := msk) (jobs := jobs)
            RR smj_top smj_bot ctx rs_s st_ctx ths mtid stid mtid stid
            _ _ progT stid _ callCont rs3 WFS Hst_src Hrs3 ?_ ?_ ?_
          · intro _ Hmtid
            rw [List.getElem?_map, Hmtid]
            rfl
          · rw [List.getElem?_set_self hs]
            rfl
          intro ro_cur Hmtid
          rw [List.set_set]
          refine gsim_tau_src (k := callCont unitVal) (Hi := ?_) ?_
          · rw [List.getElem?_set_self hs]
          rw [List.set_set]
          refine gsim_option_Assume_both_view (Γ := Γ) (α := α) (β := β) (τ := τ)
            priv N RR smj_top smj_bot _ _ progS progT stid stid _ _ (HelpingOff.scopes mn)
            (fun _ => postS ret) (fun _ => doneT ret) rt3 rs3 ?_ ?_ Hrs3 Hr3 ?_
          · rw [List.getElem?_set_self hs]
          · rw [List.getElem?_set_self ht]
          intro rt4 rs4 Hrs4 Hr4
          rw [List.set_set, List.set_set]
          have Hip := reqmap_rel_Some reqmap rid tl stid _ _ _ _ Htl Hreqmap
          obtain ⟨rt5, Hrt5, Hdone, Hres5⟩ :=
            HelpingResources.res_rel_publish reqmap rt4 rs4 rid ret Hip ⟨Hrs4, Hr4⟩
          refine gsim_Assume_tgt (P := HelpDone rid ret)
            (k := fun _ => ktr_t unitVal) (Hi := ?_) ?_
          · rw [List.getElem?_set_self ht]
            unfold doneT itreeS.trigger ITree.trigger
            rw [SRed.vis_agE, SBRed.vis]
            simp only [subevent_ag_cris_eq, msk_scp, msk_true, SB.msk_default,
              Bool.true_or, Bool.cond_true, crisAssume, SRed.ret, SBRed.ret]
            rfl
          refine ⟨rt5, Hrt5, Hdone, ?_⟩
          rw [List.set_set]
          refine Paco.gpaco7_mon ?_ (by intro _ _ _ _ _ _ _ h; exact h) LEg
          refine Hcontinue rt5 rs4 _ Hres5 Hst_tgt _ _
            (some (ThreadOwner OwnerPrehelpResume (rid, .Done ret, (none, none))))
            (Hkont ret _ ?_) ?_ mtid stid trivial
          · rw [helpee_done_owned_s_after_assume]
            simp only [postS, yieldN, HelpingOn.scopes, HelpingOff.scopes, SBRed.ret, itreeS.bind_ret_l]
          · let es := (helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ)
                mn jobs N a ktr_s,
              helper_inprogress_t (Γ := Γ) (α := α) (β := β) (τ := τ)
                mn jobs N N a rid ktr_t)
            let pend := some (ThreadOwner OwnerPrehelpResume (rid, .Pend N a, (none, none)))
            have Hpend := reqmap_rel_inprogress_pend tl reqmap stid _ es rid N a
              OwnerPrehelpResume OwnerPrehelpResume Htl Hreqmap
            have Hget : (tl.set stid (es, pend))[stid]? = some (es, pend) :=
              List.getElem?_set_self Hstid_cur_length
            have Hfinal := reqmap_rel_pend _ _ stid es
              (⇓cris (postS ret), ⇓cris (ktr_t unitVal))
              rid (.Done ret) N a none OwnerPrehelpResume OwnerPrehelpResume Hget Hpend
            rw [List.set_set, LawfulPartialMap.insert_insert_same] at Hfinal
            exact Hfinal
    · intro Hself
      refine ⟨Hself, ?_⟩
      intro mtid' stid' Hnext
      refine ⟨mtid', stid', Hnext, ?_⟩
      intro rt5 rs5 Hrs5 Hr5
      rw [List.set_set, List.set_set]
      refine Paco.gpaco7_mon ?_ (by intro _ _ _ _ _ _ _ h; exact h) LEg
      refine Hcontinue rt5 rs5 reqmap ⟨Hrs5, Hr5⟩ Hst_tgt _ _
        (some (ThreadOwner OwnerPrehelpResume (rid, .InProgress, (none, none))))
        ?_ ?_ mtid' stid' trivial
      · refine help_rel.help_rel_owner_helper_inprogress a N rid _ _ ktr_s ktr_t ?_ ?_ Hkont
        · simp only [helpee_inprogress_s, runS, job, ks, jobK, postS, yieldN,
            SRed.bind, SBRed.bind, SRed.ret, SBRed.ret, itreeS.bind_bind, itreeS.bind_ret_l]
          congr
          funext _
          congr
          funext _
          congr
          funext x
          cases x <;> rfl
        · simp only [helper_inprogress_t, runT, job, kt, jobK, postT, doneT,
            SRed.bind, SBRed.bind, itreeS.bind_bind, option_Guarantee_sred (τ := τ),
            option_Assume_sred (τ := τ)]
          congr
          funext _
          congr
          funext _
          congr
          funext x
          cases x <;> rfl
      · exact reqmap_rel_id _ _ _ _ _ _ Htl Hreqmap

theorem helping_onoff_case_owner_helper_inprogress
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
    (arg : SAny.t.{g}) (N : Option Namespace) (rid : Nat)
    (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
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
          some (ThreadOwner OwnerPrehelpResume (rid, help_state.InProgress, (none, none)))))
    (Hreqmap : reqmap_rel tl reqmap)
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
      itr_tgt0 = helper_inprogress_t (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn jobs N N arg rid ktr_t)
    (Hkont : ∀ ret itr_s', itr_s' = helpee_done_owned_s
        (Γ := Γ) (α := α) (β := β) (τ := τ) mn N ret ktr_s →
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) jobs itr_s'
        (⇓cris (ktr_t (Any.upcast (T := SchUnit.{g}) (ULift.up ()))))
        (some (ThreadOwner OwnerPrehelpResume (rid, .Done ret, (none, none))))) :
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
  rw [Hsrc_eq] at Htid_src
  rw [Htgt_eq] at Htid_tgt
  let loopS := owner_self_after_assume_s (Γ := Γ) (α := α) (β := β) (τ := τ)
    mn jobs N arg ktr_s
  let loopT := owner_self_after_assume_t (Γ := Γ) (α := α) (β := β) (τ := τ)
    mn jobs N arg rid ktr_t
  refine gsim_tau_src (k := ⇓sb(MS) (AA N) ;;; loopS) (Hi := ?_) ?_
  · rw [Htid_src]
    unfold loopS owner_self_after_assume_s helpee_inprogress_s
    rw [itreeS.unfold_iter]
    simp only [SRed.bind, SBRed.bind, SRed.ret, SBRed.ret, itreeS.bind_bind,
      itreeS.bind_ret_l, ITree.on_left]
    congr
    funext _
    congr
    funext _
    congr
    funext x
    cases x <;> rfl
  refine gsim_tau_tgt (k := ⇓sb(MS) (AA N) ;;; loopT) (Hi := ?_) ?_
  · rw [Htid_tgt]
    unfold loopT owner_self_after_assume_t helper_inprogress_t
    rw [itreeS.unfold_iter]
    simp only [SRed.bind, SBRed.bind, itreeS.bind_bind, ITree.on_left,
      option_Guarantee_sred (τ := τ), option_Assume_sred (τ := τ)]
    congr
    funext _
    congr
    funext _
    congr
    funext x
    cases x <;> rfl
  refine gsim_option_Assume_both_view (Γ := Γ) (α := α) (β := β) (τ := τ)
    (iprop(HelpingResources.HelpAuth reqmap ∗ HelpingResources.HelpRun reqmap) : iProp «Σ»)
    N _ smj_top smj_top _ _ _ _ stid stid _ _ (HelpingOff.scopes mn)
    (fun _ => loopS) (fun _ => loopT) rt rs ?_ ?_ Hres.1 Hres.2 ?_
  · rw [List.getElem?_set_self (by simpa using Hstid_cur_length)]
  · rw [List.getElem?_set_self (by simpa using Hstid_cur_length)]
  intro rt1 rs1 Hrs1 Hr1
  rw [List.set_set, List.set_set]
  exact helping_onoff_owner_helper_loop (Γ := Γ) (α := α) (β := β) (τ := τ)
    mn msk jobs rr ctx rs_t rs_s WF WFS rt1 rs1 tl mtid stid ths st_ctx reqmap
    itr_s itr_tgt0 arg N rid ktr_s ktr_t HCIH Hstid_cur_length Hlookup Hst_src Hst_tgt
    ⟨Hrs1, Hr1⟩ Htl Hreqmap Hkont

end HelpingOnOff

end
end CRIS
