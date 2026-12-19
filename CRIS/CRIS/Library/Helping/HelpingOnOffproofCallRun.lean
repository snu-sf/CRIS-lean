/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofCases
public import CRIS.Library.Helping.HelpingOnOffproofPrehelpChoice
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off call Helping.run case

Part of the simulation in `library/helping/HelpingOnOffOrdinary.v`.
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
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 8000000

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

/-- Issue a fresh pending ticket. The prehelp loop may yield, wait or call
`Helping.help` before the owner claims its own job. -/
theorem helping_onoff_case_call_run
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
    (ktr_t ktr_s : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
    (ctx_call : Mod.t.{g+1} «Σ»)
    (rs_s_call rs_t_call : GRAUR «Σ»)
    (fn : String) (arg : Any.t.{g+1})
    (CIH :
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
      tl[stid]? = some ((itr_s, itr_tgt0), none))
    (Hreqmap : reqmap_rel tl reqmap)
    (Htid_src :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? = some itr_s)
    (Htid_tgt :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? = some itr_tgt0)
    (Hrun : fname.funid fn = fname.funid (Helping.run mn))
    (Hwf : Mod.wf ((HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs ★
        CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))) ★
        ctx_call))
    (Hsrc_eq :
      itr_s = (bd <- unwrapU (E := (lmodE.{g+1} (GRAUR «Σ»)))
          ((prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx_call rs_s_call) fn) ;;
        x <- bd arg ;; ⇓cris (ktr_s x)))
    (Htgt_eq :
      itr_tgt0 = (bd <- unwrapU (E := (lmodE.{g+1} (GRAUR «Σ»)))
          ((prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx_call rs_t_call) fn) ;;
        x <- bd arg ;; ⇓cris (ktr_t x)))
    (Hkont :
      ∀ ret : Any.t.{g+1},
        help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
          (mn := mn) (msk := msk) jobs
          (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) :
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
  have Hcontinue_tag_active :=
    helping_onoff_continue_tag_active
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx
      CIH Hstid_cur_length Hlookup Hst_src
  rw [Hsrc_eq] at Htid_src
  rw [Htgt_eq] at Htid_tgt
  have WFS_call :
      Mod.wf (mod_src (Γ := Γ) (α := α) (β := β)
        (τ := τ) mn msk jobs ★ ctx_call) := by
    exact wf_src (Γ := Γ) (α := α) (β := β)
      (τ := τ) mn msk jobs ctx_call Hwf
  injection Hrun with Hrun'
  cases Hrun'
  rw [prog_s_run (Γ := Γ) (α := α) (β := β)
    (τ := τ) mn msk jobs ctx_call rs_s_call
    WFS_call] at Htid_src
  rw [prog_t_run (Γ := Γ) (α := α) (β := β)
    (τ := τ) mn msk jobs ctx_call rs_t_call Hwf]
    at Htid_tgt
  let afterRun_s :
      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    x <- ⇓sb(msk_scp (HelpingOff.scopes mn)
      msk_true)
      (SModTr.trans (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (HelpingOff.run (Γ := Γ) (α := α)
          (β := β) jobs arg)) ;;
    ktr_s x
  let afterRun_t :
      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    x <- ⇓sb(msk_scp (HelpingOn.scopes mn)
      msk_true)
      (SModTr.trans (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (HelpingOn.run (Γ := Γ) (α := α)
          (β := β) mn jobs arg)) ;;
    ktr_t x
  refine gsim_tau_src (k := afterRun_s) (Hi := by
    simpa [afterRun_s, run_s, HelpingOff.run,
      unwrapU, Red.bind, Red.tau, SBRed.bind,
      SBRed.tau, itreeS.bind_bind,
      itreeS.bind_ret_l, itreeS.bind_tau]
      using Htid_src) ?_
  refine gsim_tau_tgt (k := afterRun_t) (Hi := by
    simpa [afterRun_t, run_t, HelpingOn.run,
      unwrapU, Red.bind, Red.tau, SBRed.bind,
      SBRed.tau, itreeS.bind_bind,
      itreeS.bind_ret_l, itreeS.bind_tau]
      using Htid_tgt) ?_
  have Hstid_src_map_length :
      stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»))).length := by
    simpa [List.length_map] using Hstid_cur_length
  have Hstid_tgt_map_length :
      stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»))).length := by
    simpa [List.length_map] using Hstid_cur_length
  cases Harg :
      Any.downcast
        (T := Option Namespace × SAny.t.{g})
        arg with
  | none =>
      refine gsim_Take_src
        (X := EventProp.{g+1} False)
        (k := fun h : EventProp.{g+1} False =>
          False.elim
            (C := Citree.{g+1}
              (crisE.{g+1} «Σ») Any.t.{g+1})
            h.down.down) (Hi := by
          simp only [List.getElem?_set_self
            Hstid_src_map_length, Option.some.injEq]
          dsimp [afterRun_s]
          rw [show
            SModTr.trans (Γ := Γ) (α := α)
              (β := β)
              (∅ : specmap.{g+1} «Σ»)
              (HelpingOff.run (Γ := Γ) (α := α)
                (β := β) jobs arg) =
            impossibleU (E := crisE.{g+1} «Σ»)
              (A := Any.t.{g+1}) by
            simp [HelpingOff.run, Harg, unwrapU,
              impossibleU_bind,
              smod_impossibleU_eq (Γ := Γ)
                (α := α) (β := β)
                (sp := (∅ : specmap.{g+1} «Σ»))]]
          rw [sandbox_impossibleU_eq
            (msk := msk_scp (HelpingOff.scopes mn)
              msk_true)]
          rw [impossibleU_bind]
          rw [impossibleU_eq_crisTake]) ?_
      intro h
      exact False.elim h.down.down
  | some narg =>
      rcases narg with ⟨Nhelpee, j⟩
      have Hfresh_exists : ∃ rid : Nat,
          PartialMap.get? reqmap rid = none := by
        rcases Iris.Std.List.fresh
            ((Iris.Std.LawfulFiniteMap.toList reqmap).map Prod.fst) with
          ⟨rid, Hrid⟩
        refine ⟨rid, Iris.Std.not_elem_of_dom_1 ?_⟩
        intro Hdom
        rw [Iris.Std.elem_of_dom] at Hdom
        rcases Option.isSome_iff_exists.mp Hdom with ⟨st, Hlookup⟩
        apply Hrid
        exact List.mem_map.mpr ⟨(rid, st),
          Iris.Std.LawfulFiniteMap.toList_get.mpr Hlookup, rfl⟩
      let rid : Nat := Classical.choose Hfresh_exists
      have Hfresh : PartialMap.get? reqmap rid = none :=
        Classical.choose_spec Hfresh_exists
      let reqmap_pend : GMap Nat help_state.{g} :=
        PartialMap.insert reqmap rid
          (help_state.Pend Nhelpee j)
      let afterTake_t (rid0 : EventNat.{g+1}) :
          Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
        x <- ⇓sb(msk_scp (HelpingOn.scopes mn)
          msk_true)
          (SModTr.trans (Γ := Γ) (α := α)
            (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume (HelpingResources.HelpPend
                  rid0.down Nhelpee j)) ;;;
              HelpingOn.prehelp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn Nhelpee ;;;
              HelpingOn.try_run
                (Γ := Γ) (α := α) (β := β)
                mn jobs rid0.down)) ;;
        ktr_t x
      refine gsim_Take_tgt
        (X := EventNat.{g+1}) (k := afterTake_t)
        (Hi := by
          simp only [List.getElem?_set_self
            Hstid_tgt_map_length, Option.some.injEq,
            afterRun_t, HelpingOn.run, Harg,
            unwrapU, SRed.ret, SBRed.ret,
            itreeS.bind_ret_l, afterTake_t,
            itreeS.trigger, ITree.trigger]
          rw [SRed.bind]
          rw [SBRed.bind]
          rw [SRed.vis_coreE]
          rw [SBRed.vis]
          simp only [subevent_core_cris_eq, msk_scp,
            msk_true, SB.msk_default, Bool.true_or,
            Bool.cond_true, crisTake, crisCore, SRed.ret,
            SBRed.ret, itreeS.bind_bind,
            itreeS.bind_ret_l]
          rfl) ?_
      refine ⟨(ULift.up rid : EventNat.{g+1}), ?_⟩
      rw [List.set_set]
      let afterAssume_t : Unit →
          Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
        fun _ =>
          x <- ⇓sb(msk_scp (HelpingOn.scopes mn)
            msk_true)
            (SModTr.trans (Γ := Γ) (α := α)
              (β := β)
              (∅ : specmap.{g+1} «Σ»)
              (HelpingOn.prehelp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn Nhelpee ;;;
              HelpingOn.try_run
                (Γ := Γ) (α := α) (β := β)
                mn jobs rid)) ;;
          ktr_t x
      rcases HelpingResources.res_rel_issue
          reqmap rt rs rid Nhelpee j Hfresh Hres with
        ⟨rt1, Hrt1, Hissue, Hres1⟩
      refine gsim_Assume_tgt
        (P := HelpingResources.HelpPend rid Nhelpee j)
        (k := afterAssume_t)
        (Hi := by
          simp only [List.getElem?_set_self
            Hstid_tgt_map_length, Option.some.injEq,
            afterTake_t, afterAssume_t,
            itreeS.trigger, ITree.trigger]
          rw [SRed.bind]
          rw [SBRed.bind]
          rw [SRed.vis_agE]
          rw [SBRed.vis]
          simp only [subevent_ag_cris_eq, msk_scp,
            msk_true, SB.msk_default, Bool.true_or,
            Bool.cond_true, crisAssume, SRed.ret, SBRed.ret,
            itreeS.bind_bind, itreeS.bind_ret_l]
          rfl) ?_
      refine ⟨rt1, Hrt1, Hissue, ?_⟩
      rw [List.set_set]
      have Hrs1 := Hres1.1
      have Hr1 := Hres1.2
      let afterYield_s :
          Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
        ret <- ⇓sb(msk_scp (HelpingOff.scopes mn)
          msk_true)
          (SModTr.trans (Γ := Γ) (α := α)
            (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (ret <- SB.sandbox
              (msk_pure («Σ» := «Σ»))
              (jobs j) ;;
            ret <- match ret with
              | Sum.inl arg1 =>
                  Tau (ITree.iter (fun arg =>
                    Sch.yield_namespace
                      (E := crisE.{g+1} «Σ»)
                      («Σ» := «Σ») (α := α)
                      (β := β) Nhelpee ;;;
                    SB.sandbox
                      (msk_pure («Σ» := «Σ»))
                      (jobs arg)) arg1)
              | Sum.inr ret =>
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := SAny.t.{g}) ret ;;
            Sch.yield_namespace
              (E := crisE.{g+1} «Σ»)
              («Σ» := «Σ») (α := α) (β := β)
              Nhelpee ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := SAny.t.{g}) ret)) ;;
        ktr_s (Any.upcast (T := SAny.t.{g}) ret)
      let afterYield_t :
          Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
        x <- ⇓sb(msk_scp (HelpingOff.scopes mn)
          msk_true)
          (SModTr.trans (Γ := Γ) (α := α)
            (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (HelpingOn.try_run (Γ := Γ)
              (α := α) (β := β) mn jobs rid)) ;;
        ktr_t x
      let prehelp_t := prehelpAfterYield (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn jobs Nhelpee rid ktr_t
      refine gsim_Yield_tgt (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) (mn := mn) (msk := msk)
        (jobs := jobs) (r := Bot7) (g := rr)
        (iprop(HelpingResources.HelpAuth reqmap_pend ∗
          HelpingResources.HelpRun reqmap_pend) : iProp «Σ»)
        Nhelpee
        (fun ret_src ret_tgt :
          threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2)
        smj_top smj_top stid stid
        ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))).set
          stid (⇓cris afterRun_s))
        ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).set
          stid (⇓cris (afterAssume_t ())))
        (HelpingOff.scopes mn) afterYield_s
        prehelp_t ctx st_ctx rs_t rs_s ths mtid mtid
        rt1 rs WFS WF Hst_src Hst_tgt Hrs1 Hr1 ?_ ?_ ?_ ?_
      · rw [List.getElem?_set_self
          Hstid_src_map_length]
        congr
        dsimp [afterRun_s, afterYield_s,
          HelpingOff.run]
        rw [Harg]
        simp only [unwrapU, SRed.bind, SRed.ret,
          SBRed.bind, SBRed.ret, itreeS.bind_bind,
          itreeS.bind_ret_l]
        rw [itreeS.unfold_iter]
        simp [SRed.bind, SRed.ret, SBRed.bind,
          SBRed.ret, itreeS.bind_bind,
          itreeS.bind_ret_l, ITree.on_left]
        congr
        funext _
        congr
        funext _
        congr
        rename_i _ ret
        cases ret <;> rfl
      · rw [List.getElem?_set_self Hstid_tgt_map_length]
        dsimp only [afterAssume_t]
        rw [prehelp_yield_choice (Γ := Γ) (α := α) (β := β) (τ := τ)]
        rfl
      · rw [List.set_set, List.set_set]
        refine gsim_Choose_tgt (X := ULift.{g+2,0} Bool)
          (k := prehelpAfterAgain (Γ := Γ) (α := α) (β := β) (τ := τ)
            mn jobs Nhelpee rid ktr_t)
          (Hi := List.getElem?_set_self Hstid_tgt_map_length) ?_
        rintro ⟨again⟩
        rw [List.set_set]
        cases again
        case true =>
          -- A prehelp iteration either calls help or waits one step.
          refine gsim_Choose_tgt (X := ULift.{g+2,0} Bool)
            (k := prehelpAfterSelect (Γ := Γ) (α := α) (β := β) (τ := τ)
              mn jobs Nhelpee rid ktr_t)
            (Hi := List.getElem?_set_self Hstid_tgt_map_length) ?_
          rintro ⟨selected⟩
          rw [List.set_set]
          let new_s := helpee_inprogress_owned_s (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn jobs Nhelpee j ktr_s
          let new_t := ⇓cris (prehelpAfterSelect (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn jobs Nhelpee rid ktr_t (ULift.up selected))
          let new_tag : HelpThreadTag.{g} := some (.ThreadOwner .OwnerPrehelp
            (rid, .Pend Nhelpee j, none, none))
          have Hrel_new :
              help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
                (mn := mn) (msk := msk) jobs new_s new_t new_tag := by
            cases selected
            · exact .help_rel_owner_prehelp_loop_owned rid Nhelpee ktr_s _ _ _ _ _
                ktr_t (.owner_helping_pend j) rfl Hkont
            · exact .help_rel_owner_prehelp_help_owned rid Nhelpee ktr_s _ _ _ _ _ _
                ktr_t (.owner_helping_pend j) rfl rfl Hkont
          have Howned :
              ⇓cris (⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
                  (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) Nhelpee)) ;;; afterYield_s) = new_s := by
            simp only [new_s, helpee_inprogress_owned_s, owner_helping_job_itr,
              owner_helping_job_k, afterYield_s, HelpingOn.scopes, HelpingOff.scopes,
              yield_namespace_tau_step, SRed.bind, SBRed.bind, SRed.ret, SBRed.ret,
              itreeS.bind_bind, itreeS.bind_ret_l]
            rfl
          rw [Howned]
          exact Hcontinue_tag_active rt1 rs reqmap_pend Hres1 Hst_tgt new_s new_t
            new_tag Hrel_new
            (reqmap_rel_insert_true tl reqmap stid (itr_s, itr_tgt0) (new_s, new_t)
              rid (.Pend Nhelpee j) .OwnerPrehelp
              (Iris.Std.not_elem_of_dom_2 Hfresh) Htl Hreqmap)
            mtid stid ⟨rfl, trivial⟩
        -- Self-help claims the pending ticket after prehelp returns.
        rw [show prehelpAfterAgain (Γ := Γ) (α := α) (β := β) (τ := τ)
          mn jobs Nhelpee rid ktr_t (ULift.up false) = afterYield_t from rfl]
        have Hpending0 :
            PartialMap.get? reqmap_pend rid =
              some (help_state.Pend Nhelpee j) := by
          simp [reqmap_pend, Iris.Std.lookup_insert]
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
                  rid N2.down arg2.down)) ;;;
              ret2 <- ITree.iter (fun arg2 =>
                Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β) N2.down ;;;
                  SB.sandbox (msk_pure («Σ» := «Σ»))
                    (jobs arg2)) arg2.down ;;
              trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume (HelpingResources.HelpDone rid ret2)) ;;;
              Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                (Any.upcast (T := SAny.t.{g}) ret2)
          | some ret2 =>
              trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Guarantee
                  (HelpingResources.HelpDone rid ret2)) ;;;
              Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                (Any.upcast (T := SAny.t.{g}) ret2)
        let k_choose
            (oret : ULift.{g+2,g+1} (Option SAny.t.{g})) :
            Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
          x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β)
              (∅ : specmap.{g+1} «Σ»)
              (tryRunAfterChoose oret)) ;;
          ktr_t x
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
                rid N2.down arg2.down)) ;;;
            ret2 <- ITree.iter (fun arg2 =>
              Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β) N2.down ;;;
                SB.sandbox (msk_pure («Σ» := «Σ»))
                  (jobs arg2)) arg2.down ;;
            trigger (E := agE.{g+1} «Σ»)
              (F := crisE.{g+1} «Σ») EventUnit.{g+1}
              (agE.Assume (HelpingResources.HelpDone rid ret2)) ;;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SAny.t.{g}) ret2)
          let k_N2 (N2 : HelpNamespace.{g+1}) :
              Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
            x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g+1} «Σ») (afterN2 N2)) ;;
            ktr_t x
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
                rid N2.down arg2.down)) ;;;
            ret2 <- ITree.iter (fun arg2 =>
              Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β) N2.down ;;;
                SB.sandbox (msk_pure («Σ» := «Σ»))
                  (jobs arg2)) arg2.down ;;
            trigger (E := agE.{g+1} «Σ»)
              (F := crisE.{g+1} «Σ») EventUnit.{g+1}
              (agE.Assume (HelpingResources.HelpDone rid ret2)) ;;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SAny.t.{g}) ret2)
          let k_arg2
              (arg2 : ULift.{g+2,g+1} SAny.t.{g}) :
              Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
            x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g+1} «Σ») (afterArg2 arg2)) ;;
            ktr_t x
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
              (agE.Assume (HelpingResources.HelpDone rid ret2)) ;;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SAny.t.{g}) ret2)
          let k_pend (_ : Unit) :
              Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
            x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g+1} «Σ») afterPend) ;;
            ktr_t x
          refine gsim_Guarantee_tgt
            (P := HelpingResources.HelpPend
              rid N2.down arg2.down)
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
            reqmap_pend rt1 rs rid N2.down arg2.down rt2
            Hres1 Hupd.2
          rw [Hpending0] at Hclaim
          have Hvalues := Hclaim.1
          simp only [Option.some.injEq,
            help_state.Pend.injEq] at Hvalues
          rcases Hvalues with ⟨HN, Hj⟩
          subst Nhelpee
          subst j
          let Nhelpee : Option Namespace := N2.down
          let j : SAny.t.{g} := arg2.down
          simp only [List.set_set]
          let reqmap_ip : GMap Nat help_state.{g} :=
            PartialMap.insert reqmap_pend rid
              help_state.InProgress
          have Hres2 : HelpingResources.res_rel
              (hhelp := hhelp) reqmap_ip rt2 rs := by
            simpa [reqmap_ip] using Hclaim.2
          have Hrs2 : ✓ rs := Hres2.1
          have Hr2 : (Own rs : iProp «Σ») ⊢
              iprop(|==> (Own rt2 ∗
                HelpingResources.HelpAuth reqmap_ip ∗
                HelpingResources.HelpRun reqmap_ip)) := Hres2.2
          let afterInnerYield_t :
              Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
            x <- ⇓sb(msk_scp (HelpingOff.scopes mn)
              msk_true)
              (x <- SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (ret <- SB.sandbox (msk_pure («Σ» := «Σ»))
                  (jobs j) ;;
                  ret <- ITree.on_left ret (fun arg =>
                    Tau (ITree.iter (fun arg =>
                      Sch.yield_namespace
                        (E := crisE.{g+1} «Σ»)
                        («Σ» := «Σ») (α := α) (β := β)
                        Nhelpee ;;;
                      SB.sandbox (msk_pure («Σ» := «Σ»))
                        (jobs arg)) arg)) ;;
                  trigger (E := agE.{g+1} «Σ»)
                    (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                    (agE.Assume
                      (HelpingResources.HelpDone rid ret)) ;;;
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := Any.t.{g+1})
                    (Any.upcast (T := SAny.t.{g}) ret)) ;;
                Ret (E := crisE.{g+1} «Σ»)
                  (R := Any.t.{g+1}) x) ;;
            ktr_t x
          refine gsim_Yield_tgt (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β)
            (τ := τ) (mn := mn) (msk := msk)
            (jobs := jobs) (r := Bot7) (g := rr)
            (iprop(HelpingResources.HelpAuth reqmap_ip ∗
              HelpingResources.HelpRun reqmap_ip) : iProp «Σ»)
            Nhelpee
            (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
              ret_src.2 = ret_tgt.2)
            smj_top smj_top stid stid
            ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
              (⇓cris ((⇓sb(msk_scp (HelpingOff.scopes mn)
                msk_true)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β) (∅ : specmap.{g+1} «Σ»)
                  (Sch.yield_namespace
                    (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) Nhelpee))) ;;;
                afterYield_s)))
            ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
              (⇓cris (k_pend ())))
            (HelpingOff.scopes mn)
            afterYield_s afterInnerYield_t
            ctx st_ctx rs_t rs_s ths mtid mtid rt2 rs WFS WF
            Hst_src Hst_tgt Hrs2 Hr2 ?_ ?_ ?_ ?_
          · simp [List.getElem?_set_self Hstid_src_map_length]
          · simp [List.getElem?_set_self Hstid_tgt_map_length,
              k_pend, afterPend, afterInnerYield_t,
              Nhelpee, j,
              SRed.bind, SBRed.bind, itreeS.bind_bind]
            rw [itreeS.unfold_iter]
            simp [SRed.bind, SRed.ret, SBRed.bind,
              SBRed.ret, itreeS.bind_bind,
              itreeS.bind_ret_l]
          · rw [List.set_set, List.set_set]
            let yieldBody :
                itree (crisE.{g+1} «Σ») Unit :=
              b <- Sch.choose_optbool
                (E := crisE.{g+1} «Σ») ;;
              match b.down with
              | none =>
                  Ret (E := crisE.{g+1} «Σ») (R := Unit)
                    ()
              | some false =>
                  Sch.yield_namespace
                    (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) Nhelpee
              | some true =>
                  option_Guarantee (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β) Nhelpee ;;;
                  Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
                  option_Assume (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β) Nhelpee ;;;
                  Sch.yield_namespace
                    (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) Nhelpee
            let afterTau_s_direct :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ») yieldBody) ;;;
              afterYield_s
            have Htid_s_tau_direct :
                (((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»))).set
                    stid
                    (⇓cris ((⇓sb(msk_scp
                      (HelpingOff.scopes mn) msk_true)
                      (SModTr.trans (Γ := Γ) (α := α)
                        (β := β) (∅ : specmap.{g+1} «Σ»)
                        (Sch.yield_namespace
                          (E := crisE.{g+1} «Σ»)
                          («Σ» := «Σ») (α := α) (β := β)
                          Nhelpee))) ;;; afterYield_s))))[stid]? =
                  some (⇓cris (Tau afterTau_s_direct)) := by
              simp only [List.getElem?_set_self
                Hstid_src_map_length, Option.some.injEq]
              rw [yield_namespace_unfold]
              simp only [SRed.tau, SBRed.tau,
                itreeS.bind_tau, yieldBody,
                afterTau_s_direct]
              rfl
            refine gsim_tau_src (k := afterTau_s_direct)
              (Hi := Htid_s_tau_direct) ?_
            rw [List.set_set]
            let k_choose_s_direct (b : SchOptBool.{g+1}) :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (match b.down with
                  | none =>
                      Ret (E := crisE.{g+1} «Σ»)
                        (R := Unit) ()
                  | some false =>
                      Sch.yield_namespace
                        (E := crisE.{g+1} «Σ»)
                        («Σ» := «Σ») (α := α) (β := β)
                        Nhelpee
                  | some true =>
                      option_Guarantee (Γ := Γ)
                        («Σ» := «Σ») (α := α) (β := β)
                        Nhelpee ;;;
                      Sch.yieldCall
                        (E := crisE.{g+1} «Σ») ;;;
                      option_Assume (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) Nhelpee ;;;
                      Sch.yield_namespace
                        (E := crisE.{g+1} «Σ»)
                        («Σ» := «Σ») (α := α) (β := β)
                        Nhelpee)) ;;;
              afterYield_s
            have Htid_s_choose_direct :
                (((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»))).set
                    stid
                    (⇓cris afterTau_s_direct))[stid]?) =
                  some (⇓cris
                    (crisChoose SchOptBool.{g+1}
                      k_choose_s_direct)) := by
              simp only [List.getElem?_set_self
                Hstid_src_map_length, Option.some.injEq,
                afterTau_s_direct, yieldBody,
                k_choose_s_direct, Sch.choose_optbool,
                itreeS.trigger, ITree.trigger]
              rw [SRed.bind]
              rw [SRed.vis_coreE]
              rw [SBRed.bind]
              rw [SBRed.vis]
              simp only [subevent_core_cris_eq, msk_scp,
                msk_true, SB.msk_default, Bool.true_or,
                Bool.cond_true, crisChoose, crisCore, SRed.ret,
                SBRed.ret, itreeS.bind_bind,
                itreeS.bind_ret_l]
              rfl
            refine gsim_Choose_src
              (X := SchOptBool.{g+1})
              (k := k_choose_s_direct)
              (Hi := Htid_s_choose_direct) ?_
            refine ⟨ULift.up (none : Option Bool), ?_⟩
            rw [List.set_set]
            have Hsrc_none_direct :
                k_choose_s_direct
                  (ULift.up (none : Option Bool)) =
                  afterYield_s := by
              simp [k_choose_s_direct, SRed.ret,
                SBRed.ret, itreeS.bind_ret_l]
            rw [Hsrc_none_direct]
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
                        Tau (ITree.iter (fun arg =>
                          Sch.yield_namespace
                            (E := crisE.{g+1} «Σ»)
                            («Σ» := «Σ») (α := α)
                            (β := β) Nhelpee ;;;
                          SB.sandbox
                            (msk_pure («Σ» := «Σ»))
                            (jobs arg)) arg1)
                    | Sum.inr ret =>
                        Ret (E := crisE.{g+1} «Σ»)
                          (R := SAny.t.{g}) ret ;;
                  Sch.yield_namespace
                    (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) Nhelpee ;;;
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := SAny.t.{g}) ret')) ;;
              ktr_s (Any.upcast (T := SAny.t.{g}) ret')
            let jobK_t_direct
                (ret : SAny.t.{g} ⊕ SAny.t.{g}) :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              x <- ⇓sb(msk_scp
                (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β) (∅ : specmap.{g+1} «Σ»)
                  (ret' <- ITree.on_left ret (fun arg =>
                    Tau (ITree.iter (fun arg =>
                      Sch.yield_namespace
                        (E := crisE.{g+1} «Σ»)
                        («Σ» := «Σ») (α := α) (β := β)
                        Nhelpee ;;;
                      SB.sandbox (msk_pure («Σ» := «Σ»))
                        (jobs arg)) arg)) ;;
                  trigger (E := agE.{g+1} «Σ»)
                    (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                    (agE.Assume
                      (HelpingResources.HelpDone rid ret')) ;;;
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := Any.t.{g+1})
                    (Any.upcast (T := SAny.t.{g}) ret'))) ;;
              ktr_t x
            have Hsrc_job_direct :
                afterYield_s =
                  (x <- ⇓sb(msk_scp
                    (HelpingOn.scopes mn) msk_true)
                    (SModTr.trans (Γ := Γ) (α := α)
                      (β := β) (∅ : specmap.{g+1} «Σ»)
                      (SB.sandbox (msk_pure («Σ» := «Σ»))
                        (jobs j))) ;;
                  jobK_s_direct x) := by
              simp [afterYield_s, jobK_s_direct, Nhelpee, j,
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
                        (jobs j))) ;;
                  jobK_t_direct x) := by
              simp [afterInnerYield_t, jobK_t_direct, Nhelpee, j,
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
            refine gsim_jobs_both_view (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) (r := Bot7) (g := rr)
              (iprop(HelpingResources.HelpAuth reqmap_ip ∗
                HelpingResources.HelpRun reqmap_ip) : iProp «Σ»)
              (job := jobs j)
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
              (tp_s := tl.map
                (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))
              (tp_t := tl.map
                (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.2 : lmodThread.{g+1} «Σ»)))
              (sp := (∅ : specmap.{g+1} «Σ»))
              (k_s := jobK_s_direct)
              (k_t := jobK_t_direct)
              (res_t := rt2) (res_s := rs) (mn := mn)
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
              tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.1 : lmodThread.{g+1} «Σ»))
            let tpT : List (lmodThread.{g+1} «Σ») :=
              tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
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
                  (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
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
                  Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
                ktr_s (Any.upcast (T := SAny.t.{g}) ret1)
              refine gsim_yield_namespace_src_none
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) (r := Bot7) (gp := rr) Nhelpee
                (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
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
              have Hip : PartialMap.get? reqmap_ip rid =
                  some help_state.InProgress := by
                dsimp [reqmap_ip]
                exact Iris.Std.lookup_insert
              rcases HelpingResources.res_rel_publish
                  reqmap_ip rt1 rs1 rid ret1 Hip
                  ⟨Hrs1, Hr1⟩ with
                ⟨rt4, Hrt4, Hupd4, Hres4⟩
              let k_done (_ : Unit) :
                  Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
                ktr_t (Any.upcast (T := SAny.t.{g}) ret1)
              refine gsim_Assume_tgt
                (P := HelpingResources.HelpDone rid ret1)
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
                    itreeS.bind_bind, itreeS.bind_ret_l]
                  rfl) ?_
              refine ⟨rt4, Hrt4, Hupd4, ?_⟩
              rw [List.set_set]
              let new_s :
                  Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                    Any.t.{g+1} :=
                ⇓cris (ktr_s
                  (Any.upcast (T := SAny.t.{g}) ret1))
              let new_t :
                  Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                    Any.t.{g+1} :=
                ⇓cris (ktr_t
                  (Any.upcast (T := SAny.t.{g}) ret1))
              have Hrel_new :
                  help_rel (Γ := Γ) (α := α) (β := β)
                    (τ := τ) (mn := mn) (msk := msk)
                    jobs new_s new_t none := by
                simpa [new_s, new_t] using
                  Hkont (Any.upcast (T := SAny.t.{g}) ret1)
              let reqmap_done : GMap Nat help_state.{g} :=
                PartialMap.insert reqmap rid
                  (help_state.Done ret1)
              let reqmap_done_ip : GMap Nat help_state.{g} :=
                PartialMap.insert reqmap_ip rid
                  (help_state.Done ret1)
              have Hreqmap_done :
                  reqmap_rel
                    (tl.set stid ((new_s, new_t), none))
                    reqmap_done := by
                have Hreqmap_id :
                    reqmap_rel
                      (tl.set stid ((new_s, new_t), none))
                      reqmap := by
                  exact reqmap_rel_id stid
                    (itr_s, itr_tgt0) (new_s, new_t)
                    none tl reqmap Htl Hreqmap
                exact reqmap_rel_insert_false
                  (tl.set stid ((new_s, new_t), none))
                  reqmap rid ret1
                  (Iris.Std.not_elem_of_dom_2 Hfresh)
                  Hreqmap_id
              have Hreqmap_new :
                  reqmap_rel
                    (tl.set stid ((new_s, new_t), none))
                    reqmap_done_ip := by
                refine reqmap_rel_of_map_equiv
                  (tl.set stid ((new_s, new_t), none))
                  reqmap_done reqmap_done_ip ?_
                  Hreqmap_done
                dsimp [reqmap_done_ip, reqmap_done,
                  reqmap_ip, reqmap_pend]
                intro k
                by_cases Hk : rid = k
                · subst k
                  simp [Iris.Std.lookup_insert]
                · simp [Iris.Std.lookup_insert_ne Hk]
              simpa [progS, progT, tpS, tpT, new_s,
                new_t, k_done] using
                Hcontinue_tag_active rt4 rs1
                  reqmap_done_ip Hres4 Hst_tgt
                  new_s new_t none Hrel_new Hreqmap_new
                  mtid stid trivial
            cases ret with
            | inl arg1 =>
                let jobLoop_s (argj : SAny.t.{g}) :
                    Citree.{g+1} (crisE.{g+1} «Σ»)
                      Any.t.{g+1} :=
                  r <- ⇓sb(msk_scp (HelpingOff.scopes mn)
                    msk_true)
                    (SModTr.trans (Γ := Γ) (α := α)
                      (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (ITree.iter (fun arg =>
                        Sch.yield_namespace
                          (E := crisE.{g+1} «Σ»)
                          («Σ» := «Σ») (α := α) (β := β)
                          Nhelpee ;;;
                        SB.sandbox
                          (msk_pure («Σ» := «Σ»))
                          (jobs arg)) argj)) ;;
                  (⇓sb(msk_scp (HelpingOff.scopes mn)
                    msk_true)
                    (SModTr.trans (Γ := Γ) (α := α)
                      (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (Sch.yield_namespace
                        (E := crisE.{g+1} «Σ»)
                        («Σ» := «Σ») (α := α) (β := β)
                        Nhelpee))) ;;;
                  ktr_s (Any.upcast (T := SAny.t.{g}) r)
                let jobLoop_t (argj : SAny.t.{g}) :
                    Citree.{g+1} (crisE.{g+1} «Σ»)
                      Any.t.{g+1} :=
                  x <- ⇓sb(msk_scp (HelpingOff.scopes mn)
                    msk_true)
                    (SModTr.trans (Γ := Γ) (α := α)
                      (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (ret' <- ITree.iter (fun arg =>
                        Sch.yield_namespace
                          (E := crisE.{g+1} «Σ»)
                          («Σ» := «Σ») (α := α) (β := β)
                          Nhelpee ;;;
                        SB.sandbox
                          (msk_pure («Σ» := «Σ»))
                          (jobs arg)) argj ;;
                      trigger (E := agE.{g+1} «Σ»)
                        (F := crisE.{g+1} «Σ»)
                        EventUnit.{g+1}
                        (agE.Assume
                          (HelpingResources.HelpDone
                            rid ret')) ;;;
                      Ret (E := crisE.{g+1} «Σ»)
                        (R := Any.t.{g+1})
                        (Any.upcast
                          (T := SAny.t.{g}) ret'))) ;;
                  ktr_t x
                let jobLoopRel :
                    GSimRel.{g+1,g+2,g+2} :=
                  fun R_src R_tgt RR' ps pt itr_src
                      itr_tgt =>
                    ∃ hRsrc : R_src =
                        threadRet.{g+1} «Σ»,
                    ∃ hRtgt : R_tgt =
                        threadRet.{g+1} «Σ»,
                    HEq RR'
                      (fun ret_src ret_tgt :
                        threadRet.{g+1} «Σ» =>
                        ret_src.2 = ret_tgt.2) ∧
                    ∃ (rtj rsj : GRAUR «Σ»)
                      (argj : SAny.t.{g}),
                      ps = smj_bot ∧ pt = smj_bot ∧
                      HEq itr_src
                        (interpThread
                          progS stid
                          (tpS.set stid
                            (⇓cris (jobLoop_s argj)))
                          (yieldSrcState ths mtid st_ctx,
                            rsj)) ∧
                      HEq itr_tgt
                        (interpThread
                          progT stid
                          (tpT.set stid
                            (⇓cris (jobLoop_t argj)))
                          (yieldTgtState ths mtid st_ctx,
                            rtj)) ∧
                      ✓ rsj ∧
                      ((Own rsj : iProp «Σ») ⊢
                        iprop(|==> (Own rtj ∗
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
                  refine ⟨rfl, rfl, HEq.rfl, rt3, rs3, arg1,
                    rfl, rfl, HEq.rfl, HEq.rfl, Hrs3, Hr3⟩
                case obg =>
                  rename_i LEg
                  intro R_src R_tgt RR' ps' pt' itr_src'
                    itr_tgt' Hrel_loop
                  rcases Hrel_loop with
                    ⟨hRsrc, hRtgt, hRR, rtj, rsj, argj, hps,
                      hpt, hsrc, htgt, Hrsj, Hrj⟩
                  cases hRsrc
                  cases hRtgt
                  cases hRR
                  cases hps
                  cases hpt
                  cases hsrc
                  cases htgt
                  let loopAfterTau_s :
                      Citree.{g+1} (crisE.{g+1} «Σ»)
                        Any.t.{g+1} := jobLoop_s argj
                  let loopAfterTau_t :
                      Citree.{g+1} (crisE.{g+1} «Σ»)
                        Any.t.{g+1} := jobLoop_t argj
                  let loopAfterYield_s :
                      Citree.{g+1} (crisE.{g+1} «Σ»)
                        Any.t.{g+1} :=
                    ret' <- ⇓sb(msk_scp
                      (HelpingOff.scopes mn) msk_true)
                      (SModTr.trans (Γ := Γ) (α := α)
                        (β := β)
                        (∅ : specmap.{g+1} «Σ»)
                        (SB.sandbox
                          (msk_pure («Σ» := «Σ»))
                          (jobs argj))) ;;
                    jobK_s_direct ret'
                  let loopAfterYield_t :
                      Citree.{g+1} (crisE.{g+1} «Σ»)
                        Any.t.{g+1} :=
                    ret' <- ⇓sb(msk_scp
                      (HelpingOff.scopes mn) msk_true)
                      (SModTr.trans (Γ := Γ) (α := α)
                        (β := β)
                        (∅ : specmap.{g+1} «Σ»)
                        (SB.sandbox
                          (msk_pure («Σ» := «Σ»))
                          (jobs argj))) ;;
                    jobK_t_direct ret'
                  refine gsim_Yield_tgt (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) (mn := mn)
                    (msk := msk) (jobs := jobs)
                    (r := Bot7) (g := rr2)
                    (iprop(HelpingResources.HelpAuth reqmap_ip ∗
                      HelpingResources.HelpRun reqmap_ip) : iProp «Σ»)
                    Nhelpee
                    (fun ret_src ret_tgt :
                      threadRet.{g+1} «Σ» =>
                      ret_src.2 = ret_tgt.2)
                    smj_bot smj_bot stid stid
                    (tpS.set stid (⇓cris loopAfterTau_s))
                    (tpT.set stid (⇓cris loopAfterTau_t))
                    (HelpingOff.scopes mn)
                    loopAfterYield_s loopAfterYield_t
                    ctx st_ctx rs_t rs_s ths mtid mtid rtj rsj
                    WFS WF Hst_src Hst_tgt Hrsj Hrj ?_ ?_ ?_ ?_
                  · rw [List.getElem?_set_self
                      Hstid_src_map_length]
                    simp only [Option.some.injEq,
                      loopAfterTau_s]
                    change ⇓cris (jobLoop_s argj) =
                      ⇓cris ((⇓sb(msk_scp
                        (HelpingOff.scopes mn) msk_true)
                        (SModTr.trans (Γ := Γ) (α := α)
                          (β := β)
                          (∅ : specmap.{g+1} «Σ»)
                          (Sch.yield_namespace
                            (E := crisE.{g+1} «Σ»)
                            («Σ» := «Σ») (α := α)
                            (β := β) Nhelpee))) ;;;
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
                    dsimp [loopAfterTau_t, loopAfterYield_t,
                      jobLoop_t, jobK_t_direct]
                    rw [itreeS.unfold_iter]
                    simp [SRed.bind, SRed.ret, SBRed.bind,
                      SBRed.ret, itreeS.bind_bind,
                      itreeS.bind_ret_l, ITree.on_left]
                  · rw [List.set_set, List.set_set]
                    refine gsim_yield_namespace_src_none
                      (Γ := Γ) (α := α) (β := β)
                      (τ := τ) (r := Bot7) (gp := rr2)
                      Nhelpee
                      (fun ret_src ret_tgt :
                        threadRet.{g+1} «Σ» =>
                        ret_src.2 = ret_tgt.2)
                      smj_top smj_top
                      (yieldSrcState ths mtid st_ctx)
                      progS stid
                      (tpS.set stid (⇓cris
                        ((⇓sb(msk_scp
                          (HelpingOff.scopes mn) msk_true)
                          (SModTr.trans (Γ := Γ) (α := α)
                            (β := β)
                            (∅ : specmap.{g+1} «Σ»)
                            (Sch.yield_namespace
                              (E := crisE.{g+1} «Σ»)
                              («Σ» := «Σ») (α := α)
                              (β := β) Nhelpee))) ;;;
                          loopAfterYield_s)))
                      (HelpingOff.scopes mn)
                      loopAfterYield_s rsj
                      (interpThread progT stid
                        (tpT.set stid
                          (⇓cris loopAfterYield_t))
                        (yieldTgtState ths mtid st_ctx,
                          rtj)) ?_ ?_
                    · rw [List.getElem?_set_self
                        Hstid_src_map_length]
                    · rw [List.set_set]
                      have Hsrc_loop_job :
                          loopAfterYield_s =
                            (r <- ⇓sb(msk_scp
                              (HelpingOn.scopes mn)
                              msk_true)
                              (SModTr.trans (Γ := Γ)
                                (α := α) (β := β)
                                (∅ : specmap.{g+1} «Σ»)
                                (SB.sandbox
                                  (msk_pure («Σ» := «Σ»))
                                  (jobs argj))) ;;
                            jobK_s_direct r) := by
                        simp [loopAfterYield_s,
                          jobK_s_direct,
                          HelpingOn.scopes,
                          HelpingOff.scopes, SRed.bind,
                          SRed.ret, SBRed.bind,
                          SBRed.ret, Red.bind,
                          itreeS.bind_bind,
                          itreeS.bind_ret_l,
                          ITree.on_left]
                      have Htgt_loop_job :
                          loopAfterYield_t =
                            (r <- ⇓sb(msk_scp
                              (HelpingOff.scopes mn)
                              msk_true)
                              (SModTr.trans (Γ := Γ)
                                (α := α) (β := β)
                                (∅ : specmap.{g+1} «Σ»)
                                (SB.sandbox
                                  (msk_pure («Σ» := «Σ»))
                                  (jobs argj))) ;;
                            jobK_t_direct r) := by
                        simp [loopAfterYield_t,
                          jobK_t_direct,
                          HelpingOn.scopes,
                          HelpingOff.scopes, SRed.bind,
                          SRed.ret, SBRed.bind,
                          SBRed.ret, Red.bind,
                          itreeS.bind_bind,
                          itreeS.bind_ret_l,
                          ITree.on_left]
                      rw [Hsrc_loop_job, Htgt_loop_job]
                      refine GSimAux.gsim_flag
                        (p_s1 := smj_bot)
                        (p_t1 := smj_bot)
                        (p_s := smj_top)
                        (p_t := smj_top)
                        (smj_le_bot smj_top)
                        (smj_le_bot smj_top) ?_
                      refine gsim_jobs_both_view (Γ := Γ)
                        («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                        (r := Bot7) (g := rr2)
                        (iprop(HelpingResources.HelpAuth reqmap_ip ∗
                          HelpingResources.HelpRun reqmap_ip) : iProp «Σ»)
                        (job := jobs argj)
                        (RR := fun ret_src ret_tgt :
                          threadRet.{g+1} «Σ» =>
                          ret_src.2 = ret_tgt.2)
                        (st_s := yieldSrcState ths mtid
                          st_ctx)
                        (st_t := yieldTgtState ths mtid st_ctx)
                        (prog_s := progS) (prog_t := progT)
                        (tid_s := stid) (tid_t := stid)
                        (tp_s := tpS) (tp_t := tpT)
                        (sp := (∅ : specmap.{g+1} «Σ»))
                        (k_s := jobK_s_direct)
                        (k_t := jobK_t_direct)
                        (res_t := rtj) (res_s := rsj) (mn := mn)
                        Hstid_src_map_length
                        Hstid_tgt_map_length Hrsj Hrj ?_
                      intro rt4 rs4 ret4 Hrs4 Hr4
                      cases ret4 with
                      | inl arg4 =>
                          let loopAfterTau_s4 :
                              Citree.{g+1}
                                (crisE.{g+1} «Σ»)
                                Any.t.{g+1} :=
                            r <- ⇓sb(msk_scp
                              (HelpingOff.scopes mn)
                              msk_true)
                              (SModTr.trans (Γ := Γ)
                                (α := α) (β := β)
                                (∅ : specmap.{g+1} «Σ»)
                                (ITree.iter (fun arg =>
                                  Sch.yield_namespace
                                    (E := crisE.{g+1} «Σ»)
                                    («Σ» := «Σ») (α := α)
                                    (β := β) Nhelpee ;;;
                                  SB.sandbox
                                    (msk_pure («Σ» := «Σ»))
                                    (jobs arg)) arg4)) ;;
                            (⇓sb(msk_scp
                              (HelpingOff.scopes mn)
                              msk_true)
                              (SModTr.trans (Γ := Γ)
                                (α := α) (β := β)
                                (∅ : specmap.{g+1} «Σ»)
                                (Sch.yield_namespace
                                  (E := crisE.{g+1} «Σ»)
                                  («Σ» := «Σ») (α := α)
                                  (β := β) Nhelpee))) ;;;
                            ktr_s (Any.upcast
                              (T := SAny.t.{g}) r)
                          let loopAfterTau_t4 :
                              Citree.{g+1}
                                (crisE.{g+1} «Σ»)
                                Any.t.{g+1} :=
                            x <- ⇓sb(msk_scp
                              (HelpingOff.scopes mn)
                              msk_true)
                              (SModTr.trans (Γ := Γ)
                                (α := α) (β := β)
                                (∅ : specmap.{g+1} «Σ»)
                                (ret' <- ITree.iter (fun arg =>
                                  Sch.yield_namespace
                                    (E := crisE.{g+1} «Σ»)
                                    («Σ» := «Σ») (α := α)
                                    (β := β) Nhelpee ;;;
                                  SB.sandbox
                                    (msk_pure («Σ» := «Σ»))
                                    (jobs arg)) arg4 ;;
                                trigger (E := agE.{g+1} «Σ»)
                                  (F := crisE.{g+1} «Σ»)
                                  EventUnit.{g+1}
                                  (agE.Assume
                                    (HelpingResources.HelpDone
                                      rid ret')) ;;;
                                Ret (E := crisE.{g+1} «Σ»)
                                  (R := Any.t.{g+1})
                                  (Any.upcast
                                    (T := SAny.t.{g})
                                    ret'))) ;;
                            ktr_t x
                          refine gsim_tau_src
                            (k := loopAfterTau_s4)
                            (Hi := by
                              simp [List.getElem?_set_self
                                Hstid_src_map_length, tpS,
                                loopAfterTau_s4,
                                jobK_s_direct, SRed.bind,
                                SRed.tau, SRed.ret,
                                SBRed.bind, SBRed.tau,
                                SBRed.ret,
                                itreeS.bind_tau,
                                itreeS.bind_bind,
                                itreeS.bind_ret_l,
                                ITree.on_left]) ?_
                          refine gsim_tau_tgt
                            (k := loopAfterTau_t4)
                            (Hi := by
                              simp [List.getElem?_set_self
                                Hstid_tgt_map_length, tpT,
                                loopAfterTau_t4,
                                jobK_t_direct, SRed.bind,
                                SRed.tau, SRed.ret,
                                SBRed.bind, SBRed.tau,
                                SBRed.ret,
                                itreeS.bind_tau,
                                itreeS.bind_bind,
                                itreeS.bind_ret_l,
                                ITree.on_left]) ?_
                          rw [List.set_set, List.set_set]
                          apply Paco.gpaco7_step
                            (gf_mon := gsim_mon)
                          apply _gsim.gsim_progress
                            (ps0 := smj_bot)
                            (pt0 := smj_bot)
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
                            Nhelpee ;;;
                            SModTr.trans (Γ := Γ) (α := α)
                              (β := β)
                              (∅ : specmap.{g+1} «Σ»)
                              (Sch.yield_namespace
                                (E := crisE.{g+1} «Σ»)
                                («Σ» := «Σ») (α := α)
                                (β := β) Nhelpee))) ;;;
                          loopAfterYield_s))
                      let new_t :
                          Citree.{g+1}
                            (lmodE.{g+1} (GRAUR «Σ»))
                            Any.t.{g+1} :=
                        ⇓cris (Tau ((⇓sb(msk_scp
                          (HelpingOff.scopes mn) msk_true)
                          (option_Assume (Γ := Γ)
                            («Σ» := «Σ») (α := α) (β := β)
                            Nhelpee ;;;
                            SModTr.trans (Γ := Γ) (α := α)
                              (β := β)
                              (∅ : specmap.{g+1} «Σ»)
                              (Sch.yield_namespace
                                (E := crisE.{g+1} «Σ»)
                                («Σ» := «Σ») (α := α)
                                (β := β) Nhelpee))) ;;;
                          loopAfterYield_t))
                      have Hrel_new :
                          help_rel (Γ := Γ) (α := α)
                            (β := β) (τ := τ) (mn := mn)
                            (msk := msk) jobs new_s new_t
                            (some (.ThreadOwner .OwnerActive (rid, .InProgress, none, none))) := by
                        refine help_rel.help_rel_job_loop
                          (Γ := Γ) (α := α) (β := β)
                          (τ := τ) (mn := mn) (msk := msk)
                          (jobs := jobs) (arg := argj)
                          (N := Nhelpee) (rid := rid)
                          (itr_s := new_s) (itr_t := new_t)
                          (ktr_s := ktr_s) (ktr_t := ktr_t)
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
                      have Hfresh_dom :
                          rid ∉ FinMapDom.dom reqmap :=
                        Iris.Std.not_elem_of_dom_2 Hfresh
                      let reqmap_ip_base : GMap Nat help_state.{g} :=
                        PartialMap.insert reqmap rid
                          help_state.InProgress
                      have Hreqmap_base :
                          reqmap_rel
                            (tl.set stid ((new_s, new_t),
                              some (.ThreadOwner .OwnerActive (rid, .InProgress, none, none))))
                            reqmap_ip_base := by
                        exact reqmap_rel_insert_true tl reqmap stid
                          (itr_s, itr_tgt0) (new_s, new_t)
                          rid help_state.InProgress .OwnerActive
                          Hfresh_dom Htl Hreqmap
                      have Hreqmap_new :
                          reqmap_rel
                            (tl.set stid ((new_s, new_t),
                              some (.ThreadOwner .OwnerActive (rid, .InProgress, none, none))))
                            reqmap_ip := by
                        refine reqmap_rel_of_map_equiv
                          (tl.set stid ((new_s, new_t),
                            some (.ThreadOwner .OwnerActive (rid, .InProgress, none, none))))
                          reqmap_ip_base reqmap_ip ?_
                          Hreqmap_base
                        dsimp [reqmap_ip_base, reqmap_ip,
                          reqmap_pend]
                        exact Iris.Std.insert_insert
                      exact Paco.gpaco7_mon
                        (Hcontinue_tag_active rt4 rs4
                          reqmap_ip ⟨Hrs4, Hr4⟩ Hst_tgt
                          new_s new_t
                          (some (.ThreadOwner .OwnerActive (rid, .InProgress, none, none)))
                          Hrel_new Hreqmap_new mtid_t1 stid_t1 trivial)
                        (by
                          intro R0 R1 RR0 ps0 pt0 isrc
                            itgt h
                          exact h)
                        LEg
            | inr ret =>
                exact Hfinish rt3 rs3 ret Hrs3 Hr3
          · intro Hmtid
            constructor
            · exact Hmtid
            · intro mtid_t1 stid_t1 Hmtid_t1
              refine ⟨mtid_t1, stid_t1, Hmtid_t1, ?_⟩
              intro rtf rsf Hrsf Hrf
              rw [List.set_set, List.set_set]
              let new_s :
                  Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
                ⇓cris (Tau ((⇓sb(msk_scp
                  (HelpingOff.scopes mn) msk_true)
                  (option_Assume (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β) Nhelpee ;;;
                    SModTr.trans (Γ := Γ) (α := α)
                      (β := β) (∅ : specmap.{g+1} «Σ»)
                      (Sch.yield_namespace
                        (E := crisE.{g+1} «Σ»)
                        («Σ» := «Σ») (α := α) (β := β)
                        Nhelpee))) ;;; afterYield_s))
              let new_t :
                  Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
                ⇓cris (Tau ((⇓sb(msk_scp
                  (HelpingOff.scopes mn) msk_true)
                  (option_Assume (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β) Nhelpee ;;;
                    SModTr.trans (Γ := Γ) (α := α)
                      (β := β) (∅ : specmap.{g+1} «Σ»)
                      (Sch.yield_namespace
                        (E := crisE.{g+1} «Σ»)
                        («Σ» := «Σ») (α := α) (β := β)
                        Nhelpee))) ;;; afterInnerYield_t))
              have Hrel_new :
                  help_rel (Γ := Γ) (α := α) (β := β)
                    (τ := τ) (mn := mn) (msk := msk)
                    jobs new_s new_t
                    (some (.ThreadOwner .OwnerActive (rid, .InProgress, none, none))) := by
                refine help_rel.help_rel_job_loop
                  (Γ := Γ) (α := α) (β := β) (τ := τ)
                  (mn := mn) (msk := msk) (jobs := jobs)
                  (arg := j) (N := Nhelpee) (rid := rid)
                  (itr_s := new_s) (itr_t := new_t)
                  (ktr_s := ktr_s) (ktr_t := ktr_t) ?_ ?_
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
                  rename_i _ _ ret
                  cases ret <;> rfl
              have Hfresh_dom :
                  rid ∉ FinMapDom.dom reqmap :=
                Iris.Std.not_elem_of_dom_2 Hfresh
              let reqmap_ip_base : GMap Nat help_state.{g} :=
                PartialMap.insert reqmap rid
                  help_state.InProgress
              have Hreqmap_base :
                  reqmap_rel
                    (tl.set stid ((new_s, new_t),
                      some (.ThreadOwner .OwnerActive (rid, .InProgress, none, none))))
                    reqmap_ip_base := by
                exact reqmap_rel_insert_true tl reqmap stid
                  (itr_s, itr_tgt0) (new_s, new_t)
                  rid help_state.InProgress .OwnerActive
                  Hfresh_dom Htl Hreqmap
              have Hreqmap_new :
                  reqmap_rel
                    (tl.set stid ((new_s, new_t),
                      some (.ThreadOwner .OwnerActive (rid, .InProgress, none, none))))
                    reqmap_ip := by
                refine reqmap_rel_of_map_equiv
                  (tl.set stid ((new_s, new_t),
                    some (.ThreadOwner .OwnerActive (rid, .InProgress, none, none))))
                  reqmap_ip_base reqmap_ip ?_
                  Hreqmap_base
                dsimp [reqmap_ip_base, reqmap_ip, reqmap_pend]
                exact Iris.Std.insert_insert
              exact Hcontinue_tag_active rtf rsf
                reqmap_ip ⟨Hrsf, Hrf⟩ Hst_tgt new_s new_t
                (some (.ThreadOwner .OwnerActive (rid, .InProgress, none, none)))
                Hrel_new Hreqmap_new mtid_t1 stid_t1 trivial
        | some ret0 =>
          let k_done (_ : Unit) :
              Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
            ktr_t (Any.upcast (T := SAny.t.{g}) ret0)
          refine gsim_Guarantee_tgt
            (P := HelpingResources.HelpDone rid ret0)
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
            reqmap_pend rt1 rs rid ret0 rt2 Hres1 Hupd.2
          rw [Hpending0] at Hobserve
          cases Hobserve.1
      · intro Hmtid
        constructor
        · exact Hmtid
        · intro mtid_t1 stid_t1 Hmtid_t1
          refine ⟨mtid_t1, stid_t1, Hmtid_t1, ?_⟩
          intro rtp rsp Hrsfreeze Hrfreeze
          rw [List.set_set, List.set_set]
          let new_s :
              Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                Any.t.{g+1} :=
            ⇓cris (Tau ((⇓sb(msk_scp
              (HelpingOff.scopes mn) msk_true)
              (option_Assume (Γ := Γ)
                («Σ» := «Σ») (α := α) (β := β)
                Nhelpee ;;;
                SModTr.trans (Γ := Γ) (α := α)
                  (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (Sch.yield_namespace
                    (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α)
                    (β := β) Nhelpee))) ;;;
              afterYield_s))
          let new_t :
              Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                Any.t.{g+1} :=
            ⇓cris (Tau ((⇓sb(msk_scp
              (HelpingOff.scopes mn) msk_true)
              (option_Assume (Γ := Γ)
                («Σ» := «Σ») (α := α) (β := β)
                Nhelpee ;;;
                SModTr.trans (Γ := Γ) (α := α)
                  (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (Sch.yield_namespace
                    (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α)
                    (β := β) Nhelpee))) ;;;
              prehelp_t))
          have Hrel_new :
              help_rel (Γ := Γ) (α := α)
                (β := β) (τ := τ) (mn := mn)
                (msk := msk) jobs new_s new_t
                (some (.ThreadOwner .OwnerPrehelpResume (rid, .Pend Nhelpee j, none, none))) := by
            refine help_rel.help_rel_owner_prehelp_resume
              (Γ := Γ) (α := α) (β := β)
              (τ := τ) (mn := mn) (msk := msk)
              (jobs := jobs) (N := Nhelpee)
              (reqid := rid) (arg := j)
              (itr_s := new_s) (itr_t := new_t)
              (k_s := ktr_s) (k_t := ktr_t) ?_ ?_
              Hkont
            · simp [new_s, afterYield_s,
                helpee_inprogress_s, SRed.bind,
                SBRed.bind, itreeS.bind_bind,
                itreeS.bind_ret_l]
              rfl
            · rw [owner_prehelp_resume_choice]
              rfl
          have Hfresh_dom :
              rid ∉ FinMapDom.dom reqmap :=
            Iris.Std.not_elem_of_dom_2 Hfresh
          have Hreqmap_new :
              reqmap_rel
                (tl.set stid ((new_s, new_t),
                  some (.ThreadOwner .OwnerPrehelpResume (rid, .Pend Nhelpee j, none, none))))
                reqmap_pend := by
            exact reqmap_rel_insert_true tl reqmap
              stid (itr_s, itr_tgt0) (new_s, new_t)
              rid (help_state.Pend Nhelpee j) .OwnerPrehelpResume
              Hfresh_dom Htl Hreqmap
          have Hextra_new :
              ∃ (mtid_i : Nat)
                (ro_i : Option SAny.t.{g}),
                ths[mtid_i]? =
                  some (stid, ro_i) := by
            rw [List.getElem?_map] at Hmtid
            cases Hitem : ths[mtid]? with
            | none =>
                rw [Hitem] at Hmtid
                cases Hmtid
            | some item =>
                rcases item with ⟨stid0, ro⟩
                rw [Hitem] at Hmtid
                simp at Hmtid
                subst stid0
                exact ⟨mtid, ro, Hitem⟩
          exact Hcontinue_tag_active rtp rsp
            reqmap_pend ⟨Hrsfreeze, Hrfreeze⟩ Hst_tgt new_s new_t
            (some (.ThreadOwner .OwnerPrehelpResume (rid, .Pend Nhelpee j, none, none)))
            Hrel_new Hreqmap_new mtid_t1 stid_t1 Hextra_new

end HelpingOnOff

end
end CRIS
