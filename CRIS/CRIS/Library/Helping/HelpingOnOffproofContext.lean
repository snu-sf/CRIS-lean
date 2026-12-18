/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofInProgress
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off context-event case

Named helper for Coq split point line 2161.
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

/-!
Coq line 2161 `{ (* event from ctx *) }`: after a context event under the same
sandbox mask, the proof case-analyzes the event shape and re-enters the Paco
invariant through the untagged continuation helpers.
-/
theorem helping_onoff_case_ctx_event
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
    (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
    (itr : itree (crisE.{g+1} «Σ») Any.t.{g+1}) (msk' : emask.{g+1} «Σ»)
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
          match old_tag with
          | some (Sum.inl (_, help_state.Pend _ _, _)) =>
              ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
                ths[mtid_i]? = some (i, ro_i)
          | some (Sum.inl (_, help_state.InProgress, _)) =>
              ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
                ths[mtid_i]? = some (i, ro_i)
          | _ => True)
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
    (Hsrc_eq : itr_s = ⇓cris (x <- SB.sandbox msk' itr ;; ktr_s x))
    (Htgt_eq : itr_tgt0 = ⇓cris (x <- SB.sandbox msk' itr ;; ktr_t x))
    (Hmskctx : msk_ctx mn msk')
    (Hnot_ret : ∀ ret, itr ≠ Ret ret)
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
  -- Coq branch `{ (* event from ctx *) ... }`.
  have Hrs : ✓ rs := Hres.1
  have Hr : Own rs ⊢ |==> (Own rt ∗ HelpAuth reqmap ∗ HelpRun reqmap) := Hres.2
  have Hcontinue_none :=
    helping_onoff_continue_none_id
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx reqmap
      itr_s itr_tgt0 CIH Hstid_cur_length Hlookup
      Hst_src Hst_tgt Htl Hreqmap
  have Hcontinue_none_active :=
    helping_onoff_continue_none_active_id
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx reqmap
      itr_s itr_tgt0 CIH Hstid_cur_length Hlookup
      Hst_src Hst_tgt Htl Hreqmap
  have Hcontinue_spawn :=
    helping_onoff_continue_spawn_id
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx reqmap
      itr_s itr_tgt0 CIH Hstid_cur_length Hlookup
      Hst_src Hst_tgt Htl Hreqmap
  have Hcontinue_none_state :=
    helping_onoff_continue_none_state_id
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths reqmap
      itr_s itr_tgt0 CIH Hstid_cur_length Hlookup
      Htl Hreqmap
  have Hrel_sandbox :
      ∀ itr0 : itree (crisE.{g+1} «Σ») Any.t.{g+1},
        help_rel (Γ := Γ) (α := α) (β := β)
          (τ := τ) (mn := mn) (msk := msk) jobs
          (⇓cris (x <- SB.sandbox msk' itr0 ;; ktr_s x))
          (⇓cris (x <- SB.sandbox msk' itr0 ;; ktr_t x))
          none := by
    intro itr0
    rcases case_itrH (R := Any.t.{g+1}) itr0 with
        ⟨ret, Hret⟩ | ⟨itr_tau, Htau⟩ | Hrest0
    · subst itr0
      simpa [SBRed.ret, Red.ret, itreeS.bind_ret_l]
        using Hkont ret
    · apply help_rel.help_rel_eq
        (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (msk' := msk') (ktr_s := ktr_s)
        (ktr_t := ktr_t) (itr := itr0)
      · rfl
      · rfl
      · exact Hmskctx
      · intro ret hret
        rw [Htau] at hret
        have ho := congrArg observe hret
        unfold Tau Ret at ho
        simp at ho
      · exact Hkont
    · apply help_rel.help_rel_eq
        (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (msk' := msk') (ktr_s := ktr_s)
        (ktr_t := ktr_t) (itr := itr0)
      · rfl
      · rfl
      · exact Hmskctx
      · intro ret hret
        rw [hret] at Hrest0
        rcases Hrest0 with
          ⟨P, body', Hshape⟩ | ⟨radd, ktr, Hshape⟩ |
          ⟨P, body', Hshape⟩ | ⟨V, c, ktr, Hshape⟩ |
          ⟨V, s, ktr, Hshape⟩ | ⟨V, e, ktr, Hshape⟩
        all_goals
          have ho := congrArg observe Hshape
          simp [Ret, itreeS.trigger, ITree.trigger,
            itreeS.bind_trigger] at ho
          cases ho
      · exact Hkont
  rw [Hsrc_eq] at Htid_src
  rw [Htgt_eq] at Htid_tgt
  rcases case_itrH (R := Any.t.{g+1}) itr with
      ⟨ret, Hitr⟩ | ⟨itr_tau, Hitr⟩ | Hrest
  · exact False.elim (Hnot_ret ret Hitr)
  · subst itr
    let next_s : Citree.{g+1} (crisE.{g+1} «Σ»)
        Any.t.{g+1} :=
      x <- SB.sandbox msk' itr_tau ;; ktr_s x
    let next_t : Citree.{g+1} (crisE.{g+1} «Σ»)
        Any.t.{g+1} :=
      x <- SB.sandbox msk' itr_tau ;; ktr_t x
    have Hcur_s :
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
          some (⇓cris (Tau next_s)) := by
      simpa [next_s, SBRed.tau, Red.tau,
        itreeS.bind_tau] using Htid_src
    have Hcur_t :
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
          some (⇓cris (Tau next_t)) := by
      simpa [next_t, SBRed.tau, Red.tau,
        itreeS.bind_tau] using Htid_tgt
    refine gsim_tau_src (Hi := Hcur_s) ?_
    refine gsim_tau_tgt (Hi := Hcur_t) ?_
    have Hnext_rel :
        help_rel (Γ := Γ) (α := α) (β := β)
          (τ := τ) (mn := mn) (msk := msk) jobs
          (⇓cris next_s) (⇓cris next_t) none := by
      simpa [next_s, next_t] using Hrel_sandbox itr_tau
    exact Hcontinue_none rt rs Hres (⇓cris next_s)
      (⇓cris next_t) Hnext_rel
  · rcases Hrest with
      ⟨P, itr_after, Hitr⟩ |
      ⟨radd, ktr_after, Hitr⟩ |
      ⟨P, itr_after, Hitr⟩ |
      ⟨V, c, ktr_after, Hitr⟩ |
      ⟨V, s, ktr_after, Hitr⟩ |
      ⟨V, e, ktr_after, Hitr⟩
    · subst itr
      by_cases Hmask :
          msk' EventUnit.{g+1}
            (subevent (E := agE.{g+1} «Σ»)
              (F := crisE.{g+1} «Σ») EventUnit.{g+1}
              (agE.Assume P)) = true ∨
            SB.msk_default EventUnit.{g+1}
              (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume P)) = true
      · let next_s : Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
          x <- SB.sandbox msk' itr_after ;; ktr_s x
        let next_t : Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
          x <- SB.sandbox msk' itr_after ;; ktr_t x
        have Hmask_bool :
            msk' EventUnit.{g+1}
              (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume P)) = true := by
          simpa [SB.msk_default] using Hmask
        have Hcur_s :
            (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
            some (⇓cris (crisAssume P (fun _ => next_s))) := by
          simpa [next_s, itreeS.trigger, ITree.trigger,
            itreeS.bind_trigger, SBRed.bind, SBRed.vis,
            Hmask_bool, Bool.cond_true, crisAssume, SBRed.ret,
            itreeS.bind_bind, itreeS.bind_ret_l] using Htid_src
        have Hcur_t :
            (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
            some (⇓cris (crisAssume P (fun _ => next_t))) := by
          simpa [next_t, itreeS.trigger, ITree.trigger,
            itreeS.bind_trigger, SBRed.bind, SBRed.vis,
            Hmask_bool, Bool.cond_true, crisAssume, SBRed.ret,
            itreeS.bind_bind, itreeS.bind_ret_l] using Htid_tgt
        apply gsim_Assume_both_view
          (Γ := Γ) (α := α) (β := β) (τ := τ)
          (Priv := iprop(HelpAuth reqmap ∗ HelpRun reqmap)) (P := P)
          (res_t := rt) (res_s := rs)
        · exact Hcur_s
        · exact Hcur_t
        · exact Hrs
        · exact Hr
        · intro rt1 rs1 Hrs1 Hr1
          have Hnext_rel :
              help_rel (Γ := Γ) (α := α) (β := β)
                (τ := τ) (mn := mn) (msk := msk) jobs
                (⇓cris next_s) (⇓cris next_t)
                none := by
            simpa [next_s, next_t] using
              Hrel_sandbox itr_after
          exact Hcontinue_none rt1 rs1 ⟨Hrs1, Hr1⟩
            (⇓cris next_s) (⇓cris next_t)
            Hnext_rel
      · have Hmask_bool :
            (msk' EventUnit.{g+1}
              (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume P)) ||
              SB.msk_default EventUnit.{g+1}
                (subevent (E := agE.{g+1} «Σ»)
                  (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                  (agE.Assume P))) = false := by
          by_cases hleft :
              msk' EventUnit.{g+1}
                (subevent (E := agE.{g+1} «Σ»)
                  (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                  (agE.Assume P)) = true
          · exact False.elim (Hmask (Or.inl hleft))
          · by_cases hright :
              SB.msk_default EventUnit.{g+1}
                (subevent (E := agE.{g+1} «Σ»)
                  (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                  (agE.Assume P)) = true
            · exact False.elim (Hmask (Or.inr hright))
            · simp [hleft, hright]
        have Hmask_left :
            ¬ msk' EventUnit.{g+1}
              (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume P)) = true := by
          intro hleft
          exact Hmask (Or.inl hleft)
        have Hmask_left' :
            ¬ msk' EventUnit.{g+1}
              (sum1.inl1 (agE.Assume P)) = true := by
          simpa [subevent_ag_cris_eq] using Hmask_left
        have Htake_s :
            (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
            some (⇓cris
              (crisTake («Σ» := «Σ»)
                (EventProp.{g+1} False)
                (fun h : EventProp.{g+1} False =>
                  False.elim
                    (C := Citree.{g+1}
                      (crisE.{g+1} «Σ»)
                      Any.t.{g+1})
                    h.down.down))) := by
          have Htmp :
              (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
              some (⇓cris
                (ITree.bind
                  (itreeS.vis (E := coreE.{g+1})
                    (F := crisE.{g+1} «Σ»)
                    (coreE.Take
                      (EventProp.{g+1} False))
                    (fun h : EventProp.{g+1} False =>
                      False.elim
                        (C := Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          EventUnit.{g+1})
                        h.down.down))
                  (fun _ : EventUnit.{g+1} =>
                    x <- SB.sandbox msk' itr_after ;;
                    ktr_s x))) := by
            simpa [itreeS.trigger, ITree.trigger,
              itreeS.bind_trigger, SBRed.bind,
              SBRed.vis, Hmask_bool, Hmask_left,
              Hmask_left', Hmask, SB.msk_default,
              subevent_ag_cris_eq, impossibleU,
              crisTake, crisCore, itreeS.bind_bind,
              itreeS.bind_ret_l] using Htid_src
          simpa [false_take_vis_bind_eq_crisTake]
            using Htmp
        refine gsim_Take_src
          (X := EventProp.{g+1} False)
          (k := fun h : EventProp.{g+1} False =>
            False.elim
              (C := Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1})
              h.down.down) (Hi := Htake_s) ?_
        intro h
        exact False.elim h.down.down
    · subst itr
      by_cases Hmask :
          msk' EventUnit.{g+1}
            (subevent (E := agE.{g+1} «Σ»)
              (F := crisE.{g+1} «Σ») EventUnit.{g+1}
              (agE.AssumeRes radd)) = true ∨
            SB.msk_default EventUnit.{g+1}
              (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.AssumeRes radd)) = true
      · let next_s : Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
          x <- SB.sandbox msk'
            (ktr_after PUnit.unit) ;; ktr_s x
        let next_t : Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
          x <- SB.sandbox msk'
            (ktr_after PUnit.unit) ;; ktr_t x
        have Hcur_s :
            (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
            some (⇓cris
              (crisAssumeRes radd (fun _ => next_s))) := by
          simpa [next_s, itreeS.trigger, ITree.trigger,
            itreeS.bind_trigger, SBRed.bind, SBRed.vis,
            Hmask, crisAssumeRes, SBRed.ret,
            itreeS.bind_bind, itreeS.bind_ret_l] using Htid_src
        have Hcur_t :
            (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
            some (⇓cris
              (crisAssumeRes radd (fun _ => next_t))) := by
          simpa [next_t, itreeS.trigger, ITree.trigger,
            itreeS.bind_trigger, SBRed.bind, SBRed.vis,
            Hmask, crisAssumeRes, SBRed.ret,
            itreeS.bind_bind, itreeS.bind_ret_l] using Htid_tgt
        apply gsim_AssumeRes_both_view
          (Γ := Γ) (α := α) (β := β) (τ := τ)
          (Priv := iprop(HelpAuth reqmap ∗ HelpRun reqmap)) (x := radd)
          (res_t := rt) (res_s := rs)
        · exact Hcur_s
        · exact Hcur_t
        · exact Hrs
        · exact Hr
        · intro Hx Hrx
          have Hnext_rel :
              help_rel (Γ := Γ) (α := α) (β := β)
                (τ := τ) (mn := mn) (msk := msk) jobs
                (⇓cris next_s) (⇓cris next_t)
                none := by
            simpa [next_s, next_t] using
              Hrel_sandbox (ktr_after PUnit.unit)
          exact Hcontinue_none (radd • rt) (radd • rs) ⟨Hx, Hrx⟩
            (⇓cris next_s) (⇓cris next_t)
            Hnext_rel
      · have Hmask_bool :
            (msk' EventUnit.{g+1}
              (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.AssumeRes radd)) ||
              SB.msk_default EventUnit.{g+1}
                (subevent (E := agE.{g+1} «Σ»)
                  (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                  (agE.AssumeRes radd))) = false := by
          by_cases hleft :
              msk' EventUnit.{g+1}
                (subevent (E := agE.{g+1} «Σ»)
                  (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                  (agE.AssumeRes radd)) = true
          · exact False.elim (Hmask (Or.inl hleft))
          · by_cases hright :
              SB.msk_default EventUnit.{g+1}
                (subevent (E := agE.{g+1} «Σ»)
                  (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                  (agE.AssumeRes radd)) = true
            · exact False.elim (Hmask (Or.inr hright))
            · simp [hleft, hright]
        have Hmask_left :
            ¬ msk' EventUnit.{g+1}
              (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.AssumeRes radd)) = true := by
          intro hleft
          exact Hmask (Or.inl hleft)
        have Hmask_left' :
            ¬ msk' EventUnit.{g+1}
              (sum1.inl1 (agE.AssumeRes radd)) = true := by
          simpa [subevent_ag_cris_eq] using Hmask_left
        have Htake_s :
            (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
            some (⇓cris
              (crisTake («Σ» := «Σ»)
                (EventProp.{g+1} False)
                (fun h : EventProp.{g+1} False =>
                  False.elim
                    (C := Citree.{g+1}
                      (crisE.{g+1} «Σ»)
                      Any.t.{g+1})
                    h.down.down))) := by
          have Htmp :
              (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
              some (⇓cris
                (ITree.bind
                  (itreeS.vis (E := coreE.{g+1})
                    (F := crisE.{g+1} «Σ»)
                    (coreE.Take
                      (EventProp.{g+1} False))
                    (fun h : EventProp.{g+1} False =>
                      False.elim
                        (C := Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          EventUnit.{g+1})
                        h.down.down))
                  (fun _ : EventUnit.{g+1} =>
                    x <- SB.sandbox msk'
                      (ktr_after PUnit.unit) ;;
                    ktr_s x))) := by
            have Htmp0 := Htid_src
            rw [SBRed.bind] at Htmp0
            have Hreject :
                SB.sandbox msk'
                  (trigger (E := agE.{g+1} «Σ»)
                    (F := crisE.{g+1} «Σ»)
                    EventUnit.{g+1}
                    (agE.AssumeRes radd)) =
                itreeS.vis (E := coreE.{g+1})
                  (F := crisE.{g+1} «Σ»)
                  (coreE.Take
                    (EventProp.{g+1} False))
                  (fun h : EventProp.{g+1} False =>
                    False.elim
                      (C := Citree.{g+1}
                        (crisE.{g+1} «Σ»)
                        EventUnit.{g+1})
                      h.down.down) := by
              exact sandbox_trigger_reject_eq_false_take
                (msk := msk') (ev := agE.AssumeRes radd)
                (Hmask := Hmask_bool)
            rw [Hreject] at Htmp0
            simpa [itreeS.bind_bind,
              itreeS.bind_ret_l] using Htmp0
          simpa [false_take_vis_bind_eq_crisTake]
            using Htmp
        refine gsim_Take_src
          (X := EventProp.{g+1} False)
          (k := fun h : EventProp.{g+1} False =>
            False.elim
              (C := Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1})
              h.down.down) (Hi := Htake_s) ?_
        intro h
        exact False.elim h.down.down
    · subst itr
      by_cases Hmask :
          msk' EventUnit.{g+1}
            (subevent (E := agE.{g+1} «Σ»)
              (F := crisE.{g+1} «Σ») EventUnit.{g+1}
              (agE.Guarantee P)) = true ∨
            SB.msk_default EventUnit.{g+1}
              (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Guarantee P)) = true
      · let next_s : Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
          x <- SB.sandbox msk' itr_after ;; ktr_s x
        let next_t : Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
          x <- SB.sandbox msk' itr_after ;; ktr_t x
        have Hcur_s :
            (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
            some (⇓cris
              (crisGuarantee P (fun _ => next_s))) := by
          simpa [next_s, itreeS.trigger, ITree.trigger,
            itreeS.bind_trigger, SBRed.bind, SBRed.vis,
            Hmask, crisGuarantee, SBRed.ret,
            itreeS.bind_bind, itreeS.bind_ret_l] using Htid_src
        have Hcur_t :
            (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
            some (⇓cris
              (crisGuarantee P (fun _ => next_t))) := by
          simpa [next_t, itreeS.trigger, ITree.trigger,
            itreeS.bind_trigger, SBRed.bind, SBRed.vis,
            Hmask, crisGuarantee, SBRed.ret,
            itreeS.bind_bind, itreeS.bind_ret_l] using Htid_tgt
        apply gsim_Guarantee_both_view
          (Γ := Γ) (α := α) (β := β) (τ := τ)
          (Priv := iprop(HelpAuth reqmap ∗ HelpRun reqmap)) (P := P)
          (res_t := rt) (res_s := rs)
        · exact Hcur_s
        · exact Hcur_t
        · exact Hrs
        · exact Hr
        · intro rt1 rs1 Hrs1 Hr1
          have Hnext_rel :
              help_rel (Γ := Γ) (α := α) (β := β)
                (τ := τ) (mn := mn) (msk := msk) jobs
                (⇓cris next_s) (⇓cris next_t)
                none := by
            simpa [next_s, next_t] using
              Hrel_sandbox itr_after
          exact Hcontinue_none rt1 rs1 ⟨Hrs1, Hr1⟩
            (⇓cris next_s) (⇓cris next_t)
            Hnext_rel
      · have Hmask_bool :
            (msk' EventUnit.{g+1}
              (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Guarantee P)) ||
              SB.msk_default EventUnit.{g+1}
                (subevent (E := agE.{g+1} «Σ»)
                  (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                  (agE.Guarantee P))) = false := by
          by_cases hleft :
              msk' EventUnit.{g+1}
                (subevent (E := agE.{g+1} «Σ»)
                  (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                  (agE.Guarantee P)) = true
          · exact False.elim (Hmask (Or.inl hleft))
          · by_cases hright :
              SB.msk_default EventUnit.{g+1}
                (subevent (E := agE.{g+1} «Σ»)
                  (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                  (agE.Guarantee P)) = true
            · exact False.elim (Hmask (Or.inr hright))
            · simp [hleft, hright]
        have Hmask_left :
            ¬ msk' EventUnit.{g+1}
              (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Guarantee P)) = true := by
          intro hleft
          exact Hmask (Or.inl hleft)
        have Hmask_left' :
            ¬ msk' EventUnit.{g+1}
              (sum1.inl1 (agE.Guarantee P)) = true := by
          simpa [subevent_ag_cris_eq] using Hmask_left
        have Htake_s :
            (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
              (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
            some (⇓cris
              (crisTake («Σ» := «Σ»)
                (EventProp.{g+1} False)
                (fun h : EventProp.{g+1} False =>
                  False.elim
                    (C := Citree.{g+1}
                      (crisE.{g+1} «Σ»)
                      Any.t.{g+1})
                    h.down.down))) := by
          have Htmp :
              (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
              some (⇓cris
                (ITree.bind
                  (itreeS.vis (E := coreE.{g+1})
                    (F := crisE.{g+1} «Σ»)
                    (coreE.Take
                      (EventProp.{g+1} False))
                    (fun h : EventProp.{g+1} False =>
                      False.elim
                        (C := Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          EventUnit.{g+1})
                        h.down.down))
                  (fun _ : EventUnit.{g+1} =>
                    x <- SB.sandbox msk' itr_after ;;
                    ktr_s x))) := by
            have Htmp0 := Htid_src
            rw [SBRed.bind] at Htmp0
            have Hreject :
                SB.sandbox msk'
                  (trigger (E := agE.{g+1} «Σ»)
                    (F := crisE.{g+1} «Σ»)
                    EventUnit.{g+1}
                    (agE.Guarantee P)) =
                itreeS.vis (E := coreE.{g+1})
                  (F := crisE.{g+1} «Σ»)
                  (coreE.Take
                    (EventProp.{g+1} False))
                  (fun h : EventProp.{g+1} False =>
                    False.elim
                      (C := Citree.{g+1}
                        (crisE.{g+1} «Σ»)
                        EventUnit.{g+1})
                      h.down.down) := by
              exact sandbox_trigger_reject_eq_false_take
                (msk := msk') (ev := agE.Guarantee P)
                (Hmask := Hmask_bool)
            rw [Hreject] at Htmp0
            simpa [itreeS.bind_bind,
              itreeS.bind_ret_l] using Htmp0
          simpa [false_take_vis_bind_eq_crisTake]
            using Htmp
        refine gsim_Take_src
          (X := EventProp.{g+1} False)
          (k := fun h : EventProp.{g+1} False =>
            False.elim
              (C := Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1})
              h.down.down) (Hi := Htake_s) ?_
        intro h
        exact False.elim h.down.down
    · subst itr
      cases c with
      | Call fn args =>
          by_cases Hmask :
              msk' Any.t.{g+1}
                (subevent (E := callE.{g+1})
                  (F := crisE.{g+1} «Σ»)
                  Any.t.{g+1}
                  (callE.Call fn args)) = true
          · let next_s (ret : Any.t.{g+1}) :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              x <- SB.sandbox msk' (ktr_after ret) ;;
              ktr_s x
            let next_t (ret : Any.t.{g+1}) :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              x <- SB.sandbox msk' (ktr_after ret) ;;
              ktr_t x
            have Hmask' :
                msk' Any.t.{g+1}
                  (sum1.inr1 (sum1.inl1
                    (callE.Call fn args))) = true := by
              simpa [subevent_call_cris_eq] using Hmask
            have Hcur_s :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris
                    (crisCall fn args next_s)) := by
              simpa [next_s, itreeS.trigger, ITree.trigger,
                itreeS.bind_trigger, SBRed.bind, SBRed.vis,
                Hmask', subevent_call_cris_eq, SB.msk_default,
                crisCall, crisCallCore, SBRed.ret,
                itreeS.bind_bind, itreeS.bind_ret_l] using
                Htid_src
            have Hcur_t :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris
                    (crisCall fn args next_t)) := by
              simpa [next_t, itreeS.trigger, ITree.trigger,
                itreeS.bind_trigger, SBRed.bind, SBRed.vis,
                Hmask', subevent_call_cris_eq, SB.msk_default,
                crisCall, crisCallCore, SBRed.ret,
                itreeS.bind_bind, itreeS.bind_ret_l] using
                Htid_tgt
            refine gsim_Call_src (Hi := Hcur_s) ?_
            have HprogSplit :=
              prog_s_prog_t (Γ := Γ) (α := α)
                (β := β) (τ := τ) mn msk jobs fn ctx
                rs_s rs_t WF
            rcases HprogSplit with Hnone | Hprog
            ·
                rcases Hnone with ⟨Hprog_s_none, _⟩
                rw [helping_callThreadCont_none
                  (prog := prog_s (Γ := Γ) (α := α)
                    (β := β) (τ := τ) mn msk jobs ctx rs_s)
                  (tid := stid)
                  (tp := tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                    (x.1.1 : lmodThread.{g+1} «Σ»)))
                  (st := (yieldSrcState ths mtid st_ctx, rs))
                  (fn := fn) (args := args)
                  (k := next_s) Hprog_s_none]
                exact helping_gsim_thread_triggerUB_src
                  (RR := fun ret_src ret_tgt :
                    threadRet.{g+1} «Σ» =>
                      ret_src.2 = ret_tgt.2)
                  smj_top pt
                  (interpThread
                    (prog_t (Γ := Γ) (α := α) (β := β)
                      (τ := τ) mn msk jobs ctx rs_t)
                    stid
                    (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                      (x.1.2 : lmodThread.{g+1} «Σ»)))
                    (yieldTgtState ths mtid st_ctx, rt))
            ·
                have Hrel_tau_next :
                    ∀ ret : Any.t.{g+1},
                      help_rel (Γ := Γ) (α := α)
                        (β := β) (τ := τ) (mn := mn)
                        (msk := msk) jobs
                        (⇓cris (Tau (next_s ret)))
                        (⇓cris (Tau (next_t ret))) none := by
                  intro ret
                  simpa [next_s, next_t, SBRed.tau,
                    Red.tau, itreeS.bind_tau] using
                    Hrel_sandbox (Tau (ktr_after ret))
                rcases Hprog with Hrunhelp | Hrest
                · rcases Hrunhelp with Hrun | Hhelp
                  · rcases Hrun with
                      ⟨Hfn, Hprog_s_run, Hprog_t_run⟩
                    subst fn
                    let new_s :
                        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                          Any.t.{g+1} :=
                      ITree.bind
                        ((run_s (Γ := Γ) (α := α)
                          (β := β) (τ := τ) mn jobs)
                          args)
                        (fun x : lmodThreadRet.{g+1} =>
                          Tau (⇓cris (next_s x)))
                    let new_t :
                        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                          Any.t.{g+1} :=
                      ITree.bind
                        ((run_t (Γ := Γ) (α := α)
                          (β := β) (τ := τ) mn jobs)
                          args)
                        (fun x : lmodThreadRet.{g+1} =>
                          Tau (⇓cris (next_t x)))
                    have Hnew_rel :
                        help_rel (Γ := Γ) (α := α)
                          (β := β) (τ := τ) (mn := mn)
                          (msk := msk) jobs new_s new_t
                          none := by
                      refine help_rel.help_rel_call
                        (Γ := Γ) (α := α) (β := β)
                        (τ := τ) (mn := mn) (msk := msk)
                        (jobs := jobs) (ctx := ctx)
                        (rs_s := rs_s) (rs_t := rs_t)
                        (fn := Helping.run mn)
                        (arg := args)
                        (itr_s := new_s) (itr_t := new_t)
                        (ktr_s := fun ret =>
                          Tau (next_s ret))
                        (ktr_t := fun ret =>
                          Tau (next_t ret)) ?_ WF ?_ ?_
                        Hrel_tau_next
                      · left
                        exact (dom_helping_on (Γ := Γ)
                          (α := α) (β := β) (τ := τ)
                          mn jobs
                          (fname.funid (Helping.run mn))).mpr
                          (Or.inl rfl)
                      · simpa [new_s, Hprog_s_run, unwrapU,
                          itreeS.bind_ret_l, Red.tau]
                      · simpa [new_t, Hprog_t_run, unwrapU,
                          itreeS.bind_ret_l, Red.tau]
                    rw [helping_callThreadCont_some
                      (prog := prog_s (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn msk jobs
                        ctx rs_s)
                      (tid := stid)
                      (tp := tl.map
                        (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                          (x.1.1 :
                            lmodThread.{g+1} «Σ»)))
                      (st := (yieldSrcState ths mtid st_ctx, rs))
                      (fn := Helping.run mn) (args := args)
                      (k := next_s)
                      (bd := run_s (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn jobs)
                      Hprog_s_run]
                    refine gsim_Call_tgt (Hi := Hcur_t) ?_
                    rw [helping_callThreadCont_some
                      (prog := prog_t (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn msk jobs
                        ctx rs_t)
                      (tid := stid)
                      (tp := tl.map
                        (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                          (x.1.2 :
                            lmodThread.{g+1} «Σ»)))
                      (st := (yieldTgtState ths mtid st_ctx, rt))
                      (fn := Helping.run mn) (args := args)
                      (k := next_t)
                      (bd := run_t (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn jobs)
                      Hprog_t_run]
                    exact Hcontinue_none rt rs Hres new_s
                      new_t Hnew_rel
                  · rcases Hhelp with
                      ⟨Hfn, Hprog_s_help, Hprog_t_help⟩
                    subst fn
                    let new_s :
                        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                          Any.t.{g+1} :=
                      ITree.bind
                        ((help_s (Γ := Γ) (α := α)
                          (β := β) (τ := τ) mn) args)
                        (fun x : lmodThreadRet.{g+1} =>
                          Tau (⇓cris (next_s x)))
                    let new_t :
                        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                          Any.t.{g+1} :=
                      ITree.bind
                        ((help_t (Γ := Γ) (α := α)
                          (β := β) (τ := τ) mn jobs) args)
                        (fun x : lmodThreadRet.{g+1} =>
                          Tau (⇓cris (next_t x)))
                    have Hnew_rel :
                        help_rel (Γ := Γ) (α := α)
                          (β := β) (τ := τ) (mn := mn)
                          (msk := msk) jobs new_s new_t
                          none := by
                      refine help_rel.help_rel_call
                        (Γ := Γ) (α := α) (β := β)
                        (τ := τ) (mn := mn) (msk := msk)
                        (jobs := jobs) (ctx := ctx)
                        (rs_s := rs_s) (rs_t := rs_t)
                        (fn := Helping.help mn)
                        (arg := args)
                        (itr_s := new_s) (itr_t := new_t)
                        (ktr_s := fun ret =>
                          Tau (next_s ret))
                        (ktr_t := fun ret =>
                          Tau (next_t ret)) ?_ WF ?_ ?_
                        Hrel_tau_next
                      · left
                        exact (dom_helping_on (Γ := Γ)
                          (α := α) (β := β) (τ := τ)
                          mn jobs
                          (fname.funid (Helping.help mn))).mpr
                          (Or.inr rfl)
                      · simpa [new_s, Hprog_s_help, unwrapU,
                          itreeS.bind_ret_l, Red.tau]
                      · simpa [new_t, Hprog_t_help, unwrapU,
                          itreeS.bind_ret_l, Red.tau]
                    rw [helping_callThreadCont_some
                      (prog := prog_s (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn msk jobs
                        ctx rs_s)
                      (tid := stid)
                      (tp := tl.map
                        (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                          (x.1.1 :
                            lmodThread.{g+1} «Σ»)))
                      (st := (yieldSrcState ths mtid st_ctx, rs))
                      (fn := Helping.help mn) (args := args)
                      (k := next_s)
                      (bd := help_s (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn)
                      Hprog_s_help]
                    refine gsim_Call_tgt (Hi := Hcur_t) ?_
                    rw [helping_callThreadCont_some
                      (prog := prog_t (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn msk jobs
                        ctx rs_t)
                      (tid := stid)
                      (tp := tl.map
                        (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                          (x.1.2 :
                            lmodThread.{g+1} «Σ»)))
                      (st := (yieldTgtState ths mtid st_ctx, rt))
                      (fn := Helping.help mn) (args := args)
                      (k := next_t)
                      (bd := help_t (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn jobs)
                      Hprog_t_help]
                    exact Hcontinue_none rt rs Hres new_s
                      new_t Hnew_rel
                · rcases Hrest with Hschprog | Hctxprog
                  · rcases Hschprog with
                      ⟨Hschdom, Hprog_s_sch_ex,
                        Hprog_t_eq⟩
                    rcases Hprog_s_sch_ex with
                      ⟨bd_sch, Hprog_s_sch⟩
                    have Hprog_t_sch :
                        prog_t (Γ := Γ) (α := α)
                          (β := β) (τ := τ) mn msk jobs
                          ctx rs_t fn =
                          some (ModTr.trans_fnsem
                            (SB.sandbox_body
                              (CFilter.filter_fnsem msk
                                bd_sch))) := by
                      rw [Hprog_t_eq, Hprog_s_sch]
                    let bd_call :
                        Any.t.{g+1} →
                          lmodThread.{g+1} «Σ» :=
                      ModTr.trans_fnsem
                        (SB.sandbox_body
                          (CFilter.filter_fnsem msk
                            bd_sch))
                    let new_s :
                        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                          Any.t.{g+1} :=
                      ITree.bind (bd_call args)
                        (fun x : lmodThreadRet.{g+1} =>
                          Tau (⇓cris (next_s x)))
                    let new_t :
                        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                          Any.t.{g+1} :=
                      ITree.bind (bd_call args)
                        (fun x : lmodThreadRet.{g+1} =>
                          Tau (⇓cris (next_t x)))
                    have Hnew_rel :
                        help_rel (Γ := Γ) (α := α)
                          (β := β) (τ := τ) (mn := mn)
                          (msk := msk) jobs new_s new_t
                          none := by
                      refine help_rel.help_rel_call
                        (Γ := Γ) (α := α) (β := β)
                        (τ := τ) (mn := mn) (msk := msk)
                        (jobs := jobs) (ctx := ctx)
                        (rs_s := rs_s) (rs_t := rs_t) (fn := fn)
                        (arg := args)
                        (itr_s := new_s) (itr_t := new_t)
                        (ktr_s := fun ret =>
                          Tau (next_s ret))
                        (ktr_t := fun ret =>
                          Tau (next_t ret)) ?_ WF ?_ ?_
                        Hrel_tau_next
                      · exact Or.inr Hschdom
                      · simpa [new_s, bd_call,
                          Hprog_s_sch, unwrapU,
                          itreeS.bind_ret_l, Red.tau]
                      · simpa [new_t, bd_call,
                          Hprog_t_sch, unwrapU,
                          itreeS.bind_ret_l, Red.tau]
                    rw [helping_callThreadCont_some
                      (prog := prog_s (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn msk jobs
                        ctx rs_s)
                      (tid := stid)
                      (tp := tl.map
                        (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                          (x.1.1 :
                            lmodThread.{g+1} «Σ»)))
                      (st := (yieldSrcState ths mtid st_ctx, rs))
                      (fn := fn) (args := args)
                      (k := next_s) (bd := bd_call)
                      (by simpa [bd_call] using
                        Hprog_s_sch)]
                    refine gsim_Call_tgt (Hi := Hcur_t) ?_
                    rw [helping_callThreadCont_some
                      (prog := prog_t (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn msk jobs
                        ctx rs_t)
                      (tid := stid)
                      (tp := tl.map
                        (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                          (x.1.2 :
                            lmodThread.{g+1} «Σ»)))
                      (st := (yieldTgtState ths mtid st_ctx, rt))
                      (fn := fn) (args := args)
                      (k := next_t) (bd := bd_call)
                      (by simpa [bd_call] using
                        Hprog_t_sch)]
                    exact Hcontinue_none rt rs Hres new_s
                      new_t Hnew_rel
                  · rcases Hctxprog with
                      ⟨_, Hprog_t_eq, Hctx_body⟩
                    rcases Hctx_body with
                      ⟨msk_body, bd_body, Hprog_s_body,
                        Hmsk_body⟩
                    have Hprog_t_body :
                        prog_t (Γ := Γ) (α := α)
                          (β := β) (τ := τ) mn msk jobs
                          ctx rs_t fn =
                          some (ModTr.trans_fnsem
                            (SB.sandbox_body
                              (msk_body, bd_body))) := by
                      rw [Hprog_t_eq, Hprog_s_body]
                    let bd_call :
                        Any.t.{g+1} →
                          lmodThread.{g+1} «Σ» :=
                      ModTr.trans_fnsem
                        (SB.sandbox_body
                          (msk_body, bd_body))
                    let new_s :
                        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                          Any.t.{g+1} :=
                      ITree.bind (bd_call args)
                        (fun x : lmodThreadRet.{g+1} =>
                          Tau (⇓cris (next_s x)))
                    let new_t :
                        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                          Any.t.{g+1} :=
                      ITree.bind (bd_call args)
                        (fun x : lmodThreadRet.{g+1} =>
                          Tau (⇓cris (next_t x)))
                    have Hnew_rel :
                        help_rel (Γ := Γ) (α := α)
                          (β := β) (τ := τ) (mn := mn)
                          (msk := msk) jobs new_s new_t
                          none := by
                      rcases case_itrH (R := Any.t.{g+1})
                          (bd_body args) with
                        ⟨ret, Hret⟩ | ⟨itr_tau, Htau⟩ |
                        Hrest_body
                      · subst bd_call
                        simpa [new_s, new_t,
                          ModTr.trans_fnsem,
                          SB.sandbox_body, Hret,
                          SBRed.ret, Red.ret,
                          itreeS.bind_ret_l,
                          Red.tau] using
                          Hrel_tau_next ret
                      · refine help_rel.help_rel_eq
                          (Γ := Γ) (α := α) (β := β)
                          (τ := τ) (mn := mn)
                          (msk := msk) (jobs := jobs)
                          (msk' := msk_body)
                          (itr_s := new_s)
                          (itr_t := new_t)
                          (ktr_s := fun ret =>
                            Tau (next_s ret))
                          (ktr_t := fun ret =>
                            Tau (next_t ret))
                          (itr := bd_body args) ?_ ?_
                          Hmsk_body ?_ Hrel_tau_next
                        · simp [new_s, bd_call,
                            ModTr.trans_fnsem,
                            SB.sandbox_body, Red.bind,
                            Red.tau]
                        · simp [new_t, bd_call,
                            ModTr.trans_fnsem,
                            SB.sandbox_body, Red.bind,
                            Red.tau]
                        · intro ret hret
                          rw [Htau] at hret
                          have ho := congrArg observe hret
                          unfold Tau Ret at ho
                          simp at ho
                      · refine help_rel.help_rel_eq
                          (Γ := Γ) (α := α) (β := β)
                          (τ := τ) (mn := mn)
                          (msk := msk) (jobs := jobs)
                          (msk' := msk_body)
                          (itr_s := new_s)
                          (itr_t := new_t)
                          (ktr_s := fun ret =>
                            Tau (next_s ret))
                          (ktr_t := fun ret =>
                            Tau (next_t ret))
                          (itr := bd_body args) ?_ ?_
                          Hmsk_body ?_ Hrel_tau_next
                        · simp [new_s, bd_call,
                            ModTr.trans_fnsem,
                            SB.sandbox_body, Red.bind,
                            Red.tau]
                        · simp [new_t, bd_call,
                            ModTr.trans_fnsem,
                            SB.sandbox_body, Red.bind,
                            Red.tau]
                        · intro ret hret
                          rw [hret] at Hrest_body
                          rcases Hrest_body with
                            ⟨P, body', Hshape⟩ |
                            ⟨radd, ktr, Hshape⟩ |
                            ⟨P, body', Hshape⟩ |
                            ⟨V, c, ktr, Hshape⟩ |
                            ⟨V, s, ktr, Hshape⟩ |
                            ⟨V, e, ktr, Hshape⟩
                          all_goals
                            have ho := congrArg observe Hshape
                            simp [Ret, itreeS.trigger,
                              ITree.trigger,
                              itreeS.bind_trigger] at ho
                            cases ho
                    rw [helping_callThreadCont_some
                      (prog := prog_s (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn msk jobs
                        ctx rs_s)
                      (tid := stid)
                      (tp := tl.map
                        (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                          (x.1.1 :
                            lmodThread.{g+1} «Σ»)))
                      (st := (yieldSrcState ths mtid st_ctx, rs))
                      (fn := fn) (args := args)
                      (k := next_s) (bd := bd_call)
                      (by simpa [bd_call] using
                        Hprog_s_body)]
                    refine gsim_Call_tgt (Hi := Hcur_t) ?_
                    rw [helping_callThreadCont_some
                      (prog := prog_t (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn msk jobs
                        ctx rs_t)
                      (tid := stid)
                      (tp := tl.map
                        (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                          (x.1.2 :
                            lmodThread.{g+1} «Σ»)))
                      (st := (yieldTgtState ths mtid st_ctx, rt))
                      (fn := fn) (args := args)
                      (k := next_t) (bd := bd_call)
                      (by simpa [bd_call] using
                        Hprog_t_body)]
                    exact Hcontinue_none rt rs Hres new_s
                      new_t Hnew_rel
          · have Hmask_bool :
                (msk' Any.t.{g+1}
                  (subevent (E := callE.{g+1})
                    (F := crisE.{g+1} «Σ»)
                    Any.t.{g+1}
                    (callE.Call fn args)) ||
                  SB.msk_default Any.t.{g+1}
                    (subevent (E := callE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      Any.t.{g+1}
                      (callE.Call fn args))) = false := by
              have Hmask_not' :
                  ¬ msk' Any.t.{g+1}
                    (sum1.inr1 (sum1.inl1
                      (callE.Call fn args))) = true := by
                simpa [subevent_call_cris_eq] using Hmask
              have Hmask_false' :
                  msk' Any.t.{g+1}
                    (sum1.inr1 (sum1.inl1
                      (callE.Call fn args))) = false :=
                bool_eq_false_of_not_true Hmask_not'
              simp [Hmask_false', subevent_call_cris_eq,
                SB.msk_default]
            have Htake_s :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                some (⇓cris
                  (crisTake («Σ» := «Σ»)
                    (EventProp.{g+1} False)
                    (fun h : EventProp.{g+1} False =>
                      False.elim
                        (C := Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          Any.t.{g+1})
                        h.down.down))) := by
              have Htmp :
                  (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                    (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris
                    (ITree.bind
                      (itreeS.vis (E := coreE.{g+1})
                        (F := crisE.{g+1} «Σ»)
                        (coreE.Take
                          (EventProp.{g+1} False))
                        (fun h : EventProp.{g+1} False =>
                          False.elim
                            (C := Citree.{g+1}
                              (crisE.{g+1} «Σ»)
                              Any.t.{g+1})
                            h.down.down))
                      (fun ret : Any.t.{g+1} =>
                        x <- SB.sandbox msk'
                          (ktr_after ret) ;;
                        ktr_s x))) := by
                have Htmp0 := Htid_src
                rw [SBRed.bind] at Htmp0
                have Hreject :
                    SB.sandbox msk'
                      (trigger (E := callE.{g+1})
                        (F := crisE.{g+1} «Σ»)
                        Any.t.{g+1}
                        (callE.Call fn args)) =
                    itreeS.vis (E := coreE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      (coreE.Take
                        (EventProp.{g+1} False))
                      (fun h : EventProp.{g+1} False =>
                        False.elim
                          (C := Citree.{g+1}
                            (crisE.{g+1} «Σ»)
                            Any.t.{g+1})
                          h.down.down) := by
                  exact sandbox_trigger_reject_eq_false_take
                    (msk := msk')
                    (ev := callE.Call fn args)
                    (Hmask := Hmask_bool)
                rw [Hreject] at Htmp0
                simpa [itreeS.bind_bind,
                  itreeS.bind_ret_l] using Htmp0
              simpa [false_take_vis_bind_eq_crisTake]
                using Htmp
            refine gsim_Take_src
              (X := EventProp.{g+1} False)
              (k := fun h : EventProp.{g+1} False =>
                False.elim
                  (C := Citree.{g+1} (crisE.{g+1} «Σ»)
                    Any.t.{g+1})
                  h.down.down) (Hi := Htake_s) ?_
            intro h
            exact False.elim h.down.down
      | Spawn fn args =>
          by_cases Hmask :
              msk' EventNat.{g+1}
                (subevent (E := callE.{g+1})
                  (F := crisE.{g+1} «Σ»)
                  EventNat.{g+1}
                  (callE.Spawn fn args)) = true
          · let next_s (tid' : Nat) :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              x <- SB.sandbox msk'
                (ktr_after (ULift.up tid' : EventNat.{g+1})) ;;
              ktr_s x
            let next_t (tid' : Nat) :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              x <- SB.sandbox msk'
                (ktr_after (ULift.up tid' : EventNat.{g+1})) ;;
              ktr_t x
            have Hmask' :
                msk' EventNat.{g+1}
                  (sum1.inr1 (sum1.inl1
                    (callE.Spawn fn args))) = true := by
              simpa [subevent_call_cris_eq] using Hmask
            have Hcur_s :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris
                    (crisSpawn fn args next_s)) := by
              simpa [next_s, itreeS.trigger, ITree.trigger,
                itreeS.bind_trigger, SBRed.bind, SBRed.vis,
                Hmask', subevent_call_cris_eq, SB.msk_default,
                crisSpawn, crisCallCore, SBRed.ret,
                itreeS.bind_bind, itreeS.bind_ret_l] using
                Htid_src
            have Hcur_t :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris
                    (crisSpawn fn args next_t)) := by
              simpa [next_t, itreeS.trigger, ITree.trigger,
                itreeS.bind_trigger, SBRed.bind, SBRed.vis,
                Hmask', subevent_call_cris_eq, SB.msk_default,
                crisSpawn, crisCallCore, SBRed.ret,
                itreeS.bind_bind, itreeS.bind_ret_l] using
                Htid_tgt
            refine gsim_Spawn_src (Hi := Hcur_s) ?_
            have HprogSplit :=
              prog_s_prog_t (Γ := Γ) (α := α)
                (β := β) (τ := τ) mn msk jobs fn ctx
                rs_s rs_t WF
            rcases HprogSplit with Hnone | Hprog
            · rcases Hnone with ⟨Hprog_s_none, _⟩
              rw [helping_spawnThreadCont_none
                (prog := prog_s (Γ := Γ) (α := α)
                  (β := β) (τ := τ) mn msk jobs ctx rs_s)
                (tid := stid)
                (tp := tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))
                (st := (yieldSrcState ths mtid st_ctx, rs))
                (fn := fn) (args := args)
                (k := next_s) Hprog_s_none]
              exact helping_gsim_thread_triggerUB_src
                (RR := fun ret_src ret_tgt :
                  threadRet.{g+1} «Σ» =>
                    ret_src.2 = ret_tgt.2)
                smj_top pt
                (interpThread
                  (prog_t (Γ := Γ) (α := α) (β := β)
                    (τ := τ) mn msk jobs ctx rs_t)
                  stid
                  (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                    (x.1.2 : lmodThread.{g+1} «Σ»)))
                  (yieldTgtState ths mtid st_ctx, rt))
            · have Hparent_rel :
                  help_rel (Γ := Γ) (α := α) (β := β)
                    (τ := τ) (mn := mn) (msk := msk) jobs
                    (⇓cris (next_s tl.length))
                    (⇓cris (next_t tl.length)) none := by
                simpa [next_s, next_t] using
                  Hrel_sandbox
                    (ktr_after
                      (ULift.up tl.length :
                        EventNat.{g+1}))
              have Hret_rel :
                  ∀ ret : Any.t.{g+1},
                    help_rel (Γ := Γ) (α := α)
                      (β := β) (τ := τ) (mn := mn)
                      (msk := msk) jobs
                      (⇓cris (Ret (E := crisE.{g+1} «Σ»)
                        ret))
                      (⇓cris (Ret (E := crisE.{g+1} «Σ»)
                        ret)) none := by
                intro ret
                simpa [Red.ret] using
                  (help_rel.help_rel_ret (Γ := Γ)
                    (α := α) (β := β) (τ := τ)
                    (mn := mn) (msk := msk) (jobs := jobs)
                    ret)
              rcases Hprog with Hrunhelp | Hrest
              · rcases Hrunhelp with Hrun | Hhelp
                · rcases Hrun with
                    ⟨Hfn, Hprog_s_run, Hprog_t_run⟩
                  subst fn
                  let child_s :
                      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                        Any.t.{g+1} :=
                    (run_s (Γ := Γ) (α := α) (β := β)
                      (τ := τ) mn jobs) args
                  let child_t :
                      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                        Any.t.{g+1} :=
                    (run_t (Γ := Γ) (α := α) (β := β)
                      (τ := τ) mn jobs) args
                  have Hchild_rel :
                      help_rel (Γ := Γ) (α := α)
                        (β := β) (τ := τ) (mn := mn)
                        (msk := msk) jobs child_s child_t
                        none := by
                    refine help_rel.help_rel_call
                      (Γ := Γ) (α := α) (β := β)
                      (τ := τ) (mn := mn) (msk := msk)
                      (jobs := jobs) (ctx := ctx)
                      (rs_s := rs_s) (rs_t := rs_t)
                      (fn := Helping.run mn)
                      (arg := args)
                      (itr_s := child_s) (itr_t := child_t)
                      (ktr_s := fun ret =>
                        Ret (E := crisE.{g+1} «Σ») ret)
                      (ktr_t := fun ret =>
                        Ret (E := crisE.{g+1} «Σ») ret)
                      ?_ WF ?_ ?_ Hret_rel
                    · left
                      exact (dom_helping_on (Γ := Γ)
                        (α := α) (β := β) (τ := τ)
                        mn jobs
                        (fname.funid (Helping.run mn))).mpr
                        (Or.inl rfl)
                    · simpa [child_s, Hprog_s_run, unwrapU,
                        itreeS.bind_ret_l, Red.ret] using
                        (itreeS.bind_ret_r child_s).symm
                    · simpa [child_t, Hprog_t_run, unwrapU,
                        itreeS.bind_ret_l, Red.ret] using
                        (itreeS.bind_ret_r child_t).symm
                  rw [helping_spawnThreadCont_some
                    (prog := prog_s (Γ := Γ) (α := α)
                      (β := β) (τ := τ) mn msk jobs
                      ctx rs_s)
                    (tid := stid)
                    (tp := tl.map
                      (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                        (x.1.1 : lmodThread.{g+1} «Σ»)))
                    (st := (yieldSrcState ths mtid st_ctx, rs))
                    (fn := Helping.run mn) (args := args)
                    (k := next_s)
                    (bd := run_s (Γ := Γ) (α := α)
                      (β := β) (τ := τ) mn jobs)
                    Hprog_s_run]
                  refine gsim_Spawn_tgt (Hi := Hcur_t) ?_
                  rw [helping_spawnThreadCont_some
                    (prog := prog_t (Γ := Γ) (α := α)
                      (β := β) (τ := τ) mn msk jobs
                      ctx rs_t)
                    (tid := stid)
                    (tp := tl.map
                      (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                        (x.1.2 : lmodThread.{g+1} «Σ»)))
                    (st := (yieldTgtState ths mtid st_ctx, rt))
                    (fn := Helping.run mn) (args := args)
                    (k := next_t)
                    (bd := run_t (Γ := Γ) (α := α)
                      (β := β) (τ := τ) mn jobs)
                    Hprog_t_run]
                  simpa [child_s, child_t] using
                    Hcontinue_spawn rt rs Hres
                      (⇓cris (next_s
                        (tl.map
                          (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                            (x.1.1 :
                              lmodThread.{g+1} «Σ»))).length))
                      (⇓cris (next_t tl.length))
                      child_s child_t
                      (by simpa [List.length_map] using
                        Hparent_rel) Hchild_rel
                · rcases Hhelp with
                    ⟨Hfn, Hprog_s_help, Hprog_t_help⟩
                  subst fn
                  let child_s :
                      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                        Any.t.{g+1} :=
                    (help_s (Γ := Γ) (α := α) (β := β)
                      (τ := τ) mn) args
                  let child_t :
                      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                        Any.t.{g+1} :=
                    (help_t (Γ := Γ) (α := α) (β := β)
                      (τ := τ) mn jobs) args
                  have Hchild_rel :
                      help_rel (Γ := Γ) (α := α)
                        (β := β) (τ := τ) (mn := mn)
                        (msk := msk) jobs child_s child_t
                        none := by
                    refine help_rel.help_rel_call
                      (Γ := Γ) (α := α) (β := β)
                      (τ := τ) (mn := mn) (msk := msk)
                      (jobs := jobs) (ctx := ctx)
                      (rs_s := rs_s) (rs_t := rs_t)
                      (fn := Helping.help mn)
                      (arg := args)
                      (itr_s := child_s) (itr_t := child_t)
                      (ktr_s := fun ret =>
                        Ret (E := crisE.{g+1} «Σ») ret)
                      (ktr_t := fun ret =>
                        Ret (E := crisE.{g+1} «Σ») ret)
                      ?_ WF ?_ ?_ Hret_rel
                    · left
                      exact (dom_helping_on (Γ := Γ)
                        (α := α) (β := β) (τ := τ)
                        mn jobs
                        (fname.funid (Helping.help mn))).mpr
                        (Or.inr rfl)
                    · simpa [child_s, Hprog_s_help, unwrapU,
                        itreeS.bind_ret_l, Red.ret] using
                        (itreeS.bind_ret_r child_s).symm
                    · simpa [child_t, Hprog_t_help, unwrapU,
                        itreeS.bind_ret_l, Red.ret] using
                        (itreeS.bind_ret_r child_t).symm
                  rw [helping_spawnThreadCont_some
                    (prog := prog_s (Γ := Γ) (α := α)
                      (β := β) (τ := τ) mn msk jobs
                      ctx rs_s)
                    (tid := stid)
                    (tp := tl.map
                      (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                        (x.1.1 : lmodThread.{g+1} «Σ»)))
                    (st := (yieldSrcState ths mtid st_ctx, rs))
                    (fn := Helping.help mn) (args := args)
                    (k := next_s)
                    (bd := help_s (Γ := Γ) (α := α)
                      (β := β) (τ := τ) mn)
                    Hprog_s_help]
                  refine gsim_Spawn_tgt (Hi := Hcur_t) ?_
                  rw [helping_spawnThreadCont_some
                    (prog := prog_t (Γ := Γ) (α := α)
                      (β := β) (τ := τ) mn msk jobs
                      ctx rs_t)
                    (tid := stid)
                    (tp := tl.map
                      (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                        (x.1.2 : lmodThread.{g+1} «Σ»)))
                    (st := (yieldTgtState ths mtid st_ctx, rt))
                    (fn := Helping.help mn) (args := args)
                    (k := next_t)
                    (bd := help_t (Γ := Γ) (α := α)
                      (β := β) (τ := τ) mn jobs)
                    Hprog_t_help]
                  simpa [child_s, child_t] using
                    Hcontinue_spawn rt rs Hres
                      (⇓cris (next_s
                        (tl.map
                          (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                            (x.1.1 :
                              lmodThread.{g+1} «Σ»))).length))
                      (⇓cris (next_t tl.length))
                      child_s child_t
                      (by simpa [List.length_map] using
                        Hparent_rel) Hchild_rel
              · rcases Hrest with Hschprog | Hctxprog
                · rcases Hschprog with
                    ⟨Hschdom, Hprog_s_sch_ex,
                      Hprog_t_eq⟩
                  rcases Hprog_s_sch_ex with
                    ⟨bd_sch, Hprog_s_sch⟩
                  have Hprog_t_sch :
                      prog_t (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn msk jobs
                        ctx rs_t fn =
                        some (ModTr.trans_fnsem
                          (SB.sandbox_body
                            (CFilter.filter_fnsem msk
                              bd_sch))) := by
                    rw [Hprog_t_eq, Hprog_s_sch]
                  let bd_call :
                      Any.t.{g+1} →
                        lmodThread.{g+1} «Σ» :=
                    ModTr.trans_fnsem
                      (SB.sandbox_body
                        (CFilter.filter_fnsem msk bd_sch))
                  let child : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                      Any.t.{g+1} := bd_call args
                  have Hchild_rel :
                      help_rel (Γ := Γ) (α := α)
                        (β := β) (τ := τ) (mn := mn)
                        (msk := msk) jobs child child
                        none := by
                    refine help_rel.help_rel_call
                      (Γ := Γ) (α := α) (β := β)
                      (τ := τ) (mn := mn) (msk := msk)
                      (jobs := jobs) (ctx := ctx)
                      (rs_s := rs_s) (rs_t := rs_t)
                      (fn := fn) (arg := args)
                      (itr_s := child) (itr_t := child)
                      (ktr_s := fun ret =>
                        Ret (E := crisE.{g+1} «Σ») ret)
                      (ktr_t := fun ret =>
                        Ret (E := crisE.{g+1} «Σ») ret)
                      ?_ WF ?_ ?_ Hret_rel
                    · exact Or.inr Hschdom
                    · simpa [child, bd_call, Hprog_s_sch,
                        unwrapU, itreeS.bind_ret_l,
                        Red.ret] using
                        (itreeS.bind_ret_r child).symm
                    · simpa [child, bd_call, Hprog_t_sch,
                        unwrapU, itreeS.bind_ret_l,
                        Red.ret] using
                        (itreeS.bind_ret_r child).symm
                  rw [helping_spawnThreadCont_some
                    (prog := prog_s (Γ := Γ) (α := α)
                      (β := β) (τ := τ) mn msk jobs
                      ctx rs_s)
                    (tid := stid)
                    (tp := tl.map
                      (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                        (x.1.1 : lmodThread.{g+1} «Σ»)))
                    (st := (yieldSrcState ths mtid st_ctx, rs))
                    (fn := fn) (args := args)
                    (k := next_s) (bd := bd_call)
                    (by simpa [bd_call] using
                      Hprog_s_sch)]
                  refine gsim_Spawn_tgt (Hi := Hcur_t) ?_
                  rw [helping_spawnThreadCont_some
                    (prog := prog_t (Γ := Γ) (α := α)
                      (β := β) (τ := τ) mn msk jobs
                      ctx rs_t)
                    (tid := stid)
                    (tp := tl.map
                      (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                        (x.1.2 : lmodThread.{g+1} «Σ»)))
                    (st := (yieldTgtState ths mtid st_ctx, rt))
                    (fn := fn) (args := args)
                    (k := next_t) (bd := bd_call)
                    (by simpa [bd_call] using
                      Hprog_t_sch)]
                  simpa [child] using
                    Hcontinue_spawn rt rs Hres
                      (⇓cris (next_s
                        (tl.map
                          (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                            (x.1.1 :
                              lmodThread.{g+1} «Σ»))).length))
                      (⇓cris (next_t tl.length))
                      child child
                      (by simpa [List.length_map] using
                        Hparent_rel) Hchild_rel
                · rcases Hctxprog with
                    ⟨_, Hprog_t_eq, Hctx_body⟩
                  rcases Hctx_body with
                    ⟨msk_body, bd_body, Hprog_s_body,
                      Hmsk_body⟩
                  have Hprog_t_body :
                      prog_t (Γ := Γ) (α := α)
                        (β := β) (τ := τ) mn msk jobs
                        ctx rs_t fn =
                        some (ModTr.trans_fnsem
                          (SB.sandbox_body
                            (msk_body, bd_body))) := by
                    rw [Hprog_t_eq, Hprog_s_body]
                  let bd_call :
                      Any.t.{g+1} →
                        lmodThread.{g+1} «Σ» :=
                    ModTr.trans_fnsem
                      (SB.sandbox_body
                        (msk_body, bd_body))
                  let child : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                      Any.t.{g+1} := bd_call args
                  have Hchild_rel :
                      help_rel (Γ := Γ) (α := α)
                        (β := β) (τ := τ) (mn := mn)
                        (msk := msk) jobs child child
                        none := by
                    rcases case_itrH (R := Any.t.{g+1})
                        (bd_body args) with
                      ⟨ret, Hret⟩ | ⟨itr_tau, Htau⟩ |
                      Hrest_body
                    · simpa [child, bd_call,
                        ModTr.trans_fnsem,
                        SB.sandbox_body, Hret, SBRed.ret,
                        Red.ret] using Hret_rel ret
                    · refine help_rel.help_rel_eq
                        (Γ := Γ) (α := α) (β := β)
                        (τ := τ) (mn := mn) (msk := msk)
                        (jobs := jobs) (msk' := msk_body)
                        (itr_s := child) (itr_t := child)
                        (ktr_s := fun ret =>
                          Ret (E := crisE.{g+1} «Σ») ret)
                        (ktr_t := fun ret =>
                          Ret (E := crisE.{g+1} «Σ») ret)
                        (itr := bd_body args) ?_ ?_
                        Hmsk_body ?_ Hret_rel
                      · simp [child, bd_call,
                          ModTr.trans_fnsem, SB.sandbox_body,
                          Red.bind, Red.ret,
                          itreeS.bind_ret_r]
                      · simp [child, bd_call,
                          ModTr.trans_fnsem, SB.sandbox_body,
                          Red.bind, Red.ret,
                          itreeS.bind_ret_r]
                      · intro ret hret
                        rw [Htau] at hret
                        have ho := congrArg observe hret
                        unfold Tau Ret at ho
                        simp at ho
                    · refine help_rel.help_rel_eq
                        (Γ := Γ) (α := α) (β := β)
                        (τ := τ) (mn := mn) (msk := msk)
                        (jobs := jobs) (msk' := msk_body)
                        (itr_s := child) (itr_t := child)
                        (ktr_s := fun ret =>
                          Ret (E := crisE.{g+1} «Σ») ret)
                        (ktr_t := fun ret =>
                          Ret (E := crisE.{g+1} «Σ») ret)
                        (itr := bd_body args) ?_ ?_
                        Hmsk_body ?_ Hret_rel
                      · simp [child, bd_call,
                          ModTr.trans_fnsem, SB.sandbox_body,
                          Red.bind, Red.ret,
                          itreeS.bind_ret_r]
                      · simp [child, bd_call,
                          ModTr.trans_fnsem, SB.sandbox_body,
                          Red.bind, Red.ret,
                          itreeS.bind_ret_r]
                      · intro ret hret
                        rw [hret] at Hrest_body
                        rcases Hrest_body with
                          ⟨P, body', Hshape⟩ |
                          ⟨radd, ktr, Hshape⟩ |
                          ⟨P, body', Hshape⟩ |
                          ⟨V, c, ktr, Hshape⟩ |
                          ⟨V, s, ktr, Hshape⟩ |
                          ⟨V, e, ktr, Hshape⟩
                        all_goals
                          have ho := congrArg observe Hshape
                          simp [Ret, itreeS.trigger,
                            ITree.trigger,
                            itreeS.bind_trigger] at ho
                          cases ho
                  rw [helping_spawnThreadCont_some
                    (prog := prog_s (Γ := Γ) (α := α)
                      (β := β) (τ := τ) mn msk jobs
                      ctx rs_s)
                    (tid := stid)
                    (tp := tl.map
                      (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                        (x.1.1 : lmodThread.{g+1} «Σ»)))
                    (st := (yieldSrcState ths mtid st_ctx, rs))
                    (fn := fn) (args := args)
                    (k := next_s) (bd := bd_call)
                    (by simpa [bd_call] using
                      Hprog_s_body)]
                  refine gsim_Spawn_tgt (Hi := Hcur_t) ?_
                  rw [helping_spawnThreadCont_some
                    (prog := prog_t (Γ := Γ) (α := α)
                      (β := β) (τ := τ) mn msk jobs
                      ctx rs_t)
                    (tid := stid)
                    (tp := tl.map
                      (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                        (x.1.2 : lmodThread.{g+1} «Σ»)))
                    (st := (yieldTgtState ths mtid st_ctx, rt))
                    (fn := fn) (args := args)
                    (k := next_t) (bd := bd_call)
                    (by simpa [bd_call] using
                      Hprog_t_body)]
                  simpa [child] using
                    Hcontinue_spawn rt rs Hres
                      (⇓cris (next_s
                        (tl.map
                          (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                            (x.1.1 :
                              lmodThread.{g+1} «Σ»))).length))
                      (⇓cris (next_t tl.length))
                      child child
                      (by simpa [List.length_map] using
                        Hparent_rel) Hchild_rel
          · have Hmask_bool :
                (msk' EventNat.{g+1}
                  (subevent (E := callE.{g+1})
                    (F := crisE.{g+1} «Σ»)
                    EventNat.{g+1}
                    (callE.Spawn fn args)) ||
                  SB.msk_default EventNat.{g+1}
                    (subevent (E := callE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      EventNat.{g+1}
                      (callE.Spawn fn args))) = false := by
              have Hmask_not' :
                  ¬ msk' EventNat.{g+1}
                    (sum1.inr1 (sum1.inl1
                      (callE.Spawn fn args))) = true := by
                simpa [subevent_call_cris_eq] using Hmask
              have Hmask_false' :
                  msk' EventNat.{g+1}
                    (sum1.inr1 (sum1.inl1
                      (callE.Spawn fn args))) = false :=
                bool_eq_false_of_not_true Hmask_not'
              simp [Hmask_false', subevent_call_cris_eq,
                SB.msk_default]
            have Htake_s :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                some (⇓cris
                  (crisTake («Σ» := «Σ»)
                    (EventProp.{g+1} False)
                    (fun h : EventProp.{g+1} False =>
                      False.elim
                        (C := Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          Any.t.{g+1})
                        h.down.down))) := by
              have Htmp :
                  (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                    (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris
                    (ITree.bind
                      (itreeS.vis (E := coreE.{g+1})
                        (F := crisE.{g+1} «Σ»)
                        (coreE.Take
                          (EventProp.{g+1} False))
                        (fun h : EventProp.{g+1} False =>
                          False.elim
                            (C := Citree.{g+1}
                              (crisE.{g+1} «Σ»)
                              EventNat.{g+1})
                            h.down.down))
                      (fun ret : EventNat.{g+1} =>
                        x <- SB.sandbox msk'
                          (ktr_after ret) ;;
                        ktr_s x))) := by
                have Htmp0 := Htid_src
                rw [SBRed.bind] at Htmp0
                have Hreject :
                    SB.sandbox msk'
                      (trigger (E := callE.{g+1})
                        (F := crisE.{g+1} «Σ»)
                        EventNat.{g+1}
                        (callE.Spawn fn args)) =
                    itreeS.vis (E := coreE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      (coreE.Take
                        (EventProp.{g+1} False))
                      (fun h : EventProp.{g+1} False =>
                        False.elim
                          (C := Citree.{g+1}
                            (crisE.{g+1} «Σ»)
                            EventNat.{g+1})
                          h.down.down) := by
                  exact sandbox_trigger_reject_eq_false_take
                    (msk := msk')
                    (ev := callE.Spawn fn args)
                    (Hmask := Hmask_bool)
                rw [Hreject] at Htmp0
                simpa [itreeS.bind_bind,
                  itreeS.bind_ret_l] using Htmp0
              simpa [false_take_vis_bind_eq_crisTake]
                using Htmp
            refine gsim_Take_src
              (X := EventProp.{g+1} False)
              (k := fun h : EventProp.{g+1} False =>
                False.elim
                  (C := Citree.{g+1} (crisE.{g+1} «Σ»)
                    Any.t.{g+1})
                  h.down.down) (Hi := Htake_s) ?_
            intro h
            exact False.elim h.down.down
      | Yield tid =>
          by_cases Hmask :
              msk' EventUnit.{g+1}
                (subevent (E := callE.{g+1})
                  (F := crisE.{g+1} «Σ»)
                  EventUnit.{g+1}
                  (callE.Yield tid)) = true
          · let next_s : Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
              x <- SB.sandbox msk' (ktr_after PUnit.unit) ;;
              ktr_s x
            let next_t : Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
              x <- SB.sandbox msk' (ktr_after PUnit.unit) ;;
              ktr_t x
            have Hmask' :
                msk' EventUnit.{g+1}
                  (sum1.inr1 (sum1.inl1
                    (callE.Yield tid))) = true := by
              simpa [subevent_call_cris_eq] using Hmask
            have Hcur_s :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris
                    (crisYield tid (fun _ => next_s))) := by
              simpa [next_s, itreeS.trigger, ITree.trigger,
                itreeS.bind_trigger, SBRed.bind, SBRed.vis,
                Hmask', subevent_call_cris_eq, SB.msk_default,
                crisYield, crisCallCore, SBRed.ret,
                itreeS.bind_bind, itreeS.bind_ret_l] using
                Htid_src
            have Hcur_t :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris
                    (crisYield tid (fun _ => next_t))) := by
              simpa [next_t, itreeS.trigger, ITree.trigger,
                itreeS.bind_trigger, SBRed.bind, SBRed.vis,
                Hmask', subevent_call_cris_eq, SB.msk_default,
                crisYield, crisCallCore, SBRed.ret,
                itreeS.bind_bind, itreeS.bind_ret_l] using
                Htid_tgt
            refine gsim_Yield_src (tid_s2 := tid)
              (Hi := Hcur_s) ?_
            refine CRIS.gsim_Yield_tgt (tid_t2 := tid)
              (Hi := Hcur_t) ?_
            have Hnext_rel :
                help_rel (Γ := Γ) (α := α) (β := β)
                  (τ := τ) (mn := mn) (msk := msk) jobs
                  (⇓cris next_s) (⇓cris next_t) none := by
              simpa [next_s, next_t] using
                Hrel_sandbox (ktr_after PUnit.unit)
            exact Hcontinue_none_active tid rt rs Hres
              (⇓cris next_s) (⇓cris next_t) Hnext_rel
          · have Hmask_bool :
                (msk' EventUnit.{g+1}
                  (subevent (E := callE.{g+1})
                    (F := crisE.{g+1} «Σ»)
                    EventUnit.{g+1}
                    (callE.Yield tid)) ||
                  SB.msk_default EventUnit.{g+1}
                    (subevent (E := callE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      EventUnit.{g+1}
                      (callE.Yield tid))) = false := by
              have Hmask_not' :
                  ¬ msk' EventUnit.{g+1}
                    (sum1.inr1 (sum1.inl1
                      (callE.Yield tid))) = true := by
                simpa [subevent_call_cris_eq] using Hmask
              have Hmask_false' :
                  msk' EventUnit.{g+1}
                    (sum1.inr1 (sum1.inl1
                      (callE.Yield tid))) = false :=
                bool_eq_false_of_not_true Hmask_not'
              simp [Hmask_false', subevent_call_cris_eq,
                SB.msk_default]
            have Htake_s :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                some (⇓cris
                  (crisTake («Σ» := «Σ»)
                    (EventProp.{g+1} False)
                    (fun h : EventProp.{g+1} False =>
                      False.elim
                        (C := Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          Any.t.{g+1})
                        h.down.down))) := by
              have Htmp :
                  (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                    (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris
                    (ITree.bind
                      (itreeS.vis (E := coreE.{g+1})
                        (F := crisE.{g+1} «Σ»)
                        (coreE.Take
                          (EventProp.{g+1} False))
                        (fun h : EventProp.{g+1} False =>
                          False.elim
                            (C := Citree.{g+1}
                              (crisE.{g+1} «Σ»)
                              EventUnit.{g+1})
                            h.down.down))
                      (fun _ : EventUnit.{g+1} =>
                        x <- SB.sandbox msk'
                          (ktr_after PUnit.unit) ;;
                        ktr_s x))) := by
                have Htmp0 := Htid_src
                rw [SBRed.bind] at Htmp0
                have Hreject :
                    SB.sandbox msk'
                      (trigger (E := callE.{g+1})
                        (F := crisE.{g+1} «Σ»)
                        EventUnit.{g+1}
                        (callE.Yield tid)) =
                    itreeS.vis (E := coreE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      (coreE.Take
                        (EventProp.{g+1} False))
                      (fun h : EventProp.{g+1} False =>
                        False.elim
                          (C := Citree.{g+1}
                            (crisE.{g+1} «Σ»)
                            EventUnit.{g+1})
                          h.down.down) := by
                  exact sandbox_trigger_reject_eq_false_take
                    (msk := msk') (ev := callE.Yield tid)
                    (Hmask := Hmask_bool)
                rw [Hreject] at Htmp0
                simpa [itreeS.bind_bind,
                  itreeS.bind_ret_l] using Htmp0
              simpa [false_take_vis_bind_eq_crisTake]
                using Htmp
            refine gsim_Take_src
              (X := EventProp.{g+1} False)
              (k := fun h : EventProp.{g+1} False =>
                False.elim
                  (C := Citree.{g+1} (crisE.{g+1} «Σ»)
                    Any.t.{g+1})
                  h.down.down) (Hi := Htake_s) ?_
            intro h
            exact False.elim h.down.down
      | GetTid =>
          by_cases Hmask :
              msk' EventNat.{g+1}
                (subevent (E := callE.{g+1})
                  (F := crisE.{g+1} «Σ»)
                  EventNat.{g+1}
                  callE.GetTid) = true
          · let next_s (tid' : Nat) :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              x <- SB.sandbox msk'
                (ktr_after (ULift.up tid' : EventNat.{g+1})) ;;
              ktr_s x
            let next_t (tid' : Nat) :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              x <- SB.sandbox msk'
                (ktr_after (ULift.up tid' : EventNat.{g+1})) ;;
              ktr_t x
            have Hmask' :
                msk' EventNat.{g+1}
                  (sum1.inr1 (sum1.inl1 callE.GetTid)) =
                    true := by
              simpa [subevent_call_cris_eq] using Hmask
            have Hcur_s :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris (crisGetTid next_s)) := by
              simpa [next_s, itreeS.trigger, ITree.trigger,
                itreeS.bind_trigger, SBRed.bind, SBRed.vis,
                Hmask', subevent_call_cris_eq, SB.msk_default,
                crisGetTid, crisCallCore, SBRed.ret,
                itreeS.bind_bind, itreeS.bind_ret_l] using
                Htid_src
            have Hcur_t :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris (crisGetTid next_t)) := by
              simpa [next_t, itreeS.trigger, ITree.trigger,
                itreeS.bind_trigger, SBRed.bind, SBRed.vis,
                Hmask', subevent_call_cris_eq, SB.msk_default,
                crisGetTid, crisCallCore, SBRed.ret,
                itreeS.bind_bind, itreeS.bind_ret_l] using
                Htid_tgt
            refine gsim_GetTid_src (Hi := Hcur_s) ?_
            refine gsim_GetTid_tgt (Hi := Hcur_t) ?_
            have Hnext_rel :
                help_rel (Γ := Γ) (α := α) (β := β)
                  (τ := τ) (mn := mn) (msk := msk) jobs
                  (⇓cris (next_s stid))
                  (⇓cris (next_t stid)) none := by
              simpa [next_s, next_t] using
                Hrel_sandbox
                  (ktr_after
                    (ULift.up stid : EventNat.{g+1}))
            exact Hcontinue_none rt rs Hres
              (⇓cris (next_s stid))
              (⇓cris (next_t stid)) Hnext_rel
          · have Hmask_bool :
                (msk' EventNat.{g+1}
                  (subevent (E := callE.{g+1})
                    (F := crisE.{g+1} «Σ»)
                    EventNat.{g+1}
                    callE.GetTid) ||
                  SB.msk_default EventNat.{g+1}
                    (subevent (E := callE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      EventNat.{g+1}
                      callE.GetTid)) = false := by
              have Hmask_not' :
                  ¬ msk' EventNat.{g+1}
                    (sum1.inr1 (sum1.inl1 callE.GetTid)) =
                      true := by
                simpa [subevent_call_cris_eq] using Hmask
              have Hmask_false' :
                  msk' EventNat.{g+1}
                    (sum1.inr1 (sum1.inl1 callE.GetTid)) =
                      false :=
                bool_eq_false_of_not_true Hmask_not'
              simp [Hmask_false', subevent_call_cris_eq,
                SB.msk_default]
            have Htake_s :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                some (⇓cris
                  (crisTake («Σ» := «Σ»)
                    (EventProp.{g+1} False)
                    (fun h : EventProp.{g+1} False =>
                      False.elim
                        (C := Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          Any.t.{g+1})
                        h.down.down))) := by
              have Htmp :
                  (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                    (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris
                    (ITree.bind
                      (itreeS.vis (E := coreE.{g+1})
                        (F := crisE.{g+1} «Σ»)
                        (coreE.Take
                          (EventProp.{g+1} False))
                        (fun h : EventProp.{g+1} False =>
                          False.elim
                            (C := Citree.{g+1}
                              (crisE.{g+1} «Σ»)
                              EventNat.{g+1})
                            h.down.down))
                      (fun ret : EventNat.{g+1} =>
                        x <- SB.sandbox msk'
                          (ktr_after ret) ;;
                        ktr_s x))) := by
                have Htmp0 := Htid_src
                rw [SBRed.bind] at Htmp0
                have Hreject :
                    SB.sandbox msk'
                      (trigger (E := callE.{g+1})
                        (F := crisE.{g+1} «Σ»)
                        EventNat.{g+1}
                        callE.GetTid) =
                    itreeS.vis (E := coreE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      (coreE.Take
                        (EventProp.{g+1} False))
                      (fun h : EventProp.{g+1} False =>
                        False.elim
                          (C := Citree.{g+1}
                            (crisE.{g+1} «Σ»)
                            EventNat.{g+1})
                          h.down.down) := by
                  exact sandbox_trigger_reject_eq_false_take
                    (msk := msk') (ev := callE.GetTid)
                    (Hmask := Hmask_bool)
                rw [Hreject] at Htmp0
                simpa [itreeS.bind_bind,
                  itreeS.bind_ret_l] using Htmp0
              simpa [false_take_vis_bind_eq_crisTake]
                using Htmp
            refine gsim_Take_src
              (X := EventProp.{g+1} False)
              (k := fun h : EventProp.{g+1} False =>
                False.elim
                  (C := Citree.{g+1} (crisE.{g+1} «Σ»)
                    Any.t.{g+1})
                  h.down.down) (Hi := Htake_s) ?_
            intro h
            exact False.elim h.down.down
    · subst itr
      cases s with
      | SPut k v =>
          by_cases Hmask :
              msk' EventUnit.{g+1}
                (subevent (E := pgE.{g+1})
                  (F := crisE.{g+1} «Σ»)
                  EventUnit.{g+1} (pgE.SPut k v)) = true
          · let next_s : Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
              x <- SB.sandbox msk' (ktr_after PUnit.unit) ;;
              ktr_s x
            let next_t : Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
              x <- SB.sandbox msk' (ktr_after PUnit.unit) ;;
              ktr_t x
            have Hmask' :
                msk' EventUnit.{g+1}
                  (sum1.inr1 (sum1.inr1 (sum1.inl1
                    (pgE.SPut k v)))) = true := by
              simpa [subevent_pg_cris_eq] using Hmask
            have Hcur_s :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris
                    (crisSPut k v (fun _ => next_s))) := by
              simpa [next_s, itreeS.trigger, ITree.trigger,
                itreeS.bind_trigger, SBRed.bind, SBRed.vis,
                Hmask', subevent_pg_cris_eq, SB.msk_default,
                crisSPut, SBRed.ret, itreeS.bind_bind,
                itreeS.bind_ret_l] using Htid_src
            have Hcur_t :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris
                    (crisSPut k v (fun _ => next_t))) := by
              simpa [next_t, itreeS.trigger, ITree.trigger,
                itreeS.bind_trigger, SBRed.bind, SBRed.vis,
                Hmask', subevent_pg_cris_eq, SB.msk_default,
                crisSPut, SBRed.ret, itreeS.bind_bind,
                itreeS.bind_ret_l] using Htid_tgt
            have HnotScope : k.scope ∉ SchI.scopes ++
                HelpingOn.scopes mn :=
              Hmskctx.2 k v Hmask
            have HnotSch : k.scope ∉ SchI.scopes := by
              intro h
              exact HnotScope (List.mem_append.mpr (Or.inl h))
            have Hst_src' :
                FinMap.map_Forall
                  (fun _ (v : Option Any.t.{g+1}) =>
                    v.isSome = true)
                  (yieldSrcState ths mtid
                    (PartialMap.insert st_ctx k (some v))) := by
              rw [← yieldSrcState_insert_ctx ths mtid
                st_ctx k v HnotSch]
              exact map_Forall_insert_some_state
                (yieldSrcState ths mtid st_ctx) k v Hst_src
            have Hst_tgt' :
                FinMap.map_Forall
                  (fun _ (v : Option Any.t.{g+1}) =>
                    v.isSome = true)
                  (yieldTgtState ths mtid
                    (PartialMap.insert st_ctx k (some v))) := by
              rw [← yieldTgtState_insert_ctx ths mtid
                st_ctx k v HnotSch]
              exact map_Forall_insert_some_state
                (yieldTgtState ths mtid st_ctx)
                k v Hst_tgt
            refine gsim_SPut_src (Hin := Hcur_s) Hst_src ?_
            refine gsim_SPut_tgt (Hin := Hcur_t) Hst_tgt ?_
            rw [yieldSrcState_insert_ctx ths mtid st_ctx
              k v HnotSch]
            have Hnext_rel :
                help_rel (Γ := Γ) (α := α) (β := β)
                  (τ := τ) (mn := mn) (msk := msk) jobs
                  (⇓cris next_s) (⇓cris next_t) none := by
              simpa [next_s, next_t] using
                Hrel_sandbox (ktr_after PUnit.unit)
            exact Hcontinue_none_state rt rs Hres
              (PartialMap.insert st_ctx k (some v))
              Hst_src' Hst_tgt' (⇓cris next_s)
              (⇓cris next_t) Hnext_rel
          · have Hmask_bool :
                (msk' EventUnit.{g+1}
                  (subevent (E := pgE.{g+1})
                    (F := crisE.{g+1} «Σ»)
                    EventUnit.{g+1} (pgE.SPut k v)) ||
                  SB.msk_default EventUnit.{g+1}
                    (subevent (E := pgE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      EventUnit.{g+1}
                      (pgE.SPut k v))) = false := by
              have Hmask_not' :
                  ¬ msk' EventUnit.{g+1}
                    (sum1.inr1 (sum1.inr1 (sum1.inl1
                      (pgE.SPut k v)))) = true := by
                simpa [subevent_pg_cris_eq] using Hmask
              have Hmask_false' :
                  msk' EventUnit.{g+1}
                    (sum1.inr1 (sum1.inr1 (sum1.inl1
                      (pgE.SPut k v)))) = false :=
                bool_eq_false_of_not_true Hmask_not'
              simp [Hmask_false', subevent_pg_cris_eq,
                SB.msk_default]
            have Htake_s :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                some (⇓cris
                  (crisTake («Σ» := «Σ»)
                    (EventProp.{g+1} False)
                    (fun h : EventProp.{g+1} False =>
                      False.elim
                        (C := Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          Any.t.{g+1})
                        h.down.down))) := by
              have Htmp :
                  (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                    (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris
                    (ITree.bind
                      (itreeS.vis (E := coreE.{g+1})
                        (F := crisE.{g+1} «Σ»)
                        (coreE.Take
                          (EventProp.{g+1} False))
                        (fun h : EventProp.{g+1} False =>
                          False.elim
                            (C := Citree.{g+1}
                              (crisE.{g+1} «Σ»)
                              EventUnit.{g+1})
                            h.down.down))
                      (fun _ : EventUnit.{g+1} =>
                        x <- SB.sandbox msk'
                          (ktr_after PUnit.unit) ;;
                        ktr_s x))) := by
                have Htmp0 := Htid_src
                rw [SBRed.bind] at Htmp0
                have Hreject :
                    SB.sandbox msk'
                      (trigger (E := pgE.{g+1})
                        (F := crisE.{g+1} «Σ»)
                        EventUnit.{g+1}
                        (pgE.SPut k v)) =
                    itreeS.vis (E := coreE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      (coreE.Take
                        (EventProp.{g+1} False))
                      (fun h : EventProp.{g+1} False =>
                        False.elim
                          (C := Citree.{g+1}
                            (crisE.{g+1} «Σ»)
                            EventUnit.{g+1})
                          h.down.down) := by
                  exact sandbox_trigger_reject_eq_false_take
                    (msk := msk') (ev := pgE.SPut k v)
                    (Hmask := Hmask_bool)
                rw [Hreject] at Htmp0
                simpa [itreeS.bind_bind,
                  itreeS.bind_ret_l] using Htmp0
              simpa [false_take_vis_bind_eq_crisTake]
                using Htmp
            refine gsim_Take_src
              (X := EventProp.{g+1} False)
              (k := fun h : EventProp.{g+1} False =>
                False.elim
                  (C := Citree.{g+1} (crisE.{g+1} «Σ»)
                    Any.t.{g+1})
                  h.down.down) (Hi := Htake_s) ?_
            intro h
            exact False.elim h.down.down
      | SGet k =>
          by_cases Hmask :
              msk' Any.t.{g+1}
                (subevent (E := pgE.{g+1})
                  (F := crisE.{g+1} «Σ»)
                  Any.t.{g+1} (pgE.SGet k)) = true
          · let next_s (x : Any.t.{g+1}) :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              y <- SB.sandbox msk' (ktr_after x) ;; ktr_s y
            let next_t (x : Any.t.{g+1}) :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              y <- SB.sandbox msk' (ktr_after x) ;; ktr_t y
            have Hmask' :
                msk' Any.t.{g+1}
                  (sum1.inr1 (sum1.inr1 (sum1.inl1
                    (pgE.SGet k)))) = true := by
              simpa [subevent_pg_cris_eq] using Hmask
            have Hcur_s :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris (crisSGet k next_s)) := by
              simpa [next_s, itreeS.trigger, ITree.trigger,
                itreeS.bind_trigger, SBRed.bind, SBRed.vis,
                Hmask', subevent_pg_cris_eq, SB.msk_default,
                crisSGet, SBRed.ret, itreeS.bind_bind,
                itreeS.bind_ret_l] using Htid_src
            have Hcur_t :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris (crisSGet k next_t)) := by
              simpa [next_t, itreeS.trigger, ITree.trigger,
                itreeS.bind_trigger, SBRed.bind, SBRed.vis,
                Hmask', subevent_pg_cris_eq, SB.msk_default,
                crisSGet, SBRed.ret, itreeS.bind_bind,
                itreeS.bind_ret_l] using Htid_tgt
            have HnotScope : k.scope ∉ SchI.scopes ++
                HelpingOn.scopes mn :=
              Hmskctx.1 k Hmask
            have HnotSch : k.scope ∉ SchI.scopes := by
              intro h
              exact HnotScope (List.mem_append.mpr (Or.inl h))
            let vctx : Any.t.{g+1} := stateGetDefault st_ctx k
            have Hget_src :
                stateGetDefault (yieldSrcState ths mtid st_ctx)
                  k = vctx := by
              simpa [vctx] using
                yieldSrcState_get_ctx ths mtid st_ctx k HnotSch
            have Hget_tgt :
                stateGetDefault
                  (yieldTgtState ths mtid st_ctx)
                  k = vctx := by
              simpa [vctx] using
                yieldTgtState_get_ctx ths mtid st_ctx k HnotSch
            refine gsim_SGet_tgt (Hin := Hcur_t) Hst_tgt ?_
            refine gsim_SGet_src (Hin := Hcur_s) Hst_src ?_
            rw [Hget_src]
            have Hnext_rel :
                help_rel (Γ := Γ) (α := α) (β := β)
                  (τ := τ) (mn := mn) (msk := msk) jobs
                  (⇓cris (next_s vctx))
                  (⇓cris (next_t vctx)) none := by
              simpa [next_s, next_t, vctx] using
                Hrel_sandbox (ktr_after vctx)
            exact Hcontinue_none rt rs Hres
              (⇓cris (next_s vctx))
              (⇓cris (next_t vctx)) Hnext_rel
          · have Hmask_bool :
                (msk' Any.t.{g+1}
                  (subevent (E := pgE.{g+1})
                    (F := crisE.{g+1} «Σ»)
                    Any.t.{g+1} (pgE.SGet k)) ||
                  SB.msk_default Any.t.{g+1}
                    (subevent (E := pgE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      Any.t.{g+1}
                      (pgE.SGet k))) = false := by
              have Hmask_not' :
                  ¬ msk' Any.t.{g+1}
                    (sum1.inr1 (sum1.inr1 (sum1.inl1
                      (pgE.SGet k)))) = true := by
                simpa [subevent_pg_cris_eq] using Hmask
              have Hmask_false' :
                  msk' Any.t.{g+1}
                    (sum1.inr1 (sum1.inr1 (sum1.inl1
                      (pgE.SGet k)))) = false :=
                bool_eq_false_of_not_true Hmask_not'
              simp [Hmask_false', subevent_pg_cris_eq,
                SB.msk_default]
            have Htake_s :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                some (⇓cris
                  (crisTake («Σ» := «Σ»)
                    (EventProp.{g+1} False)
                    (fun h : EventProp.{g+1} False =>
                      False.elim
                        (C := Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          Any.t.{g+1})
                        h.down.down))) := by
              have Htmp :
                  (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                    (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris
                    (ITree.bind
                      (itreeS.vis (E := coreE.{g+1})
                        (F := crisE.{g+1} «Σ»)
                        (coreE.Take
                          (EventProp.{g+1} False))
                        (fun h : EventProp.{g+1} False =>
                          False.elim
                            (C := Citree.{g+1}
                              (crisE.{g+1} «Σ»)
                              Any.t.{g+1})
                            h.down.down))
                      (fun r : Any.t.{g+1} =>
                        x <- SB.sandbox msk'
                          (ktr_after r) ;;
                        ktr_s x))) := by
                have Htmp0 := Htid_src
                rw [SBRed.bind] at Htmp0
                have Hreject :
                    SB.sandbox msk'
                      (trigger (E := pgE.{g+1})
                        (F := crisE.{g+1} «Σ»)
                        Any.t.{g+1}
                        (pgE.SGet k)) =
                    itreeS.vis (E := coreE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      (coreE.Take
                        (EventProp.{g+1} False))
                      (fun h : EventProp.{g+1} False =>
                        False.elim
                          (C := Citree.{g+1}
                            (crisE.{g+1} «Σ»)
                            Any.t.{g+1})
                          h.down.down) := by
                  exact sandbox_trigger_reject_eq_false_take
                    (msk := msk') (ev := pgE.SGet k)
                    (Hmask := Hmask_bool)
                rw [Hreject] at Htmp0
                simpa [itreeS.bind_bind,
                  itreeS.bind_ret_l] using Htmp0
              simpa [false_take_vis_bind_eq_crisTake]
                using Htmp
            refine gsim_Take_src
              (X := EventProp.{g+1} False)
              (k := fun h : EventProp.{g+1} False =>
                False.elim
                  (C := Citree.{g+1} (crisE.{g+1} «Σ»)
                    Any.t.{g+1})
                  h.down.down) (Hi := Htake_s) ?_
            intro h
            exact False.elim h.down.down
    · subst itr
      cases e with
      | Choose =>
          let next_s (x : V) :
              Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
            y <- SB.sandbox msk' (ktr_after x) ;; ktr_s y
          let next_t (x : V) :
              Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
            y <- SB.sandbox msk' (ktr_after x) ;; ktr_t y
          have Hcur_s :
              (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                some (⇓cris (crisChoose V next_s)) := by
            simpa [next_s, itreeS.trigger, ITree.trigger,
              itreeS.bind_trigger, SBRed.bind, SBRed.vis,
              subevent_core_cris_eq, SB.msk_default,
              Bool.true_or, crisChoose, crisCore, SBRed.ret,
              itreeS.bind_bind, itreeS.bind_ret_l] using Htid_src
          have Hcur_t :
              (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
                some (⇓cris (crisChoose V next_t)) := by
            simpa [next_t, itreeS.trigger, ITree.trigger,
              itreeS.bind_trigger, SBRed.bind, SBRed.vis,
              subevent_core_cris_eq, SB.msk_default,
              Bool.true_or, crisChoose, crisCore, SBRed.ret,
              itreeS.bind_bind, itreeS.bind_ret_l] using Htid_tgt
          refine gsim_Choose_tgt (X := V) (Hi := Hcur_t) ?_
          intro x
          refine gsim_Choose_src (X := V) (Hi := Hcur_s) ?_
          refine ⟨x, ?_⟩
          have Hnext_rel :
              help_rel (Γ := Γ) (α := α) (β := β)
                (τ := τ) (mn := mn) (msk := msk) jobs
                (⇓cris (next_s x)) (⇓cris (next_t x))
                none := by
            simpa [next_s, next_t] using
              Hrel_sandbox (ktr_after x)
          exact Hcontinue_none rt rs Hres (⇓cris (next_s x))
            (⇓cris (next_t x)) Hnext_rel
      | Take =>
          by_cases Hmask :
              msk' V
                (subevent (E := coreE.{g+1})
                  (F := crisE.{g+1} «Σ») V
                  (coreE.Take V)) = true ∨
              SB.msk_default V
                (subevent (E := coreE.{g+1})
                  (F := crisE.{g+1} «Σ») V
                  (coreE.Take V)) = true
          · let next_s (x : V) :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              y <- SB.sandbox msk' (ktr_after x) ;; ktr_s y
            let next_t (x : V) :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              y <- SB.sandbox msk' (ktr_after x) ;; ktr_t y
            classical
            have Hmask_bool :
                (msk' V
                  (subevent (E := coreE.{g+1})
                    (F := crisE.{g+1} «Σ») V
                    (coreE.Take V)) ||
                  SB.msk_default V
                    (subevent (E := coreE.{g+1})
                      (F := crisE.{g+1} «Σ») V
                      (coreE.Take V))) = true := by
              rcases Hmask with h | h <;> simp [h]
            have Hmask_prop :
                msk' V
                  (sum1.inr1 (sum1.inr1 (sum1.inr1
                    (coreE.Take V)))) = true ∨
                  ∃ P : Prop, V = EventProp.{g+1} P := by
              simpa [Bool.or_eq_true, subevent_core_cris_eq,
                SB.msk_default]
                using Hmask_bool
            have Hmask_cond :
                (msk' V
                    (sum1.inr1 (sum1.inr1 (sum1.inr1
                      (coreE.Take V)))) ||
                  decide (∃ P : Prop, V = EventProp.{g+1} P)) = true := by
              simpa [Bool.or_eq_true] using Hmask_prop
            have Hcur_s :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                some (⇓cris (crisTake V next_s)) := by
              simpa [next_s, itreeS.trigger, ITree.trigger,
                itreeS.bind_trigger, SBRed.bind, SBRed.vis,
                Hmask_cond, Bool.cond_true, subevent_core_cris_eq,
                SB.msk_default, Bool.true_or, crisTake, crisCore, SBRed.ret,
                itreeS.bind_bind, itreeS.bind_ret_l] using Htid_src
            have Hcur_t :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
                some (⇓cris (crisTake V next_t)) := by
              simpa [next_t, itreeS.trigger, ITree.trigger,
                itreeS.bind_trigger, SBRed.bind, SBRed.vis,
                Hmask_cond, Bool.cond_true, subevent_core_cris_eq,
                SB.msk_default, Bool.true_or, crisTake, crisCore, SBRed.ret,
                itreeS.bind_bind, itreeS.bind_ret_l] using Htid_tgt
            refine gsim_Take_src (X := V) (Hi := Hcur_s) ?_
            intro x
            refine gsim_Take_tgt (X := V) (Hi := Hcur_t) ?_
            refine ⟨x, ?_⟩
            have Hnext_rel :
                help_rel (Γ := Γ) (α := α) (β := β)
                  (τ := τ) (mn := mn) (msk := msk) jobs
                  (⇓cris (next_s x)) (⇓cris (next_t x))
                  none := by
              simpa [next_s, next_t] using
                Hrel_sandbox (ktr_after x)
            exact Hcontinue_none rt rs Hres (⇓cris (next_s x))
              (⇓cris (next_t x)) Hnext_rel
          · have Hmask_bool :
                (msk' V
                  (subevent (E := coreE.{g+1})
                    (F := crisE.{g+1} «Σ») V
                    (coreE.Take V)) ||
                  SB.msk_default V
                    (subevent (E := coreE.{g+1})
                      (F := crisE.{g+1} «Σ») V
                      (coreE.Take V))) = false := by
              exact bool_or_eq_false_of_not_or Hmask
            have Htake_s :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                some (⇓cris
                  (crisTake («Σ» := «Σ»)
                    (EventProp.{g+1} False)
                    (fun h : EventProp.{g+1} False =>
                      False.elim
                        (C := Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          Any.t.{g+1})
                        h.down.down))) := by
              have Htmp :
                  (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                    (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris
                    (ITree.bind
                      (itreeS.vis (E := coreE.{g+1})
                        (F := crisE.{g+1} «Σ»)
                        (coreE.Take
                          (EventProp.{g+1} False))
                        (fun h : EventProp.{g+1} False =>
                          False.elim
                            (C := Citree.{g+1}
                              (crisE.{g+1} «Σ») V)
                            h.down.down))
                      (fun r : V =>
                        x <- SB.sandbox msk'
                          (ktr_after r) ;;
                        ktr_s x))) := by
                have Htmp0 := Htid_src
                rw [SBRed.bind] at Htmp0
                have Hreject :
                    SB.sandbox msk'
                      (trigger (E := coreE.{g+1})
                        (F := crisE.{g+1} «Σ») V
                        (coreE.Take V)) =
                    itreeS.vis (E := coreE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      (coreE.Take
                        (EventProp.{g+1} False))
                      (fun h : EventProp.{g+1} False =>
                        False.elim
                          (C := Citree.{g+1}
                            (crisE.{g+1} «Σ») V)
                          h.down.down) := by
                  exact sandbox_trigger_reject_eq_false_take
                    (msk := msk') (ev := coreE.Take V)
                    (Hmask := Hmask_bool)
                rw [Hreject] at Htmp0
                simpa [itreeS.bind_bind,
                  itreeS.bind_ret_l] using Htmp0
              simpa [false_take_vis_bind_eq_crisTake]
                using Htmp
            refine gsim_Take_src
              (X := EventProp.{g+1} False)
              (k := fun h : EventProp.{g+1} False =>
                False.elim
                  (C := Citree.{g+1} (crisE.{g+1} «Σ»)
                    Any.t.{g+1})
                  h.down.down) (Hi := Htake_s) ?_
            intro h
            exact False.elim h.down.down
      | IO fn args =>
          by_cases Hmask :
              msk' V
                (subevent (E := coreE.{g+1})
                  (F := crisE.{g+1} «Σ») V
                  (coreE.IO fn args)) = true ∨
              SB.msk_default V
                (subevent (E := coreE.{g+1})
                  (F := crisE.{g+1} «Σ») V
                  (coreE.IO fn args)) = true
          · let next_s (ret : V) :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              y <- SB.sandbox msk' (ktr_after ret) ;;
              ktr_s y
            let next_t (ret : V) :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              y <- SB.sandbox msk' (ktr_after ret) ;;
              ktr_t y
            have Hmask_bool :
                (msk' V
                  (subevent (E := coreE.{g+1})
                    (F := crisE.{g+1} «Σ») V
                    (coreE.IO fn args)) ||
                  SB.msk_default V
                    (subevent (E := coreE.{g+1})
                      (F := crisE.{g+1} «Σ») V
                      (coreE.IO fn args))) = true := by
              rcases Hmask with h | h <;> simp [h]
            have Hmask_bool' :
                msk' V
                  (sum1.inr1 (sum1.inr1 (sum1.inr1
                    (coreE.IO fn args)))) = true := by
              simpa [subevent_core_cris_eq, SB.msk_default]
                using Hmask_bool
            have Hcur_s :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris (crisIO fn args next_s)) := by
              simpa [next_s, itreeS.trigger, ITree.trigger,
                itreeS.bind_trigger, SBRed.bind, SBRed.vis,
                Hmask_bool', subevent_core_cris_eq, SB.msk_default,
                Bool.true_or, crisIO, crisCore, SBRed.ret,
                itreeS.bind_bind, itreeS.bind_ret_l] using Htid_src
            have Hcur_t :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris (crisIO fn args next_t)) := by
              simpa [next_t, itreeS.trigger, ITree.trigger,
                itreeS.bind_trigger, SBRed.bind, SBRed.vis,
                Hmask_bool', subevent_core_cris_eq, SB.msk_default,
                Bool.true_or, crisIO, crisCore, SBRed.ret,
                itreeS.bind_bind, itreeS.bind_ret_l] using Htid_tgt
            refine gsim_IO (His := Hcur_s) (Hit := Hcur_t) ?_
            intro ret
            have Hnext_rel :
                help_rel (Γ := Γ) (α := α) (β := β)
                  (τ := τ) (mn := mn) (msk := msk) jobs
                  (⇓cris (next_s ret))
                  (⇓cris (next_t ret)) none := by
              simpa [next_s, next_t] using
                Hrel_sandbox (ktr_after ret)
            exact Hcontinue_none rt rs Hres
              (⇓cris (next_s ret)) (⇓cris (next_t ret))
              Hnext_rel
          · have Hmask_bool :
                (msk' V
                  (subevent (E := coreE.{g+1})
                    (F := crisE.{g+1} «Σ») V
                    (coreE.IO fn args)) ||
                  SB.msk_default V
                    (subevent (E := coreE.{g+1})
                      (F := crisE.{g+1} «Σ») V
                      (coreE.IO fn args))) = false := by
              exact bool_or_eq_false_of_not_or Hmask
            have Htake_s :
                (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                  (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                some (⇓cris
                  (crisTake («Σ» := «Σ»)
                    (EventProp.{g+1} False)
                    (fun h : EventProp.{g+1} False =>
                      False.elim
                        (C := Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          Any.t.{g+1})
                        h.down.down))) := by
              have Htmp :
                  (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                    (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                  some (⇓cris
                    (ITree.bind
                      (itreeS.vis (E := coreE.{g+1})
                        (F := crisE.{g+1} «Σ»)
                        (coreE.Take
                          (EventProp.{g+1} False))
                        (fun h : EventProp.{g+1} False =>
                          False.elim
                            (C := Citree.{g+1}
                              (crisE.{g+1} «Σ») V)
                            h.down.down))
                      (fun ret : V =>
                        x <- SB.sandbox msk'
                          (ktr_after ret) ;;
                        ktr_s x))) := by
                have Htmp0 := Htid_src
                rw [SBRed.bind] at Htmp0
                have Hreject :
                    SB.sandbox msk'
                      (trigger (E := coreE.{g+1})
                        (F := crisE.{g+1} «Σ») V
                        (coreE.IO fn args)) =
                    itreeS.vis (E := coreE.{g+1})
                      (F := crisE.{g+1} «Σ»)
                      (coreE.Take
                        (EventProp.{g+1} False))
                      (fun h : EventProp.{g+1} False =>
                        False.elim
                          (C := Citree.{g+1}
                            (crisE.{g+1} «Σ») V)
                          h.down.down) := by
                  exact sandbox_trigger_reject_eq_false_take
                    (msk := msk') (ev := coreE.IO fn args)
                    (Hmask := Hmask_bool)
                rw [Hreject] at Htmp0
                simpa [itreeS.bind_bind,
                  itreeS.bind_ret_l] using Htmp0
              simpa [false_take_vis_bind_eq_crisTake]
                using Htmp
            refine gsim_Take_src
              (X := EventProp.{g+1} False)
              (k := fun h : EventProp.{g+1} False =>
                False.elim
                  (C := Citree.{g+1} (crisE.{g+1} «Σ»)
                    Any.t.{g+1})
                  h.down.down) (Hi := Htake_s) ?_
            intro h
            exact False.elim h.down.down

end HelpingOnOff

end
end CRIS
