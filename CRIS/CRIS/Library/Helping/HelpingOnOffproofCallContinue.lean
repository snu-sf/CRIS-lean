/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofHelperThread
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off call continuation case

Generic continuation helper used inside Rocq HEAD split point line 2543.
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
Internal continuation lemma from Rocq HEAD line 2543 `{ (* call case *) }`.
It handles an untagged thread whose next source/target actions are matching
calls, dispatching the function body through the source/target program split.
-/
theorem helping_onoff_continue_call
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (WF : Mod.wf
      (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (rt rs : GRAUR «Σ»)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (reqmap : GMap Nat help_state.{g})
    (itr_s itr_tgt0 : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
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
    (Hreqmap : reqmap_rel tl reqmap) :
    ∀ (fn : String) (args : Any.t.{g+1})
      (k_s k_t :
        Any.t.{g+1} →
          Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1}),
      (∀ ret : Any.t.{g+1},
        help_rel (Γ := Γ) (α := α) (β := β)
          (τ := τ) (mn := mn) (msk := msk) jobs
          (⇓cris (Tau (k_s ret)))
          (⇓cris (Tau (k_t ret))) none) →
      (none : HelpThreadTag.{g}) = none →
      gpaco7 (@_gsim.{g+1,g+2,g+2})
        (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
        (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2) smj_top smj_top
        (interpThread
          (prog_s (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn msk jobs ctx rs_s)
          stid
          ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
              (⇓cris
                (crisCall fn args k_s)))
          (yieldSrcState ths mtid st_ctx, rs))
        (interpThread
          (prog_t (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn msk jobs ctx rs_t)
          stid
          ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
              (⇓cris
                (crisCall fn args k_t)))
          (yieldTgtState ths mtid st_ctx, rt)) := by
  have Hcontinue_none :=
    helping_onoff_continue_none
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx reqmap
      CIH Hstid_cur_length Hlookup Hst_src Hst_tgt
  intro fn args k_s k_t Hrel_tau_next
    Hno_none
  have Hstid_src_map_length :
      stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»))).length := by
    simpa [List.length_map] using Hstid_cur_length
  have Hstid_tgt_map_length :
      stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»))).length := by
    simpa [List.length_map] using Hstid_cur_length
  refine gsim_Call_src (fn := fn)
    (args := args) (k := k_s) (Hi := by
    simp [List.getElem?_set_self Hstid_src_map_length]) ?_
  have HprogSplit :=
    prog_s_prog_t (Γ := Γ) (α := α) (β := β)
      (τ := τ) mn msk jobs fn ctx rs_s rs_t WF
  rcases HprogSplit with Hnone | Hprog
  · rcases Hnone with ⟨Hprog_s_none, _⟩
    rw [helping_callThreadCont_none
      (prog := prog_s (Γ := Γ) (α := α) (β := β)
        (τ := τ) mn msk jobs ctx rs_s)
      (tid := stid)
      (tp := (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
          (⇓cris (crisCall fn args k_s)))
      (st := (yieldSrcState ths mtid st_ctx, rs))
      (fn := fn) (args := args)
      (k := k_s) Hprog_s_none]
    exact helping_gsim_thread_triggerUB_src
      (RR := fun ret_src ret_tgt :
        threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2)
      smj_top smj_top
      (interpThread
        (prog_t (Γ := Γ) (α := α) (β := β)
          (τ := τ) mn msk jobs ctx rs_t)
        stid
        ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
            (⇓cris
              (crisCall fn args k_t)))
        (yieldTgtState ths mtid st_ctx, rt))
  · rcases Hprog with Hrunhelp | Hrest
    · rcases Hrunhelp with Hrun | Hhelp
      · rcases Hrun with
          ⟨Hfn, Hprog_s_run, Hprog_t_run⟩
        subst fn
        let new_s :
            Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
          x <- (run_s (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn jobs) args ;;
          Tau (⇓cris (k_s x))
        let new_t :
            Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
          x <- (run_t (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn jobs) args ;;
          Tau (⇓cris (k_t x))
        have Hnew_rel :
            help_rel (Γ := Γ) (α := α) (β := β)
              (τ := τ) (mn := mn) (msk := msk) jobs
              new_s new_t none := by
          refine help_rel.help_rel_call
            (Γ := Γ) (α := α) (β := β) (τ := τ)
            (mn := mn) (msk := msk) (jobs := jobs)
            (ctx := ctx) (rs_s := rs_s) (rs_t := rs_t)
            (fn := Helping.run mn) (arg := args)
            (itr_s := new_s) (itr_t := new_t)
            (ktr_s := fun ret => Tau (k_s ret))
            (ktr_t := fun ret => Tau (k_t ret))
            ?_ WF ?_ ?_ Hrel_tau_next
          · left
            exact (dom_helping_on (Γ := Γ) (α := α)
              (β := β) (τ := τ) mn jobs
              (fname.funid (Helping.run mn))).mpr
              (Or.inl rfl)
          · simpa [new_s, Hprog_s_run, unwrapU,
              itreeS.bind_ret_l, Red.tau]
          · simpa [new_t, Hprog_t_run, unwrapU,
              itreeS.bind_ret_l, Red.tau]
        rw [helping_callThreadCont_some
          (prog := prog_s (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn msk jobs ctx rs_s)
          (tid := stid)
          (tp := (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
              (⇓cris
                (crisCall (Helping.run mn) args k_s)))
          (st := (yieldSrcState ths mtid st_ctx, rs))
          (fn := Helping.run mn) (args := args)
          (k := k_s)
          (bd := run_s (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn jobs) Hprog_s_run]
        rw [List.set_set]
        refine gsim_Call_tgt (fn := Helping.run mn)
          (args := args) (k := k_t) (Hi := by
          simp [List.getElem?_set_self
            Hstid_tgt_map_length]) ?_
        rw [helping_callThreadCont_some
          (prog := prog_t (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn msk jobs ctx rs_t)
          (tid := stid)
          (tp := (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
              (⇓cris
                (crisCall (Helping.run mn) args k_t)))
          (st := (yieldTgtState ths mtid st_ctx, rt))
          (fn := Helping.run mn) (args := args)
          (k := k_t)
          (bd := run_t (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn jobs) Hprog_t_run]
        rw [List.set_set]
        exact Hcontinue_none rt rs Hres new_s new_t
          Hnew_rel
          (reqmap_rel_id stid (itr_s, itr_tgt0)
            (new_s, new_t) none tl reqmap Htl Hreqmap)
      · rcases Hhelp with
          ⟨Hfn, Hprog_s_help, Hprog_t_help⟩
        subst fn
        let new_s :
            Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
          x <- (help_s (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn) args ;;
          Tau (⇓cris (k_s x))
        let new_t :
            Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
          x <- (help_t (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn jobs) args ;;
          Tau (⇓cris (k_t x))
        have Hnew_rel :
            help_rel (Γ := Γ) (α := α) (β := β)
              (τ := τ) (mn := mn) (msk := msk) jobs
              new_s new_t none := by
          refine help_rel.help_rel_call
            (Γ := Γ) (α := α) (β := β) (τ := τ)
            (mn := mn) (msk := msk) (jobs := jobs)
            (ctx := ctx) (rs_s := rs_s) (rs_t := rs_t)
            (fn := Helping.help mn) (arg := args)
            (itr_s := new_s) (itr_t := new_t)
            (ktr_s := fun ret => Tau (k_s ret))
            (ktr_t := fun ret => Tau (k_t ret))
            ?_ WF ?_ ?_ Hrel_tau_next
          · left
            exact (dom_helping_on (Γ := Γ) (α := α)
              (β := β) (τ := τ) mn jobs
              (fname.funid (Helping.help mn))).mpr
              (Or.inr rfl)
          · simpa [new_s, Hprog_s_help, unwrapU,
              itreeS.bind_ret_l, Red.tau]
          · simpa [new_t, Hprog_t_help, unwrapU,
              itreeS.bind_ret_l, Red.tau]
        rw [helping_callThreadCont_some
          (prog := prog_s (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn msk jobs ctx rs_s)
          (tid := stid)
          (tp := (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
              (⇓cris
                (crisCall (Helping.help mn) args k_s)))
          (st := (yieldSrcState ths mtid st_ctx, rs))
          (fn := Helping.help mn) (args := args)
          (k := k_s)
          (bd := help_s (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn) Hprog_s_help]
        rw [List.set_set]
        refine gsim_Call_tgt (fn := Helping.help mn)
          (args := args) (k := k_t) (Hi := by
          simp [List.getElem?_set_self
            Hstid_tgt_map_length]) ?_
        rw [helping_callThreadCont_some
          (prog := prog_t (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn msk jobs ctx rs_t)
          (tid := stid)
          (tp := (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
              (⇓cris
                (crisCall (Helping.help mn) args k_t)))
          (st := (yieldTgtState ths mtid st_ctx, rt))
          (fn := Helping.help mn) (args := args)
          (k := k_t)
          (bd := help_t (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn jobs) Hprog_t_help]
        rw [List.set_set]
        exact Hcontinue_none rt rs Hres new_s new_t
          Hnew_rel
          (reqmap_rel_id stid (itr_s, itr_tgt0)
            (new_s, new_t) none tl reqmap Htl Hreqmap)
    · rcases Hrest with Hschprog | Hctxprog
      · rcases Hschprog with
          ⟨Hschdom, Hprog_s_sch_ex, Hprog_t_eq⟩
        rcases Hprog_s_sch_ex with
          ⟨bd_sch, Hprog_s_sch⟩
        have Hprog_t_sch :
            prog_t (Γ := Γ) (α := α) (β := β)
              (τ := τ) mn msk jobs ctx rs_t fn =
              some (ModTr.trans_fnsem
                (SB.sandbox_body
                  (CFilter.filter_fnsem msk bd_sch))) := by
          rw [Hprog_t_eq, Hprog_s_sch]
        let bd_call :
            Any.t.{g+1} →
              lmodThread.{g+1} «Σ» :=
          ModTr.trans_fnsem
            (SB.sandbox_body
              (CFilter.filter_fnsem msk bd_sch))
        let new_s :
            Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
          x <- bd_call args ;;
          Tau (⇓cris (k_s x))
        let new_t :
            Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
          x <- bd_call args ;;
          Tau (⇓cris (k_t x))
        have Hnew_rel :
            help_rel (Γ := Γ) (α := α) (β := β)
              (τ := τ) (mn := mn) (msk := msk) jobs
              new_s new_t none := by
          refine help_rel.help_rel_call
            (Γ := Γ) (α := α) (β := β) (τ := τ)
            (mn := mn) (msk := msk) (jobs := jobs)
            (ctx := ctx) (rs_s := rs_s) (rs_t := rs_t)
            (fn := fn) (arg := args)
            (itr_s := new_s) (itr_t := new_t)
            (ktr_s := fun ret => Tau (k_s ret))
            (ktr_t := fun ret => Tau (k_t ret))
            ?_ WF ?_ ?_ Hrel_tau_next
          · exact Or.inr Hschdom
          · simpa [new_s, bd_call, Hprog_s_sch,
              unwrapU, itreeS.bind_ret_l, Red.tau]
          · simpa [new_t, bd_call, Hprog_t_sch,
              unwrapU, itreeS.bind_ret_l, Red.tau]
        rw [helping_callThreadCont_some
          (prog := prog_s (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn msk jobs ctx rs_s)
          (tid := stid)
          (tp := (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
              (⇓cris
                (crisCall fn args k_s)))
          (st := (yieldSrcState ths mtid st_ctx, rs))
          (fn := fn) (args := args)
          (k := k_s) (bd := bd_call)
          (by simpa [bd_call] using Hprog_s_sch)]
        rw [List.set_set]
        refine gsim_Call_tgt (fn := fn)
          (args := args) (k := k_t) (Hi := by
          simp [List.getElem?_set_self
            Hstid_tgt_map_length]) ?_
        rw [helping_callThreadCont_some
          (prog := prog_t (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn msk jobs ctx rs_t)
          (tid := stid)
          (tp := (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
              (⇓cris
                (crisCall fn args k_t)))
          (st := (yieldTgtState ths mtid st_ctx, rt))
          (fn := fn) (args := args)
          (k := k_t) (bd := bd_call)
          (by simpa [bd_call] using Hprog_t_sch)]
        rw [List.set_set]
        exact Hcontinue_none rt rs Hres new_s new_t
          Hnew_rel
          (reqmap_rel_id stid (itr_s, itr_tgt0)
            (new_s, new_t) none tl reqmap Htl Hreqmap)
      · rcases Hctxprog with
          ⟨_, Hprog_t_eq, Hctx_body⟩
        rcases Hctx_body with
          ⟨msk_body, bd_body, Hprog_s_body,
            Hmsk_body⟩
        have Hprog_t_body :
            prog_t (Γ := Γ) (α := α) (β := β)
              (τ := τ) mn msk jobs ctx rs_t fn =
              some (ModTr.trans_fnsem
                (SB.sandbox_body (msk_body, bd_body))) := by
          rw [Hprog_t_eq, Hprog_s_body]
        let bd_call :
            Any.t.{g+1} →
              lmodThread.{g+1} «Σ» :=
          ModTr.trans_fnsem
            (SB.sandbox_body (msk_body, bd_body))
        let new_s :
            Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
          x <- bd_call args ;;
          Tau (⇓cris (k_s x))
        let new_t :
            Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
          x <- bd_call args ;;
          Tau (⇓cris (k_t x))
        have Hnew_rel :
            help_rel (Γ := Γ) (α := α) (β := β)
              (τ := τ) (mn := mn) (msk := msk) jobs
              new_s new_t none := by
          rcases case_itrH (R := Any.t.{g+1})
              (bd_body args) with
            ⟨ret, Hret⟩ | ⟨itr_tau, Htau⟩ |
            Hrest_body
          · subst bd_call
            simpa [new_s, new_t, ModTr.trans_fnsem,
              SB.sandbox_body, Hret, SBRed.ret, Red.ret,
              itreeS.bind_ret_l, Red.tau] using
              Hrel_tau_next ret
          · refine help_rel.help_rel_eq
              (Γ := Γ) (α := α) (β := β) (τ := τ)
              (mn := mn) (msk := msk) (jobs := jobs)
              (msk' := msk_body)
              (itr_s := new_s) (itr_t := new_t)
              (ktr_s := fun ret => Tau (k_s ret))
              (ktr_t := fun ret => Tau (k_t ret))
              (itr := bd_body args) ?_ ?_
              Hmsk_body ?_ Hrel_tau_next
            · simp [new_s, bd_call, ModTr.trans_fnsem,
                SB.sandbox_body, Red.bind, Red.tau]
            · simp [new_t, bd_call, ModTr.trans_fnsem,
                SB.sandbox_body, Red.bind, Red.tau]
            · intro ret hret
              rw [Htau] at hret
              have ho := congrArg observe hret
              unfold Tau Ret at ho
              simp at ho
          · refine help_rel.help_rel_eq
              (Γ := Γ) (α := α) (β := β) (τ := τ)
              (mn := mn) (msk := msk) (jobs := jobs)
              (msk' := msk_body)
              (itr_s := new_s) (itr_t := new_t)
              (ktr_s := fun ret => Tau (k_s ret))
              (ktr_t := fun ret => Tau (k_t ret))
              (itr := bd_body args) ?_ ?_
              Hmsk_body ?_ Hrel_tau_next
            · simp [new_s, bd_call, ModTr.trans_fnsem,
                SB.sandbox_body, Red.bind, Red.tau]
            · simp [new_t, bd_call, ModTr.trans_fnsem,
                SB.sandbox_body, Red.bind, Red.tau]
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
                simp [Ret, itreeS.trigger, ITree.trigger,
                  itreeS.bind_trigger] at ho
                cases ho
        rw [helping_callThreadCont_some
          (prog := prog_s (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn msk jobs ctx rs_s)
          (tid := stid)
          (tp := (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
              (⇓cris
                (crisCall fn args k_s)))
          (st := (yieldSrcState ths mtid st_ctx, rs))
          (fn := fn) (args := args)
          (k := k_s) (bd := bd_call)
          (by simpa [bd_call] using Hprog_s_body)]
        rw [List.set_set]
        refine gsim_Call_tgt (fn := fn)
          (args := args) (k := k_t) (Hi := by
          simp [List.getElem?_set_self
            Hstid_tgt_map_length]) ?_
        rw [helping_callThreadCont_some
          (prog := prog_t (Γ := Γ) (α := α) (β := β)
            (τ := τ) mn msk jobs ctx rs_t)
          (tid := stid)
          (tp := (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
              (⇓cris
                (crisCall fn args k_t)))
          (st := (yieldTgtState ths mtid st_ctx, rt))
          (fn := fn) (args := args)
          (k := k_t) (bd := bd_call)
          (by simpa [bd_call] using Hprog_t_body)]
        rw [List.set_set]
        exact Hcontinue_none rt rs Hres new_s new_t
          Hnew_rel
          (reqmap_rel_id stid (itr_s, itr_tgt0)
            (new_s, new_t) none tl reqmap Htl Hreqmap)

end HelpingOnOff

end
end CRIS
