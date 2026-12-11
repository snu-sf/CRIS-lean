/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofInitial
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off coinduction continuations

Lean port of continuation proof blocks from
`library/helping/HelpingOnOffproof.v`.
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

/-!
The Coq proof repeatedly performs the same Paco step after one source/target
thread pair has been rewritten.  The lemmas below are the shared continuations
for the first coinductive phase:

* `helping_onoff_continue_tag_active` re-enters the invariant after a tagged
  helping state and a possibly changed request map;
* `helping_onoff_continue_none` re-enters the invariant for the current
  untagged thread without changing the scheduler pool;
* `helping_onoff_continue_none_ths` is the same untagged continuation when the
  scheduler pool has changed;
* the `_id` variants bundle the Coq `reqmap_rel_id` and `reqmap_rel_append`
  steps used by the ordinary untagged-thread cases.
-/

theorem helping_onoff_continue_tag_active
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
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
        v.isSome = true) (yieldSrcState ths mtid st_ctx)) :
    ∀ (rt rs : GRAUR «Σ») (reqmap' : GMap Nat help_state.{g}),
      HelpingResources.res_rel (hhelp := hhelp) reqmap' rt rs →
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldTgtState ths mtid st_ctx) →
    ∀ (new_s new_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (new_tag : HelpThreadTag.{g}),
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) jobs new_s new_t new_tag →
      reqmap_rel (tl.set stid ((new_s, new_t), new_tag)) reqmap' →
      (match new_tag with
      | some (Sum.inl (_, help_state.Pend _ _, _)) =>
          ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
            ths[mtid_i]? = some (stid, ro_i)
      | some (Sum.inl (_, help_state.InProgress, _)) =>
          ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
            ths[mtid_i]? = some (stid, ro_i)
      | _ => True) →
      ∀ (active_mtid active_stid : Nat),
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
        (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2) smj_top smj_top
        (interpThread
          (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
          active_stid
          ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set stid new_s)
          (yieldSrcState ths active_mtid st_ctx, rs))
        (interpThread
          (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
          active_stid
          ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»))).set stid new_t)
          (yieldTgtState ths active_mtid st_ctx, rt)) := by
  -- Coq continuation after updating the active tagged helping thread.
  intro rt rs reqmap' Hres Hst_tgt_base new_s new_t new_tag Hrel_new
    Hreqmap_new Hextra_new mtid_s1 stid_s1
  have Hst_src_active :
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldSrcState ths mtid_s1 st_ctx) := by
    rw [← yieldSrcState_insert_v_tid ths mtid mtid_s1 st_ctx Hst_src]
    exact map_Forall_insert_some_state (yieldSrcState ths mtid st_ctx)
      SchI.v_tid (Any.upcast (T := SchNat.{g}) (ULift.up mtid_s1)) Hst_src
  have Hst_tgt_active :
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldTgtState ths mtid_s1 st_ctx) := by
    rw [← yieldTgtState_insert_v_tid ths mtid mtid_s1 st_ctx Hst_tgt_base]
    exact map_Forall_insert_some_state (yieldTgtState ths mtid st_ctx)
      SchI.v_tid (Any.upcast (T := SchNat.{g}) (ULift.up mtid_s1))
      Hst_tgt_base
  apply Paco.gpaco7_step (gf_mon := gsim_mon)
  apply _gsim.gsim_progress (ps0 := smj_mid) (pt0 := smj_mid)
  · gbase
    apply HCIH
    refine ⟨rfl, rfl, HEq.rfl, rt, rs, smj_mid, smj_mid,
      tl.set stid ((new_s, new_t), new_tag), mtid_s1, stid_s1, ths,
      st_ctx, reqmap', rfl, rfl, ?_, ?_, Hreqmap_new, ?_,
      Hst_src_active, Hst_tgt_active, Hres⟩
    · rw [helpThreadPair_map_set_src]
    · rw [helpThreadPair_map_set_tgt]
    · intro i old_s old_t old_tag Hget
      by_cases Hi : i = stid
      · subst i
        rw [List.getElem?_set_self Hstid_cur_length] at Hget
        simp at Hget
        rcases Hget with ⟨hpair, htag⟩
        rcases hpair with ⟨rfl, rfl⟩
        cases htag
        exact ⟨Hrel_new, Hextra_new⟩
      · have Hget_old : tl[i]? = some ((old_s, old_t), old_tag) := by
          rw [List.getElem?_set_ne (by
            intro h
            exact Hi h.symm)] at Hget
          exact Hget
        exact Hlookup i old_s old_t old_tag Hget_old
  · exact smj_lt_mid_top
  · exact smj_lt_mid_top

theorem helping_onoff_continue_none
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (reqmap : GMap Nat help_state.{g})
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
        v.isSome = true) (yieldTgtState ths mtid st_ctx)) :
    ∀ (rt rs : GRAUR «Σ»),
      HelpingResources.res_rel (hhelp := hhelp) reqmap rt rs →
    ∀ (new_s new_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}),
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) jobs new_s new_t none →
      reqmap_rel (tl.set stid ((new_s, new_t), none)) reqmap →
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
        (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2) smj_top smj_top
        (interpThread
          (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
          stid
          ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set stid new_s)
          (yieldSrcState ths mtid st_ctx, rs))
        (interpThread
          (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
          stid
          ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»))).set stid new_t)
          (yieldTgtState ths mtid st_ctx, rt)) := by
  -- Coq continuation for an untagged current thread.
  intro rt rs Hres new_s new_t Hrel_new Hreqmap_new
  apply Paco.gpaco7_step (gf_mon := gsim_mon)
  apply _gsim.gsim_progress (ps0 := smj_mid) (pt0 := smj_mid)
  · gbase
    apply HCIH
    refine ⟨rfl, rfl, HEq.rfl, rt, rs, smj_mid, smj_mid,
      tl.set stid ((new_s, new_t), none), mtid, stid, ths, st_ctx, reqmap,
      rfl, rfl, ?_, ?_, ?_, ?_, Hst_src, Hst_tgt, Hres⟩
    · rw [helpThreadPair_map_set_src]
    · rw [helpThreadPair_map_set_tgt]
    · exact Hreqmap_new
    · intro i old_s old_t old_tag Hget
      by_cases Hi : i = stid
      · subst i
        rw [List.getElem?_set_self Hstid_cur_length] at Hget
        simp at Hget
        rcases Hget with ⟨hpair, htag⟩
        rcases hpair with ⟨rfl, rfl⟩
        cases htag
        exact ⟨Hrel_new, trivial⟩
      · have Hget_old : tl[i]? = some ((old_s, old_t), old_tag) := by
          rw [List.getElem?_set_ne (by
            intro h
            exact Hi h.symm)] at Hget
          exact Hget
        exact Hlookup i old_s old_t old_tag Hget_old
  · exact smj_lt_mid_top
  · exact smj_lt_mid_top

theorem helping_onoff_continue_none_ths
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat)
    (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (reqmap : GMap Nat help_state.{g})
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
          match old_tag with
          | some (Sum.inl (_, help_state.Pend _ _, _)) =>
              ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
                ths[mtid_i]? = some (i, ro_i)
          | some (Sum.inl (_, help_state.InProgress, _)) =>
              ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
                ths[mtid_i]? = some (i, ro_i)
          | _ => True) :
    ∀ (rt rs : GRAUR «Σ»),
      HelpingResources.res_rel (hhelp := hhelp) reqmap rt rs →
    ∀ (ths' : thpool.{g}),
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldSrcState ths' mtid st_ctx) →
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldTgtState ths' mtid st_ctx) →
    ∀ (new_s new_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}),
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) jobs new_s new_t none →
      reqmap_rel (tl.set stid ((new_s, new_t), none)) reqmap →
      (∀ (i : Nat) (old_s old_t :
            Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
          (old_tag : HelpThreadTag.{g}),
        i ≠ stid →
        tl[i]? = some ((old_s, old_t), old_tag) →
        match old_tag with
        | some (Sum.inl (_, help_state.Pend _ _, _)) =>
            ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
              ths'[mtid_i]? = some (i, ro_i)
        | some (Sum.inl (_, help_state.InProgress, _)) =>
            ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
              ths'[mtid_i]? = some (i, ro_i)
        | _ => True) →
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
        (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2) smj_top smj_top
        (interpThread
          (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
          stid
          ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set stid new_s)
          (yieldSrcState ths' mtid st_ctx, rs))
        (interpThread
          (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
          stid
          ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»))).set stid new_t)
          (yieldTgtState ths' mtid st_ctx, rt)) := by
  -- Coq continuation for an untagged thread after changing the scheduler pool.
  intro rt rs Hres ths' Hst_src' Hst_tgt' new_s new_t Hrel_new
    Hreqmap_new Hextra_new
  apply Paco.gpaco7_step (gf_mon := gsim_mon)
  apply _gsim.gsim_progress (ps0 := smj_mid) (pt0 := smj_mid)
  · gbase
    apply HCIH
    refine ⟨rfl, rfl, HEq.rfl, rt, rs, smj_mid, smj_mid,
      tl.set stid ((new_s, new_t), none), mtid, stid, ths', st_ctx, reqmap,
      rfl, rfl, ?_, ?_, ?_, ?_, Hst_src', Hst_tgt', Hres⟩
    · rw [helpThreadPair_map_set_src]
    · rw [helpThreadPair_map_set_tgt]
    · exact Hreqmap_new
    · intro i old_s old_t old_tag Hget
      by_cases Hi : i = stid
      · subst i
        rw [List.getElem?_set_self Hstid_cur_length] at Hget
        simp at Hget
        rcases Hget with ⟨hpair, htag⟩
        rcases hpair with ⟨rfl, rfl⟩
        cases htag
        exact ⟨Hrel_new, trivial⟩
      · have Hget_old : tl[i]? = some ((old_s, old_t), old_tag) := by
          rw [List.getElem?_set_ne (by
            intro h
            exact Hi h.symm)] at Hget
          exact Hget
        have Hold := Hlookup i old_s old_t old_tag Hget_old
        exact ⟨Hold.1, Hextra_new i old_s old_t old_tag Hi Hget_old⟩
  · exact smj_lt_mid_top
  · exact smj_lt_mid_top

theorem helping_onoff_continue_none_id
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (reqmap : GMap Nat help_state.{g})
    (cur_s cur_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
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
    (Htl : tl[stid]? = some ((cur_s, cur_t), none))
    (Hreqmap : reqmap_rel tl reqmap) :
    ∀ (rt rs : GRAUR «Σ»),
      HelpingResources.res_rel (hhelp := hhelp) reqmap rt rs →
    ∀ (new_s new_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}),
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) jobs new_s new_t none →
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
        (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2) smj_top smj_top
        (interpThread
          (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
          stid
          ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set stid new_s)
          (yieldSrcState ths mtid st_ctx, rs))
        (interpThread
          (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
          stid
          ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»))).set stid new_t)
          (yieldTgtState ths mtid st_ctx, rt)) := by
  -- Coq untagged continuation where the request-map invariant is unchanged.
  intro rt rs Hres new_s new_t Hrel_new
  exact helping_onoff_continue_none
    (Γ := Γ) (α := α) (β := β) (τ := τ)
    (mn := mn) (msk := msk) (jobs := jobs)
    (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx reqmap HCIH
    Hstid_cur_length Hlookup Hst_src Hst_tgt rt rs Hres new_s new_t Hrel_new
    (reqmap_rel_id stid (cur_s, cur_t) (new_s, new_t) none tl reqmap Htl Hreqmap)

theorem helping_onoff_continue_none_active_id
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (reqmap : GMap Nat help_state.{g})
    (cur_s cur_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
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
    (Htl : tl[stid]? = some ((cur_s, cur_t), none))
    (Hreqmap : reqmap_rel tl reqmap) :
    ∀ (active : Nat) (rt rs : GRAUR «Σ»),
      HelpingResources.res_rel (hhelp := hhelp) reqmap rt rs →
    ∀ (new_s new_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}),
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) jobs new_s new_t none →
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
        (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2) smj_top smj_top
        (interpThread
          (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
          active
          ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set stid new_s)
          (yieldSrcState ths mtid st_ctx, rs))
        (interpThread
          (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
          active
          ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»))).set stid new_t)
          (yieldTgtState ths mtid st_ctx, rt)) := by
  -- Coq untagged continuation when the scheduler chooses another active thread.
  intro active rt rs Hres new_s new_t Hrel_new
  exact helping_onoff_continue_tag_active
    (Γ := Γ) (α := α) (β := β) (τ := τ)
    (mn := mn) (msk := msk) (jobs := jobs)
    (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx HCIH Hstid_cur_length
    Hlookup Hst_src rt rs reqmap Hres Hst_tgt new_s new_t none Hrel_new
    (reqmap_rel_id stid (cur_s, cur_t) (new_s, new_t) none tl reqmap Htl Hreqmap)
    trivial mtid active

theorem helping_onoff_continue_spawn_id
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (reqmap : GMap Nat help_state.{g})
    (cur_s cur_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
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
    (Htl : tl[stid]? = some ((cur_s, cur_t), none))
    (Hreqmap : reqmap_rel tl reqmap) :
    ∀ (rt rs : GRAUR «Σ»),
      HelpingResources.res_rel (hhelp := hhelp) reqmap rt rs →
    ∀ (new_s new_t child_s child_t :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}),
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) jobs new_s new_t none →
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) jobs child_s child_t none →
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
        (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2) smj_top smj_top
        (interpThread
          (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
          stid
          (((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set stid new_s) ++ [child_s])
          (yieldSrcState ths mtid st_ctx, rs))
        (interpThread
          (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
          stid
          (((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»))).set stid new_t) ++ [child_t])
          (yieldTgtState ths mtid st_ctx, rt)) := by
  -- Coq spawn continuation: update the current thread and append a child.
  intro rt rs Hres new_s new_t child_s child_t Hrel_new Hrel_child
  apply Paco.gpaco7_step (gf_mon := gsim_mon)
  apply _gsim.gsim_progress (ps0 := smj_mid) (pt0 := smj_mid)
  · gbase
    apply HCIH
    let tl_set : List (HelpThreadPair.{g} («Σ» := «Σ»)) :=
      tl.set stid ((new_s, new_t), none)
    refine ⟨rfl, rfl, HEq.rfl, rt, rs, smj_mid, smj_mid,
      tl_set ++ [((child_s, child_t), none)], mtid, stid, ths, st_ctx, reqmap,
      rfl, rfl, ?_, ?_, ?_, ?_, Hst_src, Hst_tgt, Hres⟩
    · simp [tl_set, List.map_append]
    · simp [tl_set, List.map_append]
    · exact reqmap_rel_append tl_set reqmap (child_s, child_t)
        (reqmap_rel_id stid (cur_s, cur_t) (new_s, new_t) none tl reqmap
          Htl Hreqmap)
    · intro i old_s old_t old_tag Hget
      rcases (Iris.Std.List.lookup_app_Some.mp Hget) with Hget_set | Hget_new
      · by_cases Hi : i = stid
        · subst i
          rw [List.getElem?_set_self Hstid_cur_length] at Hget_set
          simp at Hget_set
          rcases Hget_set with ⟨hpair, htag⟩
          rcases hpair with ⟨rfl, rfl⟩
          cases htag
          exact ⟨Hrel_new, trivial⟩
        · have Hget_old : tl[i]? = some ((old_s, old_t), old_tag) := by
            dsimp [tl_set] at Hget_set
            rw [List.getElem?_set_ne (by
              intro h
              exact Hi h.symm)] at Hget_set
            exact Hget_set
          exact Hlookup i old_s old_t old_tag Hget_old
      · rcases Hget_new with ⟨_, Hget_single⟩
        cases Hidx : i - (tl_set.length) with
        | zero =>
            rw [Hidx] at Hget_single
            simp at Hget_single
            rcases Hget_single with ⟨hpair, htag⟩
            rcases hpair with ⟨rfl, rfl⟩
            cases htag
            exact ⟨Hrel_child, trivial⟩
        | succ j =>
            rw [Hidx] at Hget_single
            simp at Hget_single
  · exact smj_lt_mid_top
  · exact smj_lt_mid_top

theorem helping_onoff_continue_spawn_ths_id
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (reqmap : GMap Nat help_state.{g})
    (cur_s cur_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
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
          match old_tag with
          | some (Sum.inl (_, help_state.Pend _ _, _)) =>
              ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
                ths[mtid_i]? = some (i, ro_i)
          | some (Sum.inl (_, help_state.InProgress, _)) =>
              ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
                ths[mtid_i]? = some (i, ro_i)
          | _ => True)
    (Htl : tl[stid]? = some ((cur_s, cur_t), none))
    (Hreqmap : reqmap_rel tl reqmap) :
    ∀ (rt rs : GRAUR «Σ»),
      HelpingResources.res_rel (hhelp := hhelp) reqmap rt rs →
    ∀ (ths' : thpool.{g}),
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldSrcState ths' mtid st_ctx) →
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldTgtState ths' mtid st_ctx) →
    ∀ (new_s new_t child_s child_t :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}),
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) jobs new_s new_t none →
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) jobs child_s child_t none →
      (∀ (i : Nat) (old_s old_t :
            Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
          (old_tag : HelpThreadTag.{g}),
        i ≠ stid →
        tl[i]? = some ((old_s, old_t), old_tag) →
        match old_tag with
        | some (Sum.inl (_, help_state.Pend _ _, _)) =>
            ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
              ths'[mtid_i]? = some (i, ro_i)
        | some (Sum.inl (_, help_state.InProgress, _)) =>
            ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
              ths'[mtid_i]? = some (i, ro_i)
        | _ => True) →
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
        (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2) smj_top smj_top
        (interpThread
          (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
          stid
          (((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set stid new_s) ++ [child_s])
          (yieldSrcState ths' mtid st_ctx, rs))
        (interpThread
          (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
          stid
          (((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»))).set stid new_t) ++ [child_t])
          (yieldTgtState ths' mtid st_ctx, rt)) := by
  -- Coq scheduler-spawn continuation: update the pool and append a child.
  intro rt rs Hres ths' Hst_src' Hst_tgt' new_s new_t child_s child_t
    Hrel_new Hrel_child Hextra_new
  apply Paco.gpaco7_step (gf_mon := gsim_mon)
  apply _gsim.gsim_progress (ps0 := smj_mid) (pt0 := smj_mid)
  · gbase
    apply HCIH
    let tl_set : List (HelpThreadPair.{g} («Σ» := «Σ»)) :=
      tl.set stid ((new_s, new_t), none)
    refine ⟨rfl, rfl, HEq.rfl, rt, rs, smj_mid, smj_mid,
      tl_set ++ [((child_s, child_t), none)], mtid, stid, ths', st_ctx, reqmap,
      rfl, rfl, ?_, ?_, ?_, ?_, Hst_src', Hst_tgt', Hres⟩
    · simp [tl_set, List.map_append]
    · simp [tl_set, List.map_append]
    · exact reqmap_rel_append tl_set reqmap (child_s, child_t)
        (reqmap_rel_id stid (cur_s, cur_t) (new_s, new_t) none tl reqmap
          Htl Hreqmap)
    · intro i old_s old_t old_tag Hget
      rcases (Iris.Std.List.lookup_app_Some.mp Hget) with Hget_set | Hget_new
      · by_cases Hi : i = stid
        · subst i
          rw [List.getElem?_set_self Hstid_cur_length] at Hget_set
          simp at Hget_set
          rcases Hget_set with ⟨hpair, htag⟩
          rcases hpair with ⟨rfl, rfl⟩
          cases htag
          exact ⟨Hrel_new, trivial⟩
        · have Hget_old : tl[i]? = some ((old_s, old_t), old_tag) := by
            dsimp [tl_set] at Hget_set
            rw [List.getElem?_set_ne (by
              intro h
              exact Hi h.symm)] at Hget_set
            exact Hget_set
          have Hold := Hlookup i old_s old_t old_tag Hget_old
          exact ⟨Hold.1, Hextra_new i old_s old_t old_tag Hi Hget_old⟩
      · rcases Hget_new with ⟨_, Hget_single⟩
        cases Hidx : i - (tl_set.length) with
        | zero =>
            rw [Hidx] at Hget_single
            simp at Hget_single
            rcases Hget_single with ⟨hpair, htag⟩
            rcases hpair with ⟨rfl, rfl⟩
            cases htag
            exact ⟨Hrel_child, trivial⟩
        | succ j =>
            rw [Hidx] at Hget_single
            simp at Hget_single
  · exact smj_lt_mid_top
  · exact smj_lt_mid_top

theorem helping_onoff_continue_none_state_id
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat) (ths : thpool.{g})
    (reqmap : GMap Nat help_state.{g})
    (cur_s cur_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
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
          match old_tag with
          | some (Sum.inl (_, help_state.Pend _ _, _)) =>
              ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
                ths[mtid_i]? = some (i, ro_i)
          | some (Sum.inl (_, help_state.InProgress, _)) =>
              ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
                ths[mtid_i]? = some (i, ro_i)
          | _ => True)
    (Htl : tl[stid]? = some ((cur_s, cur_t), none))
    (Hreqmap : reqmap_rel tl reqmap) :
    ∀ (rt rs : GRAUR «Σ»),
      HelpingResources.res_rel (hhelp := hhelp) reqmap rt rs →
    ∀ (st_ctx' : GMap key (Option Any.t.{g+1})),
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldSrcState ths mtid st_ctx') →
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldTgtState ths mtid st_ctx') →
    ∀ (new_s new_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}),
      help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) jobs new_s new_t none →
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
        (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2) smj_top smj_top
        (interpThread
          (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
          stid
          ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set stid new_s)
          (yieldSrcState ths mtid st_ctx', rs))
        (interpThread
          (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
          stid
          ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»))).set stid new_t)
          (yieldTgtState ths mtid st_ctx', rt)) := by
  -- Coq state-update continuation for the untagged branch.
  intro rt rs Hres st_ctx' Hst_src' Hst_tgt' new_s new_t Hrel_new
  apply Paco.gpaco7_step (gf_mon := gsim_mon)
  apply _gsim.gsim_progress (ps0 := smj_mid) (pt0 := smj_mid)
  · gbase
    apply HCIH
    refine ⟨rfl, rfl, HEq.rfl, rt, rs, smj_mid, smj_mid,
      tl.set stid ((new_s, new_t), none), mtid, stid, ths, st_ctx', reqmap,
      rfl, rfl, ?_, ?_, ?_, ?_, Hst_src', Hst_tgt', Hres⟩
    · rw [helpThreadPair_map_set_src]
    · rw [helpThreadPair_map_set_tgt]
    · exact reqmap_rel_id stid (cur_s, cur_t) (new_s, new_t) none tl reqmap
        Htl Hreqmap
    · intro i old_s old_t old_tag Hget
      by_cases Hi : i = stid
      · subst i
        rw [List.getElem?_set_self Hstid_cur_length] at Hget
        simp at Hget
        rcases Hget with ⟨hpair, htag⟩
        rcases hpair with ⟨rfl, rfl⟩
        cases htag
        exact ⟨Hrel_new, trivial⟩
      · have Hget_old : tl[i]? = some ((old_s, old_t), old_tag) := by
          rw [List.getElem?_set_ne (by
            intro h
            exact Hi h.symm)] at Hget
          exact Hget
        exact Hlookup i old_s old_t old_tag Hget_old
  · exact smj_lt_mid_top
  · exact smj_lt_mid_top

end HelpingOnOff

end
end CRIS
