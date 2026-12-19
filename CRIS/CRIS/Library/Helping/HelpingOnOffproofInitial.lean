/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffBase
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off proof layer

Initial simulation branches from `library/helping/HelpingOnOffproof.v`.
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
Helpers for the top-level coinduction in `helping_onoff_correct`.

The Coq proof sets up one Paco coinduction over a thread-list invariant.  These
lemmas isolate the first two structural pieces of that coinduction so the final
theorem can refer to the Coq outline by name:

* `helping_onoff_case_no_current` corresponds to the branch where the scheduler
  points past the source thread pool.
* `helping_onoff_initial_rel` corresponds to the initial singleton thread-list
  witness supplied to the Paco `gcofix` after the entry function is compiled.
-/

theorem helping_onoff_case_no_current
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (ps pt : smj) (res_t res_s : GRAUR «Σ») (stid mtid : Nat)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (reqmap : GMap Nat help_state.{g})
    (Htid :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? = none) :
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR ps pt
      (interpThread
        (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
        stid
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»)))
        (yieldSrcState ths mtid st_ctx, res_s))
      (interpThread
        (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
        stid
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»)))
        (yieldTgtState ths mtid st_ctx, res_t)) := by
  -- Coq branch: `destruct ((fst ∘ fst <$> tl) !! stid)` / none case.
  rw [helping_interpThread_none
    (prog := prog_s (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn msk jobs ctx rs_s)
    (tid := stid)
    (tp := tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
      (x.1.1 : lmodThread.{g+1} «Σ»)))
    (st := (yieldSrcState ths mtid st_ctx, res_s)) Htid]
  apply Paco.gpaco7_step (gf_mon := gsim_mon)
  apply _gsim.gsim_tauL (ps0 := ps)
  unfold triggerUB unwrapU impossibleU
  apply _gsim.gsim_takeL (ps0 := smj_top)
  intro x
  cases x.down.down

theorem helping_onoff_initial_rel
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (ctx : Mod.t.{g+1} «Σ») (rt rs : GRAUR «Σ»)
    (mskctx : emask.{g+1} «Σ») (bd : fbody.{g+1} «Σ»)
    (WF : Mod.wf
      (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (WFS : Mod.wf
      (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (Hctx : PartialMap.get? (Mod.fnsems ctx) fname.entry = some (some (mskctx, bd)))
    (Hres : HelpingResources.res_rel (hhelp := hhelp)
      (∅ : GMap Nat help_state.{g}) rt rs) :
    helpingOnOffRel (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs) RR ctx rt rs
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_bot smj_bot
      (interpThread
        (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs)
        0
        [ModTr.trans_fnsem (SB.sandbox_body (mskctx, bd))
          (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ()))]
        (LMod.initial_st
          (Mod.to_lmod
            (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx)
            rs)))
      (interpThread
        (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rt)
        0
        [ModTr.trans_fnsem (SB.sandbox_body (mskctx, bd))
          (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ()))]
        (LMod.initial_st
          (Mod.to_lmod
            (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx)
            rt))) := by
  -- Coq branch: initial singleton `tl`, scheduler state, and empty request map.
  let unitArg : Any.t.{g+1} :=
    Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ())
  let entryFn : Any.t.{g+1} → lmodThread.{g+1} «Σ» :=
    ModTr.trans_fnsem (SB.sandbox_body (mskctx, bd))
  let entryThread : lmodThread.{g+1} «Σ» := entryFn unitArg
  refine ⟨rfl, rfl, HEq.rfl, rt, rs, smj_bot, smj_bot,
    [((entryThread, entryThread), none)], 0, 0, ([(0, none)] : thpool.{g}),
    Mod.initial_st ctx, (∅ : GMap Nat help_state.{g}), rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, Hres⟩
  · unfold LMod.initial_st Mod.to_lmod
    rw [mod_src_initial_st_eq_yieldSrcState (ctx := ctx)]
    rfl
  · unfold LMod.initial_st Mod.to_lmod
    rw [mod_tgt_initial_st_eq_yieldTgtState (ctx := ctx)]
    rfl
  · unfold reqmap_rel requests
    refine ⟨by simp, ?_, ?_, ?_⟩
    · refine ⟨fun _ => none, ?_, ?_, ?_⟩
      · intro x y h
        rcases h with ⟨z, hz, _⟩
        cases hz
      · intro stid
        constructor
        · intro h
          rcases h with ⟨stid2, hstid2⟩
          cases hstid2
        · intro h
          rcases h with ⟨arg, harg⟩
          cases stid <;> simp [helper_at, role_helper] at harg
      · intro stid stid2 reqid arg hfst _
        cases hfst
    · intro stid rid st no hlookup
      cases stid <;> simp [owner_at, role_owner] at hlookup
    · intro rid N arg hlookup
      rw [Iris.Std.lookup_empty] at hlookup
      cases hlookup
  · intro i itr_s itr_t no htl
    cases i with
    | zero =>
        simp at htl
        rcases htl with ⟨⟨hitr_s, hitr_t⟩, hno⟩
        cases hitr_s
        cases hitr_t
        cases hno
        constructor
        · unfold entryThread entryFn unitArg ModTr.trans_fnsem SB.sandbox_body
          simp only
          let body : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
            bd (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ()))
          rcases case_itrH (R := Any.t.{g+1}) body with
              ⟨ret, Hbody⟩ | ⟨body', Hbody⟩ | Hrest
          · dsimp [body] at Hbody
            rw [Hbody]
            simp [SBRed.ret, Red.ret]
            exact help_rel.help_rel_ret (Γ := Γ) (α := α) (β := β)
              (τ := τ) (mn := mn) (msk := msk) (jobs := jobs) ret
          · apply help_rel.help_rel_eq
              (Γ := Γ) (α := α) (β := β) (τ := τ)
              (mn := mn) (msk := msk) (jobs := jobs)
              (msk' := mskctx)
              (ktr_s := fun x => Ret x) (ktr_t := fun x => Ret x)
              (itr := bd
                (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ())))
            · rw [itreeS.bind_ret_r]
            · rw [itreeS.bind_ret_r]
            · exact ctx_entry_msk_ctx (Γ := Γ) (α := α) (β := β)
                (τ := τ) (mn := mn) (msk := msk) (jobs := jobs)
                ctx mskctx bd WF Hctx
            · intro ret hret
              dsimp [body] at Hbody
              have h : Tau body' = Ret (E := crisE.{g+1} «Σ») ret :=
                Hbody.symm.trans hret
              have ho := congrArg observe h
              unfold Tau Ret at ho
              simp at ho
            · intro ret
              simp [Red.ret]
              exact help_rel.help_rel_ret (Γ := Γ) (α := α) (β := β)
                (τ := τ) (mn := mn) (msk := msk) (jobs := jobs) ret
          · apply help_rel.help_rel_eq
              (Γ := Γ) (α := α) (β := β) (τ := τ)
              (mn := mn) (msk := msk) (jobs := jobs)
              (msk' := mskctx)
              (ktr_s := fun x => Ret x) (ktr_t := fun x => Ret x)
              (itr := bd
                (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ())))
            · rw [itreeS.bind_ret_r]
            · rw [itreeS.bind_ret_r]
            · exact ctx_entry_msk_ctx (Γ := Γ) (α := α) (β := β)
                (τ := τ) (mn := mn) (msk := msk) (jobs := jobs)
                ctx mskctx bd WF Hctx
            · intro ret hret
              dsimp [body] at Hrest
              rw [hret] at Hrest
              rcases Hrest with
                ⟨P, body', Hshape⟩ | ⟨radd, ktr, Hshape⟩ |
                ⟨P, body', Hshape⟩ | ⟨V, c, ktr, Hshape⟩ |
                ⟨V, s, ktr, Hshape⟩ | ⟨V, e, ktr, Hshape⟩
              all_goals
                have ho := congrArg observe Hshape
                simp [Ret, itreeS.trigger, ITree.trigger] at ho
                cases ho
            · intro ret
              simp [Red.ret]
              exact help_rel.help_rel_ret (Γ := Γ) (α := α)
                (β := β) (τ := τ) (mn := mn) (msk := msk)
                (jobs := jobs) ret
        · trivial
    | succ i =>
        simp at htl
  · have Hinit :=
      Mod.nodup_init
        (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx)
        WFS.wf_scopes
    rw [mod_src_initial_st_eq_yieldSrcState (ctx := ctx)] at Hinit
    simpa using Hinit
  · have Hinit :=
      Mod.nodup_init
        (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx)
        WF.wf_scopes
    rw [mod_tgt_initial_st_eq_yieldTgtState (ctx := ctx)] at Hinit
    simpa using Hinit

end HelpingOnOff

end
end CRIS
