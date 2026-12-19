/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.Common.ConcRA
public import CRIS.Common.StatePredicate
public import CRIS.Modules.Mod
public import CRIS.Simulations.MSim.MSimCommon
public import CRIS.Simulations.MSim.ISim
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Extending the ambient context of Iris simulations

Lean port of `theories/simulations/msim/ISimExtendCtx.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Paco
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[rocq_alias sandbox_fnsemmap_add_l]
private theorem sandbox_fnsemmap_add_l.{g} {«Σ» : GRA.{g+1}} (K C : Mod.t.{g} «Σ»)
    (WF : Mod.wf (K ★ C)) :
    sandbox_fnsemmap (Mod.fnsems K) ⊆ sandbox_fnsemmap (Mod.fnsems (K ★ C)) := by
  intro fn f LOOK
  rw [sandbox_fnsemmap_lookup] at LOOK ⊢
  cases H : PartialMap.get? (Mod.fnsems K) fn with
  | none => simp [H] at LOOK
  | some v =>
    rw [lookup_fnsems_l K C fn v WF H, ← H]
    exact LOOK

section ISIM_EXTEND_CTX

universe g

variable {Γ : HRA.{g+1}}
variable {«Σ» : GRA.{g+1}}
variable [α : GAT.t.{g+1}] [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{g+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG Γ «Σ» α β τ]

variable [STATE : stateGS «Σ»]

@[rocq_alias ISim_sim_fun_extend_ctx]
theorem ISim_sim_fun_extend_ctx
    (ctx : contextuality) (Ks Kt Cs Ct : Mod.t.{g} «Σ»)
    (Ist : iProp «Σ») (fn : fname) :
    ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open Ks Kt Ist fn ⊢
    ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      ctx (Ks ★ Cs) (Kt ★ Ct) Ist fn := by
  unfold ISim.sim_fun
  iintro SIM %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT
  have WFKS := (Mod.add_wf_inv Ks Cs WFS).1
  have WFKT := (Mod.add_wf_inv Kt Ct WFT).1
  ispecialize SIM $$ [#]
  · ipure_intro
    exact WFKS
  ispecialize SIM $$ [#]
  · ipure_intro
    exact WFKT
  ispecialize SIM $$ %fl_src [#]
  · ipure_intro
    apply (ISim.fnsem_ext_open _ _).mpr
    intro k v LOOK
    exact ISim.fnsem_ext_subseteq _ _ _ EXTS k v (sandbox_fnsemmap_add_l Ks Cs WFS k v LOOK)
  iapply SIM $$ %fl_tgt [#]
  ipure_intro
  apply (ISim.fnsem_ext_open _ _).mpr
  intro k v LOOK
  exact ISim.fnsem_ext_subseteq _ _ _ EXTT k v (sandbox_fnsemmap_add_l Kt Ct WFT k v LOOK)

@[rocq_alias ISim_sim_funs_extend_ctx]
theorem ISim_sim_funs_extend_ctx
    (ctx : contextuality) (Ks Kt Cs Ct : Mod.t.{g} «Σ»)
    (Ist : iProp «Σ») (Ms Mt : Mod.t.{g} «Σ») :
    ISim.sim_funs (Γ := Γ) (α := α) (β := β)
      contextuality.open Ks Kt Ist Ms Mt ⊢
    ISim.sim_funs (Γ := Γ) (α := α) (β := β)
      ctx (Ks ★ Cs) (Kt ★ Ct) Ist Ms Mt := by
  unfold ISim.sim_funs
  iintro SIM %WF
  ispecialize SIM $$ [#]
  · ipure_intro
    exact WF
  icases SIM with ⟨%PURE, SIM⟩
  isplitl []
  · ipure_intro
    exact PURE
  iintro %fn %IN
  iapply (ISim_sim_fun_extend_ctx (Γ := Γ) (α := α) (β := β) ctx Ks Kt Cs Ct Ist fn)
  iapply SIM $$ %fn [#]
  ipure_intro
  exact IN

end ISIM_EXTEND_CTX

end CRIS
