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
public import CRIS.Simulations.MSim.ISimExtendCtx
public import CRIS.Simulations.MSim.ISimHorComp
public import CRIS.Simulations.MSim.ISimFrame
public import CRIS.Simulations.MSim.ISimRefl
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Iris-level module simulation facts

Lean port of `theories/simulations/msim/ISimFacts.v`.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Std

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section ISIM_MODULE_REFL_COMPOSITION

universe g

variable {Γ : HRA.{g+1}}
variable {«Σ» : GRA.{g+1}}
variable [α : GAT.t.{g+1}] [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{g+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG Γ «Σ» α β τ]

@[rocq_alias ISim_sim_funs_reflL]
theorem ISim_sim_funs_reflL
    (ctx : contextuality) (A B C : Mod.t.{g} «Σ»)
    (Ist : stateGS «Σ» → iProp «Σ») :
    ⊢@{iProp «Σ»} ISim.sim_funs (Γ := Γ) (α := α) (β := β)
      ctx (C ★ A) (C ★ B)
      (fun STATE => iprop(IstEq C STATE ∗ Ist STATE)) C C := by
  iapply (ISim_sim_funs_ist_acc (Γ := Γ) (α := α) (β := β)
    ctx (C ★ A) (C ★ B) (IstEq C)
    (fun STATE => iprop(IstEq C STATE ∗ Ist STATE)) C C)
  · iintro !# %STATE H
    icases H with ⟨EQ, IST⟩
    isplitl [EQ]
    · iexact EQ
    · iintro EQ
      isplitl [EQ]
      · iexact EQ
      · iexact IST
  · iapply (ISim_sim_funs_extend_ctx (Γ := Γ) (α := α) (β := β)
      ctx C C A B (IstEq C) C C (fun _ IN => IN))
    iapply (ISim_sim_funs_refl (Γ := Γ) (α := α) (β := β)
      contextuality.open C)

@[rocq_alias ISim_sim_funs_reflR]
theorem ISim_sim_funs_reflR
    (ctx : contextuality) (A B C : Mod.t.{g} «Σ»)
    (Ist : stateGS «Σ» → iProp «Σ») :
    ⊢@{iProp «Σ»} ISim.sim_funs (Γ := Γ) (α := α) (β := β)
      ctx (A ★ C) (B ★ C)
      (fun STATE => iprop(Ist STATE ∗ IstEq C STATE)) C C := by
  rw [Mod.add_comm A C, Mod.add_comm B C]
  iapply (ISim_sim_funs_ist_acc (Γ := Γ) (α := α) (β := β)
    ctx (C ★ A) (C ★ B) (IstEq C)
    (fun STATE => iprop(Ist STATE ∗ IstEq C STATE)) C C)
  · iintro !# %STATE H
    icases H with ⟨IST, EQ⟩
    isplitl [EQ]
    · iexact EQ
    · iintro EQ
      isplitl [IST]
      · iexact IST
      · iexact EQ
  · iapply (ISim_sim_funs_extend_ctx (Γ := Γ) (α := α) (β := β)
      ctx C C A B (IstEq C) C C (fun _ IN => IN))
    iapply (ISim_sim_funs_refl (Γ := Γ) (α := α) (β := β)
      contextuality.open C)

@[rocq_alias ISim_reflL]
theorem ISim_reflL
    (ctx : contextuality) (A B C : Mod.t.{g} «Σ»)
    (Ist : stateGS «Σ» → iProp «Σ») :
    ⊢@{iProp «Σ»} iprop(
      ISim.init_ist A B Ist -∗
      ISim.sim_funs (Γ := Γ) (α := α) (β := β)
        ctx (C ★ A) (C ★ B)
        (fun STATE => iprop(IstEq C STATE ∗ Ist STATE)) A B -∗
      ISim.t (Γ := Γ) (α := α) (β := β)
        ctx (C ★ A) (C ★ B)
        (fun STATE => iprop(IstEq C STATE ∗ Ist STATE))) := by
  iintro INIT SIM
  iunfold ISim.t
  isplitl [INIT]
  · iapply add_init_ist
    isplitl []
    · iapply ISim_init_ist_refl
    · iexact INIT
  · iapply add_sim_funs
    isplitl []
    · iapply ISim_sim_funs_reflL
    · iexact SIM

@[rocq_alias ISim_reflR]
theorem ISim_reflR
    (ctx : contextuality) (A B C : Mod.t.{g} «Σ»)
    (Ist : stateGS «Σ» → iProp «Σ») :
    ⊢@{iProp «Σ»} iprop(
      ISim.init_ist A B Ist -∗
      ISim.sim_funs (Γ := Γ) (α := α) (β := β)
        ctx (A ★ C) (B ★ C)
        (fun STATE => iprop(Ist STATE ∗ IstEq C STATE)) A B -∗
      ISim.t (Γ := Γ) (α := α) (β := β)
        ctx (A ★ C) (B ★ C)
        (fun STATE => iprop(Ist STATE ∗ IstEq C STATE))) := by
  iintro INIT SIM
  iunfold ISim.t
  isplitl [INIT]
  · iapply add_init_ist
    isplitl [INIT]
    · iexact INIT
    · iapply ISim_init_ist_refl
  · iapply add_sim_funs
    isplitl [SIM]
    · iexact SIM
    · iapply ISim_sim_funs_reflR

end ISIM_MODULE_REFL_COMPOSITION

section ISIM_CONTEXT_EXTENSION

universe g

variable {Γ : HRA.{g+1}}
variable {«Σ» : GRA.{g+1}}
variable [α : GAT.t.{g+1}] [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{g+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG Γ «Σ» α β τ]

@[rocq_alias ISim_ctx]
theorem ISim_ctx
    (ms mt C : Mod.t.{g} «Σ»)
    (Ist : stateGS «Σ» → iProp «Σ») :
    ISim.t (Γ := Γ) (α := α) (β := β)
      contextuality.open ms mt Ist ⊢
    ISim.t (Γ := Γ) (α := α) (β := β)
      contextuality.open (ms ★ C) (mt ★ C)
      (fun STATE => iprop(IstEq C STATE ∗ Ist STATE)) := by
  rw [Mod.add_comm ms C, Mod.add_comm mt C]
  iunfold ISim.t
  iintro H
  icases H with ⟨INIT, FUNS⟩
  isplitl [INIT]
  · iapply add_init_ist
    isplitl []
    · iapply ISim_init_ist_refl
    · iexact INIT
  · iapply add_sim_funs
    isplitl []
    · iapply ISim_sim_funs_reflL
    · iapply (ISim_sim_funs_ist_acc (Γ := Γ) (α := α) (β := β)
        contextuality.open (C ★ ms) (C ★ mt) Ist
        (fun STATE => iprop(IstEq C STATE ∗ Ist STATE)) ms mt)
      · iintro !# %STATE H
        icases H with ⟨EQ, IST⟩
        isplitl [IST]
        · iexact IST
        · iintro IST
          isplitl [EQ]
          · iexact EQ
          · iexact IST
      · rw [Mod.add_comm C ms, Mod.add_comm C mt]
        iapply (ISim_sim_funs_extend_ctx (Γ := Γ) (α := α) (β := β)
          contextuality.open ms mt C C Ist ms mt (fun _ IN => IN))
        iexact FUNS

end ISIM_CONTEXT_EXTENSION

end CRIS
