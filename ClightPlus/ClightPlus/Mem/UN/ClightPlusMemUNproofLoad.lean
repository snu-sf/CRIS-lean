/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
import ClightPlus.Mem.UN.ClightPlusMemUNproofLoadGeneric
public import ClightPlus.Mem.IA.ClightPlusMemIAproofLoad
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # U/N memory-load proof

Lean port of `mem/UN/ClightPlusMemUNproof_load.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Discrete Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.iris.style.nameCheck false
set_option maxHeartbeats 10000000

noncomputable section

namespace ClightPlusMemUNproof_load

open ClightPlusMemIAproof_load

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

variable (SpMem : specmap.{0} «Σ»)

/- Source-parametric compatibility specialization of the two-module proof. -/
theorem simF_load_for (Ms : CRIS.Mod.t.{0} «Σ»)
    (LOOK : PartialMap.get? (Mod.fnsems Ms) (fid MemName.load) =
      PartialMap.get? (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)) (fid MemName.load)) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open Ms
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (MemUNProof.Ist (genv := genv)) (fid MemName.load) := by
  refine simF_load_in (Γ := Γ) (β := β) (τ := τ) genv SpMem Ms _ ?_ rfl _ ?_
  · simp only [sandbox_fnsemmap_lookup]
    rw [LOOK]
  · iintro !# %STATE IST
    isplitl [IST]
    · iexact IST
    · iintro IST
      iexact IST

@[rocq_alias ClightPlusMemUNproof_load.simF_load]
theorem simF_load :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (MemUNProof.Ist (genv := genv))
      (fid MemName.load) := by
  exact simF_load_for (Γ := Γ) (β := β) (τ := τ) genv SpMem _ rfl

end ClightPlusMemUNproof_load

end

end ClightPlus
