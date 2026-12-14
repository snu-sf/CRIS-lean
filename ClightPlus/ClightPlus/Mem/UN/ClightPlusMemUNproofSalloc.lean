/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
public import ClightPlus.Mem.ClightPlusMemRAUpdate
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

import ClightPlus.Mem.UN.ClightPlusMemUNproofSallocGeneric

@[expose] public section

/-! # U/N stack-allocation memory proof

Lean port of `mem/UN/ClightPlusMemUNproof_salloc.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Discrete Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.iris.style.nameCheck false
set_option maxHeartbeats 8000000

noncomputable section

namespace ClightPlusMemUNproof_salloc

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

variable (SpMem : specmap.{0} «Σ»)

theorem simF_salloc_for (Ms : CRIS.Mod.t.{0} «Σ»)
    (LOOK : PartialMap.get? (Mod.fnsems Ms) (fid MemName.salloc) =
      PartialMap.get? (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)) (fid MemName.salloc)) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      Ms
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (MemUNProof.Ist (genv := genv))
      (fid MemName.salloc) := by
  refine simF_salloc_in (Γ := Γ) (β := β) (τ := τ) genv SpMem Ms _ ?_ rfl _ ?_
  · simp only [sandbox_fnsemmap_lookup]
    rw [LOOK]
  · iintro !# %STATE IST
    isplitl [IST]
    · iexact IST
    · iintro IST
      iexact IST

@[rocq_alias ClightPlusMemUNproof_salloc.simF_salloc]
theorem simF_salloc :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (MemUNProof.Ist (genv := genv))
      (fid MemName.salloc) := by
  exact simF_salloc_for (Γ := Γ) (β := β) (τ := τ) genv SpMem _ rfl

end ClightPlusMemUNproof_salloc

end
end ClightPlus
