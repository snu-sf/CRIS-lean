/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
public import ClightPlus.Mem.IA.ClightPlusMemIAproofCapture
public import ClightPlus.Mem.ClightPlusMemRAUpdate
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

import ClightPlus.Mem.UN.ClightPlusMemUNproofCaptureGeneric

@[expose] public section

/-! # U/N capture memory proof

Lean port of `mem/UN/ClightPlusMemUNproof_capture.v`.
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

namespace ClightPlusMemUNproof_capture

open ClightPlusMemIAproof_capture

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

variable (SpMem : specmap.{0} «Σ»)

theorem simF_capture_for (Ms : CRIS.Mod.t.{0} «Σ»)
    (LOOK : PartialMap.get? (Mod.fnsems Ms) (fid MemName.capture) =
      PartialMap.get? (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)) (fid MemName.capture)) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      Ms
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (MemUNProof.Ist (genv := genv))
      (fid MemName.capture) := by
  refine simF_capture_in (Γ := Γ) (β := β) (τ := τ) genv SpMem Ms _ ?_ rfl _ ?_
  · simp only [sandbox_fnsemmap_lookup]
    rw [LOOK]
  · iintro !# %STATE IST
    isplitl [IST]
    · iexact IST
    · iintro IST
      iexact IST

@[rocq_alias ClightPlusMemUNproof_capture.simF_capture]
theorem simF_capture :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (MemUNProof.Ist (genv := genv))
      (fid MemName.capture) := by
  exact simF_capture_for (Γ := Γ) (β := β) (τ := τ) genv SpMem _ rfl

end ClightPlusMemUNproof_capture

end

end ClightPlus
