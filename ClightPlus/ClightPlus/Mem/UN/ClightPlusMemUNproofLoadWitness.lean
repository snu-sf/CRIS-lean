/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
public import ClightPlus.Mem.UN.ClightPlusMemUNState
public import ClightPlus.Mem.UN.ClightPlusMemUNproofLoadPhase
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

/-- Execute the native load bodies in both ambient modules. The accessor opens
exactly the memory witnesses used by the execution and returns those same
witnesses to the linear continuation, including any additional owned state. -/
theorem simF_load_same_state_in (Ms Mt : CRIS.Mod.t.{0} «Σ»)
    (LOOKS : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Ms)) (fid MemName.load) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem))) (fid MemName.load))
    (LOOKT : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Mt)) (fid MemName.load) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemI.t (Γ := Γ) (β := β) (τ := τ) genv))) (fid MemName.load))
    (Q : stateGS «Σ» → iProp «Σ»)
    (ACCESS : ⊢@{iProp «Σ»} iprop(□ ∀ STATE,
      Q STATE -∗ ∃ mem_tgt mem_src,
        LoadState genv STATE mem_tgt mem_src ∗
        (LoadState genv STATE mem_tgt mem_src -∗ Q STATE))) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
        Ms Mt Q (fid MemName.load) := by
  exact simF_load_with_phase_in (Γ := Γ) (β := β) (τ := τ)
    genv SpMem Ms Mt LOOKS LOOKT (legacyPhase genv) Q ACCESS

end ClightPlusMemUNproof_load
end
end ClightPlus
