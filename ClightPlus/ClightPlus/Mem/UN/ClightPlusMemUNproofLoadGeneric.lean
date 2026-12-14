/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
public import ClightPlus.Mem.UN.ClightPlusMemUNproofLoadWitness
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
exactly the memory owner used by the execution and retains a linear continuation
that restores the client's relation, including any additional owned state. -/
theorem simF_load_in (Ms Mt : CRIS.Mod.t.{0} «Σ»)
    (LOOKS : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Ms)) (fid MemName.load) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem))) (fid MemName.load))
    (LOOKT : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Mt)) (fid MemName.load) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemI.t (Γ := Γ) (β := β) (τ := τ) genv))) (fid MemName.load))
    (Q : stateGS «Σ» → iProp «Σ»)
    (ACCESS : ⊢@{iProp «Σ»} iprop(□ ∀ STATE,
      Q STATE -∗ MemUNProof.Ist genv STATE ∗
      (MemUNProof.Ist genv STATE -∗ Q STATE))) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
        Ms Mt Q (fid MemName.load) := by
  refine simF_load_same_state_in (Γ := Γ) (β := β) (τ := τ)
    genv SpMem Ms Mt LOOKS LOOKT Q ?_
  ihave #ACC := ACCESS
  iintro !# %STATE IST
  letI := STATE
  ihave OPEN := ACC $$ %STATE IST
  icases OPEN with ⟨IST, CLOSE⟩
  iunfold MemUNProof.Ist in IST
  icases IST as (mem_tgt mem_src) IST
  iexists mem_tgt, mem_src
  isplitl [IST]
  · iunfold LoadState
    iexact IST
  · iintro UPDATED
    iapply CLOSE
    iunfold MemUNProof.Ist
    iexists mem_tgt, mem_src
    iunfold LoadState in UPDATED
    iexact UPDATED


end ClightPlusMemUNproof_load
end
end ClightPlus
