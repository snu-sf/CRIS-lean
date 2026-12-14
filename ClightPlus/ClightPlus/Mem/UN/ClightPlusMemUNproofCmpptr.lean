/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproofCmpptrGeneric
public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
public import ClightPlus.Mem.IA.ClightPlusMemIAproofCmpptr
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # U/N pointer-comparison proof

Lean port of `mem/UN/ClightPlusMemUNproof_cmpptr.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Discrete Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.iris.style.nameCheck false
set_option maxHeartbeats 12000000

noncomputable section

namespace ClightPlusMemUNproof_cmpptr

open ClightPlusMemIAproof_cmpptr

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

variable (SpMem : specmap.{0} «Σ»)

theorem simF_cmp_ptr_for (Ms : CRIS.Mod.t.{0} «Σ»)
    (LOOK : PartialMap.get? (Mod.fnsems Ms) (fid MemName.cmp_ptr) =
      PartialMap.get? (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)) (fid MemName.cmp_ptr)) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      Ms
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (MemUNProof.Ist (genv := genv))
      (fid MemName.cmp_ptr) := by
  refine simF_cmp_ptr_same_state_in (Γ := Γ) (β := β) (τ := τ)
    genv SpMem Ms (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
    ?_ rfl (MemUNProof.Ist (genv := genv)) ?_
  · simp only [sandbox_fnsemmap_lookup]
    rw [LOOK]
  · iintro !# %STATE IST
    letI := STATE
    iunfold MemUNProof.Ist in IST
    icases IST as (mem_tgt mem_src) IST
    iexists mem_tgt,mem_src
    isplitl [IST]
    · iunfold ClightPlusMemUNproof_load.LoadState
      iexact IST
    · iintro UPDATED
      iunfold MemUNProof.Ist
      iexists mem_tgt,mem_src
      iunfold ClightPlusMemUNproof_load.LoadState in UPDATED
      iexact UPDATED

@[rocq_alias ClightPlusMemUNproof_cmpptr.simF_cmp_ptr]
theorem simF_cmp_ptr :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (MemUNProof.Ist (genv := genv))
      (fid MemName.cmp_ptr) := by
  exact simF_cmp_ptr_for (Γ := Γ) (β := β) (τ := τ) genv SpMem _ rfl

end ClightPlusMemUNproof_cmpptr

end

end ClightPlus
