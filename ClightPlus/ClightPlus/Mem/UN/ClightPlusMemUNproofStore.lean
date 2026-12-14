/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
import ClightPlus.Mem.UN.ClightPlusMemUNproofStoreGeneric
public import ClightPlus.Mem.IA.ClightPlusMemIAproofStore
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import ClightPlus.Mem.ClightPlusMemRAUpdate
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # U/N memory-store proof

Lean port of `mem/UN/ClightPlusMemUNproof_store.v`.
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

namespace ClightPlusMemUNproof_store

open ClightPlusMemIAproof_store

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

variable (SpMem : specmap.{0} «Σ»)

theorem simF_store_for (Ms : CRIS.Mod.t.{0} «Σ»)
    (LOOK : PartialMap.get? (Mod.fnsems Ms) (fid MemName.store) =
      PartialMap.get? (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)) (fid MemName.store)) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      Ms
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (MemUNProof.Ist (genv := genv))
      (fid MemName.store) := by
  refine simF_store_in (Γ := Γ) (β := β) (τ := τ) genv SpMem Ms _ ?_ rfl _ ?_
  · simp only [sandbox_fnsemmap_lookup]
    rw [LOOK]
  · iintro !# %STATE IST
    iunfold MemUNProof.Ist in IST
    icases IST as (mem_tgt mem_src) ⟨MEMS, MEM, %SIM, MEMOWN, INIT⟩
    iexists mem_tgt, mem_src
    isplitl [MEMS MEM MEMOWN INIT]
    · iunfold StoreState
      isplitl [MEMS]
      · iexact MEMS
      isplitl [MEM]
      · iexact MEM
      isplitl []
      · ipure_intro; exact SIM
      isplitl [MEMOWN]
      · iexact MEMOWN
      · iexact INIT
    · iintro %mem_tgt' %mem_src' %STEP IST
      iunfold StoreState in IST
      icases IST with ⟨MEMS, MEM, %SIM', MEMOWN, INIT⟩
      iunfold MemUNProof.Ist
      iexists mem_tgt', mem_src'
      isplitl [MEMS]
      · iexact MEMS
      isplitl [MEM]
      · iexact MEM
      isplitl []
      · ipure_intro; exact SIM'
      isplitl [MEMOWN]
      · iexact MEMOWN
      · iexact INIT


@[rocq_alias ClightPlusMemUNproof_store.simF_store]
theorem simF_store :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (MemUNProof.Ist (genv := genv))
      (fid MemName.store) := by
  exact simF_store_for (Γ := Γ) (β := β) (τ := τ) genv SpMem _ rfl

end ClightPlusMemUNproof_store

end

end ClightPlus
