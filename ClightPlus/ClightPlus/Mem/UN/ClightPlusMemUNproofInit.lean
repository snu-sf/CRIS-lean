/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import ClightPlus.Mem.UN.ClightPlusMemUNInitBody

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
public import CRIS.Library.Scheduler.Atomic
public import ClightPlus.Mem.IA.ClightPlusMemIAproofCapture
public import ClightPlus.Mem.ClightPlusMemRAUpdate
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # U/N initialization memory proof

Lean port of `mem/UN/ClightPlusMemUNproof_init.v`.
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

namespace ClightPlusMemUNproof_init

open ClightPlusMemIAproof_capture

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

variable (SpMem : specmap.{0} «Σ»)

theorem simF_init_mem_for (Ms : CRIS.Mod.t.{0} «Σ»)
    (LOOK : PartialMap.get? (Mod.fnsems Ms) (fid MemName.init_mem) =
      PartialMap.get? (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)) (fid MemName.init_mem))
    (CAPTURE : PartialMap.get? SpMem.1 (fid MemName.capture) =
      some (MemA.capture_spec («Σ» := «Σ») : fspec_rel «Σ»)) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      Ms
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (MemUNProof.Ist (genv := genv))
      (fid MemName.init_mem) := by
  apply CRIS.cStart_sim_fun_intro
    (fs := ClightPlusMemUNInitBody.sourceBody (Γ := Γ) (β := β) (τ := τ) genv SpMem)
    (ft := ClightPlusMemUNInitBody.targetBody (Γ := Γ) (β := β) (τ := τ) genv)
  · intro WFS WFT
    simp only [sandbox_fnsemmap_lookup]
    rw [LOOK]
    unfold MemN.t SMod.to_mod Mod.fnsems SMod.fnsems MemN.Mod
    simp only [CRIS.cStart_lookup_extTreeMap_map]
    unfold MemN.fnsems
    simp (disch := decide) only [fn_name, Iris.Std.LawfulPartialMap.ofList_cons,
      Iris.Std.lookup_insert, Iris.Std.lookup_insert_ne, Option.map]
    rfl
  · intro WFS WFT
    unfold MemI.t SMod.to_mod Mod.fnsems SMod.fnsems MemI.Mod
    simp only [sandbox_fnsemmap_lookup, CRIS.cStart_lookup_extTreeMap_map]
    unfold MemI.fnsems
    simp (disch := decide) only [fn_name, Iris.Std.LawfulPartialMap.ofList_cons,
      Iris.Std.lookup_insert, Iris.Std.lookup_insert_ne, Option.map]
    rfl
  · intro STATE WFS WFT
    iunfold isim_fsem
    imodintro
    iintro %arg IST
    iapply wsim_isim
    iapply ClightPlusMemUNInitBody.wsim_body (Γ := Γ) (β := β) (τ := τ)
      genv SpMem
      (sandbox_fnsemmap (Mod.fnsems Ms))
      (sandbox_fnsemmap (Mod.fnsems (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)))
      CAPTURE (MemUNProof.Ist genv STATE)
      (by iintro H; iexact H) (by iintro H; iexact H) arg false false
    iexact IST

@[rocq_alias ClightPlusMemUNproof_init.simF_init_mem]
theorem simF_init_mem (MemNInSp : MemN.sp genv ⊆ SpMem) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (MemUNProof.Ist (genv := genv))
      (fid MemName.init_mem) := by
  apply simF_init_mem_for (Γ := Γ) (β := β) (τ := τ) genv SpMem _ rfl
  apply MemNInSp.1
  unfold MemN.sp MemA.sp
  simp (disch := decide) only [fn_name, Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert, Iris.Std.lookup_insert_ne]

end ClightPlusMemUNproof_init
end
end ClightPlus
