/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.ClightPlusMemN
public import ClightPlus.Mem.ClightPlusMemRAUpdate
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Shared invariant for U/N memory proofs

Lean port of `mem/UN/ClightPlusMemUNproofHeader.v`.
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

namespace MemUNProof

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

def Ist (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(∃ mem_tgt : Mem.mem, ∃ mem_src : memUR,
    (MemI.v_mem ↦src (((mem_tgt : Mem.mem)↑) : Any.t.{0})) ∗
    (MemI.v_mem ↦tgt (((mem_tgt : Mem.mem)↑) : Any.t.{0})) ∗
    ⌜sim_mem mem_src mem_tgt⌝ ∗
    own (clightmemGS.clightmem_name «Σ») (ULift.up mem_src : ClightMemRA) ∗
    ((uninit ((1 : Iris.Std.Qp) / 2) ∗
        genv_permissions_uncaptured genv genv Pos.P1 ∗
        (Vnullptr ≃[m_null] Vnullptr)) ∨ init))

/-- Start a memory operation using explicit finite-map lookup simplification. -/
macro "cStartMemUNFunSim" : tactic =>
  `(tactic| (
      run_tac do
        let applied ← CRIS.cStartApplyFunExplicit
        Lean.Elab.Tactic.setGoals (applied.premises ++ applied.rest)
      case Hsrc =>
        intro WFS WFT
        unfold MemN.t SMod.to_mod Mod.fnsems SMod.fnsems MemN.Mod
        simp only [sandbox_fnsemmap_lookup, CRIS.cStart_lookup_extTreeMap_map]
        unfold MemN.fnsems
        simp (disch := decide) only [fn_name, Iris.Std.LawfulPartialMap.ofList_cons,
          Iris.Std.lookup_insert, Iris.Std.lookup_insert_ne, Option.map]
        rfl
      case Htgt =>
        intro WFS WFT
        unfold MemI.t SMod.to_mod Mod.fnsems SMod.fnsems MemI.Mod
        simp only [sandbox_fnsemmap_lookup, CRIS.cStart_lookup_extTreeMap_map]
        unfold MemI.fnsems
        simp (disch := decide) only [fn_name, Iris.Std.LawfulPartialMap.ofList_cons,
          Iris.Std.lookup_insert, Iris.Std.lookup_insert_ne, Option.map]
        rfl
      intro STATE WFS WFT
      _cStart_fun_body
  ))

/-- Start the same checked operation in any source module with the supplied
entry. Internal call maps remain parameters throughout the resulting proof. -/
macro "cStartMemUNFunSimUsing " lookup:term : tactic =>
  `(tactic| (
      run_tac do
        let applied ← CRIS.cStartApplyFunExplicit
        Lean.Elab.Tactic.setGoals (applied.premises ++ applied.rest)
      case Hsrc =>
        intro WFS WFT
        simp only [sandbox_fnsemmap_lookup]
        rw [($lookup)]
        unfold MemN.t SMod.to_mod Mod.fnsems SMod.fnsems MemN.Mod
        simp only [CRIS.cStart_lookup_extTreeMap_map]
        unfold MemN.fnsems
        simp (disch := decide) only [fn_name, Iris.Std.LawfulPartialMap.ofList_cons,
          Iris.Std.lookup_insert, Iris.Std.lookup_insert_ne, Option.map]
        rfl
      case Htgt =>
        intro WFS WFT
        unfold MemI.t SMod.to_mod Mod.fnsems SMod.fnsems MemI.Mod
        simp only [sandbox_fnsemmap_lookup, CRIS.cStart_lookup_extTreeMap_map]
        unfold MemI.fnsems
        simp (disch := decide) only [fn_name, Iris.Std.LawfulPartialMap.ofList_cons,
          Iris.Std.lookup_insert, Iris.Std.lookup_insert_ne, Option.map]
        rfl
      intro STATE WFS WFT
      _cStart_fun_body
  ))


end MemUNProof
end
end ClightPlus
