/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import ClightPlus.Mem.UN.ClightPlusMemUNproofStorePhase

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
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
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ClightPlusMemUNproof_store

open ClightPlusMemIAproof_store

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

variable (SpMem : specmap.{0} «Σ»)

/-- The exact resource change performed by the shared store executor. Only
contents change; allocator, size and captured-address resources are retained. -/
def StoreTransition (before after : memUR) : Prop :=
  ∃ (p : __pointstoRA) (a : __allocatedRA) (s : _blocksizeRA)
    (c : _blockaddressRA) (b : block) (ofs : _root_.Int) (mvs : List memval),
    before = (((Iris.Discrete.Auth.authFull (F := Iris.Discrete.PNat) p,
      Iris.Discrete.Auth.authFull (F := Iris.Discrete.PNat) a), s), c) ∧
    after = (((Iris.Discrete.Auth.authFull (F := Iris.Discrete.PNat)
      (store_points p b ofs mvs),
      Iris.Discrete.Auth.authFull (F := Iris.Discrete.PNat) a), s), c)

/-- The cells and sole authority consumed and returned by native execution. -/
def StoreState (STATE : stateGS «Σ») (mem_tgt : Mem.mem) (mem_src : memUR) : iProp «Σ» :=
  letI := STATE
  iprop((MemI.v_mem ↦src (Any.upcast mem_tgt : Any.t.{0})) ∗
    (MemI.v_mem ↦tgt (Any.upcast mem_tgt : Any.t.{0})) ∗
    ⌜sim_mem mem_src mem_tgt⌝ ∗
    own (clightmemGS.clightmem_name «Σ») (ULift.up mem_src : ClightMemRA) ∗
    ((uninit ((1 : Iris.Std.Qp) / 2) ∗
      genv_permissions_uncaptured genv genv Pos.P1 ∗
      (Vnullptr ≃[m_null] Vnullptr)) ∨ init))

/-- Execute both actual store bodies. The linear close continuation receives
the concrete updated cells and authority, with their exact store transition. -/
theorem simF_store_in (Ms Mt : CRIS.Mod.t.{0} «Σ»)
    (LOOKS : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Ms)) (fid MemName.store) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem))) (fid MemName.store))
    (LOOKT : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Mt)) (fid MemName.store) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemI.t (Γ := Γ) (β := β) (τ := τ) genv))) (fid MemName.store))
    (Q : stateGS «Σ» → iProp «Σ»)
    (ACCESS : ⊢@{iProp «Σ»} iprop(□ ∀ STATE,
      Q STATE -∗ ∃ mem_tgt mem_src,
        StoreState genv STATE mem_tgt mem_src ∗
        (∀ mem_tgt' mem_src', ⌜StoreTransition mem_src mem_src'⌝ -∗
          StoreState genv STATE mem_tgt' mem_src' -∗ Q STATE))) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
      Ms Mt Q (fid MemName.store) := by
  refine simF_store_with_phase_preserving_concrete_in (Γ := Γ) (β := β) (τ := τ)
    genv SpMem Ms Mt LOOKS LOOKT
    (fun _ => iprop((uninit ((1 : Iris.Std.Qp) / 2) ∗
      genv_permissions_uncaptured genv genv Pos.P1 ∗
      (Vnullptr ≃[m_null] Vnullptr)) ∨ init)) Q ?_
  ihave #ACC := ACCESS
  iintro !# %STATE IST
  ihave OPEN := ACC $$ %STATE IST
  icases OPEN as (mem_tgt mem_src) ⟨MEMORY,CLOSE⟩
  iexists mem_tgt,mem_src
  isplitl [MEMORY]
  · iunfold StoreState in MEMORY
    iunfold ClightPlusMemUNproof_load.LoadStateWith
    iexact MEMORY
  · iintro %mem_tgt' %mem_src' %STEP %CONCRETE UPDATED
    iapply CLOSE $$ %mem_tgt' %mem_src' %STEP
    iunfold StoreState
    iunfold ClightPlusMemUNproof_load.LoadStateWith in UPDATED
    iexact UPDATED

end ClightPlusMemUNproof_store
end
end ClightPlus
