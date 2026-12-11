/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Concurrent.Spinlock.LockA
public import CRIS.Examples.Concurrent.Spinlock.LockI
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemA
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemTactics
public import CRIS.Library.Scheduler.SchTactics
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.Tactics
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Spinlock concrete-to-abstract proof

Lean port of `concurrent/spinlock/LockIA.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

noncomputable section

namespace LockIA

universe g
universe u r s

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [schGS Γ «Σ» α]
variable [SPropiProp.synG Γ α] [SPropBi.synG τ α]
variable [memGS Γ.toGRA] [spinlockG Γ.toGRA]

@[rocq_alias LockIA.init_cond]
def init_cond : iProp «Σ» := emp

@[rocq_alias LockIA.MemA]
abbrev MemA (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp

@[rocq_alias LockIA.SpinLockA]
abbrev SpinLockA (E : CoPset) (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  LockA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) E sp

@[rocq_alias LockIA.SpinLockI]
abbrev SpinLockI : Mod.t.{g+1} «Σ» :=
  CRIS.SpinLockI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)

@[rocq_alias LockIA.IstFull]
def IstFull (E : CoPset) (sp : specmap.{g+1} «Σ»)
    (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(True ∗ IstEq
    (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp) STATE)

@[rocq_alias LockIA.MA]
abbrev MA (E : CoPset) (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) E sp ★
    MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp

@[rocq_alias LockIA.MI]
abbrev MI (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  SpinLockI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) ★
    MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp

private abbrev memA_mask : emask.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.mask («Σ» := «Σ»)

private abbrev memA_alloc : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.alloc («Σ» := «Σ»)

private abbrev memA_store : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.store («Σ» := «Σ»)

private abbrev memA_cas : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.cas («Σ» := «Σ»)

private theorem spinLockI_fnsems_lookup_mem_alloc_none :
    PartialMap.get?
        (Mod.fnsems (SpinLockI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
        (fname.funid (fn_name MemHdr.alloc.{g+1})) = none := by
  dsimp [SpinLockI, CRIS.SpinLockI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.SpinLockI.smod, CRIS.SpinLockI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem spinLockI_fnsems_lookup_mem_store_none :
    PartialMap.get?
        (Mod.fnsems (SpinLockI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
        (fname.funid (fn_name MemHdr.store.{g+1})) = none := by
  dsimp [SpinLockI, CRIS.SpinLockI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.SpinLockI.smod, CRIS.SpinLockI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem spinLockI_fnsems_lookup_mem_cas_none :
    PartialMap.get?
        (Mod.fnsems (SpinLockI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
        (fname.funid (fn_name MemHdr.cas.{g+1})) = none := by
  dsimp [SpinLockI, CRIS.SpinLockI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.SpinLockI.smod, CRIS.SpinLockI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem memA_fnsems_lookup_spinlock_acquire_none
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp))
        (fname.funid (fn_name SpinLockHdr.acquire.{g+1})) = none := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  dsimp [MemA, CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem memA_fnsems_lookup_spinlock_newlock_none
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp))
        (fname.funid (fn_name SpinLockHdr.newlock.{g+1})) = none := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  dsimp [MemA, CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem memA_fnsems_lookup_spinlock_release_none
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp))
        (fname.funid (fn_name SpinLockHdr.release.{g+1})) = none := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  dsimp [MemA, CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem memA_fnsems_lookup_alloc (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp))
        (fname.funid (fn_name MemHdr.alloc.{g+1})) =
      some (some (memA_mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (memA_alloc (Γ := Γ) («Σ» := «Σ»))),
            fbody_trivial))) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  dsimp [MemA, CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem memA_fnsems_lookup_store (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp))
        (fname.funid (fn_name MemHdr.store.{g+1})) =
      some (some (memA_mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (memA_store (Γ := Γ) («Σ» := «Σ»))),
            fbody_trivial))) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  dsimp [MemA, CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem mi_fl_tgt_lookup_mem_store (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (MI (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) sp)))
        (fname.funid (fn_name MemHdr.store.{g+1})) =
      some (some (SB.sandbox_body
        (CRIS.MemA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (fspec_to_rel
              (memA_store (Γ := Γ) («Σ» := «Σ»))),
              fbody_trivial)))) := by
  have Hfind := lookup_fnsems_l2
    (m1 := SpinLockI (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp)
    (k := fname.funid (fn_name MemHdr.store.{g+1}))
    (v := some (CRIS.MemA.mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (fspec_to_rel
          (memA_store (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    (spinLockI_fnsems_lookup_mem_store_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ))
    (memA_fnsems_lookup_store (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp)
  rw [sandbox_fnsemmap_lookup, Hfind]
  rfl

private theorem memA_fnsems_lookup_cas (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp))
        (fname.funid (fn_name MemHdr.cas.{g+1})) =
      some (some (memA_mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (memA_cas (Γ := Γ) («Σ» := «Σ»)),
            fbody_trivial))) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  dsimp [MemA, CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod, memA_cas]

private theorem mi_fl_tgt_lookup_mem_cas (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (MI (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) sp)))
        (fname.funid (fn_name MemHdr.cas.{g+1})) =
      some (some (SB.sandbox_body
        (CRIS.MemA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (memA_cas (Γ := Γ) («Σ» := «Σ»)),
              fbody_trivial)))) := by
  have Hfind := lookup_fnsems_l2
    (m1 := SpinLockI (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp)
    (k := fname.funid (fn_name MemHdr.cas.{g+1}))
    (v := some (CRIS.MemA.mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (memA_cas (Γ := Γ) («Σ» := «Σ»)),
          fbody_trivial)))
    (spinLockI_fnsems_lookup_mem_cas_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ))
    (memA_fnsems_lookup_cas (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp)
  rw [sandbox_fnsemmap_lookup, Hfind]
  rfl

private theorem spinLockA_fnsems_lookup_newlock (E : CoPset)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) E sp))
        (fname.funid (fn_name SpinLockHdr.newlock.{g+1})) =
      some (some (msk_scp LockA.scopes msk_true,
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (LockA.newlock_spec (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) E)),
            cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.newlock.{g+1}
              (LockA.newlock («Σ» := «Σ»))))) := by
  dsimp [SpinLockA, LockA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    LockA.smod, LockA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem spinLockA_fnsems_lookup_acquire (E : CoPset)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) E sp))
        (fname.funid (fn_name SpinLockHdr.acquire.{g+1})) =
      some (some (msk_scp LockA.scopes msk_true,
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (LockA.acquire_spec (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) E)),
            cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.acquire.{g+1}
              (LockA.acquire («Σ» := «Σ»))))) := by
  dsimp [SpinLockA, LockA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    LockA.smod, LockA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem spinLockA_fnsems_lookup_release (E : CoPset)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) E sp))
        (fname.funid (fn_name SpinLockHdr.release.{g+1})) =
      some (some (msk_scp LockA.scopes msk_true,
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (LockA.release_spec (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) E)),
            cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.release.{g+1}
              (LockA.release («Σ» := «Σ»))))) := by
  dsimp [SpinLockA, LockA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    LockA.smod, LockA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem spinLockA_fnsems_lookup_none (E : CoPset)
    (sp : specmap.{g+1} «Σ») (fn : fname)
    (Hnew : fname.funid (fn_name SpinLockHdr.newlock.{g+1}) ≠ fn)
    (Hacq : fname.funid (fn_name SpinLockHdr.acquire.{g+1}) ≠ fn)
    (Hrel : fname.funid (fn_name SpinLockHdr.release.{g+1}) ≠ fn) :
    PartialMap.get?
        (Mod.fnsems (SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) E sp)) fn = none := by
  dsimp [SpinLockA, LockA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    LockA.smod, LockA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hnew]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hacq]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hrel]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem spinLockI_fnsems_lookup_newlock :
    PartialMap.get?
        (Mod.fnsems (SpinLockI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name SpinLockHdr.newlock.{g+1})) =
      some (some (msk_real (msk_scp CRIS.SpinLockI.scopes msk_true),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none,
            cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.newlock.{g+1}
              (CRIS.SpinLockI.newlock («Σ» := «Σ»))))) := by
  dsimp [SpinLockI, CRIS.SpinLockI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.SpinLockI.smod, CRIS.SpinLockI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem spinLockI_fnsems_lookup_acquire :
    PartialMap.get?
        (Mod.fnsems (SpinLockI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name SpinLockHdr.acquire.{g+1})) =
      some (some (msk_real (msk_scp CRIS.SpinLockI.scopes msk_true),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none,
            cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.acquire.{g+1}
              (CRIS.SpinLockI.acquire («Σ» := «Σ»))))) := by
  dsimp [SpinLockI, CRIS.SpinLockI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.SpinLockI.smod, CRIS.SpinLockI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem spinLockI_fnsems_lookup_release :
    PartialMap.get?
        (Mod.fnsems (SpinLockI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name SpinLockHdr.release.{g+1})) =
      some (some (msk_real (msk_scp CRIS.SpinLockI.scopes msk_true),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none,
            cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.release.{g+1}
              (CRIS.SpinLockI.release («Σ» := «Σ»))))) := by
  dsimp [SpinLockI, CRIS.SpinLockI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.SpinLockI.smod, CRIS.SpinLockI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem memA_mask_img : img_msk (CRIS.MemA.mask («Σ» := «Σ»)) := by
  unfold img_msk
  constructor
  · intro T
    simp [CRIS.MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
      subevent_core_cris_eq]
  constructor
  · intro T
    simp [CRIS.MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
      subevent_core_cris_eq]
  constructor
  · intro P
    simp [CRIS.MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
      subevent_ag_cris_eq]
  constructor
  · intro r
    simp [CRIS.MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
      subevent_ag_cris_eq]
  · intro P
    simp [CRIS.MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
      subevent_ag_cris_eq]

private theorem mem_alloc_one_size :
    0 ≤ 8 * (1 : Int) ∧ 8 * (1 : Int) < modulus_64 := by
  unfold modulus_64 two_power_nat wordsize_64
  omega

private theorem mem_points_to_singleton_of_singleton [memGS «Σ»]
    (loc : mblock × ptrofs) (q : DFrac Qp) (v : val.{g+1}) :
    mem_points_to («Σ» := «Σ») loc q [v] ⊢
      mem_points_to_singleton («Σ» := «Σ») loc q v := by
  unfold mem_points_to
  simpa using
    (Iris.BI.BigSepL.bigSepL_singleton (PROP := iProp «Σ»)
      (Φ := fun i v =>
        mem_points_to_singleton («Σ» := «Σ»)
          (loc.1, loc.2 + Int.ofNat i) q v)
      (x := v)).1

private theorem lock_inv_unlocked_intro {n : level} (bofs : mblock × ptrofs)
    (P : GTerm.t α n) (γ : GName) :
    iprop((let _ : memGS «Σ» :=
        subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
      mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp)) (Vint 0)) ∗
      (GTermSem.t (β := β) n P ∗
        (let _ : spinlockG «Σ» :=
          subHG_spinlockG (Γ := Γ) («Σ» := «Σ»)
            (inferInstance : spinlockG Γ.toGRA)
        own (A := SpinLockRA.{g+1}) γ
          (⟨some (Excl.excl ())⟩ : SpinLockRA.{g+1})))) ⊢
      GTermSem.t (β := β) n
        (LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) (n := n) bofs P γ) := by
  have hred :
      SLRed (β := β) n
        (LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) (n := n) bofs P γ)
        (iprop((let _ : memGS «Σ» :=
            subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
          mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp)) (Vint 1)) ∨
          (let _ : memGS «Σ» :=
            subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
          mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp)) (Vint 0)) ∗
            (GTermSem.t (β := β) n P ∗
              (let _ : spinlockG «Σ» :=
                subHG_spinlockG (Γ := Γ) («Σ» := «Σ»)
                  (inferInstance : spinlockG Γ.toGRA)
              own (A := SpinLockRA.{g+1}) γ
                (⟨some (Excl.excl ())⟩ : SpinLockRA.{g+1})))) : iProp «Σ») := by
    unfold LockA.lock_inv
    infer_instance
  iintro Hbody
  iapply (sl_red (β := β)
    (LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) (n := n) bofs P γ)
    _ (h := hred)).mpr
  iright
  iexact Hbody

private theorem lock_inv_locked_intro {n : level} (bofs : mblock × ptrofs)
    (P : GTerm.t α n) (γ : GName) :
    iprop((let _ : memGS «Σ» :=
        subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
      mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp)) (Vint 1))) ⊢
      GTermSem.t (β := β) n
        (LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) (n := n) bofs P γ) := by
  have hred :
      SLRed (β := β) n
        (LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) (n := n) bofs P γ)
        (iprop((let _ : memGS «Σ» :=
            subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
          mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp)) (Vint 1)) ∨
          (let _ : memGS «Σ» :=
            subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
          mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp)) (Vint 0)) ∗
            (GTermSem.t (β := β) n P ∗
              (let _ : spinlockG «Σ» :=
                subHG_spinlockG (Γ := Γ) («Σ» := «Σ»)
                  (inferInstance : spinlockG Γ.toGRA)
              own (A := SpinLockRA.{g+1}) γ
                (⟨some (Excl.excl ())⟩ : SpinLockRA.{g+1})))) : iProp «Σ») := by
    unfold LockA.lock_inv
    infer_instance
  iintro Hpt
  iapply (sl_red (β := β)
    (LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) (n := n) bofs P γ)
    _ (h := hred)).mpr
  ileft
  iexact Hpt

private theorem lock_inv_elim {n : level} (bofs : mblock × ptrofs)
    (P : GTerm.t α n) (γ : GName) :
    GTermSem.t (β := β) n
        (LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) (n := n) bofs P γ) ⊢
      iprop((let _ : memGS «Σ» :=
          subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
        mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp)) (Vint 1)) ∨
        (let _ : memGS «Σ» :=
          subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
        mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp)) (Vint 0)) ∗
          (GTermSem.t (β := β) n P ∗
            (let _ : spinlockG «Σ» :=
              subHG_spinlockG (Γ := Γ) («Σ» := «Σ»)
                (inferInstance : spinlockG Γ.toGRA)
            own (A := SpinLockRA.{g+1}) γ
              (⟨some (Excl.excl ())⟩ : SpinLockRA.{g+1})))) := by
  have hred :
      SLRed (β := β) n
        (LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) (n := n) bofs P γ)
        (iprop((let _ : memGS «Σ» :=
            subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
          mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp)) (Vint 1)) ∨
          (let _ : memGS «Σ» :=
            subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
          mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp)) (Vint 0)) ∗
            (GTermSem.t (β := β) n P ∗
              (let _ : spinlockG «Σ» :=
                subHG_spinlockG (Γ := Γ) («Σ» := «Σ»)
                  (inferInstance : spinlockG Γ.toGRA)
              own (A := SpinLockRA.{g+1}) γ
                (⟨some (Excl.excl ())⟩ : SpinLockRA.{g+1})))) : iProp «Σ») := by
    unfold LockA.lock_inv
    infer_instance
  exact (sl_red (β := β)
    (LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) (n := n) bofs P γ)
    _ (h := hred)).mp

private theorem lock_inv_alloc (E : CoPset)
    (Hsub : (↑LockA.N_SpinLockA : CoPset) ⊆ E) {n : level}
    (bofs : mblock × ptrofs) (P : GTerm.t α n) (γ : GName) :
    GTermSem.t (β := β) n
        (LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) (n := n) bofs P γ) ⊢
      iprop(=|n + 1,E|={E,E}=>
        inv «Σ» α LockA.N_SpinLockA
          (LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) (n := n) bofs P γ)) := by
  exact inv_alloc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (p := LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) (n := n) bofs P γ)
    (m := n + 1) (E := E) (Ew := E) (N := LockA.N_SpinLockA)
    (Nat.lt_succ_self n) Hsub

private theorem wsim_inv_open [STATE : stateGS «Σ»]
    {Rs : Type u} {Rt : Type r}
    (m : Nat) (E : CoPset) (N : Namespace) {n : Nat} (p : GTerm.t α n)
    (Hlt : n < m) (HsubN : (↑N : CoPset) ⊆ E)
    (fl_src fl_tgt : GMap fname (Option (fbody.{g+1} «Σ»)))
    (Ist : iProp «Σ») (grel : isim_rel.{g+1,u,r} «Σ»)
    (RR : retr_type.{g+1,u,r} «Σ» Rs Rt) (ps pt : Bool)
    (i_src : itree (crisE.{g+1} «Σ») Rs)
    (i_tgt : itree (crisE.{g+1} «Σ») Rt) :
    iprop(inv «Σ» α N p ∗
      (GTermSem.t (β := β) n p -∗
        (GTermSem.t (β := β) n p -∗
          =|m,E|={E \ (↑N : CoPset),E}=> True) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist
          (E, E \ (↑N : CoPset)) grel Rs Rt RR ps pt
          i_src i_tgt)) ⊢
      wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist
        (E, E) grel Rs Rt RR ps pt i_src i_tgt := by
  iintro H
  icases H with ⟨Hinv, HK⟩
  iapply (wsim_fupd (Γ := Γ) (α := α) (β := β)
    (m := m) (Ew := E) (E1 := E \ (↑N : CoPset)) (E2 := E))
  ihave Hacc := inv_acc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (m := m) N p E E Hlt HsubN (by intro x hx; exact hx) $$ Hinv
  iapply (uPred_fupd_mono (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    m E E (E \ (↑N : CoPset))
    (P := iprop((GTermSem.t (β := β) n p ∗
        (GTermSem.t (β := β) n p -∗
          =|m,E|={E \ (↑N : CoPset),E}=> True)) ∗
      (GTermSem.t (β := β) n p -∗
        (GTermSem.t (β := β) n p -∗
          =|m,E|={E \ (↑N : CoPset),E}=> True) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist
          (E, E \ (↑N : CoPset)) grel Rs Rt RR ps pt
          i_src i_tgt)))
    (Q := wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist
      (E, E \ (↑N : CoPset)) grel Rs Rt RR ps pt
      i_src i_tgt))
  · iintro Hopened
    icases Hopened with ⟨Hbody, HKcont⟩
    icases Hbody with ⟨Hleft, Hright⟩
    ispecialize HKcont $$ [$Hleft]
    iapply HKcont $$ [$Hright]
  · iapply (uPred_fupd_frame_r (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      m E E (E \ (↑N : CoPset))
      (P := iprop(GTermSem.t (β := β) n p ∗
        (GTermSem.t (β := β) n p -∗
          =|m,E|={E \ (↑N : CoPset),E}=> True)))
      (R := iprop(GTermSem.t (β := β) n p -∗
        (GTermSem.t (β := β) n p -∗
          =|m,E|={E \ (↑N : CoPset),E}=> True) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist
          (E, E \ (↑N : CoPset)) grel Rs Rt RR ps pt
          i_src i_tgt)))
    isplitl [Hacc]
    · iexact Hacc
    · iexact HK

local instance cProgNormS_spinlock_sandbox_trans_bind
    (msk : emask.{g+1} «Σ») (sp : specmap.{g+1} «Σ») {R : Type r} {S : Type s}
    (itr : itree (crisE.{g+1} «Σ») R)
    (ktr : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormS (SB.sandbox msk
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ITree.bind itr ktr)))
      (ITree.bind (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp itr))
        (fun x => SB.sandbox msk
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x)))) where
  eq := by
    rw [SRed.bind, SBRed.bind]

local instance cProgNormT_spinlock_sandbox_trans_bind
    (msk : emask.{g+1} «Σ») (sp : specmap.{g+1} «Σ») {R : Type r} {S : Type s}
    (itr : itree (crisE.{g+1} «Σ») R)
    (ktr : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormT (SB.sandbox msk
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ITree.bind itr ktr)))
      (ITree.bind (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp itr))
        (fun x => SB.sandbox msk
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x)))) where
  eq := by
    rw [SRed.bind, SBRed.bind]

local instance cProgNormT_spinlock_hoare_call_option_none
    (fspo : Option (fspec_rel.{g+1} «Σ»)) (omsk : Option (emask.{g+1} «Σ»))
    (fn : String) (arg : Any.t.{g+1}) [h : COptionNorm fspo none] :
    CProgNormT
      (SModTr.HoareCall («Σ» := «Σ») fspo omsk fn arg)
      (SModTr.triggerCall («Σ» := «Σ») fn arg) where
  eq := by
    rw [h.eq]
    rfl

local instance (priority := default + 20)
    cProgNormT_spinlock_sandbox_trans_unwrapU_option_some
    (msk : emask.{g+1} «Σ») (sp : specmap.{g+1} «Σ») {X : Type u}
    (mx : Option X) (x : X) [h : COptionNorm mx (some x)] :
    CProgNormT
      (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (unwrapU (E := crisE.{g+1} «Σ») mx)))
      (Ret (E := crisE.{g+1} «Σ») x) where
  eq := by
    rw [h.eq, unwrapU_unwrapUK, SRed.unwrapUK, SBRed.unwrapUK]
    simp [unwrapUK, SRed.ret, SBRed.ret]

local instance (priority := default + 20)
    cProgNormT_spinlock_bind_sandbox_trans_unwrapU_option_some
    (msk : emask.{g+1} «Σ») (sp : specmap.{g+1} «Σ») {X : Type u} {R : Type r}
    (mx : Option X) (x : X) (ktr : X → itree (crisE.{g+1} «Σ») R)
    [h : COptionNorm mx (some x)] :
    CProgNormT
      (ITree.bind
        (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
          (unwrapU (E := crisE.{g+1} «Σ») mx))) ktr)
      (ktr x) where
  eq := by
    rw [h.eq, unwrapU_unwrapUK, SRed.unwrapUK, SBRed.unwrapUK]
    simp [unwrapUK, SRed.ret, SBRed.ret, itreeS.bind_ret_l]

local instance cProgNormS_spinlock_sandbox_trans_unwrapU_option_none
    (msk : emask.{g+1} «Σ») (sp : specmap.{g+1} «Σ») {X : Type u}
    (mx : Option X) [h : COptionNorm mx none] :
    CProgNormS
      (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (unwrapU (E := crisE.{g+1} «Σ») mx)))
      (impossibleU (E := crisE.{g+1} «Σ») (A := X)) where
  eq := by
    rw [h.eq, unwrapU_unwrapUK, SRed.unwrapUK, SBRed.unwrapUK]
    rfl

local instance cProgNormS_spinlock_sandbox_trans_impossibleU
    (msk : emask.{g+1} «Σ») (sp : specmap.{g+1} «Σ») {X : Type u} :
    CProgNormS
      (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (impossibleU (E := crisE.{g+1} «Σ») (A := X))))
      (impossibleU (E := crisE.{g+1} «Σ») (A := X)) where
  eq := by
    have hSMod :
        SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (impossibleU (E := crisE.{g+1} «Σ») (A := X)) =
          impossibleU (E := crisE.{g+1} «Σ») (A := X) := by
      unfold impossibleU
      rw [SRed.bind]
      rw [SRed.core]
      apply congrArg (fun k => ITree.bind
        (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
          (EventProp.{g+1} False) (coreE.Take (EventProp.{g+1} False))) k)
      funext h
      exact False.elim h.down.down
    rw [hSMod]
    unfold impossibleU
    rw [bind_trigger_vis]
    unfold itreeS.vis
    rw [SBRed.vis]
    simp [SB.msk_default, subevent_core_cris_eq]
    congr
    funext v
    exact False.elim v.down.down

local instance cProgNormS_spinlock_bind_sandbox_trans_unwrapU_option_none
    (msk : emask.{g+1} «Σ») (sp : specmap.{g+1} «Σ») {X : Type u} {R : Type r}
    (mx : Option X) (ktr : X → itree (crisE.{g+1} «Σ») R)
    [h : COptionNorm mx none] :
    CProgNormS
      (ITree.bind
        (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
          (unwrapU (E := crisE.{g+1} «Σ») mx))) ktr)
      (msim_take_src (X := EventProp.{g+1} False)
        (fun v : EventProp.{g+1} False => False.elim v.down.down)) where
  eq := by
    rw [h.eq, unwrapU_unwrapUK, SRed.unwrapUK, SBRed.unwrapUK]
    change
      ITree.bind (impossibleU (E := crisE.{g+1} «Σ») (A := X)) ktr =
        msim_take_src (X := EventProp.{g+1} False)
          (fun v : EventProp.{g+1} False => False.elim v.down.down)
    rw [impossibleU_bind]
    unfold impossibleU msim_take_src
    rfl

local instance cProgNormS_spinlock_bind_impossibleU
    {X : Type u} {R : Type r} (ktr : X → itree (crisE.{g+1} «Σ») R) :
    CProgNormS (ITree.bind (impossibleU (E := crisE.{g+1} «Σ») (A := X)) ktr)
      (msim_take_src (X := EventProp.{g+1} False)
        (fun v : EventProp.{g+1} False => False.elim v.down.down)) where
  eq := by
    rw [impossibleU_bind]
    unfold impossibleU msim_take_src
    rfl

@[rocq_alias LockIA.newlock_simF]
theorem newlock_simF (E : CoPset) (_Hsub : (↑LockA.N_SpinLockA : CoPset) ⊆ E)
    (sp_user sp : specmap.{g+1} «Σ»)
    (_SchInSp : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user E ⊆ sp) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) E sp)
      (Kt := MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) sp)
      (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) E sp)
      (fname.funid (fn_name SpinLockHdr.newlock.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %STATE %WFS %WFT %fs %Hfs
  have HfindS := lookup_fnsems_r2
    (m1 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) E sp)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp)
    (k := fname.funid (fn_name SpinLockHdr.newlock.{g+1}))
    (v := some (msk_scp LockA.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (fspec_to_rel
          (LockA.newlock_spec (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) E)),
          cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.newlock.{g+1}
            (LockA.newlock («Σ» := «Σ»)))))
    (spinLockA_fnsems_lookup_newlock (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) E sp)
    (memA_fnsems_lookup_spinlock_newlock_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) sp)
  rw [sandbox_fnsemmap_lookup, HfindS] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (msk_real (msk_scp CRIS.SpinLockI.scopes msk_true),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (none,
          cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.newlock.{g+1}
            (CRIS.SpinLockI.newlock («Σ» := «Σ»)))))
  isplitl []
  · ipure_intro
    have HfindT := lookup_fnsems_r2
      (m1 := SpinLockI (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ))
      (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) sp)
      (k := fname.funid (fn_name SpinLockHdr.newlock.{g+1}))
      (v := some (msk_real (msk_scp CRIS.SpinLockI.scopes msk_true),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none,
            cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.newlock.{g+1}
              (CRIS.SpinLockI.newlock («Σ» := «Σ»)))))
      (spinLockI_fnsems_lookup_newlock (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))
      (memA_fnsems_lookup_spinlock_newlock_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) sp)
    rw [sandbox_fnsemmap_lookup, HfindT]
    rfl
  iunfold isim_fsem
  imodintro
  iintro %arg IST
  iapply wsim_isim
  unfold SB.sandbox_body
  dsimp only [Prod.fst, Prod.snd]
  unfold SModTr.trans_fnsem SModTr.HoareFun
  try unfold fsp_some
  dsimp only
  try unfold SModTr.takeFSpec
  try unfold SModTr.takeAny
  try unfold SModTr.chooseAny
  try unfold SModTr.triggerAssume
  try unfold SModTr.triggerGuarantee
  unfold cfunU
  try dsimp only
  unfold CRIS.SpinLockI.newlock LockA.newlock
  cStepsS
  iintro %x
  rcases x with ⟨⟨stid, mtid⟩, n, P⟩
  cStepsS
  iintro %varg
  cStepsS
  iintro ASM
  iunfold LockA.newlock_spec, SchA.fspec_sch, fspec_winv, fspec_simple,
    fspec_mk in ASM
  icases ASM with ⟨WINV, ASM⟩
  icases ASM with ⟨Htid, ASM2⟩
  icases ASM2 with ⟨%Hvarg, HP⟩
  subst varg
  cases Harg : Any.downcast (T := List val.{g+1}) arg with
  | none =>
      letI : COptionNorm (Any.downcast (T := List val.{g+1}) arg)
          (none : Option (List val.{g+1})) := ⟨Harg⟩
      cStepsS
      simp [unwrapU, impossibleU_bind]
      iintro %bad
      exact False.elim bad.down.down
  | some args =>
      letI : COptionNorm (Any.downcast (T := List val.{g+1}) arg) (some args) :=
        ⟨Harg⟩
      cStepsS
      cStepsT
      cNormS
      cNormT
      have HYieldSpBase :
          PartialMap.get? (SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) sp_user E).1
            (fname.funid (fn_name SchHdr.yield.{g})) =
            some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) E)) := by
        unfold SchA.sp
        rw [Iris.Std.LawfulPartialMap.ofList_cons]
        rw [Iris.Std.lookup_insert_ne (by decide)]
        rw [Iris.Std.LawfulPartialMap.ofList_cons]
        rw [Iris.Std.lookup_insert_ne (by decide)]
        rw [Iris.Std.LawfulPartialMap.ofList_cons]
        rw [Iris.Std.lookup_insert]
      have HYieldSp :
          PartialMap.get? sp.1 (fname.funid (fn_name SchHdr.yield.{g})) =
            fsp_some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) E)) := by
        exact _SchInSp.1 _ _ HYieldSpBase
      have HNoYieldSpecT :
          PartialMap.get? (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
            (fname.funid (fn_name SchHdr.yield.{g})) = none := by
        exact Iris.Std.lookup_empty
      iapply (wsim_init_winv (Γ := Γ) (α := α) (β := β)
        (Ew := ∅) (E := ∅) (Ew' := E) (E' := E))
      isplitl [WINV]
      · iexact WINV
      · rw [Iris.Std.LawfulSet.union_empty_left]
        iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) (Es := E) (g := ibot) (mtid := mtid) (stid := stid))
        · exact HYieldSp
        · exact HNoYieldSpecT
        · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
        · isplitl [IST]
          · iexact IST
          · isplitl [Htid]
            · iexact Htid
            · iintro IST
              iintro Htid
              cStepsT
              have HNoMemAllocSpecT :
                  PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                    (fname.funid (fn_name MemHdr.alloc.{g+1})) = none := by
                change PartialMap.get?
                  (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
                  (fname.funid (fn_name MemHdr.alloc.{g+1})) = none
                exact Iris.Std.lookup_empty
              letI : COptionNorm
                  (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                    (fname.funid (fn_name MemHdr.alloc.{g+1}))) none := ⟨HNoMemAllocSpecT⟩
              letI : memGS «Σ» :=
                subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
              simp [HNoMemAllocSpecT]
              letI cMaskPassAlloc :
                  CMaskPass
                    (msk_real (msk_scp CRIS.SpinLockI.scopes (msk_true («Σ» := «Σ»))))
                    (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                      Any.t.{g+1}
                      (callE.Call (fn_name MemHdr.alloc.{g+1})
                        ((([Vint (Int.ofNat 1)] : List val.{g+1})↑) : Any.t.{g+1}))) :=
                { eq := by
                    simp [msk_real, msk_scp, msk_true, CRIS.SpinLockI.scopes,
                      subevent_call_cris_eq] }
              cNormT
              iapply (MemTactics.wsim_mem_alloc (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ) (sp := sp) (sz := 1)
                (msk := CRIS.MemA.mask («Σ» := «Σ»)))
              · have Hfind := lookup_fnsems_l2
                  (m1 := SpinLockI (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ))
                  (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) sp)
                  (k := fname.funid (fn_name MemHdr.alloc.{g+1}))
                  (v := some (CRIS.MemA.mask («Σ» := «Σ»),
                    SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
                      (fsp_some (fspec_to_rel (CRIS.MemA.alloc («Σ» := «Σ»))),
                        fbody_trivial)))
                  (spinLockI_fnsems_lookup_mem_alloc_none (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β) (τ := τ))
                  (memA_fnsems_lookup_alloc (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) sp)
                rw [sandbox_fnsemmap_lookup, Hfind]
                rfl
              · exact memA_mask_img («Σ» := «Σ»)
              · exact mem_alloc_one_size
              · iintro %blk
                iintro Hpts
                simp [Any.upcast_downcast]
                cStepsT
                cNormT
                iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ) (Es := E) (g := ibot) (mtid := mtid)
                  (stid := stid))
                · exact HYieldSp
                · exact HNoYieldSpecT
                · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
                · isplitl [IST]
                  · iexact IST
                  · isplitl [Htid]
                    · iexact Htid
                    · iintro IST
                      iintro Htid
                      cStepsT
                      have HNoMemStoreSpecT :
                          PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                            (fname.funid (fn_name MemHdr.store.{g+1})) = none := by
                        change PartialMap.get?
                          (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
                          (fname.funid (fn_name MemHdr.store.{g+1})) = none
                        exact Iris.Std.lookup_empty
                      letI : COptionNorm
                          (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                            (fname.funid (fn_name MemHdr.store.{g+1}))) none :=
                        ⟨HNoMemStoreSpecT⟩
                      simp [HNoMemStoreSpecT]
                      letI cMaskPassStore :
                          CMaskPass
                            (msk_real (msk_scp CRIS.SpinLockI.scopes
                              (msk_true («Σ» := «Σ»))))
                            (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                              Any.t.{g+1}
                              (callE.Call (fn_name MemHdr.store.{g+1})
                                ((([Vptr (blk, 0), Vint 0] : List val.{g+1})↑) :
                                  Any.t.{g+1}))) :=
                        { eq := by
                            simp [msk_real, msk_scp, msk_true, CRIS.SpinLockI.scopes,
                              subevent_call_cris_eq] }
                      cNormT
                      cNormT
                      have HfindStore :
                          PartialMap.get?
                              (sandbox_fnsemmap (Mod.fnsems
                                (MI (Γ := Γ) («Σ» := «Σ»)
                                  (α := α) (β := β) (τ := τ) sp)))
                              (fname.funid (fn_name MemHdr.store.{g+1})) =
                            some (some (SB.sandbox_body
                              (CRIS.MemA.mask («Σ» := «Σ»),
                                SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
                                  (fsp_some (fspec_to_rel
                                    (CRIS.MemA.store («Σ» := «Σ»))),
                                    fbody_trivial)))) := by
                        have Hfind := lookup_fnsems_l2
                          (m1 := SpinLockI (Γ := Γ) («Σ» := «Σ») (α := α)
                            (β := β) (τ := τ))
                          (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
                            (β := β) (τ := τ) sp)
                          (k := fname.funid (fn_name MemHdr.store.{g+1}))
                          (v := some (CRIS.MemA.mask («Σ» := «Σ»),
                            SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
                              (fsp_some (fspec_to_rel (CRIS.MemA.store («Σ» := «Σ»))),
                                fbody_trivial)))
                          (spinLockI_fnsems_lookup_mem_store_none (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (τ := τ))
                          (memA_fnsems_lookup_store (Γ := Γ) («Σ» := «Σ») (α := α)
                            (β := β) (τ := τ) sp)
                        rw [sandbox_fnsemmap_lookup, Hfind]
                        rfl
                      ihave Hpt :
                          mem_points_to_singleton («Σ» := «Σ») (blk, 0)
                            (DFrac.own (1 : Qp)) Vundef $$ [Hpts]
                      ·
                        iapply (mem_points_to_singleton_of_singleton («Σ» := «Σ»)
                          (loc := (blk, 0))
                          (q := DFrac.own (1 : Qp)) (v := Vundef))
                        iexact Hpts
                      iapply (MemTactics.wsim_mem_store (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) (τ := τ)
                        (fl_s := sandbox_fnsemmap (Mod.fnsems
                          (MA (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (τ := τ) E sp)))
                        (fl_t := sandbox_fnsemmap (Mod.fnsems
                          (MI (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (τ := τ) sp)))
                        (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α)
                          (β := β) (τ := τ) E sp STATE)
                        (RR := ist_with_eq (IstFull (Γ := Γ) («Σ» := «Σ»)
                          (α := α) (β := β) (τ := τ) E sp STATE))
                        (ps := true) (pt := true) (sp := sp)
                        (b := blk) (ofs := 0) (v := Vint 0) (v' := Vundef)
                        (k_s := _) (k_t := _)
                        (E1 := E) (E2 := E) (grel := ibot)
                        (msk := CRIS.MemA.mask («Σ» := «Σ»))
                        HfindStore (memA_mask_img («Σ» := «Σ»))) $$ Hpt [-]
                      iintro Hpts0
                      cNormT
                      iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ») (α := α)
                        (β := β) (τ := τ) (Es := E) (g := ibot) (mtid := mtid)
                        (stid := stid))
                      · exact HYieldSp
                      · exact HNoYieldSpecT
                      · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
                      · isplitl [IST]
                        · iexact IST
                        · isplitl [Htid]
                          · iexact Htid
                          · iintro IST
                            iintro Htid
                            iapply wsim_yield_src
                            let vl : val.{g+1} := Vptr (blk, 0)
                            let ret : Any.t.{g+1} := ((vl : val.{g+1})↑)
                            cForceS (ULift.up vl)
                            cForceS ret
                            cNormT
                            letI : spinlockG «Σ» :=
                              subHG_spinlockG (Γ := Γ) («Σ» := «Σ»)
                                (inferInstance : spinlockG Γ.toGRA)
                            imod (own_alloc («Σ» := «Σ»)
                              (A := SpinLockRA.{g+1})
                              (a := (⟨some (Excl.excl ())⟩ : SpinLockRA.{g+1}))
                              (by trivial)) as (γ) Htok
                            ihave HlockBody : GTermSem.t (β := β) n
                                (LockA.lock_inv (Γ := Γ) («Σ» := «Σ»)
                                  (α := α) (β := β) (τ := τ) (n := n)
                                  (blk, 0) P γ) $$ [Hpts0 HP Htok]
                            · iapply (lock_inv_unlocked_intro (Γ := Γ)
                                («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                                (n := n) (blk, 0) P γ)
                              isplitl [Hpts0]
                              · iexact Hpts0
                              · isplitl [HP]
                                · iexact HP
                                · iexact Htok
                            imod (lock_inv_alloc (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (τ := τ) E _Hsub
                              (n := n) (blk, 0) P γ) $$ HlockBody with Hinv
                            dsimp [LockA.newlock_spec, SchA.fspec_sch]
                            iapply (wsim_guarantee_src_WP (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β)
                              (fl_s := sandbox_fnsemmap (Mod.fnsems
                                (MA (Γ := Γ) («Σ» := «Σ») (α := α)
                                  (β := β) (τ := τ) E sp)))
                              (fl_t := sandbox_fnsemmap (Mod.fnsems
                                (MI (Γ := Γ) («Σ» := «Σ») (α := α)
                                  (β := β) (τ := τ) sp)))
                              (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α)
                                (β := β) (τ := τ) E sp STATE)
                              (R_s := Any.t.{g+1}) (R_t := Any.t.{g+1})
                              (g := ibot)
                              (RR := ist_with_eq (IstFull (Γ := Γ) («Σ» := «Σ»)
                                (α := α) (β := β) (τ := τ) E sp STATE))
                              (ps := true) (pt := true)
                              (k_s := _) (i_t := _) (Ew := E) (E := E))
                            · intro x hx
                              exact hx
                            · intro x hx
                              exact hx
                            isplitl [Htid Hinv]
                            · dsimp [WP_remainder, WP.remainder,
                                fspec_winv_postcond, fspec_winv, fspec_mk,
                                fspec_simple, vl, ret]
                              isplitl [Htid]
                              · iexact Htid
                              · isplitl []
                                · ipure_intro
                                  rfl
                                · iexists vl
                                  iexists γ
                                  isplitl []
                                  · ipure_intro
                                    rfl
                                  · iunfold LockA.is_lock
                                    iexists (blk, 0)
                                    isplitl []
                                    · ipure_intro
                                      rfl
                                    · iexact Hinv
                            · cNormS
                              iapply wsim_ret
                              iunfold ist_with_eq
                              isplitl []
                              · ipure_intro
                                rfl
                              · iexact IST

@[rocq_alias LockIA.acquire_simF]
theorem acquire_simF (E : CoPset) (_Hsub : (↑LockA.N_SpinLockA : CoPset) ⊆ E)
    (sp_user sp : specmap.{g+1} «Σ»)
    (_SchInSp : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user E ⊆ sp) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) E sp)
      (Kt := MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) sp)
      (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) E sp)
      (fname.funid (fn_name SpinLockHdr.acquire.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %STATE %WFS %WFT %fs %Hfs
  have HfindS := lookup_fnsems_r2
    (m1 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) E sp)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp)
    (k := fname.funid (fn_name SpinLockHdr.acquire.{g+1}))
    (v := some (msk_scp LockA.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (fspec_to_rel
          (LockA.acquire_spec (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) E)),
          cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.acquire.{g+1}
            (LockA.acquire («Σ» := «Σ»)))))
    (spinLockA_fnsems_lookup_acquire (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) E sp)
    (memA_fnsems_lookup_spinlock_acquire_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) sp)
  rw [sandbox_fnsemmap_lookup, HfindS] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (msk_real (msk_scp CRIS.SpinLockI.scopes msk_true),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (none,
          cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.acquire.{g+1}
            (CRIS.SpinLockI.acquire («Σ» := «Σ»)))))
  isplitl []
  · ipure_intro
    have HfindT := lookup_fnsems_r2
      (m1 := SpinLockI (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ))
      (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) sp)
      (k := fname.funid (fn_name SpinLockHdr.acquire.{g+1}))
      (v := some (msk_real (msk_scp CRIS.SpinLockI.scopes msk_true),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none,
            cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.acquire.{g+1}
              (CRIS.SpinLockI.acquire («Σ» := «Σ»)))))
      (spinLockI_fnsems_lookup_acquire (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))
      (memA_fnsems_lookup_spinlock_acquire_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) sp)
    rw [sandbox_fnsemmap_lookup, HfindT]
    rfl
  iunfold isim_fsem
  imodintro
  iintro %arg IST
  iapply wsim_isim
  unfold SB.sandbox_body
  dsimp only [Prod.fst, Prod.snd]
  unfold SModTr.trans_fnsem SModTr.HoareFun
  try unfold fsp_some
  dsimp only
  try unfold SModTr.takeFSpec
  try unfold SModTr.takeAny
  try unfold SModTr.chooseAny
  try unfold SModTr.triggerAssume
  try unfold SModTr.triggerGuarantee
  unfold cfunU
  try dsimp only
  cNormS
  cNormT
  unfold CRIS.SpinLockI.acquire LockA.acquire
  cStepsS
  iintro %x
  rcases x with ⟨⟨stid, mtid⟩, γ, vlk, n, P⟩
  cStepsS
  iintro %varg
  cStepsS
  iintro ASM
  iunfold LockA.acquire_spec, SchA.fspec_sch, fspec_winv, fspec_simple,
    fspec_mk in ASM
  icases ASM with ⟨WINV, ASM⟩
  icases ASM with ⟨Htid, ASM⟩
  icases ASM with ⟨%Hvarg, ASM⟩
  icases ASM with ⟨%HargSpec, Hlock⟩
  iunfold LockA.is_lock in Hlock
  icases Hlock as (bofs) ⟨%Hvlk, #HlockInv⟩
  rcases bofs with ⟨blk, ofs⟩
  dsimp at Hvlk HargSpec
  subst vlk
  subst varg
  subst arg
  cStepsT
  cStepsS
  iapply wsim_reset
  cCoind CIH g' LEg with (blk ofs)
  istart
  iintro Hloop
  icases Hloop with ⟨Hloop, #HlockInv⟩
  icases Hloop with ⟨Hloop, Htid⟩
  icases Hloop with ⟨HIST, WINV⟩
  rw [unfold_iterC]
  cStepsT
  have HYieldSpBase :
      PartialMap.get? (SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) sp_user E).1
        (fname.funid (fn_name SchHdr.yield.{g})) =
        some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) E)) := by
    unfold SchA.sp
    rw [Iris.Std.LawfulPartialMap.ofList_cons]
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.LawfulPartialMap.ofList_cons]
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.LawfulPartialMap.ofList_cons]
    rw [Iris.Std.lookup_insert]
  have HYieldSp :
      PartialMap.get? sp.1 (fname.funid (fn_name SchHdr.yield.{g})) =
        fsp_some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) E)) := by
    exact _SchInSp.1 _ _ HYieldSpBase
  have HNoYieldSpecT :
      PartialMap.get? (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
        (fname.funid (fn_name SchHdr.yield.{g})) = none := by
    exact Iris.Std.lookup_empty
  iapply (wsim_init_winv (Γ := Γ) (α := α) (β := β)
    (Ew := ∅) (E := ∅) (Ew' := E) (E' := E))
  isplitl [WINV]
  · iexact WINV
  · rw [Iris.Std.LawfulSet.union_empty_left]
    iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) (Es := E) (g := g') (mtid := mtid) (stid := stid))
    · exact HYieldSp
    · exact HNoYieldSpecT
    · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
    · isplitl [HIST]
      · iexact HIST
      · isplitl [Htid]
        · iexact Htid
        · iintro HIST
          iintro Htid
          iapply (wsim_inv_open (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (m := n + 1) (E := E) (N := LockA.N_SpinLockA)
            (p := LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) (n := n) (blk, ofs) P γ)
            (Hlt := by omega) (HsubN := _Hsub))
          isplitl [HlockInv]
          · iexact HlockInv
          · iintro I
            iintro Hcl
            ihave Ibody := lock_inv_elim (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) (bofs := (blk, ofs)) (P := P) (γ := γ) $$ I
            icases Ibody with (FAIL | SUCC)
            · letI : memGS «Σ» :=
                subHG_memGS (Γ := Γ) («Σ» := «Σ»)
                  (inferInstance : memGS Γ.toGRA)
              cStepsT
              have HNoMemCasSpecT :
                  PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                    (fname.funid (fn_name MemHdr.cas.{g+1})) = none := by
                change PartialMap.get?
                  (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
                  (fname.funid (fn_name MemHdr.cas.{g+1})) = none
                exact Iris.Std.lookup_empty
              letI : COptionNorm
                  (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                    (fname.funid (fn_name MemHdr.cas.{g+1}))) none :=
                ⟨HNoMemCasSpecT⟩
              simp [HNoMemCasSpecT]
              letI cMaskPassCas :
                  CMaskPass
                    (msk_real (msk_scp CRIS.SpinLockI.scopes
                      (msk_true («Σ» := «Σ»))))
                    (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                      Any.t.{g+1}
                      (callE.Call (fn_name MemHdr.cas.{g+1})
                        ((([Vptr (blk, ofs), Vint 0, Vint 1] : List val.{g+1})↑) :
                          Any.t.{g+1}))) :=
                { eq := by
                    simp [msk_real, msk_scp, msk_true, CRIS.SpinLockI.scopes,
                      subevent_call_cris_eq] }
              cNormT
              cNormT
              have HfindCas := mi_fl_tgt_lookup_mem_cas (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ) sp
              iapply (MemTactics.wsim_mem_cas (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ)
                (fl_s := sandbox_fnsemmap (Mod.fnsems
                  (MA (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) E sp)))
                (fl_t := sandbox_fnsemmap (Mod.fnsems
                  (MI (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) sp)))
                (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ) E sp STATE)
                (RR := ist_with_eq (IstFull (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β) (τ := τ) E sp STATE))
                (ps := true) (pt := true) (sp := sp) (b := blk) (ofs := ofs)
                (v := Vint 1) (v_old := Vint 0) (v_new := Vint 1)
                (succ := 0) (E := (emp : iProp «Σ»)) (k_s := _) (k_t := _)
                (E1 := E) (E2 := E \ (↑LockA.N_SpinLockA : CoPset))
                (grel := g') (msk := CRIS.MemA.mask («Σ» := «Σ»))
                HfindCas (memA_mask_img («Σ» := «Σ»))
                (by simp [CRIS.MemA.compare_val])) $$ FAIL
              · iemp_intro
              · iintro _
                iintro !>
                iexists (1 : Qp)
                iexists (1 : Qp)
                iexists (Vundef : val.{g+1})
                iexists (Vundef : val.{g+1})
                unfold CRIS.MemA.val_r
                dsimp
                isplit
                · ipure_intro
                  trivial
                · isplit
                  · ipure_intro
                    trivial
                  · iintro _
                    iintro !>
                    iemp_intro
              · iintro HptNew
                iintro _
                ieval (simp) in HptNew
                ihave HlockBody : GTermSem.t (β := β) n
                    (LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α)
                      (β := β) (τ := τ) (n := n) (blk, ofs) P γ) $$ [HptNew]
                · iapply (lock_inv_locked_intro (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β) (τ := τ) (n := n)
                    (bofs := (blk, ofs)) (P := P) (γ := γ))
                  iexact HptNew
                ihave Hclosed := Hcl $$ HlockBody
                imod Hclosed
                cNormT
                iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β) (τ := τ) (Es := E) (g := g')
                  (mtid := mtid) (stid := stid))
                · exact HYieldSp
                · exact HNoYieldSpecT
                · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
                · isplitl [HIST]
                  · iexact HIST
                  · isplitl [Htid]
                    · iexact Htid
                    · iintro HIST
                      iintro Htid
                      letI hArgs : COptionNorm
                          (pargs [Tint] [Vint 1])
                          (some (ULift.up 1)) := ⟨rfl⟩
                      cNormT
                      cNormT
                      rw [hArgs.eq]
                      simp [SRed.ret, itreeS.bind_ret_l]
                      cNormT
                      iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) (τ := τ) (Es := E) (g := g')
                        (mtid := mtid) (stid := stid))
                      · exact HYieldSp
                      · exact HNoYieldSpecT
                      · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
                      · isplitl [HIST]
                        · iexact HIST
                        · isplitl [Htid]
                          · iexact Htid
                          · iintro HIST
                            iintro Htid
                            simp only [ITree.on_left]
                            have CIHloop := CIH blk ofs
                            simp [SRed.ret, itreeS.bind_ret_l] at CIHloop
                            iapply wsim_progress
                            iintro HCURR
                            ihave HSPLIT := (winv_split_empty (Γ := Γ)
                              (α := α) (β := β) (E, E)) $$ HCURR
                            icases HSPLIT with ⟨HCURR, HEMPTY⟩
                            iapply CIHloop
                            isplitl [HIST HCURR Htid HlockInv]
                            · isplitl [HIST HCURR Htid]
                              · isplitl [HIST HCURR]
                                · isplitl [HIST]
                                  · iexact HIST
                                  · iexact HCURR
                                · iexact Htid
                              · iexact HlockInv
                            · iexact HEMPTY
            · icases SUCC with ⟨Hpt, SUCC⟩
              icases SUCC with ⟨HQ, Htok⟩
              letI : memGS «Σ» :=
                subHG_memGS (Γ := Γ) («Σ» := «Σ»)
                  (inferInstance : memGS Γ.toGRA)
              cStepsT
              have HNoMemCasSpecT :
                  PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                    (fname.funid (fn_name MemHdr.cas.{g+1})) = none := by
                change PartialMap.get?
                  (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
                  (fname.funid (fn_name MemHdr.cas.{g+1})) = none
                exact Iris.Std.lookup_empty
              letI : COptionNorm
                  (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                    (fname.funid (fn_name MemHdr.cas.{g+1}))) none :=
                ⟨HNoMemCasSpecT⟩
              simp [HNoMemCasSpecT]
              letI cMaskPassCas :
                  CMaskPass
                    (msk_real (msk_scp CRIS.SpinLockI.scopes
                      (msk_true («Σ» := «Σ»))))
                    (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                      Any.t.{g+1}
                      (callE.Call (fn_name MemHdr.cas.{g+1})
                        ((([Vptr (blk, ofs), Vint 0, Vint 1] : List val.{g+1})↑) :
                          Any.t.{g+1}))) :=
                { eq := by
                    simp [msk_real, msk_scp, msk_true, CRIS.SpinLockI.scopes,
                      subevent_call_cris_eq] }
              cNormT
              cNormT
              have HfindCas := mi_fl_tgt_lookup_mem_cas (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ) sp
              iapply (MemTactics.wsim_mem_cas (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ)
                (fl_s := sandbox_fnsemmap (Mod.fnsems
                  (MA (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) E sp)))
                (fl_t := sandbox_fnsemmap (Mod.fnsems
                  (MI (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) sp)))
                (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ) E sp STATE)
                (RR := ist_with_eq (IstFull (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β) (τ := τ) E sp STATE))
                (ps := true) (pt := true) (sp := sp) (b := blk) (ofs := ofs)
                (v := Vint 0) (v_old := Vint 0) (v_new := Vint 1)
                (succ := 1) (E := (emp : iProp «Σ»)) (k_s := _) (k_t := _)
                (E1 := E) (E2 := E \ (↑LockA.N_SpinLockA : CoPset))
                (grel := g') (msk := CRIS.MemA.mask («Σ» := «Σ»))
                HfindCas (memA_mask_img («Σ» := «Σ»))
                (by simp [CRIS.MemA.compare_val])) $$ Hpt
              · iemp_intro
              · iintro _
                iintro !>
                iexists (1 : Qp)
                iexists (1 : Qp)
                iexists (Vundef : val.{g+1})
                iexists (Vundef : val.{g+1})
                unfold CRIS.MemA.val_r
                dsimp
                isplit
                · ipure_intro
                  trivial
                · isplit
                  · ipure_intro
                    trivial
                  · iintro _
                    iintro !>
                    iemp_intro
              · iintro HptNew
                iintro _
                ieval (simp) in HptNew
                ihave HlockBody : GTermSem.t (β := β) n
                    (LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α)
                      (β := β) (τ := τ) (n := n) (blk, ofs) P γ) $$ [HptNew]
                · iapply (lock_inv_locked_intro (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β) (τ := τ) (n := n)
                    (bofs := (blk, ofs)) (P := P) (γ := γ))
                  iexact HptNew
                ihave Hclosed := Hcl $$ HlockBody
                imod Hclosed
                cNormT
                iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β) (τ := τ) (Es := E) (g := g')
                  (mtid := mtid) (stid := stid))
                · exact HYieldSp
                · exact HNoYieldSpecT
                · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
                · isplitl [HIST]
                  · iexact HIST
                  · isplitl [Htid]
                    · iexact Htid
                    · iintro HIST
                      iintro Htid
                      letI hArgs : COptionNorm
                          (pargs [Tint] [Vint 0])
                          (some (ULift.up 0)) := ⟨rfl⟩
                      cNormT
                      cNormT
                      rw [hArgs.eq]
                      simp [SRed.ret, itreeS.bind_ret_l]
                      cNormT
                      iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) (τ := τ) (Es := E) (g := g')
                        (mtid := mtid) (stid := stid))
                      · exact HYieldSp
                      · exact HNoYieldSpecT
                      · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
                      · isplitl [HIST]
                        · iexact HIST
                        · isplitl [Htid]
                          · iexact Htid
                          · iintro HIST
                            iintro Htid
                            simp only [ITree.on_left]
                            cNormT
                            iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (τ := τ) (Es := E) (g := g')
                              (mtid := mtid) (stid := stid))
                            · exact HYieldSp
                            · exact HNoYieldSpecT
                            · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
                            · isplitl [HIST]
                              · iexact HIST
                              · isplitl [Htid]
                                · iexact Htid
                                · iintro HIST
                                  iintro Htid
                                  cNormT
                                  iapply wsim_yield_src
                                  cNormS
                                  iapply wsim_choose_src
                                  iexists (((Vundef : val.{g+1})↑) : Any.t.{g+1})
                                  cNormS
                                  dsimp [LockA.acquire_spec, SchA.fspec_sch]
                                  iapply (wsim_guarantee_src_WP (Γ := Γ)
                                    («Σ» := «Σ») (α := α) (β := β)
                                    (fl_s := sandbox_fnsemmap (Mod.fnsems
                                      (MA (Γ := Γ) («Σ» := «Σ») (α := α)
                                        (β := β) (τ := τ) E sp)))
                                    (fl_t := sandbox_fnsemmap (Mod.fnsems
                                      (MI (Γ := Γ) («Σ» := «Σ») (α := α)
                                        (β := β) (τ := τ) sp)))
                                    (Ist := IstFull (Γ := Γ) («Σ» := «Σ»)
                                      (α := α) (β := β) (τ := τ) E sp STATE)
                                    (R_s := Any.t.{g+1}) (R_t := Any.t.{g+1})
                                    (g := g')
                                    (RR := ist_with_eq (IstFull (Γ := Γ)
                                      («Σ» := «Σ») (α := α) (β := β)
                                      (τ := τ) E sp STATE))
                                    (ps := true) (pt := true)
                                    (k_s := _) (i_t := _) (Ew := E) (E := E))
                                  · intro x hx
                                    exact hx
                                  · intro x hx
                                    exact hx
                                  · isplitl [Htid Htok HQ]
                                    · dsimp [WP_remainder, WP.remainder,
                                        fspec_winv_postcond, fspec_winv,
                                        fspec_mk, fspec_simple]
                                      isplitl [Htid]
                                      · iexact Htid
                                      · isplitl []
                                        · ipure_intro
                                          rfl
                                        · isplitl []
                                          · ipure_intro
                                            rfl
                                          · isplitl [Htok]
                                            · letI : spinlockG «Σ» :=
                                                subHG_spinlockG (Γ := Γ)
                                                  («Σ» := «Σ»)
                                                  (inferInstance : spinlockG Γ.toGRA)
                                              iapply (sl_red (β := β)
                                                (LockA.token (Γ := Γ)
                                                  («Σ» := «Σ») (α := α)
                                                  (β := β) (τ := τ)
                                                  (n := n) γ)
                                                ((own (A := SpinLockRA.{g+1})
                                                  γ
                                                  (⟨some (Excl.excl ())⟩ :
                                                    SpinLockRA.{g+1})) :
                                                  iProp «Σ»)).mpr
                                              iexact Htok
                                            · iexact HQ
                                    · cNormS
                                      iapply wsim_ret
                                      iunfold ist_with_eq
                                      isplitl []
                                      · ipure_intro
                                        rfl
                                      · iexact HIST

@[rocq_alias LockIA.release_simF]
theorem release_simF (E : CoPset) (_Hsub : (↑LockA.N_SpinLockA : CoPset) ⊆ E)
    (sp_user sp : specmap.{g+1} «Σ»)
    (_SchInSp : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user E ⊆ sp) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) E sp)
      (Kt := MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) sp)
      (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) E sp)
      (fname.funid (fn_name SpinLockHdr.release.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %STATE %WFS %WFT %fs %Hfs
  have HfindS := lookup_fnsems_r2
    (m1 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) E sp)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp)
    (k := fname.funid (fn_name SpinLockHdr.release.{g+1}))
    (v := some (msk_scp LockA.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (fspec_to_rel
          (LockA.release_spec (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) E)),
          cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.release.{g+1}
            (LockA.release («Σ» := «Σ»)))))
    (spinLockA_fnsems_lookup_release (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) E sp)
    (memA_fnsems_lookup_spinlock_release_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) sp)
  rw [sandbox_fnsemmap_lookup, HfindS] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (msk_real (msk_scp CRIS.SpinLockI.scopes msk_true),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (none,
          cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.release.{g+1}
            (CRIS.SpinLockI.release («Σ» := «Σ»)))))
  isplitl []
  · ipure_intro
    have HfindT := lookup_fnsems_r2
      (m1 := SpinLockI (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ))
      (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) sp)
      (k := fname.funid (fn_name SpinLockHdr.release.{g+1}))
      (v := some (msk_real (msk_scp CRIS.SpinLockI.scopes msk_true),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none,
            cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.release.{g+1}
              (CRIS.SpinLockI.release («Σ» := «Σ»)))))
      (spinLockI_fnsems_lookup_release (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))
      (memA_fnsems_lookup_spinlock_release_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) sp)
    rw [sandbox_fnsemmap_lookup, HfindT]
    rfl
  iunfold isim_fsem
  imodintro
  iintro %arg IST
  iapply wsim_isim
  unfold SB.sandbox_body
  dsimp only [Prod.fst, Prod.snd]
  unfold SModTr.trans_fnsem SModTr.HoareFun
  try unfold fsp_some
  dsimp only
  try unfold SModTr.takeFSpec
  try unfold SModTr.takeAny
  try unfold SModTr.chooseAny
  try unfold SModTr.triggerAssume
  try unfold SModTr.triggerGuarantee
  unfold cfunU
  try dsimp only
  cNormS
  cNormT
  unfold CRIS.SpinLockI.release LockA.release
  cStepsS
  iintro %x
  rcases x with ⟨⟨stid, mtid⟩, γ, vlk, n, P⟩
  cStepsS
  iintro %varg
  cStepsS
  iintro ASM
  iunfold LockA.release_spec, SchA.fspec_sch, fspec_winv, fspec_simple,
    fspec_mk in ASM
  icases ASM with ⟨WINV, ASM⟩
  icases ASM with ⟨Htid, ASM⟩
  icases ASM with ⟨%Hvarg, ASM⟩
  icases ASM with ⟨%HargSpec, ASM⟩
  icases ASM with ⟨Hlock, ASM⟩
  icases ASM with ⟨Htok, HQ⟩
  iunfold LockA.is_lock in Hlock
  icases Hlock as (bofs) ⟨%Hvlk, #HlockInv⟩
  rcases bofs with ⟨blk, ofs⟩
  dsimp at Hvlk Hvarg HargSpec
  subst vlk
  subst varg
  subst arg
  cStepsS
  cStepsT
  letI : COptionNorm
      (Any.downcast (T := List val.{g+1})
        ((([Vptr (blk, ofs)] : List val.{g+1})↑) : Any.t.{g+1}))
      (some [Vptr (blk, ofs)]) := ⟨Any.upcast_downcast [Vptr (blk, ofs)]⟩
  cNormS
  have HYieldSpBase :
      PartialMap.get? (SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) sp_user E).1
        (fname.funid (fn_name SchHdr.yield.{g})) =
        some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) E)) := by
    unfold SchA.sp
    rw [Iris.Std.LawfulPartialMap.ofList_cons]
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.LawfulPartialMap.ofList_cons]
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.LawfulPartialMap.ofList_cons]
    rw [Iris.Std.lookup_insert]
  have HYieldSp :
      PartialMap.get? sp.1 (fname.funid (fn_name SchHdr.yield.{g})) =
        fsp_some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) E)) := by
    exact _SchInSp.1 _ _ HYieldSpBase
  have HNoYieldSpecT :
      PartialMap.get? (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
        (fname.funid (fn_name SchHdr.yield.{g})) = none := by
    exact Iris.Std.lookup_empty
  iapply (wsim_init_winv (Γ := Γ) (α := α) (β := β)
    (Ew := ∅) (E := ∅) (Ew' := E) (E' := E))
  isplitl [WINV]
  · iexact WINV
  · rw [Iris.Std.LawfulSet.union_empty_left]
    iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) (Es := E) (g := ibot) (mtid := mtid)
      (stid := stid))
    · exact HYieldSp
    · exact HNoYieldSpecT
    · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
    · isplitl [IST]
      · iexact IST
      · isplitl [Htid]
        · iexact Htid
        · iintro IST
          iintro Htid
          iapply (wsim_inv_open (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (m := n + 1) (E := E) (N := LockA.N_SpinLockA)
            (p := LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) (n := n) (blk, ofs) P γ)
            (Hlt := by omega) (HsubN := _Hsub))
          isplitl [HlockInv]
          · iexact HlockInv
          · iintro I
            iintro Hcl
            ihave Ibody := lock_inv_elim (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) (bofs := (blk, ofs)) (P := P) (γ := γ) $$ I
            icases Ibody with (LOCKED | UNLOCKED)
            · letI : memGS «Σ» :=
                subHG_memGS (Γ := Γ) («Σ» := «Σ»)
                  (inferInstance : memGS Γ.toGRA)
              cStepsT
              have HNoMemStoreSpecT :
                  PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                    (fname.funid (fn_name MemHdr.store.{g+1})) = none := by
                change PartialMap.get?
                  (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
                  (fname.funid (fn_name MemHdr.store.{g+1})) = none
                exact Iris.Std.lookup_empty
              letI : COptionNorm
                  (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                    (fname.funid (fn_name MemHdr.store.{g+1}))) none :=
                ⟨HNoMemStoreSpecT⟩
              simp [HNoMemStoreSpecT]
              letI cMaskPassStore :
                  CMaskPass
                    (msk_real (msk_scp CRIS.SpinLockI.scopes
                      (msk_true («Σ» := «Σ»))))
                    (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                      Any.t.{g+1}
                      (callE.Call (fn_name MemHdr.store.{g+1})
                        ((([Vptr (blk, ofs), Vint 0] : List val.{g+1})↑) :
                          Any.t.{g+1}))) :=
                { eq := by
                    simp [msk_real, msk_scp, msk_true, CRIS.SpinLockI.scopes,
                      subevent_call_cris_eq] }
              cNormT
              cNormT
              have HfindStore := mi_fl_tgt_lookup_mem_store (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ) sp
              iapply (MemTactics.wsim_mem_store (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ)
                (fl_s := sandbox_fnsemmap (Mod.fnsems
                  (MA (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) E sp)))
                (fl_t := sandbox_fnsemmap (Mod.fnsems
                  (MI (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) sp)))
                (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ) E sp STATE)
                (RR := ist_with_eq (IstFull (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β) (τ := τ) E sp STATE))
                (ps := true) (pt := true) (sp := sp)
                (b := blk) (ofs := ofs) (v := Vint 0) (v' := Vint 1)
                (k_s := _) (k_t := _)
                (E1 := E) (E2 := E \ (↑LockA.N_SpinLockA : CoPset))
                (grel := ibot) (msk := CRIS.MemA.mask («Σ» := «Σ»))
                HfindStore (memA_mask_img («Σ» := «Σ»))) $$ LOCKED [-]
              iintro Hpt0
              simp [Any.upcast_downcast, unwrapU, SRed.ret, SBRed.ret,
                itreeS.bind_ret_l]
              letI : spinlockG «Σ» :=
                subHG_spinlockG (Γ := Γ) («Σ» := «Σ»)
                  (inferInstance : spinlockG Γ.toGRA)
              ihave HlockBody : GTermSem.t (β := β) n
                  (LockA.lock_inv (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) (n := n) (blk, ofs) P γ) $$ [Hpt0 HQ Htok]
              ·
                iapply (lock_inv_unlocked_intro (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β) (τ := τ) (n := n) (blk, ofs) P γ)
                isplitl [Hpt0]
                · iexact Hpt0
                · isplitl [HQ]
                  · iexact HQ
                  · iapply (sl_red (β := β)
                      (LockA.token (Γ := Γ) («Σ» := «Σ») (α := α)
                        (β := β) (τ := τ) (n := n) γ)
                      ((own (A := SpinLockRA.{g+1}) γ
                        (⟨some (Excl.excl ())⟩ : SpinLockRA.{g+1})) :
                        iProp «Σ»)).mp
                    iexact Htok
              ihave Hclosed := Hcl $$ HlockBody
              imod Hclosed
              cNormT
              iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) (Es := E) (g := ibot)
                (mtid := mtid) (stid := stid))
              · exact HYieldSp
              · exact HNoYieldSpecT
              · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
              · isplitl [IST]
                · iexact IST
                · isplitl [Htid]
                  · iexact Htid
                  · iintro IST
                    iintro Htid
                    cNormT
                    iapply wsim_yield_src
                    cNormS
                    iapply wsim_choose_src
                    iexists (((Vundef : val.{g+1})↑) : Any.t.{g+1})
                    cNormS
                    dsimp [LockA.release_spec, SchA.fspec_sch]
                    iapply (wsim_guarantee_src_WP (Γ := Γ) («Σ» := «Σ»)
                      (α := α) (β := β)
                      (fl_s := sandbox_fnsemmap (Mod.fnsems
                        (MA (Γ := Γ) («Σ» := «Σ») (α := α)
                          (β := β) (τ := τ) E sp)))
                      (fl_t := sandbox_fnsemmap (Mod.fnsems
                        (MI (Γ := Γ) («Σ» := «Σ») (α := α)
                          (β := β) (τ := τ) sp)))
                      (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α)
                        (β := β) (τ := τ) E sp STATE)
                      (R_s := Any.t.{g+1}) (R_t := Any.t.{g+1})
                      (g := ibot)
                      (RR := ist_with_eq (IstFull (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) (τ := τ) E sp STATE))
                      (ps := true) (pt := true)
                      (k_s := _) (i_t := _) (Ew := E) (E := E))
                    · intro x hx
                      exact hx
                    · intro x hx
                      exact hx
                    · isplitl [Htid]
                      · dsimp [WP_remainder, WP.remainder, fspec_winv_postcond,
                          fspec_winv, fspec_mk, fspec_simple]
                        isplitl [Htid]
                        · iexact Htid
                        · ipure_intro
                          constructor <;> rfl
                      · cNormS
                        iapply wsim_ret
                        iunfold ist_with_eq
                        isplitl []
                        · ipure_intro
                          rfl
                        · iexact IST
            · icases UNLOCKED with ⟨Hpt, UNLOCKED⟩
              icases UNLOCKED with ⟨HQInv, HtokInv⟩
              ihave HtokOwn :
                  (let _ : spinlockG «Σ» :=
                    subHG_spinlockG (Γ := Γ) («Σ» := «Σ»)
                      (inferInstance : spinlockG Γ.toGRA)
                   (own (A := SpinLockRA.{g+1}) γ
                    (⟨some (Excl.excl ())⟩ : SpinLockRA.{g+1}) :
                    iProp «Σ»)) $$ [Htok]
              · iapply (sl_red (β := β)
                  (LockA.token (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) (n := n) γ)
                  (let _ : spinlockG «Σ» :=
                    subHG_spinlockG (Γ := Γ) («Σ» := «Σ»)
                      (inferInstance : spinlockG Γ.toGRA)
                   (own (A := SpinLockRA.{g+1}) γ
                    (⟨some (Excl.excl ())⟩ : SpinLockRA.{g+1}) :
                    iProp «Σ»))).mp
                iexact Htok
              letI : spinlockG «Σ» :=
                subHG_spinlockG (Γ := Γ) («Σ» := «Σ»)
                  (inferInstance : spinlockG Γ.toGRA)
              ieval (dsimp only) in HtokOwn
              ieval (dsimp only) in HtokInv
              ihave %Hv := own_valid_2 («Σ» := «Σ») γ
                (⟨some (Excl.excl ())⟩ : SpinLockRA.{g+1})
                (⟨some (Excl.excl ())⟩ : SpinLockRA.{g+1})
                $$ [HtokOwn HtokInv]
              · isplitl [HtokOwn]
                · iexact HtokOwn
                · iexact HtokInv
              change False at Hv
              exact Hv.elim

attribute [local instance_reducible] IstFull

@[rocq_alias LockIA.sim]
theorem sim (E : CoPset) (Hsub : (↑LockA.N_SpinLockA : CoPset) ⊆ E)
    (sp_user sp : specmap.{g+1} «Σ»)
    (SchInSp : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user E ⊆ sp) :
    init_cond («Σ» := «Σ») ⊢@{iProp «Σ»}
      ISim.t (Γ := Γ) (α := α) (β := β) contextuality.open
        (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) E sp)
        (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) sp)
        (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) E sp) := by
  iintro _
  iapply (ISim_reflR contextuality.open
    (SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) E sp)
    (SpinLockI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ))
    (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) sp)
    (fun _ : stateGS «Σ» => iprop(True)))
  · iunfold ISim.init_ist
    iintro %WF
    isplitl []
    · ipure_intro
      change List.Subperm LockA.scopes CRIS.SpinLockI.scopes
      exact List.Subperm.refl _
    · iintro %STATE SRC TGT
      ipure_intro
      trivial
  · iunfold ISim.sim_funs
    iintro %WF
    isplitl []
    · ipure_intro
      constructor
      · intro fn v Hv
        cases v with
        | some _ =>
            rfl
        | none =>
            by_cases Hnew :
                fname.funid (fn_name SpinLockHdr.newlock.{g+1}) = fn
            · rw [← Hnew, spinLockA_fnsems_lookup_newlock
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) E sp] at Hv
              cases Hv
            by_cases Hacq :
                fname.funid (fn_name SpinLockHdr.acquire.{g+1}) = fn
            · rw [← Hacq, spinLockA_fnsems_lookup_acquire
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) E sp] at Hv
              cases Hv
            by_cases Hrel :
                fname.funid (fn_name SpinLockHdr.release.{g+1}) = fn
            · rw [← Hrel, spinLockA_fnsems_lookup_release
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) E sp] at Hv
              cases Hv
            have Hnone := spinLockA_fnsems_lookup_none
              (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) E sp fn Hnew Hacq Hrel
            rw [Hnone] at Hv
            cases Hv
      · intro fn Hfn
        by_cases Hnew :
            fname.funid (fn_name SpinLockHdr.newlock.{g+1}) = fn
        · rw [← Hnew]
          exact Iris.Std.elem_of_dom_2
            (spinLockI_fnsems_lookup_newlock (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ))
        by_cases Hacq :
            fname.funid (fn_name SpinLockHdr.acquire.{g+1}) = fn
        · rw [← Hacq]
          exact Iris.Std.elem_of_dom_2
            (spinLockI_fnsems_lookup_acquire (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ))
        by_cases Hrel :
            fname.funid (fn_name SpinLockHdr.release.{g+1}) = fn
        · rw [← Hrel]
          exact Iris.Std.elem_of_dom_2
            (spinLockI_fnsems_lookup_release (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ))
        rw [Iris.Std.elem_of_dom] at Hfn
        have Hnone := spinLockA_fnsems_lookup_none
          (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) E sp fn Hnew Hacq Hrel
        rw [Hnone] at Hfn
        simp at Hfn
    · iintro %fn %Hfn
      by_cases Hnew :
          fname.funid (fn_name SpinLockHdr.newlock.{g+1}) = fn
      · rw [← Hnew]
        iapply (newlock_simF (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) E Hsub sp_user sp SchInSp)
      by_cases Hacq :
          fname.funid (fn_name SpinLockHdr.acquire.{g+1}) = fn
      · rw [← Hacq]
        iapply (acquire_simF (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) E Hsub sp_user sp SchInSp)
      by_cases Hrel :
          fname.funid (fn_name SpinLockHdr.release.{g+1}) = fn
      · rw [← Hrel]
        iapply (release_simF (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) E Hsub sp_user sp SchInSp)
      rw [Iris.Std.elem_of_dom] at Hfn
      have Hnone := spinLockA_fnsems_lookup_none
        (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) E sp fn Hnew Hacq Hrel
      rw [Hnone] at Hfn
      simp at Hfn

@[rocq_alias LockIA.ctxr]
theorem ctxr (E : CoPset) (Hsub : (↑LockA.N_SpinLockA : CoPset) ⊆ E)
    (sp_user sp : specmap.{g+1} «Σ»)
    (SchInSp : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user E ⊆ sp) :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
      (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
      (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) E sp) := by
  iapply (main_adequacy (τ := τ)
    (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
    (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) E sp)
    (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) E sp))
  iapply (sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) E Hsub sp_user sp SchInSp)
  iunfold init_cond
  iemp_intro

end LockIA

end

end CRIS
