/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Concurrent.Spinlock.LockA
public import CRIS.Examples.Concurrent.Spinlock.LockI
public import CRIS.Examples.Concurrent.Spinlock.MainA
public import CRIS.Examples.Concurrent.Spinlock.MainI
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemA
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemTactics
public import CRIS.Library.Scheduler.Atomic
public import CRIS.Library.Scheduler.SchTactics
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.Tactics
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Spinlock client concrete-to-abstract proof

Lean port of `concurrent/spinlock/MainIA.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode Iris.Discrete.FracAuth
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

noncomputable section

namespace MainIA

  universe g r s u

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [schGS Γ «Σ» α]
variable [SPropiProp.synG Γ α] [SPropBi.synG τ α] [STτ.t.{g+1} τ]
variable [memGS Γ.toGRA] [spinlockG Γ.toGRA] [spinlockmainG Γ.toGRA]

@[rocq_alias MainIA.MemA]
abbrev MemA (sp_s : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_s

@[rocq_alias MainIA.SpinLockA]
abbrev SpinLockA (N : Namespace) (sp_t : specmap.{g+1} «Σ») :
    Mod.t.{g+1} «Σ» :=
  LockA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (↑N : CoPset) sp_t

@[rocq_alias MainIA.SpinLockMainA]
abbrev SpinLockMainA (N : Namespace) (sp_s : specmap.{g+1} «Σ») :
    Mod.t.{g+1} «Σ» :=
  CRIS.SpinLockMainA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) N sp_s

@[rocq_alias MainIA.SpinLockMainI]
abbrev SpinLockMainI : Mod.t.{g+1} «Σ» :=
  CRIS.SpinLockMainI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)

@[rocq_alias MainIA.IstFull]
def IstFull (N : Namespace) (sp_s sp_t : specmap.{g+1} «Σ»)
    (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(True ∗ IstEq
    (SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) N sp_t ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_s)
    STATE)

@[rocq_alias MainIA.MA]
abbrev MA (N : Namespace) (sp_s sp_t : specmap.{g+1} «Σ») :
    Mod.t.{g+1} «Σ» :=
  SpinLockMainA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) N sp_s ★
    (SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp_t ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_s)

@[rocq_alias MainIA.MI]
abbrev MI (N : Namespace) (sp_s sp_t : specmap.{g+1} «Σ») :
    Mod.t.{g+1} «Σ» :=
  SpinLockMainI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) ★
    (SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp_t ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_s)

private abbrev memA_mask : emask.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.mask («Σ» := «Σ»)

private abbrev memA_alloc : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.alloc («Σ» := «Σ»)

private abbrev memA_load : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.load («Σ» := «Σ»)

private abbrev memA_store : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.store («Σ» := «Σ»)

private theorem spinLockMainI_fnsems_lookup_none (fn : fname)
    (Hmain : fname.entry ≠ fn)
    (Hincr : fname.funid (fn_name SpinLockMainHdr.incr.{g+1}) ≠ fn) :
    PartialMap.get?
        (Mod.fnsems (SpinLockMainI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        fn = none := by
  dsimp [SpinLockMainI, CRIS.SpinLockMainI.t, SMod.to_mod, Mod.fnsems,
    SMod.fnsems, CRIS.SpinLockMainI.smod, CRIS.SpinLockMainI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hmain]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hincr]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem spinLockMainI_fnsems_lookup_main :
    PartialMap.get?
        (Mod.fnsems (SpinLockMainI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        fname.entry =
      some (some
        (msk_real (msk_scp CRIS.SpinLockMainI.scopes msk_true),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, CRIS.SpinLockMainI.main («Σ» := «Σ»)))) := by
  dsimp [SpinLockMainI, CRIS.SpinLockMainI.t, SMod.to_mod, Mod.fnsems,
    SMod.fnsems, CRIS.SpinLockMainI.smod, CRIS.SpinLockMainI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem spinLockMainI_fnsems_lookup_incr :
    PartialMap.get?
        (Mod.fnsems (SpinLockMainI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name SpinLockMainHdr.incr.{g+1})) =
      some (some
        (msk_real (msk_scp CRIS.SpinLockMainI.scopes msk_true),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none,
              cfunU (E := crisE.{g+1} «Σ»)
                (fntyp SAny.t.{g} SAny.t.{g})
                (CRIS.SpinLockMainI.incr_sfun («Σ» := «Σ»))))) := by
  dsimp [SpinLockMainI, CRIS.SpinLockMainI.t, SMod.to_mod, Mod.fnsems,
    SMod.fnsems, CRIS.SpinLockMainI.smod, CRIS.SpinLockMainI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem spinLockMainA_fnsems_lookup_main (N : Namespace)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (SpinLockMainA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) N sp))
        fname.entry =
      some (some
        (msk_scp CRIS.SpinLockMainA.scopes msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (fspec_to_rel (CRIS.SpinLockMainA.main_spec
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) N)),
              CRIS.SpinLockMainA.main («Σ» := «Σ»)))) := by
  dsimp [SpinLockMainA, CRIS.SpinLockMainA.t, SMod.to_mod, Mod.fnsems,
    SMod.fnsems, CRIS.SpinLockMainA.smod, CRIS.SpinLockMainA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem spinLockMainA_fnsems_lookup_incr (N : Namespace)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (SpinLockMainA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) N sp))
        (fname.funid (fn_name SpinLockMainHdr.incr.{g+1})) =
      some (some
        (msk_scp CRIS.SpinLockMainA.scopes msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (fspec_to_rel (CRIS.SpinLockMainA.incr_spec
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                (↑N : CoPset))),
              cfunN (E := crisE.{g+1} «Σ»)
                (fntyp SAny.t.{g} SAny.t.{g})
                (CRIS.SpinLockMainA.incr_sfun («Σ» := «Σ»))))) := by
  dsimp [SpinLockMainA, CRIS.SpinLockMainA.t, SMod.to_mod, Mod.fnsems,
    SMod.fnsems, CRIS.SpinLockMainA.smod, CRIS.SpinLockMainA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem spinLockMainA_fnsems_lookup_none (N : Namespace)
    (sp : specmap.{g+1} «Σ») (fn : fname)
    (Hmain : fname.entry ≠ fn)
    (Hincr : fname.funid (fn_name SpinLockMainHdr.incr.{g+1}) ≠ fn) :
    PartialMap.get?
        (Mod.fnsems (SpinLockMainA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) N sp)) fn = none := by
  dsimp [SpinLockMainA, CRIS.SpinLockMainA.t, SMod.to_mod, Mod.fnsems,
    SMod.fnsems, CRIS.SpinLockMainA.smod, CRIS.SpinLockMainA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hmain]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hincr]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem spinLockA_fnsems_lookup_newlock (N : Namespace)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) N sp))
        (fname.funid (fn_name SpinLockHdr.newlock.{g+1})) =
      some (some (msk_scp LockA.scopes msk_true,
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (LockA.newlock_spec (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) (↑N : CoPset))),
            cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.newlock.{g+1}
              (LockA.newlock («Σ» := «Σ»))))) := by
  dsimp [SpinLockA, LockA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    LockA.smod, LockA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem spinLockA_fnsems_lookup_acquire (N : Namespace)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) N sp))
        (fname.funid (fn_name SpinLockHdr.acquire.{g+1})) =
      some (some (msk_scp LockA.scopes msk_true,
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (LockA.acquire_spec (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) (↑N : CoPset))),
            cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.acquire.{g+1}
              (LockA.acquire («Σ» := «Σ»))))) := by
  dsimp [SpinLockA, LockA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    LockA.smod, LockA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem spinLockA_fnsems_lookup_release (N : Namespace)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) N sp))
        (fname.funid (fn_name SpinLockHdr.release.{g+1})) =
      some (some (msk_scp LockA.scopes msk_true,
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (LockA.release_spec (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) (↑N : CoPset))),
            cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.release.{g+1}
              (LockA.release («Σ» := «Σ»))))) := by
  dsimp [SpinLockA, LockA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    LockA.smod, LockA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem spinLockA_fnsems_lookup_none (N : Namespace)
    (sp : specmap.{g+1} «Σ») (fn : fname)
    (Hnew : fname.funid (fn_name SpinLockHdr.newlock.{g+1}) ≠ fn)
    (Hacq : fname.funid (fn_name SpinLockHdr.acquire.{g+1}) ≠ fn)
    (Hrel : fname.funid (fn_name SpinLockHdr.release.{g+1}) ≠ fn) :
    PartialMap.get?
        (Mod.fnsems (SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) N sp)) fn = none := by
  dsimp [SpinLockA, LockA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    LockA.smod, LockA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hnew]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hacq]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hrel]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem memA_fnsems_lookup_none (sp : specmap.{g+1} «Σ») (fn : fname)
    (Halloc : fname.funid (fn_name MemHdr.alloc.{g+1}) ≠ fn)
    (Hfree : fname.funid (fn_name MemHdr.free.{g+1}) ≠ fn)
    (Hload : fname.funid (fn_name MemHdr.load.{g+1}) ≠ fn)
    (Hstore : fname.funid (fn_name MemHdr.store.{g+1}) ≠ fn)
    (Hcmp : fname.funid (fn_name MemHdr.cmp.{g+1}) ≠ fn)
    (Hcas : fname.funid (fn_name MemHdr.cas.{g+1}) ≠ fn) :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp))
        fn = none := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  dsimp [MemA, CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Halloc]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hfree]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hload]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hstore]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hcmp]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hcas]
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

private theorem memA_fnsems_lookup_load (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp))
        (fname.funid (fn_name MemHdr.load.{g+1})) =
      some (some (memA_mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (memA_load (Γ := Γ) («Σ» := «Σ»))),
            fbody_trivial))) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  dsimp [MemA, CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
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

private theorem msk_scp_true_img (scopes : List String) :
    img_msk (msk_scp scopes (msk_true («Σ» := «Σ»))) := by
  unfold img_msk
  constructor
  · intro T
    simp [msk_scp, msk_true, subevent_core_cris_eq]
  constructor
  · intro T
    simp [msk_scp, msk_true, subevent_core_cris_eq]
  constructor
  · intro P
    simp [msk_scp, msk_true, subevent_ag_cris_eq]
  constructor
  · intro r
    simp [msk_scp, msk_true, subevent_ag_cris_eq]
  · intro P
    simp [msk_scp, msk_true, subevent_ag_cris_eq]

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

local instance cProgNormS_spinlockmain_sandbox_trans_bind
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

local instance cProgNormT_spinlockmain_sandbox_trans_bind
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

private theorem spinlockmain_sandbox_trigger_pass
    {E : iEvent.{g+1}} [E -< crisE.{g+1} «Σ»]
    (msk : emask.{g+1} «Σ») {X : Type (g+2)} (ev : E X)
    [h : CMaskPass msk
      (subevent (E := E) (F := crisE.{g+1} «Σ») X ev)] :
    SB.sandbox msk (trigger (E := E) (F := crisE.{g+1} «Σ») X ev) =
      trigger (E := E) (F := crisE.{g+1} «Σ») X ev := by
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  have Hpass :
      (msk X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev) ||
        SB.msk_default X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev)) =
        true := h.eq
  cases Hmask :
      (msk X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev) ||
        SB.msk_default X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev))
  · simp [Hmask] at Hpass
  · simp [SBRed.ret]

private instance cProgNormS_spinlockmain_sandbox_call_bind {R : Type u}
    (msk : emask.{g+1} «Σ») (fn : String) (arg : Any.t.{g+1})
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    [CMaskPass msk
      (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (callE.Call fn arg))] :
    CProgNormS
      (x <- SB.sandbox msk (trigger (E := callE.{g+1})
        (F := crisE.{g+1} «Σ») Any.t.{g+1} (callE.Call fn arg)) ;;
      ktr x)
      (msim_call_src fn arg ktr) where
  eq := by
    rw [spinlockmain_sandbox_trigger_pass]
    rfl

private instance cProgNormT_spinlockmain_sandbox_call_bind {R : Type u}
    (msk : emask.{g+1} «Σ») (fn : String) (arg : Any.t.{g+1})
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    [CMaskPass msk
      (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (callE.Call fn arg))] :
    CProgNormT
      (x <- SB.sandbox msk (trigger (E := callE.{g+1})
        (F := crisE.{g+1} «Σ») Any.t.{g+1} (callE.Call fn arg)) ;;
      ktr x)
      (msim_call_tgt fn arg ktr) where
  eq := by
    rw [spinlockmain_sandbox_trigger_pass]
    rfl

private instance cProgNormS_spinlockmain_sandbox_triggerCall_bind {R : Type u}
    (msk : emask.{g+1} «Σ») (fn : String) (arg : Any.t.{g+1})
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    [CMaskPass msk
      (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (callE.Call fn arg))] :
    CProgNormS
      (x <- SB.sandbox msk (SModTr.triggerCall («Σ» := «Σ») fn arg) ;;
      ktr x)
      (msim_call_src fn arg ktr) where
  eq := by
    unfold SModTr.triggerCall
    rw [spinlockmain_sandbox_trigger_pass]
    rfl

private instance cProgNormT_spinlockmain_sandbox_triggerCall_bind {R : Type u}
    (msk : emask.{g+1} «Σ») (fn : String) (arg : Any.t.{g+1})
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    [CMaskPass msk
      (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (callE.Call fn arg))] :
    CProgNormT
      (x <- SB.sandbox msk (SModTr.triggerCall («Σ» := «Σ») fn arg) ;;
      ktr x)
      (msim_call_tgt fn arg ktr) where
  eq := by
    unfold SModTr.triggerCall
    rw [spinlockmain_sandbox_trigger_pass]
    rfl

local instance (priority := default + 20)
    cProgNormS_spinlockmain_sandbox_trans_core_take
    (msk : emask.{g+1} «Σ») (sp : specmap.{g+1} «Σ»)
    {X : Type (g+2)} {R : Type r}
    (ktr : X → itree (crisE.{g+1} «Σ») R)
    [CMaskPass msk
      (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Take X))] :
    CProgNormS
      (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (ITree.bind
          (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Take X))
          ktr)))
      (msim_take_src (X := X)
        (fun x => SB.sandbox msk
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x)))) where
  eq := by
    rw [SRed.bind, SBRed.bind, SRed.core]
    unfold msim_take_src
    rw [spinlockmain_sandbox_trigger_pass msk (coreE.Take X)]

local instance (priority := default + 20)
    cProgNormS_spinlockmain_sandbox_trans_ag_assume
    (msk : emask.{g+1} «Σ») (sp : specmap.{g+1} «Σ»)
    {R : Type r} (P : iProp «Σ»)
    (ktr : EventUnit.{g+1} → itree (crisE.{g+1} «Σ») R)
    [CMaskPass msk
      (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (agE.Assume P))] :
    CProgNormS
      (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (ITree.bind
          (trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P))
          ktr)))
      (msim_assume_src P
        (fun u => SB.sandbox msk
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr u)))) where
  eq := by
    rw [SRed.bind, SBRed.bind, SRed.ag]
    unfold msim_assume_src
    rw [spinlockmain_sandbox_trigger_pass msk (agE.Assume P)]

local instance cProgNormT_spinlockmain_hoare_call_option_none
    (fspo : Option (fspec_rel.{g+1} «Σ»)) (omsk : Option (emask.{g+1} «Σ»))
    (fn : String) (arg : Any.t.{g+1}) [h : COptionNorm fspo none] :
    CProgNormT
      (SModTr.HoareCall («Σ» := «Σ») fspo omsk fn arg)
      (SModTr.triggerCall («Σ» := «Σ») fn arg) where
  eq := by
    rw [h.eq]
    rfl

private theorem spinlockmain_sandbox_triggerCall_bind_tgt
    (msk : emask.{g+1} «Σ») {R : Type r}
    (fn : String) (arg : Any.t.{g+1})
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    [h : CMaskPass msk
      (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (callE.Call fn arg))] :
    ITree.bind (SB.sandbox msk (SModTr.triggerCall («Σ» := «Σ») fn arg)) ktr =
      msim_call_tgt (fn := fn) (varg := arg) ktr := by
  unfold SModTr.triggerCall msim_call_tgt
  have hSandbox :
      SB.sandbox msk
          (trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
            Any.t.{g+1} (callE.Call fn arg)) =
        trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
          Any.t.{g+1} (callE.Call fn arg) := by
    unfold itreeS.trigger ITree.trigger
    rw [SBRed.vis]
    have Hpass :
        (msk Any.t.{g+1}
            (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
              Any.t.{g+1} (callE.Call fn arg)) ||
          SB.msk_default Any.t.{g+1}
            (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
              Any.t.{g+1} (callE.Call fn arg))) = true := h.eq
    cases Hmask :
        (msk Any.t.{g+1}
            (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
              Any.t.{g+1} (callE.Call fn arg)) ||
          SB.msk_default Any.t.{g+1}
            (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
              Any.t.{g+1} (callE.Call fn arg)))
    · simp [Hmask] at Hpass
    · simp [SBRed.ret]
  rw [hSandbox]

private theorem spinlockmain_sandbox_call_bind_tgt
    (msk : emask.{g+1} «Σ») {R : Type r}
    (fn : String) (arg : Any.t.{g+1})
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    [h : CMaskPass msk
      (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (callE.Call fn arg))] :
    ITree.bind
        (SB.sandbox msk
          (trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
            Any.t.{g+1} (callE.Call fn arg))) ktr =
      msim_call_tgt (fn := fn) (varg := arg) ktr := by
  unfold msim_call_tgt
  have hSandbox :
      SB.sandbox msk
          (trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
            Any.t.{g+1} (callE.Call fn arg)) =
        trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
          Any.t.{g+1} (callE.Call fn arg) := by
    unfold itreeS.trigger ITree.trigger
    rw [SBRed.vis]
    have Hpass :
        (msk Any.t.{g+1}
            (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
              Any.t.{g+1} (callE.Call fn arg)) ||
          SB.msk_default Any.t.{g+1}
            (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
              Any.t.{g+1} (callE.Call fn arg))) = true := h.eq
    cases Hmask :
        (msk Any.t.{g+1}
            (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
              Any.t.{g+1} (callE.Call fn arg)) ||
          SB.msk_default Any.t.{g+1}
            (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
              Any.t.{g+1} (callE.Call fn arg)))
    · simp [Hmask] at Hpass
    · simp [SBRed.ret]
  rw [hSandbox]

local instance (priority := default + 20)
    cProgNormT_spinlockmain_sandbox_trans_unwrapU_option_some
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
    cProgNormT_spinlockmain_bind_sandbox_trans_unwrapU_option_some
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

local instance cProgNormS_spinlockmain_sandbox_trans_unwrapU_option_none
    (msk : emask.{g+1} «Σ») (sp : specmap.{g+1} «Σ») {X : Type u}
    (mx : Option X) [h : COptionNorm mx none] :
    CProgNormS
      (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (unwrapU (E := crisE.{g+1} «Σ») mx)))
      (impossibleU (E := crisE.{g+1} «Σ») (A := X)) where
  eq := by
    rw [h.eq, unwrapU_unwrapUK, SRed.unwrapUK, SBRed.unwrapUK]
    rfl

local instance cProgNormS_spinlockmain_sandbox_trans_impossibleU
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

local instance cProgNormS_spinlockmain_bind_sandbox_trans_unwrapU_option_none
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

local instance cProgNormS_spinlockmain_bind_impossibleU
    {X : Type u} {R : Type r} (ktr : X → itree (crisE.{g+1} «Σ») R) :
    CProgNormS (ITree.bind (impossibleU (E := crisE.{g+1} «Σ») (A := X)) ktr)
      (msim_take_src (X := EventProp.{g+1} False)
        (fun v : EventProp.{g+1} False => False.elim v.down.down)) where
  eq := by
    rw [impossibleU_bind]
    unfold impossibleU msim_take_src
    rfl

private theorem mi_fl_tgt_lookup_spinlock_newlock (N : Namespace)
    (sp_s sp_t : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (MI (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) N sp_s sp_t)))
        (fname.funid (fn_name SpinLockHdr.newlock.{g+1})) =
      some (some (SB.sandbox_body
        (msk_scp LockA.scopes msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_t
            (fsp_some (fspec_to_rel
              (LockA.newlock_spec (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) (↑N : CoPset))),
              cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.newlock.{g+1}
                (LockA.newlock («Σ» := «Σ»)))))) := by
  have Hright := lookup_fnsems_r2
    (m1 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_t)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_s)
    (k := fname.funid (fn_name SpinLockHdr.newlock.{g+1}))
    (v := some (msk_scp LockA.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_t
        (fsp_some (fspec_to_rel
          (LockA.newlock_spec (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (↑N : CoPset))),
          cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.newlock.{g+1}
            (LockA.newlock («Σ» := «Σ»)))))
    (spinLockA_fnsems_lookup_newlock (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) N sp_t)
    (memA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_s
      (fname.funid (fn_name SpinLockHdr.newlock.{g+1}))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have Hfind := lookup_fnsems_l2
    (m1 := SpinLockMainI (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_t ★
        MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_s)
    (k := fname.funid (fn_name SpinLockHdr.newlock.{g+1}))
    (v := some (msk_scp LockA.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_t
        (fsp_some (fspec_to_rel
          (LockA.newlock_spec (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (↑N : CoPset))),
          cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.newlock.{g+1}
            (LockA.newlock («Σ» := «Σ»)))))
    (spinLockMainI_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ)
      (fname.funid (fn_name SpinLockHdr.newlock.{g+1})) (by decide) (by decide))
    Hright
  rw [sandbox_fnsemmap_lookup, Hfind]
  rfl

private theorem mi_fl_tgt_lookup_spinlock_acquire (N : Namespace)
    (sp_s sp_t : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (MI (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) N sp_s sp_t)))
        (fname.funid (fn_name SpinLockHdr.acquire.{g+1})) =
      some (some (SB.sandbox_body
        (msk_scp LockA.scopes msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_t
            (fsp_some (fspec_to_rel
              (LockA.acquire_spec (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) (↑N : CoPset))),
              cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.acquire.{g+1}
                (LockA.acquire («Σ» := «Σ»)))))) := by
  have Hright := lookup_fnsems_r2
    (m1 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_t)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_s)
    (k := fname.funid (fn_name SpinLockHdr.acquire.{g+1}))
    (v := some (msk_scp LockA.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_t
        (fsp_some (fspec_to_rel
          (LockA.acquire_spec (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (↑N : CoPset))),
          cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.acquire.{g+1}
            (LockA.acquire («Σ» := «Σ»)))))
    (spinLockA_fnsems_lookup_acquire (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) N sp_t)
    (memA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_s
      (fname.funid (fn_name SpinLockHdr.acquire.{g+1}))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have Hfind := lookup_fnsems_l2
    (m1 := SpinLockMainI (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_t ★
        MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_s)
    (k := fname.funid (fn_name SpinLockHdr.acquire.{g+1}))
    (v := some (msk_scp LockA.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_t
        (fsp_some (fspec_to_rel
          (LockA.acquire_spec (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (↑N : CoPset))),
          cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.acquire.{g+1}
            (LockA.acquire («Σ» := «Σ»)))))
    (spinLockMainI_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ)
      (fname.funid (fn_name SpinLockHdr.acquire.{g+1})) (by decide) (by decide))
    Hright
  rw [sandbox_fnsemmap_lookup, Hfind]
  rfl

private theorem mi_fl_tgt_lookup_spinlock_release (N : Namespace)
    (sp_s sp_t : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (MI (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) N sp_s sp_t)))
        (fname.funid (fn_name SpinLockHdr.release.{g+1})) =
      some (some (SB.sandbox_body
        (msk_scp LockA.scopes msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_t
            (fsp_some (fspec_to_rel
              (LockA.release_spec (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) (↑N : CoPset))),
              cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.release.{g+1}
                (LockA.release («Σ» := «Σ»)))))) := by
  have Hright := lookup_fnsems_r2
    (m1 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_t)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_s)
    (k := fname.funid (fn_name SpinLockHdr.release.{g+1}))
    (v := some (msk_scp LockA.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_t
        (fsp_some (fspec_to_rel
          (LockA.release_spec (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (↑N : CoPset))),
          cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.release.{g+1}
            (LockA.release («Σ» := «Σ»)))))
    (spinLockA_fnsems_lookup_release (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) N sp_t)
    (memA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_s
      (fname.funid (fn_name SpinLockHdr.release.{g+1}))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have Hfind := lookup_fnsems_l2
    (m1 := SpinLockMainI (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_t ★
        MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_s)
    (k := fname.funid (fn_name SpinLockHdr.release.{g+1}))
    (v := some (msk_scp LockA.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_t
        (fsp_some (fspec_to_rel
          (LockA.release_spec (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (↑N : CoPset))),
          cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.release.{g+1}
            (LockA.release («Σ» := «Σ»)))))
    (spinLockMainI_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ)
      (fname.funid (fn_name SpinLockHdr.release.{g+1})) (by decide) (by decide))
    Hright
  rw [sandbox_fnsemmap_lookup, Hfind]
  rfl

private theorem mi_fl_tgt_lookup_mem_alloc (N : Namespace)
    (sp_s sp_t : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (MI (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) N sp_s sp_t)))
        (fname.funid (fn_name MemHdr.alloc.{g+1})) =
      some (some (SB.sandbox_body
        (CRIS.MemA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_s
            (fsp_some (fspec_to_rel
              (memA_alloc (Γ := Γ) («Σ» := «Σ»))),
              fbody_trivial)))) := by
  have Hright := lookup_fnsems_l2
    (m1 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_t)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_s)
    (k := fname.funid (fn_name MemHdr.alloc.{g+1}))
    (v := some (CRIS.MemA.mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_s
        (fsp_some (fspec_to_rel (memA_alloc (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    (spinLockA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) N sp_t
      (fname.funid (fn_name MemHdr.alloc.{g+1})) (by decide) (by decide) (by decide))
    (memA_fnsems_lookup_alloc (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_s)
  have Hfind := lookup_fnsems_l2
    (m1 := SpinLockMainI (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_t ★
        MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_s)
    (k := fname.funid (fn_name MemHdr.alloc.{g+1}))
    (v := some (CRIS.MemA.mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_s
        (fsp_some (fspec_to_rel (memA_alloc (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    (spinLockMainI_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ)
      (fname.funid (fn_name MemHdr.alloc.{g+1})) (by decide) (by decide))
    Hright
  rw [sandbox_fnsemmap_lookup, Hfind]
  rfl

private theorem mi_fl_tgt_lookup_mem_load (N : Namespace)
    (sp_s sp_t : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (MI (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) N sp_s sp_t)))
        (fname.funid (fn_name MemHdr.load.{g+1})) =
      some (some (SB.sandbox_body
        (CRIS.MemA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_s
            (fsp_some (fspec_to_rel
              (memA_load (Γ := Γ) («Σ» := «Σ»))),
              fbody_trivial)))) := by
  have Hright := lookup_fnsems_l2
    (m1 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_t)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_s)
    (k := fname.funid (fn_name MemHdr.load.{g+1}))
    (v := some (CRIS.MemA.mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_s
        (fsp_some (fspec_to_rel (memA_load (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    (spinLockA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) N sp_t
      (fname.funid (fn_name MemHdr.load.{g+1})) (by decide) (by decide) (by decide))
    (memA_fnsems_lookup_load (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_s)
  have Hfind := lookup_fnsems_l2
    (m1 := SpinLockMainI (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_t ★
        MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_s)
    (k := fname.funid (fn_name MemHdr.load.{g+1}))
    (v := some (CRIS.MemA.mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_s
        (fsp_some (fspec_to_rel (memA_load (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    (spinLockMainI_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ)
      (fname.funid (fn_name MemHdr.load.{g+1})) (by decide) (by decide))
    Hright
  rw [sandbox_fnsemmap_lookup, Hfind]
  rfl

private theorem mi_fl_tgt_lookup_mem_store (N : Namespace)
    (sp_s sp_t : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (MI (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) N sp_s sp_t)))
        (fname.funid (fn_name MemHdr.store.{g+1})) =
      some (some (SB.sandbox_body
        (CRIS.MemA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_s
            (fsp_some (fspec_to_rel
              (memA_store (Γ := Γ) («Σ» := «Σ»))),
              fbody_trivial)))) := by
  have Hright := lookup_fnsems_l2
    (m1 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_t)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_s)
    (k := fname.funid (fn_name MemHdr.store.{g+1}))
    (v := some (CRIS.MemA.mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_s
        (fsp_some (fspec_to_rel (memA_store (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    (spinLockA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) N sp_t
      (fname.funid (fn_name MemHdr.store.{g+1})) (by decide) (by decide) (by decide))
    (memA_fnsems_lookup_store (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_s)
  have Hfind := lookup_fnsems_l2
    (m1 := SpinLockMainI (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_t ★
        MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_s)
    (k := fname.funid (fn_name MemHdr.store.{g+1}))
    (v := some (CRIS.MemA.mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_s
        (fsp_some (fspec_to_rel (memA_store (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    (spinLockMainI_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ)
      (fname.funid (fn_name MemHdr.store.{g+1})) (by decide) (by decide))
    Hright
  rw [sandbox_fnsemmap_lookup, Hfind]
  rfl

private theorem lock_P_elim (loc : mblock × ptrofs) (γ : GName) :
    GTermSem.t (β := β) 0
        (SpinLockMainA.lock_P (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) loc γ) ⊢
      iprop(∃ v : ULift.{g+2, g+1} Z.{g+1},
        (let _ : memGS «Σ» :=
          subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
        mem_points_to_singleton («Σ» := «Σ») loc (DFrac.own (1 : Qp))
          (Vint v.down.down)) ∗
        (let _ : spinlockmainG «Σ» :=
          subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
            (inferInstance : spinlockmainG Γ.toGRA)
        own (A := SpinLockMainRA.{g+1}) γ
          (ULift.up (●F (zOfInt v.down.down : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}))) := by
  have hred :
      SLRed (β := β) 0
        (SpinLockMainA.lock_P (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) loc γ)
        (iprop(∃ v : ULift.{g+2, g+1} Z.{g+1},
          (let _ : memGS «Σ» :=
            subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
          mem_points_to_singleton («Σ» := «Σ») loc (DFrac.own (1 : Qp))
            (Vint v.down.down)) ∗
          (let _ : spinlockmainG «Σ» :=
            subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
              (inferInstance : spinlockmainG Γ.toGRA)
          own (A := SpinLockMainRA.{g+1}) γ
            (ULift.up (●F (zOfInt v.down.down : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}))) :
          iProp «Σ») := by
    letI : SPropiProp.synG Γ α :=
      (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
    letI : SPropBi.synG τ α :=
      (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
    letI : SPropiProp.semG Γ α «Σ» β :=
      (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_iProp
    letI : SPropBi.semG τ α (iProp «Σ») β :=
      (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_Bi
    unfold SpinLockMainA.lock_P
    haveI hf : ∀ v : ULift.{g+2, g+1} Z.{g+1},
        SLRed (β := β) 0
          (SPropBi.syn_sep (τ := τ)
            (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := 0)
              loc (DFrac.own (1 : Qp)) (Vint v.down.down))
            (SpinLockMainA.syn_spinlockmain_own (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) (n := 0) γ
              (ULift.up (●F (zOfInt v.down.down : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1})))
          (iprop((let _ : memGS «Σ» :=
              subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
            mem_points_to_singleton («Σ» := «Σ») loc (DFrac.own (1 : Qp))
              (Vint v.down.down)) ∗
            (let _ : spinlockmainG «Σ» :=
              subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
                (inferInstance : spinlockmainG Γ.toGRA)
            own (A := SpinLockMainRA.{g+1}) γ
              (ULift.up (●F (zOfInt v.down.down : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}))) :
            iProp «Σ») := by
      intro v
      infer_instance
    exact SPropBi.exist_red_ST (τ' := τ) (α' := α) (PROP' := iProp «Σ») (β' := β)
      0 (A := ST.type.baseT Z.{g+1})
      (fun v =>
        SPropBi.syn_sep (τ := τ)
          (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := 0)
            loc (DFrac.own (1 : Qp)) (Vint v.down.down))
          (SpinLockMainA.syn_spinlockmain_own (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (n := 0) γ
            (ULift.up (●F (zOfInt v.down.down : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1})))
      (fun v =>
        iprop((let _ : memGS «Σ» :=
            subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
          mem_points_to_singleton («Σ» := «Σ») loc (DFrac.own (1 : Qp))
            (Vint v.down.down)) ∗
          (let _ : spinlockmainG «Σ» :=
            subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
              (inferInstance : spinlockmainG Γ.toGRA)
          own (A := SpinLockMainRA.{g+1}) γ
            (ULift.up (●F (zOfInt v.down.down : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}))))
  exact (sl_red (β := β)
    (SpinLockMainA.lock_P (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) loc γ)
    _ (h := hred)).mp

private theorem lock_P_intro (loc : mblock × ptrofs) (γ : GName) :
    iprop(∃ v : ULift.{g+2, g+1} Z.{g+1},
        (let _ : memGS «Σ» :=
          subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
        mem_points_to_singleton («Σ» := «Σ») loc (DFrac.own (1 : Qp))
          (Vint v.down.down)) ∗
        (let _ : spinlockmainG «Σ» :=
          subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
            (inferInstance : spinlockmainG Γ.toGRA)
        own (A := SpinLockMainRA.{g+1}) γ
          (ULift.up (●F (zOfInt v.down.down : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}))) ⊢
      GTermSem.t (β := β) 0
        (SpinLockMainA.lock_P (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) loc γ) := by
  have hred :
      SLRed (β := β) 0
        (SpinLockMainA.lock_P (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) loc γ)
        (iprop(∃ v : ULift.{g+2, g+1} Z.{g+1},
          (let _ : memGS «Σ» :=
            subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
          mem_points_to_singleton («Σ» := «Σ») loc (DFrac.own (1 : Qp))
            (Vint v.down.down)) ∗
          (let _ : spinlockmainG «Σ» :=
            subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
              (inferInstance : spinlockmainG Γ.toGRA)
          own (A := SpinLockMainRA.{g+1}) γ
            (ULift.up (●F (zOfInt v.down.down : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}))) :
          iProp «Σ») := by
    letI : SPropiProp.synG Γ α :=
      (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
    letI : SPropBi.synG τ α :=
      (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
    letI : SPropiProp.semG Γ α «Σ» β :=
      (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_iProp
    letI : SPropBi.semG τ α (iProp «Σ») β :=
      (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_Bi
    unfold SpinLockMainA.lock_P
    haveI hf : ∀ v : ULift.{g+2, g+1} Z.{g+1},
        SLRed (β := β) 0
          (SPropBi.syn_sep (τ := τ)
            (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := 0)
              loc (DFrac.own (1 : Qp)) (Vint v.down.down))
            (SpinLockMainA.syn_spinlockmain_own (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) (n := 0) γ
              (ULift.up (●F (zOfInt v.down.down : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1})))
          (iprop((let _ : memGS «Σ» :=
              subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
            mem_points_to_singleton («Σ» := «Σ») loc (DFrac.own (1 : Qp))
              (Vint v.down.down)) ∗
            (let _ : spinlockmainG «Σ» :=
              subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
                (inferInstance : spinlockmainG Γ.toGRA)
            own (A := SpinLockMainRA.{g+1}) γ
              (ULift.up (●F (zOfInt v.down.down : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}))) :
            iProp «Σ») := by
      intro v
      infer_instance
    exact SPropBi.exist_red_ST (τ' := τ) (α' := α) (PROP' := iProp «Σ») (β' := β)
      0 (A := ST.type.baseT Z.{g+1})
      (fun v =>
        SPropBi.syn_sep (τ := τ)
          (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := 0)
            loc (DFrac.own (1 : Qp)) (Vint v.down.down))
          (SpinLockMainA.syn_spinlockmain_own (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (n := 0) γ
            (ULift.up (●F (zOfInt v.down.down : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1})))
      (fun v =>
        iprop((let _ : memGS «Σ» :=
            subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
          mem_points_to_singleton («Σ» := «Σ») loc (DFrac.own (1 : Qp))
            (Vint v.down.down)) ∗
          (let _ : spinlockmainG «Σ» :=
            subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
              (inferInstance : spinlockmainG Γ.toGRA)
          own (A := SpinLockMainRA.{g+1}) γ
            (ULift.up (●F (zOfInt v.down.down : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}))))
  exact (sl_red (β := β)
    (SpinLockMainA.lock_P (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) loc γ)
    _ (h := hred)).mpr

private theorem incr_post_elim (γ : GName) (vsret sret : SAny.t.{g}) :
    interp_cond («Σ» := «Σ») (α := α) (β := β)
        (SpinLockMainA.incr_post (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) γ vsret sret) ⊢
      (let _ : spinlockmainG «Σ» :=
        subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
          (inferInstance : spinlockmainG Γ.toGRA)
      own (A := SpinLockMainRA.{g+1}) γ
        (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1})) := by
  letI : spinlockmainG «Σ» :=
    subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
      (inferInstance : spinlockmainG Γ.toGRA)
  change GTermSem.t (β := β) 0
      (SpinLockMainA.syn_spinlockmain_own (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) (n := 0) γ
        (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1})) ⊢
      ((let _ : spinlockmainG «Σ» :=
          subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
            (inferInstance : spinlockmainG Γ.toGRA)
        own (A := SpinLockMainRA.{g+1}) γ
          (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1})) : iProp «Σ»)
  exact (sl_red (β := β)
    (SpinLockMainA.syn_spinlockmain_own (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) (n := 0) γ
      (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}))
    ((let _ : spinlockmainG «Σ» :=
        subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
          (inferInstance : spinlockmainG Γ.toGRA)
      own (A := SpinLockMainRA.{g+1}) γ
        (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1})) : iProp «Σ»)).mp

private theorem spinlockmain_zr_local_update (x : Int) :
    ((zOfInt x : ZR.{g+1}), (zOfInt 0 : ZR.{g+1})) ~l~>₀
      ((zOfInt (x + 1) : ZR.{g+1}), (zOfInt 1 : ZR.{g+1})) := by
  refine Iris.Discrete.local_update_unital.mpr ?_
  intro z _ hz
  constructor
  · trivial
  · cases z with
    | up zi =>
      change zOfInt x = ZR.op (zOfInt 0) (ULift.up zi) at hz
      simp [ZR.op, zOfInt] at hz
      change zOfInt (x + 1) = ZR.op (zOfInt 1) (ULift.up zi)
      simp [ZR.op, zOfInt]
      omega

private theorem spinlockmain_incr_update (γ : GName) (x : Int)
    [spinlockmainG «Σ»] :
    iprop(own (A := SpinLockMainRA.{g+1}) γ
        (ULift.up (●F (zOfInt x : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) ∗
      own (A := SpinLockMainRA.{g+1}) γ
        (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 0 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) :
      iProp «Σ») ⊢
      iprop(|==> (own (A := SpinLockMainRA.{g+1}) γ
          (ULift.up (●F (zOfInt (x + 1) : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) ∗
        own (A := SpinLockMainRA.{g+1}) γ
          (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}))) := by
  have HupdInner :
      ((●F (zOfInt x : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) •
        (◯F{(1 : Qp) / 2} (zOfInt 0 : ZR.{g+1}) :
          SpinLockMainInnerRA.{g+1})) ~~>₀
        ((●F (zOfInt (x + 1) : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) •
          (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) :
            SpinLockMainInnerRA.{g+1})) := by
    exact Iris.Discrete.FracAuth.update ((1 : Qp) / 2)
      (spinlockmain_zr_local_update x)
  have Hupd :
      ((ULift.up (●F (zOfInt x : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) •
        (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 0 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1})) ~~>₀
        ((ULift.up (●F (zOfInt (x + 1) : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) •
          (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1})) := by
    change
      (ULift.up
        ((●F (zOfInt x : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) •
          (◯F{(1 : Qp) / 2} (zOfInt 0 : ZR.{g+1}) :
            SpinLockMainInnerRA.{g+1})) : SpinLockMainRA.{g+1}) ~~>₀
        ULift.up
          ((●F (zOfInt (x + 1) : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) •
            (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) :
              SpinLockMainInnerRA.{g+1}))
    exact ulift_update HupdInner
  rw [show (iprop(own (A := SpinLockMainRA.{g+1}) γ
      (ULift.up (●F (zOfInt x : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) ∗
    own (A := SpinLockMainRA.{g+1}) γ
      (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 0 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1})) : iProp «Σ») =
      own γ ((ULift.up (●F (zOfInt x : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) •
        (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 0 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1})) from
      (own_op γ _ _).symm]
  rw [show (iprop(own (A := SpinLockMainRA.{g+1}) γ
      (ULift.up (●F (zOfInt (x + 1) : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) ∗
    own (A := SpinLockMainRA.{g+1}) γ
      (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1})) : iProp «Σ») =
      own γ ((ULift.up (●F (zOfInt (x + 1) : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) •
        (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1})) from
      (own_op γ _ _).symm]
  exact own_update («Σ» := «Σ») γ Hupd

private theorem spinlockmain_frag_full_split (γ : GName) [spinlockmainG «Σ»] :
    (own (A := SpinLockMainRA.{g+1}) γ
      (ULift.up (◯F (zOfInt 0 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) : iProp «Σ») ⊢
      iprop(own (A := SpinLockMainRA.{g+1}) γ
          (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 0 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) ∗
        own (A := SpinLockMainRA.{g+1}) γ
          (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 0 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1})) := by
  rw [show
      (ULift.up (◯F (zOfInt 0 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) =
        (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 0 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) •
          (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 0 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) by
    change
      ULift.up (◯F (zOfInt 0 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) =
        ULift.up
          ((◯F{(1 : Qp) / 2} (zOfInt 0 : ZR.{g+1}) :
              SpinLockMainInnerRA.{g+1}) •
            (◯F{(1 : Qp) / 2} (zOfInt 0 : ZR.{g+1}) :
              SpinLockMainInnerRA.{g+1}))
    congr 1
    unfold Iris.Discrete.FracAuth.fragFull
    rw [← Iris.Discrete.FracAuth.frag_op]
    rw [Qp.half_half]
    have hzdup :
        (zOfInt 0 : ZR.{g+1}) • (zOfInt 0 : ZR.{g+1}) =
          (zOfInt 0 : ZR.{g+1}) := by
      change ZR.op _ _ = _
      simp [ZR.op, zOfInt]
    rw [hzdup]]
  rw [own_op]

private theorem spinlockmain_frag_one_one_full (γ : GName) [spinlockmainG «Σ»] :
    iprop(own («Σ» := «Σ») (A := SpinLockMainRA.{g+1}) γ
        (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) ∗
      own («Σ» := «Σ») (A := SpinLockMainRA.{g+1}) γ
        (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1})) ⊢
      own («Σ» := «Σ») (A := SpinLockMainRA.{g+1}) γ
        (ULift.up (◯F (zOfInt 2 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) := by
  rw [show
      (ULift.up (◯F (zOfInt 2 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) =
        (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) •
          (ULift.up (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) : SpinLockMainRA.{g+1}) by
    change
      ULift.up (◯F (zOfInt 2 : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}) =
        ULift.up
          ((◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) :
              SpinLockMainInnerRA.{g+1}) •
            (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) :
              SpinLockMainInnerRA.{g+1}))
    congr 1
    unfold Iris.Discrete.FracAuth.fragFull
    rw [← Iris.Discrete.FracAuth.frag_op]
    rw [Qp.half_half]
    have hzadd :
        (zOfInt 1 : ZR.{g+1}) • (zOfInt 1 : ZR.{g+1}) =
          (zOfInt 2 : ZR.{g+1}) := by
      change ZR.op (zOfInt 1 : ZR.{g+1}) (zOfInt 1 : ZR.{g+1}) =
        (zOfInt 2 : ZR.{g+1})
      simp [ZR.op, zOfInt]
    rw [hzadd]]
  rw [own_op]

attribute [local instance_reducible] zOfInt fspec_winv fspec_simple SpinLockMainA.incr_spec SchA.fspec_sch

@[rocq_alias MainIA.incr_simF]
theorem incr_simF (N : Namespace)
    (sp_s sp_t sp_user_s sp_user_t : specmap.{g+1} «Σ»)
    (_SchInSp_s : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user_s (↑N : CoPset) ⊆ sp_s)
    (_SchInSp_t : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user_t (↑N : CoPset) ⊆ sp_t)
    (_MainInSp : CRIS.SpinLockMainA.sp (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) (↑N : CoPset) ⊆ sp_user_s) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp_s sp_t)
      (Kt := MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp_s sp_t)
      (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp_s sp_t)
      (fname.funid (fn_name SpinLockMainHdr.incr.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %STATE %WFS %WFT %fs %Hfs
  have Hright := lookup_fnsems_None
    (m1 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_t)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_s)
    (k := fname.funid (fn_name SpinLockMainHdr.incr.{g+1}))
    (spinLockA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) N sp_t
      (fname.funid (fn_name SpinLockMainHdr.incr.{g+1}))
      (by decide) (by decide) (by decide))
    (memA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_s
      (fname.funid (fn_name SpinLockMainHdr.incr.{g+1}))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have HfindS := lookup_fnsems_r2
    (m1 := SpinLockMainA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_s)
    (m2 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_t ★
        MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_s)
    (k := fname.funid (fn_name SpinLockMainHdr.incr.{g+1}))
    (v := some (msk_scp CRIS.SpinLockMainA.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_s
        (fsp_some (fspec_to_rel
          (CRIS.SpinLockMainA.incr_spec (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (↑N : CoPset))),
          cfunN (E := crisE.{g+1} «Σ») (fntyp SAny.t.{g} SAny.t.{g})
            (CRIS.SpinLockMainA.incr_sfun («Σ» := «Σ»)))))
    (spinLockMainA_fnsems_lookup_incr (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) N sp_s)
    Hright
  rw [sandbox_fnsemmap_lookup, HfindS] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (msk_real (msk_scp CRIS.SpinLockMainI.scopes msk_true),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (none,
          cfunU (E := crisE.{g+1} «Σ») (fntyp SAny.t.{g} SAny.t.{g})
            (CRIS.SpinLockMainI.incr_sfun («Σ» := «Σ»)))))
  isplitl []
  · ipure_intro
    have HfindT := lookup_fnsems_r2
      (m1 := SpinLockMainI (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ))
      (m2 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) N sp_t ★
          MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_s)
      (k := fname.funid (fn_name SpinLockMainHdr.incr.{g+1}))
      (v := some (msk_real (msk_scp CRIS.SpinLockMainI.scopes msk_true),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none,
            cfunU (E := crisE.{g+1} «Σ») (fntyp SAny.t.{g} SAny.t.{g})
              (CRIS.SpinLockMainI.incr_sfun («Σ» := «Σ»)))))
      (spinLockMainI_fnsems_lookup_incr (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))
      Hright
    rw [sandbox_fnsemmap_lookup, HfindT]
    rfl
  · _cStart_fun_body
    rename_i arg
    irename: (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) N sp_s sp_t STATE) => IST
    cStepsS
    iintro %x
    rcases x with ⟨⟨stid, mtid⟩, xmeta⟩
    rcases xmeta with ⟨xdata⟩
    rcases xdata with ⟨bofs_l, bofs_v, γ_v⟩
    rcases bofs_l with ⟨blk_l, ofs_l⟩
    rcases bofs_v with ⟨blk_v, ofs_v⟩
    cStepsS
    iintro %varg
    cStepsS
    iintro ASM
    iunfold CRIS.SpinLockMainA.incr_spec, SchA.fspec_sch, fspec_winv,
      fspec_simple, fspec_mk in ASM
    icases ASM with ⟨WINV, ASM⟩
    icases ASM with ⟨Htid, ASM⟩
    icases ASM with ⟨%Hvarg, ASM⟩
    icases ASM with ⟨%HargSpec, ASM⟩
    icases ASM as (γ_l) ⟨#Lock, Tkn⟩
    dsimp at Hvarg HargSpec
    subst varg
    subst arg
    cStepsS
    cStepsT
    unfold CRIS.SpinLockMainA.incr_sfun CRIS.SpinLockMainA.incr
      CRIS.SpinLockMainI.incr_sfun CRIS.SpinLockMainI.incr
    letI hSArgs : COptionNorm
        (SAny.downcast (T := List val.{g})
          (SpinLockMainHdr.ptr_arg_sany (blk_l, ofs_l) (blk_v, ofs_v)))
        (some [Vptr (blk_l, ofs_l), Vptr (blk_v, ofs_v)]) :=
      ⟨by simp [SpinLockMainHdr.ptr_arg_sany, SAny.upcast_downcast]⟩
    rw [hSArgs.eq]
    simp [unwrapU, itreeS.bind_ret_l]
    cNormS
    cNormT
    have HYieldSpBase :
        PartialMap.get? (SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) sp_user_s (↑N : CoPset)).1
          (fname.funid (fn_name SchHdr.yield.{g})) =
          some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (↑N : CoPset))) := by
      unfold SchA.sp
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne (by decide)]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne (by decide)]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert]
    have HYieldSp :
        PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{g})) =
          fsp_some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (↑N : CoPset))) := by
      exact _SchInSp_s.1 _ _ HYieldSpBase
    have HYieldSpTBase :
        PartialMap.get? (SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) sp_user_t (↑N : CoPset)).1
          (fname.funid (fn_name SchHdr.yield.{g})) =
          some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (↑N : CoPset))) := by
      unfold SchA.sp
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne (by decide)]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne (by decide)]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert]
    have HYieldSpT :
        PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{g})) =
          fsp_some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (↑N : CoPset))) := by
      exact _SchInSp_t.1 _ _ HYieldSpTBase
    have HNoYieldSpecT :
        PartialMap.get? (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
          (fname.funid (fn_name SchHdr.yield.{g})) = none := by
      exact Iris.Std.lookup_empty
    iapply (wsim_init_winv (Γ := Γ) (α := α) (β := β)
      (Ew := ∅) (E := ∅) (Ew' := (↑N : CoPset)) (E' := (↑N : CoPset)))
    isplitl [WINV]
    · iexact WINV
    · rw [Iris.Std.LawfulSet.union_empty_left]
      cNormS
      iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) (Es := (↑N : CoPset)) (g := ibot) (mtid := mtid)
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
            cNormT
            letI hArgs : COptionNorm
                (pargs [Tptr, Tptr]
                  [SpinLockMainHdr.val_lift (Vptr (blk_l, ofs_l)),
                   SpinLockMainHdr.val_lift (Vptr (blk_v, ofs_v))])
                (some (ULift.up (blk_l, ofs_l), ULift.up (blk_v, ofs_v))) :=
              ⟨rfl⟩
            rw [hArgs.eq]
            simp [unwrapU, itreeS.bind_ret_l]
            cStepsT
            iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) (Es := (↑N : CoPset)) (g := ibot)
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
                  have hAcquireFspNorm : COptionNorm
                      (fsp_some (fspec_to_rel (LockA.acquire_spec (Γ := Γ)
                        («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                        (↑N : CoPset))))
                      (some (fspec_to_rel (LockA.acquire_spec (Γ := Γ)
                        («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                        (↑N : CoPset)))) := ⟨rfl⟩
                  letI : COptionNorm
                      (fsp_some (fspec_to_rel (LockA.acquire_spec (Γ := Γ)
                        («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                        (↑N : CoPset))))
                      (some (fspec_to_rel (LockA.acquire_spec (Γ := Γ)
                        («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                        (↑N : CoPset)))) := hAcquireFspNorm
                  letI cMaskPassAcquire :
                      CMaskPass
                        (msk_real (msk_scp CRIS.SpinLockMainI.scopes
                          (msk_true («Σ» := «Σ»))))
                        (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                          Any.t.{g+1}
                          (callE.Call (fn_name SpinLockHdr.acquire.{g+1})
                            ((([Vptr (blk_l, ofs_l)] : List val.{g+1})↑) :
                              Any.t.{g+1}))) :=
                    { eq := by
                        simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq] }
                  have HNoAcquireSpecT :
                      PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                        (fname.funid (fn_name SpinLockHdr.acquire.{g+1})) = none := by
                    change PartialMap.get?
                      (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
                      (fname.funid (fn_name SpinLockHdr.acquire.{g+1})) = none
                    exact Iris.Std.lookup_empty
                  letI : COptionNorm
                      (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                        (fname.funid (fn_name SpinLockHdr.acquire.{g+1}))) none :=
                    ⟨HNoAcquireSpecT⟩
                  iapply wsim_tau_tgt
                  simp [HNoAcquireSpecT]
                  cNormT
                  have HfindAcquire := mi_fl_tgt_lookup_spinlock_acquire
                    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                    N sp_s sp_t
                  iapply wsim_inline_tgt
                  · exact HfindAcquire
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
                  let lockMeta : (LockA.acquire_spec (Γ := Γ) («Σ» := «Σ»)
                      (α := α) (β := β) (τ := τ) (↑N : CoPset)).meta :=
                    ((stid, mtid), (γ_l, Vptr (blk_l, ofs_l),
                      Sigma.mk 0 (SpinLockMainA.lock_P (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) (τ := τ) (blk_v, ofs_v) γ_v)))
                  let acquireArg : Any.t.{g+1} :=
                    ((([Vptr (blk_l, ofs_l)] : List val.{g+1})↑) :
                      Any.t.{g+1})
                  cForceT lockMeta
                  cForceT acquireArg
                  cStepsT
                  dsimp [LockA.acquire_spec, SchA.fspec_sch, fspec_winv,
                    fspec_mk, fspec_simple, lockMeta, acquireArg]
                  iapply (wsim_assume_tgt_WP (Γ := Γ) (α := α) (β := β)
                    (Ew := (↑N : CoPset)) (E := (↑N : CoPset)))
                  · rfl
                  · rfl
                  dsimp [WP_remainder, WP.remainder, fspec_winv, fspec_mk,
                    fspec_simple, lockMeta, acquireArg]
                  isplitl [Htid Lock]
                  · isplitl [Htid]
                    · iexact Htid
                    · isplitl []
                      · ipure_intro; rfl
                      · isplitl []
                        · ipure_intro; rfl
                        · iexact Lock
                  · cStepsT
                    cStepsT
                    unfold LockA.acquire
                    cNormT
                    iapply (wsim_yield_i_i (Γ := Γ) («Σ» := «Σ») (α := α)
                      (β := β) (τ := τ)
                      (E := ((↑N : CoPset) \ (↑N : CoPset)))
                      (Es := (↑N : CoPset)) (Et := (↑N : CoPset))
                      (g := ibot))
                    · exact HYieldSp
                    · exact HYieldSpT
                    · exact msk_scp_true_img LockA.scopes
                    · simp [msk_scp, msk_true, subevent_call_cris_eq]
                    · exact fun _ hp => hp
                    · rfl
                    · isplitl [IST]
                      · iexact IST
                      · iintro IST
                        cStepsT
                        iintro %ret
                        cStepsT
                        iintro GRT
                        cStepsT
                        icases GRT with ⟨WINV2, Htid2, Hret, Htrue, TKN, P⟩
                        ipure Hret
                        subst ret
                        cStepsT
                        iapply (wsim_init_winv (Γ := Γ) (α := α) (β := β)
                          (Ew := ((↑N : CoPset) \ (↑N : CoPset)))
                          (E := ((↑N : CoPset) \ (↑N : CoPset)))
                          (Ew' := (↑N : CoPset)) (E' := (↑N : CoPset)))
                        isplitl [WINV2]
                        · iexact WINV2
                        · have hUnion :
                              ((↑N : CoPset) \ (↑N : CoPset)) ∪
                                  (↑N : CoPset) = (↑N : CoPset) := by
                            set_solver
                          rw [hUnion]
                          simp only [Any.upcast_downcast]
                          cNormT
                          iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (τ := τ) (Es := (↑N : CoPset))
                            (g := ibot) (mtid := mtid) (stid := stid))
                          · exact HYieldSp
                          · exact HNoYieldSpecT
                          · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
                          · isplitl [IST]
                            · iexact IST
                            · isplitl [Htid2]
                              · iexact Htid2
                              · iintro IST
                                iintro Htid
                                ihave HP := lock_P_elim (Γ := Γ) («Σ» := «Σ»)
                                  (α := α) (β := β) (τ := τ)
                                  (loc := (blk_v, ofs_v)) (γ := γ_v) $$ P
                                icases HP with ⟨%x, HP⟩
                                icases HP with ⟨PT, PAUTH⟩
                                letI : memGS «Σ» :=
                                  subHG_memGS (Γ := Γ) («Σ» := «Σ»)
                                    (inferInstance : memGS Γ.toGRA)
                                have HNoMemLoadSpecT :
                                    PartialMap.get?
                                        ((∅ : specmap.{g+1} «Σ»).1)
                                        (fname.funid (fn_name MemHdr.load.{g+1})) =
                                      none := by
                                  change PartialMap.get?
                                    (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
                                    (fname.funid (fn_name MemHdr.load.{g+1})) = none
                                  exact Iris.Std.lookup_empty
                                letI : COptionNorm
                                    (PartialMap.get?
                                      ((∅ : specmap.{g+1} «Σ»).1)
                                      (fname.funid (fn_name MemHdr.load.{g+1})))
                                    none := ⟨HNoMemLoadSpecT⟩
                                letI cMaskPassLoad :
                                    CMaskPass
                                      (msk_real (msk_scp CRIS.SpinLockMainI.scopes
                                        (msk_true («Σ» := «Σ»))))
                                      (subevent (E := callE.{g+1})
                                        (F := crisE.{g+1} «Σ») Any.t.{g+1}
                                        (callE.Call (fn_name MemHdr.load.{g+1})
                                          ((([Vptr (blk_v, ofs_v)] : List val.{g+1})↑) :
                                            Any.t.{g+1}))) :=
                                  { eq := by
                                      simp [msk_real, msk_scp, msk_true,
                                        subevent_call_cris_eq] }
                                cNormT
                                iapply wsim_tau_tgt
                                _atomicRewriteT
                                  (unfold SModTr.HoareCall; rw [HNoMemLoadSpecT])
                                cNormT
                                try unfold SModTr.triggerCall
                                try unfold itreeS.trigger
                                try unfold ITree.trigger
                                try unfold itreeS.vis
                                rw [SBRed.vis]
                                simp [cMaskPassLoad.eq, SBRed.ret]
                                have HfindLoad := mi_fl_tgt_lookup_mem_load
                                  (Γ := Γ) («Σ» := «Σ») (α := α)
                                  (β := β) (τ := τ) N sp_s sp_t
                                iapply (MemTactics.wsim_mem_load (Γ := Γ)
                                  («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                                  (fl_s := sandbox_fnsemmap (Mod.fnsems (MA
                                    (Γ := Γ) («Σ» := «Σ») (α := α)
                                    (β := β) (τ := τ) N sp_s sp_t)))
                                  (fl_t := sandbox_fnsemmap (Mod.fnsems (MI
                                    (Γ := Γ) («Σ» := «Σ») (α := α)
                                    (β := β) (τ := τ) N sp_s sp_t)))
                                  (Ist := IstFull (Γ := Γ) («Σ» := «Σ»)
                                    (α := α) (β := β) (τ := τ) N sp_s sp_t STATE)
                                  (RR := ist_with_eq (IstFull (Γ := Γ)
                                    («Σ» := «Σ») (α := α) (β := β)
                                    (τ := τ) N sp_s sp_t STATE))
                                  (ps := true) (pt := true)
                                  (sp := sp_s) (b := blk_v) (ofs := ofs_v)
                                  (q := (1 : Qp))
                                  (v := (Vint x.down.down : val.{g+1}))
                                  (msk := CRIS.MemA.mask («Σ» := «Σ»))
                                  (k_s := _) (k_t := _)
                                  (E1 := (↑N : CoPset))
                                  (E2 := (↑N : CoPset)) (grel := ibot)
                                  HfindLoad (memA_mask_img («Σ» := «Σ»))) $$ PT [-]
                                iintro PT
                                letI hLoadDown : COptionNorm
                                    (Any.downcast (T := val.{g+1})
                                      (((Vint x.down.down : val.{g+1})↑) :
                                        Any.t.{g+1}))
                                    (some (Vint x.down.down : val.{g+1})) := ⟨by
                                  exact Any.upcast_downcast
                                    (Vint x.down.down : val.{g+1})⟩
                                cNormT
                                iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ»)
                                  (α := α) (β := β) (τ := τ)
                                  (Es := (↑N : CoPset)) (g := ibot)
                                  (mtid := mtid) (stid := stid))
                                · exact HYieldSp
                                · exact HNoYieldSpecT
                                · simp [msk_real, msk_scp, msk_true,
                                    subevent_call_cris_eq]
                                · isplitl [IST]
                                  · iexact IST
                                  · isplitl [Htid]
                                    · iexact Htid
                                    · iintro IST
                                      iintro Htid
                                      letI hLoadArg : COptionNorm
                                          (pargs [Tint] [Vint x.down.down])
                                          (some (zOfInt x.down.down : Z.{g+1})) :=
                                        ⟨rfl⟩
                                      cNormT
                                      cNormT
                                      rw [hLoadArg.eq]
                                      cNormT
                                      iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ»)
                                        (α := α) (β := β) (τ := τ)
                                        (Es := (↑N : CoPset)) (g := ibot)
                                        (mtid := mtid) (stid := stid))
                                      · exact HYieldSp
                                      · exact HNoYieldSpecT
                                      · simp [msk_real, msk_scp, msk_true,
                                          subevent_call_cris_eq]
                                      · isplitl [IST]
                                        · iexact IST
                                        · isplitl [Htid]
                                          · iexact Htid
                                          · iintro IST
                                            iintro Htid
                                            have HNoMemStoreSpecT :
                                                PartialMap.get?
                                                  ((∅ : specmap.{g+1} «Σ»).1)
                                                  (fname.funid
                                                    (fn_name MemHdr.store.{g+1})) = none := by
                                              change PartialMap.get?
                                                (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
                                                (fname.funid
                                                  (fn_name MemHdr.store.{g+1})) = none
                                              exact Iris.Std.lookup_empty
                                            letI : COptionNorm
                                                (PartialMap.get?
                                                  ((∅ : specmap.{g+1} «Σ»).1)
                                                  (fname.funid
                                                    (fn_name MemHdr.store.{g+1})))
                                                none := ⟨HNoMemStoreSpecT⟩
                                            letI cMaskPassStore :
                                                CMaskPass
                                                  (msk_real
                                                    (msk_scp CRIS.SpinLockMainI.scopes
                                                      (msk_true («Σ» := «Σ»))))
                                                  (subevent (E := callE.{g+1})
                                                    (F := crisE.{g+1} «Σ»)
                                                    Any.t.{g+1}
                                                    (callE.Call
                                                      (fn_name MemHdr.store.{g+1})
                                                      ((([Vptr (blk_v, ofs_v),
                                                        Vint (x.down.down + Int.ofNat 1)] :
                                                          List val.{g+1})↑) :
                                                        Any.t.{g+1}))) :=
                                              { eq := by
                                                  simp [msk_real, msk_scp,
                                                    msk_true, subevent_call_cris_eq] }
                                            cNormT
                                            iapply wsim_tau_tgt
                                            _atomicRewriteT
                                              (unfold SModTr.HoareCall;
                                                rw [HNoMemStoreSpecT])
                                            cNormT
                                            try unfold SModTr.triggerCall
                                            try unfold itreeS.trigger
                                            try unfold ITree.trigger
                                            try unfold itreeS.vis
                                            rw [SBRed.vis]
                                            simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq, SBRed.ret]
                                            have HfindStore :=
                                              mi_fl_tgt_lookup_mem_store
                                                (Γ := Γ) («Σ» := «Σ») (α := α)
                                                (β := β) (τ := τ) N sp_s sp_t
                                            iapply (MemTactics.wsim_mem_store
                                              (Γ := Γ) («Σ» := «Σ») (α := α)
                                              (β := β) (τ := τ)
                                              (fl_s := sandbox_fnsemmap
                                                (Mod.fnsems (MA (Γ := Γ)
                                                  («Σ» := «Σ») (α := α) (β := β)
                                                  (τ := τ) N sp_s sp_t)))
                                              (fl_t := sandbox_fnsemmap
                                                (Mod.fnsems (MI (Γ := Γ)
                                                  («Σ» := «Σ») (α := α) (β := β)
                                                  (τ := τ) N sp_s sp_t)))
                                              (Ist := IstFull (Γ := Γ) («Σ» := «Σ»)
                                                (α := α) (β := β) (τ := τ)
                                                N sp_s sp_t STATE)
                                              (RR := ist_with_eq (IstFull (Γ := Γ)
                                                («Σ» := «Σ») (α := α) (β := β)
                                                (τ := τ) N sp_s sp_t STATE))
                                              (ps := true) (pt := true)
                                              (sp := sp_s) (b := blk_v) (ofs := ofs_v)
                                              (v := (Vint (x.down.down + Int.ofNat 1) :
                                                val.{g+1}))
                                              (v' := (Vint x.down.down : val.{g+1}))
                                              (msk := CRIS.MemA.mask («Σ» := «Σ»))
                                              (k_s := _) (k_t := _)
                                              (E1 := (↑N : CoPset))
                                              (E2 := (↑N : CoPset)) (grel := ibot)
                                              HfindStore (memA_mask_img («Σ» := «Σ»))) $$ PT [-]
                                            iintro PT
                                            letI hStoreDown : COptionNorm
                                                (Any.downcast (T := val.{g+1})
                                                  (((Vint 0 : val.{g+1})↑) :
                                                    Any.t.{g+1}))
                                                (some (Vint 0 : val.{g+1})) := ⟨by
                                              exact Any.upcast_downcast
                                                (Vint 0 : val.{g+1})⟩
                                            cNormT
                                            iapply (wsim_yield_tgt_ir (Γ := Γ)
                                              («Σ» := «Σ») (α := α) (β := β)
                                              (τ := τ) (Es := (↑N : CoPset))
                                              (g := ibot) (mtid := mtid)
                                              (stid := stid))
                                            · exact HYieldSp
                                            · exact HNoYieldSpecT
                                            · simp [msk_real, msk_scp, msk_true,
                                                subevent_call_cris_eq]
                                            · isplitl [IST]
                                              · iexact IST
                                              · isplitl [Htid]
                                                · iexact Htid
                                                · iintro IST
                                                  iintro Htid
                                                  letI : spinlockmainG «Σ» :=
                                                    subHG_spinlockmainG (Γ := Γ)
                                                      («Σ» := «Σ»)
                                                      (inferInstance :
                                                        spinlockmainG Γ.toGRA)
                                                  ihave Hcounter :
                                                      iprop(own
                                                          (A := SpinLockMainRA.{g+1})
                                                          γ_v
                                                          (ULift.up
                                                            (●F (zOfInt x.down.down :
                                                              ZR.{g+1}) :
                                                              SpinLockMainInnerRA.{g+1}) :
                                                            SpinLockMainRA.{g+1}) ∗
                                                        own
                                                          (A := SpinLockMainRA.{g+1})
                                                          γ_v
                                                          (ULift.up
                                                            (◯F{(1 : Qp) / 2}
                                                              (zOfInt 0 : ZR.{g+1}) :
                                                              SpinLockMainInnerRA.{g+1}) :
                                                            SpinLockMainRA.{g+1}) :
                                                        iProp «Σ») $$ [PAUTH Tkn]
                                                  · isplitl [PAUTH]
                                                    · iexact PAUTH
                                                    · iexact Tkn
                                                  imod (spinlockmain_incr_update
                                                    (γ := γ_v) (x := x.down.down)) $$
                                                    Hcounter with ⟨PAUTH, Tkn⟩
                                                  cNormT
                                                  have hReleaseFspNorm : COptionNorm
                                                      (fsp_some (fspec_to_rel
                                                        (LockA.release_spec (Γ := Γ)
                                                          («Σ» := «Σ») (α := α)
                                                          (β := β) (τ := τ)
                                                          (↑N : CoPset))))
                                                      (some (fspec_to_rel
                                                        (LockA.release_spec (Γ := Γ)
                                                          («Σ» := «Σ») (α := α)
                                                          (β := β) (τ := τ)
                                                          (↑N : CoPset)))) := ⟨rfl⟩
                                                  letI : COptionNorm
                                                      (fsp_some (fspec_to_rel
                                                        (LockA.release_spec (Γ := Γ)
                                                          («Σ» := «Σ») (α := α)
                                                          (β := β) (τ := τ)
                                                          (↑N : CoPset))))
                                                      (some (fspec_to_rel
                                                        (LockA.release_spec (Γ := Γ)
                                                          («Σ» := «Σ») (α := α)
                                                          (β := β) (τ := τ)
                                                          (↑N : CoPset)))) :=
                                                    hReleaseFspNorm
                                                  letI cMaskPassRelease :
                                                      CMaskPass
                                                        (msk_real (msk_scp
                                                          CRIS.SpinLockMainI.scopes
                                                          (msk_true («Σ» := «Σ»))))
                                                        (subevent (E := callE.{g+1})
                                                          (F := crisE.{g+1} «Σ»)
                                                          Any.t.{g+1}
                                                          (callE.Call
                                                            (fn_name
                                                              SpinLockHdr.release.{g+1})
                                                            ((([Vptr (blk_l, ofs_l)] :
                                                              List val.{g+1})↑) :
                                                              Any.t.{g+1}))) :=
                                                    { eq := by
                                                        simp [msk_real, msk_scp,
                                                          msk_true,
                                                          subevent_call_cris_eq] }
                                                  have HNoReleaseSpecT :
                                                      PartialMap.get?
                                                        ((∅ : specmap.{g+1} «Σ»).1)
                                                        (fname.funid (fn_name
                                                          SpinLockHdr.release.{g+1})) =
                                                        none := by
                                                    change PartialMap.get?
                                                      (∅ : GMap fname
                                                        (fspec_rel.{g+1} «Σ»))
                                                      (fname.funid (fn_name
                                                        SpinLockHdr.release.{g+1})) =
                                                      none
                                                    exact Iris.Std.lookup_empty
                                                  letI : COptionNorm
                                                      (PartialMap.get?
                                                        ((∅ : specmap.{g+1} «Σ»).1)
                                                        (fname.funid (fn_name
                                                          SpinLockHdr.release.{g+1})))
                                                      none := ⟨HNoReleaseSpecT⟩
                                                  iapply wsim_tau_tgt
                                                  simp [HNoReleaseSpecT]
                                                  cNormT
                                                  have HfindRelease :=
                                                    mi_fl_tgt_lookup_spinlock_release
                                                      (Γ := Γ) («Σ» := «Σ»)
                                                      (α := α) (β := β) (τ := τ)
                                                      N sp_s sp_t
                                                  iapply wsim_inline_tgt
                                                  · exact HfindRelease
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
                                                  let lockMeta :
                                                      (LockA.release_spec (Γ := Γ)
                                                        («Σ» := «Σ») (α := α)
                                                        (β := β) (τ := τ)
                                                        (↑N : CoPset)).meta :=
                                                    ((stid, mtid),
                                                      (γ_l, Vptr (blk_l, ofs_l),
                                                        Sigma.mk 0
                                                          (SpinLockMainA.lock_P
                                                            (Γ := Γ) («Σ» := «Σ»)
                                                            (α := α) (β := β)
                                                            (τ := τ) (blk_v, ofs_v)
                                                            γ_v)))
                                                  let releaseArg : Any.t.{g+1} :=
                                                    ((([Vptr (blk_l, ofs_l)] :
                                                      List val.{g+1})↑) : Any.t.{g+1})
                                                  cForceT lockMeta
                                                  cForceT releaseArg
                                                  cStepsT
                                                  dsimp [LockA.release_spec,
                                                    SchA.fspec_sch, fspec_winv,
                                                    fspec_mk, fspec_simple,
                                                    lockMeta, releaseArg]
                                                  iapply (wsim_assume_tgt_WP
                                                    (Γ := Γ) (α := α) (β := β)
                                                    (Ew := (↑N : CoPset))
                                                    (E := (↑N : CoPset)))
                                                  · rfl
                                                  · rfl
                                                  dsimp [WP_remainder,
                                                    WP.remainder, fspec_winv,
                                                    fspec_mk, fspec_simple,
                                                    lockMeta, releaseArg]
                                                  isplitl [Htid TKN PT PAUTH]
                                                  · isplitl [Htid]
                                                    · iexact Htid
                                                    · isplitl []
                                                      · ipure_intro; rfl
                                                      · isplitl []
                                                        · ipure_intro; rfl
                                                        · isplitl []
                                                          · iexact Lock
                                                          · isplitl [TKN]
                                                            · iexact TKN
                                                            · iapply (lock_P_intro
                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                (α := α) (β := β)
                                                                (τ := τ)
                                                                (loc := (blk_v, ofs_v))
                                                                (γ := γ_v))
                                                              iexists
                                                                (ULift.up
                                                                  (zOfInt
                                                                    (x.down.down +
                                                                      Int.ofNat 1) :
                                                                    Z.{g+1}))
                                                              isplitl [PT]
                                                              · iexact PT
                                                              · iexact PAUTH
                                                  · cStepsT
                                                    cStepsT
                                                    unfold LockA.release
                                                    cNormT
                                                    iapply (wsim_yield_i_i (Γ := Γ) («Σ» := «Σ»)
                                                      (α := α) (β := β) (τ := τ)
                                                      (E := ((↑N : CoPset) \ (↑N : CoPset)))
                                                      (Es := (↑N : CoPset)) (Et := (↑N : CoPset))
                                                      (g := ibot))
                                                    · exact HYieldSp
                                                    · exact HYieldSpT
                                                    · exact msk_scp_true_img LockA.scopes
                                                    · simp [msk_scp, msk_true, subevent_call_cris_eq]
                                                    · exact fun _ hp => hp
                                                    · rfl
                                                    · isplitl [IST]
                                                      · iexact IST
                                                      · iintro IST
                                                        cStepsT
                                                        iintro %ret
                                                        cStepsT
                                                        iintro GRT
                                                        cStepsT
                                                        icases GRT with ⟨WINV2, Htid2, Hret, Hundef⟩
                                                        ipure Hret
                                                        subst ret
                                                        cStepsT
                                                        iapply (wsim_init_winv (Γ := Γ) (α := α) (β := β)
                                                          (Ew := ((↑N : CoPset) \ (↑N : CoPset)))
                                                          (E := ((↑N : CoPset) \ (↑N : CoPset)))
                                                          (Ew' := (↑N : CoPset)) (E' := (↑N : CoPset)))
                                                        isplitl [WINV2]
                                                        · iexact WINV2
                                                        · rw [hUnion]
                                                          simp only [Any.upcast_downcast]
                                                          cNormT
                                                          iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ»)
                                                            (α := α) (β := β) (τ := τ)
                                                            (Es := (↑N : CoPset)) (g := ibot)
                                                            (mtid := mtid) (stid := stid))
                                                          · exact HYieldSp
                                                          · exact HNoYieldSpecT
                                                          · simp [msk_real, msk_scp, msk_true,
                                                              subevent_call_cris_eq]
                                                          · isplitl [IST]
                                                            · iexact IST
                                                            · isplitl [Htid2]
                                                              · iexact Htid2
                                                              · iintro IST
                                                                iintro Htid
                                                                iapply wsim_yield_src
                                                                cNormS
                                                                iapply wsim_choose_src
                                                                iexists (((SpinLockMainHdr.ret_sany
                                                                  (SpinLockMainHdr.val_shrink
                                                                    (Vundef : val.{g+1})))↑) : Any.t.{g+1})
                                                                cNormS
                                                                dsimp [SpinLockMainA.incr_spec,
                                                                  SchA.fspec_sch]
                                                                iapply (wsim_guarantee_src_WP
                                                                  (Γ := Γ) («Σ» := «Σ»)
                                                                  (α := α) (β := β)
                                                                  (fl_s := sandbox_fnsemmap
                                                                    (Mod.fnsems (MA (Γ := Γ)
                                                                      («Σ» := «Σ») (α := α)
                                                                      (β := β) (τ := τ) N
                                                                      sp_s sp_t)))
                                                                  (fl_t := sandbox_fnsemmap
                                                                    (Mod.fnsems (MI (Γ := Γ)
                                                                      («Σ» := «Σ») (α := α)
                                                                      (β := β) (τ := τ) N
                                                                      sp_s sp_t)))
                                                                  (Ist := IstFull (Γ := Γ)
                                                                    («Σ» := «Σ») (α := α)
                                                                    (β := β) (τ := τ)
                                                                    N sp_s sp_t STATE)
                                                                  (R_s := Any.t.{g+1})
                                                                  (R_t := Any.t.{g+1})
                                                                  (g := ibot)
                                                                  (RR := ist_with_eq
                                                                    (IstFull (Γ := Γ)
                                                                      («Σ» := «Σ») (α := α)
                                                                      (β := β) (τ := τ)
                                                                      N sp_s sp_t STATE))
                                                                  (ps := true) (pt := true)
                                                                  (k_s := _) (i_t := _)
                                                                  (Ew := (↑N : CoPset))
                                                                  (E := (↑N : CoPset))
                                                                  (i := fspec_winv_postcond (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                                                                    _ _ _ _ _))
                                                                · intro x hx
                                                                  exact hx
                                                                · intro x hx
                                                                  exact hx
                                                                · isplitl [Htid Tkn]
                                                                  · dsimp [WP_remainder,
                                                                      WP.remainder,
                                                                      fspec_winv_postcond,
                                                                      fspec_winv, fspec_mk,
                                                                      fspec_simple,
                                                                      SpinLockMainA.incr_spec]
                                                                    isplitl [Htid]
                                                                    · iexact Htid
                                                                    · isplitl []
                                                                      · ipure_intro
                                                                        rfl
                                                                      · isplitl []
                                                                        · ipure_intro
                                                                          rfl
                                                                        · iexact Tkn
                                                                  · cNormS
                                                                    cNormT
                                                                    iapply wsim_ret
                                                                    iunfold ist_with_eq
                                                                    isplitl []
                                                                    · ipure_intro
                                                                      rfl
                                                                    · iexact IST

@[rocq_alias MainIA.main_simF]
theorem main_simF (N : Namespace)
    (sp_s sp_t sp_user_s sp_user_t : specmap.{g+1} «Σ»)
    (_SchInSp_s : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user_s (↑N : CoPset) ⊆ sp_s)
    (_SchInSp_t : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user_t (↑N : CoPset) ⊆ sp_t)
    (_MainInSp : CRIS.SpinLockMainA.sp (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) (↑N : CoPset) ⊆ sp_user_s) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp_s sp_t)
      (Kt := MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp_s sp_t)
      (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp_s sp_t)
      fname.entry := by
  iunfold ISim.sim_fun
  iintro %STATE %WFS %WFT %fs %Hfs
  have Hright := lookup_fnsems_None
    (m1 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_t)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_s)
    (k := fname.entry)
    (spinLockA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) N sp_t fname.entry
      (by decide) (by decide) (by decide))
    (memA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_s fname.entry
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have HfindS := lookup_fnsems_r2
    (m1 := SpinLockMainA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_s)
    (m2 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp_t ★
        MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_s)
    (k := fname.entry)
    (v := some (msk_scp CRIS.SpinLockMainA.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_s
        (fsp_some (fspec_to_rel
          (CRIS.SpinLockMainA.main_spec (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) N)),
          CRIS.SpinLockMainA.main («Σ» := «Σ»))))
    (spinLockMainA_fnsems_lookup_main (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) N sp_s)
    Hright
  rw [sandbox_fnsemmap_lookup, HfindS] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (msk_real (msk_scp CRIS.SpinLockMainI.scopes msk_true),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (none, CRIS.SpinLockMainI.main («Σ» := «Σ»))))
  isplitl []
  · ipure_intro
    have HfindT := lookup_fnsems_r2
      (m1 := SpinLockMainI (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ))
      (m2 := SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) N sp_t ★
          MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_s)
      (k := fname.entry)
      (v := some (msk_real (msk_scp CRIS.SpinLockMainI.scopes msk_true),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none, CRIS.SpinLockMainI.main («Σ» := «Σ»))))
      (spinLockMainI_fnsems_lookup_main (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))
      Hright
    rw [sandbox_fnsemmap_lookup, HfindT]
    rfl
  · _cStart_fun_body
    rename_i arg
    irename: (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) N sp_s sp_t STATE) => IST
    cStepsS
    iintro %x
    rcases x with ⟨⟨stid, mtid⟩, xmeta⟩
    cases xmeta
    cStepsS
    iintro %varg
    cStepsS
    iintro ASM
    iunfold CRIS.SpinLockMainA.main_spec, SchA.fspec_sch, fspec_winv,
      fspec_trivial, fspec_mk in ASM
    icases ASM with ⟨WINV, ASM⟩
    icases ASM with ⟨Htid, Harg⟩
    ipure Harg
    subst varg
    cStepsS
    cStepsT
    unfold CRIS.SpinLockMainA.main CRIS.SpinLockMainI.main
    cStepsS
    cStepsT
    have HYieldSpBase :
        PartialMap.get? (SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) sp_user_s (↑N : CoPset)).1
          (fname.funid (fn_name SchHdr.yield.{g})) =
          some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (↑N : CoPset))) := by
      unfold SchA.sp
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne (by decide)]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne (by decide)]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert]
    have HYieldSp :
        PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{g})) =
          fsp_some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (↑N : CoPset))) := by
      exact _SchInSp_s.1 _ _ HYieldSpBase
    have HYieldSpTBase :
        PartialMap.get? (SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) sp_user_t (↑N : CoPset)).1
          (fname.funid (fn_name SchHdr.yield.{g})) =
          some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (↑N : CoPset))) := by
      unfold SchA.sp
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne (by decide)]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne (by decide)]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert]
    have HYieldSpT :
        PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{g})) =
          fsp_some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (↑N : CoPset))) := by
      exact _SchInSp_t.1 _ _ HYieldSpTBase
    have HNoYieldSpecT :
        PartialMap.get? (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
          (fname.funid (fn_name SchHdr.yield.{g})) = none := by
      exact Iris.Std.lookup_empty
    iapply (wsim_init_winv (Γ := Γ) (α := α) (β := β)
      (Ew := ∅) (E := ∅) (Ew' := (↑N : CoPset)) (E' := (↑N : CoPset)))
    isplitl [WINV]
    · iexact WINV
    · rw [Iris.Std.LawfulSet.union_empty_left]
      iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) (Es := (↑N : CoPset)) (g := ibot) (mtid := mtid)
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
            letI cMaskPassAlloc :
                CMaskPass
                  (msk_real (msk_scp CRIS.SpinLockMainI.scopes
                    (msk_true («Σ» := «Σ»))))
                  (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                    Any.t.{g+1}
                    (callE.Call (fn_name MemHdr.alloc.{g+1})
                      ((([Vint (Int.ofNat 1)] : List val.{g+1})↑) :
                        Any.t.{g+1}))) :=
              { eq := by
                  simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq] }
            _atomicRewriteT
              (unfold SModTr.HoareCall; rw [HNoMemAllocSpecT])
            cNormT
            try unfold SModTr.triggerCall
            try unfold itreeS.trigger
            try unfold ITree.trigger
            try unfold itreeS.vis
            rw [SBRed.vis]
            simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq, SBRed.ret]
            iapply (MemTactics.wsim_mem_alloc (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) (sp := sp_s) (sz := 1)
              (msk := CRIS.MemA.mask («Σ» := «Σ»)))
            · exact mi_fl_tgt_lookup_mem_alloc (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ) N sp_s sp_t
            · exact memA_mask_img («Σ» := «Σ»)
            · exact mem_alloc_one_size
            · iintro %blk
              iintro Hpts
              simp [Any.upcast_downcast]
              cStepsT
              cNormT
              iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) (Es := (↑N : CoPset)) (g := ibot)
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
                    letI cMaskPassStore :
                        CMaskPass
                          (msk_real (msk_scp CRIS.SpinLockMainI.scopes
                            (msk_true («Σ» := «Σ»))))
                          (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                            Any.t.{g+1}
                            (callE.Call (fn_name MemHdr.store.{g+1})
                              ((([Vptr (blk, 0), Vint 0] : List val.{g+1})↑) :
                                Any.t.{g+1}))) :=
                      { eq := by
                          simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq] }
                    cNormT
                    iapply wsim_tau_tgt
                    _atomicRewriteT
                      (unfold SModTr.HoareCall; rw [HNoMemStoreSpecT])
                    cNormT
                    try unfold SModTr.triggerCall
                    try unfold itreeS.trigger
                    try unfold ITree.trigger
                    try unfold itreeS.vis
                    rw [SBRed.vis]
                    simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq, SBRed.ret]
                    have HfindStore :=
                      mi_fl_tgt_lookup_mem_store (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) (τ := τ) N sp_s sp_t
                    ihave Hpt :
                        mem_points_to_singleton («Σ» := «Σ») (blk, 0)
                          (DFrac.own (1 : Qp)) Vundef $$ [Hpts]
                    · iapply (mem_points_to_singleton_of_singleton («Σ» := «Σ»)
                        (loc := (blk, 0))
                        (q := DFrac.own (1 : Qp)) (v := Vundef))
                      iexact Hpts
                    iapply (MemTactics.wsim_mem_store (Γ := Γ) («Σ» := «Σ»)
                      (α := α) (β := β) (τ := τ)
                      (fl_s := sandbox_fnsemmap (Mod.fnsems
                        (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) N sp_s sp_t)))
                      (fl_t := sandbox_fnsemmap (Mod.fnsems
                        (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) N sp_s sp_t)))
                      (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α)
                        (β := β) (τ := τ) N sp_s sp_t STATE)
                      (RR := ist_with_eq (IstFull (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) (τ := τ) N sp_s sp_t STATE))
                      (ps := true) (pt := true) (sp := sp_s)
                      (b := blk) (ofs := 0) (v := Vint 0) (v' := Vundef)
                      (k_s := _) (k_t := _)
                      (E1 := (↑N : CoPset)) (E2 := (↑N : CoPset))
                      (grel := ibot) (msk := CRIS.MemA.mask («Σ» := «Σ»))
                      HfindStore (memA_mask_img («Σ» := «Σ»))) $$ Hpt [-]
                    iintro Hpts0
                    cNormT
                    iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ») (α := α)
                      (β := β) (τ := τ) (Es := (↑N : CoPset)) (g := ibot)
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
                          letI : spinlockmainG «Σ» :=
                            subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
                              (inferInstance : spinlockmainG Γ.toGRA)
                          have HcounterValid :
                              ✓ ((ULift.up
                                  (●F (zOfInt (0 : Int) : ZR.{g+1}) :
                                    SpinLockMainInnerRA.{g+1}) :
                                  SpinLockMainRA.{g+1}) •
                                (ULift.up
                                  (◯F (zOfInt (0 : Int) : ZR.{g+1}) :
                                    SpinLockMainInnerRA.{g+1}) :
                                  SpinLockMainRA.{g+1})) := by
                            change ✓ (((●F (zOfInt (0 : Int) : ZR.{g+1}) :
                              SpinLockMainInnerRA.{g+1}) •
                              (◯F (zOfInt (0 : Int) : ZR.{g+1}) :
                                SpinLockMainInnerRA.{g+1})) :
                              SpinLockMainInnerRA.{g+1})
                            exact Iris.Discrete.FracAuth.valid (F := Qp) (A := ZR.{g+1})
                              (a := (zOfInt (0 : Int) : ZR.{g+1})) trivial
                          imod (own_alloc («Σ» := «Σ») (A := SpinLockMainRA.{g+1})
                            (a := ((ULift.up
                                (●F (zOfInt (0 : Int) : ZR.{g+1}) :
                                  SpinLockMainInnerRA.{g+1}) :
                                SpinLockMainRA.{g+1}) •
                              (ULift.up
                                (◯F (zOfInt (0 : Int) : ZR.{g+1}) :
                                  SpinLockMainInnerRA.{g+1}) :
                                SpinLockMainRA.{g+1}))) HcounterValid) as (γ) Hcounter
                          ieval (rewrite [own_op]) in Hcounter
                          icases Hcounter with ⟨B, W⟩
                          have hNewlockFspNorm : COptionNorm
                              (fsp_some (fspec_to_rel (LockA.newlock_spec (Γ := Γ)
                                («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                                (↑N : CoPset))))
                              (some (fspec_to_rel (LockA.newlock_spec (Γ := Γ)
                                («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                                (↑N : CoPset)))) := ⟨rfl⟩
                          letI : COptionNorm
                              (fsp_some (fspec_to_rel (LockA.newlock_spec (Γ := Γ)
                                («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                                (↑N : CoPset))))
                              (some (fspec_to_rel (LockA.newlock_spec (Γ := Γ)
                                («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                                (↑N : CoPset)))) := hNewlockFspNorm
                          letI cMaskPassNewlock :
                              CMaskPass
                                (msk_real (msk_scp CRIS.SpinLockMainI.scopes
                                  (msk_true («Σ» := «Σ»))))
                                (subevent (E := callE.{g+1})
                                  (F := crisE.{g+1} «Σ») Any.t.{g+1}
                                  (callE.Call (fn_name SpinLockHdr.newlock.{g+1})
                                    ((([] : List val.{g+1})↑) : Any.t.{g+1}))) :=
                            { eq := by
                                simp [msk_real, msk_scp, msk_true,
                                  subevent_call_cris_eq] }
                          have HNoNewlockSpecT :
                              PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                                (fname.funid
                                  (fn_name SpinLockHdr.newlock.{g+1})) = none := by
                            change PartialMap.get?
                              (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
                              (fname.funid
                                (fn_name SpinLockHdr.newlock.{g+1})) = none
                            exact Iris.Std.lookup_empty
                          letI : COptionNorm
                              (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                                (fname.funid
                                  (fn_name SpinLockHdr.newlock.{g+1}))) none :=
                            ⟨HNoNewlockSpecT⟩
                          iapply wsim_tau_tgt
                          simp [HNoNewlockSpecT]
                          cNormT
                          have HfindNewlock := mi_fl_tgt_lookup_spinlock_newlock
                            (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                            N sp_s sp_t
                          iapply wsim_inline_tgt
                          · exact HfindNewlock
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
                          let lockP : Sigma (fun n : Nat => GTerm.t α n) :=
                            Sigma.mk 0 (SpinLockMainA.lock_P (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (τ := τ) (blk, 0) γ)
                          let newlockMeta :
                              (LockA.newlock_spec (Γ := Γ) («Σ» := «Σ»)
                                (α := α) (β := β) (τ := τ) (↑N : CoPset)).meta :=
                            ((stid, mtid), lockP)
                          let newlockArg : Any.t.{g+1} :=
                            ((([] : List val.{g+1})↑) : Any.t.{g+1})
                          cForceT newlockMeta
                          cForceT newlockArg
                          cStepsT
                          dsimp [LockA.newlock_spec, SchA.fspec_sch, fspec_winv,
                            fspec_mk, fspec_simple, newlockMeta, newlockArg, lockP]
                          iapply (wsim_assume_tgt_WP (Γ := Γ) (α := α) (β := β)
                            (Ew := (↑N : CoPset)) (E := (↑N : CoPset)))
                          · rfl
                          · rfl
                          dsimp [WP_remainder, WP.remainder, fspec_winv, fspec_mk,
                            fspec_simple, newlockMeta, newlockArg, lockP]
                          isplitl [Htid Hpts0 B]
                          · isplitl [Htid]
                            · iexact Htid
                            · isplitl []
                              · ipure_intro; rfl
                              · iapply (lock_P_intro (Γ := Γ) («Σ» := «Σ»)
                                  (α := α) (β := β) (τ := τ)
                                  (loc := (blk, 0)) (γ := γ))
                                iexists (ULift.up (zOfInt (0 : Int) : Z.{g+1}))
                                isplitl [Hpts0]
                                · iexact Hpts0
                                · iexact B
                          · cStepsT
                            cStepsT
                            unfold LockA.newlock
                            cNormT
                            iapply (wsim_yield_i_i (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (τ := τ)
                              (E := ((↑N : CoPset) \ (↑N : CoPset)))
                              (Es := (↑N : CoPset)) (Et := (↑N : CoPset))
                              (g := ibot))
                            · exact HYieldSp
                            · exact HYieldSpT
                            · exact msk_scp_true_img LockA.scopes
                            · simp [msk_scp, msk_true, subevent_call_cris_eq]
                            · exact fun _ hp => hp
                            · rfl
                            · isplitl [IST]
                              · iexact IST
                              · iintro IST
                                cStepsT
                                iintro %vl
                                cStepsT
                                iintro %ret
                                cStepsT
                                iintro GRT
                                cStepsT
                                icases GRT with ⟨WINV2, Htid2, HretEq, GRT⟩
                                ipure HretEq
                                subst ret
                                icases GRT as (vl1) GRT
                                icases GRT as (γl) GRT
                                icases GRT with ⟨HvlEq, LockPost⟩
                                ipure HvlEq
                                have HvlVal : vl.down = vl1 := by
                                  exact eq_of_heq ((Any.upcast_inj
                                    (A := val.{g+1}) (B := val.{g+1})
                                    vl.down vl1 HvlEq).2)
                                subst vl1
                                iunfold LockA.is_lock in LockPost
                                icases LockPost as (bofs_l) LockPost
                                icases LockPost with ⟨HvlPtr, #Lock⟩
                                ipure HvlPtr
                                letI hNewlockRetDown : COptionNorm
                                    (Any.downcast (T := val.{g+1})
                                      (((vl.down : val.{g+1})↑) : Any.t.{g+1}))
                                    (some (vl.down : val.{g+1})) :=
                                  ⟨Any.upcast_downcast (vl.down : val.{g+1})⟩
                                iapply (wsim_init_winv (Γ := Γ) (α := α) (β := β)
                                  (Ew := ((↑N : CoPset) \ (↑N : CoPset)))
                                  (E := ((↑N : CoPset) \ (↑N : CoPset)))
                                  (Ew' := (↑N : CoPset)) (E' := (↑N : CoPset)))
                                isplitl [WINV2]
                                · iexact WINV2
                                · have hUnion :
                                      ((↑N : CoPset) \ (↑N : CoPset)) ∪
                                          (↑N : CoPset) = (↑N : CoPset) := by
                                    set_solver
                                  rw [hUnion]
                                  rw [hNewlockRetDown.eq]
                                  rw [HvlPtr]
                                  cNormT
                                  iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ»)
                                    (α := α) (β := β) (τ := τ)
                                    (Es := (↑N : CoPset)) (g := ibot)
                                    (mtid := mtid) (stid := stid))
                                  · exact HYieldSp
                                  · exact HNoYieldSpecT
                                  · simp [msk_real, msk_scp, msk_true,
                                      subevent_call_cris_eq]
                                  · isplitl [IST]
                                    · iexact IST
                                    · isplitl [Htid2]
                                      · iexact Htid2
                                      · iintro IST
                                        iintro Htid
                                        cNormT
                                        iapply wsim_yield_src
                                        cNormS
                                        iapply wsim_choose_src
                                        iexists (ULift.up
                                          ((Vptr bofs_l : val.{g+1}),
                                            (Vptr (blk, 0) : val.{g+1})))
                                        cNormS
                                        iapply wsim_yield_src
                                        icases (spinlockmain_frag_full_split
                                          (γ := γ)) $$ W with ⟨W1, W2⟩
                                        have HSpawnSpBase :
                                            PartialMap.get? (SchA.sp (Γ := Γ)
                                                («Σ» := «Σ») (α := α)
                                                (β := β) (τ := τ) sp_user_s
                                                (↑N : CoPset)).1
                                              (fname.funid (fn_name SchHdr.spawn.{g})) =
                                              some (fspec_to_rel (SchA.spawn_spec
                                                (Γ := Γ) («Σ» := «Σ») (α := α)
                                                (β := β) (τ := τ) sp_user_s)) := by
                                          unfold SchA.sp
                                          rw [Iris.Std.LawfulPartialMap.ofList_cons]
                                          rw [Iris.Std.lookup_insert_ne (by decide)]
                                          rw [Iris.Std.LawfulPartialMap.ofList_cons]
                                          rw [Iris.Std.lookup_insert]
                                        have HSpawnSp :
                                            PartialMap.get? sp_s.1
                                              (fname.funid (fn_name SchHdr.spawn.{g})) =
                                              fsp_some (fspec_to_rel (SchA.spawn_spec
                                                (Γ := Γ) («Σ» := «Σ») (α := α)
                                                (β := β) (τ := τ) sp_user_s)) := by
                                          exact _SchInSp_s.1 _ _ HSpawnSpBase
                                        letI : COptionNorm
                                            (PartialMap.get? sp_s.1
                                              (fname.funid (fn_name SchHdr.spawn.{g})))
                                            (some (fspec_to_rel (SchA.spawn_spec
                                              (Γ := Γ) («Σ» := «Σ») (α := α)
                                              (β := β) (τ := τ) sp_user_s))) := ⟨HSpawnSp⟩
                                        have HIncrSpBase :
                                            PartialMap.get?
                                                (SpinLockMainA.sp (Γ := Γ)
                                                  («Σ» := «Σ») (α := α)
                                                  (β := β) (τ := τ)
                                                  (↑N : CoPset)).1
                                                (fname.funid
                                                  (fn_name SpinLockMainHdr.incr.{g+1})) =
                                              some (fspec_to_rel
                                                (SpinLockMainA.incr_spec (Γ := Γ)
                                                  («Σ» := «Σ») (α := α)
                                                  (β := β) (τ := τ)
                                                  (↑N : CoPset))) := by
                                          unfold SpinLockMainA.sp
                                          rw [Iris.Std.LawfulPartialMap.ofList_cons]
                                          rw [Iris.Std.lookup_insert]
                                        have HIncrSp :
                                            PartialMap.get? sp_user_s.1
                                                (fname.funid
                                                  (fn_name SpinLockMainHdr.incr.{g+1})) =
                                              fsp_some (fspec_to_rel
                                                (SpinLockMainA.incr_spec (Γ := Γ)
                                                  («Σ» := «Σ») (α := α)
                                                  (β := β) (τ := τ)
                                                  (↑N : CoPset))) := by
                                          exact _MainInSp.1 _ _ HIncrSpBase
                                        have HNoSpawnSpecT :
                                            PartialMap.get?
                                                ((∅ : specmap.{g+1} «Σ»).1)
                                                (fname.funid (fn_name SchHdr.spawn.{g})) =
                                              none := by
                                          change PartialMap.get?
                                            (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
                                            (fname.funid (fn_name SchHdr.spawn.{g})) = none
                                          exact Iris.Std.lookup_empty
                                        letI : COptionNorm
                                            (PartialMap.get?
                                              ((∅ : specmap.{g+1} «Σ»).1)
                                              (fname.funid (fn_name SchHdr.spawn.{g})))
                                            none := ⟨HNoSpawnSpecT⟩
                                        unfold Sch.spawn
                                        cStepsS
                                        simp [SModTr.HoareCall, HSpawnSp,
                                          SModTr.omask_check, fsp_some]
                                        let spawnMeta :
                                            (SAny.t.{g} → SAny.t.{g} →
                                                iProp «Σ») × SchPost.{g} α :=
                                          (SpinLockMainA.incr_pre
                                            (Γ := Γ) («Σ» := «Σ») (α := α)
                                            (β := β) (τ := τ) bofs_l (blk, 0) γ,
                                            SpinLockMainA.incr_post
                                              (Γ := Γ) («Σ» := «Σ») (α := α)
                                              (β := β) (τ := τ) γ)
                                        cForceS spawnMeta
                                        cForceS ((("incr",
                                          SpinLockMainHdr.arg_sany
                                            (Vptr bofs_l : val.{g+1})
                                            (Vptr (blk, 0) : val.{g+1}))↑) :
                                          Any.t.{g+1})
                                        cStepsS
                                        cForceS
                                        isplitl [W1]
                                        · dsimp [SchA.spawn_spec, fspec_mk]
                                          iexists
                                            (SpinLockMainHdr.arg_sany
                                              (Vptr bofs_l : val.{g+1})
                                              (Vptr (blk, 0) : val.{g+1}))
                                          iexists
                                            (SpinLockMainHdr.arg_sany
                                              (Vptr bofs_l : val.{g+1})
                                              (Vptr (blk, 0) : val.{g+1}))
                                          iexists "incr"
                                          isplitl []
                                          · ipure_intro
                                            constructor <;> rfl
                                          · isplitl []
                                            · iunfold SchA.fn_spawnable
                                              iexists (fspec_to_rel
                                                (SpinLockMainA.incr_spec (Γ := Γ)
                                                  («Σ» := «Σ») (α := α)
                                                  (β := β) (τ := τ)
                                                  (↑N : CoPset)))
                                              isplitl []
                                              · ipure_intro
                                                exact HIncrSp
                                              · iapply (SpinLockMainA.incr_spawnable
                                                  (Γ := Γ) («Σ» := «Σ»)
                                                  (α := α) (β := β) (τ := τ)
                                                  (↑N : CoPset) bofs_l (blk, 0) γ)
                                            · dsimp [spawnMeta, SpinLockMainA.incr_pre]
                                              isplitl []
                                              · ipure_intro
                                                rfl
                                              · isplitl []
                                                · ipure_intro
                                                  rfl
                                                · iexists γl
                                                  isplitl []
                                                  · iunfold LockA.is_lock
                                                    iexists bofs_l
                                                    isplitl []
                                                    · ipure_intro
                                                      rfl
                                                    · iexact Lock
                                                  · iexact W1
                                        · cNormS
                                          cStepsT
                                          letI : CMaskPass
                                              (msk_real (msk_scp CRIS.SpinLockMainI.scopes
                                                msk_true))
                                              (subevent (E := callE.{g+1})
                                                (F := crisE.{g+1} «Σ»)
                                                Any.t.{g+1}
                                                (callE.Call
                                                  (fn_name SchHdr.spawn.{g})
                                                  ((("incr",
                                                    SpinLockMainHdr.arg_sany
                                                      (Vptr bofs_l : val.{g+1})
                                                      (Vptr (blk, Int.ofNat 0) : val.{g+1}))↑) :
                                                    Any.t.{g+1}))) :=
                                            { eq := by
                                                simp [msk_real, msk_scp,
                                                  msk_true, subevent_call_cris_eq] }
                                          cNormS
                                          cNormS
                                          _atomicRewriteT
                                            (unfold SModTr.HoareCall;
                                              rw [HNoSpawnSpecT])
                                          cNormT
                                          cNormT
                                          iapply wsim_call
                                          isplitl [IST]
                                          · iexact IST
                                          · iintro %ret
                                            iintro IST
                                            letI : CMaskPass
                                                (msk_scp CRIS.SpinLockMainA.scopes
                                                  (msk_true («Σ» := «Σ»)))
                                                (subevent (E := coreE.{g+1})
                                                  (F := crisE.{g+1} «Σ») Any.t.{g+1}
                                                  (coreE.Take Any.t.{g+1})) :=
                                              { eq := by
                                                  simp [msk_scp, msk_true, SB.msk_default,
                                                    subevent_core_cris_eq] }
                                            cNormS
                                            cNormS
                                            iapply wsim_take_src
                                            iintro %vret1
                                            cNormS
                                            let Ppost1 : iProp «Σ» :=
                                              (SchA.spawn_spec (Γ := Γ) («Σ» := «Σ»)
                                                (α := α) (β := β) (τ := τ) sp_user_s).postcond
                                                spawnMeta vret1 ret
                                            let evAssumeSpawn1 : crisE.{g+1} «Σ» EventUnit.{g+1} :=
                                              subevent (E := agE.{g+1} «Σ»)
                                                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                                                (agE.Assume Ppost1)
                                            letI : CMaskPass
                                                (msk_scp CRIS.SpinLockMainA.scopes
                                                  (msk_true («Σ» := «Σ»)))
                                                evAssumeSpawn1 :=
                                              { eq := by
                                                  simp [evAssumeSpawn1, Ppost1, msk_scp,
                                                    msk_true, SB.msk_default,
                                                    subevent_ag_cris_eq] }
                                            cNormS
                                            cNormS
                                            iapply wsim_assume_src
                                            iintro ASM
                                            iunfold SchA.spawn_spec in ASM
                                            icases ASM with ⟨%tid1, hPureSpawn1, TKN1⟩
                                            icases hPureSpawn1 with %hPairSpawn1
                                            rcases hPairSpawn1 with ⟨hvretSpawn1, hretSpawn1⟩
                                            have HretDownSpawn1 :
                                                Any.downcast (T := SchNat.{g}) ret =
                                                  some (ULift.up tid1) := by
                                              rw [hretSpawn1]
                                              exact Any.upcast_downcast
                                                (ULift.up tid1 : SchNat.{g})
                                            have HvretDownSpawn1 :
                                                Any.downcast (T := SchNat.{g}) vret1 =
                                                  some (ULift.up tid1) := by
                                              rw [hvretSpawn1]
                                              exact Any.upcast_downcast
                                                (ULift.up tid1 : SchNat.{g})
                                            letI : COptionNorm
                                                (Any.downcast (T := SchNat.{g}) ret)
                                                (some (ULift.up tid1)) :=
                                              ⟨HretDownSpawn1⟩
                                            letI : COptionNorm
                                                (Any.downcast (T := SchNat.{g}) vret1)
                                                (some (ULift.up tid1)) :=
                                              ⟨HvretDownSpawn1⟩
                                            cStepsS
                                            cStepsT
                                            _atomicRewriteS (rw [HvretDownSpawn1])
                                            _atomicRewriteT (rw [HretDownSpawn1])
                                            cNormS
                                            cNormT
                                            iapply (wsim_yield_tgt_ir (Γ := Γ)
                                              («Σ» := «Σ») (α := α) (β := β)
                                              (τ := τ) (Es := (↑N : CoPset))
                                              (g := ibot) (mtid := mtid)
                                              (stid := stid))
                                            · exact HYieldSp
                                            · exact HNoYieldSpecT
                                            · simp [msk_real, msk_scp, msk_true,
                                                subevent_call_cris_eq]
                                            · isplitl [IST]
                                              · iexact IST
                                              · isplitl [Htid]
                                                · iexact Htid
                                                · iintro IST
                                                  iintro Htid
                                                  iapply wsim_yield_src
                                                  cStepsS
                                                  simp [SModTr.HoareCall, HSpawnSp,
                                                    SModTr.omask_check, fsp_some]
                                                  cForceS spawnMeta
                                                  cForceS ((("incr",
                                                    SpinLockMainHdr.arg_sany
                                                      (Vptr bofs_l : val.{g+1})
                                                      (Vptr (blk, 0) : val.{g+1}))↑) :
                                                    Any.t.{g+1})
                                                  cStepsS
                                                  cForceS
                                                  isplitl [W2]
                                                  · dsimp [SchA.spawn_spec, fspec_mk]
                                                    iexists
                                                      (SpinLockMainHdr.arg_sany
                                                        (Vptr bofs_l : val.{g+1})
                                                        (Vptr (blk, 0) : val.{g+1}))
                                                    iexists
                                                      (SpinLockMainHdr.arg_sany
                                                        (Vptr bofs_l : val.{g+1})
                                                        (Vptr (blk, 0) : val.{g+1}))
                                                    iexists "incr"
                                                    isplitl []
                                                    · ipure_intro
                                                      constructor <;> rfl
                                                    · isplitl []
                                                      · iunfold SchA.fn_spawnable
                                                        iexists (fspec_to_rel
                                                          (SpinLockMainA.incr_spec
                                                            (Γ := Γ) («Σ» := «Σ»)
                                                            (α := α) (β := β)
                                                            (τ := τ) (↑N : CoPset)))
                                                        isplitl []
                                                        · ipure_intro
                                                          exact HIncrSp
                                                        · iapply
                                                            (SpinLockMainA.incr_spawnable
                                                              (Γ := Γ) («Σ» := «Σ»)
                                                              (α := α) (β := β)
                                                              (τ := τ) (↑N : CoPset)
                                                              bofs_l (blk, 0) γ)
                                                      · dsimp [spawnMeta,
                                                          SpinLockMainA.incr_pre]
                                                        isplitl []
                                                        · ipure_intro
                                                          rfl
                                                        · isplitl []
                                                          · ipure_intro
                                                            rfl
                                                          · iexists γl
                                                            isplitl []
                                                            · iunfold LockA.is_lock
                                                              iexists bofs_l
                                                              isplitl []
                                                              · ipure_intro
                                                                rfl
                                                              · iexact Lock
                                                            · iexact W2
                                                  · cNormS
                                                    cStepsT
                                                    letI : CMaskPass
                                                        (msk_real
                                                          (msk_scp CRIS.SpinLockMainI.scopes
                                                            msk_true))
                                                        (subevent (E := callE.{g+1})
                                                          (F := crisE.{g+1} «Σ»)
                                                          Any.t.{g+1}
                                                          (callE.Call
                                                            (fn_name SchHdr.spawn.{g})
                                                            ((("incr",
                                                              SpinLockMainHdr.arg_sany
                                                                (Vptr bofs_l : val.{g+1})
                                                                (Vptr (blk, Int.ofNat 0) :
                                                                  val.{g+1}))↑) :
                                                              Any.t.{g+1}))) :=
                                                      { eq := by
                                                          simp [msk_real, msk_scp,
                                                            msk_true,
                                                            subevent_call_cris_eq] }
                                                    cNormS
                                                    cNormS
                                                    _atomicRewriteT
                                                      (unfold SModTr.HoareCall;
                                                        rw [HNoSpawnSpecT])
                                                    cNormT
                                                    cNormT
                                                    iapply wsim_call
                                                    isplitl [IST]
                                                    · iexact IST
                                                    · iintro %ret2
                                                      iintro IST
                                                      letI : CMaskPass
                                                          (msk_scp CRIS.SpinLockMainA.scopes
                                                            (msk_true («Σ» := «Σ»)))
                                                          (subevent (E := coreE.{g+1})
                                                            (F := crisE.{g+1} «Σ»)
                                                            Any.t.{g+1}
                                                            (coreE.Take Any.t.{g+1})) :=
                                                        { eq := by
                                                            simp [msk_scp, msk_true,
                                                              SB.msk_default,
                                                              subevent_core_cris_eq] }
                                                      cNormS
                                                      cNormS
                                                      iapply wsim_take_src
                                                      iintro %vret2
                                                      cNormS
                                                      let Ppost2 : iProp «Σ» :=
                                                        (SchA.spawn_spec (Γ := Γ)
                                                          («Σ» := «Σ») (α := α)
                                                          (β := β) (τ := τ)
                                                          sp_user_s).postcond
                                                          spawnMeta vret2 ret2
                                                      let evAssumeSpawn2 :
                                                          crisE.{g+1} «Σ» EventUnit.{g+1} :=
                                                        subevent (E := agE.{g+1} «Σ»)
                                                          (F := crisE.{g+1} «Σ»)
                                                          EventUnit.{g+1}
                                                          (agE.Assume Ppost2)
                                                      letI : CMaskPass
                                                          (msk_scp CRIS.SpinLockMainA.scopes
                                                            (msk_true («Σ» := «Σ»)))
                                                          evAssumeSpawn2 :=
                                                        { eq := by
                                                            simp [evAssumeSpawn2, Ppost2,
                                                              msk_scp, msk_true,
                                                              SB.msk_default,
                                                              subevent_ag_cris_eq] }
                                                      cNormS
                                                      cNormS
                                                      iapply wsim_assume_src
                                                      iintro ASM2
                                                      iunfold SchA.spawn_spec in ASM2
                                                      icases ASM2 with
                                                        ⟨%tid2, hPureSpawn2, TKN2⟩
                                                      icases hPureSpawn2 with %hPairSpawn2
                                                      rcases hPairSpawn2 with
                                                        ⟨hvretSpawn2, hretSpawn2⟩
                                                      have HretDownSpawn2 :
                                                          Any.downcast (T := SchNat.{g})
                                                              ret2 =
                                                            some (ULift.up tid2) := by
                                                        rw [hretSpawn2]
                                                        exact Any.upcast_downcast
                                                          (ULift.up tid2 : SchNat.{g})
                                                      have HvretDownSpawn2 :
                                                          Any.downcast (T := SchNat.{g})
                                                              vret2 =
                                                            some (ULift.up tid2) := by
                                                        rw [hvretSpawn2]
                                                        exact Any.upcast_downcast
                                                          (ULift.up tid2 : SchNat.{g})
                                                      letI : COptionNorm
                                                          (Any.downcast (T := SchNat.{g})
                                                            ret2)
                                                          (some (ULift.up tid2)) :=
                                                        ⟨HretDownSpawn2⟩
                                                      letI : COptionNorm
                                                          (Any.downcast (T := SchNat.{g})
                                                            vret2)
                                                          (some (ULift.up tid2)) :=
                                                        ⟨HvretDownSpawn2⟩
                                                      cStepsS
                                                      cStepsT
                                                      _atomicRewriteS
                                                        (rw [HvretDownSpawn2])
                                                      _atomicRewriteT
                                                        (rw [HretDownSpawn2])
                                                      cNormS
                                                      cNormT
                                                      iapply (wsim_yield_tgt_ir
                                                        (Γ := Γ) («Σ» := «Σ»)
                                                        (α := α) (β := β) (τ := τ)
                                                        (Es := (↑N : CoPset))
                                                        (g := ibot) (mtid := mtid)
                                                        (stid := stid))
                                                      · exact HYieldSp
                                                      · exact HNoYieldSpecT
                                                      · simp [msk_real, msk_scp,
                                                          msk_true,
                                                          subevent_call_cris_eq]
                                                      · isplitl [IST]
                                                        · iexact IST
                                                        · isplitl [Htid]
                                                          · iexact Htid
                                                          · iintro IST
                                                            iintro Htid
                                                            iapply wsim_yield_src
                                                            have HJoinSpBase :
                                                                PartialMap.get?
                                                                    (SchA.sp (Γ := Γ)
                                                                      («Σ» := «Σ») (α := α)
                                                                      (β := β) (τ := τ)
                                                                      sp_user_s (↑N : CoPset)).1
                                                                    (fname.funid
                                                                      (fn_name SchHdr.join.{g})) =
                                                                  some (fspec_to_rel
                                                                    (SchA.join_spec (Γ := Γ)
                                                                      («Σ» := «Σ») (α := α)
                                                                      (β := β) (τ := τ)
                                                                      (↑N : CoPset))) := by
                                                              unfold SchA.sp
                                                              rw [Iris.Std.LawfulPartialMap.ofList_cons]
                                                              rw [Iris.Std.lookup_insert_ne (by decide)]
                                                              rw [Iris.Std.LawfulPartialMap.ofList_cons]
                                                              rw [Iris.Std.lookup_insert_ne (by decide)]
                                                              rw [Iris.Std.LawfulPartialMap.ofList_cons]
                                                              rw [Iris.Std.lookup_insert_ne (by decide)]
                                                              rw [Iris.Std.LawfulPartialMap.ofList_cons]
                                                              rw [Iris.Std.lookup_insert]
                                                            have HJoinSp :
                                                                PartialMap.get? sp_s.1
                                                                    (fname.funid
                                                                      (fn_name SchHdr.join.{g})) =
                                                                  fsp_some (fspec_to_rel
                                                                    (SchA.join_spec (Γ := Γ)
                                                                      («Σ» := «Σ») (α := α)
                                                                      (β := β) (τ := τ)
                                                                      (↑N : CoPset))) := by
                                                              exact _SchInSp_s.1 _ _ HJoinSpBase
                                                            letI : COptionNorm
                                                                (PartialMap.get? sp_s.1
                                                                  (fname.funid
                                                                    (fn_name SchHdr.join.{g})))
                                                                (some (fspec_to_rel
                                                                  (SchA.join_spec (Γ := Γ)
                                                                    («Σ» := «Σ») (α := α)
                                                                    (β := β) (τ := τ)
                                                                    (↑N : CoPset)))) :=
                                                              ⟨HJoinSp⟩
                                                            have HNoJoinSpecT :
                                                                PartialMap.get?
                                                                    ((∅ : specmap.{g+1} «Σ»).1)
                                                                    (fname.funid
                                                                      (fn_name SchHdr.join.{g})) =
                                                                  none := by
                                                              change PartialMap.get?
                                                                (∅ : GMap fname
                                                                  (fspec_rel.{g+1} «Σ»))
                                                                (fname.funid
                                                                  (fn_name SchHdr.join.{g})) = none
                                                              exact Iris.Std.lookup_empty
                                                            letI : COptionNorm
                                                                (PartialMap.get?
                                                                  ((∅ : specmap.{g+1} «Σ»).1)
                                                                  (fname.funid
                                                                    (fn_name SchHdr.join.{g})))
                                                                none := ⟨HNoJoinSpecT⟩
                                                            unfold Sch.join
                                                            cStepsS
                                                            simp [SModTr.HoareCall, HJoinSp,
                                                              SModTr.omask_check, fsp_some]
                                                            let joinFSpec :
                                                                fspec.{g+1} «Σ» :=
                                                              SchA.join_spec (Γ := Γ)
                                                                («Σ» := «Σ») (α := α)
                                                                (β := β) (τ := τ)
                                                                (↑N : CoPset)
                                                            let joinMeta1 : joinFSpec.meta :=
                                                              ((stid, mtid), spawnMeta.2)
                                                            cForceS joinMeta1
                                                            cForceS (((ULift.up tid1 :
                                                              SchNat.{g})↑) : Any.t.{g+1})
                                                            ieval (dsimp [joinFSpec,
                                                              joinMeta1, SchA.join_spec,
                                                              SchA.fspec_sch, fspec_winv,
                                                              fspec_mk])
                                                            iapply (wsim_guarantee_src_WP
                                                              (Γ := Γ) («Σ» := «Σ»)
                                                              (α := α) (β := β)
                                                              (Ew := (↑N : CoPset))
                                                              (E := (↑N : CoPset)))
                                                            · intro p hp
                                                              exact hp
                                                            · intro p hp
                                                              exact hp
                                                            dsimp [WP_remainder,
                                                              WP.remainder]
                                                            isplitl [TKN1 Htid]
                                                            ·
                                                              isplitl [Htid]
                                                              · iexact Htid
                                                              · iexists tid1
                                                                isplitl []
                                                                · ipure_intro
                                                                  constructor <;> rfl
                                                                · iexact TKN1
                                                            · let joinArg1 : Any.t.{g+1} :=
                                                                (((ULift.up tid1 :
                                                                  SchNat.{g})↑) : Any.t.{g+1})
                                                              have hJoinPreWPspace1 :
                                                                  WP_space (Γ := Γ) («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (P := iprop(
                                                                      winv (Γ := Γ) («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        ((↑N : CoPset), (↑N : CoPset)) ∗
                                                                      SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                        (α := α) (β := β) (τ := τ)
                                                                        mtid stid ∗
                                                                        ∃ tid : Nat,
                                                                          ⌜joinArg1 =
                                                                              (((ULift.up tid : SchNat.{g})↑) :
                                                                                Any.t.{g+1}) ∧
                                                                            joinArg1 =
                                                                              (((ULift.up tid : SchNat.{g})↑) :
                                                                                Any.t.{g+1})⌝ ∗
                                                                          SchA.JoinHandle (Γ := Γ) («Σ» := «Σ») (α := α) tid spawnMeta.2)) =
                                                                    (↑N : CoPset) := by
                                                                change (Atomic.fspec_winv
                                                                  (Γ := Γ) («Σ» := «Σ»)
                                                                  (α := α) (β := β)
                                                                  (P := iprop(
                                                                    SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                      (α := α) (β := β) (τ := τ)
                                                                      mtid stid ∗
                                                                      ∃ tid : Nat,
                                                                        ⌜joinArg1 =
                                                                            (((ULift.up tid : SchNat.{g})↑) :
                                                                              Any.t.{g+1}) ∧
                                                                          joinArg1 =
                                                                            (((ULift.up tid : SchNat.{g})↑) :
                                                                              Any.t.{g+1})⌝ ∗
                                                                        SchA.JoinHandle (Γ := Γ) («Σ» := «Σ») (α := α) tid spawnMeta.2))
                                                                  (↑N : CoPset)).space = (↑N : CoPset)
                                                                rfl
                                                              rw [hJoinPreWPspace1]
                                                              cStepsS
                                                              cStepsT
                                                              letI : CMaskPass
                                                                  (msk_real
                                                                    (msk_scp
                                                                      CRIS.SpinLockMainI.scopes
                                                                      (msk_true («Σ» := «Σ»))))
                                                                  (subevent (E := callE.{g+1})
                                                                    (F := crisE.{g+1} «Σ»)
                                                                    Any.t.{g+1}
                                                                    (callE.Call
                                                                      (fn_name SchHdr.join.{g})
                                                                      joinArg1)) :=
                                                                { eq := by
                                                                    simp [joinArg1, msk_real,
                                                                      msk_scp, msk_true,
                                                                      subevent_call_cris_eq] }
                                                              cNormS
                                                              cNormS
                                                              _atomicRewriteT
                                                                (unfold SModTr.HoareCall;
                                                                  rw [HNoJoinSpecT])
                                                              cNormT
                                                              cNormT
                                                              iapply wsim_call
                                                              isplitl [IST]
                                                              · iexact IST
                                                              · iintro %retJoin1
                                                                iintro IST
                                                                cNormS
                                                                cNormS
                                                                iapply wsim_take_src
                                                                iintro %vretJoin1
                                                                cNormS
                                                                cNormS
                                                                iapply (wsim_assume_src_WP
                                                                  (Γ := Γ) («Σ» := «Σ»)
                                                                  (α := α) (β := β)
                                                                  (P := iprop(
                                                                    winv (Γ := Γ) («Σ» := «Σ»)
                                                                      (α := α) (β := β)
                                                                      ((↑N : CoPset), (↑N : CoPset)) ∗
                                                                    SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                      (α := α) (β := β) (τ := τ)
                                                                      mtid stid ∗
                                                                      ∃ vsret sret,
                                                                        ⌜vretJoin1 = (some vsret↑) ∧
                                                                          retJoin1 = (some sret↑)⌝ ∗
                                                                        interp_cond («Σ» := «Σ») (α := α) (β := β) (spawnMeta.2 vsret sret)))
                                                                  (i := Atomic.fspec_winv
                                                                    (Γ := Γ) («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (P := iprop(
                                                                      SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                        (α := α) (β := β) (τ := τ)
                                                                        mtid stid ∗
                                                                        ∃ vsret sret,
                                                                          ⌜vretJoin1 = (some vsret↑) ∧
                                                                            retJoin1 = (some sret↑)⌝ ∗
                                                                          interp_cond («Σ» := «Σ») (α := α) (β := β) (spawnMeta.2 vsret sret)))
                                                                    (↑N : CoPset)))
                                                                have hJoinPostWPremainder1 :
                                                                    WP_remainder (Γ := Γ) («Σ» := «Σ»)
                                                                      (α := α) (β := β)
                                                                      (P := iprop(
                                                                        winv (Γ := Γ) («Σ» := «Σ»)
                                                                          (α := α) (β := β)
                                                                          ((↑N : CoPset), (↑N : CoPset)) ∗
                                                                        SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                          (α := α) (β := β) (τ := τ)
                                                                          mtid stid ∗
                                                                          ∃ vsret sret,
                                                                            ⌜vretJoin1 = (some vsret↑) ∧
                                                                              retJoin1 = (some sret↑)⌝ ∗
                                                                            interp_cond («Σ» := «Σ») (α := α) (β := β)
                                                                              (spawnMeta.2 vsret sret)))
                                                                      (i := Atomic.fspec_winv
                                                                        (Γ := Γ) («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (P := iprop(
                                                                          SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                            (α := α) (β := β) (τ := τ)
                                                                            mtid stid ∗
                                                                            ∃ vsret sret,
                                                                              ⌜vretJoin1 = (some vsret↑) ∧
                                                                                retJoin1 = (some sret↑)⌝ ∗
                                                                              interp_cond («Σ» := «Σ») (α := α) (β := β)
                                                                                (spawnMeta.2 vsret sret)))
                                                                        (↑N : CoPset)) =
                                                                      iprop(
                                                                        SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                          (α := α) (β := β) (τ := τ)
                                                                          mtid stid ∗
                                                                          ∃ vsret sret,
                                                                            ⌜vretJoin1 = (some vsret↑) ∧
                                                                              retJoin1 = (some sret↑)⌝ ∗
                                                                            interp_cond («Σ» := «Σ») (α := α) (β := β)
                                                                              (spawnMeta.2 vsret sret)) := by
                                                                  change (Atomic.fspec_winv
                                                                    (Γ := Γ) («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (P := iprop(
                                                                      SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                        (α := α) (β := β) (τ := τ)
                                                                        mtid stid ∗
                                                                        ∃ vsret sret,
                                                                          ⌜vretJoin1 = (some vsret↑) ∧
                                                                            retJoin1 = (some sret↑)⌝ ∗
                                                                          interp_cond («Σ» := «Σ») (α := α) (β := β)
                                                                            (spawnMeta.2 vsret sret)))
                                                                    (↑N : CoPset)).remainder = _
                                                                  rfl
                                                                rw [hJoinPostWPremainder1]
                                                                iintro ASMJoin1
                                                                icases ASMJoin1 with
                                                                  ⟨Htid, ASMJoin1⟩
                                                                icases ASMJoin1 with
                                                                  ⟨%vsret1, %sret1,
                                                                    HPureJoin1, HpostJoin1⟩
                                                                icases HPureJoin1 with %HPureJoin1
                                                                rcases HPureJoin1 with
                                                                  ⟨HvretJoin1, HretJoin1⟩
                                                                have HvretJoin1Down :
                                                                    Any.downcast
                                                                      (T := Option SAny.t.{g})
                                                                      vretJoin1 =
                                                                      some (some vsret1) := by
                                                                  rw [HvretJoin1]
                                                                  exact Any.upcast_downcast
                                                                    (some vsret1 :
                                                                      Option SAny.t.{g})
                                                                have HretJoin1Down :
                                                                    Any.downcast
                                                                      (T := Option SAny.t.{g})
                                                                      retJoin1 =
                                                                      some (some sret1) := by
                                                                  rw [HretJoin1]
                                                                  exact Any.upcast_downcast
                                                                    (some sret1 :
                                                                      Option SAny.t.{g})
                                                                letI : COptionNorm
                                                                    (Any.downcast
                                                                      (T := Option SAny.t.{g})
                                                                      vretJoin1)
                                                                    (some (some vsret1)) :=
                                                                  ⟨HvretJoin1Down⟩
                                                                letI : COptionNorm
                                                                    (Any.downcast
                                                                      (T := Option SAny.t.{g})
                                                                      retJoin1)
                                                                    (some (some sret1)) :=
                                                                  ⟨HretJoin1Down⟩
                                                                ihave W1 := incr_post_elim
                                                                  (Γ := Γ) («Σ» := «Σ»)
                                                                  (α := α) (β := β)
                                                                  (τ := τ) γ vsret1 sret1 $$
                                                                  HpostJoin1
                                                                have hJoinPostWPspace1 :
                                                                    WP_space (Γ := Γ) («Σ» := «Σ»)
                                                                      (α := α) (β := β)
                                                                      (P := iprop(
                                                                        winv (Γ := Γ) («Σ» := «Σ»)
                                                                          (α := α) (β := β)
                                                                          ((↑N : CoPset), (↑N : CoPset)) ∗
                                                                        SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                          (α := α) (β := β) (τ := τ)
                                                                          mtid stid ∗
                                                                          ∃ vsret sret,
                                                                            ⌜vretJoin1 = (some vsret↑) ∧
                                                                              retJoin1 = (some sret↑)⌝ ∗
                                                                            interp_cond («Σ» := «Σ») (α := α) (β := β) (spawnMeta.2 vsret sret)))
                                                                      (i := Atomic.fspec_winv
                                                                        (Γ := Γ) («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (P := iprop(
                                                                          SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                            (α := α) (β := β) (τ := τ)
                                                                            mtid stid ∗
                                                                            ∃ vsret sret,
                                                                              ⌜vretJoin1 = (some vsret↑) ∧
                                                                                retJoin1 = (some sret↑)⌝ ∗
                                                                              interp_cond («Σ» := «Σ») (α := α) (β := β)
                                                                                (spawnMeta.2 vsret sret)))
                                                                        (↑N : CoPset)) =
                                                                      (↑N : CoPset) := by
                                                                  change (Atomic.fspec_winv
                                                                    (Γ := Γ) («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (P := iprop(
                                                                      SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                        (α := α) (β := β) (τ := τ)
                                                                        mtid stid ∗
                                                                        ∃ vsret sret,
                                                                          ⌜vretJoin1 = (some vsret↑) ∧
                                                                            retJoin1 = (some sret↑)⌝ ∗
                                                                          interp_cond («Σ» := «Σ»)
                                                                            (α := α) (β := β)
                                                                            (spawnMeta.2 vsret sret)))
                                                                    (↑N : CoPset)).space = (↑N : CoPset)
                                                                  rfl
                                                                rw [hJoinPostWPspace1]
                                                                rw [hUnion]
                                                                cStepsS
                                                                cStepsT
                                                                _atomicRewriteS (rw [HvretJoin1Down])
                                                                cNormS
                                                                cNormS
                                                                _atomicRewriteT (rw [HretJoin1Down])
                                                                cNormT
                                                                cNormT
                                                                iapply (wsim_yield_tgt_ir
                                                                  (Γ := Γ) («Σ» := «Σ»)
                                                                  (α := α) (β := β)
                                                                  (τ := τ)
                                                                  (Es := (↑N : CoPset))
                                                                  (g := ibot)
                                                                  (mtid := mtid)
                                                                  (stid := stid))
                                                                · exact HYieldSp
                                                                · exact HNoYieldSpecT
                                                                · simp [msk_real,
                                                                    msk_scp, msk_true,
                                                                    subevent_call_cris_eq]
                                                                · isplitl [IST]
                                                                  · iexact IST
                                                                  · isplitl [Htid]
                                                                    · iexact Htid
                                                                    · iintro IST
                                                                      iintro Htid
                                                                      iapply wsim_yield_src
                                                                      cStepsS
                                                                      simp [SModTr.HoareCall, HJoinSp,
                                                                        SModTr.omask_check, fsp_some]
                                                                      let joinMeta2 : joinFSpec.meta :=
                                                                        ((stid, mtid), spawnMeta.2)
                                                                      cForceS joinMeta2
                                                                      cForceS (((ULift.up tid2 :
                                                                        SchNat.{g})↑) : Any.t.{g+1})
                                                                      ieval (dsimp [joinFSpec,
                                                                        joinMeta2,
                                                                        SchA.join_spec,
                                                                        SchA.fspec_sch,
                                                                        fspec_winv,
                                                                        fspec_mk])
                                                                      iapply (wsim_guarantee_src_WP
                                                                        (Γ := Γ) («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (Ew := (↑N : CoPset))
                                                                        (E := (↑N : CoPset)))
                                                                      · intro p hp
                                                                        exact hp
                                                                      · intro p hp
                                                                        exact hp
                                                                      dsimp [WP_remainder,
                                                                        WP.remainder]
                                                                      isplitl [TKN2 Htid]
                                                                      ·
                                                                        isplitl [Htid]
                                                                        · iexact Htid
                                                                        · iexists tid2
                                                                          isplitl []
                                                                          · ipure_intro
                                                                            constructor <;> rfl
                                                                          · iexact TKN2
                                                                      · let joinArg2 : Any.t.{g+1} :=
                                                                          (((ULift.up tid2 :
                                                                            SchNat.{g})↑) :
                                                                            Any.t.{g+1})
                                                                        have hJoinPreWPspace2 :
                                                                            WP_space (Γ := Γ) («Σ» := «Σ»)
                                                                              (α := α) (β := β)
                                                                              (P := iprop(
                                                                                winv (Γ := Γ) («Σ» := «Σ»)
                                                                                  (α := α) (β := β)
                                                                                  ((↑N : CoPset), (↑N : CoPset)) ∗
                                                                                SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                                  (α := α) (β := β) (τ := τ)
                                                                                  mtid stid ∗
                                                                                  ∃ tid : Nat,
                                                                                    ⌜joinArg2 =
                                                                                        (((ULift.up tid : SchNat.{g})↑) :
                                                                                          Any.t.{g+1}) ∧
                                                                                      joinArg2 =
                                                                                        (((ULift.up tid : SchNat.{g})↑) :
                                                                                          Any.t.{g+1})⌝ ∗
                                                                                    SchA.JoinHandle (Γ := Γ) («Σ» := «Σ») (α := α) tid spawnMeta.2)) =
                                                                              (↑N : CoPset) := by
                                                                          change (Atomic.fspec_winv
                                                                            (Γ := Γ) («Σ» := «Σ»)
                                                                            (α := α) (β := β)
                                                                            (P := iprop(
                                                                              SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                                (α := α) (β := β) (τ := τ)
                                                                                mtid stid ∗
                                                                                ∃ tid : Nat,
                                                                                  ⌜joinArg2 =
                                                                                      (((ULift.up tid : SchNat.{g})↑) :
                                                                                        Any.t.{g+1}) ∧
                                                                                    joinArg2 =
                                                                                      (((ULift.up tid : SchNat.{g})↑) :
                                                                                        Any.t.{g+1})⌝ ∗
                                                                                  SchA.JoinHandle (Γ := Γ) («Σ» := «Σ») (α := α) tid spawnMeta.2))
                                                                            (↑N : CoPset)).space = (↑N : CoPset)
                                                                          rfl
                                                                        rw [hJoinPreWPspace2]
                                                                        cStepsS
                                                                        cStepsT
                                                                        letI : CMaskPass
                                                                            (msk_real
                                                                              (msk_scp
                                                                                CRIS.SpinLockMainI.scopes
                                                                                (msk_true («Σ» := «Σ»))))
                                                                            (subevent (E := callE.{g+1})
                                                                              (F := crisE.{g+1} «Σ»)
                                                                              Any.t.{g+1}
                                                                              (callE.Call
                                                                                (fn_name SchHdr.join.{g})
                                                                                joinArg2)) :=
                                                                          { eq := by
                                                                              simp [joinArg2, msk_real,
                                                                                msk_scp, msk_true,
                                                                                subevent_call_cris_eq] }
                                                                        cNormS
                                                                        cNormS
                                                                        _atomicRewriteT
                                                                          (unfold SModTr.HoareCall;
                                                                            rw [HNoJoinSpecT])
                                                                        cNormT
                                                                        cNormT
                                                                        iapply wsim_call
                                                                        isplitl [IST]
                                                                        · iexact IST
                                                                        · iintro %retJoin2
                                                                          iintro IST
                                                                          cNormS
                                                                          cNormS
                                                                          iapply wsim_take_src
                                                                          iintro %vretJoin2
                                                                          cNormS
                                                                          cNormS
                                                                          iapply (wsim_assume_src_WP
                                                                            (Γ := Γ) («Σ» := «Σ»)
                                                                            (α := α) (β := β)
                                                                            (P := iprop(
                                                                              winv (Γ := Γ) («Σ» := «Σ»)
                                                                                (α := α) (β := β)
                                                                                ((↑N : CoPset), (↑N : CoPset)) ∗
                                                                              SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                                (α := α) (β := β) (τ := τ)
                                                                                mtid stid ∗
                                                                                ∃ vsret sret,
                                                                                  ⌜vretJoin2 = (some vsret↑) ∧
                                                                                    retJoin2 = (some sret↑)⌝ ∗
                                                                                  interp_cond («Σ» := «Σ») (α := α) (β := β) (spawnMeta.2 vsret sret)))
                                                                            (i := Atomic.fspec_winv
                                                                              (Γ := Γ) («Σ» := «Σ»)
                                                                              (α := α) (β := β)
                                                                              (P := iprop(
                                                                                SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                                  (α := α) (β := β) (τ := τ)
                                                                                  mtid stid ∗
                                                                                  ∃ vsret sret,
                                                                                    ⌜vretJoin2 = (some vsret↑) ∧
                                                                                      retJoin2 = (some sret↑)⌝ ∗
                                                                                    interp_cond («Σ» := «Σ») (α := α) (β := β) (spawnMeta.2 vsret sret)))
                                                                              (↑N : CoPset)))
                                                                          have hJoinPostWPremainder2 :
                                                                              WP_remainder (Γ := Γ) («Σ» := «Σ»)
                                                                                (α := α) (β := β)
                                                                                (P := iprop(
                                                                                  winv (Γ := Γ) («Σ» := «Σ»)
                                                                                    (α := α) (β := β)
                                                                                    ((↑N : CoPset), (↑N : CoPset)) ∗
                                                                                  SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                                    (α := α) (β := β) (τ := τ)
                                                                                    mtid stid ∗
                                                                                    ∃ vsret sret,
                                                                                      ⌜vretJoin2 = (some vsret↑) ∧
                                                                                        retJoin2 = (some sret↑)⌝ ∗
                                                                                      interp_cond («Σ» := «Σ») (α := α) (β := β)
                                                                                        (spawnMeta.2 vsret sret)))
                                                                                (i := Atomic.fspec_winv
                                                                                  (Γ := Γ) («Σ» := «Σ»)
                                                                                  (α := α) (β := β)
                                                                                  (P := iprop(
                                                                                    SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                                      (α := α) (β := β) (τ := τ)
                                                                                      mtid stid ∗
                                                                                      ∃ vsret sret,
                                                                                        ⌜vretJoin2 = (some vsret↑) ∧
                                                                                          retJoin2 = (some sret↑)⌝ ∗
                                                                                        interp_cond («Σ» := «Σ») (α := α) (β := β)
                                                                                          (spawnMeta.2 vsret sret)))
                                                                                  (↑N : CoPset)) =
                                                                                iprop(
                                                                                  SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                                    (α := α) (β := β) (τ := τ)
                                                                                    mtid stid ∗
                                                                                    ∃ vsret sret,
                                                                                      ⌜vretJoin2 = (some vsret↑) ∧
                                                                                        retJoin2 = (some sret↑)⌝ ∗
                                                                                      interp_cond («Σ» := «Σ») (α := α) (β := β)
                                                                                        (spawnMeta.2 vsret sret)) := by
                                                                            change (Atomic.fspec_winv
                                                                              (Γ := Γ) («Σ» := «Σ»)
                                                                              (α := α) (β := β)
                                                                              (P := iprop(
                                                                                SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                                  (α := α) (β := β) (τ := τ)
                                                                                  mtid stid ∗
                                                                                  ∃ vsret sret,
                                                                                    ⌜vretJoin2 = (some vsret↑) ∧
                                                                                      retJoin2 = (some sret↑)⌝ ∗
                                                                                    interp_cond («Σ» := «Σ») (α := α) (β := β)
                                                                                      (spawnMeta.2 vsret sret)))
                                                                              (↑N : CoPset)).remainder = _
                                                                            rfl
                                                                          rw [hJoinPostWPremainder2]
                                                                          iintro ASMJoin2
                                                                          icases ASMJoin2 with
                                                                            ⟨Htid, ASMJoin2⟩
                                                                          icases ASMJoin2 with
                                                                            ⟨%vsret2, %sret2,
                                                                              HPureJoin2,
                                                                              HpostJoin2⟩
                                                                          icases HPureJoin2 with
                                                                            %HPureJoin2
                                                                          rcases HPureJoin2 with
                                                                            ⟨HvretJoin2,
                                                                              HretJoin2⟩
                                                                          have HvretJoin2Down :
                                                                              Any.downcast
                                                                                (T := Option SAny.t.{g})
                                                                                vretJoin2 =
                                                                                some (some vsret2) := by
                                                                            rw [HvretJoin2]
                                                                            exact Any.upcast_downcast
                                                                              (some vsret2 :
                                                                                Option SAny.t.{g})
                                                                          have HretJoin2Down :
                                                                              Any.downcast
                                                                                (T := Option SAny.t.{g})
                                                                                retJoin2 =
                                                                                some (some sret2) := by
                                                                            rw [HretJoin2]
                                                                            exact Any.upcast_downcast
                                                                              (some sret2 :
                                                                                Option SAny.t.{g})
                                                                          letI : COptionNorm
                                                                              (Any.downcast
                                                                                (T := Option SAny.t.{g})
                                                                                vretJoin2)
                                                                              (some (some vsret2)) :=
                                                                            ⟨HvretJoin2Down⟩
                                                                          letI : COptionNorm
                                                                              (Any.downcast
                                                                                (T := Option SAny.t.{g})
                                                                                retJoin2)
                                                                              (some (some sret2)) :=
                                                                            ⟨HretJoin2Down⟩
                                                                          ihave W2 := incr_post_elim
                                                                            (Γ := Γ) («Σ» := «Σ»)
                                                                            (α := α) (β := β)
                                                                            (τ := τ) γ vsret2
                                                                            sret2 $$ HpostJoin2
                                                                          have hJoinPostWPspace2 :
                                                                              WP_space (Γ := Γ) («Σ» := «Σ»)
                                                                                (α := α) (β := β)
                                                                                (P := iprop(
                                                                                  winv (Γ := Γ) («Σ» := «Σ»)
                                                                                    (α := α) (β := β)
                                                                                    ((↑N : CoPset), (↑N : CoPset)) ∗
                                                                                  SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                                    (α := α) (β := β) (τ := τ)
                                                                                    mtid stid ∗
                                                                                    ∃ vsret sret,
                                                                                      ⌜vretJoin2 = (some vsret↑) ∧
                                                                                        retJoin2 = (some sret↑)⌝ ∗
                                                                                      interp_cond («Σ» := «Σ») (α := α) (β := β) (spawnMeta.2 vsret sret)))
                                                                                (i := Atomic.fspec_winv
                                                                                  (Γ := Γ) («Σ» := «Σ»)
                                                                                  (α := α) (β := β)
                                                                                  (P := iprop(
                                                                                    SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                                      (α := α) (β := β) (τ := τ)
                                                                                      mtid stid ∗
                                                                                      ∃ vsret sret,
                                                                                        ⌜vretJoin2 = (some vsret↑) ∧
                                                                                          retJoin2 = (some sret↑)⌝ ∗
                                                                                        interp_cond («Σ» := «Σ») (α := α) (β := β)
                                                                                          (spawnMeta.2 vsret sret)))
                                                                                  (↑N : CoPset)) =
                                                                                (↑N : CoPset) := by
                                                                            change (Atomic.fspec_winv
                                                                              (Γ := Γ) («Σ» := «Σ»)
                                                                              (α := α) (β := β)
                                                                              (P := iprop(
                                                                                SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                                  (α := α) (β := β) (τ := τ)
                                                                                  mtid stid ∗
                                                                                  ∃ vsret sret,
                                                                                    ⌜vretJoin2 = (some vsret↑) ∧
                                                                                      retJoin2 = (some sret↑)⌝ ∗
                                                                                    interp_cond («Σ» := «Σ»)
                                                                                      (α := α) (β := β)
                                                                                      (spawnMeta.2 vsret sret)))
                                                                              (↑N : CoPset)).space = (↑N : CoPset)
                                                                            rfl
                                                                          rw [hJoinPostWPspace2]
                                                                          rw [hUnion]
                                                                          cStepsS
                                                                          cStepsT
                                                                          _atomicRewriteS (rw [HvretJoin2Down])
                                                                          cNormS
                                                                          cNormS
                                                                          _atomicRewriteT (rw [HretJoin2Down])
                                                                          cNormT
                                                                          cNormT
                                                                          iapply (wsim_yield_tgt_ir
                                                                            (Γ := Γ) («Σ» := «Σ»)
                                                                            (α := α) (β := β)
                                                                            (τ := τ)
                                                                            (Es := (↑N : CoPset))
                                                                            (g := ibot)
                                                                            (mtid := mtid)
                                                                            (stid := stid))
                                                                          · exact HYieldSp
                                                                          · exact HNoYieldSpecT
                                                                          · simp [msk_real,
                                                                              msk_scp, msk_true,
                                                                              subevent_call_cris_eq]
                                                                          · isplitl [IST]
                                                                            · iexact IST
                                                                            · isplitl [Htid]
                                                                              · iexact Htid
                                                                              · iintro IST
                                                                                iintro Htid
                                                                                cNormT
                                                                                have hAcquireFspNorm :
                                                                                    COptionNorm
                                                                                      (fsp_some (fspec_to_rel
                                                                                        (LockA.acquire_spec
                                                                                          (Γ := Γ) («Σ» := «Σ»)
                                                                                          (α := α) (β := β)
                                                                                          (τ := τ) (↑N : CoPset))))
                                                                                      (some (fspec_to_rel
                                                                                        (LockA.acquire_spec
                                                                                          (Γ := Γ) («Σ» := «Σ»)
                                                                                          (α := α) (β := β)
                                                                                          (τ := τ) (↑N : CoPset)))) :=
                                                                                  ⟨rfl⟩
                                                                                letI : COptionNorm
                                                                                    (fsp_some (fspec_to_rel
                                                                                      (LockA.acquire_spec
                                                                                        (Γ := Γ) («Σ» := «Σ»)
                                                                                        (α := α) (β := β)
                                                                                        (τ := τ) (↑N : CoPset))))
                                                                                    (some (fspec_to_rel
                                                                                      (LockA.acquire_spec
                                                                                        (Γ := Γ) («Σ» := «Σ»)
                                                                                        (α := α) (β := β)
                                                                                        (τ := τ) (↑N : CoPset)))) :=
                                                                                  hAcquireFspNorm
                                                                                letI cMaskPassAcquire :
                                                                                    CMaskPass
                                                                                      (msk_real
                                                                                        (msk_scp
                                                                                          CRIS.SpinLockMainI.scopes
                                                                                          (msk_true («Σ» := «Σ»))))
                                                                                      (subevent (E := callE.{g+1})
                                                                                        (F := crisE.{g+1} «Σ»)
                                                                                        Any.t.{g+1}
                                                                                        (callE.Call
                                                                                          (fn_name
                                                                                            SpinLockHdr.acquire.{g+1})
                                                                                          ((([Vptr bofs_l] :
                                                                                            List val.{g+1})↑) :
                                                                                            Any.t.{g+1}))) :=
                                                                                  { eq := by
                                                                                      simp [msk_real, msk_scp,
                                                                                        msk_true,
                                                                                        subevent_call_cris_eq] }
                                                                                have HNoAcquireSpecT :
                                                                                    PartialMap.get?
                                                                                        ((∅ : specmap.{g+1} «Σ»).1)
                                                                                        (fname.funid
                                                                                          (fn_name
                                                                                            SpinLockHdr.acquire.{g+1})) =
                                                                                      none := by
                                                                                  change PartialMap.get?
                                                                                    (∅ : GMap fname
                                                                                      (fspec_rel.{g+1} «Σ»))
                                                                                    (fname.funid
                                                                                      (fn_name
                                                                                        SpinLockHdr.acquire.{g+1})) = none
                                                                                  exact Iris.Std.lookup_empty
                                                                                letI : COptionNorm
                                                                                    (PartialMap.get?
                                                                                      ((∅ : specmap.{g+1} «Σ»).1)
                                                                                      (fname.funid
                                                                                        (fn_name
                                                                                          SpinLockHdr.acquire.{g+1})))
                                                                                    none := ⟨HNoAcquireSpecT⟩
                                                                                iapply wsim_tau_tgt
                                                                                simp [HNoAcquireSpecT]
                                                                                cNormT
                                                                                have HfindAcquire :=
                                                                                  mi_fl_tgt_lookup_spinlock_acquire
                                                                                    (Γ := Γ) («Σ» := «Σ»)
                                                                                    (α := α) (β := β) (τ := τ)
                                                                                    N sp_s sp_t
                                                                                iapply wsim_inline_tgt
                                                                                · exact HfindAcquire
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
                                                                                let lockMeta :
                                                                                    (LockA.acquire_spec (Γ := Γ)
                                                                                      («Σ» := «Σ») (α := α)
                                                                                      (β := β) (τ := τ)
                                                                                      (↑N : CoPset)).meta :=
                                                                                  ((stid, mtid),
                                                                                    (γl, Vptr bofs_l,
                                                                                      Sigma.mk 0
                                                                                        (SpinLockMainA.lock_P
                                                                                          (Γ := Γ) («Σ» := «Σ»)
                                                                                          (α := α) (β := β)
                                                                                          (τ := τ) (blk, 0) γ)))
                                                                                let acquireArg : Any.t.{g+1} :=
                                                                                  ((([Vptr bofs_l] : List val.{g+1})↑) :
                                                                                    Any.t.{g+1})
                                                                                cForceT lockMeta
                                                                                cForceT acquireArg
                                                                                cStepsT
                                                                                dsimp [LockA.acquire_spec,
                                                                                  SchA.fspec_sch, fspec_winv,
                                                                                  fspec_mk, fspec_simple,
                                                                                  lockMeta, acquireArg]
                                                                                iapply (wsim_assume_tgt_WP
                                                                                  (Γ := Γ) (α := α) (β := β)
                                                                                  (Ew := (↑N : CoPset))
                                                                                  (E := (↑N : CoPset)))
                                                                                · rfl
                                                                                · rfl
                                                                                dsimp [WP_remainder,
                                                                                  WP.remainder, fspec_winv,
                                                                                  fspec_mk, fspec_simple,
                                                                                  lockMeta, acquireArg]
                                                                                isplitl [Htid Lock]
                                                                                · isplitl [Htid]
                                                                                  · iexact Htid
                                                                                  · isplitl []
                                                                                    · ipure_intro; rfl
                                                                                    · isplitl []
                                                                                      · ipure_intro; rfl
                                                                                      · iunfold LockA.is_lock
                                                                                        iexists bofs_l
                                                                                        isplitl []
                                                                                        · ipure_intro
                                                                                          rfl
                                                                                        · iexact Lock
                                                                                · cStepsT
                                                                                  cStepsT
                                                                                  unfold LockA.acquire
                                                                                  cNormT
                                                                                  iapply (wsim_yield_i_i (Γ := Γ)
                                                                                    («Σ» := «Σ») (α := α)
                                                                                    (β := β) (τ := τ)
                                                                                    (E := ((↑N : CoPset) \
                                                                                      (↑N : CoPset)))
                                                                                    (Es := (↑N : CoPset))
                                                                                    (Et := (↑N : CoPset))
                                                                                    (g := ibot))
                                                                                  · exact HYieldSp
                                                                                  · exact HYieldSpT
                                                                                  · exact msk_scp_true_img LockA.scopes
                                                                                  · simp [msk_scp, msk_true,
                                                                                      subevent_call_cris_eq]
                                                                                  · exact fun _ hp => hp
                                                                                  · rfl
                                                                                  · isplitl [IST]
                                                                                    · iexact IST
                                                                                    · iintro IST
                                                                                      cStepsT
                                                                                      iintro %retAcquire
                                                                                      cStepsT
                                                                                      iintro GRT
                                                                                      cStepsT
                                                                                      icases GRT with
                                                                                        ⟨WINV2, Htid2, HretAcquire,
                                                                                          HtrueAcquire, TKN, P⟩
                                                                                      ipure HretAcquire
                                                                                      subst retAcquire
                                                                                      cStepsT
                                                                                      iapply (wsim_init_winv
                                                                                        (Γ := Γ) (α := α)
                                                                                        (β := β)
                                                                                        (Ew := ((↑N : CoPset) \
                                                                                          (↑N : CoPset)))
                                                                                        (E := ((↑N : CoPset) \
                                                                                          (↑N : CoPset)))
                                                                                        (Ew' := (↑N : CoPset))
                                                                                        (E' := (↑N : CoPset)))
                                                                                      isplitl [WINV2]
                                                                                      · iexact WINV2
                                                                                      · rw [hUnion]
                                                                                        simp only [Any.upcast_downcast]
                                                                                        cNormT
                                                                                        iapply (wsim_yield_tgt_ir
                                                                                          (Γ := Γ) («Σ» := «Σ»)
                                                                                          (α := α) (β := β)
                                                                                          (τ := τ)
                                                                                          (Es := (↑N : CoPset))
                                                                                          (g := ibot)
                                                                                          (mtid := mtid)
                                                                                          (stid := stid))
                                                                                        · exact HYieldSp
                                                                                        · exact HNoYieldSpecT
                                                                                        · simp [msk_real,
                                                                                            msk_scp, msk_true,
                                                                                            subevent_call_cris_eq]
                                                                                        · isplitl [IST]
                                                                                          · iexact IST
                                                                                          · isplitl [Htid2]
                                                                                            · iexact Htid2
                                                                                            · iintro IST
                                                                                              iintro Htid
                                                                                              ihave HP :=
                                                                                                lock_P_elim
                                                                                                  (Γ := Γ) («Σ» := «Σ»)
                                                                                                  (α := α) (β := β)
                                                                                                  (τ := τ)
                                                                                                  (loc := (blk, 0))
                                                                                                  (γ := γ) $$ P
                                                                                              icases HP with ⟨%x, HP⟩
                                                                                              icases HP with ⟨PT, Hauth⟩
                                                                                              letI : spinlockmainG «Σ» :=
                                                                                                subHG_spinlockmainG
                                                                                                  (Γ := Γ) («Σ» := «Σ»)
                                                                                                  (inferInstance :
                                                                                                    spinlockmainG Γ.toGRA)
                                                                                              ihave Wfull :
                                                                                                  ((own
                                                                                                    (A := SpinLockMainRA.{g+1})
                                                                                                    γ
                                                                                                    (ULift.up
                                                                                                      (◯F (zOfInt 2 : ZR.{g+1}) :
                                                                                                        SpinLockMainInnerRA.{g+1}) :
                                                                                                      SpinLockMainRA.{g+1})) :
                                                                                                    iProp «Σ») $$ [W1 W2]
                                                                                              · iapply
                                                                                                  (spinlockmain_frag_one_one_full
                                                                                                    (γ := γ))
                                                                                                isplitl [W1]
                                                                                                · iexact W1
                                                                                                · iexact W2
                                                                                              isimpl in Hauth
                                                                                              ihave %HcounterAgreeValid :=
                                                                                                (own_valid_2 («Σ» := «Σ»)
                                                                                                  (A := SpinLockMainRA.{g+1}) γ
                                                                                                  (ULift.up
                                                                                                    (●F (zOfInt x.down.down : ZR.{g+1}) :
                                                                                                      SpinLockMainInnerRA.{g+1}))
                                                                                                  (ULift.up
                                                                                                    (◯F (zOfInt 2 : ZR.{g+1}) :
                                                                                                      SpinLockMainInnerRA.{g+1}))) $$
                                                                                                  [Hauth Wfull]
                                                                                              · isplitl [Hauth]
                                                                                                · iexact Hauth
                                                                                                · iexact Wfull
                                                                                              change ✓
                                                                                                ((●F (zOfInt x.down.down : ZR.{g+1}) :
                                                                                                    SpinLockMainInnerRA.{g+1}) •
                                                                                                  (◯F (zOfInt 2 : ZR.{g+1}) :
                                                                                                    SpinLockMainInnerRA.{g+1})) at HcounterAgreeValid
                                                                                              have HcounterEqZR :
                                                                                                  (zOfInt x.down.down :
                                                                                                    ZR.{g+1}) =
                                                                                                    (zOfInt 2 :
                                                                                                      ZR.{g+1}) :=
                                                                                                Iris.Discrete.FracAuth.agree
                                                                                                  (F := Qp) (A := ZR.{g+1})
                                                                                                  HcounterAgreeValid
                                                                                              have HcounterEq :
                                                                                                  x.down.down = (2 : Int) := by
                                                                                                injection HcounterEqZR
                                                                                              ieval (rewrite [HcounterEq]) in Hauth
                                                                                              ieval (rewrite [HcounterEq]) in PT
                                                                                              letI : memGS «Σ» :=
                                                                                                subHG_memGS (Γ := Γ)
                                                                                                  («Σ» := «Σ»)
                                                                                                  (inferInstance :
                                                                                                    memGS Γ.toGRA)
                                                                                              have HNoMemLoadSpecT :
                                                                                                  PartialMap.get?
                                                                                                      ((∅ : specmap.{g+1} «Σ»).1)
                                                                                                      (fname.funid
                                                                                                        (fn_name
                                                                                                          MemHdr.load.{g+1})) =
                                                                                                    none := by
                                                                                                change PartialMap.get?
                                                                                                  (∅ : GMap fname
                                                                                                    (fspec_rel.{g+1} «Σ»))
                                                                                                  (fname.funid
                                                                                                    (fn_name
                                                                                                      MemHdr.load.{g+1})) = none
                                                                                                exact Iris.Std.lookup_empty
                                                                                              letI : COptionNorm
                                                                                                  (PartialMap.get?
                                                                                                    ((∅ : specmap.{g+1} «Σ»).1)
                                                                                                    (fname.funid
                                                                                                      (fn_name
                                                                                                        MemHdr.load.{g+1})))
                                                                                                  none := ⟨HNoMemLoadSpecT⟩
                                                                                              letI cMaskPassLoad :
                                                                                                  CMaskPass
                                                                                                    (msk_real
                                                                                                      (msk_scp
                                                                                                        CRIS.SpinLockMainI.scopes
                                                                                                        (msk_true («Σ» := «Σ»))))
                                                                                                    (subevent (E := callE.{g+1})
                                                                                                      (F := crisE.{g+1} «Σ»)
                                                                                                      Any.t.{g+1}
                                                                                                      (callE.Call
                                                                                                        (fn_name
                                                                                                          MemHdr.load.{g+1})
                                                                                                        ((([Vptr (blk, 0)] :
                                                                                                          List val.{g+1})↑) :
                                                                                                          Any.t.{g+1}))) :=
                                                                                                { eq := by
                                                                                                    simp [msk_real, msk_scp,
                                                                                                      msk_true,
                                                                                                      subevent_call_cris_eq] }
                                                                                              cNormT
                                                                                              iapply wsim_tau_tgt
                                                                                              _atomicRewriteT
                                                                                                (unfold SModTr.HoareCall;
                                                                                                  rw [HNoMemLoadSpecT])
                                                                                              cNormT
                                                                                              try unfold SModTr.triggerCall
                                                                                              try unfold itreeS.trigger
                                                                                              try unfold ITree.trigger
                                                                                              try unfold itreeS.vis
                                                                                              rw [SBRed.vis]
                                                                                              simp [cMaskPassLoad.eq, SBRed.ret]
                                                                                              have HfindLoad :=
                                                                                                mi_fl_tgt_lookup_mem_load
                                                                                                  (Γ := Γ) («Σ» := «Σ»)
                                                                                                  (α := α) (β := β)
                                                                                                  (τ := τ) N sp_s sp_t
                                                                                              iapply (MemTactics.wsim_mem_load
                                                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                                                (α := α) (β := β) (τ := τ)
                                                                                                (fl_s := sandbox_fnsemmap
                                                                                                  (Mod.fnsems (MA
                                                                                                    (Γ := Γ) («Σ» := «Σ»)
                                                                                                    (α := α) (β := β)
                                                                                                    (τ := τ) N sp_s sp_t)))
                                                                                                (fl_t := sandbox_fnsemmap
                                                                                                  (Mod.fnsems (MI
                                                                                                    (Γ := Γ) («Σ» := «Σ»)
                                                                                                    (α := α) (β := β)
                                                                                                    (τ := τ) N sp_s sp_t)))
                                                                                                (Ist := IstFull (Γ := Γ)
                                                                                                  («Σ» := «Σ») (α := α)
                                                                                                  (β := β) (τ := τ) N sp_s sp_t STATE)
                                                                                                (RR := ist_with_eq
                                                                                                  (IstFull (Γ := Γ)
                                                                                                    («Σ» := «Σ») (α := α)
                                                                                                    (β := β) (τ := τ) N sp_s sp_t STATE))
                                                                                                (ps := true) (pt := true)
                                                                                                (sp := sp_s) (b := blk)
                                                                                                (ofs := 0)
                                                                                                (q := (1 : Qp))
                                                                                                (v := (Vint 2 :
                                                                                                  val.{g+1}))
                                                                                                (msk := CRIS.MemA.mask («Σ» := «Σ»))
                                                                                                (k_s := _) (k_t := _)
                                                                                                (E1 := (↑N : CoPset))
                                                                                                (E2 := (↑N : CoPset))
                                                                                                (grel := ibot)
                                                                                                HfindLoad
                                                                                                (memA_mask_img («Σ» := «Σ»))) $$ PT [-]
                                                                                              iintro PT
                                                                                              letI hLoadDown : COptionNorm
                                                                                                  (Any.downcast
                                                                                                    (T := val.{g+1})
                                                                                                    (((Vint 2 :
                                                                                                      val.{g+1})↑) :
                                                                                                      Any.t.{g+1}))
                                                                                                  (some (Vint 2 :
                                                                                                    val.{g+1})) := ⟨by
                                                                                                exact Any.upcast_downcast
                                                                                                  (Vint 2 :
                                                                                                    val.{g+1})⟩
                                                                                              cNormT
                                                                                              iapply (wsim_yield_tgt_ir
                                                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                                                (α := α) (β := β)
                                                                                                (τ := τ)
                                                                                                (Es := (↑N : CoPset))
                                                                                                (g := ibot)
                                                                                                (mtid := mtid)
                                                                                                (stid := stid))
                                                                                              · exact HYieldSp
                                                                                              · exact HNoYieldSpecT
                                                                                              · simp [msk_real, msk_scp,
                                                                                                  msk_true,
                                                                                                  subevent_call_cris_eq]
                                                                                              · isplitl [IST]
                                                                                                · iexact IST
                                                                                                · isplitl [Htid]
                                                                                                  · iexact Htid
                                                                                                  · iintro IST
                                                                                                    iintro Htid
                                                                                                    cNormT
                                                                                                    letI hLoadArg :
                                                                                                        COptionNorm
                                                                                                          (pargs [Tint]
                                                                                                            [Vint (2 : Int)])
                                                                                                          (some (zOfInt
                                                                                                            (2 : Int) :
                                                                                                            Z.{g+1})) :=
                                                                                                      ⟨rfl⟩
                                                                                                    cNormT
                                                                                                    rw [hLoadArg.eq]
                                                                                                    cNormT
                                                                                                    iapply (wsim_yield_tgt_ir
                                                                                                      (Γ := Γ) («Σ» := «Σ»)
                                                                                                      (α := α) (β := β)
                                                                                                      (τ := τ)
                                                                                                      (Es := (↑N : CoPset))
                                                                                                      (g := ibot)
                                                                                                      (mtid := mtid)
                                                                                                      (stid := stid))
                                                                                                    · exact HYieldSp
                                                                                                    · exact HNoYieldSpecT
                                                                                                    · simp [msk_real, msk_scp,
                                                                                                        msk_true,
                                                                                                        subevent_call_cris_eq]
                                                                                                    · isplitl [IST]
                                                                                                      · iexact IST
                                                                                                      · isplitl [Htid]
                                                                                                        · iexact Htid
                                                                                                        · iintro IST
                                                                                                          iintro Htid
                                                                                                          cNormT
                                                                                                          have hReleaseFspNorm :
                                                                                                              COptionNorm
                                                                                                                (fsp_some
                                                                                                                  (fspec_to_rel
                                                                                                                    (LockA.release_spec
                                                                                                                      (Γ := Γ) («Σ» := «Σ»)
                                                                                                                      (α := α) (β := β)
                                                                                                                      (τ := τ) (↑N : CoPset))))
                                                                                                                (some
                                                                                                                  (fspec_to_rel
                                                                                                                    (LockA.release_spec
                                                                                                                      (Γ := Γ) («Σ» := «Σ»)
                                                                                                                      (α := α) (β := β)
                                                                                                                      (τ := τ) (↑N : CoPset)))) :=
                                                                                                            ⟨rfl⟩
                                                                                                          letI : COptionNorm
                                                                                                              (fsp_some
                                                                                                                (fspec_to_rel
                                                                                                                  (LockA.release_spec
                                                                                                                    (Γ := Γ) («Σ» := «Σ»)
                                                                                                                    (α := α) (β := β)
                                                                                                                    (τ := τ) (↑N : CoPset))))
                                                                                                              (some
                                                                                                                (fspec_to_rel
                                                                                                                  (LockA.release_spec
                                                                                                                    (Γ := Γ) («Σ» := «Σ»)
                                                                                                                    (α := α) (β := β)
                                                                                                                    (τ := τ) (↑N : CoPset)))) :=
                                                                                                            hReleaseFspNorm
                                                                                                          letI cMaskPassRelease :
                                                                                                              CMaskPass
                                                                                                                (msk_real
                                                                                                                  (msk_scp
                                                                                                                    CRIS.SpinLockMainI.scopes
                                                                                                                    (msk_true («Σ» := «Σ»))))
                                                                                                                (subevent (E := callE.{g+1})
                                                                                                                  (F := crisE.{g+1} «Σ»)
                                                                                                                  Any.t.{g+1}
                                                                                                                  (callE.Call
                                                                                                                    (fn_name
                                                                                                                      SpinLockHdr.release.{g+1})
                                                                                                                    ((([Vptr bofs_l] :
                                                                                                                      List val.{g+1})↑) :
                                                                                                                      Any.t.{g+1}))) :=
                                                                                                            { eq := by
                                                                                                                simp [msk_real,
                                                                                                                  msk_scp, msk_true,
                                                                                                                  subevent_call_cris_eq] }
                                                                                                          have HNoReleaseSpecT :
                                                                                                              PartialMap.get?
                                                                                                                ((∅ : specmap.{g+1} «Σ»).1)
                                                                                                                (fname.funid
                                                                                                                  (fn_name
                                                                                                                    SpinLockHdr.release.{g+1})) =
                                                                                                                none := by
                                                                                                            change PartialMap.get?
                                                                                                              (∅ : GMap fname
                                                                                                                (fspec_rel.{g+1} «Σ»))
                                                                                                              (fname.funid
                                                                                                                (fn_name
                                                                                                                  SpinLockHdr.release.{g+1})) = none
                                                                                                            exact Iris.Std.lookup_empty
                                                                                                          letI : COptionNorm
                                                                                                              (PartialMap.get?
                                                                                                                ((∅ : specmap.{g+1} «Σ»).1)
                                                                                                                (fname.funid
                                                                                                                  (fn_name
                                                                                                                    SpinLockHdr.release.{g+1})))
                                                                                                              none := ⟨HNoReleaseSpecT⟩
                                                                                                          iapply wsim_tau_tgt
                                                                                                          simp [HNoReleaseSpecT]
                                                                                                          cNormT
                                                                                                          have HfindRelease :=
                                                                                                            mi_fl_tgt_lookup_spinlock_release
                                                                                                              (Γ := Γ) («Σ» := «Σ»)
                                                                                                              (α := α) (β := β)
                                                                                                              (τ := τ) N sp_s sp_t
                                                                                                          iapply wsim_inline_tgt
                                                                                                          · exact HfindRelease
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
                                                                                                          let lockMeta :
                                                                                                              (LockA.release_spec
                                                                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                                                                (α := α) (β := β)
                                                                                                                (τ := τ)
                                                                                                                (↑N : CoPset)).meta :=
                                                                                                            ((stid, mtid),
                                                                                                              (γl, Vptr bofs_l,
                                                                                                                Sigma.mk 0
                                                                                                                  (SpinLockMainA.lock_P
                                                                                                                    (Γ := Γ) («Σ» := «Σ»)
                                                                                                                    (α := α) (β := β)
                                                                                                                    (τ := τ) (blk, 0) γ)))
                                                                                                          let releaseArg : Any.t.{g+1} :=
                                                                                                            ((([Vptr bofs_l] :
                                                                                                              List val.{g+1})↑) :
                                                                                                              Any.t.{g+1})
                                                                                                          cForceT lockMeta
                                                                                                          cForceT releaseArg
                                                                                                          cStepsT
                                                                                                          dsimp [LockA.release_spec,
                                                                                                            SchA.fspec_sch, fspec_winv,
                                                                                                            fspec_mk, fspec_simple,
                                                                                                            lockMeta, releaseArg]
                                                                                                          iapply (wsim_assume_tgt_WP
                                                                                                            (Γ := Γ) (α := α)
                                                                                                            (β := β)
                                                                                                            (Ew := (↑N : CoPset))
                                                                                                            (E := (↑N : CoPset)))
                                                                                                          · rfl
                                                                                                          · rfl
                                                                                                          dsimp [WP_remainder,
                                                                                                            WP.remainder, fspec_winv,
                                                                                                            fspec_mk, fspec_simple,
                                                                                                            lockMeta, releaseArg]
                                                                                                          isplitl [Htid TKN PT Hauth]
                                                                                                          · isplitl [Htid]
                                                                                                            · iexact Htid
                                                                                                            · isplitl []
                                                                                                              · ipure_intro; rfl
                                                                                                              · isplitl []
                                                                                                                · ipure_intro; rfl
                                                                                                                · isplitl []
                                                                                                                  · iunfold LockA.is_lock
                                                                                                                    iexists bofs_l
                                                                                                                    isplitl []
                                                                                                                    · ipure_intro
                                                                                                                      rfl
                                                                                                                    · iexact Lock
                                                                                                                  · isplitl [TKN]
                                                                                                                    · iexact TKN
                                                                                                                    · iapply (lock_P_intro
                                                                                                                        (Γ := Γ) («Σ» := «Σ»)
                                                                                                                        (α := α) (β := β)
                                                                                                                        (τ := τ)
                                                                                                                        (loc := (blk, 0))
                                                                                                                        (γ := γ))
                                                                                                                      iexists
                                                                                                                        (ULift.up
                                                                                                                          (zOfInt
                                                                                                                            (2 : Int) :
                                                                                                                            Z.{g+1}))
                                                                                                                      isplitl [PT]
                                                                                                                      · iexact PT
                                                                                                                      · iexact Hauth
                                                                                                          · cStepsT
                                                                                                            cStepsT
                                                                                                            unfold LockA.release
                                                                                                            cNormT
                                                                                                            iapply (wsim_yield_i_i
                                                                                                              (Γ := Γ) («Σ» := «Σ»)
                                                                                                              (α := α) (β := β)
                                                                                                              (τ := τ)
                                                                                                              (E := ((↑N : CoPset) \
                                                                                                                (↑N : CoPset)))
                                                                                                              (Es := (↑N : CoPset))
                                                                                                              (Et := (↑N : CoPset))
                                                                                                              (g := ibot))
                                                                                                            · exact HYieldSp
                                                                                                            · exact HYieldSpT
                                                                                                            · exact msk_scp_true_img LockA.scopes
                                                                                                            · simp [msk_scp, msk_true,
                                                                                                                subevent_call_cris_eq]
                                                                                                            · exact fun _ hp => hp
                                                                                                            · rfl
                                                                                                            · isplitl [IST]
                                                                                                              · iexact IST
                                                                                                              · iintro IST
                                                                                                                cStepsT
                                                                                                                iintro %retRelease
                                                                                                                cStepsT
                                                                                                                iintro GRT
                                                                                                                cStepsT
                                                                                                                icases GRT with
                                                                                                                  ⟨WINV3, Htid3,
                                                                                                                    HretRelease,
                                                                                                                    HundefRelease⟩
                                                                                                                ipure HretRelease
                                                                                                                subst retRelease
                                                                                                                cStepsT
                                                                                                                iapply (wsim_init_winv
                                                                                                                  (Γ := Γ) (α := α)
                                                                                                                  (β := β)
                                                                                                                  (Ew := ((↑N : CoPset) \
                                                                                                                    (↑N : CoPset)))
                                                                                                                  (E := ((↑N : CoPset) \
                                                                                                                    (↑N : CoPset)))
                                                                                                                  (Ew' := (↑N : CoPset))
                                                                                                                  (E' := (↑N : CoPset)))
                                                                                                                isplitl [WINV3]
                                                                                                                · iexact WINV3
                                                                                                                · rw [hUnion]
                                                                                                                  simp only [Any.upcast_downcast]
                                                                                                                  cNormT
                                                                                                                  iapply (wsim_yield_tgt_ir
                                                                                                                    (Γ := Γ) («Σ» := «Σ»)
                                                                                                                    (α := α) (β := β)
                                                                                                                    (τ := τ)
                                                                                                                    (Es := (↑N : CoPset))
                                                                                                                    (g := ibot)
                                                                                                                    (mtid := mtid)
                                                                                                                    (stid := stid))
                                                                                                                  · exact HYieldSp
                                                                                                                  · exact HNoYieldSpecT
                                                                                                                  · simp [msk_real,
                                                                                                                      msk_scp, msk_true,
                                                                                                                      subevent_call_cris_eq]
                                                                                                                  · isplitl [IST]
                                                                                                                    · iexact IST
                                                                                                                    · isplitl [Htid3]
                                                                                                                      · iexact Htid3
                                                                                                                      · iintro IST
                                                                                                                        iintro Htid
                                                                                                                        iapply wsim_yield_src
                                                                                                                        cNormS
                                                                                                                        letI cMaskPassPrintfT :
                                                                                                                            CMaskPass
                                                                                                                              (msk_real
                                                                                                                                (msk_scp
                                                                                                                                  CRIS.SpinLockMainI.scopes
                                                                                                                                  (msk_true («Σ» := «Σ»))))
                                                                                                                              (subevent
                                                                                                                                (E := coreE.{g+1})
                                                                                                                                (F := crisE.{g+1} «Σ»)
                                                                                                                                ImpUnit.{g+2}
                                                                                                                                (coreE.IO
                                                                                                                                  (O := Z.{g+2})
                                                                                                                                  (I := ImpUnit.{g+2})
                                                                                                                                  "printf"
                                                                                                                                  (ULift.up
                                                                                                                                    (zOfInt (2 : Int) :
                                                                                                                                      Z.{g+1}).down :
                                                                                                                                    Z.{g+2}))) :=
                                                                                                                          { eq := by
                                                                                                                              simp [msk_real,
                                                                                                                                msk_scp, msk_true,
                                                                                                                                subevent_core_cris_eq] }
                                                                                                                        cNormT
                                                                                                                        iapply wsim_io
                                                                                                                        iintro %retPrintf
                                                                                                                        cStepsS
                                                                                                                        cStepsT
                                                                                                                        iapply (wsim_yield_tgt_ir
                                                                                                                          (Γ := Γ) («Σ» := «Σ»)
                                                                                                                          (α := α) (β := β)
                                                                                                                          (τ := τ)
                                                                                                                          (Es := (↑N : CoPset))
                                                                                                                          (g := ibot)
                                                                                                                          (mtid := mtid)
                                                                                                                          (stid := stid))
                                                                                                                        · exact HYieldSp
                                                                                                                        · exact HNoYieldSpecT
                                                                                                                        · simp [msk_real,
                                                                                                                            msk_scp, msk_true,
                                                                                                                            subevent_call_cris_eq]
                                                                                                                        · isplitl [IST]
                                                                                                                          · iexact IST
                                                                                                                          · isplitl [Htid]
                                                                                                                            · iexact Htid
                                                                                                                            · iintro IST
                                                                                                                              iintro Htid
                                                                                                                              iapply wsim_yield_src
                                                                                                                              cNormS
                                                                                                                              iapply wsim_choose_src
                                                                                                                              let mainRet : Any.t.{g+1} :=
                                                                                                                                ((ULift.up () :
                                                                                                                                  ImpUnit.{g+1})↑)
                                                                                                                              iexists mainRet
                                                                                                                              cNormS
                                                                                                                              dsimp [
                                                                                                                                SpinLockMainA.main_spec,
                                                                                                                                SchA.fspec_sch]
                                                                                                                              iapply
                                                                                                                                (wsim_guarantee_src_WP
                                                                                                                                  (Γ := Γ) («Σ» := «Σ»)
                                                                                                                                  (α := α) (β := β)
                                                                                                                                  (fl_s := sandbox_fnsemmap
                                                                                                                                    (Mod.fnsems (MA
                                                                                                                                      (Γ := Γ)
                                                                                                                                      («Σ» := «Σ»)
                                                                                                                                      (α := α)
                                                                                                                                      (β := β)
                                                                                                                                      (τ := τ) N
                                                                                                                                      sp_s sp_t)))
                                                                                                                                  (fl_t := sandbox_fnsemmap
                                                                                                                                    (Mod.fnsems (MI
                                                                                                                                      (Γ := Γ)
                                                                                                                                      («Σ» := «Σ»)
                                                                                                                                      (α := α)
                                                                                                                                      (β := β)
                                                                                                                                      (τ := τ) N
                                                                                                                                      sp_s sp_t)))
                                                                                                                                  (Ist := IstFull
                                                                                                                                    (Γ := Γ)
                                                                                                                                    («Σ» := «Σ»)
                                                                                                                                    (α := α)
                                                                                                                                    (β := β)
                                                                                                                                    (τ := τ) N
                                                                                                                                    sp_s sp_t STATE)
                                                                                                                                  (R_s := Any.t.{g+1})
                                                                                                                                  (R_t := Any.t.{g+1})
                                                                                                                                  (g := ibot)
                                                                                                                                  (RR := ist_with_eq
                                                                                                                                    (IstFull
                                                                                                                                      (Γ := Γ)
                                                                                                                                      («Σ» := «Σ»)
                                                                                                                                      (α := α)
                                                                                                                                      (β := β)
                                                                                                                                      (τ := τ) N
                                                                                                                                      sp_s sp_t STATE))
                                                                                                                                  (ps := true)
                                                                                                                                  (pt := true)
                                                                                                                                  (k_s := _)
                                                                                                                                  (i_t := _)
                                                                                                                                  (Ew := (↑N : CoPset))
                                                                                                                                  (E := (↑N : CoPset)))
                                                                                                                              · intro p hp
                                                                                                                                exact hp
                                                                                                                              · intro p hp
                                                                                                                                exact hp
                                                                                                                              · isplitl [Htid]
                                                                                                                                · dsimp [
                                                                                                                                    WP_remainder,
                                                                                                                                    WP.remainder,
                                                                                                                                    fspec_winv_postcond,
                                                                                                                                    fspec_winv,
                                                                                                                                    fspec_mk,
                                                                                                                                    fspec_trivial,
                                                                                                                                    SpinLockMainA.main_spec]
                                                                                                                                  isplitl [Htid]
                                                                                                                                  · iexact Htid
                                                                                                                                  · ipure_intro
                                                                                                                                    rfl
                                                                                                                                · cNormS
                                                                                                                                  cNormT
                                                                                                                                  iapply wsim_ret
                                                                                                                                  iunfold ist_with_eq
                                                                                                                                  isplitl []
                                                                                                                                  · ipure_intro
                                                                                                                                    rfl
                                                                                                                                  · iexact IST

attribute [local instance_reducible] IstFull

@[rocq_alias MainIA.sim]
theorem sim (N : Namespace)
    (sp_s sp_t sp_user_s sp_user_t : specmap.{g+1} «Σ»)
    (SchInSp_s : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user_s (↑N : CoPset) ⊆ sp_s)
    (SchInSp_t : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user_t (↑N : CoPset) ⊆ sp_t)
    (MainInSp : CRIS.SpinLockMainA.sp (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) (↑N : CoPset) ⊆ sp_user_s) :
    ⊢@{iProp «Σ»} ISim.t (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp_s sp_t)
      (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp_s sp_t)
      (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp_s sp_t) := by
  iapply (ISim_reflR contextuality.open
    (SpinLockMainA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) N sp_s)
    (SpinLockMainI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ))
    (SpinLockA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp_t ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_s)
    (fun _ : stateGS «Σ» => iprop(True)))
  · iunfold ISim.init_ist
    iintro %WF
    isplitl []
    · ipure_intro
      change List.Subperm SpinLockMainA.scopes CRIS.SpinLockMainI.scopes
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
            by_cases Hmain : fname.entry = fn
            · rw [← Hmain] at Hv
              rw [spinLockMainA_fnsems_lookup_main
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) N sp_s] at Hv
              cases Hv
            by_cases Hincr : fname.funid (fn_name SpinLockMainHdr.incr.{g+1}) = fn
            · rw [← Hincr] at Hv
              rw [spinLockMainA_fnsems_lookup_incr
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) N sp_s] at Hv
              cases Hv
            have Hnone := spinLockMainA_fnsems_lookup_none
              (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) N sp_s fn Hmain Hincr
            rw [Hnone] at Hv
            cases Hv
      · intro fn Hfn
        by_cases Hmain : fname.entry = fn
        · rw [← Hmain]
          exact Iris.Std.elem_of_dom_2
            (spinLockMainI_fnsems_lookup_main
              (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
        by_cases Hincr : fname.funid (fn_name SpinLockMainHdr.incr.{g+1}) = fn
        · rw [← Hincr]
          exact Iris.Std.elem_of_dom_2
            (spinLockMainI_fnsems_lookup_incr
              (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
        rw [Iris.Std.elem_of_dom] at Hfn
        have Hnone := spinLockMainA_fnsems_lookup_none
          (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) N sp_s fn Hmain Hincr
        rw [Hnone] at Hfn
        simp at Hfn
    · iintro %fn %Hfn
      by_cases Hmain : fname.entry = fn
      · rw [← Hmain]
        iapply (main_simF (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) N sp_s sp_t sp_user_s sp_user_t
          SchInSp_s SchInSp_t MainInSp)
      by_cases Hincr : fname.funid (fn_name SpinLockMainHdr.incr.{g+1}) = fn
      · rw [← Hincr]
        iapply (incr_simF (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) N sp_s sp_t sp_user_s sp_user_t
          SchInSp_s SchInSp_t MainInSp)
      rw [Iris.Std.elem_of_dom] at Hfn
      have Hnone := spinLockMainA_fnsems_lookup_none
        (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp_s fn Hmain Hincr
      rw [Hnone] at Hfn
      simp at Hfn

@[rocq_alias MainIA.ctxr]
theorem ctxr (N : Namespace)
    (sp_s sp_t sp_user_s sp_user_t : specmap.{g+1} «Σ»)
    (SchInSp_s : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user_s (↑N : CoPset) ⊆ sp_s)
    (SchInSp_t : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user_t (↑N : CoPset) ⊆ sp_t)
    (MainInSp : CRIS.SpinLockMainA.sp (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) (↑N : CoPset) ⊆ sp_user_s) :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
      (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp_s sp_t)
      (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp_s sp_t) := by
  iapply (main_adequacy (τ := τ)
    (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) N sp_s sp_t)
    (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) N sp_s sp_t)
    (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) N sp_s sp_t))
  iapply (sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) N sp_s sp_t sp_user_s sp_user_t
    SchInSp_s SchInSp_t MainInSp)

end MainIA

end

end CRIS
