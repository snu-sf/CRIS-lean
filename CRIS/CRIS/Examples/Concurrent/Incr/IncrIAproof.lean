/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Concurrent.Incr.IncrA
public import CRIS.Examples.Concurrent.Incr.IncrI
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemA
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemTactics
public import CRIS.Library.Scheduler.SchTactics
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.Tactics
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Increment concrete-to-abstract proof

Lean port of `concurrent/incr/IncrIAproof.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

noncomputable section

namespace IncrIA

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [memGS Γ.toGRA]

@[rocq_alias IncrIA.MemA]
abbrev MemA (sp_m : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_m

@[rocq_alias IncrIA.IstFull]
def IstFull (sp_m : specmap.{g+1} «Σ») (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(True ∗ IstEq (STATE := STATE) (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_m))

@[rocq_alias IncrIA.MA]
abbrev MA (sp_m : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  IncrA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) ★
    MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_m

@[rocq_alias IncrIA.MI]
abbrev MI (sp_m : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  IncrI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) ★
    MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_m

private abbrev memA_mask : emask.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.mask («Σ» := «Σ»)

private abbrev memA_load : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.load («Σ» := «Σ»)

private abbrev memA_cas : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.cas («Σ» := «Σ»)

private theorem incrA_fnsems_lookup_incr :
    PartialMap.get?
        (Mod.fnsems (IncrA.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name IncrHdr.incr.{g+1})) =
      some (some (msk_scp IncrA.scopes msk_true,
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none, IncrA.incr (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))) := by
  dsimp [IncrA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    IncrA.smod, IncrA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

omit [memGS Γ.toGRA] in
private theorem incrI_fnsems_lookup_incr :
    PartialMap.get?
        (Mod.fnsems (IncrI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name IncrHdr.incr.{g+1})) =
      some (some (msk_scp IncrI.scopes msk_true,
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none, cfunU (E := crisE.{g+1} «Σ») IncrHdr.incr.{g+1}
            IncrI.incr))) := by
  dsimp [IncrI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    IncrI.smod, IncrI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem memA_fnsems_lookup_incr_none (sp_m : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) sp_m))
        (fname.funid (fn_name IncrHdr.incr.{g+1})) = none := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  dsimp [MemA, CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem MA_fnsems_lookup_incr (sp_m : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) sp_m))
        (fname.funid (fn_name IncrHdr.incr.{g+1})) =
      some (some (msk_scp IncrA.scopes msk_true,
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none, IncrA.incr (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))) := by
  exact lookup_fnsems_r2
    (m1 := IncrA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_m)
    (k := fname.funid (fn_name IncrHdr.incr.{g+1}))
    (v := some (msk_scp IncrA.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (none, IncrA.incr (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
    (incrA_fnsems_lookup_incr (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (memA_fnsems_lookup_incr_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_m)

private theorem MI_fnsems_lookup_incr (sp_m : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) sp_m))
        (fname.funid (fn_name IncrHdr.incr.{g+1})) =
      some (some (msk_scp IncrI.scopes msk_true,
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none, cfunU (E := crisE.{g+1} «Σ») IncrHdr.incr.{g+1}
            IncrI.incr))) := by
  exact lookup_fnsems_r2
    (m1 := IncrI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_m)
    (k := fname.funid (fn_name IncrHdr.incr.{g+1}))
    (v := some (msk_scp IncrI.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (none, cfunU (E := crisE.{g+1} «Σ») IncrHdr.incr.{g+1}
          IncrI.incr)))
    (incrI_fnsems_lookup_incr (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (memA_fnsems_lookup_incr_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_m)

omit [memGS Γ.toGRA] in
private theorem incrI_fnsems_lookup_load_none :
    PartialMap.get?
        (Mod.fnsems (IncrI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name MemHdr.load.{g+1})) = none := by
  dsimp [IncrI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    IncrI.smod, IncrI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem memA_fnsems_lookup_load (sp_m : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) sp_m))
        (fname.funid (fn_name MemHdr.load.{g+1})) =
      some (some (memA_mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_m
          (fsp_some (fspec_to_rel
            (memA_load (Γ := Γ) («Σ» := «Σ»))),
            fbody_trivial))) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  dsimp [MemA, CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem MI_fnsems_lookup_load (sp_m : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) sp_m))
        (fname.funid (fn_name MemHdr.load.{g+1})) =
      some (some (memA_mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_m
          (fsp_some (fspec_to_rel
            (memA_load (Γ := Γ) («Σ» := «Σ»))),
            fbody_trivial))) := by
  exact lookup_fnsems_l2
    (m1 := IncrI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_m)
    (k := fname.funid (fn_name MemHdr.load.{g+1}))
    (v := some (memA_mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_m
        (fsp_some (fspec_to_rel
          (memA_load (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    (incrI_fnsems_lookup_load_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (memA_fnsems_lookup_load (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_m)

private theorem MI_sandbox_lookup_load (sp_m : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems (MI (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) sp_m)))
        (fname.funid (fn_name MemHdr.load.{g+1})) =
      some (SB.sandbox_body
        (memA_mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_m
            (fsp_some (fspec_to_rel
              (memA_load (Γ := Γ) («Σ» := «Σ»))),
              fbody_trivial))) := by
  rw [sandbox_fnsemmap_lookup, MI_fnsems_lookup_load (Γ := Γ)
    («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_m]
  rfl

omit [memGS Γ.toGRA] in
private theorem incrI_fnsems_lookup_cas_none :
    PartialMap.get?
        (Mod.fnsems (IncrI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name MemHdr.cas.{g+1})) = none := by
  dsimp [IncrI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    IncrI.smod, IncrI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem memA_fnsems_lookup_cas (sp_m : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) sp_m))
        (fname.funid (fn_name MemHdr.cas.{g+1})) =
      some (some (memA_mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_m
          (fsp_some (fspec_to_rel
            (memA_cas (Γ := Γ) («Σ» := «Σ»))),
            fbody_trivial))) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  dsimp [MemA, CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem MI_fnsems_lookup_cas (sp_m : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) sp_m))
        (fname.funid (fn_name MemHdr.cas.{g+1})) =
      some (some (memA_mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_m
          (fsp_some (fspec_to_rel
            (memA_cas (Γ := Γ) («Σ» := «Σ»))),
            fbody_trivial))) := by
  exact lookup_fnsems_l2
    (m1 := IncrI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_m)
    (k := fname.funid (fn_name MemHdr.cas.{g+1}))
    (v := some (memA_mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_m
        (fsp_some (fspec_to_rel
          (memA_cas (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    (incrI_fnsems_lookup_cas_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (memA_fnsems_lookup_cas (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_m)

private theorem MI_sandbox_lookup_cas (sp_m : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems (MI (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) sp_m)))
        (fname.funid (fn_name MemHdr.cas.{g+1})) =
      some (SB.sandbox_body
        (memA_mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_m
            (fsp_some (fspec_to_rel
              (memA_cas (Γ := Γ) («Σ» := «Σ»))),
              fbody_trivial))) := by
  rw [sandbox_fnsemmap_lookup, MI_fnsems_lookup_cas (Γ := Γ)
    («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_m]
  rfl

private theorem MA_sandbox_lookup_incr (sp_m : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems (MA (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) sp_m)))
        (fname.funid (fn_name IncrHdr.incr.{g+1})) =
      some (SB.sandbox_body
        (msk_scp IncrA.scopes msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, IncrA.incr (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β)))) := by
  rw [sandbox_fnsemmap_lookup, MA_fnsems_lookup_incr (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) sp_m]
  rfl

private theorem MI_sandbox_lookup_incr (sp_m : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems (MI (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) sp_m)))
        (fname.funid (fn_name IncrHdr.incr.{g+1})) =
      some (SB.sandbox_body
        (msk_scp IncrI.scopes msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, cfunU (E := crisE.{g+1} «Σ») IncrHdr.incr.{g+1}
              IncrI.incr))) := by
  rw [sandbox_fnsemmap_lookup, MI_fnsems_lookup_incr (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) sp_m]
  rfl
@[rocq_alias IncrIA.incr_simF]
theorem incr_simF [STATE : stateGS «Σ»] (sp_m : specmap.{g+1} «Σ») :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_m)
      (Kt := MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp_m)
      (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) sp_m STATE)
      (fname.funid (fn_name IncrHdr.incr.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  rw [ISim.fnsem_ext_weaken EXTS (MA_sandbox_lookup_incr (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) sp_m)] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (msk_scp IncrI.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (none, cfunU (E := crisE.{g+1} «Σ») IncrHdr.incr.{g+1}
          IncrI.incr)))
  isplitl []
  · ipure_intro
    exact ISim.fnsem_ext_weaken EXTT (MI_sandbox_lookup_incr (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_m)
  · iunfold isim_fsem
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
    unfold IncrA.incr IncrI.incr
    cNormS
    cNormT
    cStepsS
    cStepsT
    aStepS (N bofsU) ->
    subst arg
    cStepsT
    aAddY
    rcases bofsU with ⟨⟨blk, ofs⟩⟩
    letI hPtr : COptionNorm (pargs [Tptr] [Vptr (blk, ofs)])
        (some (ULift.up (blk, ofs))) := ⟨rfl⟩
    simp [Any.upcast_downcast]
    rw [hPtr.eq]
    sYields
    iapply wsim_reset
    cCoind CIH g' LEg with (blk ofs)
    istart
    iintro Hloop
    sYieldS
    aUnfoldT
    aUnfoldS
    sYields
    sYieldS
    cStepsS
    iintro %vU
    cStepsS
    iintro Hpt
    letI : memGS «Σ» :=
      subHG_memGS (Γ := Γ) («Σ» := «Σ»)
        (inferInstance : memGS Γ.toGRA)
    letI cOptionNormEmpty (key : fname) :
        COptionNorm
          (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1) key) none :=
      ⟨by
        change PartialMap.get?
          (∅ : GMap fname (fspec_rel.{g+1} «Σ»)) key = none
        exact Iris.Std.lookup_empty⟩
    have HNoLoad :
        PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
          (fname.funid (fn_name MemHdr.load.{g+1})) = none := by
      change PartialMap.get?
        (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
        (fname.funid (fn_name MemHdr.load.{g+1})) = none
      exact Iris.Std.lookup_empty
    cStepsT
    _atomicRewriteT (unfold SModTr.HoareCall; rw [HNoLoad])
    cNormT
    cStepsT
    iapply (MemTactics.wsim_mem_load_memA (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ)
      (sp := sp_m)
      (b := blk) (ofs := ofs) (q := (1 : Qp))
      (v := Vint vU.down.down)) $$ %?_ Hpt
    · exact ISim.fnsem_ext_weaken EXTT (MI_sandbox_lookup_load (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) sp_m)
    iintro Hpt
    cForceS (Sum.inl PUnit.unit :
      EventUnit.{g+1} ⊕ Any.t.{g+1})
    cForcesS
    isplitl [Hpt]
    · iexact Hpt
    · letI hLoadDown : COptionNorm
          (Any.downcast (T := val.{g+1})
            (((Vint vU.down.down : val.{g+1})↑) :
              Any.t.{g+1}))
          (some (Vint vU.down.down : val.{g+1})) :=
        ⟨by
          exact Any.upcast_downcast
            (Vint vU.down.down : val.{g+1})⟩
      cStepsT
      cStepsS
      aUnfoldS
      letI hInt : COptionNorm (pargs [Tint]
          [Vint vU.down.down])
          (some (ULift.up vU.down.down)) := ⟨rfl⟩
      rw [hInt.eq]
      cStepsT
      sYields
      sYieldS
      cStepsS
      iintro %vU2
      cStepsS
      iintro Hpt2
      have HNoCas :
          PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
            (fname.funid (fn_name MemHdr.cas.{g+1})) = none := by
        change PartialMap.get?
          (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
          (fname.funid (fn_name MemHdr.cas.{g+1})) = none
        exact Iris.Std.lookup_empty
      cStepsT
      _atomicRewriteT (unfold SModTr.HoareCall; rw [HNoCas])
      cNormT
      cStepsT
      iapply (MemTactics.wsim_mem_cas_int_emp_memA (Γ := Γ)
        («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        (sp := sp_m) (b := blk) (ofs := ofs)
        (cur := vU2.down.down) (old := vU.down.down)
        (new := vU.down.down + 1)) $$ %?_ Hpt2
      · exact ISim.fnsem_ext_weaken EXTT (MI_sandbox_lookup_cas (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) sp_m)
      iintro HptNew
      · letI hCasDown : COptionNorm
            (Any.downcast (T := val.{g+1})
              (((Vint vU2.down.down : val.{g+1})↑) : Any.t.{g+1}))
            (some (Vint vU2.down.down : val.{g+1})) :=
          ⟨Any.upcast_downcast (Vint vU2.down.down : val.{g+1})⟩
        cStepsT
        by_cases Heq : vU2.down.down = vU.down.down
        · rw [Heq]
          ieval (simp) in HptNew
          cForceS (Sum.inr
            (((Vint vU.down.down : val.{g+1})↑) : Any.t.{g+1}) :
            EventUnit.{g+1} ⊕ Any.t.{g+1})
          cForcesS
          isplitl [HptNew]
          · iexact HptNew
          · cStepsS
            letI hRetInt : COptionNorm
                (pargs [Tint] [Vint vU.down.down])
                (some (ULift.up vU.down.down)) := ⟨rfl⟩
            sYields
            rw [hRetInt.eq]
            cStepsT
            sYield
            simp only [ITree.on_left]
            cStepsT
            sYieldS
            iapply wsim_unfold
            iintro WINV
            cStep
            isplitl [WINV]
            · iapply own_bupd_intro
              iexact WINV
            · isplit
              · ipure_intro
                simp [Heq]
              · iunfold ist_with_eq
                isplit
                · ipure_intro
                  rfl
                · iassumption
        · ieval (simp [Heq]) in HptNew
          cForceS (Sum.inl PUnit.unit :
            EventUnit.{g+1} ⊕ Any.t.{g+1})
          cForcesS
          isplitl [HptNew]
          · iexact HptNew
          · cStepsS
            aAddY
            letI hInt2 : COptionNorm
                (pargs [Tint] [Vint vU2.down.down])
                (some (ULift.up vU2.down.down)) := ⟨rfl⟩
            sYields
            rw [hInt2.eq]
            simp [Heq]
            simp only [ITree.on_left]
            cStepsT
            sYield
            have CIHloop := CIH blk ofs
            cByCoind CIHloop

end IncrIA

end

end CRIS
