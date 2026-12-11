/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Cancellation.Cancel
public import CRIS.Examples.Concurrent.Spinlock.LockIA
public import CRIS.Examples.Concurrent.Spinlock.MainIA
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemI
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemIAproof
public import CRIS.Library.Scheduler.SchI
public import CRIS.Library.Scheduler.SchIAproof
public import CRIS.Simulations.CtxRefine.CtxRefineFacts
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Linked concurrent spinlock example

Partial Lean port of `concurrent/spinlock/MainAll.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false

noncomputable section

namespace MainAll

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [schGS Γ «Σ» α]
variable [SPropiProp.synG Γ α] [SPropBi.synG τ α] [STτ.t.{g+1} τ]
variable [memGS Γ.toGRA] [spinlockG Γ.toGRA] [spinlockmainG Γ.toGRA]

@[rocq_alias MainAll.sp_user]
def sp_user : specmap.{g+1} «Σ» :=
  CRIS.SpinLockMainA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) (⊤ : CoPset)

@[rocq_alias MainAll.smod_src]
def smod_src : SMod.t.{g+1} «Σ» :=
  CRIS.SpinLockMainA.smod (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) nroot ☆
    SchA.smod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ)) (⊤ : CoPset)

@[rocq_alias MainAll.mod_top]
def mod_top : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) ∅
    (SMod.cancel (smod_src (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ)))

@[rocq_alias MainAll.mod_tgt]
def mod_tgt (genv : GEnv.t.{g+1}) : Mod.t.{g+1} «Σ» :=
  CRIS.SpinLockMainI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) ★
    (CRIS.SpinLockI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) ★
      (MemI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) genv ★
        SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))

@[rocq_alias MainAll.sp]
def sp : specmap.{g+1} «Σ» :=
  SMod.sp_from (smod_src (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ))

@[rocq_alias MainAll.mod_src]
def mod_src : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β)
    (sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    (smod_src (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))

@[rocq_alias MainAll.init_cond]
def init_cond (genv : GEnv.t.{g+1}) : iProp «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact iprop(CRIS.MemA.init_cond («Σ» := «Σ») genv ∗
    SchA.init_cond (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))

omit α β τ [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
  [schGS Γ «Σ» α] [SPropiProp.synG Γ α] [SPropBi.synG τ α] [STτ.t.{g+1} τ]
  [memGS Γ.toGRA] [spinlockG Γ.toGRA] [spinlockmainG Γ.toGRA] in
private theorem msk_scp_true_img_call (scopes : List String) :
    img_msk (msk_scp scopes (msk_true («Σ» := «Σ»))) ∧
      call_msk (msk_scp scopes (msk_true («Σ» := «Σ»))) := by
  constructor
  · unfold img_msk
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
  · unfold call_msk
    intro fn x y
    constructor <;> simp [msk_scp, msk_true, subevent_call_cris_eq]

private theorem SpinLockMainA_smod_cancellable :
    SMod.cancellable (CRIS.SpinLockMainA.smod (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) nroot) := by
  intro fn v hv
  change PartialMap.get? (CRIS.SpinLockMainA.fnsems (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) nroot) fn = some v at hv
  unfold CRIS.SpinLockMainA.fnsems at hv
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hv
  rcases hv with ⟨_, hv⟩ | ⟨_, hv⟩
  · subst v
    exact msk_scp_true_img_call (scopes := CRIS.SpinLockMainA.scopes)
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hv
  rcases hv with ⟨_, hv⟩ | ⟨_, hv⟩
  · subst v
    exact msk_scp_true_img_call (scopes := CRIS.SpinLockMainA.scopes)
  change PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fn = some v at hv
  rw [Iris.Std.lookup_empty] at hv
  cases hv

private theorem SchA_smod_cancellable :
    SMod.cancellable (SchA.smod (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ)
      (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
      (⊤ : CoPset)) := by
  intro fn v hv
  unfold SchA.smod SchA.fnsems at hv
  rw [Iris.Std.lookup_insert_Some] at hv
  rcases hv with ⟨_, hv⟩ | ⟨_, hv⟩
  · subst v
    exact msk_scp_true_img_call (scopes := SchA.scopes)
  rw [Iris.Std.lookup_insert_Some] at hv
  rcases hv with ⟨_, hv⟩ | ⟨_, hv⟩
  · subst v
    exact msk_scp_true_img_call (scopes := SchA.scopes)
  rw [Iris.Std.lookup_insert_Some] at hv
  rcases hv with ⟨_, hv⟩ | ⟨_, hv⟩
  · subst v
    exact msk_scp_true_img_call (scopes := SchA.scopes)
  rw [Iris.Std.lookup_singleton_Some] at hv
  rcases hv with ⟨_, hv⟩
  subst v
  exact msk_scp_true_img_call (scopes := SchA.scopes)

private abbrev spinLockMainAEntryFnsem (N : Namespace) : fnsem_type.{g+1} «Σ» :=
  (msk_scp CRIS.SpinLockMainA.scopes msk_true,
    (fsp_some (fspec_to_rel (CRIS.SpinLockMainA.main_spec (Γ := Γ)
      («Σ» := «Σ») (α := α) (β := β) (τ := τ) N)),
     CRIS.SpinLockMainA.main («Σ» := «Σ»)))

private abbrev spinLockMainAIncrFnsem (E : CoPset) : fnsem_type.{g+1} «Σ» :=
  (msk_scp CRIS.SpinLockMainA.scopes msk_true,
    (fsp_some (fspec_to_rel (CRIS.SpinLockMainA.incr_spec (Γ := Γ)
      («Σ» := «Σ») (α := α) (β := β) (τ := τ) E)),
     cfunN (E := crisE.{g+1} «Σ») (fntyp SAny.t.{g} SAny.t.{g})
       (CRIS.SpinLockMainA.incr_sfun («Σ» := «Σ»))))

private abbrev schAInnerSpawnFnsem :
    fnsem_type.{g+1} «Σ» :=
  (msk_scp SchA.scopes msk_true,
    (fsp_some (fspec_to_rel (SchA.inner_spawn_spec (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ)
      (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))),
     cfunN (E := crisE.{g+1} «Σ») (fn_type SchHdr._spawn.{g})
       (SchA.inner_spawn («Σ» := «Σ»))))

private abbrev schASpawnFnsem :
    fnsem_type.{g+1} «Σ» :=
  (msk_scp SchA.scopes msk_true,
    (fsp_some (fspec_to_rel (SchA.spawn_spec (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ)
      (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))),
     cfunN (E := crisE.{g+1} «Σ») (fn_type SchHdr.spawn.{g})
       (SchA.spawn («Σ» := «Σ»))))

private abbrev schAYieldFnsem :
    fnsem_type.{g+1} «Σ» :=
  (msk_scp SchA.scopes msk_true,
    (fsp_some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) (⊤ : CoPset))),
     cfunN (E := crisE.{g+1} «Σ») (fn_type SchHdr.yield.{g})
       (SchA.yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))

private abbrev schAJoinFnsem :
    fnsem_type.{g+1} «Σ» :=
  (msk_scp SchA.scopes msk_true,
    (fsp_some (fspec_to_rel (SchA.join_spec (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) (⊤ : CoPset))),
     cfunN (E := crisE.{g+1} «Σ») (fn_type SchHdr.join.{g})
       (SchA.join («Σ» := «Σ»))))

private theorem spinLockMainA_raw_lookup_entry :
    PartialMap.get?
        (CRIS.SpinLockMainA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) nroot)
        fname.entry =
      some (some (spinLockMainAEntryFnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) nroot)) := by
  unfold CRIS.SpinLockMainA.fnsems spinLockMainAEntryFnsem
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

private theorem spinLockMainA_raw_lookup_incr :
    PartialMap.get?
        (CRIS.SpinLockMainA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) nroot)
        (fname.funid (fn_name SpinLockMainHdr.incr.{g+1})) =
      some (some (spinLockMainAIncrFnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) (↑nroot : CoPset))) := by
  unfold CRIS.SpinLockMainA.fnsems spinLockMainAIncrFnsem
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

private theorem spinLockMainA_raw_lookup_none (fn : fname)
    (Hmain : fname.entry ≠ fn)
    (Hincr : fname.funid (fn_name SpinLockMainHdr.incr.{g+1}) ≠ fn) :
    PartialMap.get?
        (CRIS.SpinLockMainA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) nroot)
        fn = none := by
  unfold CRIS.SpinLockMainA.fnsems
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hmain]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hincr]
  change PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fn = none
  rw [Iris.Std.lookup_empty]

private theorem schA_raw_lookup_none (fn : fname)
    (Hjoin : fname.funid (fn_name SchHdr.join.{g}) ≠ fn)
    (Hyield : fname.funid (fn_name SchHdr.yield.{g}) ≠ fn)
    (Hspawn : fname.funid (fn_name SchHdr.spawn.{g}) ≠ fn)
    (Hinner : fname.funid (fn_name SchHdr._spawn.{g}) ≠ fn) :
    PartialMap.get?
        (SchA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ)
          (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
          (⊤ : CoPset))
        fn = none := by
  unfold SchA.fnsems
  rw [Iris.Std.lookup_insert_ne Hjoin]
  rw [Iris.Std.lookup_insert_ne Hyield]
  rw [Iris.Std.lookup_insert_ne Hspawn]
  rw [Iris.Std.lookup_singleton_ne Hinner]

private theorem schA_raw_lookup_inner_spawn :
    PartialMap.get?
        (SchA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ)
          (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
          (⊤ : CoPset))
        (fname.funid (fn_name SchHdr._spawn.{g})) =
      some (some (schAInnerSpawnFnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))) := by
  unfold SchA.fnsems schAInnerSpawnFnsem SchHdr._spawn SchHdr.spawn SchHdr.yield
    SchHdr.join fnsig fn_name
  rw [Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.lookup_singleton]

private theorem schA_raw_lookup_spawn :
    PartialMap.get?
        (SchA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ)
          (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
          (⊤ : CoPset))
        (fname.funid (fn_name SchHdr.spawn.{g})) =
      some (some (schASpawnFnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))) := by
  unfold SchA.fnsems schASpawnFnsem SchHdr._spawn SchHdr.spawn SchHdr.yield
    SchHdr.join fnsig fn_name
  rw [Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.lookup_insert]

private theorem schA_raw_lookup_yield :
    PartialMap.get?
        (SchA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ)
          (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
          (⊤ : CoPset))
        (fname.funid (fn_name SchHdr.yield.{g})) =
      some (some (schAYieldFnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))) := by
  unfold SchA.fnsems schAYieldFnsem SchHdr._spawn SchHdr.spawn SchHdr.yield
    SchHdr.join fnsig fn_name
  rw [Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.lookup_insert]

private theorem schA_raw_lookup_join :
    PartialMap.get?
        (SchA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ)
          (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
          (⊤ : CoPset))
        (fname.funid (fn_name SchHdr.join.{g})) =
      some (some (schAJoinFnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))) := by
  unfold SchA.fnsems schAJoinFnsem SchHdr._spawn SchHdr.spawn SchHdr.yield
    SchHdr.join fnsig fn_name
  rw [Iris.Std.lookup_insert]

private theorem smod_src_fnsems_lookup_entry :
    PartialMap.get?
        (SMod.fnsems (smod_src (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        fname.entry =
      some (some (spinLockMainAEntryFnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) nroot)) := by
  unfold smod_src SMod.add
  change PartialMap.get?
      (union_with_uwnd
        (CRIS.SpinLockMainA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) nroot)
        (SchA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
          (⊤ : CoPset)))
      fname.entry = _
  rw [lookup_union_with_uwnd]
  rw [spinLockMainA_raw_lookup_entry]
  rw [schA_raw_lookup_none fname.entry (by decide) (by decide) (by decide) (by decide)]

private theorem smod_src_fnsems_lookup_incr :
    PartialMap.get?
        (SMod.fnsems (smod_src (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name SpinLockMainHdr.incr.{g+1})) =
      some (some (spinLockMainAIncrFnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) (↑nroot : CoPset))) := by
  unfold smod_src SMod.add
  change PartialMap.get?
      (union_with_uwnd
        (CRIS.SpinLockMainA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) nroot)
        (SchA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
          (⊤ : CoPset)))
      (fname.funid (fn_name SpinLockMainHdr.incr.{g+1})) = _
  rw [lookup_union_with_uwnd]
  rw [spinLockMainA_raw_lookup_incr]
  rw [schA_raw_lookup_none (fname.funid (fn_name SpinLockMainHdr.incr.{g+1}))
    (by decide) (by decide) (by decide) (by decide)]

private theorem smod_src_fnsems_lookup_sch_inner_spawn :
    PartialMap.get?
        (SMod.fnsems (smod_src (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name SchHdr._spawn.{g})) =
      some (some (schAInnerSpawnFnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))) := by
  unfold smod_src SMod.add
  change PartialMap.get?
      (union_with_uwnd
        (CRIS.SpinLockMainA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) nroot)
        (SchA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
          (⊤ : CoPset)))
      (fname.funid (fn_name SchHdr._spawn.{g})) = _
  rw [lookup_union_with_uwnd]
  rw [spinLockMainA_raw_lookup_none (fname.funid (fn_name SchHdr._spawn.{g}))
    (by decide) (by decide)]
  rw [schA_raw_lookup_inner_spawn]

private theorem smod_src_fnsems_lookup_sch_spawn :
    PartialMap.get?
        (SMod.fnsems (smod_src (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name SchHdr.spawn.{g})) =
      some (some (schASpawnFnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))) := by
  unfold smod_src SMod.add
  change PartialMap.get?
      (union_with_uwnd
        (CRIS.SpinLockMainA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) nroot)
        (SchA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
          (⊤ : CoPset)))
      (fname.funid (fn_name SchHdr.spawn.{g})) = _
  rw [lookup_union_with_uwnd]
  rw [spinLockMainA_raw_lookup_none (fname.funid (fn_name SchHdr.spawn.{g}))
    (by decide) (by decide)]
  rw [schA_raw_lookup_spawn]

private theorem smod_src_fnsems_lookup_sch_yield :
    PartialMap.get?
        (SMod.fnsems (smod_src (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name SchHdr.yield.{g})) =
      some (some (schAYieldFnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))) := by
  unfold smod_src SMod.add
  change PartialMap.get?
      (union_with_uwnd
        (CRIS.SpinLockMainA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) nroot)
        (SchA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
          (⊤ : CoPset)))
      (fname.funid (fn_name SchHdr.yield.{g})) = _
  rw [lookup_union_with_uwnd]
  rw [spinLockMainA_raw_lookup_none (fname.funid (fn_name SchHdr.yield.{g}))
    (by decide) (by decide)]
  rw [schA_raw_lookup_yield]

private theorem smod_src_fnsems_lookup_sch_join :
    PartialMap.get?
        (SMod.fnsems (smod_src (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name SchHdr.join.{g})) =
      some (some (schAJoinFnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))) := by
  unfold smod_src SMod.add
  change PartialMap.get?
      (union_with_uwnd
        (CRIS.SpinLockMainA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) nroot)
        (SchA.fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
          (⊤ : CoPset)))
      (fname.funid (fn_name SchHdr.join.{g})) = _
  rw [lookup_union_with_uwnd]
  rw [spinLockMainA_raw_lookup_none (fname.funid (fn_name SchHdr.join.{g}))
    (by decide) (by decide)]
  rw [schA_raw_lookup_join]

private theorem smod_src_cancellable :
    SMod.cancellable (smod_src (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ)) := by
  unfold smod_src
  apply SMod.cancellable_add
  · exact SpinLockMainA_smod_cancellable
  · exact SchA_smod_cancellable

private theorem smod_src_entry_sp :
    PartialMap.get?
        (SMod.sp_from (smod_src (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ))).1 fname.entry =
      fsp_some (fspec_to_rel (CRIS.SpinLockMainA.main_spec (Γ := Γ)
        («Σ» := «Σ») (α := α) (β := β) (τ := τ) nroot)) := by
  change PartialMap.get? (SMod.sp_core_from (smod_src (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ))) fname.entry =
    some (fspec_to_rel (CRIS.SpinLockMainA.main_spec (Γ := Γ)
      («Σ» := «Σ») (α := α) (β := β) (τ := τ) nroot))
  unfold SMod.sp_core_from
  rw [lookup_omap_id]
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  rw [show
    (omap_id (SMod.fnsems (smod_src (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))))[fname.entry]? =
      some (spinLockMainAEntryFnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) nroot) by
    change PartialMap.get? (omap_id (SMod.fnsems (smod_src (Γ := Γ)
      («Σ» := «Σ») (α := α) (β := β) (τ := τ)))) fname.entry = _
    rw [lookup_omap_id]
    rw [smod_src_fnsems_lookup_entry (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ)]
    rfl]
  unfold spinLockMainAEntryFnsem fsp_some
  rfl

private theorem cancel_main_entry :
    ∃ P Q,
      fspec_flat
          (PartialMap.get? (SMod.sp_from (smod_src (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ))).1 fname.entry)
          P Q ∧
        (iprop(SchA.TidFrag (Γ := Γ) («Σ» := «Σ») (α := α) 0 0 ∗
            (TID 0) ∗ (YIELD 0) ∗
            (winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              ((⊤ : CoPset), (⊤ : CoPset)))) ⊢
          iprop(P
            (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ()))
            (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ())))) ∧
        ∀ varg arg, Q varg arg ⊢ iprop(⌜varg = arg⌝) := by
  rw [smod_src_entry_sp]
  let x : ((Nat × Nat) × PUnit) := ((0, 0), PUnit.unit)
  refine ⟨(CRIS.SpinLockMainA.main_spec (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) nroot).precond x,
    (CRIS.SpinLockMainA.main_spec (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) nroot).postcond x, ?_, ?_, ?_⟩
  · unfold fspec_flat fsp_some or_else
    exact fspec_to_rel_satisfy
      (CRIS.SpinLockMainA.main_spec (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) nroot) x
  · dsimp [x, CRIS.SpinLockMainA.main_spec, SchA.fspec_sch, fspec_winv,
      fspec_mk, fspec_trivial]
    iintro H
    icases H with ⟨HTidFrag, HTID, HYIELD, Hwinv⟩
    isplitl [Hwinv]
    · rw [nclose_root]
      iexact Hwinv
    · iunfold SchA.Tid
      isplitl [HTidFrag HTID HYIELD]
      · isplitl [HTidFrag]
        · iexact HTidFrag
        · isplitl [HTID]
          · iexact HTID
          · iexact HYIELD
      · ipure_intro
        rfl
  · intro varg arg
    change (iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        ((↑nroot : CoPset), (↑nroot : CoPset)) ∗
        (SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) 0 0 ∗ ⌜varg = arg⌝)) : iProp «Σ») ⊢
      iprop(⌜varg = arg⌝)
    iintro H
    icases H with ⟨_Hwinv, _HTid, %Heq⟩
    ipure_intro
    exact Heq

@[rocq_alias MainAll.SchInSp]
theorem SchInSp :
    SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
      (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
      (⊤ : CoPset) ⊆
    sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) := by
  constructor
  · intro k v hk
    unfold SchA.sp at hk
    rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hk
    rcases hk with ⟨_, hv⟩ | ⟨_, hk⟩
    · subst k
      subst v
      change PartialMap.get? (SMod.sp_core_from
        (smod_src (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
          (fname.funid (fn_name SchHdr._spawn.{g})) =
        some (fspec_to_rel (SchA.inner_spawn_spec (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ)
          (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))))
      rw [lookup_sp_from
        (smod_src (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
        (fn_name SchHdr._spawn.{g})
        (some (some (schAInnerSpawnFnsem (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ))))]
      · rfl
      · exact smod_src_fnsems_lookup_sch_inner_spawn (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ)
    rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hk
    rcases hk with ⟨_, hv⟩ | ⟨_, hk⟩
    · subst k
      subst v
      change PartialMap.get? (SMod.sp_core_from
        (smod_src (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
          (fname.funid (fn_name SchHdr.spawn.{g})) =
        some (fspec_to_rel (SchA.spawn_spec (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ)
          (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))))
      rw [lookup_sp_from
        (smod_src (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
        (fn_name SchHdr.spawn.{g})
        (some (some (schASpawnFnsem (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ))))]
      · rfl
      · exact smod_src_fnsems_lookup_sch_spawn (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ)
    rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hk
    rcases hk with ⟨_, hv⟩ | ⟨_, hk⟩
    · subst k
      subst v
      change PartialMap.get? (SMod.sp_core_from
        (smod_src (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
          (fname.funid (fn_name SchHdr.yield.{g})) =
        some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) (⊤ : CoPset)))
      rw [lookup_sp_from
        (smod_src (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
        (fn_name SchHdr.yield.{g})
        (some (some (schAYieldFnsem (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ))))]
      · rfl
      · exact smod_src_fnsems_lookup_sch_yield (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ)
    rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hk
    rcases hk with ⟨_, hv⟩ | ⟨_, hk⟩
    · subst k
      subst v
      change PartialMap.get? (SMod.sp_core_from
        (smod_src (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
          (fname.funid (fn_name SchHdr.join.{g})) =
        some (fspec_to_rel (SchA.join_spec (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) (⊤ : CoPset)))
      rw [lookup_sp_from
        (smod_src (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
        (fn_name SchHdr.join.{g})
        (some (some (schAJoinFnsem (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ))))]
      · rfl
      · exact smod_src_fnsems_lookup_sch_join (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ)
    change PartialMap.get? (∅ : GMap fname (fspec_rel.{g+1} «Σ»)) k = some v at hk
    rw [Iris.Std.lookup_empty] at hk
    cases hk
  · intro h
    trivial

@[rocq_alias MainAll.MainInSp]
theorem MainInSp :
    CRIS.SpinLockMainA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) (⊤ : CoPset) ⊆
    sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) := by
  exact specmap_subseteq_reflexive «Σ»
    (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))

@[rocq_alias MainAll.UserInSp]
theorem UserInSp :
    sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) ⊆
    sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) := by
  constructor
  · intro k v hk
    unfold sp_user CRIS.SpinLockMainA.sp at hk
    rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hk
    rcases hk with ⟨_, hv⟩ | ⟨_, hk⟩
    · subst k
      subst v
      change PartialMap.get? (SMod.sp_core_from
        (smod_src (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
          (fname.funid (fn_name SpinLockMainHdr.incr.{g+1})) =
        some (fspec_to_rel (CRIS.SpinLockMainA.incr_spec (Γ := Γ)
          («Σ» := «Σ») (α := α) (β := β) (τ := τ) (⊤ : CoPset)))
      unfold SMod.sp_core_from
      rw [lookup_omap_id]
      simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
      rw [show
        (omap_id (SMod.fnsems (smod_src (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ))))[fname.funid (fn_name SpinLockMainHdr.incr.{g+1})]? =
          some (spinLockMainAIncrFnsem (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (↑nroot : CoPset)) by
        change PartialMap.get? (omap_id (SMod.fnsems (smod_src (Γ := Γ)
          («Σ» := «Σ») (α := α) (β := β) (τ := τ))))
          (fname.funid (fn_name SpinLockMainHdr.incr.{g+1})) = _
        rw [lookup_omap_id]
        rw [smod_src_fnsems_lookup_incr (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ)]
        rfl]
      unfold spinLockMainAIncrFnsem fsp_some
      rw [nclose_root]
      rfl
    simp [PartialMap.ofList] at hk
    exact False.elim (Iris.Std.lookup_empty_Some (M := GMap fname) (K := fname)
      (i := k) (x := v) hk)
  · intro h
    unfold sp_user CRIS.SpinLockMainA.sp at h
    cases h


@[rocq_alias MainAll.cancel_src]
theorem cancel_src :
    iprop(SchA.TidFrag (Γ := Γ) («Σ» := «Σ») (α := α) 0 0 ∗
      Cancel.init_res (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ⊢
      refines (Γ := Γ) (α := α) (β := β)
        (mod_src (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
        (mod_top (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) := by
  iintro ⟨HTidFrag, Hinit⟩
  iapply (refines_trans
    (mod_src (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
      (SMod.sp_from (smod_src (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ)))
      (smod_src (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
    (mod_top (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
  isplitl []
  · iapply ctxr_refines
    unfold mod_src sp
    iapply Cancel.prepare
    · intro _fn _arg _msk _p _hlookup _fc hdiff
      exact False.elim (hdiff rfl)
    · rfl
    · intro hsp
      cases hsp
  · obtain ⟨P, Q, Hentry, HPRE, Hpost⟩ :=
      cancel_main_entry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    iunfold Cancel.init_res in Hinit
    icases Hinit with ⟨HTID, HYIELD, HWINV, HTIDAUTH, HYIELDAUTH⟩
    unfold mod_top
    iapply (Cancel.cancel (τ := τ)
      (M := smod_src (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
      (P := P) (Q := Q) (CANCELLABLE := smod_src_cancellable)
      (ENTRY := Hentry) (POST := Hpost))
    isplitl [HTidFrag HTID HYIELD HWINV]
    · iapply HPRE
      iframe
    · isplitl [HTIDAUTH]
      · iexact HTIDAUTH
      · iexact HYIELDAUTH

set_option maxHeartbeats 2000000 in
@[rocq_alias MainAll.src_tgt]
theorem src_tgt (genv : GEnv.t.{g+1}) :
    init_cond (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) genv ⊢
      refines (Γ := Γ) (α := α) (β := β)
        (mod_tgt (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) genv)
        (mod_src (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) := by
  unfold init_cond
  iintro ⟨HMEM_INIT, HSCH_INIT⟩
  iapply ctxr_refines
  unfold mod_src smod_src mod_tgt
  rw [SMod.to_mod_add]
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  jIntros (ctx_refines_BiProset (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
    ⟨MAIN, ⟨LOCK, ⟨MEM, SCH⟩⟩⟩
  jPoseProof (SchIA.ctxr (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ)
    (sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    (SchInSp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    (UserInSp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) rfl)
    $$ HSCH_INIT with SCH as SCH
  jPoseProof (MemIA.ctxr (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) (genv := genv)
    (sp := sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
    $$ HMEM_INIT with MEM as MEM
  have HLock :
      ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
        (CRIS.SpinLockI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) ★
          CRIS.MemA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) (sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ)))
        (LockA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            (↑nroot : CoPset)
            (sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
          CRIS.MemA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) (sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ))) := by
    exact LockIA.ctxr (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) (↑nroot : CoPset)
      (by rw [nclose_root]; intro _ _; exact CoPset.mem_full)
      (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
      (sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
      (by simpa [nclose_root] using!
        (SchInSp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
  jPoseProof HLock with [LOCK MEM] as ⟨LOCK, MEM⟩
  jFrame LOCK MEM
  have HMain :
      ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
        (CRIS.SpinLockMainI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) ★
          (LockA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
              (↑nroot : CoPset)
              (sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
            CRIS.MemA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) (sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ))))
        (CRIS.SpinLockMainA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) nroot
            (sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
          (LockA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
              (↑nroot : CoPset)
              (sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
            CRIS.MemA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) (sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ)))) := by
    exact MainIA.ctxr (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) nroot
      (sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
      (sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
      (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
      (sp_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
      (by simpa [nclose_root] using!
        (SchInSp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
      (by simpa [nclose_root] using!
        (SchInSp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
      (by simpa [nclose_root] using!
        (MainInSp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
  jPoseProof HMain with [MAIN LOCK MEM] as ⟨MAIN, ⟨LOCK, MEM⟩⟩
  jFrame MAIN LOCK MEM
  jPoseProof (elim_module (Γ := Γ) (α := α) (β := β) (τ := τ)
    (CRIS.MemA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) (sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))))
    with MEM as -
  jPoseProof (elim_module (Γ := Γ) (α := α) (β := β) (τ := τ)
    (LockA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
      (↑nroot : CoPset)
      (sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))))
    with LOCK as -
  jFrame

@[rocq_alias MainAll.cancel_tgt]
theorem cancel_tgt (genv : GEnv.t.{g+1}) :
    iprop(init_cond (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) genv ∗
      SchA.TidFrag (Γ := Γ) («Σ» := «Σ») (α := α) 0 0 ∗
      Cancel.init_res (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ⊢
      refines (Γ := Γ) (α := α) (β := β)
        (mod_tgt (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) genv)
        (mod_top (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) := by
  iintro ⟨H1, H2, H3⟩
  iapply (refines_trans
    (mod_tgt (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) genv)
    (mod_src (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    (mod_top (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
  isplitl [H1]
  · iapply src_tgt
    iexact H1
  · iapply cancel_src
    iframe

private theorem spinLockMainI_t_wf :
    Mod.wf (CRIS.SpinLockMainI.t (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) : Mod.t.{g+1} «Σ») := by
  constructor
  · intro k v hv
    simp [CRIS.SpinLockMainI.t, CRIS.SpinLockMainI.smod,
      CRIS.SpinLockMainI.fnsems, SMod.to_mod, Mod.fnsems, SMod.fnsems,
      cStart_lookup_extTreeMap_map] at hv
    rcases hv with ⟨a, hget, hv⟩
    subst v
    cases a with
    | none =>
        exfalso
        simp [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some,
          Iris.Std.lookup_singleton_Some, PartialMap.ofList] at hget
        rcases hget with ⟨_, _, hnil⟩
        exact (Iris.Std.lookup_empty_Some (M := GMap fname) (K := fname)
          (i := k) (x := none)) hnil
    | some _ => rfl
  · simp [CRIS.SpinLockMainI.t, CRIS.SpinLockMainI.smod,
      CRIS.SpinLockMainI.scopes, SMod.to_mod, Mod.scopes, SMod.scopes]

private theorem spinLockI_t_wf :
    Mod.wf (CRIS.SpinLockI.t (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) : Mod.t.{g+1} «Σ») := by
  constructor
  · intro k v hv
    simp [CRIS.SpinLockI.t, CRIS.SpinLockI.smod, CRIS.SpinLockI.fnsems,
      SMod.to_mod, Mod.fnsems, SMod.fnsems, cStart_lookup_extTreeMap_map] at hv
    rcases hv with ⟨a, hget, hv⟩
    subst v
    cases a with
    | none =>
        exfalso
        simp [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some,
          Iris.Std.lookup_singleton_Some, PartialMap.ofList] at hget
        rcases hget with ⟨_, _, _, hnil⟩
        exact (Iris.Std.lookup_empty_Some (M := GMap fname) (K := fname)
          (i := k) (x := none)) hnil
    | some _ => rfl
  · simp [CRIS.SpinLockI.t, CRIS.SpinLockI.smod, CRIS.SpinLockI.scopes,
      SMod.to_mod, Mod.scopes, SMod.scopes]

private theorem memI_t_wf (genv : GEnv.t.{g+1}) :
    Mod.wf (MemI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) genv : Mod.t.{g+1} «Σ») := by
  constructor
  · intro k v hv
    simp [MemI.t, MemI.smod, MemI.fnsems, SMod.to_mod, Mod.fnsems,
      SMod.fnsems, cStart_lookup_extTreeMap_map] at hv
    rcases hv with ⟨a, hget, hv⟩
    subst v
    cases a with
    | none =>
        exfalso
        simp [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some,
          Iris.Std.lookup_singleton_Some, PartialMap.ofList] at hget
        rcases hget with ⟨_, _, _, _, _, _, hnil⟩
        exact (Iris.Std.lookup_empty_Some (M := GMap fname) (K := fname)
          (i := k) (x := none)) hnil
    | some _ => rfl
  · simp [MemI.t, MemI.smod, MemI.scopes, SMod.to_mod, Mod.scopes,
      SMod.scopes]

private theorem schI_t_wf :
    Mod.wf (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) : Mod.t.{g+1} «Σ») := by
  constructor
  · intro k v hv
    simp [SchI.t, SchI.smod, SchI.fnsems, SMod.to_mod, Mod.fnsems,
      SMod.fnsems, cStart_lookup_extTreeMap_map] at hv
    rcases hv with ⟨a, hget, hv⟩
    subst v
    cases a <;>
      simp_all [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some,
        Iris.Std.lookup_singleton_Some, PartialMap.ofList, Iris.Std.lookup_empty,
        Iris.Std.GMap.lookup_gmap_empty]
  · simp [SchI.t, SchI.smod, SchI.scopes, SMod.to_mod, Mod.scopes,
      SMod.scopes]

@[simp]
private theorem isSome_get?_std_empty
    {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] {V : Type v}
    (k : K) :
    (PartialMap.get? (M := GMap K) (Std.empty : GMap K V) k).isSome = false := by
  simp [Iris.Std.get?, Iris.Std.empty]

@[simp]
private theorem fname_funid_eq_iff (s t : String) :
    fname.funid s = fname.funid t ↔ s = t := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    cases h
    rfl

@[rocq_alias MainAll.tgt_wf]
theorem tgt_wf (genv : GEnv.t.{g+1}) :
    Mod.wf (mod_tgt (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) genv) := by
  unfold mod_tgt
  apply Mod.add_wf
  · exact spinLockMainI_t_wf (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ)
  · apply Mod.add_wf
    · exact spinLockI_t_wf (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ)
    · apply Mod.add_wf
      · exact memI_t_wf (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) genv
      · exact schI_t_wf (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      · simp [MemI.t, MemI.smod, MemI.fnsems, SchI.t, SchI.smod,
          SchI.fnsems, SMod.to_mod, Mod.fnsems, SMod.fnsems]
        intro k h
        simp [cStart_lookup_extTreeMap_map, Iris.Std.lookup_insert_is_Some,
          PartialMap.singleton, PartialMap.ofList, MemHdr.alloc, MemHdr.free,
          MemHdr.load, MemHdr.store, MemHdr.cmp, MemHdr.cas, SchHdr.join,
          SchHdr.yield, SchHdr.spawn, SchHdr._spawn, fnsig, fn_name] at h
        rcases h with ⟨hm, hs⟩
        repeat' (rcases hm with hm | ⟨_, hm⟩)
        repeat' (rcases hs with hs | ⟨_, hs⟩)
        all_goals simp_all
      · simp [MemI.t, MemI.smod, MemI.scopes, SchI.t, SchI.smod,
          SchI.scopes, SMod.to_mod, Mod.scopes, SMod.scopes, SCH]
    · simp [CRIS.SpinLockI.t, CRIS.SpinLockI.smod, CRIS.SpinLockI.fnsems,
        MemI.t, MemI.smod, MemI.fnsems, SchI.t, SchI.smod, SchI.fnsems,
        SMod.to_mod, Mod.fnsems, SMod.fnsems, Mod.add]
      intro k h
      simp [lookup_union_with_uwnd, cStart_lookup_extTreeMap_map,
        Iris.Std.lookup_insert_is_Some, PartialMap.singleton, PartialMap.ofList,
        SpinLockHdr.newlock, SpinLockHdr.acquire, SpinLockHdr.release,
        MemHdr.alloc, MemHdr.free, MemHdr.load, MemHdr.store, MemHdr.cmp,
        MemHdr.cas, SchHdr.join, SchHdr.yield, SchHdr.spawn, SchHdr._spawn,
        fnsig, fn_name] at h
      rcases h with ⟨hsl, hright⟩
      repeat' (rcases hsl with hsl | ⟨_, hsl⟩)
      repeat' (rcases hright with hright | ⟨_, hright⟩)
      all_goals simp_all
    · simp [CRIS.SpinLockI.t, CRIS.SpinLockI.smod, CRIS.SpinLockI.scopes,
        MemI.t, MemI.smod, MemI.scopes, SchI.t, SchI.smod, SchI.scopes,
        SMod.to_mod, Mod.scopes, SMod.scopes, Mod.add, SCH]
      apply (List.Perm.nodup_iff
        (merge_sort_Permutation Iris.Std.String.le _)).mpr
      decide
  · simp [CRIS.SpinLockMainI.t, CRIS.SpinLockMainI.smod,
      CRIS.SpinLockMainI.fnsems, CRIS.SpinLockI.t, CRIS.SpinLockI.smod,
      CRIS.SpinLockI.fnsems, MemI.t, MemI.smod, MemI.fnsems, SchI.t,
      SchI.smod, SchI.fnsems, SMod.to_mod, Mod.fnsems, SMod.fnsems, Mod.add]
    intro k h
    simp [lookup_union_with_uwnd, cStart_lookup_extTreeMap_map,
      Iris.Std.lookup_insert_is_Some, PartialMap.singleton, PartialMap.ofList,
      SpinLockMainHdr.incr, SpinLockHdr.newlock, SpinLockHdr.acquire,
      SpinLockHdr.release, MemHdr.alloc, MemHdr.free, MemHdr.load, MemHdr.store,
      MemHdr.cmp, MemHdr.cas, SchHdr.join, SchHdr.yield, SchHdr.spawn,
      SchHdr._spawn, fnsig, fn_name] at h
    rcases h with ⟨hmain, hright⟩
    repeat' (rcases hmain with hmain | ⟨_, hmain⟩)
    repeat' (rcases hright with hright | ⟨_, hright⟩)
    all_goals simp_all
  · simp [CRIS.SpinLockMainI.t, CRIS.SpinLockMainI.smod,
      CRIS.SpinLockMainI.scopes, CRIS.SpinLockI.t, CRIS.SpinLockI.smod,
      CRIS.SpinLockI.scopes, MemI.t, MemI.smod, MemI.scopes, SchI.t,
      SchI.smod, SchI.scopes, SMod.to_mod, Mod.scopes, SMod.scopes, Mod.add,
      SCH]
    apply (List.Perm.nodup_iff
      (merge_sort_Permutation Iris.Std.String.le _)).mpr
    apply (List.Perm.nodup_iff
      (merge_sort_Permutation Iris.Std.String.le _)).mpr
    decide

@[rocq_alias MainAll.genv]
def genv : GEnv.t.{g+1} := GEnv.unit

@[reducible]
noncomputable def behavioralΓGRA : GRA.{g+2} :=
  GRAs.app
    (GRAs.app
      (GRAs.app
        (GRAs.app
          (GRAs.app (invΓ.{g+2}).toGRA (concΓ.{g+2}).toGRA)
          (memΓ.{g+1}).toGRA)
        (newschΓ.{g}).toGRA)
      (spinlockΓ.{g+1}).toGRA)
    (spinlockmainΓ.{g+1}).toGRA

@[reducible, rocq_alias «MainAll.Γ»]
noncomputable def behavioralΓ : HRA.{g+2} where
  len := (behavioralΓGRA.{g}).len
  lookup := (behavioralΓGRA.{g}).lookup

noncomputable instance behavioralΓ_spinlockG :
    spinlockG (behavioralΓ.{g}).toGRA := by
  letI : subG «spinlockΣ».{g+1} (behavioralΓ.{g}).toGRA := by
    unfold behavioralΓ behavioralΓGRA
    change subG «spinlockΣ».{g+1}
      (GRAs.app
        (GRAs.app
          (GRAs.app
            (GRAs.app
              (GRAs.app (invΓ.{g+2}).toGRA (concΓ.{g+2}).toGRA)
              (memΓ.{g+1}).toGRA)
            (newschΓ.{g}).toGRA)
          (spinlockΓ.{g+1}).toGRA)
        (spinlockmainΓ.{g+1}).toGRA)
    apply subG.subG_app_l
  infer_instance

noncomputable instance behavioralΓ_spinlockmainG :
    spinlockmainG (behavioralΓ.{g}).toGRA := by
  letI : subG «spinlockmainΣ».{g+1} (behavioralΓ.{g}).toGRA := by
    unfold behavioralΓ behavioralΓGRA
    change subG «spinlockmainΣ».{g+1}
      (GRAs.app
        (GRAs.app
          (GRAs.app
            (GRAs.app
              (GRAs.app (invΓ.{g+2}).toGRA (concΓ.{g+2}).toGRA)
              (memΓ.{g+1}).toGRA)
            (newschΓ.{g}).toGRA)
          (spinlockΓ.{g+1}).toGRA)
        (spinlockmainΓ.{g+1}).toGRA)
    apply subG.subG_app_r
  infer_instance

@[reducible, rocq_alias «MainAll.Σ»]
noncomputable def behavioralSigma : GRA.{g+2} :=
  GRAs.app
    (GRAs.app
      (GRAs.app (behavioralΓ.{g}).toGRA
        («invΣ».{g+2} (inv_instances.α (Γ := behavioralΓ.{g}))))
      («newschΣ».{g} (inv_instances.α (Γ := behavioralΓ.{g}))))
    («stateΣ».{g+1})

omit [schGS Γ «Σ» α] [SPropiProp.synG Γ α] [SPropBi.synG τ α] [STτ.t.{g+1} τ]
  [memGS Γ.toGRA] [spinlockG Γ.toGRA] [spinlockmainG Γ.toGRA] in
private theorem mem_alloc_subHG {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}}
    {α : GAT.t.{g+2}} {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
    [subG (memΓ.{g+1}).toGRA Γ.toGRA] (genv : GEnv.t.{g+1}) :
    ⊢@{iProp «Σ»} o=> ∃ (HmemΓ : memGS Γ.toGRA),
      letI : memGS «Σ» := subHG_memGS (Γ := Γ) («Σ» := «Σ») HmemΓ
      mem_init genv := by
  let hMemPreΓ : memGpreS Γ.toGRA :=
    { mem_inG :=
        inG_ofSubGIndex («Σ₁» := (memΓ.{g+1}).toGRA) («Σ₂» := Γ.toGRA) 0 }
  let instMem : inG memRA.{g+1} «Σ» := by
    letI : inG memRA.{g+1} Γ.toGRA := hMemPreΓ.mem_inG
    exact in_subG_general Γ «Σ» (M := memRA.{g+1})
  let initial_fun : _memRA.{g+1} := fun blk ofs =>
    match mem_init_val genv blk ofs with
    | some gv => some (DFracAgree.mk (DFrac.own (1 : Qp)) (Vint gv.down))
    | none => none
  have hvalid : ✓ (mem_init_auth_r genv • mem_init_frag_r genv) := by
    unfold mem_init_auth_r mem_init_frag_r
    change ✓ ((Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) initial_fun) •
      Discrete.Auth.frag (F := Iris.Discrete.PNat) initial_fun)
    rw [Discrete.Auth.both_dfrac_valid_discrete]
    refine ⟨Discrete.DFrac.valid_own_one, Discrete.CMRA.inc_refl _, ?_⟩
    intro blk ofs
    unfold initial_fun
    cases h : mem_init_val genv blk ofs with
    | none => trivial
    | some _gv => exact ⟨Discrete.DFrac.valid_own_one, Iris.Agree.toAgree_valid⟩
  imod (own_alloc («Σ» := «Σ») (A := memRA.{g+1}) (iA := instMem)
    (a := mem_init_auth_r genv • mem_init_frag_r genv) hvalid) as (γm) H
  let HmemΓ : memGS Γ.toGRA := { tomemGpreS := hMemPreΓ, mem_name := γm }
  iapply own_bupd_intro
  iexists HmemΓ
  letI : memGS «Σ» := subHG_memGS (Γ := Γ) («Σ» := «Σ») HmemΓ
  unfold mem_init
  iexact H

omit α β τ [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
  [schGS Γ «Σ» α] [SPropiProp.synG Γ α] [SPropBi.synG τ α] [STτ.t.{g+1} τ]
  [memGS Γ.toGRA] [spinlockG Γ.toGRA] [spinlockmainG Γ.toGRA] in
@[rocq_alias MainAll.behavioral_refinement]
theorem behavioral_refinement :
    ∃ (β : GATIntp.t (iProp behavioralSigma.{g})
          (inv_instances.α (Γ := behavioralΓ.{g})))
      (τ : TypG.t.{g+2})
      (Hinv : invGS behavioralΓ.{g} behavioralSigma.{g}
        (inv_instances.α (Γ := behavioralΓ.{g})))
      (_ : @crisG behavioralΓ.{g} behavioralSigma.{g}
        (inv_instances.α (Γ := behavioralΓ.{g})) β τ inferInstance Hinv)
      (_ : schGS behavioralΓ.{g} behavioralSigma.{g}
        (inv_instances.α (Γ := behavioralΓ.{g})))
      (_ : memGS (behavioralΓ.{g}).toGRA)
      (src_res tgt_res : GRAUR behavioralSigma.{g}),
      letI : spinlockG (behavioralΓ.{g}).toGRA := behavioralΓ_spinlockG
      letI : spinlockmainG (behavioralΓ.{g}).toGRA := behavioralΓ_spinlockmainG
      refines_lmod
        (Mod.to_lmod
          (mod_tgt (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
            (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β)
            (τ := τ) (genv : GEnv.t.{g+1}))
          tgt_res)
        (Mod.to_lmod
          (mod_top (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
            (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β) (τ := τ))
          src_res) := by
  apply (own_admin_soundness («Σ» := behavioralSigma.{g}))
  letI : subHG behavioralΓ.{g} behavioralSigma.{g} := inferInstance
  letI : subG (invΓ.{g+2}).toGRA (behavioralΓ.{g}).toGRA := by
    unfold behavioralΓ behavioralΓGRA
    change subG (invΓ.{g+2}).toGRA
      (GRAs.app
        (GRAs.app
          (GRAs.app
            (GRAs.app
              (GRAs.app (invΓ.{g+2}).toGRA (concΓ.{g+2}).toGRA)
              (memΓ.{g+1}).toGRA)
            (newschΓ.{g}).toGRA)
          (spinlockΓ.{g+1}).toGRA)
        (spinlockmainΓ.{g+1}).toGRA)
    apply subG.subG_app_l
  letI : subG
      («invΣ».{g+2} (inv_instances.α (Γ := behavioralΓ.{g})))
      behavioralSigma.{g} := by
    unfold behavioralSigma
    apply subG.subG_app_l
  letI : invGpreS behavioralΓ.{g} behavioralSigma.{g}
      (inv_instances.α (Γ := behavioralΓ.{g})) := inferInstance
  letI : subG (concΓ.{g+2}).toGRA (behavioralΓ.{g}).toGRA := by
    unfold behavioralΓ behavioralΓGRA
    change subG (concΓ.{g+2}).toGRA
      (GRAs.app
        (GRAs.app
          (GRAs.app
            (GRAs.app
              (GRAs.app (invΓ.{g+2}).toGRA (concΓ.{g+2}).toGRA)
              (memΓ.{g+1}).toGRA)
            (newschΓ.{g}).toGRA)
          (spinlockΓ.{g+1}).toGRA)
        (spinlockmainΓ.{g+1}).toGRA)
    apply subG.subG_app_l
  letI : concGpreS behavioralSigma.{g} :=
    subG_concGH behavioralΓ.{g} behavioralSigma.{g}
  letI : subG (memΓ.{g+1}).toGRA (behavioralΓ.{g}).toGRA := by
    unfold behavioralΓ behavioralΓGRA
    change subG (memΓ.{g+1}).toGRA
      (GRAs.app
        (GRAs.app
          (GRAs.app
            (GRAs.app
              (GRAs.app (invΓ.{g+2}).toGRA (concΓ.{g+2}).toGRA)
              (memΓ.{g+1}).toGRA)
            (newschΓ.{g}).toGRA)
          (spinlockΓ.{g+1}).toGRA)
        (spinlockmainΓ.{g+1}).toGRA)
    apply subG.subG_app_l
  letI : subG (newschΓ.{g}).toGRA (behavioralΓ.{g}).toGRA := by
    unfold behavioralΓ behavioralΓGRA
    change subG (newschΓ.{g}).toGRA
      (GRAs.app
        (GRAs.app
          (GRAs.app
            (GRAs.app
              (GRAs.app (invΓ.{g+2}).toGRA (concΓ.{g+2}).toGRA)
              (memΓ.{g+1}).toGRA)
            (newschΓ.{g}).toGRA)
          (spinlockΓ.{g+1}).toGRA)
        (spinlockmainΓ.{g+1}).toGRA)
    apply subG.subG_app_l
  letI : subG («newschΣ».{g} (inv_instances.α (Γ := behavioralΓ.{g})))
      behavioralSigma.{g} := by
    unfold behavioralSigma
    apply subG.subG_app_l
  letI : schGpreS behavioralΓ.{g} behavioralSigma.{g}
      (inv_instances.α (Γ := behavioralΓ.{g})) := inferInstance
  letI : spinlockG (behavioralΓ.{g}).toGRA := inferInstance
  letI : spinlockmainG (behavioralΓ.{g}).toGRA := inferInstance
  imod (cris_alloc (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g}))
    as (Hinv β τ Hcris) HcrisRes
  letI : invGS behavioralΓ.{g} behavioralSigma.{g}
      (inv_instances.α (Γ := behavioralΓ.{g})) := Hinv
  letI : GATIntp.t (iProp behavioralSigma.{g})
      (inv_instances.α (Γ := behavioralΓ.{g})) := β
  letI : crisG behavioralΓ.{g} behavioralSigma.{g}
      (inv_instances.α (Γ := behavioralΓ.{g})) β τ := Hcris
  letI : SPropiProp.synG behavioralΓ.{g} (inv_instances.α (Γ := behavioralΓ.{g})) :=
    Hcris.cris_core.cris_synG.synG_SL.synG_iProp
  letI : SPropBi.synG τ (inv_instances.α (Γ := behavioralΓ.{g})) :=
    Hcris.cris_core.cris_synG.synG_SL.synG_Bi
  letI : STτ.t.{g+1} τ := Hcris.cris_core.cris_synG.synG_STτ
  imod (sch_alloc (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
      (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β) (τ := τ))
    as (Hsch) HschRes
  letI : schGS behavioralΓ.{g} behavioralSigma.{g}
      (inv_instances.α (Γ := behavioralΓ.{g})) := Hsch
  imod (mem_alloc_subHG (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
      (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β) (τ := τ) genv)
    as (HmemΓ) HmemRes
  letI : memGS (behavioralΓ.{g}).toGRA := HmemΓ
  letI : memGS behavioralSigma.{g} :=
    subHG_memGS (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g}) HmemΓ
  icases HcrisRes with ⟨HwinvTop, HTID, HYIELD, HTIDAUTH, HYIELDAUTH⟩
  ihave ⟨HwinvTop, HwinvEmpty⟩ :=
    winv_split_empty (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
      (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β)
      ((⊤ : CoPset), (⊤ : CoPset)) $$ HwinvTop
  icases HschRes with ⟨HSCH_INIT, HTidFrag⟩
  iunfold mem_init in HmemRes
  ieval (rewrite [@own_op behavioralSigma.{g} (memRA.{g+1}) _
    (subHG_memGS (Γ := behavioralΓ.{g})
      («Σ» := behavioralSigma.{g}) HmemΓ).tomemGpreS.mem_inG
    (memGS.mem_name behavioralSigma.{g})
    (mem_init_auth_r genv) (mem_init_frag_r genv)]) in HmemRes
  icases HmemRes with ⟨HMEM_INIT, _HMEM_FRAG⟩
  ihave Href : refines
      (Γ := behavioralΓ.{g})
      (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β)
      (mod_tgt (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
        (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β)
        (τ := τ) genv)
      (mod_top (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
        (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β)
        (τ := τ)) $$
      [HMEM_INIT HSCH_INIT HTidFrag HTID HYIELD HwinvTop HTIDAUTH HYIELDAUTH]
  ·
    iapply cancel_tgt
    isplitl [HMEM_INIT HSCH_INIT]
    · unfold init_cond
      isplitl [HMEM_INIT]
      · unfold CRIS.MemA.init_cond mem_init_auth
        simp only
        iexact HMEM_INIT
      · iexact HSCH_INIT
    · isplitl [HTidFrag]
      · iexact HTidFrag
      · unfold Cancel.init_res
        isplitl [HTID]
        · iexact HTID
        · isplitl [HYIELD]
          · iexact HYIELD
          · isplitl [HwinvTop]
            · iexact HwinvTop
            · isplitl [HTIDAUTH]
              · iexact HTIDAUTH
              · iexact HYIELDAUTH
  iapply own_bupd_intro
  iexists β, τ, Hinv, Hcris, Hsch, HmemΓ
  iapply (pure_mono (PROP := iProp behavioralSigma.{g})
    (fun (H : ∃ src_res : GRAUR behavioralSigma.{g}, ✓ src_res ∧
        refines_lmod
          (Mod.to_lmod
            (mod_tgt (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
              (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β)
              (τ := τ) genv)
            (Discrete.CMRA.unit : GRAUR behavioralSigma.{g}))
          (Mod.to_lmod
            (mod_top (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
              (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β)
              (τ := τ))
            src_res)) => by
      rcases H with ⟨src_res, _HvalidSrc, HrefL⟩
      exact ⟨src_res, (Discrete.CMRA.unit : GRAUR behavioralSigma.{g}), HrefL⟩))
  iapply (refines_adequacy
    (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
    (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β) (τ := τ)
    (mod_tgt (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
      (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β)
      (τ := τ) genv)
    (mod_top (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
      (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β)
      (τ := τ))
    (tgt_wf (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
      (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β)
      (τ := τ) genv))
  isplitl [HwinvEmpty]
  · iexact HwinvEmpty
  · iexact Href

end MainAll

end

end CRIS
