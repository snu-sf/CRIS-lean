/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Concurrent.EliminationStack.StackA
public import CRIS.Examples.Concurrent.EliminationStack.StackI
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemTactics
public import CRIS.Library.Helping.HelpingFacts
public import CRIS.Library.Helping.HelpingTactics
public import CRIS.Library.Scheduler.SchTactics
public import CRIS.Simulations.MSim.Tactics
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Elimination stack concrete-to-abstract `new_stack` proof

Lean port of `concurrent/elimination_stack/StackIANewStack.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000

noncomputable section

namespace StackIM

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [SPropiProp.synG Γ α] [SPropBi.synG τ α] [STτ.t.{g+1} τ]
variable [memGS Γ.toGRA] [schGS Γ «Σ» α] [stackGS.{g} Γ.toGRA]

@[rocq_alias StackIM.MemA]
abbrev MemA (mn : String) (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CFilter.filter (Helping.exports mn)
    (CRIS.MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp)

@[rocq_alias StackIM.SchI]
abbrev SchI (mn : String) : Mod.t.{g+1} «Σ» := by
  letI : concGS «Σ» :=
    crisG_conc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
  exact CFilter.filter (Helping.exports mn)
    (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))

@[rocq_alias StackIM.HelpingOn]
abbrev HelpingOn (mn : String) : Mod.t.{g+1} «Σ» := by
  letI : concGS «Σ» :=
    crisG_conc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
  letI : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ»)
      (inferInstance : helpingGS.{g} Γ.toGRA)
  exact CRIS.HelpingOn.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
    (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))

@[rocq_alias StackIM.HelpingDummy]
abbrev HelpingDummy (mn : String) : Mod.t.{g+1} «Σ» := by
  letI : concGS «Σ» :=
    crisG_conc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
  exact CRIS.HelpingDummy.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn

@[rocq_alias StackIM.StackM]
abbrev StackMMod (mn : String) (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  ((CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn ★
      HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn) ★
    MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp) ★
  SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn

@[rocq_alias StackIM.StackI]
abbrev StackIMod (mn : String) (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  ((CFilter.filter (Helping.exports mn)
      (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
      HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn) ★
    MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp) ★
  SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn

/- Lean encodings of the local `StackHelpM` and `Ist` notations shared by
`StackIAPush.v` and `StackIAPop.v`. -/
abbrev StackHelpM (mn : String) : Mod.t.{g+1} «Σ» :=
  CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn ★
    HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn

abbrev Ist (mn : String) (sp : specmap.{g+1} «Σ»)
    (STATE : stateGS «Σ») : iProp «Σ» :=
  letI : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ»)
      (inferInstance : helpingGS.{g} Γ.toGRA)
  iprop(IstHelp (IstEq (STATE := STATE) (StackHelpM (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)) ⊤ ∗
    IstEq (STATE := STATE) (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp ★
        SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn))

private abbrev stackMemA_mask : emask.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.mask («Σ» := «Σ»)

private abbrev stackMemA_alloc : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.alloc («Σ» := «Σ»)

private abbrev stackMemA_store : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.store («Σ» := «Σ»)

private abbrev stackM_new_stack_fnsem (mn : String) : mod_fnsem.{g+1} «Σ» :=
  (msk_scp CRIS.StackM.scopes msk_true,
    SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (none, CRIS.StackM.new_stack (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ)))

private abbrev stackM_new_stack_body (mn : String) : fbody.{g+1} «Σ» :=
  SB.sandbox_body (stackM_new_stack_fnsem (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn)

private abbrev stackI_new_stack_raw_fnsem : mod_fnsem.{g+1} «Σ» :=
  (msk_real (msk_scp CRIS.StackI.scopes msk_true),
    SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (none,
        cfunU (E := crisE.{g+1} «Σ») StackHdr.new_stack.{g+1}
          (CRIS.StackI.new_stack («Σ» := «Σ»))))

private abbrev stackI_new_stack_fnsem (mn : String) : mod_fnsem.{g+1} «Σ» :=
  CFilter.filter_fnsem (Helping.exports mn)
    (stackI_new_stack_raw_fnsem (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))

private abbrev stackI_new_stack_body (mn : String) : fbody.{g+1} «Σ» :=
  SB.sandbox_body (stackI_new_stack_fnsem (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn)

private theorem stack_memA_mask_img [memGS «Σ»] :
    img_msk (CRIS.MemA.mask («Σ» := «Σ»)) := by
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

private theorem mem_alloc_two_size :
    0 ≤ 8 * (2 : Int) ∧ 8 * (2 : Int) < modulus_64 := by
  unfold modulus_64 two_power_nat wordsize_64
  omega

private theorem mem_points_to_two_of_list [memGS «Σ»] (blk : mblock) :
    mem_points_to («Σ» := «Σ») (blk, 0) (DFrac.own (1 : Qp))
      [Vundef, Vundef] ⊢
    iprop(mem_points_to_singleton («Σ» := «Σ») (blk, 0) (DFrac.own (1 : Qp)) Vundef ∗
      mem_points_to_singleton («Σ» := «Σ») (blk, 1) (DFrac.own (1 : Qp)) Vundef) := by
  unfold mem_points_to
  simp only
  rw [Iris.BI.equiv_iff.mpr (Iris.BI.BigSepL.bigSepL_cons
    (PROP := iProp «Σ»)
    (Φ := fun i v =>
      mem_points_to_singleton («Σ» := «Σ») (blk, 0 + Int.ofNat i)
        (DFrac.own (1 : Qp)) v))]
  rw [Iris.BI.equiv_iff.mpr (Iris.BI.BigSepL.bigSepL_singleton
    (PROP := iProp «Σ»)
    (Φ := fun i v =>
      mem_points_to_singleton («Σ» := «Σ») (blk, 0 + Int.ofNat (i + 1))
        (DFrac.own (1 : Qp)) v))]
  simp

private theorem stack_state_both_valid :
    ✓ (stackStateAuth ([] : List val.{g+1}) • stackStateFrag ([] : List val.{g+1})) := by
  unfold stackStateAuth stackStateFrag
  exact Discrete.Auth.both_valid_2 (F := Iris.Discrete.PNat) trivial (Discrete.CMRA.inc_refl _)

private theorem stack_hinv_alloc [memGS «Σ»]
    (n : level) (N : Namespace) (γs : GName) (blk : mblock) :
    GTermSem.t (β := β) n
        (syn_stack_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (n := n) N γs blk 0) ⊢
      iprop(=|n+1,↑N|={↑N,↑N}=> ∃ γ : GName,
        hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α)
          (stackN N) γ
          (syn_stack_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            (n := n) N γs blk 0)) := by
  exact hinv_alloc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (P := syn_stack_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) (n := n) N γs blk 0)
    (Ew := (↑N : CoPset)) (E := (↑N : CoPset)) (N := stackN N) (by
      unfold stackN
      exact nclose_subseteq N "stack")

private theorem stackM_fnsems_lookup_new_stack (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) =
      some (some (stackM_new_stack_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  dsimp [CRIS.StackM.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackM.Mod, CRIS.StackM.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem stackI_fnsems_lookup_new_stack :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) =
      some (some (stackI_new_stack_raw_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))) := by
  dsimp [CRIS.StackI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackI.Mod, CRIS.StackI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem stackI_filtered_fnsems_lookup_new_stack (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ))))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) =
      some (some (stackI_new_stack_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  have Hbase := stackI_fnsems_lookup_new_stack (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ)
  unfold CFilter.filter Mod.fnsems
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  simpa [PartialMap.get?] using congrArg (Option.map (Option.map
    (CFilter.filter_fnsem (Helping.exports mn)))) Hbase

private theorem stackI_fnsems_lookup_mem_alloc_none :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name MemHdr.alloc.{g+1})) = none := by
  dsimp [CRIS.StackI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackI.Mod, CRIS.StackI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem stackI_fnsems_lookup_mem_store_none :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name MemHdr.store.{g+1})) = none := by
  dsimp [CRIS.StackI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackI.Mod, CRIS.StackI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem stackI_filtered_fnsems_lookup_mem_alloc_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ))))
        (fname.funid (fn_name MemHdr.alloc.{g+1})) = none := by
  have Hbase := stackI_fnsems_lookup_mem_alloc_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ)
  unfold CFilter.filter Mod.fnsems
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  simpa [PartialMap.get?] using Hbase

private theorem stackI_filtered_fnsems_lookup_mem_store_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ))))
        (fname.funid (fn_name MemHdr.store.{g+1})) = none := by
  have Hbase := stackI_fnsems_lookup_mem_store_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ)
  unfold CFilter.filter Mod.fnsems
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  simpa [PartialMap.get?] using Hbase

private theorem memA_fnsems_lookup_alloc (mn : String) (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn sp))
        (fname.funid (fn_name MemHdr.alloc.{g+1})) =
      some (some (CRIS.MemA.mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (stackMemA_alloc (Γ := Γ) («Σ» := «Σ»))),
            fbody_trivial))) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  change PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (CRIS.MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp)))
      (fname.funid (fn_name MemHdr.alloc.{g+1})) = _
  rw [CRIS.MemA.filter_helping (Γ := Γ) (α := α) (β := β) (τ := τ) mn sp]
  dsimp [CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems, stackMemA_alloc]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem memA_fnsems_lookup_store (mn : String) (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn sp))
        (fname.funid (fn_name MemHdr.store.{g+1})) =
      some (some (CRIS.MemA.mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (stackMemA_store (Γ := Γ) («Σ» := «Σ»))),
            fbody_trivial))) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  change PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (CRIS.MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp)))
      (fname.funid (fn_name MemHdr.store.{g+1})) = _
  rw [CRIS.MemA.filter_helping (Γ := Γ) (α := α) (β := β) (τ := τ) mn sp]
  dsimp [CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems, stackMemA_store]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem helping_help_ne_stack_new (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name StackHdr.new_stack.{g+1}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.help, StackHdr.new_stack, fn_name, fnsig] at hlist

private theorem helping_run_ne_stack_new (mn : String) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name StackHdr.new_stack.{g+1}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.run, StackHdr.new_stack, fn_name, fnsig] at hlist

private theorem sch_yield_not_mem_helping_exports (mn : String) :
    "Sch.yield" ∉ Helping.exports mn := by
  unfold Helping.exports
  rw [← Iris.Std.LawfulSet.mem_ofList]
  simp
  constructor
  · intro h
    have hlist := congrArg String.toList h
    simp [Helping.run] at hlist
  · intro h
    have hlist := congrArg String.toList h
    simp [Helping.help] at hlist

private theorem mem_alloc_not_mem_helping_exports (mn : String) :
    "MemAtom.alloc" ∉ Helping.exports mn := by
  unfold Helping.exports
  rw [← Iris.Std.LawfulSet.mem_ofList]
  simp
  constructor
  · intro h
    have hlist := congrArg String.toList h
    simp [Helping.run] at hlist
  · intro h
    have hlist := congrArg String.toList h
    simp [Helping.help] at hlist

private theorem mem_store_not_mem_helping_exports (mn : String) :
    "MemAtom.store" ∉ Helping.exports mn := by
  unfold Helping.exports
  rw [← Iris.Std.LawfulSet.mem_ofList]
  simp
  constructor
  · intro h
    have hlist := congrArg String.toList h
    simp [Helping.run] at hlist
  · intro h
    have hlist := congrArg String.toList h
    simp [Helping.help] at hlist

private theorem helping_help_ne_mem_alloc (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name MemHdr.alloc.{g+1}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.help, MemHdr.alloc, fn_name, fnsig] at hlist

private theorem helping_run_ne_mem_alloc (mn : String) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name MemHdr.alloc.{g+1}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.run, MemHdr.alloc, fn_name, fnsig] at hlist

private theorem helping_help_ne_mem_store (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name MemHdr.store.{g+1}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.help, MemHdr.store, fn_name, fnsig] at hlist

private theorem helping_run_ne_mem_store (mn : String) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name MemHdr.store.{g+1}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.run, MemHdr.store, fn_name, fnsig] at hlist

private theorem helpingOn_fnsems_lookup_stack_new_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) = none := by
  dsimp [HelpingOn, CRIS.HelpingOn.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.HelpingOn.Mod, CRIS.HelpingOn.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.lookup_insert_ne (helping_help_ne_stack_new mn)]
  rw [Iris.Std.lookup_singleton_ne (helping_run_ne_stack_new mn)]
  rfl

private theorem helpingDummy_fnsems_lookup_stack_new_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) = none := by
  dsimp [HelpingDummy, CRIS.HelpingDummy.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.HelpingDummy.Mod, CRIS.HelpingDummy.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.lookup_insert_ne (helping_help_ne_stack_new mn)]
  rw [Iris.Std.lookup_singleton_ne (helping_run_ne_stack_new mn)]
  rfl

private theorem helpingDummy_fnsems_lookup_mem_alloc_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name MemHdr.alloc.{g+1})) = none := by
  dsimp [HelpingDummy, CRIS.HelpingDummy.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.HelpingDummy.Mod, CRIS.HelpingDummy.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.lookup_insert_ne (helping_help_ne_mem_alloc mn)]
  rw [Iris.Std.lookup_singleton_ne (helping_run_ne_mem_alloc mn)]
  rfl

private theorem helpingDummy_fnsems_lookup_mem_store_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name MemHdr.store.{g+1})) = none := by
  dsimp [HelpingDummy, CRIS.HelpingDummy.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.HelpingDummy.Mod, CRIS.HelpingDummy.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.lookup_insert_ne (helping_help_ne_mem_store mn)]
  rw [Iris.Std.lookup_singleton_ne (helping_run_ne_mem_store mn)]
  rfl

private theorem memA_fnsems_lookup_stack_new_none (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn sp))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) = none := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  change PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (CRIS.MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp)))
      (fname.funid (fn_name StackHdr.new_stack.{g+1})) = none
  rw [CRIS.MemA.filter_helping (Γ := Γ) (α := α) (β := β) (τ := τ) mn sp]
  dsimp [CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem schI_fnsems_lookup_stack_new_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) = none := by
  change PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
      (fname.funid (fn_name StackHdr.new_stack.{g+1})) = none
  unfold CFilter.filter Mod.fnsems
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  have Hbase :
      PartialMap.get?
        (Mod.fnsems (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) = none := by
    dsimp [CRIS.SchI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
      CRIS.SchI.smod, CRIS.SchI.fnsems]
    rw [cStart_lookup_extTreeMap_map]
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.lookup_singleton_ne (by decide)]
    rfl
  change Option.map (Option.map (CFilter.filter_fnsem (Helping.exports mn)))
      (PartialMap.get?
        (Mod.fnsems (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))
        (fname.funid (fn_name StackHdr.new_stack.{g+1}))) = none
  rw [Hbase]
  rfl

private theorem schI_fnsems_lookup_mem_alloc_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name MemHdr.alloc.{g+1})) = none := by
  change PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
      (fname.funid (fn_name MemHdr.alloc.{g+1})) = none
  unfold CFilter.filter Mod.fnsems
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  have Hbase :
      PartialMap.get?
        (Mod.fnsems (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))
        (fname.funid (fn_name MemHdr.alloc.{g+1})) = none := by
    dsimp [CRIS.SchI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
      CRIS.SchI.smod, CRIS.SchI.fnsems]
    rw [cStart_lookup_extTreeMap_map]
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.lookup_singleton_ne (by decide)]
    rfl
  change Option.map (Option.map (CFilter.filter_fnsem (Helping.exports mn)))
      (PartialMap.get?
        (Mod.fnsems (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))
        (fname.funid (fn_name MemHdr.alloc.{g+1}))) = none
  rw [Hbase]
  rfl

private theorem schI_fnsems_lookup_mem_store_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name MemHdr.store.{g+1})) = none := by
  change PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
      (fname.funid (fn_name MemHdr.store.{g+1})) = none
  unfold CFilter.filter Mod.fnsems
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  have Hbase :
      PartialMap.get?
        (Mod.fnsems (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))
        (fname.funid (fn_name MemHdr.store.{g+1})) = none := by
    dsimp [CRIS.SchI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
      CRIS.SchI.smod, CRIS.SchI.fnsems]
    rw [cStart_lookup_extTreeMap_map]
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.lookup_singleton_ne (by decide)]
    rfl
  change Option.map (Option.map (CFilter.filter_fnsem (Helping.exports mn)))
      (PartialMap.get?
        (Mod.fnsems (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))
        (fname.funid (fn_name MemHdr.store.{g+1}))) = none
  rw [Hbase]
  rfl

private theorem stackM_fl_src_lookup_new_stack (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackMMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) =
      some (some (stackM_new_stack_body (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  have HAB := lookup_fnsems_r2
    (m1 := CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (m2 := HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (fn_name StackHdr.new_stack.{g+1}))
    (v := some (stackM_new_stack_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn))
    (stackM_fnsems_lookup_new_stack (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn)
    (helpingOn_fnsems_lookup_stack_new_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
  have HABC := lookup_fnsems_r2
    (m1 := CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn ★
      HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (k := fname.funid (fn_name StackHdr.new_stack.{g+1}))
    (v := some (stackM_new_stack_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn))
    HAB
    (memA_fnsems_lookup_stack_new_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn sp)
  have Hfull := lookup_fnsems_r2
    (m1 := (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn ★
      HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn) ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (m2 := SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (fn_name StackHdr.new_stack.{g+1}))
    (v := some (stackM_new_stack_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn))
    HABC
    (schI_fnsems_lookup_stack_new_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn)
  unfold StackMMod
  rw [sandbox_fnsemmap_lookup, Hfull]
  rfl

private theorem stackI_fl_tgt_lookup_new_stack (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackIMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) =
      some (some (stackI_new_stack_body (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  have HAB := lookup_fnsems_r2
    (m1 := CFilter.filter (Helping.exports mn)
      (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
    (m2 := HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (fn_name StackHdr.new_stack.{g+1}))
    (v := some (stackI_new_stack_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn))
    (stackI_filtered_fnsems_lookup_new_stack (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
    (helpingDummy_fnsems_lookup_stack_new_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
  have HABC := lookup_fnsems_r2
    (m1 := CFilter.filter (Helping.exports mn)
        (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
      HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (k := fname.funid (fn_name StackHdr.new_stack.{g+1}))
    (v := some (stackI_new_stack_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn))
    HAB
    (memA_fnsems_lookup_stack_new_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn sp)
  have Hfull := lookup_fnsems_r2
    (m1 := (CFilter.filter (Helping.exports mn)
        (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
        HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn) ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (m2 := SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (fn_name StackHdr.new_stack.{g+1}))
    (v := some (stackI_new_stack_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn))
    HABC
    (schI_fnsems_lookup_stack_new_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
  unfold StackIMod
  rw [sandbox_fnsemmap_lookup, Hfull]
  rfl

private theorem stackI_fl_tgt_lookup_mem_alloc (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackIMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (fn_name MemHdr.alloc.{g+1})) =
      some (some (SB.sandbox_body
        (CRIS.MemA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (fspec_to_rel
              (stackMemA_alloc (Γ := Γ) («Σ» := «Σ»))),
              fbody_trivial)))) := by
  have HABnone := lookup_fnsems_None
    (m1 := CFilter.filter (Helping.exports mn)
      (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
    (m2 := HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (fn_name MemHdr.alloc.{g+1}))
    (stackI_filtered_fnsems_lookup_mem_alloc_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
    (helpingDummy_fnsems_lookup_mem_alloc_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
  have HABC := lookup_fnsems_l2
    (m1 := CFilter.filter (Helping.exports mn)
        (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
      HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (k := fname.funid (fn_name MemHdr.alloc.{g+1}))
    (v := some (CRIS.MemA.mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (fspec_to_rel
          (stackMemA_alloc (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    HABnone
    (memA_fnsems_lookup_alloc (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn sp)
  have Hfull := lookup_fnsems_r2
    (m1 := (CFilter.filter (Helping.exports mn)
        (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
        HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn) ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (m2 := SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (fn_name MemHdr.alloc.{g+1}))
    (v := some (CRIS.MemA.mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (fspec_to_rel
          (stackMemA_alloc (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    HABC
    (schI_fnsems_lookup_mem_alloc_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn)
  unfold StackIMod
  rw [sandbox_fnsemmap_lookup, Hfull]
  rfl

private theorem stackI_fl_tgt_lookup_mem_store (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackIMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (fn_name MemHdr.store.{g+1})) =
      some (some (SB.sandbox_body
        (CRIS.MemA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (fspec_to_rel
              (stackMemA_store (Γ := Γ) («Σ» := «Σ»))),
              fbody_trivial)))) := by
  have HABnone := lookup_fnsems_None
    (m1 := CFilter.filter (Helping.exports mn)
      (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
    (m2 := HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (fn_name MemHdr.store.{g+1}))
    (stackI_filtered_fnsems_lookup_mem_store_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
    (helpingDummy_fnsems_lookup_mem_store_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
  have HABC := lookup_fnsems_l2
    (m1 := CFilter.filter (Helping.exports mn)
        (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
      HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (k := fname.funid (fn_name MemHdr.store.{g+1}))
    (v := some (CRIS.MemA.mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (fspec_to_rel
          (stackMemA_store (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    HABnone
    (memA_fnsems_lookup_store (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn sp)
  have Hfull := lookup_fnsems_r2
    (m1 := (CFilter.filter (Helping.exports mn)
        (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
        HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn) ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (m2 := SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (fn_name MemHdr.store.{g+1}))
    (v := some (CRIS.MemA.mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (fspec_to_rel
          (stackMemA_store (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    HABC
    (schI_fnsems_lookup_mem_store_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn)
  unfold StackIMod
  rw [sandbox_fnsemmap_lookup, Hfull]
  rfl

@[rocq_alias StackIM.new_stack_simF]
theorem new_stack_simF [STATE : stateGS «Σ»] (mn : String) (sp : specmap.{g+1} «Σ»)
    (Ist : stateGS «Σ» → iProp «Σ») :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := StackMMod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) mn sp)
      (Kt := StackIMod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) mn sp)
      (Ist := Ist STATE)
      (fname.funid (fn_name StackHdr.new_stack.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fs %Hfs
  rw [stackM_fl_src_lookup_new_stack (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) mn sp] at Hfs
  cases Hfs
  iexists (stackI_new_stack_body (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) mn)
  isplitl []
  · ipure_intro
    exact stackI_fl_tgt_lookup_new_stack (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn sp
  · _cStart_fun_body
    rename_i arg
    irename: (Ist STATE) => IST
    unfold stackM_new_stack_body stackI_new_stack_body
    unfold stackM_new_stack_fnsem stackI_new_stack_fnsem stackI_new_stack_raw_fnsem
    try unfold SB.sandbox_body
    try dsimp only [Prod.fst, Prod.snd]
    try unfold SMod.fnsem_to_mod
    try dsimp only [Prod.fst, Prod.snd]
    try unfold SModTr.trans_fnsem
    try unfold SModTr.HoareFun
    try unfold fsp_some
    try dsimp only
    try unfold SModTr.takeFSpec
    try unfold SModTr.takeAny
    try unfold SModTr.chooseAny
    try unfold SModTr.triggerAssume
    try unfold SModTr.triggerGuarantee
    try unfold cfunU
    try unfold CFilter.filter_fnsem
    try dsimp only
    unfold CRIS.StackM.new_stack
    aStepS (N nU) ⟨%v, %Harg⟩
    subst arg
    letI hArg : COptionNorm
        (Any.downcast (T := List val.{g+1})
          (((v : List val.{g+1})↑) : Any.t.{g+1}))
        (some v) := ⟨by exact Any.upcast_downcast (v : List val.{g+1})⟩
    cStepsT
    unfold CRIS.StackI.new_stack
    cStepsT
    cNormS
    cNormT
    iapply (wsim_yield_namespace_ir (Γ := Γ) (α := α) (β := β)
      (τ := τ) N (g := ibot)
      (msk_s := msk_scp CRIS.StackM.scopes msk_true)
      (msk_t := CFilter.msk_filter_out (Helping.exports mn)
        (msk_real (msk_scp CRIS.StackI.scopes msk_true)))
      (sp_s := (∅ : specmap.{g+1} «Σ»))
      (sp_t := (∅ : specmap.{g+1} «Σ»)))
    · exact Iris.Std.lookup_empty
    · exact Iris.Std.lookup_empty
    · simp [CFilter.msk_filter_out, msk_real, msk_scp, msk_true,
        subevent_call_cris_eq, SchHdr.yield, fn_name, fnsig]
      rw [bool_decide_eq_true]
      exact sch_yield_not_mem_helping_exports mn
    · isplitl [IST]
      · iexact IST
      · iintro IST
        cStepsT
        letI : memGS «Σ» :=
          subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
        have HNoMemAllocSpecT :
            PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
              (fname.funid (fn_name MemHdr.alloc.{g+1})) = none := by
          change PartialMap.get? (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
            (fname.funid (fn_name MemHdr.alloc.{g+1})) = none
          exact Iris.Std.lookup_empty
        letI : COptionNorm
            (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
              (fname.funid (fn_name MemHdr.alloc.{g+1}))) none := ⟨HNoMemAllocSpecT⟩
        have HMaskAlloc :
            CFilter.msk_filter_out (Helping.exports mn)
                (msk_real (msk_scp CRIS.StackI.scopes (msk_true («Σ» := «Σ»))))
              Any.t.{g+1}
              (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                Any.t.{g+1}
                (callE.Call (fn_name MemHdr.alloc.{g+1})
                  ((([Vint 2] : List val.{g+1})↑) :
                    Any.t.{g+1}))) = true := by
          simp [CFilter.msk_filter_out, msk_real, msk_scp, msk_true,
            subevent_call_cris_eq, MemHdr.alloc, fn_name, fnsig]
          rw [bool_decide_eq_true]
          exact mem_alloc_not_mem_helping_exports mn
        letI cMaskPassAlloc :
            CMaskPass
              (CFilter.msk_filter_out (Helping.exports mn)
                (msk_real (msk_scp CRIS.StackI.scopes (msk_true («Σ» := «Σ»)))))
              (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                Any.t.{g+1}
                (callE.Call (fn_name MemHdr.alloc.{g+1})
                  ((([Vint 2] : List val.{g+1})↑) :
                    Any.t.{g+1}))) :=
          { eq := by rw [HMaskAlloc] }
        _atomicRewriteT
          (unfold SModTr.HoareCall; rw [HNoMemAllocSpecT])
        cNormT
        try unfold SModTr.triggerCall
        try unfold itreeS.trigger
        try unfold ITree.trigger
        try unfold itreeS.vis
        rw [SBRed.vis]
        simp [HMaskAlloc, SBRed.ret]
        iapply (MemTactics.wsim_mem_alloc (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) (sp := sp) (sz := 2)
          (msk := CRIS.MemA.mask («Σ» := «Σ»)))
        · exact stackI_fl_tgt_lookup_mem_alloc (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp
        · exact stack_memA_mask_img («Σ» := «Σ»)
        · exact mem_alloc_two_size
        · iintro %blk
          iintro Hpts
          simp [Any.upcast_downcast]
          ihave Hcells : iprop(mem_points_to_singleton («Σ» := «Σ») (blk, 0)
                (DFrac.own (1 : Qp)) Vundef ∗
              mem_points_to_singleton («Σ» := «Σ») (blk, 1)
                (DFrac.own (1 : Qp)) Vundef) $$ [Hpts]
          · iapply (mem_points_to_two_of_list («Σ» := «Σ») blk)
            iexact Hpts
          icases Hcells with ⟨Hstack, Hval⟩
          cStepsT
          cNormS
          cNormT
          iapply (wsim_yield_namespace_ir (Γ := Γ) (α := α) (β := β)
            (τ := τ) N (g := ibot)
            (msk_s := msk_scp CRIS.StackM.scopes msk_true)
            (msk_t := CFilter.msk_filter_out (Helping.exports mn)
              (msk_real (msk_scp CRIS.StackI.scopes msk_true)))
            (sp_s := (∅ : specmap.{g+1} «Σ»))
            (sp_t := (∅ : specmap.{g+1} «Σ»)))
          · exact Iris.Std.lookup_empty
          · exact Iris.Std.lookup_empty
          · simp [CFilter.msk_filter_out, msk_real, msk_scp, msk_true,
              subevent_call_cris_eq, SchHdr.yield, fn_name, fnsig]
            rw [bool_decide_eq_true]
            exact sch_yield_not_mem_helping_exports mn
          · isplitl [IST]
            · iexact IST
            · iintro IST
              cStepsT
              letI hPtr : COptionNorm
                  (pargs [Tptr] [Vptr (blk, (0 : Int))])
                  (some (ULift.up (blk, (0 : Int)))) := ⟨rfl⟩
              _atomicRewriteT (rw [hPtr.eq])
              cStepsT
              cNormS
              cNormT
              iapply (wsim_yield_namespace_ir (Γ := Γ) (α := α) (β := β)
                (τ := τ) N (g := ibot)
                (msk_s := msk_scp CRIS.StackM.scopes msk_true)
                (msk_t := CFilter.msk_filter_out (Helping.exports mn)
                  (msk_real (msk_scp CRIS.StackI.scopes msk_true)))
                (sp_s := (∅ : specmap.{g+1} «Σ»))
                (sp_t := (∅ : specmap.{g+1} «Σ»)))
              · exact Iris.Std.lookup_empty
              · exact Iris.Std.lookup_empty
              · simp [CFilter.msk_filter_out, msk_real, msk_scp, msk_true,
                  subevent_call_cris_eq, SchHdr.yield, fn_name, fnsig]
                rw [bool_decide_eq_true]
                exact sch_yield_not_mem_helping_exports mn
              · isplitl [IST]
                · iexact IST
                · iintro IST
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
                  have HMaskStore0 :
                      CFilter.msk_filter_out (Helping.exports mn)
                          (msk_real (msk_scp CRIS.StackI.scopes
                            (msk_true («Σ» := «Σ»))))
                        Any.t.{g+1}
                        (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                          Any.t.{g+1}
                          (callE.Call (fn_name MemHdr.store.{g+1})
                            ((([Vptr (blk, (0 : Int)), Vint 0] :
                              List val.{g+1})↑) : Any.t.{g+1}))) = true := by
                    simp [CFilter.msk_filter_out, msk_real, msk_scp, msk_true,
                      subevent_call_cris_eq, MemHdr.store, fn_name, fnsig]
                    rw [bool_decide_eq_true]
                    exact mem_store_not_mem_helping_exports mn
                  letI cMaskPassStore0 :
                      CMaskPass
                        (CFilter.msk_filter_out (Helping.exports mn)
                          (msk_real (msk_scp CRIS.StackI.scopes
                            (msk_true («Σ» := «Σ»)))))
                        (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                          Any.t.{g+1}
                          (callE.Call (fn_name MemHdr.store.{g+1})
                            ((([Vptr (blk, (0 : Int)), Vint 0] :
                              List val.{g+1})↑) : Any.t.{g+1}))) :=
                    { eq := by rw [HMaskStore0] }
                  _atomicRewriteT
                    (unfold SModTr.HoareCall; rw [HNoMemStoreSpecT])
                  cNormT
                  try unfold SModTr.triggerCall
                  try unfold itreeS.trigger
                  try unfold ITree.trigger
                  try unfold itreeS.vis
                  rw [SBRed.vis]
                  simp [HMaskStore0, SBRed.ret]
                  iapply (MemTactics.wsim_mem_store (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β) (τ := τ)
                    (fl_s := sandbox_fnsemmap (Mod.fnsems
                      (StackMMod (Γ := Γ) («Σ» := «Σ») (α := α)
                        (β := β) (τ := τ) mn sp)))
                    (fl_t := sandbox_fnsemmap (Mod.fnsems
                      (StackIMod (Γ := Γ) («Σ» := «Σ») (α := α)
                        (β := β) (τ := τ) mn sp)))
                    (Ist := Ist STATE) (RR := _)
                    (ps := true) (pt := true)
                    (sp := sp) (b := blk) (ofs := 0)
                    (v := Vint 0) (v' := Vundef)
                    (k_s := _) (k_t := _)
                    (E1 := (↑N : CoPset)) (E2 := (↑N : CoPset))
                    (grel := ibot) (msk := CRIS.MemA.mask («Σ» := «Σ»))
                    (stackI_fl_tgt_lookup_mem_store (Γ := Γ) («Σ» := «Σ»)
                      (α := α) (β := β) (τ := τ) mn sp)
                    (stack_memA_mask_img («Σ» := «Σ»))) $$ Hstack [-]
                  iintro Hstack
                  letI hStoreRet0 : COptionNorm
                      (Any.downcast (T := val.{g+1})
                        (((Vint 0 : val.{g+1})↑) : Any.t.{g+1}))
                      (some (Vint 0 : val.{g+1})) :=
                    ⟨by exact Any.upcast_downcast (Vint 0 : val.{g+1})⟩
                  cStepsT
                  iapply (wsim_yield_namespace_ir (Γ := Γ) (α := α) (β := β)
                    (τ := τ) N (g := ibot)
                    (msk_s := msk_scp CRIS.StackM.scopes msk_true)
                    (msk_t := CFilter.msk_filter_out (Helping.exports mn)
                      (msk_real (msk_scp CRIS.StackI.scopes msk_true)))
                    (sp_s := (∅ : specmap.{g+1} «Σ»))
                    (sp_t := (∅ : specmap.{g+1} «Σ»)))
                  · exact Iris.Std.lookup_empty
                  · exact Iris.Std.lookup_empty
                  · simp [CFilter.msk_filter_out, msk_real, msk_scp, msk_true,
                      subevent_call_cris_eq, SchHdr.yield, fn_name, fnsig]
                    rw [bool_decide_eq_true]
                    exact sch_yield_not_mem_helping_exports mn
                  · isplitl [IST]
                    · iexact IST
                    · iintro IST
                      cStepsT
                      have HMaskStore1 :
                          CFilter.msk_filter_out (Helping.exports mn)
                              (msk_real (msk_scp CRIS.StackI.scopes
                                (msk_true («Σ» := «Σ»))))
                            Any.t.{g+1}
                            (subevent (E := callE.{g+1})
                              (F := crisE.{g+1} «Σ») Any.t.{g+1}
                              (callE.Call (fn_name MemHdr.store.{g+1})
                                ((([Vptr (blk, (1 : Int)), Vint 0] :
                                  List val.{g+1})↑) : Any.t.{g+1}))) = true := by
                        simp [CFilter.msk_filter_out, msk_real, msk_scp,
                          msk_true, subevent_call_cris_eq, MemHdr.store,
                          fn_name, fnsig]
                        rw [bool_decide_eq_true]
                        exact mem_store_not_mem_helping_exports mn
                      letI cMaskPassStore1 :
                          CMaskPass
                            (CFilter.msk_filter_out (Helping.exports mn)
                              (msk_real (msk_scp CRIS.StackI.scopes
                                (msk_true («Σ» := «Σ»)))))
                            (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                              Any.t.{g+1}
                              (callE.Call (fn_name MemHdr.store.{g+1})
                                ((([Vptr (blk, (1 : Int)), Vint 0] :
                                  List val.{g+1})↑) : Any.t.{g+1}))) :=
                        { eq := by rw [HMaskStore1] }
                      _atomicRewriteT
                        (unfold SModTr.HoareCall; rw [HNoMemStoreSpecT])
                      cNormT
                      try unfold SModTr.triggerCall
                      try unfold itreeS.trigger
                      try unfold ITree.trigger
                      try unfold itreeS.vis
                      rw [SBRed.vis]
                      simp [HMaskStore1, SBRed.ret]
                      iapply (MemTactics.wsim_mem_store (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) (τ := τ)
                        (fl_s := sandbox_fnsemmap (Mod.fnsems
                          (StackMMod (Γ := Γ) («Σ» := «Σ») (α := α)
                            (β := β) (τ := τ) mn sp)))
                        (fl_t := sandbox_fnsemmap (Mod.fnsems
                          (StackIMod (Γ := Γ) («Σ» := «Σ») (α := α)
                            (β := β) (τ := τ) mn sp)))
                        (Ist := Ist STATE) (RR := _)
                        (ps := true) (pt := true)
                        (sp := sp) (b := blk) (ofs := 1)
                        (v := Vint 0) (v' := Vundef)
                        (k_s := _) (k_t := _)
                        (E1 := (↑N : CoPset)) (E2 := (↑N : CoPset))
                        (grel := ibot) (msk := CRIS.MemA.mask («Σ» := «Σ»))
                        (stackI_fl_tgt_lookup_mem_store (Γ := Γ) («Σ» := «Σ»)
                          (α := α) (β := β) (τ := τ) mn sp)
                        (stack_memA_mask_img («Σ» := «Σ»))) $$ Hval [-]
                      iintro Hval
                      cStepsT
                      iapply (wsim_yield_namespace_ir (Γ := Γ) (α := α)
                        (β := β) (τ := τ) N (g := ibot)
                        (msk_s := msk_scp CRIS.StackM.scopes msk_true)
                        (msk_t := CFilter.msk_filter_out (Helping.exports mn)
                          (msk_real (msk_scp CRIS.StackI.scopes msk_true)))
                        (sp_s := (∅ : specmap.{g+1} «Σ»))
                        (sp_t := (∅ : specmap.{g+1} «Σ»)))
                      · exact Iris.Std.lookup_empty
                      · exact Iris.Std.lookup_empty
                      · simp [CFilter.msk_filter_out, msk_real, msk_scp,
                          msk_true, subevent_call_cris_eq, SchHdr.yield,
                          fn_name, fnsig]
                        rw [bool_decide_eq_true]
                        exact sch_yield_not_mem_helping_exports mn
                      · isplitl [IST]
                        · iexact IST
                        · iintro IST
                          cStepsT
                          iapply (wsim_yield_namespace_src (Γ := Γ) (α := α)
                            (β := β) (N := some N)
                            (msk_s := msk_scp CRIS.StackM.scopes msk_true)
                            (sp_s := (∅ : specmap.{g+1} «Σ»)))
                          cNormS
                          letI : stackG.{g} «Σ» :=
                            subHG_stackG (Γ := Γ) («Σ» := «Σ»)
                              (inferInstance : stackG.{g} Γ.toGRA)
                          imod (own_alloc («Σ» := «Σ») (A := stackStateRA.{g})
                            (a := stackStateAuth ([] : List val.{g+1}) •
                              stackStateFrag ([] : List val.{g+1}))
                            stack_state_both_valid) as (γs) Hs
                          ieval (rewrite [own_op]) in Hs
                          icases Hs with ⟨HsAuth, HsFrag⟩
                          ihave HinvBody : GTermSem.t (β := β) nU.down
                              (syn_stack_inv (Γ := Γ) («Σ» := «Σ»)
                                (α := α) (β := β) (τ := τ) (n := nU.down)
                                N γs blk 0) $$ [HsAuth Hstack Hval]
                          · iapply (sl_red (β := β)
                              (syn_stack_inv (Γ := Γ) («Σ» := «Σ»)
                                (α := α) (β := β) (τ := τ) (n := nU.down)
                                N γs blk 0)
                              (stack_inv (Γ := Γ) («Σ» := «Σ») (α := α)
                                (β := β) (τ := τ) nU.down N γs blk 0)).mpr
                            iunfold stack_inv
                            iexists (Vint 0 : val.{g+1})
                            iexists (Vint 0 : val.{g+1})
                            iexists ([] : List val.{g+1})
                            isplitl [HsAuth]
                            · iexact HsAuth
                            · isplitl [Hstack]
                              · iexact Hstack
                              · isplitl []
                                · iunfold list_inv
                                  ipure_intro
                                  rfl
                                · isplitl [Hval]
                                  · ieval (simp)
                                    iexact Hval
                                  · ieval (simp [is_offer])
                                    ipure_intro
                                    trivial
                          ihave Halloc := stack_hinv_alloc (Γ := Γ)
                            («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                            (n := nU.down) N γs blk $$ HinvBody
                          imod Halloc as (γ) Hinv
                          iapply wsim_choose_src
                          iexists ((((Vptr (blk, (0 : Int)) : val.{g+1})↑) :
                            Any.t.{g+1}), (ULift.up () : StackUnitMeta.{g}))
                          cNormS
                          iapply wsim_unfold
                          iintro WINV
                          cStep
                          isplitl [WINV]
                          · iapply own_bupd_intro
                            iexact WINV
                          · isplitl [Hinv HsFrag]
                            · iexists (Vptr (blk, (0 : Int)) : val.{g+1})
                              iexists γs
                              isplitl []
                              · ipure_intro
                                rfl
                              · isplitl [Hinv]
                                · iunfold is_stack
                                  iexists blk
                                  iexists (0 : ptrofs)
                                  iexists γ
                                  isplitl []
                                  · ipure_intro
                                    rfl
                                  · iexact Hinv
                                · iunfold stack_content
                                  iexact HsFrag
                            · iunfold ist_with_eq
                              isplitl []
                              · ipure_intro
                                rfl
                              · iexact IST

end StackIM

end

end CRIS
