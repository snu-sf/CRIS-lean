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

/-! # Shared support for the elimination stack concrete-to-abstract proof

Lean port support for `concurrent/elimination_stack/StackIA*.v`.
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

namespace StackIMCommon

universe g
universe rs rt

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [SPropiProp.synG Γ α] [SPropBi.synG τ α] [STτ.t.{g+1} τ]
variable [memGS Γ.toGRA] [schGS Γ «Σ» α] [stackGS.{g} Γ.toGRA]

abbrev MemA (mn : String) (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CFilter.filter (Helping.exports mn)
    (CRIS.MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp)

abbrev SchI (mn : String) : Mod.t.{g+1} «Σ» := by
  letI : concGS «Σ» :=
    crisG_conc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
  exact CFilter.filter (Helping.exports mn)
    (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))

abbrev HelpingOn (mn : String) : Mod.t.{g+1} «Σ» := by
  letI : concGS «Σ» :=
    crisG_conc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
  letI : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ»)
      (inferInstance : helpingGS.{g} Γ.toGRA)
  exact CRIS.HelpingOn.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
    (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))

abbrev HelpingDummy (mn : String) : Mod.t.{g+1} «Σ» := by
  letI : concGS «Σ» :=
    crisG_conc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
  exact CRIS.HelpingDummy.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn

abbrev StackMMod (mn : String) (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  ((CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn ★
      HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn) ★
    MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp) ★
  SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn

abbrev StackIMod (mn : String) (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  ((CFilter.filter (Helping.exports mn)
      (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
      HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn) ★
    MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp) ★
  SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn

abbrev stackMemA_mask : emask.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.mask («Σ» := «Σ»)

abbrev stackMemA_alloc : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.alloc («Σ» := «Σ»)

abbrev stackMemA_load : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.load («Σ» := «Σ»)

abbrev stackMemA_store : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.store («Σ» := «Σ»)

abbrev stackMemA_cmp : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.cmp («Σ» := «Σ»)

abbrev stackMemA_cas : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.cas («Σ» := «Σ»)

abbrev stackM_new_stack_fnsem (mn : String) : mod_fnsem.{g+1} «Σ» :=
  (msk_scp CRIS.StackM.scopes msk_true,
    SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (none, CRIS.StackM.new_stack (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ)))

abbrev stackM_push_fnsem (mn : String) : mod_fnsem.{g+1} «Σ» :=
  (msk_scp CRIS.StackM.scopes msk_true,
    SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (none, CRIS.StackM.push (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn))

abbrev stackM_pop_fnsem (mn : String) : mod_fnsem.{g+1} «Σ» :=
  (msk_scp CRIS.StackM.scopes msk_true,
    SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (none, CRIS.StackM.pop (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn))

abbrev stackM_new_stack_body (mn : String) : fbody.{g+1} «Σ» :=
  SB.sandbox_body (stackM_new_stack_fnsem (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn)

abbrev stackM_push_body (mn : String) : fbody.{g+1} «Σ» :=
  SB.sandbox_body (stackM_push_fnsem (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn)

abbrev stackM_pop_body (mn : String) : fbody.{g+1} «Σ» :=
  SB.sandbox_body (stackM_pop_fnsem (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn)

abbrev stackI_new_stack_raw_fnsem : mod_fnsem.{g+1} «Σ» :=
  (msk_real (msk_scp CRIS.StackI.scopes msk_true),
    SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (none,
        cfunU (E := crisE.{g+1} «Σ») StackHdr.new_stack.{g+1}
          (CRIS.StackI.new_stack («Σ» := «Σ»))))

abbrev stackI_push_raw_fnsem : mod_fnsem.{g+1} «Σ» :=
  (msk_real (msk_scp CRIS.StackI.scopes msk_true),
    SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (none,
        cfunU (E := crisE.{g+1} «Σ») StackHdr.push.{g+1}
          (CRIS.StackI.push («Σ» := «Σ»))))

abbrev stackI_pop_raw_fnsem : mod_fnsem.{g+1} «Σ» :=
  (msk_real (msk_scp CRIS.StackI.scopes msk_true),
    SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (none,
        cfunU (E := crisE.{g+1} «Σ») StackHdr.pop.{g+1}
          (CRIS.StackI.pop («Σ» := «Σ»))))

abbrev stackI_filtered_fnsem (mn : String) (fnsem : mod_fnsem.{g+1} «Σ») :
    mod_fnsem.{g+1} «Σ» :=
  CFilter.filter_fnsem (Helping.exports mn) fnsem

abbrev stackI_new_stack_fnsem (mn : String) : mod_fnsem.{g+1} «Σ» :=
  stackI_filtered_fnsem mn
    (stackI_new_stack_raw_fnsem (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))

abbrev stackI_push_fnsem (mn : String) : mod_fnsem.{g+1} «Σ» :=
  stackI_filtered_fnsem mn
    (stackI_push_raw_fnsem (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))

abbrev stackI_pop_fnsem (mn : String) : mod_fnsem.{g+1} «Σ» :=
  stackI_filtered_fnsem mn
    (stackI_pop_raw_fnsem (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))

abbrev stackI_new_stack_body (mn : String) : fbody.{g+1} «Σ» :=
  SB.sandbox_body (stackI_new_stack_fnsem (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn)

abbrev stackI_push_body (mn : String) : fbody.{g+1} «Σ» :=
  SB.sandbox_body (stackI_push_fnsem (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn)

abbrev stackI_pop_body (mn : String) : fbody.{g+1} «Σ» :=
  SB.sandbox_body (stackI_pop_fnsem (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn)

abbrev helpingOn_run_fnsem (mn : String) : mod_fnsem.{g+1} «Σ» := by
  letI : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ»)
      (inferInstance : helpingGS.{g} Γ.toGRA)
  exact
    (msk_scp (CRIS.HelpingOn.scopes mn) msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (none,
          CRIS.HelpingOn.run (Γ := Γ) (α := α) (β := β) mn
            (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))))

abbrev helpingOn_run_body (mn : String) : fbody.{g+1} «Σ» :=
  SB.sandbox_body (helpingOn_run_fnsem (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn)

abbrev helpingOn_help_fnsem (mn : String) : mod_fnsem.{g+1} «Σ» := by
  letI : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ»)
      (inferInstance : helpingGS.{g} Γ.toGRA)
  exact
    (msk_scp (CRIS.HelpingOn.scopes mn) msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (none,
          CRIS.HelpingOn.help (Γ := Γ) (α := α) (β := β) mn
            (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))))

abbrev helpingOn_help_body (mn : String) : fbody.{g+1} «Σ» :=
  SB.sandbox_body (helpingOn_help_fnsem (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn)

public theorem stack_memA_mask_img [memGS «Σ»] :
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

public theorem mem_alloc_two_size :
    0 ≤ 8 * (2 : Int) ∧ 8 * (2 : Int) < modulus_64 := by
  unfold modulus_64 two_power_nat wordsize_64
  omega

public theorem mem_points_to_two_of_list [memGS «Σ»] (blk : mblock) :
    mem_points_to («Σ» := «Σ») (blk, 0) (DFrac.own (1 : Qp))
      [Vundef, Vundef] ⊢
    iprop(mem_points_to_singleton («Σ» := «Σ») (blk, 0) (DFrac.own (1 : Qp)) Vundef ∗
      mem_points_to_singleton («Σ» := «Σ») (blk, 1) (DFrac.own (1 : Qp)) Vundef) := by
  unfold mem_points_to
  dsimp only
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

public theorem list_inv_rep_comparable (l : List val.{g+1}) (rep : val.{g+1}) :
    ⊢@{iProp «Σ»} iprop(list_inv (Γ := Γ) («Σ» := «Σ») l rep -∗
      list_inv (Γ := Γ) («Σ» := «Σ») l rep ∗
      ⌜rep = Vint 0 ∨ ∃ b : mblock, ∃ ofs : ptrofs, rep = Vptr (b, ofs)⌝) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  iintro L
  cases l with
  | nil =>
      iunfold list_inv in L
      isimpl in L
      icases L with %HL
      subst rep
      isplitl []
      · iunfold list_inv
        isimpl
        ipure_intro
        rfl
      · ipure_intro
        exact Or.inl rfl
  | cons v l =>
      iunfold list_inv in L
      isimpl in L
      icases L with ⟨%b, %ofs, %rep', %q₀, %q₁, Hrep, Hpt, Hnext, R⟩
      ipure Hrep
      subst rep
      isplitl [Hpt Hnext R]
      · iunfold list_inv
        iexists b
        iexists ofs
        iexists rep'
        iexists q₀
        iexists q₁
        isplit
        · ipure_intro
          rfl
        · isplitl [Hpt]
          · iexact Hpt
          · isplitl [Hnext]
            · iexact Hnext
            · iexact R
      · ipure_intro
        exact Or.inr ⟨b, ofs, rfl⟩

public theorem list_inv_compare_preserve
    (rep : val.{g+1})
    (Hrep : rep = Vint 0 ∨ ∃ b : mblock, ∃ ofs : ptrofs, rep = Vptr (b, ofs))
    (l' : List val.{g+1}) (rep' : val.{g+1}) :
    ⊢@{iProp «Σ»} iprop(list_inv (Γ := Γ) («Σ» := «Σ») l' rep' -∗
      list_inv (Γ := Γ) («Σ» := «Σ») l' rep' ∗
      ∃ succ : Int, ⌜MemA.compare_val rep' rep = Vint succ⌝) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  iintro L'
  cases l' with
  | nil =>
      iunfold list_inv in L'
      isimpl in L'
      icases L' with %HL'
      subst rep'
      isplitl []
      · iunfold list_inv
        isimpl
        ipure_intro
        rfl
      · iexists (if rep = Vint 0 then 1 else 0)
        ipure_intro
        cases rep with
        | Vint z =>
            simp [MemA.compare_val, eq_comm]
        | Vptr bofs =>
            simp [MemA.compare_val]
        | Vundef =>
            rcases Hrep with h | h
            · cases h
            · rcases h with ⟨b, ofs, h⟩
              cases h
  | cons v' l' =>
      iunfold list_inv in L'
      isimpl in L'
      icases L' with ⟨%b, %ofs, %rep'', %q₀, %q₁, Hrep', Hpt, Hnext, R⟩
      ipure Hrep'
      subst rep'
      isplitl [Hpt Hnext R]
      · iunfold list_inv
        iexists b
        iexists ofs
        iexists rep''
        iexists q₀
        iexists q₁
        isplit
        · ipure_intro
          rfl
        · isplitl [Hpt]
          · iexact Hpt
          · isplitl [Hnext]
            · iexact Hnext
            · iexact R
      · iexists (if Vptr (b, ofs) = rep then 1 else 0)
        ipure_intro
        cases rep with
        | Vint z =>
            rcases Hrep with h | h
            · injection h with hz
              subst z
              simp [MemA.compare_val]
            · rcases h with ⟨b0, ofs0, h⟩
              cases h
        | Vptr bofs =>
            rcases bofs with ⟨b0, ofs0⟩
            by_cases hb : b = b0
            · subst b0
              by_cases ho : ofs = ofs0
              · subst ofs0
                simp [MemA.compare_val]
              · simp [MemA.compare_val, ho]
            · simp [MemA.compare_val, hb]
        | Vundef =>
            rcases Hrep with h | h
            · cases h
            · rcases h with ⟨b0, ofs0, h⟩
              cases h

public theorem compare_val_eq_of_one
    (rep' rep : val.{g+1})
    (Hrep' : rep' = Vint 0 ∨ ∃ b : mblock, ∃ ofs : ptrofs, rep' = Vptr (b, ofs))
    (Hrep : rep = Vint 0 ∨ ∃ b : mblock, ∃ ofs : ptrofs, rep = Vptr (b, ofs))
    (Hcmp : MemA.compare_val rep' rep = Vint 1) :
    rep' = rep := by
  rcases Hrep' with Hrep' | Hrep'
  · subst rep'
    rcases Hrep with Hrep | Hrep
    · exact Hrep.symm
    · rcases Hrep with ⟨b, ofs, Hrep⟩
      subst rep
      simp [MemA.compare_val] at Hcmp
  · rcases Hrep' with ⟨b', ofs', Hrep'⟩
    subst rep'
    rcases Hrep with Hrep | Hrep
    · subst rep
      simp [MemA.compare_val] at Hcmp
    · rcases Hrep with ⟨b, ofs, Hrep⟩
      subst rep
      by_cases hb : b' = b
      · subst b
        by_cases hofs : ofs' = ofs
        · subst ofs
          rfl
        · simp [MemA.compare_val, hofs] at Hcmp
      · simp [MemA.compare_val, hb] at Hcmp

public theorem compare_val_zero_or_one (rep' rep : val.{g+1}) (succ : Int)
    (Hcmp : MemA.compare_val rep' rep = Vint succ) :
    succ = 0 ∨ succ = 1 := by
  cases rep' with
  | Vint n' =>
      cases rep with
      | Vint n =>
          simp [MemA.compare_val] at Hcmp
          by_cases h : n' = n
          · simp [h] at Hcmp
            exact Or.inr (by omega)
          · simp [h] at Hcmp
            exact Or.inl (by omega)
      | Vptr bofs =>
          by_cases h : n' = 0
          · subst n'
            simp [MemA.compare_val] at Hcmp
            exact Or.inl (by omega)
          · simp [MemA.compare_val, h] at Hcmp
      | Vundef =>
          simp [MemA.compare_val] at Hcmp
  | Vptr bofs' =>
      cases rep with
      | Vint n =>
          by_cases h : n = 0
          · subst n
            simp [MemA.compare_val] at Hcmp
            exact Or.inl (by omega)
          · simp [MemA.compare_val, h] at Hcmp
      | Vptr bofs =>
          rcases bofs' with ⟨b', ofs'⟩
          rcases bofs with ⟨b, ofs⟩
          by_cases h : b' = b ∧ ofs' = ofs
          · simp [MemA.compare_val, h] at Hcmp
            exact Or.inr (by omega)
          · simp [MemA.compare_val, h] at Hcmp
            exact Or.inl (by omega)
      | Vundef =>
          simp [MemA.compare_val] at Hcmp
  | Vundef =>
      cases rep <;> simp [MemA.compare_val] at Hcmp

public theorem stack_state_both_valid :
    ✓ (stackStateAuth ([] : List val.{g+1}) • stackStateFrag ([] : List val.{g+1})) := by
  unfold stackStateAuth stackStateFrag
  exact Discrete.Auth.both_valid_2 (F := Iris.Discrete.PNat) trivial (Discrete.CMRA.inc_refl _)

public theorem stack_state_auth_frag_agree
    (γs : GName) (la lf : List val.{g+1}) :
    letI : stackG.{g} «Σ» :=
      subHG_stackG (Γ := Γ) («Σ» := «Σ») (inferInstance : stackG.{g} Γ.toGRA);
    ⊢@{iProp «Σ»} iprop(own γs (stackStateAuth la) -∗
      stack_content (Γ := Γ) («Σ» := «Σ») γs lf -∗ ⌜lf = la⌝) := by
  letI : stackG.{g} «Σ» :=
    subHG_stackG (Γ := Γ) («Σ» := «Σ») (inferInstance : stackG.{g} Γ.toGRA)
  unfold stack_content
  iintro Hauth
  iintro Hfrag
  ihave %Hvalid := (own_valid_2 («Σ» := «Σ») (A := stackStateRA.{g})
    γs (stackStateAuth la) (stackStateFrag lf)) $$ [Hauth Hfrag]
  · isplitl [Hauth]
    · iexact Hauth
    · iexact Hfrag
  unfold stackStateAuth stackStateFrag at Hvalid
  have Hinc := (Discrete.Auth.both_valid (F := Iris.Discrete.PNat)
    (A := Option (Excl (List val.{g+1})))).mp Hvalid |>.1
  ipure_intro
  exact Excl.excl_inc_iff.mp Hinc

public instance combine_sep_gives_stack_state_auth_content
    (γs : GName) (la lf : List val.{g+1}) :
    Iris.ProofMode.CombineSepGives
      (@own «Σ» stackStateRA.{g} inferInstance
        ((subHG_stackG (Γ := Γ) («Σ» := «Σ»)
          (inferInstance : stackG.{g} Γ.toGRA)).stack_stateG)
        γs (stackStateAuth la) : iProp «Σ»)
      (stack_content (Γ := Γ) («Σ» := «Σ») γs lf)
      (iprop(⌜lf = la⌝) : iProp «Σ») where
  combine_sep_gives := by
    letI : stackG.{g} «Σ» :=
      subHG_stackG (Γ := Γ) («Σ» := «Σ») (inferInstance : stackG.{g} Γ.toGRA)
    iintro H
    icases H with ⟨Hauth, Hfrag⟩
    iapply persistently_pure.2
    iapply (stack_state_auth_frag_agree (Γ := Γ) («Σ» := «Σ») γs la lf) $$
      Hauth Hfrag

public theorem stack_state_push_update (γs : GName) (l : List val.{g+1}) (v : val.{g+1}) :
    letI : stackG.{g} «Σ» :=
      subHG_stackG (Γ := Γ) («Σ» := «Σ») (inferInstance : stackG.{g} Γ.toGRA)
    iprop(own γs (stackStateAuth l) ∗
      stack_content (Γ := Γ) («Σ» := «Σ») γs l : iProp «Σ») ⊢
      iprop(|==> (own γs (stackStateAuth (v :: l)) ∗
        stack_content (Γ := Γ) («Σ» := «Σ») γs (v :: l))) := by
  letI : stackG.{g} «Σ» :=
    subHG_stackG (Γ := Γ) («Σ» := «Σ») (inferInstance : stackG.{g} Γ.toGRA)
  have UPD :
      stackStateAuth l • stackStateFrag l ~~>₀
        stackStateAuth (v :: l) • stackStateFrag (v :: l) := by
    unfold stackStateAuth stackStateFrag
    apply ulift_update
    apply Discrete.Auth.auth_update
    apply Discrete.LocalUpdate.option
    exact Discrete.LocalUpdate.exclusive (x := Excl.excl l) (y := Excl.excl l)
      (x' := Excl.excl (v :: l)) trivial
  unfold stack_content
  rw [show (iprop(|==>
          (own γs (stackStateAuth (v :: l)) ∗ own γs (stackStateFrag (v :: l)))) :
          iProp «Σ») =
        iprop(|==> own γs (stackStateAuth (v :: l) • stackStateFrag (v :: l))) from by
        rw [own_op]]
  exact own_update_2 (A := stackStateRA.{g}) γs UPD

public theorem stack_hinv_alloc [memGS «Σ»]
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

public theorem offer_hinv_alloc [memGS «Σ»]
    (n : level) (N : Namespace) (γo : GName) (offer : mblock × ptrofs)
    (rid : Nat) (v : val.{g+1}) (γ : GName) (Ew E : CoPset)
    (Hsub : nclose (offerN N) ⊆ Ew) :
    GTermSem.t (β := β) n
        (syn_offer_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (n := n) N γo offer rid v γ) ⊢
      iprop(=|n+1,Ew|={E,E}=> ∃ γi : GName,
        hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α)
          (offerN N) γi
          (syn_offer_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) (n := n) N γo offer rid v γ)) := by
  exact hinv_alloc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (P := syn_offer_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) (n := n) N γo offer rid v γ)
    (Ew := Ew) (E := E) (N := offerN N) Hsub

public theorem offer_inv_state_one (n : level) (N : Namespace) (γo : GName)
    (offer : mblock × ptrofs) (rid : Nat) (v : val.{g+1}) (γ : GName) :
    letI : memGS «Σ» :=
      subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
    letI : helpingGS.{g} «Σ» :=
      subHG_helpingGS (Γ := Γ) («Σ» := «Σ»)
        (inferInstance : helpingGS.{g} Γ.toGRA)
    iprop(mem_points_to_singleton («Σ» := «Σ») (offer.1, offer.2 + 1)
          (DFrac.own (1 : Qp)) (Vint 1) ∗
        HelpDone (hhelp := inferInstance) rid (stack_help_ret_sany Vundef)) ⊢
      GTermSem.t (β := β) n
        (syn_offer_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (n := n) N γo offer rid v γ) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  letI : stackG.{g} «Σ» :=
    subHG_stackG (Γ := Γ) («Σ» := «Σ») (inferInstance : stackG.{g} Γ.toGRA)
  letI : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ»)
      (inferInstance : helpingGS.{g} Γ.toGRA)
  iintro H
  icases H with ⟨Hofferst, Hdone⟩
  iapply (sl_red (β := β)
    (syn_offer_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
      (n := n) N γo offer rid v γ)
    (offer_inv (Γ := Γ) («Σ» := «Σ») N γo offer rid v γ)).mpr
  iunfold offer_inv
  iexists (1 : Int)
  isplitl [Hofferst]
  · iexact Hofferst
  · ieval (simp)
    iexact Hdone

public theorem offer_inv_state_two (n : level) (N : Namespace) (γo : GName)
    (offer : mblock × ptrofs) (rid : Nat) (v : val.{g+1}) (γ : GName) :
    letI : memGS «Σ» :=
      subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
    letI : stackG.{g} «Σ» :=
      subHG_stackG (Γ := Γ) («Σ» := «Σ») (inferInstance : stackG.{g} Γ.toGRA)
    iprop(mem_points_to_singleton («Σ» := «Σ») (offer.1, offer.2 + 1)
          (DFrac.own (1 : Qp)) (Vint 2) ∗
        own γo stackToken) ⊢
      GTermSem.t (β := β) n
        (syn_offer_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (n := n) N γo offer rid v γ) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  letI : stackG.{g} «Σ» :=
    subHG_stackG (Γ := Γ) («Σ» := «Σ») (inferInstance : stackG.{g} Γ.toGRA)
  letI : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ»)
      (inferInstance : helpingGS.{g} Γ.toGRA)
  iintro H
  icases H with ⟨Hofferst, Htoken⟩
  iapply (sl_red (β := β)
    (syn_offer_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
      (n := n) N γo offer rid v γ)
    (offer_inv (Γ := Γ) («Σ» := «Σ») N γo offer rid v γ)).mpr
  iunfold offer_inv
  iexists (2 : Int)
  isplitl [Hofferst]
  · iexact Hofferst
  · ieval (simp)
    iexact Htoken

public theorem stack_token_exclusive (γo : GName) :
    letI : stackG.{g} «Σ» :=
      subHG_stackG (Γ := Γ) («Σ» := «Σ») (inferInstance : stackG.{g} Γ.toGRA)
    iprop(own γo stackToken ∗ own γo stackToken : iProp «Σ») ⊢ iprop(False) := by
  letI : stackG.{g} «Σ» :=
    subHG_stackG (Γ := Γ) («Σ» := «Σ») (inferInstance : stackG.{g} Γ.toGRA)
  iintro H
  icases H with ⟨Htok1, Htok2⟩
  ihave %Hbad := (own_valid_2 («Σ» := «Σ») (A := stackTokRA.{g})
    γo stackToken stackToken) $$ [Htok1 Htok2]
  · isplitl [Htok1]
    · iexact Htok1
    · iexact Htok2
  have hFalse : False := by
    have hbad' :
        ✓ ((Excl.excl (α := Unit) ()) • (Excl.excl (α := Unit) ())) := by
      exact Hbad
    exact Discrete.CMRA.exclusive_l
      (x := Excl.excl (α := Unit) ()) (Excl.excl (α := Unit) ()) hbad'
  exact False.elim hFalse

/- The pre-HEAD simulation state threaded `mstateT` through `IstHelp_gen`.
HEAD uses `IstHelp` over the current `IstEq` proposition directly, so this
obsolete compatibility proof is intentionally kept out of the Lean surface. -/
/-
public theorem IstHelp_gen_acc_ownE [hhelp : helpingGS.{g} «Σ»]
    (Ist : ist_type.{g+1} «Σ») (mn : String)
    (E Enew : CoPset) (st_s st_t : mstateT.{g+1}) :
    (IstHelp_gen (hhelp := hhelp) Ist mn E st_s st_t : iProp «Σ») ⊢
      iprop(hinv_ownE (hhelp := hhelp) E ∗
        (hinv_ownE (hhelp := hhelp) Enew -∗
          IstHelp_gen (hhelp := hhelp) Ist mn Enew st_s st_t)) := by
  iintro HIST
  iunfold IstHelp_gen, IstProd, IstSB, IstEq in HIST
  icases HIST as (st_srcL st_tgtL st_srcR st_tgtR) HIST
  icases HIST with ⟨Hstates, Hparts⟩
  icases Hparts with ⟨HSB, HEq⟩
  icases HSB with ⟨Hscope, Hpayload⟩
  icases Hpayload with ⟨HE, Hrest⟩
  icases Hrest as (st_s2 m) Hrest
  icases Hrest with ⟨Hsrc, Howned⟩
  icases Howned with ⟨Hauth, HISTrest⟩
  isplitl [HE]
  · iexact HE
  · iintro HE'
    iunfold IstHelp_gen, IstProd, IstSB, IstEq
    iexists st_srcL
    iexists st_tgtL
    iexists st_srcR
    iexists st_tgtR
    isplitl [Hstates]
    · iexact Hstates
    · isplitl [Hscope HE' Hauth HISTrest Hsrc]
      · isplitl [Hscope]
        · iexact Hscope
        · isplitl [HE']
          · iexact HE'
          · iexists st_s2
            iexists m
            isplitl [Hsrc]
            · iexact Hsrc
            · isplitl [Hauth]
              · iexact Hauth
              · iexact HISTrest
      · iexact HEq
-/

public theorem sandbox_trigger_pass
    {E : iEvent.{g+1}} [E -< crisE.{g+1} «Σ»]
    (msk : emask.{g+1} «Σ») {X : Type (g+2)} (ev : E X)
    [h : CMaskPass msk (subevent (E := E) (F := crisE.{g+1} «Σ») X ev)] :
    SB.sandbox msk (trigger (E := E) (F := crisE.{g+1} «Σ») X ev) =
      trigger (E := E) (F := crisE.{g+1} «Σ») X ev := by
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  have Hpass :
      (msk X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev) ||
        SB.msk_default X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev)) = true :=
    h.eq
  cases Hmask :
      (msk X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev) ||
        SB.msk_default X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev))
  · simp [Hmask] at Hpass
  · simp [SBRed.ret]

/- Obsolete pre-HEAD state-pair wrappers.  Current proofs use the `IntoAcc`
instance for `hinv` and the state-free `wsim` API, exactly as Rocq HEAD does. -/
/-
public theorem wsim_hinv_acc_raw {n : level}
    (fl_src fl_tgt : GMap fname (Option (fbody.{g+1} «Σ»)))
    (Ist : ist_type.{g+1} «Σ») (mn : String)
    (Rs : Type rs) (Rt : Type rt) (RR : retr_type.{g+1,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool) (st_src st_tgt : mstateT.{g+1})
    (i_src : itree (crisE.{g+1} «Σ») Rs)
    (i_tgt : itree (crisE.{g+1} «Σ») Rt)
    (Ew E F : CoPset) (grel : isim_rel.{g+1,rs,rt} «Σ»)
    (N : Namespace) (γ : GName) (p : GTerm.t α n)
    (HN_E : (↑N : CoPset) ⊆ E) (HN_F : (↑N : CoPset) ⊆ F)
    (HE_Ew : E ⊆ Ew) :
    iprop(
      hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) N γ p ∗
      IstHelp_gen (hhelp := subHG_helpingGS
        (inferInstance : helpingGS.{g} Γ.toGRA)) Ist mn F st_src st_tgt ∗
      (GTermSem.t (β := β) n p -∗
        hinv_ownE (hhelp := subHG_helpingGS
          (inferInstance : helpingGS.{g} Γ.toGRA)) (F \ (↑N : CoPset)) -∗
        (hinv_ownE (hhelp := subHG_helpingGS
            (inferInstance : helpingGS.{g} Γ.toGRA)) (F \ (↑N : CoPset)) -∗
          IstHelp_gen (hhelp := subHG_helpingGS
            (inferInstance : helpingGS.{g} Γ.toGRA)) Ist mn
            (F \ (↑N : CoPset)) st_src st_tgt) -∗
        ((GTermSem.t (β := β) n p -∗
            hinv_ownE (hhelp := subHG_helpingGS
              (inferInstance : helpingGS.{g} Γ.toGRA)) (F \ (↑N : CoPset)) -∗
            =|n + 1,Ew|={E \ (↑N : CoPset),E}=>
              hinv_ownE (hhelp := subHG_helpingGS
                (inferInstance : helpingGS.{g} Γ.toGRA)) F) ∧
          =|n + 1,Ew|={E \ (↑N : CoPset),E}=>
            GTermSem.t (β := β) n p -∗
              hinv_ownE (hhelp := subHG_helpingGS
                (inferInstance : helpingGS.{g} Γ.toGRA)) (F \ (↑N : CoPset)) -∗
              =|n + 1,Ew|={E,E}=>
                hinv_ownE (hhelp := subHG_helpingGS
                  (inferInstance : helpingGS.{g} Γ.toGRA)) F) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt
          (IstHelp_gen (hhelp := subHG_helpingGS
            (inferInstance : helpingGS.{g} Γ.toGRA)) Ist mn F)
          (Ew, E \ (↑N : CoPset)) grel Rs Rt RR ps pt
          (st_src, i_src) (st_tgt, i_tgt))) ⊢
      wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt
        (IstHelp_gen (hhelp := subHG_helpingGS
          (inferInstance : helpingGS.{g} Γ.toGRA)) Ist mn F)
        (Ew, E) grel Rs Rt RR ps pt (st_src, i_src) (st_tgt, i_tgt) := by
  letI : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ»)
      (inferInstance : helpingGS.{g} Γ.toGRA)
  iintro H
  icases H with ⟨Hinv, Hrest⟩
  icases Hrest with ⟨HIST, HK⟩
  iapply (wsim_fupd (Γ := Γ) (α := α) (β := β)
    (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := IstHelp_gen (hhelp := inferInstance) Ist mn F)
    (Rs := Rs) (Rt := Rt) (RR := RR) (ps := ps) (pt := pt)
    (st_src := st_src) (st_tgt := st_tgt) (i_src := i_src) (i_tgt := i_tgt)
    (m := n + 1) (Ew := Ew) (E1 := E \ (↑N : CoPset)) (E2 := E)
    (grel := grel))
  icases (IstHelp_gen_acc_ownE (hhelp := inferInstance) Ist mn F
    (F \ (↑N : CoPset)) st_src st_tgt) $$ HIST with ⟨HEown, Hrebuild⟩
  ihave Hacc := (hinv_acc (Γ := Γ) («Σ» := «Σ») (τ := τ)
    (α := α) (β := β) (Ew := Ew) (E := E) (F := F)
    (N := N) (γ := γ) (P := p) HN_E HN_F HE_Ew) $$ Hinv
  ihave Hopened := Hacc $$ HEown
  let openedBody : iProp «Σ» := iprop(GTermSem.t (β := β) n p ∗
    hinv_ownE (hhelp := inferInstance) (F \ (↑N : CoPset)) ∗
    ((GTermSem.t (β := β) n p -∗
        hinv_ownE (hhelp := inferInstance) (F \ (↑N : CoPset)) -∗
        =|n + 1,Ew|={E \ (↑N : CoPset),E}=>
          hinv_ownE (hhelp := inferInstance) F) ∧
      =|n + 1,Ew|={E \ (↑N : CoPset),E}=>
        GTermSem.t (β := β) n p -∗
          hinv_ownE (hhelp := inferInstance) (F \ (↑N : CoPset)) -∗
          =|n + 1,Ew|={E,E}=> hinv_ownE (hhelp := inferInstance) F))
  let rebuildProp : iProp «Σ» := iprop(
    hinv_ownE (hhelp := inferInstance) (F \ (↑N : CoPset)) -∗
      IstHelp_gen (hhelp := inferInstance) Ist mn
        (F \ (↑N : CoPset)) st_src st_tgt)
  let contProp : iProp «Σ» := iprop(
    GTermSem.t (β := β) n p -∗
      hinv_ownE (hhelp := inferInstance) (F \ (↑N : CoPset)) -∗
      (hinv_ownE (hhelp := inferInstance) (F \ (↑N : CoPset)) -∗
        IstHelp_gen (hhelp := inferInstance) Ist mn
          (F \ (↑N : CoPset)) st_src st_tgt) -∗
      ((GTermSem.t (β := β) n p -∗
          hinv_ownE (hhelp := inferInstance) (F \ (↑N : CoPset)) -∗
          =|n + 1,Ew|={E \ (↑N : CoPset),E}=>
            hinv_ownE (hhelp := inferInstance) F) ∧
        =|n + 1,Ew|={E \ (↑N : CoPset),E}=>
          GTermSem.t (β := β) n p -∗
            hinv_ownE (hhelp := inferInstance) (F \ (↑N : CoPset)) -∗
            =|n + 1,Ew|={E,E}=>
              hinv_ownE (hhelp := inferInstance) F) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt
        (IstHelp_gen (hhelp := inferInstance) Ist mn F)
        (Ew, E \ (↑N : CoPset)) grel Rs Rt RR ps pt
        (st_src, i_src) (st_tgt, i_tgt))
  iapply (uPred_fupd_mono (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (n + 1) Ew E (E \ (↑N : CoPset))
    (iprop(openedBody ∗ rebuildProp ∗ contProp) : iProp «Σ»)
    (wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt
      (IstHelp_gen (hhelp := inferInstance) Ist mn F)
      (Ew, E \ (↑N : CoPset)) grel Rs Rt RR ps pt
      (st_src, i_src) (st_tgt, i_tgt)))
  · iintro HopenedFramed
    icases HopenedFramed with ⟨HopenedBody, HframedRest⟩
    icases HframedRest with ⟨HrebuildDiff, HKcont⟩
    icases HopenedBody with ⟨HPsem, HopenedRest⟩
    icases HopenedRest with ⟨HEdiff, Hclose⟩
    ihave HKcont := HKcont $$ HPsem
    ihave HKcont := HKcont $$ HEdiff
    ihave HKcont := HKcont $$ HrebuildDiff
    ihave HKcont := HKcont $$ Hclose
    iexact HKcont
  · iapply (uPred_fupd_frame_r (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (n + 1) Ew E (E \ (↑N : CoPset)) openedBody
      (iprop(rebuildProp ∗ contProp) : iProp «Σ»))
    isplitl [Hopened]
    · iexact Hopened
    · isplitl [Hrebuild]
      · iexact Hrebuild
      · iexact HK

public theorem wsim_hinv_close_raw {n : level}
    (fl_src fl_tgt : GMap fname (Option (fbody.{g+1} «Σ»)))
    (Ist : ist_type.{g+1} «Σ») (mn : String)
    (Rs : Type rs) (Rt : Type rt) (RR : retr_type.{g+1,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool) (st_src st_tgt : mstateT.{g+1})
    (i_src : itree (crisE.{g+1} «Σ») Rs)
    (i_tgt : itree (crisE.{g+1} «Σ») Rt)
    (Ew E F : CoPset) (grel : isim_rel.{g+1,rs,rt} «Σ»)
    (N : Namespace) (p : GTerm.t α n) :
    iprop(
      GTermSem.t (β := β) n p ∗
      hinv_ownE (hhelp := subHG_helpingGS
        (inferInstance : helpingGS.{g} Γ.toGRA)) (F \ (↑N : CoPset)) ∗
      (hinv_ownE (hhelp := subHG_helpingGS
          (inferInstance : helpingGS.{g} Γ.toGRA)) (F \ (↑N : CoPset)) -∗
        IstHelp_gen (hhelp := subHG_helpingGS
          (inferInstance : helpingGS.{g} Γ.toGRA)) Ist mn
          (F \ (↑N : CoPset)) st_src st_tgt) ∗
      ((GTermSem.t (β := β) n p -∗
          hinv_ownE (hhelp := subHG_helpingGS
            (inferInstance : helpingGS.{g} Γ.toGRA)) (F \ (↑N : CoPset)) -∗
          =|n + 1,Ew|={E \ (↑N : CoPset),E}=>
            hinv_ownE (hhelp := subHG_helpingGS
              (inferInstance : helpingGS.{g} Γ.toGRA)) F) ∧
        =|n + 1,Ew|={E \ (↑N : CoPset),E}=>
          GTermSem.t (β := β) n p -∗
            hinv_ownE (hhelp := subHG_helpingGS
              (inferInstance : helpingGS.{g} Γ.toGRA)) (F \ (↑N : CoPset)) -∗
            =|n + 1,Ew|={E,E}=>
              hinv_ownE (hhelp := subHG_helpingGS
                (inferInstance : helpingGS.{g} Γ.toGRA)) F) ∗
      (IstHelp_gen (hhelp := subHG_helpingGS
          (inferInstance : helpingGS.{g} Γ.toGRA)) Ist mn F st_src st_tgt -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt
          (IstHelp_gen (hhelp := subHG_helpingGS
            (inferInstance : helpingGS.{g} Γ.toGRA)) Ist mn F)
          (Ew, E) grel Rs Rt RR ps pt
          (st_src, i_src) (st_tgt, i_tgt))) ⊢
      wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt
        (IstHelp_gen (hhelp := subHG_helpingGS
          (inferInstance : helpingGS.{g} Γ.toGRA)) Ist mn F)
        (Ew, E \ (↑N : CoPset)) grel Rs Rt RR ps pt
        (st_src, i_src) (st_tgt, i_tgt) := by
  letI : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ»)
      (inferInstance : helpingGS.{g} Γ.toGRA)
  iintro H
  icases H with ⟨Hbody, H⟩
  icases H with ⟨HEdiff, H⟩
  icases H with ⟨HrebuildDiff, H⟩
  icases H with ⟨Hclose, HK⟩
  iapply (wsim_fupd (Γ := Γ) (α := α) (β := β)
    (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := IstHelp_gen (hhelp := inferInstance) Ist mn F)
    (Rs := Rs) (Rt := Rt) (RR := RR) (ps := ps) (pt := pt)
    (st_src := st_src) (st_tgt := st_tgt) (i_src := i_src) (i_tgt := i_tgt)
    (m := n + 1) (Ew := Ew) (E1 := E) (E2 := E \ (↑N : CoPset))
    (grel := grel))
  ihave Hclose1 :
      (iprop(GTermSem.t (β := β) n p -∗
        hinv_ownE (hhelp := inferInstance) (F \ (↑N : CoPset)) -∗
        =|n + 1,Ew|={E \ (↑N : CoPset),E}=>
          hinv_ownE (hhelp := inferInstance) F) : iProp «Σ») $$ [Hclose]
  · iapply BI.and_elim_l
    iexact Hclose
  ihave HISTdiff := HrebuildDiff $$ HEdiff
  icases (IstHelp_gen_acc_ownE (hhelp := inferInstance) Ist mn
      (F \ (↑N : CoPset)) F st_src st_tgt) $$ HISTdiff with
    ⟨HEdiffClose, HrebuildFull⟩
  ihave Hupd := Hclose1 $$ Hbody
  ihave Hupd := Hupd $$ HEdiffClose
  let rebuildProp : iProp «Σ» := iprop(
    hinv_ownE (hhelp := inferInstance) F -∗
      IstHelp_gen (hhelp := inferInstance) Ist mn F st_src st_tgt)
  let contProp : iProp «Σ» := iprop(
    IstHelp_gen (hhelp := inferInstance) Ist mn F st_src st_tgt -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt
        (IstHelp_gen (hhelp := inferInstance) Ist mn F)
        (Ew, E) grel Rs Rt RR ps pt
        (st_src, i_src) (st_tgt, i_tgt))
  iapply (uPred_fupd_mono (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (n + 1) Ew (E \ (↑N : CoPset)) E
    (iprop(hinv_ownE (hhelp := inferInstance) F ∗ rebuildProp ∗ contProp) :
      iProp «Σ»)
    (wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt
      (IstHelp_gen (hhelp := inferInstance) Ist mn F)
      (Ew, E) grel Rs Rt RR ps pt
      (st_src, i_src) (st_tgt, i_tgt)))
  · iintro Hclosed
    icases Hclosed with ⟨HEF, Hrest⟩
    icases Hrest with ⟨HrebuildClosed, HKClosed⟩
    ihave HIST := HrebuildClosed $$ HEF
    iapply HKClosed
    iexact HIST
  · iapply (uPred_fupd_frame_r (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (n + 1) Ew (E \ (↑N : CoPset)) E
      (hinv_ownE (hhelp := inferInstance) F)
      (iprop(rebuildProp ∗ contProp) : iProp «Σ»))
    isplitl [Hupd]
    · iexact Hupd
    · isplitl [HrebuildFull]
      · iexact HrebuildFull
      · iexact HK
-/

theorem stackM_fnsems_lookup_new_stack (mn : String) :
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

theorem stackM_fnsems_lookup_push (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name StackHdr.push.{g+1})) =
      some (some (stackM_push_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  dsimp [CRIS.StackM.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackM.Mod, CRIS.StackM.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

theorem stackM_fnsems_lookup_pop (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name StackHdr.pop.{g+1})) =
      some (some (stackM_pop_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  dsimp [CRIS.StackM.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackM.Mod, CRIS.StackM.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

theorem stackI_fnsems_lookup_new_stack :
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
  simp [SMod.fnsem_to_mod, stackI_new_stack_raw_fnsem]

theorem stackI_fnsems_lookup_push :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name StackHdr.push.{g+1})) =
      some (some (stackI_push_raw_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))) := by
  dsimp [CRIS.StackI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackI.Mod, CRIS.StackI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod, stackI_push_raw_fnsem]

theorem stackI_fnsems_lookup_pop :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name StackHdr.pop.{g+1})) =
      some (some (stackI_pop_raw_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))) := by
  dsimp [CRIS.StackI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackI.Mod, CRIS.StackI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod, stackI_pop_raw_fnsem]

theorem stackI_filtered_lookup_of_lookup (mn : String)
    {fno : fname} {fnsem : mod_fnsem.{g+1} «Σ»}
    (Hbase :
      PartialMap.get?
        (Mod.fnsems (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ))) fno = some (some fnsem)) :
    PartialMap.get?
        (Mod.fnsems (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ)))) fno =
      some (some (CFilter.filter_fnsem (Helping.exports mn) fnsem)) := by
  unfold CFilter.filter Mod.fnsems
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  simpa [PartialMap.get?] using congrArg (Option.map (Option.map
    (CFilter.filter_fnsem (Helping.exports mn)))) Hbase

theorem stackI_filtered_fnsems_lookup_new_stack (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ))))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) =
      some (some (stackI_new_stack_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  simpa [stackI_new_stack_fnsem, stackI_filtered_fnsem] using
    stackI_filtered_lookup_of_lookup (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn
      (stackI_fnsems_lookup_new_stack (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))

theorem stackI_filtered_fnsems_lookup_push (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ))))
        (fname.funid (fn_name StackHdr.push.{g+1})) =
      some (some (stackI_push_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  simpa [stackI_push_fnsem, stackI_filtered_fnsem] using
    stackI_filtered_lookup_of_lookup (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn
      (stackI_fnsems_lookup_push (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))

theorem stackI_filtered_fnsems_lookup_pop (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ))))
        (fname.funid (fn_name StackHdr.pop.{g+1})) =
      some (some (stackI_pop_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  simpa [stackI_pop_fnsem, stackI_filtered_fnsem] using
    stackI_filtered_lookup_of_lookup (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn
      (stackI_fnsems_lookup_pop (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))

theorem stackI_fnsems_lookup_mem_none
    (hdr : fnsig_t (List val.{g+1}) val.{g+1})
    (Hnew : fname.funid (fn_name hdr) ≠
        fname.funid (fn_name StackHdr.new_stack.{g+1}))
    (Hpush : fname.funid (fn_name hdr) ≠
        fname.funid (fn_name StackHdr.push.{g+1}))
    (Hpop : fname.funid (fn_name hdr) ≠
        fname.funid (fn_name StackHdr.pop.{g+1})) :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name hdr)) = none := by
  dsimp [CRIS.StackI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackI.Mod, CRIS.StackI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (Ne.symm Hnew)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (Ne.symm Hpush)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (Ne.symm Hpop)]
  simp [PartialMap.ofList, PartialMap.get?]

theorem stackI_fnsems_lookup_mem_alloc_none :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name MemHdr.alloc.{g+1})) = none := by
  exact stackI_fnsems_lookup_mem_none (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) MemHdr.alloc (by decide) (by decide) (by decide)

theorem stackI_fnsems_lookup_mem_load_none :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name MemHdr.load.{g+1})) = none := by
  exact stackI_fnsems_lookup_mem_none (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) MemHdr.load (by decide) (by decide) (by decide)

theorem stackI_fnsems_lookup_mem_store_none :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name MemHdr.store.{g+1})) = none := by
  exact stackI_fnsems_lookup_mem_none (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) MemHdr.store (by decide) (by decide) (by decide)

theorem stackI_fnsems_lookup_mem_cmp_none :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name MemHdr.cmp.{g+1})) = none := by
  exact stackI_fnsems_lookup_mem_none (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) MemHdr.cmp (by decide) (by decide) (by decide)

theorem stackI_fnsems_lookup_mem_cas_none :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name MemHdr.cas.{g+1})) = none := by
  exact stackI_fnsems_lookup_mem_none (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) MemHdr.cas (by decide) (by decide) (by decide)

theorem stackI_filtered_fnsems_lookup_none_of_base (mn : String)
    {fno : fname}
    (Hbase :
      PartialMap.get?
        (Mod.fnsems (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ))) fno = none) :
    PartialMap.get?
        (Mod.fnsems (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ)))) fno = none := by
  unfold CFilter.filter Mod.fnsems
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  simpa [PartialMap.get?] using Hbase

theorem stackI_filtered_fnsems_lookup_mem_alloc_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ))))
        (fname.funid (fn_name MemHdr.alloc.{g+1})) = none := by
  exact stackI_filtered_fnsems_lookup_none_of_base (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn
    (stackI_fnsems_lookup_mem_alloc_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ))

theorem stackI_filtered_fnsems_lookup_mem_load_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ))))
        (fname.funid (fn_name MemHdr.load.{g+1})) = none := by
  exact stackI_filtered_fnsems_lookup_none_of_base (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn
    (stackI_fnsems_lookup_mem_load_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ))

theorem stackI_filtered_fnsems_lookup_mem_store_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ))))
        (fname.funid (fn_name MemHdr.store.{g+1})) = none := by
  exact stackI_filtered_fnsems_lookup_none_of_base (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn
    (stackI_fnsems_lookup_mem_store_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ))

theorem stackI_filtered_fnsems_lookup_mem_cmp_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ))))
        (fname.funid (fn_name MemHdr.cmp.{g+1})) = none := by
  exact stackI_filtered_fnsems_lookup_none_of_base (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn
    (stackI_fnsems_lookup_mem_cmp_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ))

theorem stackI_filtered_fnsems_lookup_mem_cas_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ))))
        (fname.funid (fn_name MemHdr.cas.{g+1})) = none := by
  exact stackI_filtered_fnsems_lookup_none_of_base (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn
    (stackI_fnsems_lookup_mem_cas_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ))

theorem memA_fnsems_lookup_alloc (mn : String) (sp : specmap.{g+1} «Σ») :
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

theorem memA_fnsems_lookup_load (mn : String) (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn sp))
        (fname.funid (fn_name MemHdr.load.{g+1})) =
      some (some (CRIS.MemA.mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (stackMemA_load (Γ := Γ) («Σ» := «Σ»))),
            fbody_trivial))) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  change PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (CRIS.MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp)))
      (fname.funid (fn_name MemHdr.load.{g+1})) = _
  rw [CRIS.MemA.filter_helping (Γ := Γ) (α := α) (β := β) (τ := τ) mn sp]
  dsimp [CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems, stackMemA_load]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

theorem memA_fnsems_lookup_store (mn : String) (sp : specmap.{g+1} «Σ») :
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

theorem memA_fnsems_lookup_cmp (mn : String) (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn sp))
        (fname.funid (fn_name MemHdr.cmp.{g+1})) =
      some (some (CRIS.MemA.mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (stackMemA_cmp (Γ := Γ) («Σ» := «Σ»))),
            fbody_trivial))) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  change PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (CRIS.MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp)))
      (fname.funid (fn_name MemHdr.cmp.{g+1})) = _
  rw [CRIS.MemA.filter_helping (Γ := Γ) (α := α) (β := β) (τ := τ) mn sp]
  dsimp [CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems, stackMemA_cmp]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

theorem memA_fnsems_lookup_cas (mn : String) (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn sp))
        (fname.funid (fn_name MemHdr.cas.{g+1})) =
      some (some (CRIS.MemA.mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (stackMemA_cas (Γ := Γ) («Σ» := «Σ»))),
            fbody_trivial))) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  change PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (CRIS.MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp)))
      (fname.funid (fn_name MemHdr.cas.{g+1})) = _
  rw [CRIS.MemA.filter_helping (Γ := Γ) (α := α) (β := β) (τ := τ) mn sp]
  dsimp [CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems, stackMemA_cas]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

theorem string_toList_ne_of_simp {a b : String}
    (h : a.toList ≠ b.toList) : a ≠ b := by
  intro hs
  exact h (congrArg String.toList hs)

theorem helping_help_ne_stack_new (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name StackHdr.new_stack.{g+1}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.help, StackHdr.new_stack, fn_name, fnsig] at hlist

theorem helping_run_ne_stack_new (mn : String) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name StackHdr.new_stack.{g+1}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.run, StackHdr.new_stack, fn_name, fnsig] at hlist

theorem helping_help_ne_stack_push (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name StackHdr.push.{g+1}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.help, StackHdr.push, fn_name, fnsig] at hlist

theorem helping_run_ne_stack_push (mn : String) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name StackHdr.push.{g+1}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.run, StackHdr.push, fn_name, fnsig] at hlist

theorem helping_help_ne_stack_pop (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name StackHdr.pop.{g+1}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.help, StackHdr.pop, fn_name, fnsig] at hlist

theorem helping_run_ne_stack_pop (mn : String) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name StackHdr.pop.{g+1}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.run, StackHdr.pop, fn_name, fnsig] at hlist

theorem sch_yield_not_mem_helping_exports (mn : String) :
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

theorem mem_alloc_not_mem_helping_exports (mn : String) :
    "MemAtom.alloc" ∉ Helping.exports mn := by
  unfold Helping.exports
  rw [← Iris.Std.LawfulSet.mem_ofList]
  simp
  constructor <;> intro h <;>
    have hlist := congrArg String.toList h <;>
    simp [Helping.run, Helping.help] at hlist

theorem mem_load_not_mem_helping_exports (mn : String) :
    "MemAtom.load" ∉ Helping.exports mn := by
  unfold Helping.exports
  rw [← Iris.Std.LawfulSet.mem_ofList]
  simp
  constructor <;> intro h <;>
    have hlist := congrArg String.toList h <;>
    simp [Helping.run, Helping.help] at hlist

theorem mem_store_not_mem_helping_exports (mn : String) :
    "MemAtom.store" ∉ Helping.exports mn := by
  unfold Helping.exports
  rw [← Iris.Std.LawfulSet.mem_ofList]
  simp
  constructor <;> intro h <;>
    have hlist := congrArg String.toList h <;>
    simp [Helping.run, Helping.help] at hlist

theorem mem_cmp_not_mem_helping_exports (mn : String) :
    "MemAtom.cmp" ∉ Helping.exports mn := by
  unfold Helping.exports
  rw [← Iris.Std.LawfulSet.mem_ofList]
  simp
  constructor <;> intro h <;>
    have hlist := congrArg String.toList h <;>
    simp [Helping.run, Helping.help] at hlist

theorem mem_cas_not_mem_helping_exports (mn : String) :
    "MemAtom.cas" ∉ Helping.exports mn := by
  unfold Helping.exports
  rw [← Iris.Std.LawfulSet.mem_ofList]
  simp
  constructor <;> intro h <;>
    have hlist := congrArg String.toList h <;>
    simp [Helping.run, Helping.help] at hlist

theorem helping_help_ne_mem (mn : String)
    (hdr : fnsig_t (List val.{g+1}) val.{g+1})
    (H : (Helping.help mn).toList ≠ (fn_name hdr).toList) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name hdr) := by
  intro h
  injection h with hs
  exact H (congrArg String.toList hs)

theorem helping_run_ne_mem (mn : String)
    (hdr : fnsig_t (List val.{g+1}) val.{g+1})
    (H : (Helping.run mn).toList ≠ (fn_name hdr).toList) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name hdr) := by
  intro h
  injection h with hs
  exact H (congrArg String.toList hs)

theorem helping_help_ne_mem_alloc (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name MemHdr.alloc.{g+1}) := by
  exact helping_help_ne_mem mn MemHdr.alloc (by
    simp [Helping.help, MemHdr.alloc, fn_name, fnsig])

theorem helping_run_ne_mem_alloc (mn : String) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name MemHdr.alloc.{g+1}) := by
  exact helping_run_ne_mem mn MemHdr.alloc (by
    simp [Helping.run, MemHdr.alloc, fn_name, fnsig])

theorem helping_help_ne_mem_free (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name MemHdr.free.{g+1}) := by
  exact helping_help_ne_mem mn MemHdr.free (by
    simp [Helping.help, MemHdr.free, fn_name, fnsig])

theorem helping_run_ne_mem_free (mn : String) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name MemHdr.free.{g+1}) := by
  exact helping_run_ne_mem mn MemHdr.free (by
    simp [Helping.run, MemHdr.free, fn_name, fnsig])

theorem helping_help_ne_mem_load (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name MemHdr.load.{g+1}) := by
  exact helping_help_ne_mem mn MemHdr.load (by
    simp [Helping.help, MemHdr.load, fn_name, fnsig])

theorem helping_run_ne_mem_load (mn : String) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name MemHdr.load.{g+1}) := by
  exact helping_run_ne_mem mn MemHdr.load (by
    simp [Helping.run, MemHdr.load, fn_name, fnsig])

theorem helping_help_ne_mem_store (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name MemHdr.store.{g+1}) := by
  exact helping_help_ne_mem mn MemHdr.store (by
    simp [Helping.help, MemHdr.store, fn_name, fnsig])

theorem helping_run_ne_mem_store (mn : String) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name MemHdr.store.{g+1}) := by
  exact helping_run_ne_mem mn MemHdr.store (by
    simp [Helping.run, MemHdr.store, fn_name, fnsig])

theorem helping_help_ne_mem_cmp (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name MemHdr.cmp.{g+1}) := by
  exact helping_help_ne_mem mn MemHdr.cmp (by
    simp [Helping.help, MemHdr.cmp, fn_name, fnsig])

theorem helping_run_ne_mem_cmp (mn : String) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name MemHdr.cmp.{g+1}) := by
  exact helping_run_ne_mem mn MemHdr.cmp (by
    simp [Helping.run, MemHdr.cmp, fn_name, fnsig])

theorem helping_help_ne_mem_cas (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name MemHdr.cas.{g+1}) := by
  exact helping_help_ne_mem mn MemHdr.cas (by
    simp [Helping.help, MemHdr.cas, fn_name, fnsig])

theorem helping_run_ne_mem_cas (mn : String) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name MemHdr.cas.{g+1}) := by
  exact helping_run_ne_mem mn MemHdr.cas (by
    simp [Helping.run, MemHdr.cas, fn_name, fnsig])

theorem helping_help_ne_run (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (Helping.run mn) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.help, Helping.run] at hlist

theorem helping_help_ne_sch_spawn_inner (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name SchHdr._spawn.{g}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.help, SchHdr._spawn, fn_name, fnsig] at hlist

theorem helping_run_ne_sch_spawn_inner (mn : String) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name SchHdr._spawn.{g}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.run, SchHdr._spawn, fn_name, fnsig] at hlist

theorem helping_help_ne_sch_spawn (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name SchHdr.spawn.{g}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.help, SchHdr.spawn, fn_name, fnsig] at hlist

theorem helping_run_ne_sch_spawn (mn : String) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name SchHdr.spawn.{g}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.run, SchHdr.spawn, fn_name, fnsig] at hlist

theorem helping_help_ne_sch_yield (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name SchHdr.yield.{g}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.help, SchHdr.yield, fn_name, fnsig] at hlist

theorem helping_run_ne_sch_yield (mn : String) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name SchHdr.yield.{g}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.run, SchHdr.yield, fn_name, fnsig] at hlist

theorem helping_help_ne_sch_join (mn : String) :
    fname.funid (Helping.help mn) ≠ fname.funid (fn_name SchHdr.join.{g}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.help, SchHdr.join, fn_name, fnsig] at hlist

theorem helping_run_ne_sch_join (mn : String) :
    fname.funid (Helping.run mn) ≠ fname.funid (fn_name SchHdr.join.{g}) := by
  intro h
  injection h with hs
  have hlist := congrArg String.toList hs
  simp [Helping.run, SchHdr.join, fn_name, fnsig] at hlist

theorem stackM_fnsems_lookup_helping_help_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (Helping.help mn)) = none := by
  dsimp [CRIS.StackM.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackM.Mod, CRIS.StackM.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_help_ne_stack_new mn))]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_help_ne_stack_push mn))]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_help_ne_stack_pop mn))]
  simp [PartialMap.ofList, PartialMap.get?]

theorem helpingOn_fnsems_lookup_helping_help (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (Helping.help mn)) =
      some (some (helpingOn_help_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  dsimp [HelpingOn, CRIS.HelpingOn.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.HelpingOn.Mod, CRIS.HelpingOn.fnsems, SMod.fnsem_to_mod,
    helpingOn_help_fnsem]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

theorem memA_fnsems_lookup_helping_help_none (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn sp))
        (fname.funid (Helping.help mn)) = none := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  change PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (CRIS.MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp)))
      (fname.funid (Helping.help mn)) = none
  rw [CRIS.MemA.filter_helping (Γ := Γ) (α := α) (β := β) (τ := τ) mn sp]
  dsimp [CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_help_ne_mem_alloc mn))]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_help_ne_mem_free mn))]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_help_ne_mem_load mn))]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_help_ne_mem_store mn))]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_help_ne_mem_cmp mn))]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_help_ne_mem_cas mn))]
  simp [PartialMap.ofList, PartialMap.get?]

theorem schI_base_lookup_helping_help_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))
        (fname.funid (Helping.help mn)) = none := by
  dsimp [CRIS.SchI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.SchI.smod, CRIS.SchI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.lookup_insert_ne (Ne.symm (helping_help_ne_sch_join mn))]
  rw [Iris.Std.lookup_insert_ne (Ne.symm (helping_help_ne_sch_yield mn))]
  rw [Iris.Std.lookup_insert_ne (Ne.symm (helping_help_ne_sch_spawn mn))]
  rw [Iris.Std.lookup_singleton_ne (Ne.symm (helping_help_ne_sch_spawn_inner mn))]
  rfl

theorem schI_fnsems_lookup_helping_help_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (Helping.help mn)) = none := by
  change PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
      (fname.funid (Helping.help mn)) = none
  unfold CFilter.filter Mod.fnsems
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  change Option.map (Option.map (CFilter.filter_fnsem (Helping.exports mn)))
      (PartialMap.get?
        (Mod.fnsems (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))
        (fname.funid (Helping.help mn))) = none
  rw [schI_base_lookup_helping_help_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn]
  rfl

theorem stackM_fnsems_lookup_helping_run_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (Helping.run mn)) = none := by
  dsimp [CRIS.StackM.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackM.Mod, CRIS.StackM.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_run_ne_stack_new mn))]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_run_ne_stack_push mn))]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_run_ne_stack_pop mn))]
  simp [PartialMap.ofList, PartialMap.get?]

theorem helpingOn_fnsems_lookup_helping_run (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (Helping.run mn)) =
      some (some (helpingOn_run_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  dsimp [HelpingOn, CRIS.HelpingOn.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.HelpingOn.Mod, CRIS.HelpingOn.fnsems, SMod.fnsem_to_mod,
    helpingOn_run_fnsem]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.lookup_insert_ne (helping_help_ne_run mn)]
  rw [Iris.Std.lookup_singleton]
  simp [SMod.fnsem_to_mod]

theorem memA_fnsems_lookup_helping_run_none (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn sp))
        (fname.funid (Helping.run mn)) = none := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  change PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (CRIS.MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp)))
      (fname.funid (Helping.run mn)) = none
  rw [CRIS.MemA.filter_helping (Γ := Γ) (α := α) (β := β) (τ := τ) mn sp]
  dsimp [CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_run_ne_mem_alloc mn))]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_run_ne_mem_free mn))]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_run_ne_mem_load mn))]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_run_ne_mem_store mn))]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_run_ne_mem_cmp mn))]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (Ne.symm (helping_run_ne_mem_cas mn))]
  simp [PartialMap.ofList, PartialMap.get?]

theorem schI_base_lookup_helping_run_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))
        (fname.funid (Helping.run mn)) = none := by
  dsimp [CRIS.SchI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.SchI.smod, CRIS.SchI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.lookup_insert_ne (Ne.symm (helping_run_ne_sch_join mn))]
  rw [Iris.Std.lookup_insert_ne (Ne.symm (helping_run_ne_sch_yield mn))]
  rw [Iris.Std.lookup_insert_ne (Ne.symm (helping_run_ne_sch_spawn mn))]
  rw [Iris.Std.lookup_singleton_ne (Ne.symm (helping_run_ne_sch_spawn_inner mn))]
  rfl

theorem schI_fnsems_lookup_helping_run_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (Helping.run mn)) = none := by
  change PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
      (fname.funid (Helping.run mn)) = none
  unfold CFilter.filter Mod.fnsems
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  change Option.map (Option.map (CFilter.filter_fnsem (Helping.exports mn)))
      (PartialMap.get?
        (Mod.fnsems (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))
        (fname.funid (Helping.run mn))) = none
  rw [schI_base_lookup_helping_run_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn]
  rfl

theorem helpingOn_fnsems_lookup_stack_none (mn : String)
    (hdr : fnsig_t (List val.{g+1}) val.{g+1})
    (Hhelp : fname.funid (Helping.help mn) ≠ fname.funid (fn_name hdr))
    (Hrun : fname.funid (Helping.run mn) ≠ fname.funid (fn_name hdr)) :
    PartialMap.get?
        (Mod.fnsems (HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name hdr)) = none := by
  dsimp [HelpingOn, CRIS.HelpingOn.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.HelpingOn.Mod, CRIS.HelpingOn.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.lookup_insert_ne Hhelp]
  rw [Iris.Std.lookup_singleton_ne Hrun]
  rfl

theorem helpingDummy_fnsems_lookup_stack_none (mn : String)
    (hdr : fnsig_t (List val.{g+1}) val.{g+1})
    (Hhelp : fname.funid (Helping.help mn) ≠ fname.funid (fn_name hdr))
    (Hrun : fname.funid (Helping.run mn) ≠ fname.funid (fn_name hdr)) :
    PartialMap.get?
        (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name hdr)) = none := by
  dsimp [HelpingDummy, CRIS.HelpingDummy.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.HelpingDummy.Mod, CRIS.HelpingDummy.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.lookup_insert_ne Hhelp]
  rw [Iris.Std.lookup_singleton_ne Hrun]
  rfl

theorem helpingOn_fnsems_lookup_stack_new_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) = none := by
  exact helpingOn_fnsems_lookup_stack_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn StackHdr.new_stack
    (helping_help_ne_stack_new mn) (helping_run_ne_stack_new mn)

theorem helpingOn_fnsems_lookup_stack_push_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name StackHdr.push.{g+1})) = none := by
  exact helpingOn_fnsems_lookup_stack_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn StackHdr.push
    (helping_help_ne_stack_push mn) (helping_run_ne_stack_push mn)

theorem helpingOn_fnsems_lookup_stack_pop_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name StackHdr.pop.{g+1})) = none := by
  exact helpingOn_fnsems_lookup_stack_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn StackHdr.pop
    (helping_help_ne_stack_pop mn) (helping_run_ne_stack_pop mn)

theorem helpingDummy_fnsems_lookup_stack_new_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) = none := by
  exact helpingDummy_fnsems_lookup_stack_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn StackHdr.new_stack
    (helping_help_ne_stack_new mn) (helping_run_ne_stack_new mn)

theorem helpingDummy_fnsems_lookup_stack_push_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name StackHdr.push.{g+1})) = none := by
  exact helpingDummy_fnsems_lookup_stack_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn StackHdr.push
    (helping_help_ne_stack_push mn) (helping_run_ne_stack_push mn)

theorem helpingDummy_fnsems_lookup_stack_pop_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name StackHdr.pop.{g+1})) = none := by
  exact helpingDummy_fnsems_lookup_stack_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn StackHdr.pop
    (helping_help_ne_stack_pop mn) (helping_run_ne_stack_pop mn)

theorem helpingDummy_fnsems_lookup_mem_alloc_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name MemHdr.alloc.{g+1})) = none := by
  exact helpingDummy_fnsems_lookup_stack_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn MemHdr.alloc
    (helping_help_ne_mem_alloc mn) (helping_run_ne_mem_alloc mn)

theorem helpingDummy_fnsems_lookup_mem_load_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name MemHdr.load.{g+1})) = none := by
  exact helpingDummy_fnsems_lookup_stack_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn MemHdr.load
    (helping_help_ne_mem_load mn) (helping_run_ne_mem_load mn)

theorem helpingDummy_fnsems_lookup_mem_store_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name MemHdr.store.{g+1})) = none := by
  exact helpingDummy_fnsems_lookup_stack_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn MemHdr.store
    (helping_help_ne_mem_store mn) (helping_run_ne_mem_store mn)

theorem helpingDummy_fnsems_lookup_mem_cmp_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name MemHdr.cmp.{g+1})) = none := by
  exact helpingDummy_fnsems_lookup_stack_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn MemHdr.cmp
    (helping_help_ne_mem_cmp mn) (helping_run_ne_mem_cmp mn)

theorem helpingDummy_fnsems_lookup_mem_cas_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name MemHdr.cas.{g+1})) = none := by
  exact helpingDummy_fnsems_lookup_stack_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn MemHdr.cas
    (helping_help_ne_mem_cas mn) (helping_run_ne_mem_cas mn)

theorem memA_fnsems_lookup_stack_none (mn : String)
    (sp : specmap.{g+1} «Σ») (hdr : fnsig_t (List val.{g+1}) val.{g+1})
    (Halloc : fname.funid (fn_name hdr) ≠ fname.funid (fn_name MemHdr.alloc.{g+1}))
    (Hfree : fname.funid (fn_name hdr) ≠ fname.funid (fn_name MemHdr.free.{g+1}))
    (Hload : fname.funid (fn_name hdr) ≠ fname.funid (fn_name MemHdr.load.{g+1}))
    (Hstore : fname.funid (fn_name hdr) ≠ fname.funid (fn_name MemHdr.store.{g+1}))
    (Hcmp : fname.funid (fn_name hdr) ≠ fname.funid (fn_name MemHdr.cmp.{g+1}))
    (Hcas : fname.funid (fn_name hdr) ≠ fname.funid (fn_name MemHdr.cas.{g+1})) :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn sp))
        (fname.funid (fn_name hdr)) = none := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  change PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (CRIS.MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp)))
      (fname.funid (fn_name hdr)) = none
  rw [CRIS.MemA.filter_helping (Γ := Γ) (α := α) (β := β) (τ := τ) mn sp]
  dsimp [CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (Ne.symm Halloc)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (Ne.symm Hfree)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (Ne.symm Hload)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (Ne.symm Hstore)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (Ne.symm Hcmp)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (Ne.symm Hcas)]
  simp [PartialMap.ofList, PartialMap.get?]

theorem memA_fnsems_lookup_stack_new_none (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn sp))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) = none := by
  exact memA_fnsems_lookup_stack_none (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) mn sp StackHdr.new_stack
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem memA_fnsems_lookup_stack_push_none (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn sp))
        (fname.funid (fn_name StackHdr.push.{g+1})) = none := by
  exact memA_fnsems_lookup_stack_none (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) mn sp StackHdr.push
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem memA_fnsems_lookup_stack_pop_none (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn sp))
        (fname.funid (fn_name StackHdr.pop.{g+1})) = none := by
  exact memA_fnsems_lookup_stack_none (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) mn sp StackHdr.pop
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem schI_fnsems_lookup_none_of_base (mn : String)
    (hdr : fnsig_t (List val.{g+1}) val.{g+1})
    (Hbase :
      PartialMap.get?
        (Mod.fnsems (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))
        (fname.funid (fn_name hdr)) = none) :
    PartialMap.get?
        (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name hdr)) = none := by
  change PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
      (fname.funid (fn_name hdr)) = none
  unfold CFilter.filter Mod.fnsems
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  change Option.map (Option.map (CFilter.filter_fnsem (Helping.exports mn)))
      (PartialMap.get?
        (Mod.fnsems (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))
        (fname.funid (fn_name hdr))) = none
  rw [Hbase]
  rfl

theorem schI_base_lookup_none (hdr : fnsig_t (List val.{g+1}) val.{g+1})
    (Hyield : fname.funid (fn_name hdr) ≠ fname.funid (fn_name SchHdr.yield.{g}))
    (Hspawn : fname.funid (fn_name hdr) ≠ fname.funid (fn_name SchHdr.spawn.{g}))
    (Hinner : fname.funid (fn_name hdr) ≠ fname.funid (fn_name SchHdr._spawn.{g}))
    (Hjoin : fname.funid (fn_name hdr) ≠ fname.funid (fn_name SchHdr.join.{g})) :
    PartialMap.get?
        (Mod.fnsems (CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))
        (fname.funid (fn_name hdr)) = none := by
  dsimp [CRIS.SchI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.SchI.smod, CRIS.SchI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.lookup_insert_ne (Ne.symm Hjoin)]
  rw [Iris.Std.lookup_insert_ne (Ne.symm Hyield)]
  rw [Iris.Std.lookup_insert_ne (Ne.symm Hspawn)]
  rw [Iris.Std.lookup_singleton_ne (Ne.symm Hinner)]
  rfl

theorem schI_fnsems_lookup_stack_new_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) = none := by
  exact schI_fnsems_lookup_none_of_base (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn StackHdr.new_stack
    (schI_base_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) StackHdr.new_stack (by decide) (by decide) (by decide) (by decide))

theorem schI_fnsems_lookup_stack_push_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name StackHdr.push.{g+1})) = none := by
  exact schI_fnsems_lookup_none_of_base (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn StackHdr.push
    (schI_base_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) StackHdr.push (by decide) (by decide) (by decide) (by decide))

theorem schI_fnsems_lookup_stack_pop_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name StackHdr.pop.{g+1})) = none := by
  exact schI_fnsems_lookup_none_of_base (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn StackHdr.pop
    (schI_base_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) StackHdr.pop (by decide) (by decide) (by decide) (by decide))

theorem schI_fnsems_lookup_mem_alloc_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name MemHdr.alloc.{g+1})) = none := by
  exact schI_fnsems_lookup_none_of_base (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn MemHdr.alloc
    (schI_base_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) MemHdr.alloc (by decide) (by decide) (by decide) (by decide))

theorem schI_fnsems_lookup_mem_load_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name MemHdr.load.{g+1})) = none := by
  exact schI_fnsems_lookup_none_of_base (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn MemHdr.load
    (schI_base_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) MemHdr.load (by decide) (by decide) (by decide) (by decide))

theorem schI_fnsems_lookup_mem_store_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name MemHdr.store.{g+1})) = none := by
  exact schI_fnsems_lookup_none_of_base (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn MemHdr.store
    (schI_base_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) MemHdr.store (by decide) (by decide) (by decide) (by decide))

theorem schI_fnsems_lookup_mem_cmp_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name MemHdr.cmp.{g+1})) = none := by
  exact schI_fnsems_lookup_none_of_base (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn MemHdr.cmp
    (schI_base_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) MemHdr.cmp (by decide) (by decide) (by decide) (by decide))

theorem schI_fnsems_lookup_mem_cas_none (mn : String) :
    PartialMap.get?
        (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (fn_name MemHdr.cas.{g+1})) = none := by
  exact schI_fnsems_lookup_none_of_base (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn MemHdr.cas
    (schI_base_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) MemHdr.cas (by decide) (by decide) (by decide) (by decide))

theorem stackM_fl_src_lookup_of
    (mn : String) (sp : specmap.{g+1} «Σ»)
    (hdr : fnsig_t (List val.{g+1}) val.{g+1})
    (fnsem : mod_fnsem.{g+1} «Σ»)
    (Hstack :
      PartialMap.get?
          (Mod.fnsems (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) mn))
          (fname.funid (fn_name hdr)) = some (some fnsem))
    (Hhelp :
      PartialMap.get?
          (Mod.fnsems (HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) mn))
          (fname.funid (fn_name hdr)) = none)
    (Hmem :
      PartialMap.get?
          (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) mn sp))
          (fname.funid (fn_name hdr)) = none)
    (Hsch :
      PartialMap.get?
          (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) mn))
          (fname.funid (fn_name hdr)) = none) :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackMMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (fn_name hdr)) =
      some (some (SB.sandbox_body fnsem)) := by
  have HAB := lookup_fnsems_r2
    (m1 := CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (m2 := HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (fn_name hdr)) (v := some fnsem) Hstack Hhelp
  have HABC := lookup_fnsems_r2
    (m1 := CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn ★
      HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (k := fname.funid (fn_name hdr)) (v := some fnsem) HAB Hmem
  have Hfull := lookup_fnsems_r2
    (m1 := (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn ★
      HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn) ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (m2 := SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (fn_name hdr)) (v := some fnsem) HABC Hsch
  unfold StackMMod
  rw [sandbox_fnsemmap_lookup, Hfull]
  rfl

theorem stackI_fl_tgt_lookup_of
    (mn : String) (sp : specmap.{g+1} «Σ»)
    (hdr : fnsig_t (List val.{g+1}) val.{g+1})
    (fnsem : mod_fnsem.{g+1} «Σ»)
    (Hstack :
      PartialMap.get?
          (Mod.fnsems (CFilter.filter (Helping.exports mn)
            (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ))))
          (fname.funid (fn_name hdr)) = some (some fnsem))
    (Hdummy :
      PartialMap.get?
          (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) mn))
          (fname.funid (fn_name hdr)) = none)
    (Hmem :
      PartialMap.get?
          (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) mn sp))
          (fname.funid (fn_name hdr)) = none)
    (Hsch :
      PartialMap.get?
          (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) mn))
          (fname.funid (fn_name hdr)) = none) :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackIMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (fn_name hdr)) =
      some (some (SB.sandbox_body fnsem)) := by
  have HAB := lookup_fnsems_r2
    (m1 := CFilter.filter (Helping.exports mn)
      (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
    (m2 := HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (fn_name hdr)) (v := some fnsem) Hstack Hdummy
  have HABC := lookup_fnsems_r2
    (m1 := CFilter.filter (Helping.exports mn)
        (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
      HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (k := fname.funid (fn_name hdr)) (v := some fnsem) HAB Hmem
  have Hfull := lookup_fnsems_r2
    (m1 := (CFilter.filter (Helping.exports mn)
        (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
        HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn) ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (m2 := SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (fn_name hdr)) (v := some fnsem) HABC Hsch
  unfold StackIMod
  rw [sandbox_fnsemmap_lookup, Hfull]
  rfl

theorem stackI_fl_tgt_lookup_mem_of
    (mn : String) (sp : specmap.{g+1} «Σ»)
    (hdr : fnsig_t (List val.{g+1}) val.{g+1})
    (fnsem : mod_fnsem.{g+1} «Σ»)
    (Hstack :
      PartialMap.get?
          (Mod.fnsems (CFilter.filter (Helping.exports mn)
            (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ))))
          (fname.funid (fn_name hdr)) = none)
    (Hdummy :
      PartialMap.get?
          (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) mn))
          (fname.funid (fn_name hdr)) = none)
    (Hmem :
      PartialMap.get?
          (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) mn sp))
          (fname.funid (fn_name hdr)) = some (some fnsem))
    (Hsch :
      PartialMap.get?
          (Mod.fnsems (SchI (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) mn))
          (fname.funid (fn_name hdr)) = none) :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackIMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (fn_name hdr)) =
      some (some (SB.sandbox_body fnsem)) := by
  have HABnone := lookup_fnsems_None
    (m1 := CFilter.filter (Helping.exports mn)
      (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
    (m2 := HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (fn_name hdr)) Hstack Hdummy
  have HABC := lookup_fnsems_l2
    (m1 := CFilter.filter (Helping.exports mn)
        (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
      HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (k := fname.funid (fn_name hdr)) (v := some fnsem) HABnone Hmem
  have Hfull := lookup_fnsems_r2
    (m1 := (CFilter.filter (Helping.exports mn)
        (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
        HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn) ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (m2 := SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (fn_name hdr)) (v := some fnsem) HABC Hsch
  unfold StackIMod
  rw [sandbox_fnsemmap_lookup, Hfull]
  rfl

theorem stackM_fl_src_lookup_new_stack (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackMMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) =
      some (some (stackM_new_stack_body (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  simpa [stackM_new_stack_body] using
    stackM_fl_src_lookup_of (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn sp StackHdr.new_stack
      (stackM_new_stack_fnsem (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn)
      (stackM_fnsems_lookup_new_stack (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn)
      (helpingOn_fnsems_lookup_stack_new_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)
      (memA_fnsems_lookup_stack_new_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn sp)
      (schI_fnsems_lookup_stack_new_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)

theorem stackM_fl_src_lookup_push (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackMMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (fn_name StackHdr.push.{g+1})) =
      some (some (stackM_push_body (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  simpa [stackM_push_body] using
    stackM_fl_src_lookup_of (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn sp StackHdr.push
      (stackM_push_fnsem (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn)
      (stackM_fnsems_lookup_push (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn)
      (helpingOn_fnsems_lookup_stack_push_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)
      (memA_fnsems_lookup_stack_push_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn sp)
      (schI_fnsems_lookup_stack_push_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)

theorem stackM_fl_src_lookup_pop (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackMMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (fn_name StackHdr.pop.{g+1})) =
      some (some (stackM_pop_body (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  simpa [stackM_pop_body] using
    stackM_fl_src_lookup_of (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn sp StackHdr.pop
      (stackM_pop_fnsem (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn)
      (stackM_fnsems_lookup_pop (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn)
      (helpingOn_fnsems_lookup_stack_pop_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)
      (memA_fnsems_lookup_stack_pop_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn sp)
      (schI_fnsems_lookup_stack_pop_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)

theorem stackM_fl_src_lookup_helping_help (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackMMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (Helping.help mn)) =
      some (some (helpingOn_help_body (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  have HAB := lookup_fnsems_l2
    (m1 := CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (m2 := HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (Helping.help mn))
    (v := some (helpingOn_help_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn))
    (stackM_fnsems_lookup_helping_help_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
    (helpingOn_fnsems_lookup_helping_help (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
  have HABC := lookup_fnsems_r2
    (m1 := CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn ★
      HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (k := fname.funid (Helping.help mn))
    (v := some (helpingOn_help_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn))
    HAB
    (memA_fnsems_lookup_helping_help_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn sp)
  have Hfull := lookup_fnsems_r2
    (m1 := (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn ★
      HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn) ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (m2 := SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (Helping.help mn))
    (v := some (helpingOn_help_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn))
    HABC
    (schI_fnsems_lookup_helping_help_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
  unfold StackMMod helpingOn_help_body
  rw [sandbox_fnsemmap_lookup, Hfull]
  rfl

theorem stackM_fl_src_lookup_helping_run (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackMMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (Helping.run mn)) =
      some (some (helpingOn_run_body (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  have HAB := lookup_fnsems_l2
    (m1 := CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (m2 := HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (Helping.run mn))
    (v := some (helpingOn_run_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn))
    (stackM_fnsems_lookup_helping_run_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
    (helpingOn_fnsems_lookup_helping_run (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
  have HABC := lookup_fnsems_r2
    (m1 := CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn ★
      HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (k := fname.funid (Helping.run mn))
    (v := some (helpingOn_run_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn))
    HAB
    (memA_fnsems_lookup_helping_run_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn sp)
  have Hfull := lookup_fnsems_r2
    (m1 := (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn ★
      HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn) ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (m2 := SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (Helping.run mn))
    (v := some (helpingOn_run_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn))
    HABC
    (schI_fnsems_lookup_helping_run_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
  unfold StackMMod helpingOn_run_body
  rw [sandbox_fnsemmap_lookup, Hfull]
  rfl

theorem stackI_fl_tgt_lookup_new_stack (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackIMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) =
      some (some (stackI_new_stack_body (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  simpa [stackI_new_stack_body] using
    stackI_fl_tgt_lookup_of (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn sp StackHdr.new_stack
      (stackI_new_stack_fnsem (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn)
      (stackI_filtered_fnsems_lookup_new_stack (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)
      (helpingDummy_fnsems_lookup_stack_new_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)
      (memA_fnsems_lookup_stack_new_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn sp)
      (schI_fnsems_lookup_stack_new_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)

theorem stackI_fl_tgt_lookup_push (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackIMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (fn_name StackHdr.push.{g+1})) =
      some (some (stackI_push_body (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  simpa [stackI_push_body] using
    stackI_fl_tgt_lookup_of (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn sp StackHdr.push
      (stackI_push_fnsem (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn)
      (stackI_filtered_fnsems_lookup_push (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)
      (helpingDummy_fnsems_lookup_stack_push_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)
      (memA_fnsems_lookup_stack_push_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn sp)
      (schI_fnsems_lookup_stack_push_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)

theorem stackI_fl_tgt_lookup_pop (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackIMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (fn_name StackHdr.pop.{g+1})) =
      some (some (stackI_pop_body (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  simpa [stackI_pop_body] using
    stackI_fl_tgt_lookup_of (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn sp StackHdr.pop
      (stackI_pop_fnsem (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn)
      (stackI_filtered_fnsems_lookup_pop (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)
      (helpingDummy_fnsems_lookup_stack_pop_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)
      (memA_fnsems_lookup_stack_pop_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn sp)
      (schI_fnsems_lookup_stack_pop_none (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)

theorem stackI_fl_tgt_lookup_mem_alloc (mn : String)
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
  exact stackI_fl_tgt_lookup_mem_of (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) mn sp MemHdr.alloc _
    (stackI_filtered_fnsems_lookup_mem_alloc_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
    (helpingDummy_fnsems_lookup_mem_alloc_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
    (memA_fnsems_lookup_alloc (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn sp)
    (schI_fnsems_lookup_mem_alloc_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)

theorem stackI_fl_tgt_lookup_mem_load (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackIMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (fn_name MemHdr.load.{g+1})) =
      some (some (SB.sandbox_body
        (CRIS.MemA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (fspec_to_rel
              (stackMemA_load (Γ := Γ) («Σ» := «Σ»))),
              fbody_trivial)))) := by
  exact stackI_fl_tgt_lookup_mem_of (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) mn sp MemHdr.load _
    (stackI_filtered_fnsems_lookup_mem_load_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
    (helpingDummy_fnsems_lookup_mem_load_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
    (memA_fnsems_lookup_load (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn sp)
    (schI_fnsems_lookup_mem_load_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)

theorem stackI_fl_tgt_lookup_mem_store (mn : String)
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
  exact stackI_fl_tgt_lookup_mem_of (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) mn sp MemHdr.store _
    (stackI_filtered_fnsems_lookup_mem_store_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
    (helpingDummy_fnsems_lookup_mem_store_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
    (memA_fnsems_lookup_store (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn sp)
    (schI_fnsems_lookup_mem_store_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)

theorem stackI_fl_tgt_lookup_mem_cmp (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackIMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (fn_name MemHdr.cmp.{g+1})) =
      some (some (SB.sandbox_body
        (CRIS.MemA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (fspec_to_rel
              (stackMemA_cmp (Γ := Γ) («Σ» := «Σ»))),
              fbody_trivial)))) := by
  exact stackI_fl_tgt_lookup_mem_of (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) mn sp MemHdr.cmp _
    (stackI_filtered_fnsems_lookup_mem_cmp_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
    (helpingDummy_fnsems_lookup_mem_cmp_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
    (memA_fnsems_lookup_cmp (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn sp)
    (schI_fnsems_lookup_mem_cmp_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)

theorem stackI_fl_tgt_lookup_mem_cas (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackIMod (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)))
        (fname.funid (fn_name MemHdr.cas.{g+1})) =
      some (some (SB.sandbox_body
        (CRIS.MemA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (fspec_to_rel
              (stackMemA_cas (Γ := Γ) («Σ» := «Σ»))),
              fbody_trivial)))) := by
  exact stackI_fl_tgt_lookup_mem_of (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) mn sp MemHdr.cas _
    (stackI_filtered_fnsems_lookup_mem_cas_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
    (helpingDummy_fnsems_lookup_mem_cas_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
    (memA_fnsems_lookup_cas (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn sp)
    (schI_fnsems_lookup_mem_cas_none (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)

/- Obsolete pre-HEAD wrappers around memory CAS and helping-run simulation.
The current library lemmas have state-free continuations and are applied
directly by the ported proof. -/
/-
public theorem wsim_mem_cas_int_emp [memGS «Σ»]
    (fl_s fl_t : GMap fname (Option (fbody.{g+1} «Σ»)))
    (Ist : ist_type.{g+1} «Σ»)
    (R_s : Type rs) (R_t : Type rt)
    (RR : retr_type.{g+1,rs,rt} «Σ» R_s R_t)
    (ps pt : Bool) (st_src st_tgt : mstateT.{g+1})
    (sp : specmap.{g+1} «Σ»)
    (b : mblock) (ofs : ptrofs) (cur old new succ : Int)
    (msk : emask.{g+1} «Σ»)
    (k_s : itree (crisE.{g+1} «Σ») R_s)
    (k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) (grel : isim_rel.{g+1,rs,rt} «Σ») :
    PartialMap.get? fl_t (fname.funid (fn_name MemHdr.cas.{g+1})) =
      some (some (SB.sandbox_body
        (msk, SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (_root_.CRIS.MemA.cas («Σ» := «Σ»)), fbody_trivial)))) →
    img_msk msk →
    _root_.CRIS.MemA.compare_val (Vint cur : val.{g+1}) (Vint old : val.{g+1}) =
      Vint succ →
    ⊢@{iProp «Σ»} iprop(
      mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own (1 : Qp))
          (Vint cur) -∗
      (mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own (1 : Qp))
            (if decide (succ = 1) then (Vint new : val.{g+1}) else Vint cur) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
          grel R_s R_t RR ps true
          (st_src, k_s)
          (st_tgt, k_t (((Vint cur : val.{g+1})↑) : Any.t.{g+1}))) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
        grel R_s R_t RR ps pt
        (st_src, k_s)
        (st_tgt,
          x <- MemTactics.mem_call («Σ» := «Σ») MemHdr.cas.{g+1}
            [Vptr (b, ofs), Vint old, Vint new] ;;
          k_t x)) := by
  intro Hfind Hmask Hcmp
  iintro Hpt K
  iapply (MemTactics.wsim_mem_cas (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (RR := RR)
    (ps := ps) (pt := pt) (st_src := st_src) (st_tgt := st_tgt) (sp := sp)
    (b := b) (ofs := ofs) (v := (Vint cur : val.{g+1}))
    (v_old := (Vint old : val.{g+1})) (v_new := (Vint new : val.{g+1}))
    (succ := succ) (E := (emp : iProp «Σ»)) (msk := msk)
    (k_s := k_s) (k_t := k_t) (E1 := E1) (E2 := E2) (grel := grel)) $$ Hpt []
  · exact Hfind
  · exact Hmask
  · exact Hcmp
  · iemp_intro
  · iintro _
    iintro !>
    iexists (1 : Qp)
    iexists (1 : Qp)
    iexists (Vundef : val.{g+1})
    iexists (Vundef : val.{g+1})
    unfold MemA.val_r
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
    iapply K
    iexact HptNew

theorem wsim_helping_run_msim_call
    [hconc : concGS «Σ»] [hhelp : helpingGS.{g} «Σ»]
    (fl_s fl_t : GMap fname (Option (fbody.{g+1} «Σ»)))
    (R_s : Type rs) (R_t : Type rt)
    (RR : retr_type.{g+1,rs,rt} «Σ» R_s R_t)
    (jobs : SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g}))
    (mn : String) (sp : specmap.{g+1} «Σ»)
    (ps pt : Bool)
    (st_src st_tgt : mstateT.{g+1})
    (N : Option Namespace)
    (Ist : ist_type.{g+1} «Σ»)
    (F : CoPset)
    (parg : SAny.t.{g})
    (k_s : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_s)
    (k_t : itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) (grel : isim_rel.{g+1,rs,rt} «Σ»)
    (Hfind :
      PartialMap.get? fl_s (fname.funid (Helping.run mn)) =
        some (some (SB.sandbox_body (msk_scp (CRIS.HelpingOn.scopes mn) msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (none, CRIS.HelpingOn.run (Γ := Γ) (α := α) (β := β) mn jobs))))) :
    iprop(
      IstHelp_gen (hhelp := hhelp) Ist mn F st_src st_tgt ∗
      (∀ st_src2 reqid, IstHelp_gen (hhelp := hhelp) Ist mn F st_src2 st_tgt -∗
        HelpPend (hhelp := hhelp) reqid N parg -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t
          (IstHelp_gen (hhelp := hhelp) Ist mn F) (E1, E2) grel R_s R_t RR true pt
          (st_src2,
            x <- SB.sandbox (msk_scp (CRIS.HelpingOn.scopes mn) msk_true)
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                  (α := α) (β := β) N ;;;
                 CRIS.HelpingOn.try_run (Γ := Γ) (α := α) (β := β) mn jobs reqid)) ;;
            Tau (k_s x))
          (st_tgt, k_t))) ⊢
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t
        (IstHelp_gen (hhelp := hhelp) Ist mn F) (E1, E2) grel R_s R_t RR ps pt
        (st_src,
          msim_call_src (fn := Helping.run mn)
            (varg := Any.upcast (T := Option Namespace × SAny.t.{g}) (N, parg)) k_s)
        (st_tgt, k_t) := by
  iintro H
  icases H with ⟨HIST, HK⟩
  iapply (wsim_helping_run (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (R_s := R_s) (R_t := R_t) (RR := RR)
    (jobs := jobs) (mn := mn) (sp := sp) ps pt st_src st_tgt N Ist F parg k_s k_t
    E1 E2 grel Hfind) $$ HIST HK
-/

end StackIMCommon

end

end CRIS
