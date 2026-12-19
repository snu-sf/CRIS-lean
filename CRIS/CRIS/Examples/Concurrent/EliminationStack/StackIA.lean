/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Concurrent.EliminationStack.StackIANewStack
public import CRIS.Examples.Concurrent.EliminationStack.StackIAPush
public import CRIS.Examples.Concurrent.EliminationStack.StackIAPop
public import CRIS.Library.Helping.HelpingFacts
public import CRIS.Library.Helping.HelpingTactics
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.ProofMode.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Elimination stack concrete-to-abstract refinement

Lean port of `concurrent/elimination_stack/StackIA.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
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

private theorem stackM_fnsems_dom (mn : String) :
    FinMapDom.dom
        (Mod.fnsems (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn)) =
      fun fn =>
        fn = fname.funid (fn_name StackHdr.new_stack.{g+1}) ∨
        fn = fname.funid (fn_name StackHdr.push.{g+1}) ∨
        fn = fname.funid (fn_name StackHdr.pop.{g+1}) := by
  funext fn
  apply propext
  change
    (PartialMap.get?
        (Mod.fnsems (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn)) fn).isSome = true ↔ _
  dsimp [CRIS.StackM.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackM.Mod, CRIS.StackM.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  by_cases hnew : fn = fname.funid (fn_name StackHdr.new_stack.{g+1})
  · subst fn
    rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
    simp
  · have hnew_ne : fname.funid (fn_name StackHdr.new_stack.{g+1}) ≠ fn := by
      intro h
      exact hnew h.symm
    rw [Iris.Std.LawfulPartialMap.ofList_cons,
      Iris.Std.lookup_insert_ne hnew_ne]
    by_cases hpush : fn = fname.funid (fn_name StackHdr.push.{g+1})
    · subst fn
      rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
      simp [hnew]
    · have hpush_ne : fname.funid (fn_name StackHdr.push.{g+1}) ≠ fn := by
        intro h
        exact hpush h.symm
      rw [Iris.Std.LawfulPartialMap.ofList_cons,
        Iris.Std.lookup_insert_ne hpush_ne]
      by_cases hpop : fn = fname.funid (fn_name StackHdr.pop.{g+1})
      · subst fn
        rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
        simp [hnew, hpush]
      · have hpop_ne : fname.funid (fn_name StackHdr.pop.{g+1}) ≠ fn := by
          intro h
          exact hpop h.symm
        rw [Iris.Std.LawfulPartialMap.ofList_cons,
          Iris.Std.lookup_insert_ne hpop_ne]
        simp [PartialMap.ofList, PartialMap.get?, hnew, hpush, hpop]

private theorem stackM_fnsems_all_some (mn : String) :
    FinMap.map_Forall
      (fun _ (v : Option (mod_fnsem.{g+1} «Σ»)) => v.isSome = true)
      (Mod.fnsems (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn)) := by
  intro fn v Hlookup
  dsimp [CRIS.StackM.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackM.Mod, CRIS.StackM.fnsems] at Hlookup
  rw [cStart_lookup_extTreeMap_map] at Hlookup
  by_cases hnew : fn = fname.funid (fn_name StackHdr.new_stack.{g+1})
  · subst fn
    rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert] at Hlookup
    cases Hlookup
    rfl
  · have hnew_ne : fname.funid (fn_name StackHdr.new_stack.{g+1}) ≠ fn := by
      intro h
      exact hnew h.symm
    rw [Iris.Std.LawfulPartialMap.ofList_cons,
      Iris.Std.lookup_insert_ne hnew_ne] at Hlookup
    by_cases hpush : fn = fname.funid (fn_name StackHdr.push.{g+1})
    · subst fn
      rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert] at Hlookup
      cases Hlookup
      rfl
    · have hpush_ne : fname.funid (fn_name StackHdr.push.{g+1}) ≠ fn := by
        intro h
        exact hpush h.symm
      rw [Iris.Std.LawfulPartialMap.ofList_cons,
        Iris.Std.lookup_insert_ne hpush_ne] at Hlookup
      by_cases hpop : fn = fname.funid (fn_name StackHdr.pop.{g+1})
      · subst fn
        rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert] at Hlookup
        cases Hlookup
        rfl
      · have hpop_ne : fname.funid (fn_name StackHdr.pop.{g+1}) ≠ fn := by
          intro h
          exact hpop h.symm
        rw [Iris.Std.LawfulPartialMap.ofList_cons,
          Iris.Std.lookup_insert_ne hpop_ne] at Hlookup
        simp only [PartialMap.ofList, List.foldr] at Hlookup
        have Hnone : PartialMap.get?
            (∅ : fnsemmap.{g+1} «Σ») fn = none := Iris.Std.lookup_empty
        change Option.map (Option.map (SMod.fnsem_to_mod (Γ := Γ)
          (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)))
          (PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fn) = some v at Hlookup
        rw [Hnone] at Hlookup
        cases Hlookup

private theorem helpingOn_fnsems_dom (mn : String) :
    FinMapDom.dom
        (Mod.fnsems (HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn)) =
      fun fn =>
        fn = fname.funid (Helping.help mn) ∨
        fn = fname.funid (Helping.run mn) := by
  funext fn
  apply propext
  change
    (PartialMap.get?
      (Mod.fnsems (HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn)) fn).isSome = true ↔ _
  dsimp [HelpingOn, CRIS.HelpingOn.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.HelpingOn.Mod, CRIS.HelpingOn.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  by_cases hhelp : fn = fname.funid (Helping.help mn)
  · subst fn
    rw [Iris.Std.lookup_insert]
    simp
  · have hhelp_ne : fname.funid (Helping.help mn) ≠ fn := by
      intro h
      exact hhelp h.symm
    rw [Iris.Std.lookup_insert_ne hhelp_ne]
    by_cases hrun : fn = fname.funid (Helping.run mn)
    · subst fn
      rw [Iris.Std.lookup_singleton]
      simp [hhelp]
    · have hrun_ne : fname.funid (Helping.run mn) ≠ fn := by
        intro h
        exact hrun h.symm
      rw [Iris.Std.lookup_singleton_ne hrun_ne]
      simp [hhelp, hrun]

private theorem helpingDummy_fnsems_dom (mn : String) :
    FinMapDom.dom
        (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn)) =
      fun fn =>
        fn = fname.funid (Helping.help mn) ∨
        fn = fname.funid (Helping.run mn) := by
  funext fn
  apply propext
  change
    (PartialMap.get?
      (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn)) fn).isSome = true ↔ _
  dsimp [HelpingDummy, CRIS.HelpingDummy.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.HelpingDummy.Mod, CRIS.HelpingDummy.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  by_cases hhelp : fn = fname.funid (Helping.help mn)
  · subst fn
    rw [Iris.Std.lookup_insert]
    simp
  · have hhelp_ne : fname.funid (Helping.help mn) ≠ fn := by
      intro h
      exact hhelp h.symm
    rw [Iris.Std.lookup_insert_ne hhelp_ne]
    by_cases hrun : fn = fname.funid (Helping.run mn)
    · subst fn
      rw [Iris.Std.lookup_singleton]
      simp [hhelp]
    · have hrun_ne : fname.funid (Helping.run mn) ≠ fn := by
        intro h
        exact hrun h.symm
      rw [Iris.Std.lookup_singleton_ne hrun_ne]
      simp [hhelp, hrun]

private theorem helpingOn_fnsems_all_some (mn : String) :
    FinMap.map_Forall
      (fun _ (v : Option (mod_fnsem.{g+1} «Σ»)) => v.isSome = true)
      (Mod.fnsems (HelpingOn (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn)) := by
  intro fn v Hlookup
  dsimp [HelpingOn, CRIS.HelpingOn.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.HelpingOn.Mod, CRIS.HelpingOn.fnsems] at Hlookup
  rw [cStart_lookup_extTreeMap_map] at Hlookup
  by_cases hhelp : fn = fname.funid (Helping.help mn)
  · subst fn
    rw [Iris.Std.lookup_insert] at Hlookup
    cases Hlookup
    rfl
  · have hhelp_ne : fname.funid (Helping.help mn) ≠ fn := by
      intro h
      exact hhelp h.symm
    rw [Iris.Std.lookup_insert_ne hhelp_ne] at Hlookup
    by_cases hrun : fn = fname.funid (Helping.run mn)
    · subst fn
      rw [Iris.Std.lookup_singleton] at Hlookup
      cases Hlookup
      rfl
    · have hrun_ne : fname.funid (Helping.run mn) ≠ fn := by
        intro h
        exact hrun h.symm
      rw [Iris.Std.lookup_singleton_ne hrun_ne] at Hlookup
      cases Hlookup

private theorem stackHelpM_fnsems_all_some (mn : String) :
    FinMap.map_Forall
      (fun _ (v : Option (mod_fnsem.{g+1} «Σ»)) => v.isSome = true)
      (Mod.fnsems (StackHelpM (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn)) := by
  rw [Mod.fnsems_add]
  apply map_Forall_union_with
  · intro fn Hboth
    rcases Hboth with ⟨Hstack, Hhelp⟩
    have HstackDom : fn ∈ FinMapDom.dom
        (Mod.fnsems (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn)) := Hstack
    rw [stackM_fnsems_dom (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn] at HstackDom
    rcases HstackDom with Hnew | Hpush | Hpop
    · subst fn
      rw [StackIMCommon.helpingOn_fnsems_lookup_stack_new_none
        (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn] at Hhelp
      simp at Hhelp
    · subst fn
      rw [StackIMCommon.helpingOn_fnsems_lookup_stack_push_none
        (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn] at Hhelp
      simp at Hhelp
    · subst fn
      rw [StackIMCommon.helpingOn_fnsems_lookup_stack_pop_none
        (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn] at Hhelp
      simp at Hhelp
  · exact ⟨stackM_fnsems_all_some (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn,
      helpingOn_fnsems_all_some (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn⟩

private theorem stackI_fnsems_lookup_none (fn : fname)
    (Hnew : fname.funid (fn_name StackHdr.new_stack.{g+1}) ≠ fn)
    (Hpush : fname.funid (fn_name StackHdr.push.{g+1}) ≠ fn)
    (Hpop : fname.funid (fn_name StackHdr.pop.{g+1}) ≠ fn) :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ))) fn = none := by
  dsimp [CRIS.StackI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackI.Mod, CRIS.StackI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hnew]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hpush]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hpop]
  simp [PartialMap.ofList, PartialMap.get?]

private abbrev helpingDummy_fnsem (mn : String) : mod_fnsem.{g+1} «Σ» :=
  (msk_real (msk_scp (CRIS.HelpingDummy.scopes mn) msk_true),
    SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (none, fun _ => triggerNB (E := crisE.{g+1} «Σ») (A := Any.t.{g+1})))

private abbrev helpingDummy_body (mn : String) : fbody.{g+1} «Σ» :=
  SB.sandbox_body (helpingDummy_fnsem (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn)

private theorem helpingDummy_fnsems_lookup_help (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (Helping.help mn)) =
      some (some (helpingDummy_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  dsimp [HelpingDummy, CRIS.HelpingDummy.t, SMod.to_mod, Mod.fnsems,
    SMod.fnsems, CRIS.HelpingDummy.Mod, CRIS.HelpingDummy.fnsems,
    SMod.fnsem_to_mod, helpingDummy_fnsem]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem helpingDummy_fnsems_lookup_run (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn))
        (fname.funid (Helping.run mn)) =
      some (some (helpingDummy_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  dsimp [HelpingDummy, CRIS.HelpingDummy.t, SMod.to_mod, Mod.fnsems,
    SMod.fnsems, CRIS.HelpingDummy.Mod, CRIS.HelpingDummy.fnsems,
    SMod.fnsem_to_mod, helpingDummy_fnsem]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.lookup_insert_ne (StackIMCommon.helping_help_ne_run mn)]
  rw [Iris.Std.lookup_singleton]
  simp [SMod.fnsem_to_mod]

private theorem stackI_fl_tgt_lookup_helping_help (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackIMod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) mn sp)))
        (fname.funid (Helping.help mn)) =
      some (helpingDummy_body (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn) := by
  have HstackBase := stackI_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) (fname.funid (Helping.help mn))
    (Ne.symm (StackIMCommon.helping_help_ne_stack_new mn))
    (Ne.symm (StackIMCommon.helping_help_ne_stack_push mn))
    (Ne.symm (StackIMCommon.helping_help_ne_stack_pop mn))
  have Hstack := StackIMCommon.stackI_filtered_fnsems_lookup_none_of_base
    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn HstackBase
  have HAB := lookup_fnsems_l2
    (m1 := CFilter.filter (Helping.exports mn)
      (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
    (m2 := HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn)
    (k := fname.funid (Helping.help mn))
    (v := some (helpingDummy_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)) Hstack
    (helpingDummy_fnsems_lookup_help (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
  have HABC := lookup_fnsems_r2
    (m1 := CFilter.filter (Helping.exports mn)
        (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
      HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn sp)
    (k := fname.funid (Helping.help mn))
    (v := some (helpingDummy_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)) HAB
    (StackIMCommon.memA_fnsems_lookup_helping_help_none
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
  have Hfull := lookup_fnsems_r2
    (m1 := (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
        HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn) ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) mn sp)
    (m2 := SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (Helping.help mn))
    (v := some (helpingDummy_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)) HABC
    (StackIMCommon.schI_fnsems_lookup_helping_help_none
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
  unfold StackIMod helpingDummy_body
  rw [sandbox_fnsemmap_lookup, Hfull]
  rfl

private theorem stackI_fl_tgt_lookup_helping_run (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackIMod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) mn sp)))
        (fname.funid (Helping.run mn)) =
      some (helpingDummy_body (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn) := by
  have HstackBase := stackI_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) (fname.funid (Helping.run mn))
    (Ne.symm (StackIMCommon.helping_run_ne_stack_new mn))
    (Ne.symm (StackIMCommon.helping_run_ne_stack_push mn))
    (Ne.symm (StackIMCommon.helping_run_ne_stack_pop mn))
  have Hstack := StackIMCommon.stackI_filtered_fnsems_lookup_none_of_base
    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn HstackBase
  have HAB := lookup_fnsems_l2
    (m1 := CFilter.filter (Helping.exports mn)
      (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
    (m2 := HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn)
    (k := fname.funid (Helping.run mn))
    (v := some (helpingDummy_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)) Hstack
    (helpingDummy_fnsems_lookup_run (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
  have HABC := lookup_fnsems_r2
    (m1 := CFilter.filter (Helping.exports mn)
        (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
      HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn)
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn sp)
    (k := fname.funid (Helping.run mn))
    (v := some (helpingDummy_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)) HAB
    (StackIMCommon.memA_fnsems_lookup_helping_run_none
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
  have Hfull := lookup_fnsems_r2
    (m1 := (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
        HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn) ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) mn sp)
    (m2 := SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (k := fname.funid (Helping.run mn))
    (v := some (helpingDummy_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)) HABC
    (StackIMCommon.schI_fnsems_lookup_helping_run_none
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
  unfold StackIMod helpingDummy_body
  rw [sandbox_fnsemmap_lookup, Hfull]
  rfl

@[rocq_alias StackIM.sim]
theorem sim (mn : String) (sp : specmap.{g+1} «Σ») :
    @hinv_ownE «Σ»
        (subHG_helpingGS (Γ := Γ) («Σ» := «Σ»)
          (inferInstance : helpingGS.{g} Γ.toGRA)) (⊤ : CoPset) ⊢
      ISim.t (Γ := Γ) (α := α) (β := β) contextuality.open
        (StackMMod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn sp)
        (StackIMod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn sp) := by
  letI : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ»)
      (inferInstance : helpingGS.{g} Γ.toGRA)
  iintro HE
  ihave INIT : iprop(∀ STATE : stateGS «Σ», ISim.init_ist (STATE := STATE)
      (StackHelpM (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
      (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
        HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
      (IstHelp (IstEq (STATE := STATE) (StackHelpM (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)) ⊤)) $$ [HE]
  · iintro %STATE
    iunfold ISim.init_ist
    iintro %WF
    isplitl []
    · ipure_intro
      _cStart_try_mod_tac
    · iintro SRC TGT
      iunfold IstHelp
      isplitl [HE]
      · iexact HE
      · let M := StackHelpM (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
        ieval (change state_init_tgt (ofList (Mod.scopes M)) (Mod.initial_st M) STATE ⊢ _) in TGT
        ihave EQ := (state_eq_init_same (STATE := STATE)
          (ofList (Mod.scopes M)) (Mod.initial_st M)) $$ SRC TGT
        iunfold IstEq
        iexact EQ
  unfold StackMMod StackIMod
  rw [← mod_add_assoc
    (StackHelpM (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)]
  rw [← mod_add_assoc
    (CFilter.filter (Helping.exports mn)
        (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
      HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
    (SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)]
  iapply (ISim_reflR contextuality.open
    (StackHelpM (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (CFilter.filter (Helping.exports mn)
        (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
      HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp ★
      SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (fun STATE : stateGS «Σ» =>
      IstHelp (IstEq (STATE := STATE) (StackHelpM (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)) ⊤)) $$ INIT
  iintro %STATE
  iunfold ISim.sim_funs
  iintro %WF
  isplitl []
  · ipure_intro
    constructor
    · exact stackHelpM_fnsems_all_some (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn
    · intro fn Hfn
      rw [Mod.dom_fnsems_add] at Hfn ⊢
      rcases Hfn with Hstack | Hhelp
      · left
        rw [stackM_fnsems_dom (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn] at Hstack
        rcases Hstack with Hnew | Hpush | Hpop
        · subst fn
          exact Iris.Std.elem_of_dom_2
            (StackIMCommon.stackI_filtered_fnsems_lookup_new_stack
              (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
        · subst fn
          exact Iris.Std.elem_of_dom_2
            (StackIMCommon.stackI_filtered_fnsems_lookup_push
              (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
        · subst fn
          exact Iris.Std.elem_of_dom_2
            (StackIMCommon.stackI_filtered_fnsems_lookup_pop
              (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
      · right
        rw [helpingOn_fnsems_dom (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn] at Hhelp
        rw [helpingDummy_fnsems_dom (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn]
        exact Hhelp
  · iintro %fn %Hfn
    rw [mod_add_assoc
      (StackHelpM (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
      (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
      (SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)]
    rw [mod_add_assoc
      (CFilter.filter (Helping.exports mn)
          (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
        HelpingDummy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
      (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
      (SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)]
    rw [Mod.dom_fnsems_add] at Hfn
    rcases Hfn with Hstack | Hhelp
    · rw [stackM_fnsems_dom (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn] at Hstack
      rcases Hstack with Hnew | Hpush | Hpop
      · subst fn
        iapply (new_stack_simF (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn sp
          (fun STATE : stateGS «Σ» => iprop(
            IstHelp (IstEq (STATE := STATE) (StackHelpM (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) mn)) ⊤ ∗
            IstEq (STATE := STATE) (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) mn sp ★
                SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) mn))))
      · subst fn
        iapply (push_simF (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn sp)
      · subst fn
        iapply (pop_simF (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn sp)
    · rw [helpingOn_fnsems_dom (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn] at Hhelp
      rcases Hhelp with Hhelp | Hrun
      · subst fn
        iunfold ISim.sim_fun
        iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
        rw [ISim.fnsem_ext_weaken EXTS (StackIMCommon.stackM_fl_src_lookup_helping_help
          (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)] at Hfs
        cases Hfs
        iexists (helpingDummy_body (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn)
        isplitl []
        · ipure_intro
          exact ISim.fnsem_ext_weaken EXTT (stackI_fl_tgt_lookup_helping_help (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)
        · _cStart_fun_body
          unfold helpingDummy_body helpingDummy_fnsem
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
          cNormT
          cStepsT
          iintro %x
          exact x.down.down.elim
      · subst fn
        iunfold ISim.sim_fun
        iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
        rw [ISim.fnsem_ext_weaken EXTS (StackIMCommon.stackM_fl_src_lookup_helping_run
          (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)] at Hfs
        cases Hfs
        iexists (helpingDummy_body (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) mn)
        isplitl []
        · ipure_intro
          exact ISim.fnsem_ext_weaken EXTT (stackI_fl_tgt_lookup_helping_run (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn sp)
        · _cStart_fun_body
          unfold helpingDummy_body helpingDummy_fnsem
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
          cNormT
          cStepsT
          iintro %x
          exact x.down.down.elim

end StackIM

namespace StackIA

universe g

local instance : OFE PUnit.{g+2} := OFE.ofDiscrete _

local instance {A : Type _} [OFE A] (f : PUnit.{g+2} → A) : OFE.NonExpansive f where
  ne {_ x y} _ := OFE.Dist.of_eq (congrArg f (Subsingleton.elim x y))

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [SPropiProp.synG Γ α] [SPropBi.synG τ α] [STτ.t.{g+1} τ]
variable [memGS Γ.toGRA] [schGS Γ «Σ» α] [stackGS.{g} Γ.toGRA]

abbrev MemA (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp

abbrev SchI : Mod.t.{g+1} «Σ» := by
  letI : concGS «Σ» :=
    crisG_conc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
  exact CRIS.SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)

private theorem mod_rotate_last (a b c d : Mod.t.{g+1} «Σ») :
    (a ★ (b ★ c)) ★ d = ((a ★ d) ★ b) ★ c := by
  rw [← mod_add_assoc a (b ★ c) d]
  rw [Mod.add_comm (b ★ c) d]
  rw [mod_add_assoc a d (b ★ c)]
  rw [mod_add_assoc (a ★ d) b c]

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

private abbrev stackA_new_stack_fnsem : mod_fnsem.{g+1} «Σ» :=
  (msk_scp CRIS.StackA.scopes msk_true,
    SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (none, CRIS.StackA.new_stack (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ)))

private abbrev stackA_push_fnsem : mod_fnsem.{g+1} «Σ» :=
  (msk_scp CRIS.StackA.scopes msk_true,
    SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (none, CRIS.StackA.push (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ)))

private abbrev stackA_pop_fnsem : mod_fnsem.{g+1} «Σ» :=
  (msk_scp CRIS.StackA.scopes msk_true,
    SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (none, CRIS.StackA.pop (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ)))

private abbrev stackA_new_stack_body : fbody.{g+1} «Σ» :=
  SB.sandbox_body (stackA_new_stack_fnsem (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ))

private abbrev stackA_push_body : fbody.{g+1} «Σ» :=
  SB.sandbox_body (stackA_push_fnsem (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ))

private abbrev stackA_pop_body : fbody.{g+1} «Σ» :=
  SB.sandbox_body (stackA_pop_fnsem (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ))

private abbrev StackOffM (mn : String) : Mod.t.{g+1} «Σ» :=
  CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn ★
    HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
      (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))

private abbrev helpingOff_run_fnsem (mn : String) : mod_fnsem.{g+1} «Σ» :=
  (msk_scp (HelpingOff.scopes mn) msk_true,
    SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (none, HelpingOff.run (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))))

private abbrev helpingOff_run_body (mn : String) : fbody.{g+1} «Σ» :=
  SB.sandbox_body (helpingOff_run_fnsem (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn)

private theorem helpingOff_fnsems_lookup_run (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) mn (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))))
        (fname.funid (Helping.run mn)) =
      some (some (helpingOff_run_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  dsimp [HelpingOff.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    HelpingOff.Mod, HelpingOff.fnsems, SMod.fnsem_to_mod,
    helpingOff_run_fnsem]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.lookup_insert_ne (StackIMCommon.helping_help_ne_run mn)]
  rw [Iris.Std.lookup_singleton]
  simp [SMod.fnsem_to_mod]

private theorem stackOff_fl_tgt_lookup_helping_run (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackOffM (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) mn ★
            (CFilter.filter (Helping.exports mn)
                (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) sp) ★
              CFilter.filter (Helping.exports mn)
                (SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ))))))
        (fname.funid (Helping.run mn)) =
      some (helpingOff_run_body (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn) := by
  have HAB := lookup_fnsems_l2
    (m1 := CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn)
    (m2 := HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
      (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»)))
    (k := fname.funid (Helping.run mn))
    (v := some (helpingOff_run_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn))
    (StackIMCommon.stackM_fnsems_lookup_helping_run_none
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (helpingOff_fnsems_lookup_run (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
  have Hmem : PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) sp)))
      (fname.funid (Helping.run mn)) = none := by
    exact StackIMCommon.memA_fnsems_lookup_helping_run_none
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp
  have Hsch : PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ))))
      (fname.funid (Helping.run mn)) = none := by
    exact StackIMCommon.schI_fnsems_lookup_helping_run_none
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
  have HC := lookup_fnsems_None
    (m1 := CFilter.filter (Helping.exports mn)
      (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp))
    (m2 := CFilter.filter (Helping.exports mn)
      (SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
    (k := fname.funid (Helping.run mn)) Hmem Hsch
  have Hfull := lookup_fnsems_r2
    (m1 := StackOffM (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn)
    (m2 := CFilter.filter (Helping.exports mn)
        (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp) ★
      CFilter.filter (Helping.exports mn)
        (SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
    (k := fname.funid (Helping.run mn))
    (v := some (helpingOff_run_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)) HAB HC
  unfold helpingOff_run_body
  rw [sandbox_fnsemmap_lookup, Hfull]
  rfl

private abbrev helpingOff_help_fnsem (mn : String) : mod_fnsem.{g+1} «Σ» :=
  (msk_scp (HelpingOff.scopes mn) msk_true,
    SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (none, HelpingOff.help (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))

private abbrev helpingOff_help_body (mn : String) : fbody.{g+1} «Σ» :=
  SB.sandbox_body (helpingOff_help_fnsem (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn)

private theorem helpingOff_fnsems_lookup_help (mn : String) :
    PartialMap.get?
        (Mod.fnsems (HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) mn (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))))
        (fname.funid (Helping.help mn)) =
      some (some (helpingOff_help_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn)) := by
  dsimp [HelpingOff.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    HelpingOff.Mod, HelpingOff.fnsems, SMod.fnsem_to_mod,
    helpingOff_help_fnsem]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem stackOff_fl_tgt_lookup_helping_help (mn : String)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (StackOffM (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) mn ★
            (CFilter.filter (Helping.exports mn)
                (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) sp) ★
              CFilter.filter (Helping.exports mn)
                (SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ))))))
        (fname.funid (Helping.help mn)) =
      some (helpingOff_help_body (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn) := by
  have HAB := lookup_fnsems_l2
    (m1 := CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn)
    (m2 := HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
      (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»)))
    (k := fname.funid (Helping.help mn))
    (v := some (helpingOff_help_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn))
    (StackIMCommon.stackM_fnsems_lookup_helping_help_none
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    (helpingOff_fnsems_lookup_help (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)
  have Hmem : PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) sp)))
      (fname.funid (Helping.help mn)) = none := by
    exact StackIMCommon.memA_fnsems_lookup_helping_help_none
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp
  have Hsch : PartialMap.get?
      (Mod.fnsems (CFilter.filter (Helping.exports mn)
        (SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ))))
      (fname.funid (Helping.help mn)) = none := by
    exact StackIMCommon.schI_fnsems_lookup_helping_help_none
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
  have HC := lookup_fnsems_None
    (m1 := CFilter.filter (Helping.exports mn)
      (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp))
    (m2 := CFilter.filter (Helping.exports mn)
      (SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
    (k := fname.funid (Helping.help mn)) Hmem Hsch
  have Hfull := lookup_fnsems_r2
    (m1 := StackOffM (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn)
    (m2 := CFilter.filter (Helping.exports mn)
        (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp) ★
      CFilter.filter (Helping.exports mn)
        (SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
    (k := fname.funid (Helping.help mn))
    (v := some (helpingOff_help_fnsem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) mn)) HAB HC
  unfold helpingOff_help_body
  rw [sandbox_fnsemmap_lookup, Hfull]
  rfl

private theorem stackA_fnsems_lookup_new_stack :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name StackHdr.new_stack.{g+1})) =
      some (some (stackA_new_stack_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))) := by
  dsimp [CRIS.StackA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackA.Mod, CRIS.StackA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem stackA_fnsems_lookup_push :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name StackHdr.push.{g+1})) =
      some (some (stackA_push_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))) := by
  dsimp [CRIS.StackA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackA.Mod, CRIS.StackA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem stackA_fnsems_lookup_pop :
    PartialMap.get?
        (Mod.fnsems (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name StackHdr.pop.{g+1})) =
      some (some (stackA_pop_fnsem (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))) := by
  dsimp [CRIS.StackA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackA.Mod, CRIS.StackA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem stackA_fnsems_dom :
    FinMapDom.dom
        (Mod.fnsems (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ))) =
      fun fn =>
        fn = fname.funid (fn_name StackHdr.new_stack.{g+1}) ∨
        fn = fname.funid (fn_name StackHdr.push.{g+1}) ∨
        fn = fname.funid (fn_name StackHdr.pop.{g+1}) := by
  funext fn
  apply propext
  change
    (PartialMap.get?
        (Mod.fnsems (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ))) fn).isSome = true ↔ _
  dsimp [CRIS.StackA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackA.Mod, CRIS.StackA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  by_cases hnew : fn = fname.funid (fn_name StackHdr.new_stack.{g+1})
  · subst fn
    rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
    simp
  · have hnew_ne : fname.funid (fn_name StackHdr.new_stack.{g+1}) ≠ fn := by
      intro h
      exact hnew h.symm
    rw [Iris.Std.LawfulPartialMap.ofList_cons,
      Iris.Std.lookup_insert_ne hnew_ne]
    by_cases hpush : fn = fname.funid (fn_name StackHdr.push.{g+1})
    · subst fn
      rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
      simp [hnew]
    · have hpush_ne : fname.funid (fn_name StackHdr.push.{g+1}) ≠ fn := by
        intro h
        exact hpush h.symm
      rw [Iris.Std.LawfulPartialMap.ofList_cons,
        Iris.Std.lookup_insert_ne hpush_ne]
      by_cases hpop : fn = fname.funid (fn_name StackHdr.pop.{g+1})
      · subst fn
        rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
        simp [hnew, hpush]
      · have hpop_ne : fname.funid (fn_name StackHdr.pop.{g+1}) ≠ fn := by
          intro h
          exact hpop h.symm
        rw [Iris.Std.LawfulPartialMap.ofList_cons,
          Iris.Std.lookup_insert_ne hpop_ne]
        simp [PartialMap.ofList, PartialMap.get?, hnew, hpush, hpop]

private theorem stackA_fnsems_all_some :
    FinMap.map_Forall
      (fun _ (v : Option (mod_fnsem.{g+1} «Σ»)) => v.isSome = true)
      (Mod.fnsems (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ))) := by
  intro fn v Hlookup
  dsimp [CRIS.StackA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.StackA.Mod, CRIS.StackA.fnsems] at Hlookup
  rw [cStart_lookup_extTreeMap_map] at Hlookup
  by_cases hnew : fn = fname.funid (fn_name StackHdr.new_stack.{g+1})
  · subst fn
    rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert] at Hlookup
    cases Hlookup
    rfl
  · have hnew_ne : fname.funid (fn_name StackHdr.new_stack.{g+1}) ≠ fn := by
      intro h
      exact hnew h.symm
    rw [Iris.Std.LawfulPartialMap.ofList_cons,
      Iris.Std.lookup_insert_ne hnew_ne] at Hlookup
    by_cases hpush : fn = fname.funid (fn_name StackHdr.push.{g+1})
    · subst fn
      rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert] at Hlookup
      cases Hlookup
      rfl
    · have hpush_ne : fname.funid (fn_name StackHdr.push.{g+1}) ≠ fn := by
        intro h
        exact hpush h.symm
      rw [Iris.Std.LawfulPartialMap.ofList_cons,
        Iris.Std.lookup_insert_ne hpush_ne] at Hlookup
      by_cases hpop : fn = fname.funid (fn_name StackHdr.pop.{g+1})
      · subst fn
        rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert] at Hlookup
        cases Hlookup
        rfl
      · have hpop_ne : fname.funid (fn_name StackHdr.pop.{g+1}) ≠ fn := by
          intro h
          exact hpop h.symm
        rw [Iris.Std.LawfulPartialMap.ofList_cons,
          Iris.Std.lookup_insert_ne hpop_ne] at Hlookup
        simp only [PartialMap.ofList, List.foldr] at Hlookup
        have Hnone : PartialMap.get?
            (∅ : fnsemmap.{g+1} «Σ») fn = none := Iris.Std.lookup_empty
        change Option.map (Option.map (SMod.fnsem_to_mod (Γ := Γ)
          (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)))
          (PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fn) = some v at Hlookup
        rw [Hnone] at Hlookup
        cases Hlookup

@[rocq_alias StackIA.ctxr]
theorem ctxr (sp : specmap.{g+1} «Σ») :
    @help_init_cond «Σ»
        (subHG_helpingGS (Γ := Γ) («Σ» := «Σ»)
          (inferInstance : helpingGS.{g} Γ.toGRA)) ⊢
      ctx_refines (Γ := Γ) (α := α) (β := β)
        (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) ★
          MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp ★
          SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
        (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) ★
          MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp ★
          SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) := by
  letI : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ»)
      (inferInstance : helpingGS.{g} Γ.toGRA)
  letI : concGS «Σ» :=
    crisG_conc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
  iintro H
  iapply (helping_main (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ)
    (fun mn => CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn)
    (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    (CRIS.StackI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
    (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))) $$ H
  · iintro %mn HE
    simp only [CFilter.filter_app]
    rw [mod_rotate_last, mod_rotate_last]
    iapply (main_adequacy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ)
      (StackIM.StackIMod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) mn sp)
      (StackIM.StackMMod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) mn sp))
    iapply (StackIM.sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn sp)
    iexact HE
  · iintro %mn
    let fMem : Mod.t.{g+1} «Σ» :=
      CFilter.filter (Helping.exports mn)
        (MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
    let fSch : Mod.t.{g+1} «Σ» :=
      CFilter.filter (Helping.exports mn)
        (SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    let C : Mod.t.{g+1} «Σ» := fMem ★ fSch
    simp only [CFilter.filter_app]
    change (⊢@{iProp «Σ»} ctx_refines
      ((CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn ★ C) ★
        HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
          (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»)))
      (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) ★ C))
    rw [← mod_add_assoc
      (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) mn) C
      (HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
        (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»)))]
    rw [Mod.add_comm C
      (HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
        (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»)))]
    rw [mod_add_assoc
      (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) mn)
      (HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
        (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))) C]
    iapply (main_adequacy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ)
      ((CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn ★
        HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
          (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))) ★ C)
      (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) ★ C))
    iapply (ISim_reflR contextuality.open
      (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ))
      (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn ★
        HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
          (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))) C
      (fun STATE : stateGS «Σ» =>
        state_init_tgt ({mn} : GSet String) (∅ : initMap.{g+1}) STATE))
    · iintro %STATE
      iunfold ISim.init_ist
      iintro %WF
      isplitl []
      · ipure_intro
        exact List.nil_subperm
      · iintro SRC TGT
        have Hscopes :
            (LawfulSet.ofList (Mod.scopes
              (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) mn ★
                HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
                  (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»)))) :
                GSet String) = ({mn} : GSet String) := by
          ext scope
          rw [← LawfulSet.mem_ofList, LawfulSet.mem_singleton]
          simp only [Mod.add, Mod.scopes, CRIS.StackM.t, SMod.to_mod,
            SMod.scopes, CRIS.StackM.Mod, CRIS.StackM.scopes,
            HelpingOff.t, HelpingOff.Mod, HelpingOff.scopes,
            List.nil_append]
          rw [(merge_sort_Permutation Iris.Std.String.le _).mem_iff]
          simp
        have Hinit : Mod.initial_st
              (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) mn ★
                HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
                  (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))) =
            (∅ : initMap.{g+1}) := by
          rfl
        ieval (rewrite [Hscopes, Hinit]) in TGT
        iexact TGT
    · iintro %STATE
      iunfold ISim.sim_funs
      iintro %WF
      isplitl []
      · ipure_intro
        constructor
        · exact stackA_fnsems_all_some (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ)
        · intro fn Hfn
          rw [stackA_fnsems_dom (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ)] at Hfn
          rw [Mod.dom_fnsems_add]
          left
          rcases Hfn with Hnew | Hpush | Hpop
          · subst fn
            exact Iris.Std.elem_of_dom_2
              (StackIMCommon.stackM_fnsems_lookup_new_stack
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
          · subst fn
            exact Iris.Std.elem_of_dom_2
              (StackIMCommon.stackM_fnsems_lookup_push
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
          · subst fn
            exact Iris.Std.elem_of_dom_2
              (StackIMCommon.stackM_fnsems_lookup_pop
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
      · iintro %fn %Hfn
        rw [stackA_fnsems_dom (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ)] at Hfn
        rcases Hfn with Hnew | Hpush | Hpop
        · subst fn
          iunfold ISim.sim_fun
          iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
          have HsrcDom : fname.funid (fn_name StackHdr.new_stack.{g+1}) ∈
              FinMapDom.dom (Mod.fnsems
                (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ))) := Iris.Std.elem_of_dom_2
            (stackA_fnsems_lookup_new_stack (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ))
          have HstackDom : fname.funid (fn_name StackHdr.new_stack.{g+1}) ∈
              FinMapDom.dom (Mod.fnsems
                (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ) mn)) := Iris.Std.elem_of_dom_2
            (StackIMCommon.stackM_fnsems_lookup_new_stack
              (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
          have HtgtDom : fname.funid (fn_name StackHdr.new_stack.{g+1}) ∈
              FinMapDom.dom (Mod.fnsems
                (StackOffM (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ) mn)) := by
            rw [Mod.dom_fnsems_add]
            exact Or.inl HstackDom
          have WFTbase : Mod.wf
              (StackOffM (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) mn) :=
            (Mod.add_wf_inv
              (StackOffM (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) mn) C WFT).1
          have WFTstack : Mod.wf
              (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) mn) :=
            (Mod.add_wf_inv
              (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) mn)
              (HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
                (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))) WFTbase).1
          rw [ISim.fnsem_ext_lookup _ _ _ _ EXTS (by
            rw [dom_sandbox_fnsemmap _ WFS.wf_fns, Mod.dom_fnsems_add]
            exact Or.inl HsrcDom)] at Hfs
          rw [cStart_sandbox_lookup_fnsems_l_2
            (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ)) C _ WFS HsrcDom] at Hfs
          rw [sandbox_fnsemmap_lookup,
            stackA_fnsems_lookup_new_stack (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ)] at Hfs
          simp only [Option.bind, Option.map] at Hfs
          cases Hfs
          iexists (StackIMCommon.stackM_new_stack_body
            (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
          isplitl []
          · ipure_intro
            apply ISim.fnsem_ext_weaken EXTT
            rw [cStart_sandbox_lookup_fnsems_l_2
              (StackOffM (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) mn) C _ WFT HtgtDom]
            rw [cStart_sandbox_lookup_fnsems_l_2
              (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) mn)
              (HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
                (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))) _
              WFTbase HstackDom]
            rw [sandbox_fnsemmap_lookup,
              StackIMCommon.stackM_fnsems_lookup_new_stack
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn]
            rfl
          · _cStart_fun_body
            rename_i arg
            irename: (iprop(state_init_tgt ({mn} : GSet String)
              (∅ : initMap.{g+1}) STATE ∗ IstEq (STATE := STATE) C)) => IST
            try unfold stackA_new_stack_body
            try unfold StackIMCommon.stackM_new_stack_body
            try unfold stackA_new_stack_fnsem
            try unfold StackIMCommon.stackM_new_stack_fnsem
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
            try dsimp only
            unfold CRIS.StackA.new_stack CRIS.StackM.new_stack
            cNormS
            cNormT
            iapply wsim_tau_src
            iapply wsim_tau_tgt
            aStepS (N nU) ⟨%v, %Harg⟩
            ihave HP : ∃ v' : List val.{g+1},
                ⌜arg = (((v' : List val.{g+1})↑) : Any.t.{g+1})⌝ $$ []
            ·
              iexists v
              ipure_intro
              exact Harg
            aForceT N with HP
            cStepsT
            cNormS
            iapply tac_wsim_yield_N_N
            · rfl
            · rfl
            · exact msk_scp_true_img CRIS.StackM.scopes
            · simp [CRIS.StackM.scopes, msk_scp, msk_true,
                subevent_call_cris_eq]
            · exact Iris.Std.LawfulSet.subset_refl
            · rfl
            · iframe
              iintro IST
              cStepsT
              iintro %q
              rcases q with ⟨q, ⟨⟩⟩
              cStepsT
              iintro Hq
              sYieldS
              cForceS (q, ULift.up ())
              cStep
              icases Hq with ⟨WINV, Hstack⟩
              isplitl [WINV]
              · iapply own_bupd_intro
                iexact WINV
              · isplitl [Hstack]
                · iexact Hstack
                · iunfold ist_with_eq
                  isplitl []
                  · ipure_intro
                    rfl
                  · iexact IST
        · subst fn
          iunfold ISim.sim_fun
          iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
          have HsrcDom : fname.funid (fn_name StackHdr.push.{g+1}) ∈
              FinMapDom.dom (Mod.fnsems
                (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ))) := Iris.Std.elem_of_dom_2
            (stackA_fnsems_lookup_push (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ))
          have HstackDom : fname.funid (fn_name StackHdr.push.{g+1}) ∈
              FinMapDom.dom (Mod.fnsems
                (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ) mn)) := Iris.Std.elem_of_dom_2
            (StackIMCommon.stackM_fnsems_lookup_push
              (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
          have HtgtDom : fname.funid (fn_name StackHdr.push.{g+1}) ∈
              FinMapDom.dom (Mod.fnsems
                (StackOffM (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ) mn)) := by
            rw [Mod.dom_fnsems_add]
            exact Or.inl HstackDom
          have WFTbase : Mod.wf
              (StackOffM (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) mn) :=
            (Mod.add_wf_inv
              (StackOffM (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) mn) C WFT).1
          rw [ISim.fnsem_ext_lookup _ _ _ _ EXTS (by
            rw [dom_sandbox_fnsemmap _ WFS.wf_fns, Mod.dom_fnsems_add]
            exact Or.inl HsrcDom)] at Hfs
          rw [cStart_sandbox_lookup_fnsems_l_2
            (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ)) C _ WFS HsrcDom] at Hfs
          rw [sandbox_fnsemmap_lookup,
            stackA_fnsems_lookup_push (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ)] at Hfs
          simp only [Option.bind, Option.map] at Hfs
          cases Hfs
          iexists (StackIMCommon.stackM_push_body
            (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
          isplitl []
          · ipure_intro
            apply ISim.fnsem_ext_weaken EXTT
            rw [cStart_sandbox_lookup_fnsems_l_2
              (StackOffM (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) mn) C _ WFT HtgtDom]
            rw [cStart_sandbox_lookup_fnsems_l_2
              (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) mn)
              (HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
                (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))) _
              WFTbase HstackDom]
            rw [sandbox_fnsemmap_lookup,
              StackIMCommon.stackM_fnsems_lookup_push
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn]
            rfl
          · _cStart_fun_body
            rename_i arg
            irename: (iprop(state_init_tgt ({mn} : GSet String)
              (∅ : initMap.{g+1}) STATE ∗ IstEq (STATE := STATE) C)) => IST
            try unfold stackA_push_body
            try unfold StackIMCommon.stackM_push_body
            try unfold stackA_push_fnsem
            try unfold StackIMCommon.stackM_push_fnsem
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
            try dsimp only
            unfold CRIS.StackA.push CRIS.StackM.push
            cNormS
            cNormT
            iapply wsim_tau_src
            iapply wsim_tau_tgt
            aStepS (N xU) Hpre
            rcases xU with ⟨⟨v, γs⟩⟩
            icases Hpre with ⟨%s, %Harg, %n, Hstack⟩
            ihave HP : ∃ s' : val.{g+1},
                ⌜arg = ((([s', v] : List val.{g+1})↑) : Any.t.{g+1})⌝ ∗
                  ∃ n' : level,
                    is_stack (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                      (τ := τ) N n' γs s' $$ [Hstack]
            · iexists s
              isplitl []
              · ipure_intro
                exact Harg
              · iexists n
                iexact Hstack
            _atomicRewriteT (symm; apply itreeS.bind_ret_r)
            iapply (tac_atomic_fun_tgt
              (x_t := (ULift.up (v, γs) : StackPushMeta.{g})) (N := N))
            · intro T
              simp [msk_scp, msk_true, subevent_core_cris_eq, subevent_ag_cris_eq]
            · intro P
              simp [msk_scp, msk_true, subevent_core_cris_eq, subevent_ag_cris_eq]
            · exact Iris.Std.LawfulSet.subset_refl
            · iframe HP
              cStepsT
              cNormT
              have hEmptySp :
                  (∅ : specmap.{g+1} «Σ»).1 =
                    (∅ : GMap fname (fspec_rel.{g+1} «Σ»)) := by
                rfl
              rw [hEmptySp, Iris.Std.lookup_empty]
              cStepsT
              iapply (wsim_inline_tgt
                (f_t := helpingOff_run_body (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β) (τ := τ) mn))
              · apply ISim.fnsem_ext_weaken EXTT
                simpa [C, fMem, fSch] using
                  (stackOff_fl_tgt_lookup_helping_run
                    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                    (τ := τ) mn sp)
              · unfold helpingOff_run_body helpingOff_run_fnsem
                unfold SB.sandbox_body
                dsimp only [Prod.fst, Prod.snd]
                unfold SModTr.trans_fnsem SModTr.HoareFun
                try unfold fsp_some
                try dsimp only
                try unfold SModTr.takeFSpec
                try unfold SModTr.takeAny
                try unfold SModTr.chooseAny
                try unfold SModTr.triggerAssume
                try unfold SModTr.triggerGuarantee
                try unfold cfunU
                try dsimp only
                cNormT
                cStepsT
                unfold HelpingOff.run
                cNormT
                cStepsT
                aUnfoldS
                aUnfoldT
                cNormS
                iapply tac_wsim_yield_N_N
                · rfl
                · rfl
                · exact msk_scp_true_img CRIS.StackM.scopes
                · simp [CRIS.StackM.scopes, msk_scp, msk_true,
                    subevent_call_cris_eq]
                · exact Iris.Std.LawfulSet.subset_refl
                · rfl
                · iframe
                  iintro IST
                  sYieldS
                  cStepsS
                  iintro %lU
                  cStepsS
                  iintro Hstack
                  unfold CRIS.StackM.jobCode
                  letI hHelpArgDown : COptionNorm
                      (SAny.downcast
                        (T := StackJobArgSAny.{g})
                        (stack_help_arg_sany v γs))
                      (some (StackHdr.val_shrink v, γs)) :=
                    ⟨by
                      exact SAny.upcast_downcast
                        (T := StackJobArgSAny.{g})
                        (StackHdr.val_shrink v, γs)⟩
                  rw [hHelpArgDown.eq]
                  cNormT
                  rw [StackHdr.val_lift_shrink]
                  cNormT
                  letI cMaskPassInnerTake :
                      CMaskPass (msk_pure («Σ» := «Σ»))
                        (subevent
                          (E := coreE.{g+1})
                          (F := crisE.{g+1} «Σ»)
                          StackListMeta.{g}
                          (coreE.Take StackListMeta.{g})) :=
                    { eq := by
                        simp [msk_pure, SB.msk_default,
                          subevent_core_cris_eq] }
                  letI cMaskPassInnerAssume :
                      CMaskPass (msk_pure («Σ» := «Σ»))
                        (subevent
                          (E := agE.{g+1} «Σ»)
                          (F := crisE.{g+1} «Σ»)
                          EventUnit.{g+1}
                          (agE.Assume (stack_content γs lU.down))) :=
                    { eq := by
                        simp [msk_pure, SB.msk_default,
                          subevent_ag_cris_eq] }
                  cForceT lU
                  cForcesT
                  iframe
                  letI cMaskPassInnerGuarantee :
                      CMaskPass (msk_pure («Σ» := «Σ»))
                        (subevent
                          (E := agE.{g+1} «Σ»)
                          (F := crisE.{g+1} «Σ»)
                          EventUnit.{g+1}
                          (agE.Guarantee
                            (stack_content γs (v :: lU.down)))) :=
                    { eq := by
                        simp [msk_pure, SB.msk_default,
                          subevent_ag_cris_eq] }
                  cStepsT
                  iintro Hstack
                  cForceS (Sum.inr
                    (((Vundef : val.{g+1})↑) : Any.t.{g+1}))
                  cForcesS
                  iframe
                  simp [ITree.on_left]
                  simp only [itreeS.bind_ret_l, itreeS.bind_ret_r,
                    SRed.ret, SBRed.ret]
                  cNormT
                  cNormS
                  iapply tac_wsim_yield_N_N
                  · rfl
                  · rfl
                  · exact msk_scp_true_img CRIS.StackM.scopes
                  · simp [CRIS.StackM.scopes, msk_scp, msk_true,
                      subevent_call_cris_eq]
                  · exact Iris.Std.LawfulSet.subset_refl
                  · set_solver
                  · iframe
                    iintro IST
                    cNormT
                    cStepT
                    iapply tac_wsim_yield_N_N
                    · rfl
                    · rfl
                    · exact msk_scp_true_img CRIS.StackM.scopes
                    · simp [CRIS.StackM.scopes, msk_scp, msk_true,
                        subevent_call_cris_eq]
                    · exact Iris.Std.LawfulSet.subset_refl
                    · set_solver
                    · iframe
                      iintro IST
                      cNormT
                      sYieldS
                      cStepsT
                      iintro ⟨WINV, _⟩
                      cStep
                      isplitl [WINV]
                      · iapply own_bupd_intro
                        iexact WINV
                      · isplitl []
                        · ipure_intro
                          trivial
                        · iunfold ist_with_eq
                          isplitl []
                          · ipure_intro
                            rfl
                          · iexact IST
        · subst fn
          iunfold ISim.sim_fun
          iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
          have HsrcDom : fname.funid (fn_name StackHdr.pop.{g+1}) ∈
              FinMapDom.dom (Mod.fnsems
                (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ))) := Iris.Std.elem_of_dom_2
            (stackA_fnsems_lookup_pop (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ))
          have HstackDom : fname.funid (fn_name StackHdr.pop.{g+1}) ∈
              FinMapDom.dom (Mod.fnsems
                (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ) mn)) := Iris.Std.elem_of_dom_2
            (StackIMCommon.stackM_fnsems_lookup_pop
              (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
          have HtgtDom : fname.funid (fn_name StackHdr.pop.{g+1}) ∈
              FinMapDom.dom (Mod.fnsems
                (StackOffM (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ) mn)) := by
            rw [Mod.dom_fnsems_add]
            exact Or.inl HstackDom
          have WFTbase : Mod.wf
              (StackOffM (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) mn) :=
            (Mod.add_wf_inv
              (StackOffM (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) mn) C WFT).1
          rw [ISim.fnsem_ext_lookup _ _ _ _ EXTS (by
            rw [dom_sandbox_fnsemmap _ WFS.wf_fns, Mod.dom_fnsems_add]
            exact Or.inl HsrcDom)] at Hfs
          rw [cStart_sandbox_lookup_fnsems_l_2
            (CRIS.StackA.t (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ)) C _ WFS HsrcDom] at Hfs
          rw [sandbox_fnsemmap_lookup,
            stackA_fnsems_lookup_pop (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ)] at Hfs
          simp only [Option.bind, Option.map] at Hfs
          cases Hfs
          iexists (StackIMCommon.stackM_pop_body
            (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
          isplitl []
          · ipure_intro
            apply ISim.fnsem_ext_weaken EXTT
            rw [cStart_sandbox_lookup_fnsems_l_2
              (StackOffM (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) mn) C _ WFT HtgtDom]
            rw [cStart_sandbox_lookup_fnsems_l_2
              (CRIS.StackM.t (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) mn)
              (HelpingOff.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn
                (CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))) _
              WFTbase HstackDom]
            rw [sandbox_fnsemmap_lookup,
              StackIMCommon.stackM_fnsems_lookup_pop
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn]
            rfl
          · _cStart_fun_body
            rename_i arg
            irename: (iprop(state_init_tgt ({mn} : GSet String)
              (∅ : initMap.{g+1}) STATE ∗ IstEq (STATE := STATE) C)) => IST
            try unfold stackA_pop_body
            try unfold StackIMCommon.stackM_pop_body
            try unfold stackA_pop_fnsem
            try unfold StackIMCommon.stackM_pop_fnsem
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
            try dsimp only
            unfold CRIS.StackA.pop CRIS.StackM.pop
            cNormS
            cNormT
            iapply wsim_tau_src
            iapply wsim_tau_tgt
            aStepS (N γsU) Hpre
            rcases γsU with ⟨γs⟩
            icases Hpre with ⟨%s, %Harg, %n, Hstack⟩
            ihave HP : ∃ s' : val.{g+1},
                ⌜arg = ((([s'] : List val.{g+1})↑) : Any.t.{g+1})⌝ ∗
                  ∃ n' : level,
                    is_stack (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                      (τ := τ) N n' γs s' $$ [Hstack]
            · iexists s
              isplitl []
              · ipure_intro
                exact Harg
              · iexists n
                iexact Hstack
            _atomicRewriteT (symm; apply itreeS.bind_ret_r)
            iapply (tac_atomic_fun_tgt
              (x_t := (ULift.up γs : StackPopMeta.{g})) (N := N))
            · intro T
              simp [msk_scp, msk_true, subevent_core_cris_eq, subevent_ag_cris_eq]
            · intro P
              simp [msk_scp, msk_true, subevent_core_cris_eq, subevent_ag_cris_eq]
            · exact Iris.Std.LawfulSet.subset_refl
            · iframe HP
              aAddY
              cNormS
              cNormT
              iapply tac_wsim_yield_N_N
              · rfl
              · rfl
              · exact msk_scp_true_img CRIS.StackM.scopes
              · simp [CRIS.StackM.scopes, msk_scp, msk_true,
                  subevent_call_cris_eq]
              · exact Iris.Std.LawfulSet.subset_refl
              · rfl
              · iframe
                iintro IST
                cStepsT
                iintro %bU
                rcases bU with ⟨b⟩
                cases b
                · cNormT
                  sYieldS
                  cNormT
                  _atomicRewriteS (symm; apply itreeS.bind_ret_r)
                  iapply tac_atomic_sem_funsem
                  · rfl
                  · rfl
                  · exact msk_scp_true_img CRIS.StackM.scopes
                  · simp [CRIS.StackM.scopes, msk_scp, msk_true,
                      subevent_call_cris_eq]
                  · exact Iris.Std.LawfulSet.subset_refl
                  · rfl
                  · iframe
                    iexists 0
                    rw [atomicUpdate_unseal]
                    unfold atomicUpdateDef
                    iapply (greatest_fixpoint_coiter
                      (Φ := fun _ : PUnit.{g+2} => iprop(emp)))
                    · iintro !> %unit Hemp
                      cases unit
                      unfold atomicUpdatePre
                      iapply aacc_intro
                      · exact Iris.Std.LawfulSet.empty_subset
                      · iintro %lU Hstack'
                        iapply own_bupd_intro
                        iexists lU
                        isplitl [Hstack']
                        · iexact Hstack'
                        · isplit
                          · iintro Hstack'
                            imodintro
                            isplitl [Hstack']
                            · iexact Hstack'
                            · iemp_intro
                          · iintro %ret_t Hstack'
                            iapply own_bupd_intro
                            iexists ret_t
                            isplitl [Hstack']
                            · iexact Hstack'
                            · imodintro
                              iintro IST
                              cStepsT
                              iintro Hq
                              sYieldS
                              cStep
                              icases Hq with ⟨WINV, Hret⟩
                              isplitl [WINV]
                              · iapply own_bupd_intro
                                iexact WINV
                              · isplitl [Hret]
                                · iexact Hret
                                · iunfold ist_with_eq
                                  isplitl []
                                  · ipure_intro
                                    rfl
                                  · iexact IST
                    · iemp_intro
                · cNormT
                  cStepsT
                  cNormT
                  have hEmptySp :
                      (∅ : specmap.{g+1} «Σ»).1 =
                        (∅ : GMap fname (fspec_rel.{g+1} «Σ»)) := by
                    rfl
                  rw [hEmptySp, Iris.Std.lookup_empty]
                  cStepsT
                  iapply (wsim_inline_tgt
                    (f_t := helpingOff_help_body (Γ := Γ) («Σ» := «Σ»)
                      (α := α) (β := β) (τ := τ) mn))
                  · apply ISim.fnsem_ext_weaken EXTT
                    simpa [C, fMem, fSch] using
                      (stackOff_fl_tgt_lookup_helping_help
                        (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                        (τ := τ) mn sp)
                  · unfold helpingOff_help_body helpingOff_help_fnsem
                    unfold SB.sandbox_body
                    dsimp only [Prod.fst, Prod.snd]
                    unfold SModTr.trans_fnsem SModTr.HoareFun
                    try unfold fsp_some
                    try dsimp only
                    try unfold SModTr.takeFSpec
                    try unfold SModTr.takeAny
                    try unfold SModTr.chooseAny
                    try unfold SModTr.triggerAssume
                    try unfold SModTr.triggerGuarantee
                    try unfold cfunU
                    try dsimp only
                    cNormT
                    cStepsT
                    unfold HelpingOff.help
                    letI hHelpNamespaceDown : COptionNorm
                        (Any.downcast (T := HelpNamespace.{g})
                          (Any.upcast (T := HelpNamespace.{g})
                            (ULift.up (some N))))
                        (some (ULift.up (some N))) :=
                      ⟨Any.upcast_downcast
                        (T := HelpNamespace.{g}) (ULift.up (some N))⟩
                    rw [hHelpNamespaceDown.eq]
                    cNormT
                    cStepsT
                    iapply tac_wsim_yield_N_N
                    · rfl
                    · rfl
                    · exact msk_scp_true_img CRIS.StackM.scopes
                    · simp [CRIS.StackM.scopes, msk_scp, msk_true,
                        subevent_call_cris_eq]
                    · exact Iris.Std.LawfulSet.subset_refl
                    · rfl
                    · iframe
                      iintro IST
                      sYieldS
                      cNormT
                      cStepsT
                      _atomicRewriteS (symm; apply itreeS.bind_ret_r)
                      iapply tac_atomic_sem_funsem
                      · rfl
                      · rfl
                      · exact msk_scp_true_img CRIS.StackM.scopes
                      · simp [CRIS.StackM.scopes, msk_scp, msk_true,
                          subevent_call_cris_eq]
                      · exact Iris.Std.LawfulSet.subset_refl
                      · rfl
                      · iframe
                        iexists 0
                        rw [atomicUpdate_unseal]
                        unfold atomicUpdateDef
                        iapply (greatest_fixpoint_coiter
                          (Φ := fun _ : PUnit.{g+2} => iprop(emp)))
                        · iintro !> %unit Hemp
                          cases unit
                          unfold atomicUpdatePre
                          iapply aacc_intro
                          · exact Iris.Std.LawfulSet.empty_subset
                          · iintro %lU Hstack'
                            iapply own_bupd_intro
                            iexists lU
                            isplitl [Hstack']
                            · iexact Hstack'
                            · isplit
                              · iintro Hstack'
                                imodintro
                                isplitl [Hstack']
                                · iexact Hstack'
                                · iemp_intro
                              · iintro %ret_t Hstack'
                                iapply own_bupd_intro
                                iexists ret_t
                                isplitl [Hstack']
                                · iexact Hstack'
                                · imodintro
                                  iintro IST
                                  cStepsT
                                  iintro Hq
                                  sYieldS
                                  cStep
                                  icases Hq with ⟨WINV, Hret⟩
                                  isplitl [WINV]
                                  · iapply own_bupd_intro
                                    iexact WINV
                                  · isplitl [Hret]
                                    · iexact Hret
                                    · iunfold ist_with_eq
                                      isplitl []
                                      · ipure_intro
                                        rfl
                                      · iexact IST
                        · iemp_intro

end StackIA

end

end CRIS
