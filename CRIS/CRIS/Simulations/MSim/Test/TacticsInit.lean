/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.TacticsInit

@[expose] public section

/-! # Branch tests for MSim initialization tactics -/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open itreeS
open Paco
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra
open scoped PartialMap

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section StartModSim

universe g

variable {Γ : HRA.{g+1}}
variable {sigma : GRA.{g+1}}
variable {α : GAT.t.{g+1}} {β : GATIntp.t (iProp sigma) α}
variable {τ : TypG.t.{g+1}}
variable [subHG Γ sigma] [invGS Γ sigma α] [crisG Γ sigma α β τ]

variable (ctx : contextuality)
variable (A : Mod.t.{g} sigma)
variable (B : Mod.t.{g} sigma)
variable (C : Mod.t.{g} sigma)

-- Pins `cStartModSim`: Coq first branch, `eapply ISim_reflR; [...]`.
example
    (Hdom : ∀ fn, fn ∈ FinMapDom.dom (Mod.fnsems A) →
      fn ∈ FinMapDom.dom (Mod.fnsems B))
    (Hscp : List.Subperm (Mod.scopes A) (Mod.scopes B))
    (Hnodup : Mod.wf B →
      FinMap.map_Forall
        (fun _ (v : Option (mod_fnsem.{g} sigma)) => v.isSome = true)
        (Mod.fnsems A))
    (Hsim : ∀ [STATE : stateGS sigma] fn, fn ∈ FinMapDom.dom (Mod.fnsems A) →
      ⊢@{iProp sigma} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
        ctx (A ★ C) (B ★ C)
        iprop((emp : iProp sigma) ∗ IstEq C) fn) :
    ⊢@{iProp sigma} ISim.t (Γ := Γ) (α := α) (β := β)
      ctx (A ★ C) (B ★ C) := by
  cStartModSim (fun _ => (emp : iProp sigma))
  all_goals
    first
    | exact Hscp
    | exact Hnodup
    | solve_by_elim [Hdom]
    | iemp_intro
    | (rename_i fn Hfn; iapply (Hsim fn Hfn))

section ConstructorBranch

variable (m : Mod.t.{g} sigma)

-- Pins `cStartModSim`: Coq second branch, `econs; intros Hwf; [...]`.
example
    (Hnodup : Mod.wf m →
      FinMap.map_Forall
        (fun _ (v : Option (mod_fnsem.{g} sigma)) => v.isSome = true)
        (Mod.fnsems m))
    (Hfun : ∀ [STATE : stateGS sigma] fn, ⊢@{iProp sigma}
      ISim.sim_fun (Γ := Γ) (α := α) (β := β)
        ctx m m (emp : iProp sigma) fn) :
    ⊢@{iProp sigma} ISim.t (Γ := Γ) (α := α) (β := β)
      ctx m m := by
  cStartModSim (fun _ => (emp : iProp sigma))
  all_goals
    first
    | exact Hnodup
    | iemp_intro
    | exact Hfun _

-- Pins Rocq's fallback shape `P ⊢ ISim.t ...`: the premise is introduced
-- and assigned only to the initial-state branch.
example (P : iProp sigma)
    (Hnodup : Mod.wf m →
      FinMap.map_Forall
        (fun _ (v : Option (mod_fnsem.{g} sigma)) => v.isSome = true)
        (Mod.fnsems m))
    (Hfun : ∀ [STATE : stateGS sigma] fn, ⊢@{iProp sigma}
      ISim.sim_fun (Γ := Γ) (α := α) (β := β)
        ctx m m P fn) :
    P ⊢@{iProp sigma} ISim.t (Γ := Γ) (α := α) (β := β)
      ctx m m := by
  cStartModSim (fun _ => P)
  all_goals
    first
    | exact Hnodup
    | iassumption
    | exact Hfun _

end ConstructorBranch

end StartModSim

section StartFunSim

universe g

variable {Γ : HRA.{g+1}}
variable {sigma : GRA.{g+1}}
variable {α : GAT.t.{g+1}} {β : GATIntp.t (iProp sigma) α}
variable {τ : TypG.t.{g+1}}
variable [subHG Γ sigma] [invGS Γ sigma α] [crisG Γ sigma α β τ]

noncomputable def startFunFalseMask : emask.{g} sigma :=
  fun _ _ => false

noncomputable def startFunSingletonMod
    (fn : fname) (body : fbody.{g} sigma) : Mod.t.{g} sigma :=
  { scopes := []
    fnsems := ({[fn := some (startFunFalseMask (sigma := sigma), body)]} :
      fnsemMap.{g} sigma)
    initial_st := ∅
    sorted_scopes := List.Pairwise.nil
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get?
          ({[fn := some (startFunFalseMask (sigma := sigma), body)]} :
            fnsemMap.{g} sigma) fno with
      | none =>
          simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none =>
              simp [hlookup] at hx
          | some kb =>
              simp [hlookup] at hx
              subst x
              rw [Iris.Std.lookup_singleton_Some] at hlookup
              rcases hlookup with ⟨_, hkb⟩
              injection hkb with hkb'
              subst kb
              constructor
              · intro k v htrue
                simp [startFunFalseMask] at htrue
              · intro k htrue
                simp [startFunFalseMask] at htrue
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{g}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

noncomputable abbrev startFunNestedRightMod
    (fn : fname) (body : fbody.{g} sigma) : Mod.t.{g} sigma :=
  Mod.empty.{g} sigma ★
    (Mod.empty.{g} sigma ★ startFunSingletonMod fn body)

noncomputable abbrev startFunLinkedLeftMod
    (fn : fname) (body : fbody.{g} sigma) : Mod.t.{g} sigma :=
  startFunSingletonMod fn body ★ Mod.empty.{g} sigma

noncomputable abbrev startFunLinkedRightMod
    (fn : fname) (body : fbody.{g} sigma) : Mod.t.{g} sigma :=
  Mod.empty.{g} sigma ★ startFunSingletonMod fn body

variable [STATE : stateGS sigma] (Ist : iProp sigma)

def startFunRetBody : fbody.{g} sigma :=
  fun arg => Ret arg

-- Pins the leaf lookup and the direct-tree continuation generated by
-- `ISim.sim_fun`.
example :
    ⊢@{iProp sigma} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (startFunSingletonMod fname.entry (startFunRetBody (sigma := sigma)))
      (startFunSingletonMod fname.entry (startFunRetBody (sigma := sigma)))
      Ist fname.entry := by
  unfold startFunSingletonMod startFunRetBody
  cStartFunSim
  iapply wsim_ret
  iunfold ist_with_eq
  isplitl []
  · ipure_intro
    rfl
  · iassumption

-- The first linked component contains the function.
example :
    ⊢@{iProp sigma} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (startFunLinkedLeftMod fname.entry (startFunRetBody (sigma := sigma)))
      (startFunLinkedLeftMod fname.entry (startFunRetBody (sigma := sigma)))
      Ist fname.entry := by
  unfold startFunLinkedLeftMod startFunSingletonMod startFunRetBody Mod.empty
  cStartFunSim
  iapply wsim_ret
  iunfold ist_with_eq
  isplitl []
  · ipure_intro
    rfl
  · iassumption

-- Both first components miss, so lookup descends through two right links.
example :
    ⊢@{iProp sigma} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (startFunNestedRightMod fname.entry (startFunRetBody (sigma := sigma)))
      (startFunNestedRightMod fname.entry (startFunRetBody (sigma := sigma)))
      Ist fname.entry := by
  unfold startFunNestedRightMod startFunSingletonMod startFunRetBody Mod.empty
  cStartFunSim
  iapply wsim_ret
  iunfold ist_with_eq
  isplitl []
  · ipure_intro
    rfl
  · iassumption

-- Source and target lookup normalize independently.
example :
    ⊢@{iProp sigma} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (startFunSingletonMod fname.entry (startFunRetBody (sigma := sigma)))
      (startFunLinkedRightMod fname.entry (startFunRetBody (sigma := sigma)))
      Ist fname.entry := by
  unfold startFunLinkedRightMod startFunSingletonMod startFunRetBody Mod.empty
  cStartFunSim
  iapply wsim_ret
  iunfold ist_with_eq
  isplitl []
  · ipure_intro
    rfl
  · iassumption

end StartFunSim

/- Parser/quotation smoke coverage for the startup surface. -/
macro "ctactics_init_surface_syntax" : tactic =>
  `(tactic| (try cStartModSim; try cStartFunSim))

example : True := by
  ctactics_init_surface_syntax
  trivial

end CRIS
