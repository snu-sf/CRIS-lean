module

import CRIS.Simulations.MSim.Test.TacticsInit

namespace CRIS.Test.TacticsInit

-- The full direct, framed, and common-module cases live in Test.TacticsInit.
-- A bare proposition fits neither constructor and must not be accepted.
example : True := by
  fail_if_success cStartModSim
  fail_if_success cStartModSim (fun _ => True)
  fail_if_success cStartFunSim
  trivial

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open itreeS
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

universe g
variable {Γ : HRA.{g+1}} {sigma : GRA.{g+1}} {α : GAT.t.{g+1}} {β : GATIntp.t (iProp sigma) α}
variable {τ : TypG.t.{g+1}} [subHG Γ sigma] [invGS Γ sigma α] [crisG Γ sigma α β τ]

section Inferred

variable (ctx : contextuality) (A B C m : Mod.t.{g} sigma)

-- Coq: cStartModSim_infer, common right module. The function premise
-- determines Ist and keeps the external hypothesis for the initial state.
example (P : iProp sigma)
    (Hdom : ∀ fn, fn ∈ FinMapDom.dom (Mod.fnsems A) →
      fn ∈ FinMapDom.dom (Mod.fnsems B))
    (Hscp : List.Subperm (Mod.scopes A) (Mod.scopes B))
    (Hnodup : Mod.wf B →
      FinMap.map_Forall
        (fun _ (v : Option (mod_fnsem.{g} sigma)) => v.isSome = true)
        (Mod.fnsems A))
    (Hsim : ∀ [stateGS sigma] fn, fn ∈ FinMapDom.dom (Mod.fnsems A) →
      ⊢@{iProp sigma} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
        ctx (A ★ C) (B ★ C)
        iprop(P ∗ IstEq C) fn) :
    P ⊢@{iProp sigma} ISim.t (Γ := Γ) (α := α) (β := β)
      ctx (A ★ C) (B ★ C) := by
  cStartModSim
  swap
  · rename_i fn _ Hfn
    exact Hsim fn Hfn
  · iassumption

-- Coq: cStartModSim_infer, direct constructor with a frame.
example (P : iProp sigma)
    (Hnodup : Mod.wf m →
      FinMap.map_Forall
        (fun _ (v : Option (mod_fnsem.{g} sigma)) => v.isSome = true)
        (Mod.fnsems m))
    (Hfun : ∀ [stateGS sigma] fn, ⊢@{iProp sigma}
      ISim.sim_fun (Γ := Γ) (α := α) (β := β)
        ctx m m P fn) :
    P ⊢@{iProp sigma} ISim.t (Γ := Γ) (α := α) (β := β)
      ctx m m := by
  cStartModSim
  swap
  · exact Hfun _
  · iassumption

end Inferred

variable [STATE : stateGS sigma] (Ist P : iProp sigma)

-- Coq: first [ iIntros "#?" | ... ]. The persistent premise reaches wsim.
set_option linter.unusedTactic false in
example : ⊢@{iProp sigma} iprop(□ P -∗ ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (startFunSingletonMod fname.entry (startFunRetBody (sigma := sigma)))
      (startFunSingletonMod fname.entry (startFunRetBody (sigma := sigma)))
      Ist fname.entry) := by
  unfold startFunSingletonMod startFunRetBody
  cStartFunSim
  irename: (P) => HP
  iclear HP
  iapply wsim_ret
  iunfold ist_with_eq
  isplitl []
  · ipure_intro
    rfl
  · iassumption

-- Coq: only a single wand is accepted. Once the outer premise is removed,
-- the second introduction pattern leaves plain P unavailable after iModIntro.
example : ⊢@{iProp sigma} iprop(P -∗ P -∗ ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (startFunSingletonMod fname.entry (startFunRetBody (sigma := sigma)))
      (startFunSingletonMod fname.entry (startFunRetBody (sigma := sigma)))
      Ist fname.entry) := by
  unfold startFunSingletonMod startFunRetBody
  fail_if_success cStartFunSim
  iintro _
  cStartFunSim
  fail_if_success irename: (P) => HP
  iapply wsim_ret
  iunfold ist_with_eq
  isplitl []
  · ipure_intro
    rfl
  · iassumption

-- Coq: the direct arm after entering proof mode keeps existing hypotheses.
example : ⊢@{iProp sigma} iprop(□ P -∗ ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (startFunSingletonMod fname.entry (startFunRetBody (sigma := sigma)))
      (startFunSingletonMod fname.entry (startFunRetBody (sigma := sigma)))
      Ist fname.entry) := by
  unfold startFunSingletonMod startFunRetBody
  iintro #HP
  cStartFunSim
  iclear HP
  iapply wsim_ret
  iunfold ist_with_eq
  isplitl []
  · ipure_intro
    rfl
  · iassumption

-- Coq: no matching arm for a wand with an unrelated conclusion.
example : ⊢@{iProp sigma} iprop(P -∗ P) := by
  fail_if_success cStartFunSim
  iintro HP
  iexact HP

-- Coq: after the wand arm matches, failure to prove Hbase is definitive.
example (m : Mod.t.{g} sigma)
    (H : ⊢@{iProp sigma} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open m m Ist fname.entry) :
    ⊢@{iProp sigma} iprop(□ P -∗ ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open m m Ist fname.entry) := by
  fail_if_success cStartFunSim
  iintro _
  iapply H

-- Coq: prove_inline_cond accepts an opaque module with a known lookup.
example (m : Mod.t.{g} sigma)
    (Hbase : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems m)) fname.entry =
      some (startFunRetBody (sigma := sigma))) :
    ⊢@{iProp sigma} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open m m Ist fname.entry := by
  unfold startFunRetBody at Hbase
  cStartFunSim
  iapply wsim_ret
  iunfold ist_with_eq
  isplitl []
  · ipure_intro
    rfl
  · iassumption
end CRIS.Test.TacticsInit
