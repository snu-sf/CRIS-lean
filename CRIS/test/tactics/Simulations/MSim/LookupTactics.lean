/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CRIS.Simulations.MSim.LookupTactics
import CRIS.Simulations.MSim.TacticsCommon
import CRIS.Library.APC.APCI

open CRIS Iris.Std

section

variable {«Σ» : GRA.{g+1}} (sp : specmap.{g} «Σ») (key : fname)

-- The direct equality is rewritten under a context, without closing the goal.
example (_h : PartialMap.get? sp.1 key = none) :
    (PartialMap.get? sp.1 key).isSome = false := by
  simpl_sp
  guard_target =ₛ (none : Option (fspec_rel.{g} «Σ»)).isSome = false
  rfl

-- Map weakening finds the entry even when the surrounding map is opaque.
example (v : fspec_rel.{g} «Σ»)
    (_sub : ((PartialMap.singleton key v, false) : specmap.{g} «Σ») ⊆ sp) :
    PartialMap.get? sp.1 key = some v := by
  simpl_sp
  guard_target =ₛ some v = some v
  rfl

-- The first branch must win if a direct equality and a submap are both available.
example (v : fspec_rel.{g} «Σ») (_h : PartialMap.get? sp.1 key = none)
    (_sub : ((PartialMap.singleton key v, false) : specmap.{g} «Σ») ⊆ sp) :
    PartialMap.get? sp.1 key = none := by
  simpl_sp
  rfl

set_option linter.unusedTactic false
-- No applicable fact is a no-op, even when the goal mentions sp.1.
example : PartialMap.get? sp.1 key = PartialMap.get? sp.1 key := by
  simpl_sp
  guard_target =ₛ PartialMap.get? sp.1 key = PartialMap.get? sp.1 key
  rfl

-- With no lookup at all, the outer try also succeeds.
example : True := by
  simpl_sp
  trivial

end

section

-- A local instance on an opaque map is used before attempting normalization.
-- The second occurrence of the lookup must stay in the target.
example (m : GMap fname Nat) (k : fname) (x : Nat)
    [i : FnsemLookupResult m k (some x)] : PartialMap.get? m k = PartialMap.get? m k := by
  rewrite_fnsem_lookup m k
  guard_target =ₛ some x = PartialMap.get? m k
  exact i.fnsem_lookup_result_eq.symm

-- Failure on an unsupported head is not silently replaced by reflexivity.
example (m : GMap fname Nat) (k : fname) : PartialMap.get? m k = PartialMap.get? m k := by
  fail_if_success rewrite_fnsem_lookup m k
  rfl

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

-- APCI.t hides SMod.to_mod and an SMod constructor whose map is a singleton
-- at fn_name APC.apc. Lookup uses the unfolded key in the goal.
example : PartialMap.get?
    (Mod.fnsems (APCI.t (Γ := Γ) (α := α) (β := β)))
    (fname.funid "APC.apc") =
    some (some (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) ∅
      (msk_real (msk_scp APCI.scp msk_true), none, fbody_trivial))) := by
  rewrite_fnsem_lookup (Mod.fnsems (APCI.t (Γ := Γ) (α := α) (β := β)))
    (fname.funid "APC.apc")
  rfl

-- Preserve Mod.add as a wrapper and normalize both of its arguments. The
-- collision is present but disabled, distinguishing this from a left-biased union.
example : PartialMap.get?
    (Mod.fnsems (Mod.add (APCI.t (Γ := Γ) (α := α) (β := β))
                         (APCI.t (Γ := Γ) (α := α) (β := β))))
    (fname.funid "APC.apc") = some none := by
  rewrite_fnsem_lookup
    (Mod.fnsems (Mod.add (APCI.t (Γ := Γ) (α := α) (β := β))
                         (APCI.t (Γ := Γ) (α := α) (β := β))))
    (fname.funid "APC.apc")
  rfl

-- A sandbox wrapper keeps its map argument symbolic until lookup reduces the
-- spec-module conversion. The result is an actual body, not a nested Option.
example : PartialMap.get?
    (sandbox_fnsemmap (Mod.fnsems (APCI.t (Γ := Γ) (α := α) (β := β))))
    (fname.funid "APC.apc") =
    some (SB.sandbox_body (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) ∅
      (msk_real (msk_scp APCI.scp msk_true), none, fbody_trivial))) := by
  prove_inline_cond

-- The recursive insertion hint reaches the empty map for a missing key.
example : PartialMap.get?
    (Mod.fnsems (APCI.t (Γ := Γ) (α := α) (β := β)))
    (fname.funid "absent") = none := by
  rewrite_fnsem_lookup (Mod.fnsems (APCI.t (Γ := Γ) (α := α) (β := β)))
    (fname.funid "absent")
  rfl

end

-- A definition rather than an abbreviation forces unification with the
-- unfolded key. The recursive hint has no evidence for the opaque tail.
private def keyAlias : fname := fname.funid "aliased"

example (tail : GMap fname Nat) (value : Nat) :
    PartialMap.get? (PartialMap.insert tail keyAlias value)
      (fname.funid "aliased") = some value := by
  prove_inline_cond

-- An insertion miss must recurse to the aliased hit, still without
-- inspecting the opaque tail.
example (tail : GMap fname Nat) (value : Nat) :
    PartialMap.get? (PartialMap.insert (PartialMap.insert tail keyAlias value)
      (fname.funid "other") 0) (fname.funid "aliased") = some value := by
  prove_inline_cond

-- A projected concrete SMod map can also be searched as a leaf, before
-- conversion to a Mod.
example {«Σ» : GRA.{g+2}} :
    PartialMap.get? (SMod.fnsems (APCI.smod («Σ» := «Σ»))) (fname.funid "APC.apc") =
      some (some (msk_real (msk_scp APCI.scp msk_true), none, fbody_trivial)) := by
  prove_inline_cond

-- Empty concrete modules have no registered function-composition instance.
-- Normalization exposes the empty map, then leaves the original goal alone.
example {«Σ» : GRA.{g+1}} (k : fname) :
    PartialMap.get? (Mod.fnsems (Mod.empty «Σ»)) k = none := by
  fail_if_success rewrite_fnsem_lookup (Mod.fnsems (Mod.empty «Σ»)) k
  exact Iris.Std.lookup_empty

-- Opaque module variables also stop alias exposure.
example {«Σ» : GRA.{g+1}} (m : Mod.t.{g} «Σ») (k : fname) :
    PartialMap.get? (Mod.fnsems m) k = PartialMap.get? (Mod.fnsems m) k := by
  fail_if_success rewrite_fnsem_lookup (Mod.fnsems m) k
  rfl
