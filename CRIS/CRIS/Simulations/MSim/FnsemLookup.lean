/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Modules.Mod
public import CRIS.Modules.SMod
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Symbolic function-semantics lookup

Lean port of `theories/simulations/msim/FnsemLookup.v`.

* `Hint Mode ... -` for the result becomes a `outParam`.
* The insert hit has priority over recursive lookup. The `unify k k1`
  and `cbn [SMod.fnsems]` operations of the Rocq extern hints are handled
  by `LookupTactics.lean` when the instance search encounters aliases.
-/

namespace CRIS

open Iris.Std

noncomputable section

/-- A concrete finite-map lookup result. -/
@[rocq_alias MapLookupResult]
class MapLookupResult {K : Type u} {A : Type v}
    [DecidableEq K] [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : GMap K A) (k : K) (result : outParam (Option A)) : Prop where
  map_lookup_result_eq : PartialMap.get? m k = result

@[rocq_alias map_lookup_result_empty]
instance map_lookup_result_empty {K : Type u} {A : Type v}
    [DecidableEq K] [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] (k : K) :
    MapLookupResult (∅ : GMap K A) k none where
  map_lookup_result_eq := Iris.Std.lookup_empty

@[rocq_alias map_lookup_result_insert_hit]
instance (priority := 1005) map_lookup_result_insert_hit
    {K : Type u} {A : Type v}
    [DecidableEq K] [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : GMap K A) (k : K) (v : A) :
    MapLookupResult (PartialMap.insert m k v) k (some v) where
  map_lookup_result_eq := Iris.Std.lookup_insert

@[rocq_alias map_lookup_result_insert]
instance (priority := 1000) map_lookup_result_insert
    {K : Type u} {A : Type v}
    [DecidableEq K] [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : GMap K A) (k : K) (r : Option A) (k1 : K) (v1 : A)
    [Hlookup : MapLookupResult m k r] :
    MapLookupResult (PartialMap.insert m k1 v1) k
      (if decide (k = k1) then some v1 else r) where
  map_lookup_result_eq := by
    by_cases h : k = k1
    · subst k1
      simp [Iris.Std.lookup_insert]
    · rw [ite_eq_right (by simpa using h)]
      rw [Iris.Std.lookup_insert_ne (fun h' => h h'.symm)]
      exact Hlookup.map_lookup_result_eq

/-- A symbolic lookup result for a module function-semantics map. -/
@[rocq_alias FnsemLookupResult]
class FnsemLookupResult {A : Type u}
    (m : GMap fname A) (fn : fname) (result : outParam (Option A)) : Prop where
  fnsem_lookup_result_eq : PartialMap.get? m fn = result

@[rocq_alias fnsem_lookup_result_add]
instance (priority := 1000) fnsem_lookup_result_add
    {«Σ» : GRA.{g+1}}
    (left right : Mod.t.{g} «Σ») (fn : fname)
    (left_result right_result : Option (Option (mod_fnsem.{g} «Σ»)))
    [Hleft : FnsemLookupResult (Mod.fnsems left) fn left_result]
    [Hright : FnsemLookupResult (Mod.fnsems right) fn right_result] :
    FnsemLookupResult (Mod.fnsems (Mod.add left right)) fn
      (union_with uwnd left_result right_result) where
  fnsem_lookup_result_eq := by
    unfold Mod.add Mod.fnsems
    rw [lookup_union_with_uwnd]
    rw [Hleft.fnsem_lookup_result_eq, Hright.fnsem_lookup_result_eq]
    cases left_result <;> cases right_result <;> rfl

@[rocq_alias fnsem_lookup_result_to_mod]
instance (priority := 970) fnsem_lookup_result_to_mod
    {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+1}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
    (sp : specmap.{g} «Σ») (m : SMod.t.{g} «Σ») (fn : fname)
    (result : Option (Option (fnsem_type.{g} «Σ»)))
    [Hlookup : MapLookupResult (SMod.fnsems m) fn result] :
    FnsemLookupResult (Mod.fnsems
      (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp m)) fn
      (Option.map
        (Option.map (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp))
        result) where
  fnsem_lookup_result_eq := by
    unfold SMod.to_mod Mod.fnsems
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
    change Option.map
      (Option.map (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp))
      (PartialMap.get? (SMod.fnsems m) fn) = _
    rw [Hlookup.map_lookup_result_eq]

end

end CRIS
