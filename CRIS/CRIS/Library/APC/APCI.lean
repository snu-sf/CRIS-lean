/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.APC.APCHeader
public import CRIS.Modules.SMod
public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # APC initial module

Lean port of `library/apc/APCI.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std

set_option linter.unusedVariables false

noncomputable section

namespace APCI

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

@[rocq_alias APCI.scp]
def scp : List String := ["APC"]

@[rocq_alias APCI.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.singleton (fname.funid (fn_name APC.apc.{g}))
    (some (msk_real (msk_scp scp msk_true), (none, fbody_trivial)))

@[rocq_alias APCI.smod]
def smod : SMod.t.{g+1} «Σ» :=
  { scopes := scp
    fnsems := fnsems («Σ» := «Σ»)
    initial_st := ∅
    sorted_scopes := by
      unfold scp
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      unfold fnsems at hx
      cases hlookup : PartialMap.get?
          (PartialMap.singleton (fname.funid (fn_name APC.apc.{g}))
            (some (msk_real (msk_scp scp msk_true), (none, fbody_trivial))) :
              fnsemmap.{g+1} «Σ») fno with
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
              · intro k v hmask
                simp [msk_real, msk_scp] at hmask
                exact of_decide_eq_true hmask
              · intro k hmask
                simp [msk_real, msk_scp] at hmask
                exact of_decide_eq_true hmask
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{g+1}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

@[rocq_alias APCI.t]
def t : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) ∅ (smod («Σ» := «Σ»))

end APCI

end
end CRIS
