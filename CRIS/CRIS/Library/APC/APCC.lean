/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.APC.APCA
public import CRIS.Modules.SMod
public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # APC contextual module

Lean port of `library/apc/APCC.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std

set_option linter.unusedVariables false

noncomputable section

namespace APCC

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

@[rocq_alias APCC.Sp]
def Sp : specmap.{g+1} «Σ» :=
  (PartialMap.singleton (fname.funid (fn_name APC.apc.{g}))
      (APCA.apc_spec («Σ» := «Σ») : fspec_rel.{g+1} «Σ»),
    false)

@[rocq_alias APCC.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.singleton (fname.funid (fn_name APC.apc.{g}))
    (some (msk_scp APCI.scp msk_true,
      (fsp_some (APCA.apc_spec («Σ» := «Σ»)), fbody_trivial)))

@[rocq_alias APCC.smod]
def smod : SMod.t.{g+1} «Σ» :=
  { scopes := APCI.scp
    fnsems := fnsems («Σ» := «Σ»)
    initial_st := ∅
    sorted_scopes := by
      unfold APCI.scp
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      unfold fnsems at hx
      cases hlookup : PartialMap.get?
          (PartialMap.singleton (fname.funid (fn_name APC.apc.{g}))
            (some (msk_scp APCI.scp msk_true,
              (fsp_some (APCA.apc_spec («Σ» := «Σ»)), fbody_trivial))) :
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
                simp [msk_scp] at hmask
                exact of_decide_eq_true hmask
              · intro k hmask
                simp [msk_scp] at hmask
                exact of_decide_eq_true hmask
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{g+1}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

@[rocq_alias APCC.init_cond]
def init_cond : iProp «Σ» := emp

@[rocq_alias APCC.t]
def t (Sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) Sp (smod («Σ» := «Σ»))

end APCC

end
end CRIS
