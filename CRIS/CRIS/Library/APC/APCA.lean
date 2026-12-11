/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.APC.APC
public import CRIS.Library.APC.APCI
public import CRIS.Modules.SMod
public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # APC abstract module

Lean port of `library/apc/APCA.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace APCA

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

@[rocq_alias APCA.apc_spec]
def apc_spec : fspec.{g+1} «Σ» :=
  fspec_mk («meta» := APCOrd.{g})
    (fun o varg arg => iprop(⌜varg = apcOrdAny.{g} o.down ∧ arg = varg⌝))
    (fun _ _ _ => iprop(True))

@[rocq_alias APCA.sp]
def sp : specmap.{g+1} «Σ» :=
  (PartialMap.singleton (fname.funid (fn_name APC.apc.{g}))
      (apc_spec («Σ» := «Σ») : fspec_rel.{g+1} «Σ»),
    false)

@[rocq_alias APCA.apc_body]
def apc_body (SpPure : specmap.{g+1} «Σ») (dep_ord : APCOrd.{g}) :
    itree (crisE.{g+1} «Σ») APCUnit.{g} :=
  APC (dep_ord := dep_ord.down) (SpPure := SpPure) ;;;
  Ret (E := crisE.{g+1} «Σ») (R := APCUnit.{g}) (ULift.up ())

@[rocq_alias APCA.fnsems]
def fnsems (SpPure : specmap.{g+1} «Σ») : fnsemmap.{g+1} «Σ» :=
  PartialMap.singleton (fname.funid (fn_name APC.apc.{g}))
    (some (msk_scp APCI.scp msk_true,
      (fsp_some (apc_spec («Σ» := «Σ»)),
        cfunN (E := crisE.{g+1} «Σ») (fntyp APCOrd.{g} APCUnit.{g})
          (apc_body (SpPure := SpPure)))))

@[rocq_alias APCA.smod]
def smod (SpPure : specmap.{g+1} «Σ») : SMod.t.{g+1} «Σ» :=
  { scopes := APCI.scp
    fnsems := fnsems («Σ» := «Σ») SpPure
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
              (fsp_some (apc_spec («Σ» := «Σ»)),
                cfunN (E := crisE.{g+1} «Σ») (fntyp APCOrd.{g} APCUnit.{g})
                  (apc_body (SpPure := SpPure))))) :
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

@[rocq_alias APCA.init_cond]
def init_cond : iProp «Σ» := emp

@[rocq_alias APCA.t]
def t (SpPure sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) sp (smod («Σ» := «Σ») SpPure)

end APCA

end
end CRIS
