/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Prophecy.ProphecyHeader
public import CRIS.Modules.SMod
public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Initial prophecy module

Lean port of `library/prophecy/ProphecyI.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace ProphecyI

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

@[rocq_alias ProphecyI.scopes]
def scopes : List String := []

@[rocq_alias ProphecyI.new]
def «new» (_ : Any.t.{g+1}) : itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
  Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
    ((ULift.up () : ULift.{g+1,0} Unit)↑)

@[rocq_alias ProphecyI.resolve]
def resolve (_ : Any.t.{g+1}) : itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
  Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
    ((ULift.up () : ULift.{g+1,0} Unit)↑)

@[rocq_alias ProphecyI.close]
def close (_ : Any.t.{g+1}) : itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
  Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
    ((ULift.up () : ULift.{g+1,0} Unit)↑)

@[rocq_alias ProphecyI.mask]
def mask : emask.{g+1} «Σ» := msk_real (msk_scp scopes msk_true)

@[rocq_alias ProphecyI.fnsems]
def fnsems (mn : String) : fnsemmap.{g+1} «Σ» :=
  PartialMap.insert
    (PartialMap.insert
      (PartialMap.singleton (fname.funid (fn_name (Prophecy.close.{g} mn)))
        (some (mask («Σ» := «Σ»), (none, close («Σ» := «Σ»)))))
      (fname.funid (fn_name (Prophecy.resolve.{g} mn)))
      (some (mask («Σ» := «Σ»), (none, «new» («Σ» := «Σ»)))))
    (fname.funid (fn_name (Prophecy.«new».{g} mn)))
    (some (mask («Σ» := «Σ»), (none, «new» («Σ» := «Σ»))))

omit [concGS «Σ»] in
private theorem fnsems_lookup_mask (mn : String) {fno : fname} {x : fnsem_type.{g+1} «Σ»} :
    PartialMap.get? (fnsems («Σ» := «Σ») mn) fno = some (some x) →
      x.1 = mask («Σ» := «Σ») := by
  intro hx
  unfold fnsems at hx
  rw [Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  · rw [Iris.Std.lookup_insert_Some] at hx
    rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
    · injection hx with hx
      subst x
      rfl
    · rw [Iris.Std.lookup_singleton_Some] at hx
      rcases hx with ⟨_, hx⟩
      injection hx with hx
      subst x
      rfl

@[rocq_alias ProphecyI.Mod]
def Mod (mn : String) : SMod.t.{g+1} «Σ» :=
  { scopes := scopes
    fnsems := fnsems («Σ» := «Σ») mn
    initial_st := ∅
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get? (fnsems («Σ» := «Σ») mn) fno with
      | none =>
          simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none =>
              simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := fnsems_lookup_mask («Σ» := «Σ») mn hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                exfalso
                have hfalse : bool_decide False = true := by
                  simpa [mask, scopes, msk_real, msk_scp, subevent_pg_cris_eq] using hmaskEvent
                exact of_decide_eq_true hfalse
              · intro k hmaskEvent
                exfalso
                have hfalse : bool_decide False = true := by
                  simpa [mask, scopes, msk_real, msk_scp, subevent_pg_cris_eq] using hmaskEvent
                exact of_decide_eq_true hfalse
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{g+1}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

@[rocq_alias ProphecyI.t]
def t (mn : String) : _root_.CRIS.Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) ∅ (Mod («Σ» := «Σ») mn)

@[rocq_alias ProphecyI.real]
theorem real (mn : String) :
    _root_.CRIS.real_mod (t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) := by
  unfold t _root_.CRIS.real_mod SMod.to_mod
  intro fno x hx
  change (Std.ExtTreeMap.map
      (fun _ => Option.map (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»))) (ProphecyI.fnsems («Σ» := «Σ») mn))[fno]? =
    some x at hx
  have hmap :
      Option.map
          (fun a => Option.map
            (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
              (∅ : specmap.{g+1} «Σ»)) a)
          ((ProphecyI.fnsems («Σ» := «Σ») mn)[fno]?) = some x := by
    simpa [Std.ExtTreeMap.getElem?_map] using hx
  cases hget : (ProphecyI.fnsems («Σ» := «Σ») mn)[fno]? with
  | none =>
      simp [hget] at hmap
  | some a =>
      cases a with
      | none =>
        simp [hget] at hmap
        subst x
        trivial
      | some y =>
        simp [hget, SMod.fnsem_to_mod] at hmap
        subst x
        have hmask := fnsems_lookup_mask («Σ» := «Σ») mn hget
        rw [hmask]
        constructor
        · intro P
          simp [ProphecyI.mask, msk_real, subevent_ag_cris_eq]
        · intro X htake
          simp [ProphecyI.mask, msk_real, subevent_core_cris_eq] at htake
          letI : Decidable (∃ P : Prop, X = EventProp.{g+1} P) :=
            Classical.propDecidable _
          exact of_decide_eq_true htake

end ProphecyI

end

end CRIS
