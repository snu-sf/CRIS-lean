/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Concurrent.Incr.IncrHeader
public import CRIS.Examples.Concurrent.ZR
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemA
public import CRIS.Library.Scheduler.Atomic
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Abstract increment module

Lean port of `concurrent/incr/IncrA.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace IncrA

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [memGS Γ.toGRA]

@[rocq_alias IncrA.scopes]
def scopes : List String := []

abbrev IncrArgMeta : Type (g+2) := ULift.{g+2,0} (mblock × ptrofs)
abbrev IncrValMeta : Type (g+2) := ULift.{g+2,g+1} ZR.{g+1}

@[rocq_alias IncrA.incr]
def incr : fbody.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact fun arg =>
    atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (X := IncrArgMeta) (X2 := IncrValMeta)
      (fun _N bofsU =>
        let bofs := bofsU.down
        iprop(⌜arg = ((([Vptr bofs] : List val.{g+1})↑) : Any.t.{g+1})⌝))
      (fun N bofsU =>
        let bofs := bofsU.down
        atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N
          (fun vU : IncrValMeta =>
            let v := vU.down
            mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
              (Vint v.down))
          (fun vU (_ret : Any.t.{g+1}) =>
            let v := vU.down
            mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
              (Vint (v.down + 1))))
      (fun _N _bofsU vU ret =>
        let v := vU.down
        iprop(⌜ret = (((Vint v.down : val.{g+1})↑) : Any.t.{g+1})⌝))

@[rocq_alias IncrA.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name IncrHdr.incr.{g+1}),
        some (msk_scp scopes msk_true,
          (none, incr (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))]

private theorem fnsems_lookup_mask {fno : fname} {x : fnsem_type.{g+1} «Σ»} :
    PartialMap.get? (fnsems (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β)) fno = some (some x) →
      x.1 = msk_scp scopes msk_true := by
  intro hx
  unfold fnsems at hx
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  change PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fno = some (some x) at hx
  rw [Iris.Std.lookup_empty] at hx
  cases hx

@[rocq_alias IncrA.initial_st]
def initial_st : initMap.{g+1} :=
  ∅

@[rocq_alias IncrA.smod]
def smod : SMod.t.{g+1} «Σ» :=
  { scopes := scopes
    fnsems := fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    initial_st := initial_st
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get? (fnsems (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β)) fno with
      | none => simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none => simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := fnsems_lookup_mask (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (fno := fno) (x := y) hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                simp [msk_scp, subevent_pg_cris_eq] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
              · intro k hmaskEvent
                simp [msk_scp, subevent_pg_cris_eq] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? initial_st k).isSome = true at hk
      unfold initial_st at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _ k v hv
      unfold initial_st at hv
      rw [Iris.Std.lookup_empty] at hv
      cases hv }

@[rocq_alias IncrA.t]
def t : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
    (smod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))

end IncrA

end

end CRIS
