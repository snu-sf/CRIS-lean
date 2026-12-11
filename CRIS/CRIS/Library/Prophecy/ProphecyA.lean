/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Prophecy.ProphecyRA
public import CRIS.Library.Helping.HelpingHeader
public import CRIS.Modules.SMod
public import CRIS.Filter.CallFilter
public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Abstract prophecy module

Lean port of `library/prophecy/ProphecyA.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace ProphecyA

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [prophGS «Σ»]

@[rocq_alias ProphecyA.scopes]
def scopes : List String := []

@[rocq_alias ProphecyA.new_spec]
def new_spec : fspec.{g+1} «Σ» :=
  fspec_simple (X := Prophecy.ID.{g} × Prophecy.t.{g}) (fun x =>
    let id := x.1
    let P := x.2
    ((fun varg => iprop(⌜varg = (id↑)⌝ ∗
        free_id («Σ» := «Σ») (fun id' => id' = id))),
     (fun vret => iprop(∃ p : P.Pro,
        ⌜vret = (((ULift.up () : ULift.{g+1,0} Unit)↑) : Any.t.{g+1})⌝ ∗
        proph («Σ» := «Σ») id (⟨P, (p, [])⟩ : ProphInst.{g})))))

@[rocq_alias ProphecyA.resolve_spec]
def resolve_spec : fspec.{g+1} «Σ» :=
  fspec_simple
    (X := Prophecy.ID.{g} ×
      Sigma fun Proph : Prophecy.t.{g} =>
        Proph.Pro × List Proph.Obs × Proph.Obs)
    (fun x =>
      let id := x.1
      let Proph := x.2.1
      let p := x.2.2.1
      let obs_seq := x.2.2.2.1
      let obs := x.2.2.2.2
      ((fun varg => iprop(⌜varg =
            ((((id, (obs↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑) :
              Any.t.{g+1})⌝ ∗
          proph («Σ» := «Σ») id
            (⟨Proph, (p, obs_seq)⟩ : ProphInst.{g}))),
       (fun vret => iprop(⌜vret =
            (((ULift.up () : ULift.{g+1,0} Unit)↑) : Any.t.{g+1}) ∧
            Proph.consistent (obs :: obs_seq) p⌝ ∗
          proph («Σ» := «Σ») id
            (⟨Proph, (p, obs :: obs_seq)⟩ : ProphInst.{g})))))

@[rocq_alias ProphecyA.close_spec]
def close_spec : fspec.{g+1} «Σ» :=
  fspec_simple (X := Prophecy.ID.{g} × ProphInst.{g}) (fun x =>
    let id := x.1
    let inst := x.2
    ((fun varg => iprop(⌜varg = (id↑)⌝ ∗
        proph («Σ» := «Σ») id inst)),
     (fun vret => iprop(⌜vret =
          (((ULift.up () : ULift.{g+1,0} Unit)↑) : Any.t.{g+1})⌝ ∗
        free_id («Σ» := «Σ») (fun id' => id' = id)))))

@[rocq_alias ProphecyA.mask]
def mask : emask.{g+1} «Σ» :=
  msk_scp scopes (CFilter.msk_filter_in (∅ : GSet String) msk_true)

@[rocq_alias ProphecyA.fnsems]
def fnsems (mn : String) : fnsemmap.{g+1} «Σ» :=
  PartialMap.insert
    (PartialMap.insert
      (PartialMap.singleton (fname.funid (fn_name (Prophecy.close.{g} mn)))
        (some (mask («Σ» := «Σ»),
          (fsp_some (close_spec («Σ» := «Σ»)), fbody_trivial))))
      (fname.funid (fn_name (Prophecy.resolve.{g} mn)))
      (some (mask («Σ» := «Σ»),
        (fsp_some (resolve_spec («Σ» := «Σ»)), fbody_trivial))))
    (fname.funid (fn_name (Prophecy.«new».{g} mn)))
    (some (mask («Σ» := «Σ»),
      (fsp_some (new_spec («Σ» := «Σ»)), fbody_trivial)))

private theorem fnsems_lookup_mask (mn : String) {fno : fname}
    {x : fnsem_type.{g+1} «Σ»} :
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

@[rocq_alias ProphecyA.Mod]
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
      cases hlookup : PartialMap.get?
          (fnsems («Σ» := «Σ») mn) fno with
      | none =>
          simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none =>
              simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := fnsems_lookup_mask mn hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                exfalso
                have hfalse : bool_decide False = true := by
                  simpa [mask, scopes, msk_scp, CFilter.msk_filter_in,
                    subevent_pg_cris_eq] using hmaskEvent
                exact of_decide_eq_true hfalse
              · intro k hmaskEvent
                exfalso
                have hfalse : bool_decide False = true := by
                  simpa [mask, scopes, msk_scp, CFilter.msk_filter_in,
                    subevent_pg_cris_eq] using hmaskEvent
                exact of_decide_eq_true hfalse
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{g+1}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

@[rocq_alias ProphecyA.initial_cond]
def initial_cond : iProp «Σ» :=
  proph_auth («Σ» := «Σ») (fun _ : Prophecy.ID.{g} => True)
    (fun _ => dummy_prophinst.{g})

@[rocq_alias ProphecyA.t]
def t (mn : String) (sp : specmap.{g+1} «Σ») : _root_.CRIS.Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) sp
    (Mod («Σ» := «Σ») mn)

omit [prophGS «Σ»] in
private theorem msk_filter_out_mask (mn0 : String) :
    CFilter.msk_filter_out (Helping.exports mn0) (mask («Σ» := «Σ»)) =
      mask («Σ» := «Σ») := by
  funext X e
  cases e with
  | inl1 ag =>
      rfl
  | inr1 rest =>
      cases rest with
      | inl1 c =>
          cases c with
          | Call fn arg =>
              simp [CFilter.msk_filter_out, mask, msk_scp, CFilter.msk_filter_in,
                LawfulSet.mem_empty, bool_decide_False]
          | Spawn fn arg =>
              simp [CFilter.msk_filter_out, mask, msk_scp, CFilter.msk_filter_in,
                LawfulSet.mem_empty, bool_decide_False]
          | Yield tid =>
              rfl
          | GetTid =>
              rfl
      | inr1 rest =>
          cases rest with
          | inl1 pg =>
              rfl
          | inr1 core =>
              rfl

@[rocq_alias ProphecyA.filter_helping]
theorem filter_helping (mn mn0 : String) (sp : specmap.{g+1} «Σ») :
    CFilter.filter (Helping.exports mn0)
      (t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») mn sp) =
    t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») mn sp := by
  apply Mod.t_eq
  · rfl
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro fno
    unfold CFilter.filter t SMod.to_mod _root_.CRIS.Mod.fnsems SMod.fnsems
      _root_.CRIS.ProphecyA.Mod
    simp only [Std.ExtTreeMap.getElem?_map]
    cases hfn : (fnsems («Σ» := «Σ») mn)[fno]? with
    | none =>
        simp
    | some opt =>
        cases opt with
        | none =>
            simp
        | some x =>
            have hmask := fnsems_lookup_mask mn hfn
            cases x with
            | mk msk bd =>
                simp [SMod.fnsem_to_mod, CFilter.filter_fnsem]
                have hmask' : msk = mask («Σ» := «Σ») := by
                  simpa using hmask
                rw [hmask']
                exact msk_filter_out_mask («Σ» := «Σ») mn0
  · rfl

end ProphecyA

end

end CRIS
