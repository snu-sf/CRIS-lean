/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingHeader
public import CRIS.Library.Scheduler.SchI
public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping module, disabled implementation

Lean port of `library/helping/HelpingOff.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace HelpingOff

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

@[rocq_alias HelpingOff.scopes]
def scopes (mn : String) : List String := [mn]

@[rocq_alias HelpingOff.run]
def run (jobcode :
    SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g})) :
    Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
  fun arg =>
    narg <- unwrapU (E := crisE.{g+1} «Σ»)
      (X := Option Namespace × SAny.t.{g})
      (Any.downcast (T := Option Namespace × SAny.t.{g}) arg) ;;
    let N := narg.1
    let arg := narg.2
    ret <- ITree.iter (fun arg =>
      Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α)
        (β := β) N ;;;
      SB.sandbox (msk_pure («Σ» := «Σ»)) (jobcode arg)) arg ;;
    Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α) (β := β) N ;;;
    Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
      (Any.upcast (T := SAny.t.{g}) ret)

@[rocq_alias HelpingOff.help]
def help : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
  fun arg =>
    N <- unwrapU (E := crisE.{g+1} «Σ»)
      (X := HelpNamespace.{g}) (Any.downcast (T := HelpNamespace.{g}) arg) ;;
    Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α) (β := β)
      N.down ;;;
    Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
      (Any.upcast (T := SchUnit.{g}) (ULift.up ()))

@[rocq_alias HelpingOff.fnsems]
def fnsems (mn : String) (jobcode :
    SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g})) :
    fnsemmap.{g+1} «Σ» :=
  PartialMap.insert
    (PartialMap.singleton (fname.funid (Helping.run mn))
      (some (msk_scp (scopes mn) msk_true,
        (none,
          (@run Γ «Σ» α β inferInstance inferInstance jobcode :
            fbody.{g+1} «Σ»)))))
    (fname.funid (Helping.help mn))
    (some (msk_scp (scopes mn) msk_true,
      (none,
        (@help Γ «Σ» α β inferInstance inferInstance :
          fbody.{g+1} «Σ»))))

omit [concGS «Σ»] in
private theorem fnsems_lookup_mask (mn : String) (jobcode :
    SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g}))
    {fno : fname} {x : fnsem_type.{g+1} «Σ»} :
    PartialMap.get?
      (@fnsems Γ «Σ» α β inferInstance inferInstance mn jobcode)
      fno = some (some x) →
      x.1 = msk_scp (scopes mn) msk_true := by
  intro hx
  unfold fnsems at hx
  rw [Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  · rw [Iris.Std.lookup_singleton_Some] at hx
    rcases hx with ⟨_, hx⟩
    injection hx with hx
    subst x
    rfl

@[rocq_alias HelpingOff.Mod]
def Mod (mn : String) (jobcode :
    SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g})) :
    SMod.t.{g+1} «Σ» :=
  { scopes := scopes mn
    fnsems := @fnsems Γ «Σ» α β inferInstance inferInstance mn jobcode
    initial_st := ∅
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get?
          (@fnsems Γ «Σ» α β inferInstance inferInstance mn jobcode) fno with
      | none =>
          simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none =>
              simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := fnsems_lookup_mask (Γ := Γ) (α := α) (β := β)
                mn jobcode hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                simp [msk_scp] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
              · intro k hmaskEvent
                simp [msk_scp] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{g+1}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

@[rocq_alias HelpingOff.t]
def t (mn : String) (jobcode :
    SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g})) :
    _root_.CRIS.Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) ∅
    (Mod (Γ := Γ) (α := α) (β := β) mn jobcode)

end HelpingOff

end
end CRIS
