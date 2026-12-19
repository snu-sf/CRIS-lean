/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingHeader
public import CRIS.Library.Helping.HelpingResource
public import CRIS.Library.Scheduler.SchI
public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping module, enabled implementation

Lean port of `library/helping/HelpingOn.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace HelpingOn

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»] [helpingGS.{g} «Σ»]

@[rocq_alias HelpingOn.scopes]
def scopes (mn : String) : List String := [mn]

@[rocq_alias HelpingOn.try_run]
def try_run (mn : String) (jobcode :
    SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g}))
    (reqid : Nat) : itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
  oret <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    (ULift.{g+2,g+1} (Option SAny.t.{g}))
    (coreE.Choose (ULift.{g+2,g+1} (Option SAny.t.{g}))) ;;
  match oret.down with
  | none =>
      N <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        HelpNamespace.{g+1} (coreE.Choose HelpNamespace.{g+1}) ;;
      arg <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        (ULift.{g+2,g+1} SAny.t.{g})
        (coreE.Choose (ULift.{g+2,g+1} SAny.t.{g})) ;;
      trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
        (agE.Guarantee (HelpPend reqid N.down arg.down)) ;;;
      ret <- ITree.iter (fun arg =>
        Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α)
          (β := β) N.down ;;;
        SB.sandbox (msk_pure («Σ» := «Σ»)) (jobcode arg)) arg.down ;;
      trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
        (agE.Assume (HelpDone reqid ret)) ;;;
      Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
        (Any.upcast (T := SAny.t.{g}) ret)
  | some ret =>
      trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
        (agE.Guarantee (HelpDone reqid ret)) ;;;
      Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
        (Any.upcast (T := SAny.t.{g}) ret)

attribute [irreducible] try_run

@[rocq_alias HelpingOn.prehelp_step]
def prehelp_step (mn : String) (N : Option Namespace) (_ : Unit) :
    itree (crisE.{g+1} «Σ») (Unit ⊕ Unit) :=
  Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α) (β := β) N ;;;
  again <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    (ULift.{g+2,0} Bool) (coreE.Choose (ULift.{g+2,0} Bool)) ;;
  if again.down then
    selected <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
      (ULift.{g+2,0} Bool) (coreE.Choose (ULift.{g+2,0} Bool)) ;;
    (if selected.down then
       trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ») Any.t.{g+1}
         (callE.Call (Helping.help mn) (Any.upcast (T := HelpNamespace.{g}) (ULift.up N)))
     else Tau (Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
       (Any.upcast (T := SchUnit.{g}) (ULift.up ())))) ;;;
    Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ Unit) (Sum.inl ())
  else Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ Unit) (Sum.inr ())

attribute [irreducible] prehelp_step

@[rocq_alias HelpingOn.prehelp]
def prehelp (mn : String) (N : Option Namespace) : itree (crisE.{g+1} «Σ») Unit :=
  ITree.iter (prehelp_step (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn N) ()

attribute [irreducible] prehelp

@[rocq_alias HelpingOn.run]
def run (mn : String) (jobcode :
    SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g})) :
    Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
  fun arg =>
    narg <- unwrapU (E := crisE.{g+1} «Σ»)
      (X := Option Namespace × SAny.t.{g})
      (Any.downcast (T := Option Namespace × SAny.t.{g}) arg) ;;
    let N := narg.1
    let arg := narg.2
    reqid <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
      EventNat.{g+1} (coreE.Take EventNat.{g+1}) ;;
    trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
      (agE.Assume (HelpPend reqid.down N arg)) ;;;
    prehelp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn N ;;;
    try_run (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn jobcode reqid.down

attribute [irreducible] run

@[rocq_alias HelpingOn.help]
def help (mn : String) (jobcode :
    SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g})) :
    Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
  fun arg =>
    Nhelp <- unwrapU (E := crisE.{g+1} «Σ»)
      (X := HelpNamespace.{g}) (Any.downcast (T := HelpNamespace.{g}) arg) ;;
    reqid <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
      EventNat.{g+1} (coreE.Choose EventNat.{g+1}) ;;
    oret <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
      (ULift.{g+2,g+1} (Option SAny.t.{g}))
      (coreE.Choose (ULift.{g+2,g+1} (Option SAny.t.{g}))) ;;
    match oret.down with
    | some ret =>
        trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
          (agE.Guarantee (HelpDone reqid.down ret)) ;;;
        Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
          (Any.upcast (T := SchUnit.{g}) (ULift.up ()))
    | none =>
        N <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
          HelpNamespace.{g+1} (coreE.Choose HelpNamespace.{g+1}) ;;
        jobarg <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
          (ULift.{g+2,g+1} SAny.t.{g})
          (coreE.Choose (ULift.{g+2,g+1} SAny.t.{g})) ;;
        trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
          (agE.Guarantee (HelpPend reqid.down N.down jobarg.down)) ;;;
        option_Guarantee («Σ» := «Σ») (α := α) (β := β) Nhelp.down ;;;
        option_Assume («Σ» := «Σ») (α := α) (β := β) N.down ;;;
        ret <- ITree.iter (fun arg =>
          Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α)
            (β := β) N.down ;;;
          SB.sandbox (msk_pure («Σ» := «Σ»)) (jobcode arg)) jobarg.down ;;
        option_Guarantee («Σ» := «Σ») (α := α) (β := β) N.down ;;;
        option_Assume («Σ» := «Σ») (α := α) (β := β) Nhelp.down ;;;
        trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
          (agE.Assume (HelpDone reqid.down ret)) ;;;
        Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
          (Any.upcast (T := SchUnit.{g}) (ULift.up ()))

attribute [irreducible] help

@[rocq_alias HelpingOn.fnsems]
def fnsems (mn : String) (jobcode :
    SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g})) :
    fnsemmap.{g+1} «Σ» :=
  PartialMap.insert
    (PartialMap.singleton (fname.funid (Helping.run mn))
      (some (msk_scp (scopes mn) msk_true,
        (none,
          (run (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn jobcode :
            fbody.{g+1} «Σ»)))))
    (fname.funid (Helping.help mn))
    (some (msk_scp (scopes mn) msk_true,
      (none,
        (help (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn jobcode :
          fbody.{g+1} «Σ»))))

omit [concGS «Σ»] in
private theorem fnsems_lookup_mask (mn : String) (jobcode :
    SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g}))
    {fno : fname} {x : fnsem_type.{g+1} «Σ»} :
    PartialMap.get?
      (fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn jobcode)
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

@[rocq_alias HelpingOn.Mod]
def Mod (mn : String) (jobcode :
    SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g})) :
    SMod.t.{g+1} «Σ» :=
  { scopes := scopes mn
    fnsems := fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn jobcode
    initial_st := ∅
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get?
          (fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn jobcode) fno with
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

@[rocq_alias HelpingOn.t]
def t (mn : String) (jobcode :
    SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g})) :
    _root_.CRIS.Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) ∅
    (Mod (Γ := Γ) (α := α) (β := β) mn jobcode)

end HelpingOn

namespace HelpingDummy

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

@[rocq_alias HelpingDummy.scopes]
def scopes (mn : String) : List String := [mn]

@[rocq_alias HelpingDummy.fnsems]
def fnsems (mn : String) : fnsemmap.{g+1} «Σ» :=
  PartialMap.insert
    (PartialMap.singleton (fname.funid (Helping.run mn))
      (some (msk_real (msk_scp (scopes mn) msk_true),
        (none, fun _ => triggerNB (E := crisE.{g+1} «Σ») (A := Any.t.{g+1})))))
    (fname.funid (Helping.help mn))
    (some (msk_real (msk_scp (scopes mn) msk_true),
      (none, fun _ => triggerNB (E := crisE.{g+1} «Σ») (A := Any.t.{g+1}))))

omit [concGS «Σ»] in
private theorem fnsems_lookup_mask (mn : String) {fno : fname} {x : fnsem_type.{g+1} «Σ»} :
    PartialMap.get? (fnsems («Σ» := «Σ») mn) fno = some (some x) →
      x.1 = msk_real (msk_scp (scopes mn) msk_true) := by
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

@[rocq_alias HelpingDummy.Mod]
def Mod (mn : String) : SMod.t.{g+1} «Σ» :=
  { scopes := scopes mn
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
                simp [msk_real, msk_scp] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
              · intro k hmaskEvent
                simp [msk_real, msk_scp] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{g+1}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

@[rocq_alias HelpingDummy.t]
def t (mn : String) : _root_.CRIS.Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) ∅ (Mod («Σ» := «Σ») mn)

end HelpingDummy

end
end CRIS
