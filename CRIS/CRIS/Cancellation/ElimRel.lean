/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Cancellation.MInline
public import CRIS.Modules.SMod
public import CRIS.Simulations.GSim
public import CRIS.Simulations.MSim.TacticsCommon
public import Paco.gpaco4
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Elimination relation for cancellation (CRIS port)

Lean port of `theories/cancellation/ElimRel.v`.
-/

set_option linter.unusedVariables false

universe g

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open Paco
open scoped itreeS.ITreeNotations

noncomputable section

/-! ## Coq `CancelLib` -/

/-- Coq `Forall3i`: indexed ternary list relation. -/
@[rocq_alias Forall3i]
def Forall3i {X Y Z : Type _} (R : Nat → X → Y → Z → Prop)
    (xs : List X) (ys : List Y) (zs : List Z) : Prop :=
  xs.length = ys.length ∧ ys.length = zs.length ∧
    ∀ i x y z, xs[i]? = some x → ys[i]? = some y → zs[i]? = some z →
      R i x y z

@[rocq_alias Forall3i_nth]
theorem Forall3i_nth {X Y Z : Type _} (i : Nat)
    (xs : List X) (ys : List Y) (zs : List Z)
    (R : Nat → X → Y → Z → Prop) :
    Forall3i R xs ys zs →
      i < xs.length →
        ∃ x y z,
          xs[i]? = some x ∧ ys[i]? = some y ∧ zs[i]? = some z ∧ R i x y z := by
  intro Hrel Hlt
  rcases Hrel with ⟨hxy, hyz, Hrel⟩
  let x : X := xs[i]'Hlt
  have hx : xs[i]? = some x := by
    simp [x]
  have hiy : i < ys.length := by omega
  let y : Y := ys[i]'hiy
  have hy : ys[i]? = some y := by
    simp [y]
  have hiz : i < zs.length := by omega
  let z : Z := zs[i]'hiz
  have hz : zs[i]? = some z := by
    simp [z]
  exact ⟨x, y, z, hx, hy, hz, Hrel i x y z hx hy hz⟩

@[rocq_alias list_lookup_length]
theorem list_lookup_length {X : Type _} (x : X) (l : List X) :
    (l ++ [x])[l.length]? = some x := by
  simp

/-! ## Direct result aliases -/

abbrev postRel («Σ» : GRA.{g+1}) : Type (g+1) :=
  Any.t.{g} → Any.t.{g} → iProp «Σ»

abbrev elimPrecondResult («Σ» : GRA.{g+1}) : Type (g+1) :=
  Option (postRel.{g} «Σ») × Option (postRel.{g} «Σ») × Any.t.{g}

abbrev elimPrecondMid («Σ» : GRA.{g+1}) : Type (g+1) :=
  Option (postRel.{g} «Σ») × Any.t.{g}

abbrev elimSpawneePrecondResult («Σ» : GRA.{g+1}) : Type (g+1) :=
  Option (postRel.{g} «Σ») × Any.t.{g}

abbrev cUnit («Σ» : GRA.{g+1}) : GRAUR «Σ» :=
  (Discrete.CMRA.unit : GRAUR «Σ»)

/-! ## Raw CRIS event helpers used by the post-inlining Hoare trees -/

namespace ElimRel

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

abbrev cRet {R : Type r} (x : R) :
    itree (crisE.{g} «Σ») R :=
  Ret (E := crisE.{g} «Σ») x

abbrev chooseAny : Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
    Any.t.{g} (coreE.Choose Any.t.{g})

abbrev takeAny : Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
    Any.t.{g} (coreE.Take Any.t.{g})

abbrev chooseFalse : Citree.{g} (crisE.{g} «Σ») (EventProp.{g} False) :=
  trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
    (EventProp.{g} False) (coreE.Choose (EventProp.{g} False))

abbrev takeFalse : Citree.{g} (crisE.{g} «Σ») (EventProp.{g} False) :=
  trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
    (EventProp.{g} False) (coreE.Take (EventProp.{g} False))

abbrev chooseNat : Citree.{g} (crisE.{g} «Σ») EventNat.{g} :=
  trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
    EventNat.{g} (coreE.Choose EventNat.{g})

abbrev chooseFSpec (fsp : fspec_rel.{g} «Σ») :
    Citree.{g} (crisE.{g} «Σ») (FSpec.{g} «Σ» fsp) :=
  trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
    (FSpec.{g} «Σ» fsp) (coreE.Choose (FSpec.{g} «Σ» fsp))

abbrev takeFSpec (fsp : fspec_rel.{g} «Σ») :
    Citree.{g} (crisE.{g} «Σ») (FSpec.{g} «Σ» fsp) :=
  trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
    (FSpec.{g} «Σ» fsp) (coreE.Take (FSpec.{g} «Σ» fsp))

abbrev triggerAssume (P : iProp «Σ») :
    Citree.{g} (crisE.{g} «Σ») EventUnit.{g} :=
  trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») EventUnit.{g} (agE.Assume P)

abbrev triggerGuarantee (P : iProp «Σ») :
    Citree.{g} (crisE.{g} «Σ») EventUnit.{g} :=
  trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») EventUnit.{g} (agE.Guarantee P)

abbrev triggerSpawn (fn : String) (args : Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») EventNat.{g} :=
  trigger (E := callE.{g}) (F := crisE.{g} «Σ») EventNat.{g} (callE.Spawn fn args)

abbrev triggerYield (tid : Nat) :
    Citree.{g} (crisE.{g} «Σ») EventUnit.{g} :=
  trigger (E := callE.{g}) (F := crisE.{g} «Σ») EventUnit.{g} (callE.Yield tid)

abbrev triggerGetTid : Citree.{g} (crisE.{g} «Σ») EventNat.{g} :=
  trigger (E := callE.{g}) (F := crisE.{g} «Σ») EventNat.{g} callE.GetTid

abbrev triggerCore {X : Type (g+1)} (ev : coreE.{g} X) :
    Citree.{g} (crisE.{g} «Σ») X :=
  trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X ev

abbrev triggerPg {X : Type (g+1)} (ev : pgE.{g} X) :
    Citree.{g} (crisE.{g} «Σ») X :=
  trigger (E := pgE.{g}) (F := crisE.{g} «Σ») X ev

abbrev triggerAg {X : Type (g+1)} (ev : agE.{g} «Σ» X) :
    Citree.{g} (crisE.{g} «Σ») X :=
  trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev

/-- Coq `HoareSpawnE`. -/
@[rocq_alias HoareSpawnE]
def HoareSpawnE {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (fspo : Option (fspec_rel.{g} «Σ»)) (sspo : Bool) (fn : String) (varg : Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») EventNat.{g} :=
  if sspo then
    ITree.bind chooseAny fun arg =>
    Tau <| ITree.bind (triggerSpawn fn arg) fun tid =>
    Tau <| ITree.bind (triggerAssume (YIELD tid.down)) fun _ =>
    Tau <| ITree.bind (chooseFSpec (or_else fspo (fspec_to_rel fspec_trivial))) fun PQ =>
    Tau <| ITree.bind
      (triggerGuarantee
        (iprop((YIELD tid.down) -∗ (TID tid.down) -∗
          (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))) -∗
          (PQ.Precond varg arg))))
      fun _ =>
    Tau <| cRet tid
  else
    ITree.bind (triggerSpawn fn varg) fun tid => Tau <| cRet tid

/-- Coq `HoareYieldE`. -/
@[rocq_alias HoareYieldE]
def HoareYieldE {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sspo : Bool) (ntid : Nat) :
    Citree.{g} (crisE.{g} «Σ») EventUnit.{g} :=
  if sspo then
    ITree.bind chooseNat fun stid =>
    Tau <| ITree.bind
      (triggerGuarantee
        (iprop((TID stid.down) ∗ (YIELD ntid) ∗
          (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))))))
      fun _ =>
    Tau <| ITree.bind (triggerYield ntid) fun _ =>
    Tau <| ITree.bind
      (triggerAssume
        (iprop((TID stid.down) ∗ (YIELD stid.down) ∗
          (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))))))
      fun _ =>
    Tau <| cRet PUnit.unit
  else
    ITree.bind (triggerYield ntid) fun _ => Tau <| cRet PUnit.unit

/-- Coq `HoareGetTidE`. -/
@[rocq_alias HoareGetTidE]
def HoareGetTidE {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»] (sspo : Bool) :
    Citree.{g} (crisE.{g} «Σ») EventNat.{g} :=
  if sspo then
    ITree.bind chooseNat fun stid =>
    Tau <| ITree.bind (triggerGuarantee (TID stid.down)) fun _ =>
    Tau <| ITree.bind triggerGetTid fun tid =>
    Tau <| ITree.bind
        (triggerAssume (iprop(⌜tid.down = stid.down⌝ ∗ (TID stid.down))))
        fun _ =>
    Tau <| cRet tid
  else
    ITree.bind triggerGetTid fun tid => Tau <| cRet tid

/-- Coq `elim_precond`. -/
@[rocq_alias elim_precond]
def elim_precond {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (msk_in : Bool) (fspo fspo' : Option (fspec_rel.{g} «Σ»)) (varg : Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») (elimPrecondResult.{g} «Σ») :=
  ITree.bind
    (match fspo with
    | some fsp =>
        let callSpec : fspec_rel.{g} «Σ» :=
          if msk_in then fsp else fspec_to_rel fspec_trivial
        ITree.bind (chooseFSpec callSpec) (fun PQ =>
        Tau (ITree.bind chooseAny (fun arg =>
        Tau (ITree.bind (triggerGuarantee (PQ.Precond varg arg)) (fun _ =>
        Tau (Tau (cRet (some PQ.Postcond, arg))))))))
    | none =>
        Tau (cRet (none, varg)))
    (fun oa =>
      let oQ := oa.1
      let arg := oa.2
      match fspo' with
      | some fsp' =>
          ITree.bind (takeFSpec fsp') (fun PQ' =>
          Tau (ITree.bind takeAny (fun varg' =>
          Tau (ITree.bind (triggerAssume (PQ'.Precond varg' arg)) (fun _ =>
          Tau (cRet (oQ, some PQ'.Postcond, varg')))))))
      | none =>
          Tau (Tau (cRet (oQ, none, arg))))

/-- Coq `elim_postcond`. -/
@[rocq_alias elim_postcond]
def elim_postcond {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (Qo Qo' : Option (postRel.{g} «Σ»)) (vret' : Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  ITree.bind
    (match Qo' with
    | some Q' =>
        ITree.bind chooseAny (fun ret =>
        Tau (ITree.bind (triggerGuarantee (Q' vret' ret)) (fun _ =>
        Tau (Tau (Tau (cRet ret))))))
    | none =>
        Tau (Tau (cRet vret')))
    (fun ret =>
      match Qo with
      | some Q =>
          ITree.bind takeAny (fun vret =>
          Tau (ITree.bind (triggerAssume (Q vret ret)) (fun _ =>
          Tau (cRet vret))))
      | none =>
          cRet ret)

/-- Coq `elim_spawnee_precond`. -/
@[rocq_alias elim_spawnee_precond]
def elim_spawnee_precond {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (fspo : Option (fspec_rel.{g} «Σ»)) (arg : Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») (elimSpawneePrecondResult.{g} «Σ») :=
  match fspo with
  | some fsp =>
      ITree.bind (takeFSpec fsp) (fun PQ =>
      Tau (ITree.bind takeAny (fun varg =>
      Tau (ITree.bind (triggerAssume (PQ.Precond varg arg)) (fun _ =>
      Tau (cRet (some PQ.Postcond, varg)))))))
  | none =>
      Tau (Tau (cRet (none, arg)))

/-- Coq `elim_spawnee_postcond`. -/
@[rocq_alias elim_spawnee_postcond]
def elim_spawnee_postcond {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (Qo : Option (postRel.{g} «Σ»)) (vret : Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  match Qo with
  | some Q =>
      ITree.bind chooseAny (fun ret =>
      Tau (ITree.bind (triggerGuarantee (Q vret ret)) (fun _ =>
      Tau (cRet ret))))
  | none =>
      cRet vret

end ElimRel

export ElimRel (HoareSpawnE HoareYieldE HoareGetTidE elim_precond elim_postcond
  elim_spawnee_precond elim_spawnee_postcond)

/-! ## Coq `elim_rel_def` and Paco wrapper -/

abbrev elimRelT («Σ» : GRA.{g+1}) :=
  ∀ T : Type (g+1), GRAUR «Σ» →
    Citree.{g} (crisE.{g} «Σ») T →
    Citree.{g} (crisE.{g} «Σ») T → Prop

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

@[rocq_alias elim_rel_def]
inductive elim_rel_def (sp : specmap.{g} «Σ») (self : elimRelT.{g} «Σ») :
    elimRelT.{g} «Σ» where
  | elim_take_false {T : Type (g+1)}
      (ktrS : EventProp.{g} False → Citree.{g} (crisE.{g} «Σ») T)
      (itrT : Citree.{g} (crisE.{g} «Σ») T) :
      elim_rel_def sp self T (cUnit «Σ») (ITree.bind ElimRel.takeFalse ktrS) itrT
  | elim_tau_take_false {T : Type (g+1)}
      (ktrS : EventProp.{g} False → Citree.{g} (crisE.{g} «Σ») T)
      (itrT : Citree.{g} (crisE.{g} «Σ») T) :
      elim_rel_def sp self T (cUnit «Σ») (Tau (ITree.bind ElimRel.takeFalse ktrS)) itrT
  | elim_choose_false {T : Type (g+1)}
      (itrS : Citree.{g} (crisE.{g} «Σ») T)
      (ktrT : EventProp.{g} False → Citree.{g} (crisE.{g} «Σ») T) :
      elim_rel_def sp self T (cUnit «Σ») itrS (ITree.bind ElimRel.chooseFalse ktrT)
  | elim_rel_ret {T : Type (g+1)} (v : T) :
      elim_rel_def sp self T (cUnit «Σ»)
        (Ret (E := crisE.{g} «Σ») v) (Ret (E := crisE.{g} «Σ») v)
  | elim_rel_tau {T : Type (g+1)}
      (itrS itrT : Citree.{g} (crisE.{g} «Σ») T)
      (REL : self T (cUnit «Σ») itrS itrT) :
      elim_rel_def sp self T (cUnit «Σ») (Tau itrS) (Tau itrT)
  | elim_rel_core {T : Type (g+1)} {X : Type (g+1)}
      (ev : coreE.{g} X)
      (ktrS ktrT : X → Citree.{g} (crisE.{g} «Σ») T)
      (REL : ∀ x : X, self T (cUnit «Σ») (ktrS x) (ktrT x)) :
      elim_rel_def sp self T (cUnit «Σ»)
        (ITree.bind (ElimRel.triggerCore ev) ktrS)
        (ITree.bind (ElimRel.triggerCore ev) ktrT)
  | elim_rel_pg {T : Type (g+1)} {X : Type (g+1)}
      (ev : pgE.{g} X)
      (ktrS ktrT : X → Citree.{g} (crisE.{g} «Σ») T)
      (REL : ∀ x : X, self T (cUnit «Σ») (ktrS x) (ktrT x)) :
      elim_rel_def sp self T (cUnit «Σ»)
        (ITree.bind (ElimRel.triggerPg ev) ktrS)
        (ITree.bind (ElimRel.triggerPg ev) ktrT)
  | elim_rel_ag {T : Type (g+1)} {X : Type (g+1)}
      (ev : agE.{g} «Σ» X)
      (ktrS ktrT : X → Citree.{g} (crisE.{g} «Σ») T)
      (REL : ∀ x : X, self T (cUnit «Σ») (ktrS x) (ktrT x)) :
      elim_rel_def sp self T (cUnit «Σ»)
        (ITree.bind (ElimRel.triggerAg ev) ktrS)
        (ITree.bind (ElimRel.triggerAg ev) ktrT)
  | elim_rel_yield {T : Type (g+1)} (ntid : Nat)
      (ktrS ktrT : EventUnit.{g} → Citree.{g} (crisE.{g} «Σ») T)
      (itrS itrT : Citree.{g} (crisE.{g} «Σ») T)
      (SRC : itrS = ITree.bind (HoareYieldE (Γ := Γ) (α := α) (β := β) false ntid) ktrS)
      (TGT : itrT = ITree.bind (HoareYieldE (Γ := Γ) (α := α) (β := β) true ntid) ktrT)
      (REL : ∀ x, self T (cUnit «Σ») (ktrS x) (ktrT x)) :
      elim_rel_def sp self T (cUnit «Σ») itrS itrT
  | elim_rel_spawn {T : Type (g+1)} (fn : String) (args : Any.t.{g})
      (ktrS ktrT : EventNat.{g} → Citree.{g} (crisE.{g} «Σ») T)
      (itrS itrT : Citree.{g} (crisE.{g} «Σ») T)
      (SRC : itrS = ITree.bind
          (HoareSpawnE (Γ := Γ) (α := α) (β := β) none false fn args) ktrS)
      (TGT : itrT = ITree.bind
          (HoareSpawnE (Γ := Γ) (α := α) (β := β)
            (PartialMap.get? sp.1 (fname.funid fn)) true fn args) ktrT)
      (REL : ∀ x, self T (cUnit «Σ») (ktrS x) (ktrT x)) :
      elim_rel_def sp self T (cUnit «Σ») itrS itrT
  | elim_rel_precond {T : Type (g+1)}
      (fspo fspo' : Option (fspec_rel.{g} «Σ»)) (varg : Any.t.{g})
      (itrS : Citree.{g} (crisE.{g} «Σ») T)
      (itrT : Citree.{g} (crisE.{g} «Σ») T)
      (ktrT : elimPrecondResult.{g} «Σ» → Citree.{g} (crisE.{g} «Σ») T)
      (REL :
        ∀ P Q, fspec_flat fspo P Q →
          ∃ P' Q', fspec_flat fspo' P' Q' ∧
            (∀ arg, P varg arg ⊢ |==> P' varg arg) ∧
            self T (cUnit «Σ») itrS
              (ktrT (if fspo.isSome then some Q else none,
                if fspo'.isSome then some Q' else none, varg)))
      (TGT : itrT = ITree.bind
        (elim_precond (Γ := Γ) (α := α) (β := β) true fspo fspo' varg) ktrT) :
      elim_rel_def sp self T (cUnit «Σ») (Tau (Tau (Tau itrS))) itrT
  | elim_rel_postcond {T : Type (g+1)}
      (Qo Qo' : Option (postRel.{g} «Σ»)) (vret : Any.t.{g})
      (itrS : Citree.{g} (crisE.{g} «Σ») T)
      (itrT : Citree.{g} (crisE.{g} «Σ») T)
      (ktrT : Any.t.{g} → Citree.{g} (crisE.{g} «Σ») T)
      (REL :
        ∃ Q, (Qo = some Q ∨
              (Qo = none ∧ Q = fun varg arg => iprop(⌜varg = arg⌝))) ∧
          ∃ Q', (Qo' = some Q' ∨
                (Qo' = none ∧ Q' = fun varg arg => iprop(⌜varg = arg⌝))) ∧
            (∀ ret, Q' vret ret ⊢ |==> Q vret ret) ∧
            self T (cUnit «Σ») itrS (ktrT vret))
      (TGT : itrT = ITree.bind
        (elim_postcond (Γ := Γ) (α := α) (β := β) Qo Qo' vret) ktrT) :
      elim_rel_def sp self T (cUnit «Σ») (Tau (Tau itrS)) itrT
  | elim_rel_gettid {T : Type (g+1)}
      (ktrS ktrT : EventNat.{g} → Citree.{g} (crisE.{g} «Σ») T)
      (itrS itrT : Citree.{g} (crisE.{g} «Σ») T)
      (SRC : itrS = ITree.bind (HoareGetTidE (Γ := Γ) (α := α) (β := β) false) ktrS)
      (TGT : itrT = ITree.bind (HoareGetTidE (Γ := Γ) (α := α) (β := β) true) ktrT)
      (REL : ∀ x, self T (cUnit «Σ») (ktrS x) (ktrT x)) :
      elim_rel_def sp self T (cUnit «Σ») itrS itrT

@[rocq_alias elim_rel]
def elim_rel (sp : specmap.{g} «Σ») : elimRelT.{g} «Σ» :=
  paco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) Bot4

@[rocq_alias elim_rel_def_mon, paco]
theorem elim_rel_def_mon (sp : specmap.{g} «Σ») :
    monotone4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) := by
  intro T rdiff itrS itrT r1 r2 PR LE
  cases PR with
  | elim_take_false ktrS itrT =>
      exact elim_rel_def.elim_take_false (sp := sp) (self := r2) ktrS itrT
  | elim_tau_take_false ktrS itrT =>
      exact elim_rel_def.elim_tau_take_false (sp := sp) (self := r2) ktrS itrT
  | elim_choose_false itrS ktrT =>
      exact elim_rel_def.elim_choose_false (sp := sp) (self := r2) itrS ktrT
  | elim_rel_ret v =>
      exact elim_rel_def.elim_rel_ret (sp := sp) (self := r2) v
  | elim_rel_tau itrS itrT REL =>
      exact elim_rel_def.elim_rel_tau (sp := sp) (self := r2) itrS itrT
        (LE _ _ _ _ REL)
  | elim_rel_core ev ktrS ktrT REL =>
      exact elim_rel_def.elim_rel_core (sp := sp) (self := r2) ev ktrS ktrT
        (fun x => LE _ _ _ _ (REL x))
  | elim_rel_pg ev ktrS ktrT REL =>
      exact elim_rel_def.elim_rel_pg (sp := sp) (self := r2) ev ktrS ktrT
        (fun x => LE _ _ _ _ (REL x))
  | elim_rel_ag ev ktrS ktrT REL =>
      exact elim_rel_def.elim_rel_ag (sp := sp) (self := r2) ev ktrS ktrT
        (fun x => LE _ _ _ _ (REL x))
  | elim_rel_yield ntid ktrS ktrT itrS itrT SRC TGT REL =>
      exact elim_rel_def.elim_rel_yield (sp := sp) (self := r2) ntid ktrS ktrT
        itrS itrT SRC TGT (fun x => LE _ _ _ _ (REL x))
  | elim_rel_spawn fn args ktrS ktrT itrS itrT SRC TGT REL =>
      exact elim_rel_def.elim_rel_spawn (sp := sp) (self := r2) fn args ktrS ktrT
        itrS itrT SRC TGT (fun x => LE _ _ _ _ (REL x))
  | elim_rel_precond fspo fspo' varg itrS itrT ktrT REL TGT =>
      exact elim_rel_def.elim_rel_precond (sp := sp) (self := r2) fspo fspo' varg
        itrS itrT ktrT
        (fun P Q VS =>
          let ⟨P', Q', hflat, hpre, hrel⟩ := REL P Q VS
          ⟨P', Q', hflat, hpre, LE _ _ _ _ hrel⟩)
        TGT
  | elim_rel_postcond Qo Qo' vret itrS itrT ktrT REL TGT =>
      rcases REL with ⟨Q, hQ, Q', hQ', hpost, hrel⟩
      exact elim_rel_def.elim_rel_postcond (sp := sp) (self := r2) Qo Qo' vret
        itrS itrT ktrT
        ⟨Q, hQ, Q', hQ', hpost, LE _ _ _ _ hrel⟩
        TGT
  | elim_rel_gettid ktrS ktrT itrS itrT SRC TGT REL =>
      exact elim_rel_def.elim_rel_gettid (sp := sp) (self := r2) ktrS ktrT
        itrS itrT SRC TGT (fun x => LE _ _ _ _ (REL x))

@[rocq_alias elim_rel_bindC]
inductive elim_rel_bindC (r : elimRelT.{g} «Σ») : elimRelT.{g} «Σ» where
  | elim_rel_bindC_intro {T R : Type (g+1)} (r_diff : GRAUR «Σ»)
      (itrS itrT : Citree.{g} (crisE.{g} «Σ») R)
      (ktrS ktrT : R → Citree.{g} (crisE.{g} «Σ») T)
      (REL : r R r_diff itrS itrT)
      (KTR : ∀ v, r T (cUnit «Σ») (ktrS v) (ktrT v)) :
      elim_rel_bindC r T r_diff (ITree.bind itrS ktrS) (ITree.bind itrT ktrT)

omit [concGS «Σ»] in
@[rocq_alias elim_rel_bindC_mon]
theorem elim_rel_bindC_mon :
    monotone4 (@elim_rel_bindC.{g} «Σ») := by
  intro T rdiff itrS itrT r1 r2 IN LE
  cases IN with
  | elim_rel_bindC_intro rdiff itrS itrT ktrS ktrT REL KTR =>
      exact elim_rel_bindC.elim_rel_bindC_intro (r := r2) rdiff itrS itrT ktrS ktrT
        (LE _ _ _ _ REL) (fun v => LE _ _ _ _ (KTR v))

@[rocq_alias elim_rel_bindC_spec]
theorem elim_rel_bindC_spec (sp : specmap.{g} «Σ») :
    @elim_rel_bindC.{g} «Σ» <5=
      gupaco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp)
        (cpn4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp)) := by
  exact wrespect4_uclo (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp)
    (@elim_rel_bindC.{g} «Σ»)
    (elim_rel_def_mon (Γ := Γ) (α := α) (β := β) sp)
    (by
      constructor
      · exact elim_rel_bindC_mon
      · intro l r LE GF T rdiff itrS itrT PR
        cases PR with
        | elim_rel_bindC_intro rdiff0 itrS0 itrT0 ktrS ktrT REL KTR =>
          have STEP := GF _ _ _ _ REL
          cases STEP with
          | elim_take_false ktrS0 itrT0 =>
              rw [itreeS.bind_bind]
              exact elim_rel_def.elim_take_false (sp := sp)
                (self := rclo4 elim_rel_bindC r)
                (fun x => ITree.bind (ktrS0 x) ktrS) (ITree.bind itrT0 ktrT)
          | elim_tau_take_false ktrS0 itrT0 =>
              rw [itreeS.bind_tau, itreeS.bind_bind]
              exact elim_rel_def.elim_tau_take_false (sp := sp)
                (self := rclo4 elim_rel_bindC r)
                (fun x => ITree.bind (ktrS0 x) ktrS) (ITree.bind itrT0 ktrT)
          | elim_choose_false itrS0 ktrT0 =>
              rw [itreeS.bind_bind]
              exact elim_rel_def.elim_choose_false (sp := sp)
                (self := rclo4 elim_rel_bindC r)
                (ITree.bind itrS0 ktrS) (fun x => ITree.bind (ktrT0 x) ktrT)
          | elim_rel_ret v =>
              rw [itreeS.bind_ret_l, itreeS.bind_ret_l]
              exact elim_rel_def_mon (Γ := Γ) (α := α) (β := β) sp
                T (cUnit «Σ») (ktrS v) (ktrT v) r (rclo4 elim_rel_bindC r)
                (GF _ _ _ _ (KTR v))
                (fun _ _ _ _ h => rclo4.base h)
          | elim_rel_tau itrS1 itrT1 REL1 =>
              rw [itreeS.bind_tau, itreeS.bind_tau]
              exact elim_rel_def.elim_rel_tau (sp := sp)
                (self := rclo4 elim_rel_bindC r)
                (ITree.bind itrS1 ktrS) (ITree.bind itrT1 ktrT)
                (rclo4_clo_base elim_rel_bindC r _ _ _ _
                  (elim_rel_bindC.elim_rel_bindC_intro (r := r)
                    (cUnit «Σ») itrS1 itrT1 ktrS ktrT REL1
                    (fun v => LE _ _ _ _ (KTR v))))
          | elim_rel_core ev ktrS0 ktrT0 REL1 =>
              rw [itreeS.bind_bind, itreeS.bind_bind]
              exact elim_rel_def.elim_rel_core (sp := sp)
                (self := rclo4 elim_rel_bindC r) ev
                (fun x => ITree.bind (ktrS0 x) ktrS)
                (fun x => ITree.bind (ktrT0 x) ktrT)
                (fun x =>
                  rclo4_clo_base elim_rel_bindC r _ _ _ _
                    (elim_rel_bindC.elim_rel_bindC_intro (r := r)
                      (cUnit «Σ») (ktrS0 x) (ktrT0 x) ktrS ktrT (REL1 x)
                      (fun v => LE _ _ _ _ (KTR v))))
          | elim_rel_pg ev ktrS0 ktrT0 REL1 =>
              rw [itreeS.bind_bind, itreeS.bind_bind]
              exact elim_rel_def.elim_rel_pg (sp := sp)
                (self := rclo4 elim_rel_bindC r) ev
                (fun x => ITree.bind (ktrS0 x) ktrS)
                (fun x => ITree.bind (ktrT0 x) ktrT)
                (fun x =>
                  rclo4_clo_base elim_rel_bindC r _ _ _ _
                    (elim_rel_bindC.elim_rel_bindC_intro (r := r)
                      (cUnit «Σ») (ktrS0 x) (ktrT0 x) ktrS ktrT (REL1 x)
                      (fun v => LE _ _ _ _ (KTR v))))
          | elim_rel_ag ev ktrS0 ktrT0 REL1 =>
              rw [itreeS.bind_bind, itreeS.bind_bind]
              exact elim_rel_def.elim_rel_ag (sp := sp)
                (self := rclo4 elim_rel_bindC r) ev
                (fun x => ITree.bind (ktrS0 x) ktrS)
                (fun x => ITree.bind (ktrT0 x) ktrT)
                (fun x =>
                  rclo4_clo_base elim_rel_bindC r _ _ _ _
                    (elim_rel_bindC.elim_rel_bindC_intro (r := r)
                      (cUnit «Σ») (ktrS0 x) (ktrT0 x) ktrS ktrT (REL1 x)
                      (fun v => LE _ _ _ _ (KTR v))))
          | elim_rel_yield ntid ktrS0 ktrT0 _ _ SRC TGT REL1 =>
              exact elim_rel_def.elim_rel_yield (sp := sp)
                (self := rclo4 elim_rel_bindC r) ntid
                (fun z => ITree.bind (ktrS0 z) ktrS)
                (fun z => ITree.bind (ktrT0 z) ktrT)
                (ITree.bind itrS0 ktrS) (ITree.bind itrT0 ktrT)
                (by rw [SRC, itreeS.bind_bind])
                (by rw [TGT, itreeS.bind_bind])
                (fun z =>
                  rclo4_clo_base elim_rel_bindC r _ _ _ _
                    (elim_rel_bindC.elim_rel_bindC_intro (r := r)
                      (cUnit «Σ») (ktrS0 z) (ktrT0 z) ktrS ktrT (REL1 z)
                      (fun v => LE _ _ _ _ (KTR v))))
          | elim_rel_spawn fn args ktrS0 ktrT0 _ _ SRC TGT REL1 =>
              exact elim_rel_def.elim_rel_spawn (sp := sp)
                (self := rclo4 elim_rel_bindC r) fn args
                (fun z => ITree.bind (ktrS0 z) ktrS)
                (fun z => ITree.bind (ktrT0 z) ktrT)
                (ITree.bind itrS0 ktrS) (ITree.bind itrT0 ktrT)
                (by rw [SRC, itreeS.bind_bind])
                (by rw [TGT, itreeS.bind_bind])
                (fun z =>
                  rclo4_clo_base elim_rel_bindC r _ _ _ _
                    (elim_rel_bindC.elim_rel_bindC_intro (r := r)
                      (cUnit «Σ») (ktrS0 z) (ktrT0 z) ktrS ktrT (REL1 z)
                      (fun v => LE _ _ _ _ (KTR v))))
          | elim_rel_precond fspo fspo' varg itrS1 _ ktrT0 REL1 TGT =>
              rw [itreeS.bind_tau, itreeS.bind_tau, itreeS.bind_tau]
              exact elim_rel_def.elim_rel_precond (sp := sp)
                (self := rclo4 elim_rel_bindC r) fspo fspo' varg
                (ITree.bind itrS1 ktrS) (ITree.bind itrT0 ktrT)
                (fun x => ITree.bind (ktrT0 x) ktrT)
                (fun P Q VS =>
                  let ⟨P', Q', hflat, hpre, hrel⟩ := REL1 P Q VS
                  ⟨P', Q', hflat, hpre,
                    rclo4_clo_base elim_rel_bindC r _ _ _ _
                      (elim_rel_bindC.elim_rel_bindC_intro (r := r)
                        (cUnit «Σ») itrS1
                        (ktrT0 (if fspo.isSome then some Q else none,
                          if fspo'.isSome then some Q' else none, varg))
                        ktrS ktrT hrel (fun v => LE _ _ _ _ (KTR v)))⟩)
                (by rw [TGT, itreeS.bind_bind])
          | elim_rel_postcond Qo Qo' vret itrS1 _ ktrT0 REL1 TGT =>
              rw [itreeS.bind_tau, itreeS.bind_tau]
              exact elim_rel_def.elim_rel_postcond (sp := sp)
                (self := rclo4 elim_rel_bindC r) Qo Qo' vret
                (ITree.bind itrS1 ktrS) (ITree.bind itrT0 ktrT)
                (fun x => ITree.bind (ktrT0 x) ktrT)
                (by
                  rcases REL1 with ⟨Q, hQ, Q', hQ', hpost, hrel⟩
                  exact ⟨Q, hQ, Q', hQ', hpost,
                    rclo4_clo_base elim_rel_bindC r _ _ _ _
                      (elim_rel_bindC.elim_rel_bindC_intro (r := r)
                        (cUnit «Σ») itrS1 (ktrT0 vret)
                        ktrS ktrT hrel (fun v => LE _ _ _ _ (KTR v)))⟩)
                (by rw [TGT, itreeS.bind_bind])
          | elim_rel_gettid ktrS0 ktrT0 _ _ SRC TGT REL1 =>
              exact elim_rel_def.elim_rel_gettid (sp := sp)
                (self := rclo4 elim_rel_bindC r)
                (fun z => ITree.bind (ktrS0 z) ktrS)
                (fun z => ITree.bind (ktrT0 z) ktrT)
                (ITree.bind itrS0 ktrS) (ITree.bind itrT0 ktrT)
                (by rw [SRC, itreeS.bind_bind])
                (by rw [TGT, itreeS.bind_bind])
                (fun z =>
                  rclo4_clo_base elim_rel_bindC r _ _ _ _
                    (elim_rel_bindC.elim_rel_bindC_intro (r := r)
                      (cUnit «Σ») (ktrS0 z) (ktrT0 z) ktrS ktrT (REL1 z)
                      (fun v => LE _ _ _ _ (KTR v)))))

private theorem elimRel_sandbox_trigger_id {«Σ» : GRA.{g+1}}
    (msk : emask.{g} «Σ») {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    {X : Type (g+1)} (ev : E X)
    (h : msk X (subevent (E := E) (F := crisE.{g} «Σ») X ev) = true) :
    SB.sandbox msk (trigger (E := E) (F := crisE.{g} «Σ») X ev) =
      trigger (E := E) (F := crisE.{g} «Σ») X ev := by
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  simp [h, SBRed.ret]

private theorem elimRel_sandbox_trigger_false {«Σ» : GRA.{g+1}}
    (msk : emask.{g} «Σ») {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    {X : Type (g+1)} (ev : E X)
    (h : (msk X (subevent (E := E) (F := crisE.{g} «Σ») X ev) ||
        SB.msk_default X (subevent (E := E) (F := crisE.{g} «Σ») X ev)) = false) :
    SB.sandbox msk (trigger (E := E) (F := crisE.{g} «Σ») X ev) =
      impossibleU (E := crisE.{g} «Σ») (A := X) := by
  change SB.sandbox msk
      (Vis (subevent (E := E) (F := crisE.{g} «Σ») X ev) (fun x : X => Ret x)) =
    impossibleU (E := crisE.{g} «Σ») (A := X)
  rw [SBRed.vis]
  rw [h]
  simp
  unfold impossibleU
  exact vis_trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
    (coreE.Take (EventProp.{g} False))
    (fun h : EventProp.{g} False =>
      (False.elim h.down.down : Citree.{g} (crisE.{g} «Σ») X))

private theorem elimRel_inline_impossibleU
    (prog : String → fbody.{g} «Σ») {A : Type r} :
    inline_body prog (impossibleU (E := crisE.{g} «Σ») (A := A)) =
      impossibleU (E := crisE.{g} «Σ») (A := A) := by
  unfold impossibleU
  rw [MIRed.core (prog := prog) (ev := coreE.Take (EventProp.{g} False))
    (ktr := fun h : EventProp.{g} False =>
      (False.elim h.down.down : itree (crisE.{g} «Σ») A))]
  apply congrArg
  funext h
  exact False.elim h.down.down

private theorem elimRel_inline_sandbox_trigger_false_bind
    (prog : String → fbody.{g} «Σ») (msk : emask.{g} «Σ»)
    {E : iEvent.{g}} [E -< crisE.{g} «Σ»] {X : Type (g+1)} {T : Type (g+1)}
    (ev : E X)
    (h : (msk X (subevent (E := E) (F := crisE.{g} «Σ») X ev) ||
        SB.msk_default X (subevent (E := E) (F := crisE.{g} «Σ») X ev)) = false)
    (ktr : X → Citree.{g} (crisE.{g} «Σ») T) :
    ITree.bind
        (inline_body prog
          (SB.sandbox msk (trigger (E := E) (F := crisE.{g} «Σ») X ev)))
        ktr =
      ITree.bind (ElimRel.takeFalse («Σ» := «Σ»))
        (fun h : EventProp.{g} False => False.elim h.down.down) := by
  rw [elimRel_sandbox_trigger_false msk ev h]
  rw [elimRel_inline_impossibleU prog]
  rw [impossibleU_bind]
  unfold impossibleU ElimRel.takeFalse
  rfl

private theorem SBRed_SModTr_chooseAny (msk : emask.{g} «Σ») (IMG : img_msk msk) :
    SB.sandbox msk (SModTr.chooseAny («Σ» := «Σ»)) = SModTr.chooseAny («Σ» := «Σ») := by
  rcases IMG with ⟨_, Hchoose, _⟩
  unfold SModTr.chooseAny
  exact elimRel_sandbox_trigger_id msk (coreE.Choose Any.t.{g}) (Hchoose Any.t.{g})

private theorem SBRed_SModTr_takeAny (msk : emask.{g} «Σ») (IMG : img_msk msk) :
    SB.sandbox msk (SModTr.takeAny («Σ» := «Σ»)) = SModTr.takeAny («Σ» := «Σ») := by
  rcases IMG with ⟨Htake, _⟩
  unfold SModTr.takeAny
  exact elimRel_sandbox_trigger_id msk (coreE.Take Any.t.{g}) (Htake Any.t.{g})

private theorem SBRed_SModTr_chooseNat (msk : emask.{g} «Σ») (IMG : img_msk msk) :
    SB.sandbox msk (SModTr.chooseNat («Σ» := «Σ»)) = SModTr.chooseNat («Σ» := «Σ») := by
  rcases IMG with ⟨_, Hchoose, _⟩
  unfold SModTr.chooseNat
  exact elimRel_sandbox_trigger_id msk (coreE.Choose EventNat.{g}) (Hchoose EventNat.{g})

private theorem SBRed_SModTr_chooseFSpec (msk : emask.{g} «Σ»)
    (fsp : fspec_rel.{g} «Σ») (IMG : img_msk msk) :
    SB.sandbox msk (SModTr.chooseFSpec («Σ» := «Σ») fsp) =
      SModTr.chooseFSpec («Σ» := «Σ») fsp := by
  rcases IMG with ⟨_, Hchoose, _⟩
  unfold SModTr.chooseFSpec
  exact elimRel_sandbox_trigger_id msk (coreE.Choose (FSpec.{g} «Σ» fsp))
    (Hchoose (FSpec.{g} «Σ» fsp))

private theorem SBRed_SModTr_takeFSpec (msk : emask.{g} «Σ»)
    (fsp : fspec_rel.{g} «Σ») (IMG : img_msk msk) :
    SB.sandbox msk (SModTr.takeFSpec («Σ» := «Σ») fsp) =
      SModTr.takeFSpec («Σ» := «Σ») fsp := by
  rcases IMG with ⟨Htake, _⟩
  unfold SModTr.takeFSpec
  exact elimRel_sandbox_trigger_id msk (coreE.Take (FSpec.{g} «Σ» fsp))
    (Htake (FSpec.{g} «Σ» fsp))

private theorem SBRed_SModTr_triggerAssume (msk : emask.{g} «Σ») (P : iProp «Σ»)
    (IMG : img_msk msk) :
    SB.sandbox msk (SModTr.triggerAssume («Σ» := «Σ») P) =
      SModTr.triggerAssume («Σ» := «Σ») P := by
  rcases IMG with ⟨_, _, Hassume, _⟩
  unfold SModTr.triggerAssume
  rw [SBRed.bind, elimRel_sandbox_trigger_id msk (agE.Assume P) (Hassume P)]
  simp [SBRed.ret]

private theorem SBRed_SModTr_triggerGuarantee (msk : emask.{g} «Σ») (P : iProp «Σ»)
    (IMG : img_msk msk) :
    SB.sandbox msk (SModTr.triggerGuarantee («Σ» := «Σ») P) =
      SModTr.triggerGuarantee («Σ» := «Σ») P := by
  rcases IMG with ⟨_, _, _, _, Hguarantee⟩
  unfold SModTr.triggerGuarantee
  rw [SBRed.bind, elimRel_sandbox_trigger_id msk (agE.Guarantee P) (Hguarantee P)]
  simp [SBRed.ret]

private theorem SBRed_SModTr_triggerCall (msk : emask.{g} «Σ»)
    (fn : String) (arg : Any.t.{g})
    (MSK : msk _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
      Any.t.{g} (callE.Call fn arg)) = true) :
    SB.sandbox msk (SModTr.triggerCall («Σ» := «Σ») fn arg) =
      SModTr.triggerCall («Σ» := «Σ») fn arg := by
  unfold SModTr.triggerCall
  exact elimRel_sandbox_trigger_id msk (callE.Call fn arg) MSK

private theorem SBRed_SModTr_triggerSpawn (msk : emask.{g} «Σ»)
    (fn : String) (arg : Any.t.{g})
    (MSK : msk _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
      EventNat.{g} (callE.Spawn fn arg)) = true) :
    SB.sandbox msk (SModTr.triggerSpawn («Σ» := «Σ») fn arg) =
      SModTr.triggerSpawn («Σ» := «Σ») fn arg := by
  unfold SModTr.triggerSpawn
  exact elimRel_sandbox_trigger_id msk (callE.Spawn fn arg) MSK

private theorem SBRed_SModTr_triggerYield (msk : emask.{g} «Σ») (tid : Nat)
    (MSK : msk _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
      EventUnit.{g} (callE.Yield tid)) = true) :
    SB.sandbox msk (SModTr.triggerYield («Σ» := «Σ») tid) =
      SModTr.triggerYield («Σ» := «Σ») tid := by
  unfold SModTr.triggerYield
  exact elimRel_sandbox_trigger_id msk (callE.Yield tid) MSK

private theorem SBRed_SModTr_triggerGetTid (msk : emask.{g} «Σ»)
    (MSK : msk _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
      EventNat.{g} callE.GetTid) = true) :
    SB.sandbox msk (SModTr.triggerGetTid («Σ» := «Σ»)) =
      SModTr.triggerGetTid («Σ» := «Σ») := by
  unfold SModTr.triggerGetTid
  exact elimRel_sandbox_trigger_id msk callE.GetTid MSK

@[rocq_alias SBRed_HoareSpawn]
theorem SBRed_HoareSpawn (msk : emask.{g} «Σ») (fn : String) (varg : Any.t.{g})
    (sspo : Bool) (fspo : Option (fspec_rel.{g} «Σ»))
    (MSK : ∀ x : Any.t.{g},
      msk _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        EventNat.{g} (callE.Spawn fn x)) = true)
    (IMG : img_msk msk) :
    SB.sandbox msk (SModTr.HoareSpawn (Γ := Γ) (α := α) (β := β) fspo sspo fn varg) =
      SModTr.HoareSpawn (Γ := Γ) (α := α) (β := β) fspo sspo fn varg := by
  cases sspo
  · unfold SModTr.HoareSpawn
    simp only [Bool.false_eq_true, reduceIte]
    exact SBRed_SModTr_triggerSpawn msk fn varg (MSK varg)
  · unfold SModTr.HoareSpawn
    simp only [reduceIte]
    rw [SBRed.bind, SBRed_SModTr_chooseAny msk IMG]
    apply congrArg
    funext arg
    rw [SBRed.bind, SBRed_SModTr_triggerSpawn msk fn arg (MSK arg)]
    apply congrArg
    funext tid
    rw [SBRed.bind, SBRed_SModTr_triggerAssume msk (YIELD tid.down) IMG]
    apply congrArg
    funext _
    rw [SBRed.bind, SBRed_SModTr_chooseFSpec msk
      (or_else fspo (fspec_to_rel fspec_trivial)) IMG]
    apply congrArg
    funext PQ
    rw [SBRed.bind, SBRed_SModTr_triggerGuarantee msk
      (iprop((YIELD tid.down) -∗ (TID tid.down) -∗
        (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))) -∗
        PQ.Precond varg arg)) IMG]
    simp [SBRed.ret]

private theorem SBRed_HoareCall (msk : emask.{g} «Σ») (fn : String) (varg : Any.t.{g})
    (omsk : Option (emask.{g} «Σ»)) (fspo : Option (fspec_rel.{g} «Σ»))
    (MSK : ∀ x : Any.t.{g},
      msk _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (callE.Call fn x)) = true)
    (IMG : img_msk msk) :
    SB.sandbox msk (SModTr.HoareCall («Σ» := «Σ») fspo omsk fn varg) =
      SModTr.HoareCall («Σ» := «Σ») fspo omsk fn varg := by
  cases fspo with
  | none =>
      unfold SModTr.HoareCall
      exact SBRed_SModTr_triggerCall msk fn varg (MSK varg)
  | some fsp =>
      unfold SModTr.HoareCall
      rw [SBRed.bind]
      rw [SBRed_SModTr_chooseFSpec msk
        (if SModTr.omask_check omsk
            (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
              Any.t.{g} (callE.Call fn varg))
         then fsp else fspec_to_rel fspec_trivial) IMG]
      apply congrArg
      funext PQ
      rw [SBRed.bind, SBRed_SModTr_chooseAny msk IMG]
      apply congrArg
      funext arg
      rw [SBRed.bind, SBRed_SModTr_triggerGuarantee msk (PQ.Precond varg arg) IMG]
      apply congrArg
      funext _
      rw [SBRed.bind, SBRed_SModTr_triggerCall msk fn arg (MSK arg)]
      apply congrArg
      funext ret
      rw [SBRed.bind, SBRed_SModTr_takeAny msk IMG]
      apply congrArg
      funext vret
      rw [SBRed.bind, SBRed_SModTr_triggerAssume msk (PQ.Postcond vret ret) IMG]
      simp [SBRed.ret]

@[rocq_alias SBRed_HoareYield]
theorem SBRed_HoareYield (msk : emask.{g} «Σ») (sspo : Bool)
    (omsk : Option (emask.{g} «Σ»)) (ntid : Nat)
    (MSK : msk _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
      EventUnit.{g} (callE.Yield ntid)) = true)
    (IMG : img_msk msk) :
    SB.sandbox msk (SModTr.HoareYield (Γ := Γ) (α := α) (β := β) sspo omsk ntid) =
      SModTr.HoareYield (Γ := Γ) (α := α) (β := β) sspo omsk ntid := by
  cases sspo
  · unfold SModTr.HoareYield
    simp only [Bool.false_eq_true, reduceIte]
    exact SBRed_SModTr_triggerYield msk ntid MSK
  · unfold SModTr.HoareYield
    simp only [reduceIte]
    rw [SBRed.bind, SBRed_SModTr_chooseNat msk IMG]
    apply congrArg
    funext stid
    rw [SBRed.bind, SBRed_SModTr_triggerGuarantee msk
      (if SModTr.omask_check omsk
          (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
            EventUnit.{g} (callE.Yield ntid))
       then iprop((TID stid.down) ∗ (YIELD ntid) ∗
          (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))))
       else iprop(emp)) IMG]
    apply congrArg
    funext _
    rw [SBRed.bind, SBRed_SModTr_triggerYield msk ntid MSK]
    apply congrArg
    funext _
    rw [SBRed.bind, SBRed_SModTr_triggerAssume msk
      (iprop((TID stid.down) ∗ (YIELD stid.down) ∗
        (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))))) IMG]
    simp [SBRed.ret]

@[rocq_alias SBRed_HoareGetTid]
theorem SBRed_HoareGetTid (msk : emask.{g} «Σ») (sspo : Bool)
    (omsk : Option (emask.{g} «Σ»))
    (MSK : msk _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
      EventNat.{g} callE.GetTid) = true)
    (IMG : img_msk msk) :
    SB.sandbox msk (SModTr.HoareGetTid («Σ» := «Σ») sspo omsk) =
      SModTr.HoareGetTid («Σ» := «Σ») sspo omsk := by
  cases sspo
  · unfold SModTr.HoareGetTid
    simp only [Bool.false_eq_true, reduceIte]
    exact SBRed_SModTr_triggerGetTid msk MSK
  · unfold SModTr.HoareGetTid
    simp only [reduceIte]
    rw [SBRed.bind, SBRed_SModTr_chooseNat msk IMG]
    apply congrArg
    funext stid
    rw [SBRed.bind, SBRed_SModTr_triggerGuarantee msk
      (if SModTr.omask_check omsk
          (subevent (E := callE.{g}) (F := crisE.{g} «Σ») EventNat.{g} callE.GetTid)
       then iprop((TID stid.down)) else iprop(emp)) IMG]
    apply congrArg
    funext _
    rw [SBRed.bind, SBRed_SModTr_triggerGetTid msk MSK]
    apply congrArg
    funext tid
    rw [SBRed.bind, SBRed_SModTr_triggerAssume msk
      (iprop(⌜tid.down = stid.down⌝ ∗ (TID stid.down))) IMG]
    simp [SBRed.ret]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_triggerSpawn (prog : String → fbody.{g} «Σ»)
    (fn : String) (arg : Any.t.{g}) :
    inline_body prog (SModTr.triggerSpawn («Σ» := «Σ») fn arg) =
      ITree.bind (ElimRel.triggerSpawn («Σ» := «Σ») fn arg)
        (fun tid : EventNat.{g} => Tau (Ret (E := crisE.{g} «Σ») tid)) := by
  unfold SModTr.triggerSpawn ElimRel.triggerSpawn
  conv_lhs =>
    rw [← itreeS.bind_ret_r
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ») EventNat.{g}
        (callE.Spawn fn arg))]
  rw [MIRed.spawn (prog := prog) (fn := fn) (args := arg)
    (ktr := fun tid : EventNat.{g} => Ret (E := crisE.{g} «Σ») tid)]
  simp [MIRed.ret]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_triggerYield (prog : String → fbody.{g} «Σ»)
    (tid : Nat) :
    inline_body prog (SModTr.triggerYield («Σ» := «Σ») tid) =
      ITree.bind (ElimRel.triggerYield («Σ» := «Σ») tid)
        (fun _ : EventUnit.{g} => Tau (Ret (E := crisE.{g} «Σ») PUnit.unit)) := by
  unfold SModTr.triggerYield ElimRel.triggerYield
  conv_lhs =>
    rw [← itreeS.bind_ret_r
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ») EventUnit.{g}
        (callE.Yield tid))]
  rw [MIRed.yield (prog := prog) (tid := tid)
    (ktr := fun _ : EventUnit.{g} => Ret (E := crisE.{g} «Σ») PUnit.unit)]
  simp [MIRed.ret]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_triggerGetTid (prog : String → fbody.{g} «Σ») :
    inline_body prog (SModTr.triggerGetTid («Σ» := «Σ»)) =
      ITree.bind (ElimRel.triggerGetTid («Σ» := «Σ»))
        (fun tid : EventNat.{g} => Tau (Ret (E := crisE.{g} «Σ») tid)) := by
  unfold SModTr.triggerGetTid ElimRel.triggerGetTid
  conv_lhs =>
    rw [← itreeS.bind_ret_r
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ») EventNat.{g} callE.GetTid)]
  rw [MIRed.gettid (prog := prog)
    (ktr := fun tid : EventNat.{g} => Ret (E := crisE.{g} «Σ») tid)]
  simp [MIRed.ret]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_triggerCall_bind (prog : String → fbody.{g} «Σ»)
    {T : Type (g+1)} (fn : String) (arg : Any.t.{g})
    (k : Any.t.{g} → Citree.{g} (crisE.{g} «Σ») T) :
    inline_body prog (ITree.bind (SModTr.triggerCall («Σ» := «Σ») fn arg) k) =
      Tau (inline_body prog (ITree.bind (prog fn arg) (fun x : Any.t.{g} => Tau (k x)))) := by
  unfold SModTr.triggerCall
  rw [MIRed.call (prog := prog) (fn := fn) (arg := arg) (ktr := k)]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_triggerCall (prog : String → fbody.{g} «Σ»)
    (fn : String) (arg : Any.t.{g}) :
    inline_body prog (SModTr.triggerCall («Σ» := «Σ») fn arg) =
      Tau (inline_body prog (ITree.bind (prog fn arg)
        (fun x : Any.t.{g} => Tau (Ret (E := crisE.{g} «Σ») x)))) := by
  unfold SModTr.triggerCall
  conv_lhs =>
    rw [← itreeS.bind_ret_r
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ») Any.t.{g}
        (callE.Call fn arg))]
  rw [MIRed.call (prog := prog) (fn := fn) (arg := arg)
    (ktr := fun x : Any.t.{g} => Ret (E := crisE.{g} «Σ») x)]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_triggerAssume_bind (prog : String → fbody.{g} «Σ»)
    {T : Type (g+1)} (P : iProp «Σ»)
    (k : Unit → Citree.{g} (crisE.{g} «Σ») T) :
    inline_body prog (ITree.bind (SModTr.triggerAssume («Σ» := «Σ») P) k) =
      ITree.bind (ElimRel.triggerAssume («Σ» := «Σ») P)
        (fun _ : EventUnit.{g} => Tau (inline_body prog (k ()))) := by
  unfold SModTr.triggerAssume ElimRel.triggerAssume
  rw [itreeS.bind_bind]
  simp [itreeS.bind_ret_l]
  rw [MIRed.ag (prog := prog) (ev := agE.Assume P) (ktr := fun _ : EventUnit.{g} => k ())]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_triggerAssume_raw (prog : String → fbody.{g} «Σ»)
    (P : iProp «Σ») :
    inline_body prog (SModTr.triggerAssume («Σ» := «Σ») P) =
      ITree.bind (ElimRel.triggerAssume («Σ» := «Σ») P)
        (fun _ : EventUnit.{g} => Tau (Ret (E := crisE.{g} «Σ») ())) := by
  unfold SModTr.triggerAssume ElimRel.triggerAssume
  rw [MIRed.ag (prog := prog) (ev := agE.Assume P)
    (ktr := fun _ : EventUnit.{g} => Ret (E := crisE.{g} «Σ») ())]
  simp [MIRed.ret]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_triggerGuarantee_bind (prog : String → fbody.{g} «Σ»)
    {T : Type (g+1)} (P : iProp «Σ»)
    (k : Unit → Citree.{g} (crisE.{g} «Σ») T) :
    inline_body prog (ITree.bind (SModTr.triggerGuarantee («Σ» := «Σ») P) k) =
      ITree.bind (ElimRel.triggerGuarantee («Σ» := «Σ») P)
        (fun _ : EventUnit.{g} => Tau (inline_body prog (k ()))) := by
  unfold SModTr.triggerGuarantee ElimRel.triggerGuarantee
  rw [itreeS.bind_bind]
  simp [itreeS.bind_ret_l]
  rw [MIRed.ag (prog := prog) (ev := agE.Guarantee P)
    (ktr := fun _ : EventUnit.{g} => k ())]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_chooseAny_bind (prog : String → fbody.{g} «Σ»)
    {T : Type (g+1)}
    (k : Any.t.{g} → Citree.{g} (crisE.{g} «Σ») T) :
    inline_body prog (ITree.bind (SModTr.chooseAny («Σ» := «Σ»)) k) =
      ITree.bind (ElimRel.chooseAny («Σ» := «Σ»))
        (fun x : Any.t.{g} => Tau (inline_body prog (k x))) := by
  unfold SModTr.chooseAny ElimRel.chooseAny
  rw [MIRed.core (prog := prog) (ev := coreE.Choose Any.t.{g}) (ktr := k)]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_takeAny_bind (prog : String → fbody.{g} «Σ»)
    {T : Type (g+1)}
    (k : Any.t.{g} → Citree.{g} (crisE.{g} «Σ») T) :
    inline_body prog (ITree.bind (SModTr.takeAny («Σ» := «Σ»)) k) =
      ITree.bind (ElimRel.takeAny («Σ» := «Σ»))
        (fun x : Any.t.{g} => Tau (inline_body prog (k x))) := by
  unfold SModTr.takeAny ElimRel.takeAny
  rw [MIRed.core (prog := prog) (ev := coreE.Take Any.t.{g}) (ktr := k)]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_takeAny_raw (prog : String → fbody.{g} «Σ») :
    inline_body prog (SModTr.takeAny («Σ» := «Σ»)) =
      ITree.bind (ElimRel.takeAny («Σ» := «Σ»))
        (fun x : Any.t.{g} => Tau (Ret (E := crisE.{g} «Σ») x)) := by
  unfold SModTr.takeAny ElimRel.takeAny
  conv_lhs =>
    rw [← itreeS.bind_ret_r
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (coreE.Take Any.t.{g}))]
  rw [MIRed.core (prog := prog) (ev := coreE.Take Any.t.{g})
    (ktr := fun x : Any.t.{g} => Ret (E := crisE.{g} «Σ») x)]
  simp [MIRed.ret]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_takeAny_triggerAssume_ret
    (prog : String → fbody.{g} «Σ»)
    (Q : Any.t.{g} → Any.t.{g} → iProp «Σ») (ret : Any.t.{g}) :
    ITree.bind (inline_body prog (SModTr.takeAny («Σ» := «Σ»)))
      (fun vret : Any.t.{g} =>
        ITree.bind
          (inline_body prog (SModTr.triggerAssume («Σ» := «Σ») (Q vret ret)))
          (fun _ : Unit => Ret (E := crisE.{g} «Σ») vret)) =
      ITree.bind (ElimRel.takeAny («Σ» := «Σ»))
        (fun vret : Any.t.{g} =>
          Tau (ITree.bind (ElimRel.triggerAssume («Σ» := «Σ») (Q vret ret))
            (fun _ : EventUnit.{g} => Tau (Ret (E := crisE.{g} «Σ») vret)))) := by
  rw [MIRed_SModTr_takeAny_raw]
  rw [itreeS.bind_bind]
  apply congrArg
  funext vret
  rw [itreeS.bind_tau]
  apply congrArg
  rw [itreeS.bind_ret_l]
  rw [MIRed_SModTr_triggerAssume_raw]
  rw [itreeS.bind_bind]
  apply congrArg
  funext _
  simp [itreeS.bind_tau, itreeS.bind_ret_l]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_chooseNat_bind (prog : String → fbody.{g} «Σ»)
    {T : Type (g+1)}
    (k : EventNat.{g} → Citree.{g} (crisE.{g} «Σ») T) :
    inline_body prog (ITree.bind (SModTr.chooseNat («Σ» := «Σ»)) k) =
      ITree.bind (ElimRel.chooseNat («Σ» := «Σ»))
        (fun x : EventNat.{g} => Tau (inline_body prog (k x))) := by
  unfold SModTr.chooseNat ElimRel.chooseNat
  rw [MIRed.core (prog := prog) (ev := coreE.Choose EventNat.{g}) (ktr := k)]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_chooseFSpec_bind (prog : String → fbody.{g} «Σ»)
    {T : Type (g+1)} (fsp : fspec_rel.{g} «Σ»)
    (k : FSpec.{g} «Σ» fsp → Citree.{g} (crisE.{g} «Σ») T) :
    inline_body prog (ITree.bind (SModTr.chooseFSpec («Σ» := «Σ») fsp) k) =
      ITree.bind (ElimRel.chooseFSpec («Σ» := «Σ») fsp)
        (fun x : FSpec.{g} «Σ» fsp => Tau (inline_body prog (k x))) := by
  unfold SModTr.chooseFSpec ElimRel.chooseFSpec
  rw [MIRed.core (prog := prog) (ev := coreE.Choose (FSpec.{g} «Σ» fsp)) (ktr := k)]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_takeFSpec_bind (prog : String → fbody.{g} «Σ»)
    {T : Type (g+1)} (fsp : fspec_rel.{g} «Σ»)
    (k : FSpec.{g} «Σ» fsp → Citree.{g} (crisE.{g} «Σ») T) :
    inline_body prog (ITree.bind (SModTr.takeFSpec («Σ» := «Σ») fsp) k) =
      ITree.bind (ElimRel.takeFSpec («Σ» := «Σ») fsp)
        (fun x : FSpec.{g} «Σ» fsp => Tau (inline_body prog (k x))) := by
  unfold SModTr.takeFSpec ElimRel.takeFSpec
  rw [MIRed.core (prog := prog) (ev := coreE.Take (FSpec.{g} «Σ» fsp)) (ktr := k)]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_triggerSpawn_bind (prog : String → fbody.{g} «Σ»)
    {T : Type (g+1)} (fn : String) (arg : Any.t.{g})
    (k : EventNat.{g} → Citree.{g} (crisE.{g} «Σ») T) :
    inline_body prog (ITree.bind (SModTr.triggerSpawn («Σ» := «Σ») fn arg) k) =
      ITree.bind (ElimRel.triggerSpawn («Σ» := «Σ») fn arg)
        (fun tid : EventNat.{g} => Tau (inline_body prog (k tid))) := by
  unfold SModTr.triggerSpawn ElimRel.triggerSpawn
  rw [MIRed.spawn (prog := prog) (fn := fn) (args := arg) (ktr := k)]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_triggerYield_bind (prog : String → fbody.{g} «Σ»)
    {T : Type (g+1)} (tid : Nat)
    (k : EventUnit.{g} → Citree.{g} (crisE.{g} «Σ») T) :
    inline_body prog (ITree.bind (SModTr.triggerYield («Σ» := «Σ») tid) k) =
      ITree.bind (ElimRel.triggerYield («Σ» := «Σ») tid)
        (fun x : EventUnit.{g} => Tau (inline_body prog (k x))) := by
  unfold SModTr.triggerYield ElimRel.triggerYield
  rw [MIRed.yield (prog := prog) (tid := tid) (ktr := k)]

omit [concGS «Σ»] in
private theorem MIRed_SModTr_triggerGetTid_bind (prog : String → fbody.{g} «Σ»)
    {T : Type (g+1)}
    (k : EventNat.{g} → Citree.{g} (crisE.{g} «Σ») T) :
    inline_body prog (ITree.bind (SModTr.triggerGetTid («Σ» := «Σ»)) k) =
      ITree.bind (ElimRel.triggerGetTid («Σ» := «Σ»))
        (fun tid : EventNat.{g} => Tau (inline_body prog (k tid))) := by
  unfold SModTr.triggerGetTid ElimRel.triggerGetTid
  rw [MIRed.gettid (prog := prog) (ktr := k)]

@[rocq_alias MIRed_HoareSpawn]
theorem MIRed_HoareSpawn (prog : String → fbody.{g} «Σ»)
    (fspo : Option (fspec_rel.{g} «Σ»)) (sspo : Bool) (fn : String) (varg : Any.t.{g}) :
    inline_body prog
        (SModTr.HoareSpawn (Γ := Γ) (α := α) (β := β) fspo sspo fn varg) =
      HoareSpawnE (Γ := Γ) (α := α) (β := β) fspo sspo fn varg := by
  cases sspo
  · unfold SModTr.HoareSpawn HoareSpawnE
    simp only [Bool.false_eq_true, reduceIte]
    exact MIRed_SModTr_triggerSpawn (prog := prog) fn varg
  · unfold SModTr.HoareSpawn HoareSpawnE
    simp only [reduceIte]
    rw [MIRed_SModTr_chooseAny_bind]
    apply congrArg
    funext arg
    apply congrArg
    rw [MIRed_SModTr_triggerSpawn_bind]
    apply congrArg
    funext tid
    apply congrArg
    rw [MIRed_SModTr_triggerAssume_bind]
    apply congrArg
    funext _
    apply congrArg
    rw [MIRed_SModTr_chooseFSpec_bind]
    apply congrArg
    funext PQ
    apply congrArg
    rw [MIRed_SModTr_triggerGuarantee_bind]
    simp [MIRed.ret, itreeS.bind_bind, itreeS.bind_tau, itreeS.bind_ret_l,
      ElimRel.cRet]

@[rocq_alias MIRed_HoareYield]
theorem MIRed_HoareYield (prog : String → fbody.{g} «Σ»)
    (sspo : Bool) (omsk : Option (emask.{g} «Σ»)) (ntid : Nat)
    (MSK : SModTr.omask_check omsk
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ») EventUnit.{g} (callE.Yield ntid)) = true) :
    inline_body prog
        (SModTr.HoareYield (Γ := Γ) (α := α) (β := β) sspo omsk ntid) =
      HoareYieldE (Γ := Γ) (α := α) (β := β) sspo ntid := by
  cases sspo
  · unfold SModTr.HoareYield HoareYieldE
    simp only [Bool.false_eq_true, reduceIte]
    exact MIRed_SModTr_triggerYield (prog := prog) ntid
  · unfold SModTr.HoareYield HoareYieldE
    simp only [reduceIte]
    rw [MSK]
    rw [MIRed_SModTr_chooseNat_bind]
    apply congrArg
    funext stid
    apply congrArg
    rw [MIRed_SModTr_triggerGuarantee_bind]
    apply congrArg
    funext _
    apply congrArg
    rw [MIRed_SModTr_triggerYield_bind]
    apply congrArg
    funext _
    apply congrArg
    rw [MIRed_SModTr_triggerAssume_bind]
    simp [MIRed.ret, itreeS.bind_bind, itreeS.bind_tau, itreeS.bind_ret_l,
      ElimRel.cRet]

@[rocq_alias MIRed_HoareGetTid]
theorem MIRed_HoareGetTid (prog : String → fbody.{g} «Σ»)
    (sspo : Bool) (omsk : Option (emask.{g} «Σ»))
    (MSK : SModTr.omask_check omsk
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ») EventNat.{g} callE.GetTid) = true) :
    inline_body prog
        (SModTr.HoareGetTid («Σ» := «Σ») sspo omsk) =
      HoareGetTidE (Γ := Γ) (α := α) (β := β) sspo := by
  cases sspo
  · unfold SModTr.HoareGetTid HoareGetTidE
    simp only [Bool.false_eq_true, reduceIte]
    exact MIRed_SModTr_triggerGetTid (prog := prog)
  · unfold SModTr.HoareGetTid HoareGetTidE
    simp only [reduceIte]
    rw [MSK]
    rw [MIRed_SModTr_chooseNat_bind]
    apply congrArg
    funext stid
    apply congrArg
    rw [MIRed_SModTr_triggerGuarantee_bind]
    apply congrArg
    funext _
    apply congrArg
    rw [MIRed_SModTr_triggerGetTid_bind]
    apply congrArg
    funext tid
    apply congrArg
    rw [MIRed_SModTr_triggerAssume_bind]
    simp [MIRed.ret, itreeS.bind_bind, itreeS.bind_tau, itreeS.bind_ret_l,
      ElimRel.cRet]

private theorem MIRed_HoareFun_body (prog : String → fbody.{g} «Σ»)
    (msk : emask.{g} «Σ») (body : fbody.{g} «Σ»)
    (fspo : Option (fspec_rel.{g} «Σ»)) (arg : Any.t.{g})
    (IMG : img_msk msk) :
    inline_body prog (SB.sandbox_body (msk, SModTr.HoareFun fspo body) arg) =
      ITree.bind (elim_spawnee_precond (Γ := Γ) (α := α) (β := β) fspo arg)
        (fun x =>
          ITree.bind (inline_body prog (SB.sandbox msk (body x.2)))
            (fun vret => elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) x.1 vret)) := by
  cases fspo with
  | none =>
      unfold SModTr.HoareFun elim_spawnee_precond elim_spawnee_postcond SB.sandbox_body
      rw [SBRed.tau, MIRed.tau]
      simp [MIRed.bind, MIRed.ret, itreeS.bind_tau, itreeS.bind_ret_l,
        itreeS.bind_ret_r, ElimRel.cRet]
  | some fsp =>
      unfold SModTr.HoareFun elim_spawnee_precond elim_spawnee_postcond SB.sandbox_body
      simp only
      rw [itreeS.bind_bind]
      rw [SBRed.bind, SBRed_SModTr_takeFSpec msk fsp IMG]
      rw [MIRed_SModTr_takeFSpec_bind]
      apply congrArg
      funext PQ
      rw [itreeS.bind_tau]
      apply congrArg
      rw [itreeS.bind_bind]
      rw [SBRed.bind, SBRed_SModTr_takeAny msk IMG]
      rw [MIRed_SModTr_takeAny_bind]
      apply congrArg
      funext varg
      rw [itreeS.bind_tau]
      apply congrArg
      rw [itreeS.bind_bind]
      rw [SBRed.bind, SBRed_SModTr_triggerAssume msk (PQ.Precond varg arg) IMG]
      rw [MIRed_SModTr_triggerAssume_bind]
      apply congrArg
      funext _
      rw [itreeS.bind_tau]
      apply congrArg
      rw [SBRed.bind, MIRed.bind]
      simp [ElimRel.cRet, itreeS.bind_ret_l]
      apply congrArg
      funext vret
      rw [SBRed.bind, SBRed_SModTr_chooseAny msk IMG]
      rw [MIRed_SModTr_chooseAny_bind]
      apply congrArg
      funext ret
      apply congrArg
      rw [SBRed.bind, SBRed_SModTr_triggerGuarantee msk (PQ.Postcond vret ret) IMG]
      rw [MIRed_SModTr_triggerGuarantee_bind]
      simp [SBRed.ret, MIRed.ret, itreeS.bind_bind, itreeS.bind_tau, itreeS.bind_ret_l,
        ElimRel.cRet]

@[rocq_alias MIRed_HoareFun]
theorem MIRed_HoareFun
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ») (msk : emask.{g} «Σ»)
    (bd : fbody.{g} «Σ») (fspo : Option (fspec_rel.{g} «Σ»)) (arg : Any.t.{g})
    (fno : fname)
    (Hfind : PartialMap.get? (SMod.fnsems md) fno = some (some (msk, (fspo, bd))))
    (IMG : img_msk msk) :
    inline_body
      (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md))
      (SB.sandbox_body (msk, SModTr.HoareFun
        fspo (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (bd x))) arg) =
    ITree.bind (elim_spawnee_precond (Γ := Γ) (α := α) (β := β) fspo arg)
      (fun x =>
        ITree.bind
          (inline_body
            (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md))
            (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (bd x.2))))
          (fun vret =>
            elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) x.1 vret)) := by
  exact MIRed_HoareFun_body
    (prog := sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md))
    (msk := msk) (body := fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (bd x))
    (fspo := fspo) (arg := arg) IMG

@[rocq_alias MIRed_HoareFun_cancel]
theorem MIRed_HoareFun_cancel
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ») (msk : emask.{g} «Σ»)
    (bd : fbody.{g} «Σ») (fspo : Option (fspec_rel.{g} «Σ»)) (arg : Any.t.{g})
    (fno : fname)
    (Hfind : PartialMap.get? (SMod.fnsems md) fno = some (some (msk, (fspo, bd))))
    (IMG : img_msk msk) :
    inline_body
      (sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β) sp md))
      (SB.sandbox_body (msk, SModTr.HoareFun
        fspo (fun x => SModTr._trans (Γ := Γ) (α := α) (β := β)
          sp (some msk) (bd x))) arg) =
    ITree.bind (elim_spawnee_precond (Γ := Γ) (α := α) (β := β) fspo arg)
      (fun x =>
        ITree.bind
          (inline_body
            (sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β) sp md))
            (SB.sandbox msk
              (SModTr._trans (Γ := Γ) (α := α) (β := β) sp (some msk) (bd x.2))))
          (fun vret =>
            elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) x.1 vret)) := by
  exact MIRed_HoareFun_body
    (prog := sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β) sp md))
    (msk := msk)
    (body := fun x => SModTr._trans (Γ := Γ) (α := α) (β := β) sp (some msk) (bd x))
    (fspo := fspo) (arg := arg) IMG

private theorem sandboxed_prog_to_mod_lookup
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ») (fn : String)
    (arg : Any.t.{g}) (msk : emask.{g} «Σ»)
    (fspo : Option (fspec_rel.{g} «Σ»)) (bd : fbody.{g} «Σ»)
    (FIND : PartialMap.get? (SMod.fnsems md) (fname.funid fn) =
      some (some (msk, (fspo, bd)))) :
    sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md) fn arg =
      SB.sandbox_body (msk, SModTr.HoareFun fspo
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (bd x))) arg := by
  unfold sandboxed_prog SMod.to_mod Mod.fnsems SMod.fnsems
  rw [lookup_omap_id]
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  change md.fnsems[fname.funid fn]? = some (some (msk, (fspo, bd))) at FIND
  rw [FIND]
  simp [SMod.fnsem_to_mod, SModTr.trans_fnsem, unwrapU, itreeS.bind_ret_l]

private theorem sandboxed_prog_to_mod_cancel_lookup
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ») (fn : String)
    (arg : Any.t.{g}) (msk : emask.{g} «Σ»)
    (fspo : Option (fspec_rel.{g} «Σ»)) (bd : fbody.{g} «Σ»)
    (FIND : PartialMap.get? (SMod.fnsems md) (fname.funid fn) =
      some (some (msk, (fspo, bd)))) :
    sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β) sp md) fn arg =
      SB.sandbox_body (msk, SModTr.HoareFun fspo
        (fun x => SModTr._trans (Γ := Γ) (α := α) (β := β) sp (some msk) (bd x)))
        arg := by
  unfold sandboxed_prog SMod.to_mod_cancel Mod.fnsems SMod.fnsems
  rw [lookup_omap_id]
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  change md.fnsems[fname.funid fn]? = some (some (msk, (fspo, bd))) at FIND
  rw [FIND]
  simp [SMod.fnsem_to_mod_cancel, SModTr.trans_cancel, unwrapU, itreeS.bind_ret_l]

private theorem sandboxed_prog_to_mod_none
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ») (fn : String)
    (arg : Any.t.{g})
    (FIND : PartialMap.get? (SMod.fnsems md) (fname.funid fn) = none) :
    sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md) fn arg =
      impossibleU (E := crisE.{g} «Σ») := by
  unfold sandboxed_prog SMod.to_mod Mod.fnsems SMod.fnsems
  rw [lookup_omap_id]
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  change md.fnsems[fname.funid fn]? = none at FIND
  rw [FIND]
  simp [unwrapU, impossibleU_bind]

private theorem sandboxed_prog_to_mod_cancel_none
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ») (fn : String)
    (arg : Any.t.{g})
    (FIND : PartialMap.get? (SMod.fnsems md) (fname.funid fn) = none) :
    sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β) sp md) fn arg =
      impossibleU (E := crisE.{g} «Σ») := by
  unfold sandboxed_prog SMod.to_mod_cancel Mod.fnsems SMod.fnsems
  rw [lookup_omap_id]
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  change md.fnsems[fname.funid fn]? = none at FIND
  rw [FIND]
  simp [unwrapU, impossibleU_bind]

private theorem sandboxed_prog_to_mod_cancelled_none
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ») (fn : String)
    (arg : Any.t.{g})
    (FIND : PartialMap.get? (SMod.fnsems md) (fname.funid fn) = none) :
    sandboxed_prog
      (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp (SMod.cancel md)) fn arg =
      impossibleU (E := crisE.{g} «Σ») := by
  unfold sandboxed_prog SMod.to_mod SMod.cancel Mod.fnsems SMod.fnsems
  rw [lookup_omap_id]
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  change md.fnsems[fname.funid fn]? = none at FIND
  rw [FIND]
  simp [unwrapU, impossibleU_bind]

private theorem sandboxed_prog_to_mod_cancelled_some_none
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ») (fn : String)
    (arg : Any.t.{g})
    (FIND : PartialMap.get? (SMod.fnsems md) (fname.funid fn) = some none) :
    sandboxed_prog
      (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp (SMod.cancel md)) fn arg =
      impossibleU (E := crisE.{g} «Σ») := by
  unfold sandboxed_prog SMod.to_mod SMod.cancel Mod.fnsems SMod.fnsems
  rw [lookup_omap_id]
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  change md.fnsems[fname.funid fn]? = some none at FIND
  rw [FIND]
  simp [unwrapU, impossibleU_bind]

private theorem sandboxed_prog_to_mod_cancel_some_none
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ») (fn : String)
    (arg : Any.t.{g})
    (FIND : PartialMap.get? (SMod.fnsems md) (fname.funid fn) = some none) :
    sandboxed_prog
      (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β) sp md) fn arg =
      impossibleU (E := crisE.{g} «Σ») := by
  unfold sandboxed_prog SMod.to_mod_cancel Mod.fnsems SMod.fnsems
  rw [lookup_omap_id]
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  change md.fnsems[fname.funid fn]? = some none at FIND
  rw [FIND]
  simp [unwrapU, impossibleU_bind]

private theorem MIRed_HoareCall_body (prog : String → fbody.{g} «Σ»)
    (fn : String) (varg : Any.t.{g}) (msk0 msk1 : emask.{g} «Σ»)
    (fspo0 fspo1 : Option (fspec_rel.{g} «Σ»)) (body1 : fbody.{g} «Σ»)
    (IN : ∀ x : Any.t.{g},
      msk0 _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (callE.Call fn x)) = true)
    (IMG : img_msk msk0) (IMG1 : img_msk msk1)
    (FINDPROG : ∀ arg : Any.t.{g},
      prog fn arg = SB.sandbox_body (msk1, SModTr.HoareFun fspo1 body1) arg) :
    inline_body prog (SB.sandbox msk0 (SModTr.HoareCall fspo0 (some msk0) fn varg)) =
      ITree.bind
        (elim_precond (Γ := Γ) (α := α) (β := β)
          (msk0 _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
            Any.t.{g} (callE.Call fn varg)))
          fspo0 fspo1 varg)
        (fun pre =>
          ITree.bind (inline_body prog (SB.sandbox msk1 (body1 pre.2.2)))
            (fun vret0 =>
              elim_postcond (Γ := Γ) (α := α) (β := β)
                pre.1 pre.2.1 vret0)) := by
  rw [SBRed_HoareCall msk0 fn varg (some msk0) fspo0 IN IMG]
  cases fspo0 with
  | none =>
      cases fspo1 with
      | none =>
          unfold SModTr.HoareCall elim_precond elim_postcond
          simp only [Option.isSome, reduceIte]
          rw [MIRed_SModTr_triggerCall]
          rw [FINDPROG varg]
          rw [MIRed.bind]
          rw [MIRed_HoareFun_body (Γ := Γ) (α := α) (β := β)
            (prog := prog) (msk := msk1) (body := body1)
            (fspo := none) (arg := varg) IMG1]
          simp [MIRed.tau, MIRed.ret, MIRed.bind, itreeS.bind_tau, itreeS.bind_ret_l,
            itreeS.bind_bind, elim_spawnee_precond, elim_spawnee_postcond,
            ElimRel.cRet]
      | some fsp1 =>
          unfold SModTr.HoareCall elim_precond elim_postcond
          simp only [Option.isSome, reduceIte]
          rw [MIRed_SModTr_triggerCall]
          rw [FINDPROG varg]
          rw [MIRed.bind]
          rw [MIRed_HoareFun_body (Γ := Γ) (α := α) (β := β)
            (prog := prog) (msk := msk1) (body := body1)
            (fspo := some fsp1) (arg := varg) IMG1]
          simp [MIRed.tau, MIRed.ret, MIRed.bind, itreeS.bind_tau, itreeS.bind_ret_l,
            itreeS.bind_bind, elim_spawnee_precond, elim_spawnee_postcond,
            MIRed_SModTr_takeAny_bind, MIRed_SModTr_triggerAssume_bind,
            ElimRel.cRet]
  | some fsp0 =>
      cases fspo1 with
      | none =>
          unfold SModTr.HoareCall elim_precond elim_postcond
          simp only [Option.isSome, reduceIte]
          simp only [SModTr.omask_check]
          rw [itreeS.bind_bind]
          rw [MIRed_SModTr_chooseFSpec_bind]
          rw [itreeS.bind_bind]
          apply congrArg
          funext PQ
          rw [itreeS.bind_tau]
          apply congrArg
          rw [itreeS.bind_bind]
          rw [MIRed_SModTr_chooseAny_bind]
          apply congrArg
          funext arg
          rw [itreeS.bind_tau]
          apply congrArg
          rw [itreeS.bind_bind]
          rw [MIRed_SModTr_triggerGuarantee_bind]
          apply congrArg
          funext _
          rw [itreeS.bind_tau]
          apply congrArg
          rw [MIRed_SModTr_triggerCall_bind]
          rw [FINDPROG arg]
          rw [MIRed.bind]
          rw [MIRed_HoareFun_body (Γ := Γ) (α := α) (β := β)
            (prog := prog) (msk := msk1) (body := body1)
            (fspo := none) (arg := arg) IMG1]
          simp [elim_spawnee_precond, elim_spawnee_postcond, ElimRel.cRet,
            itreeS.bind_tau, itreeS.bind_ret_l, itreeS.bind_ret_r]
          apply congrArg (fun t => Tau t)
          apply congrArg (fun t => Tau t)
          apply congrArg (fun t => Tau t)
          refine congrArg
            (fun k => ITree.bind (inline_body prog (SB.sandbox msk1 (body1 arg))) k) ?_
          funext vret0
          rw [MIRed.tau]
          rw [MIRed_SModTr_takeAny_bind]
          refine congrArg
            (fun t : Citree.{g} (crisE.{g} «Σ») Any.t.{g} => Tau t) ?_
          refine congrArg
            (fun t : Citree.{g} (crisE.{g} «Σ») Any.t.{g} => Tau t) ?_
          refine congrArg (fun k => ITree.bind (ElimRel.takeAny («Σ» := «Σ»)) k) ?_
          funext vret
          refine congrArg
            (fun t : Citree.{g} (crisE.{g} «Σ») Any.t.{g} => Tau t) ?_
          rw [MIRed_SModTr_triggerAssume_bind]
          simp [MIRed.ret]
      | some fsp1 =>
          unfold SModTr.HoareCall elim_precond elim_postcond
          simp only [Option.isSome, reduceIte]
          simp only [SModTr.omask_check]
          rw [itreeS.bind_bind]
          rw [MIRed_SModTr_chooseFSpec_bind]
          rw [itreeS.bind_bind]
          apply congrArg
          funext PQ
          rw [itreeS.bind_tau]
          apply congrArg
          rw [itreeS.bind_bind]
          rw [MIRed_SModTr_chooseAny_bind]
          apply congrArg
          funext arg
          rw [itreeS.bind_tau]
          apply congrArg
          rw [itreeS.bind_bind]
          rw [MIRed_SModTr_triggerGuarantee_bind]
          apply congrArg
          funext _
          rw [itreeS.bind_tau]
          apply congrArg
          rw [MIRed_SModTr_triggerCall_bind]
          rw [FINDPROG arg]
          rw [MIRed.bind]
          rw [MIRed_HoareFun_body (Γ := Γ) (α := α) (β := β)
            (prog := prog) (msk := msk1) (body := body1)
            (fspo := some fsp1) (arg := arg) IMG1]
          simp [MIRed.tau, MIRed.ret, MIRed.bind, itreeS.bind_tau, itreeS.bind_ret_l,
            itreeS.bind_bind, elim_spawnee_precond, elim_spawnee_postcond,
            ElimRel.cRet]
          apply congrArg (fun t => Tau t)
          refine congrArg (fun k => ITree.bind (ElimRel.takeFSpec («Σ» := «Σ») fsp1) k) ?_
          funext PQ'
          apply congrArg (fun t => Tau t)
          refine congrArg (fun k => ITree.bind (ElimRel.takeAny («Σ» := «Σ»)) k) ?_
          funext varg'
          apply congrArg (fun t => Tau t)
          refine congrArg
            (fun k => ITree.bind
              (ElimRel.triggerAssume («Σ» := «Σ») (PQ'.Precond varg' arg)) k) ?_
          funext _
          apply congrArg (fun t => Tau t)
          refine congrArg
            (fun k => ITree.bind (inline_body prog (SB.sandbox msk1 (body1 varg'))) k) ?_
          funext vret0
          refine congrArg (fun k => ITree.bind (ElimRel.chooseAny («Σ» := «Σ»)) k) ?_
          funext ret
          apply congrArg (fun t => Tau t)
          refine congrArg
            (fun k => ITree.bind
              (ElimRel.triggerGuarantee («Σ» := «Σ») (PQ'.Postcond vret0 ret)) k) ?_
          funext _
          apply congrArg (fun t => Tau t)
          apply congrArg (fun t => Tau t)
          apply congrArg (fun t => Tau t)
          rw [MIRed_SModTr_takeAny_triggerAssume_ret (prog := prog)
            (Q := PQ.Postcond) (ret := ret)]

@[rocq_alias MIRed_HoareCall]
theorem MIRed_HoareCall
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ»)
    (fn : String) (varg : Any.t.{g}) (msk0 msk1 : emask.{g} «Σ»)
    (fspo0 fspo1 : Option (fspec_rel.{g} «Σ»)) (bd1 : fbody.{g} «Σ»)
    (WF : SMod.cancellable md)
    (IN : ∀ x : Any.t.{g},
      msk0 _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (callE.Call fn x)) = true)
    (IMG : img_msk msk0)
    (_SP : PartialMap.get? sp.1 (fname.funid fn) = fspo0)
    (FIND : PartialMap.get? (SMod.fnsems md) (fname.funid fn) =
      some (some (msk1, (fspo1, bd1)))) :
    inline_body
      (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md))
      (SB.sandbox msk0 (SModTr.HoareCall fspo0 (some msk0) fn varg)) =
    ITree.bind
      (elim_precond (Γ := Γ) (α := α) (β := β)
        (msk0 _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn varg)))
        fspo0 fspo1 varg)
      (fun pre =>
        ITree.bind
          (inline_body
            (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md))
            (SB.sandbox msk1 (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
              (bd1 pre.2.2))))
          (fun vret0 =>
            elim_postcond (Γ := Γ) (α := α) (β := β)
              pre.1 pre.2.1 vret0)) := by
  have IMG1 : img_msk msk1 := by
    unfold SMod.cancellable at WF
    have h := WF (fname.funid fn) (some (msk1, (fspo1, bd1))) FIND
    exact h.1
  exact MIRed_HoareCall_body
    (prog := sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md))
    (fn := fn) (varg := varg) (msk0 := msk0) (msk1 := msk1)
    (fspo0 := fspo0) (fspo1 := fspo1)
    (body1 := fun arg => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (bd1 arg))
    (IN := IN) (IMG := IMG) (IMG1 := IMG1)
    (FINDPROG := fun arg =>
      sandboxed_prog_to_mod_lookup (Γ := Γ) (α := α) (β := β)
        (md := md) (sp := sp) (fn := fn) (arg := arg) (msk := msk1)
        (fspo := fspo1) (bd := bd1) FIND)

@[rocq_alias MIRed_HoareCall_cancel]
theorem MIRed_HoareCall_cancel
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ»)
    (fn : String) (varg : Any.t.{g}) (msk0 msk1 : emask.{g} «Σ»)
    (fspo0 fspo1 : Option (fspec_rel.{g} «Σ»)) (bd1 : fbody.{g} «Σ»)
    (WF : SMod.cancellable md)
    (IN : ∀ x : Any.t.{g},
      msk0 _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (callE.Call fn x)) = true)
    (IMG : img_msk msk0)
    (_SP : PartialMap.get? sp.1 (fname.funid fn) = fspo0)
    (FIND : PartialMap.get? (SMod.fnsems md) (fname.funid fn) =
      some (some (msk1, (fspo1, bd1)))) :
    inline_body
      (sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β) sp md))
      (SB.sandbox msk0 (SModTr.HoareCall fspo0 (some msk0) fn varg)) =
    ITree.bind
      (elim_precond (Γ := Γ) (α := α) (β := β)
        (msk0 _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn varg)))
        fspo0 fspo1 varg)
      (fun pre =>
        ITree.bind
          (inline_body
            (sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β) sp md))
            (SB.sandbox msk1
              (SModTr._trans (Γ := Γ) (α := α) (β := β)
                sp (some msk1) (bd1 pre.2.2))))
          (fun vret0 =>
            elim_postcond (Γ := Γ) (α := α) (β := β)
              pre.1 pre.2.1 vret0)) := by
  have IMG1 : img_msk msk1 := by
    unfold SMod.cancellable at WF
    have h := WF (fname.funid fn) (some (msk1, (fspo1, bd1))) FIND
    exact h.1
  exact MIRed_HoareCall_body
    (prog := sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β) sp md))
    (fn := fn) (varg := varg) (msk0 := msk0) (msk1 := msk1)
    (fspo0 := fspo0) (fspo1 := fspo1)
    (body1 := fun arg =>
      SModTr._trans (Γ := Γ) (α := α) (β := β) sp (some msk1) (bd1 arg))
    (IN := IN) (IMG := IMG) (IMG1 := IMG1)
    (FINDPROG := fun arg =>
      sandboxed_prog_to_mod_cancel_lookup (Γ := Γ) (α := α) (β := β)
        (md := md) (sp := sp) (fn := fn) (arg := arg) (msk := msk1)
        (fspo := fspo1) (bd := bd1) FIND)

@[rocq_alias if_simpl]
theorem if_simpl {X : Type _} (b : Bool) (x : X) : (if b then x else x) = x := by
  cases b <;> rfl

private theorem elimRel_ag_tau_step
    (sp : specmap.{g} «Σ»)
    (rr : elimRelT.{g} «Σ») {T : Type (g+1)} {X : Type (g+1)}
    (ev : agE.{g} «Σ» X)
    (ktrS ktrT : X → Citree.{g} (crisE.{g} «Σ») T)
    (REL : ∀ x, rr T (cUnit «Σ») (ktrS x) (ktrT x)) :
    paco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) rr T (cUnit «Σ»)
      (ITree.bind (ElimRel.triggerAg («Σ» := «Σ») ev)
        (fun x : X => Tau (ktrS x)))
      (ITree.bind (ElimRel.triggerAg («Σ» := «Σ») ev)
        (fun x : X => Tau (ktrT x))) := by
  pstep
  apply elim_rel_def.elim_rel_ag (sp := sp) (ev := ev)
    (ktrS := fun x => Tau (ktrS x))
    (ktrT := fun x => Tau (ktrT x))
  intro x
  exact Or.inl (by
    pstep
    exact elim_rel_def.elim_rel_tau (sp := sp)
      (self := upaco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) rr)
      (ktrS x) (ktrT x) (Or.inr (REL x)))

private theorem elimRel_pg_tau_step
    (sp : specmap.{g} «Σ»)
    (rr : elimRelT.{g} «Σ») {T : Type (g+1)} {X : Type (g+1)}
    (ev : pgE.{g} X)
    (ktrS ktrT : X → Citree.{g} (crisE.{g} «Σ») T)
    (REL : ∀ x, rr T (cUnit «Σ») (ktrS x) (ktrT x)) :
    paco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) rr T (cUnit «Σ»)
      (ITree.bind (ElimRel.triggerPg («Σ» := «Σ») ev)
        (fun x : X => Tau (ktrS x)))
      (ITree.bind (ElimRel.triggerPg («Σ» := «Σ») ev)
        (fun x : X => Tau (ktrT x))) := by
  pstep
  apply elim_rel_def.elim_rel_pg (sp := sp) (ev := ev)
    (ktrS := fun x => Tau (ktrS x))
    (ktrT := fun x => Tau (ktrT x))
  intro x
  exact Or.inl (by
    pstep
    exact elim_rel_def.elim_rel_tau (sp := sp)
      (self := upaco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) rr)
      (ktrS x) (ktrT x) (Or.inr (REL x)))

private theorem elimRel_core_tau_step
    (sp : specmap.{g} «Σ»)
    (rr : elimRelT.{g} «Σ») {T : Type (g+1)} {X : Type (g+1)}
    (ev : coreE.{g} X)
    (ktrS ktrT : X → Citree.{g} (crisE.{g} «Σ») T)
    (REL : ∀ x, rr T (cUnit «Σ») (ktrS x) (ktrT x)) :
    paco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) rr T (cUnit «Σ»)
      (ITree.bind (ElimRel.triggerCore («Σ» := «Σ») ev)
        (fun x : X => Tau (ktrS x)))
      (ITree.bind (ElimRel.triggerCore («Σ» := «Σ») ev)
        (fun x : X => Tau (ktrT x))) := by
  pstep
  apply elim_rel_def.elim_rel_core (sp := sp) (ev := ev)
    (ktrS := fun x => Tau (ktrS x))
    (ktrT := fun x => Tau (ktrT x))
  intro x
  exact Or.inl (by
    pstep
    exact elim_rel_def.elim_rel_tau (sp := sp)
      (self := upaco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) rr)
      (ktrS x) (ktrT x) (Or.inr (REL x)))

private theorem elimRel_core_tau_step_inline
    (sp : specmap.{g} «Σ»)
    (rr : elimRelT.{g} «Σ») {T : Type (g+1)} {X : Type (g+1)}
    (progS progT : String → fbody.{g} «Σ») (ev : coreE.{g} X)
    (ktrS ktrT : X → Citree.{g} (crisE.{g} «Σ») T)
    (REL : ∀ x, rr T (cUnit «Σ»)
      (inline_body progS (ktrS x)) (inline_body progT (ktrT x))) :
    paco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) rr T (cUnit «Σ»)
      (inline_body progS
        (ITree.bind (ElimRel.triggerCore («Σ» := «Σ») ev) ktrS))
      (inline_body progT
        (ITree.bind (ElimRel.triggerCore («Σ» := «Σ») ev) ktrT)) := by
  rw [MIRed.core (prog := progS) (ev := ev) (ktr := ktrS)]
  rw [MIRed.core (prog := progT) (ev := ev) (ktr := ktrT)]
  exact elimRel_core_tau_step (Γ := Γ) (α := α) (β := β) sp rr ev
    (fun x => inline_body progS (ktrS x))
    (fun x => inline_body progT (ktrT x))
    REL

private theorem elimRel_core_tau_step_inline_lift
    (sp : specmap.{g} «Σ»)
    (rr : elimRelT.{g} «Σ») {T : Type (g+1)} {X : Type (g+1)}
    (progS progT : String → fbody.{g} «Σ») (ev : coreE.{g} X)
    (ktrS ktrT : X → Citree.{g} (crisE.{g} «Σ») T)
    (REL : ∀ x, rr T (cUnit «Σ»)
      (inline_body progS (ktrS x)) (inline_body progT (ktrT x))) :
    paco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) rr T (cUnit «Σ»)
      (inline_body progS (ITree.bind (ElimRel.triggerCore («Σ» := «Σ») ev) ktrS))
      (inline_body progT (ITree.bind (ElimRel.triggerCore («Σ» := «Σ») ev) ktrT)) := by
  exact elimRel_core_tau_step_inline (Γ := Γ) (α := α) (β := β) sp rr
    progS progT ev ktrS ktrT REL

private theorem elimRel_core_sandbox_step
    (sp : specmap.{g} «Σ»)
    (rr : elimRelT.{g} «Σ») {T : Type (g+1)} {X : Type (g+1)}
    (progS progT : String → fbody.{g} «Σ») (msk : emask.{g} «Σ»)
    (ev : coreE.{g} X)
    (ktrS ktrT : X → Citree.{g} (crisE.{g} «Σ») T)
    (HM : msk X (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X ev) = true)
    (REL : ∀ x, rr T (cUnit «Σ»)
      (inline_body progS (ktrS x)) (inline_body progT (ktrT x))) :
    gpaco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp)
      (Paco.cpn4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp))
      Bot4 rr T (cUnit «Σ»)
      (inline_body progS
        (ITree.bind
          (SB.sandbox msk (ElimRel.triggerCore («Σ» := «Σ») ev))
          ktrS))
      (inline_body progT
        (ITree.bind
          (SB.sandbox msk (ElimRel.triggerCore («Σ» := «Σ») ev))
          ktrT)) := by
  refine Paco.gpaco4_final
    (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp)
    (Paco.cpn4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp))
    (elim_rel_def_mon (Γ := Γ) (α := α) (β := β) sp)
    Bot4 rr T (cUnit «Σ») _ _ (Or.inr ?_)
  rw [elimRel_sandbox_trigger_id msk ev HM]
  exact elimRel_core_tau_step_inline_lift (Γ := Γ) (α := α) (β := β)
    (T := T) (X := X) sp rr progS progT ev ktrS ktrT REL

private theorem elimRel_paco_to_gpaco
    (sp : specmap.{g} «Σ»)
    (rr : elimRelT.{g} «Σ») {T : Type (g+1)}
    (rdiff : GRAUR «Σ»)
    (itrS itrT : Citree.{g} (crisE.{g} «Σ») T) :
    paco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) rr T rdiff itrS itrT →
      gpaco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp)
        (Paco.cpn4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp))
        Bot4 rr T rdiff itrS itrT := by
  intro H
  exact Paco.gpaco4_final
    (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp)
    (Paco.cpn4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp))
    (elim_rel_def_mon (Γ := Γ) (α := α) (β := β) sp)
    Bot4 rr T rdiff itrS itrT (Or.inr H)

private theorem elimRel_precond_step
    (sp : specmap.{g} «Σ»)
    (rr : elimRelT.{g} «Σ») {T : Type (g+1)}
    (fspo fspo' : Option (fspec_rel.{g} «Σ»)) (varg : Any.t.{g})
    (itrS : Citree.{g} (crisE.{g} «Σ») T)
    (ktrT : (elimPrecondResult.{g} «Σ») →
      Citree.{g} (crisE.{g} «Σ») T)
    (REL :
      ∀ P Q, fspec_flat fspo P Q →
        ∃ P' Q', fspec_flat fspo' P' Q' ∧
          (∀ arg, P varg arg ⊢ |==> P' varg arg) ∧
          upaco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) rr
            T (cUnit «Σ») itrS
            (ktrT
              (if fspo.isSome then some Q else none,
               if fspo'.isSome then some Q' else none,
               varg))) :
    paco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) rr T (cUnit «Σ»)
      (Tau (Tau (Tau itrS)))
      (ITree.bind
        (ElimRel.elim_precond (Γ := Γ) (α := α) (β := β) true fspo fspo' varg)
        ktrT) := by
  pstep
  exact elim_rel_def.elim_rel_precond (sp := sp)
    (self := upaco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) rr)
    fspo fspo' varg itrS
    (ITree.bind
      (ElimRel.elim_precond (Γ := Γ) (α := α) (β := β) true fspo fspo' varg)
      ktrT)
    ktrT REL rfl

set_option maxHeartbeats 8000000 in
@[rocq_alias elim_rel_cancel]
theorem elim_rel_cancel
    (md : SMod.t.{g} «Σ») (T : Type (g+1)) (msk : emask.{g} «Σ»)
    (itr : Citree.{g} (crisE.{g} «Σ») T)
    (WF : SMod.cancellable md)
    (IMG : img_msk msk)
    (CALL : call_msk msk) :
    elim_rel (Γ := Γ) (α := α) (β := β) (SMod.sp_from md) T (cUnit «Σ»)
      (inline_body
        (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g} «Σ») (SMod.cancel md)))
        (SB.sandbox msk
          (SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g} «Σ») itr)))
      (inline_body
        (sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
          (SMod.sp_from md) md))
        (SB.sandbox msk
          (SModTr._trans (Γ := Γ) (α := α) (β := β)
            (SMod.sp_from md) (some msk) itr))) := by
  unfold elim_rel
  let rel : elimRelT.{g} «Σ» := fun T' rdiff src tgt =>
    ∃ (msk' : emask.{g} «Σ») (itr' : Citree.{g} (crisE.{g} «Σ») T'),
      rdiff = cUnit «Σ» ∧
      src =
        inline_body
          (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g} «Σ») (SMod.cancel md)))
          (SB.sandbox msk'
            (SModTr.trans (Γ := Γ) (α := α) (β := β)
              (∅ : specmap.{g} «Σ») itr')) ∧
      tgt =
        inline_body
          (sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
            (SMod.sp_from md) md))
          (SB.sandbox msk'
            (SModTr._trans (Γ := Γ) (α := α) (β := β)
              (SMod.sp_from md) (some msk') itr')) ∧
      img_msk msk' ∧ call_msk msk'
  apply Paco.gpaco4_init
    (clo := Paco.cpn4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ (SMod.sp_from md)))
  · exact elim_rel_def_mon (sp := SMod.sp_from md)
  · exact Paco.cpn4_wcompat _ (elim_rel_def_mon (sp := SMod.sp_from md))
  apply Paco.gpaco4_cofix
    (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md)) (l := rel)
  intro rr _ CIH
  · intro T' rdiff src tgt Hrel
    rcases Hrel with ⟨msk', itr', rfl, rfl, rfl, IMG', CALL'⟩
    rcases case_itrH itr' with ⟨v, hv⟩ | H
    · rw [hv, SRed.ret, SRed._ret, SBRed.ret, MIRed.ret, MIRed.ret]
      apply Paco.gpaco4_final (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
      right
      pstep
      exact elim_rel_def.elim_rel_ret (sp := SMod.sp_from md)
        (self := upaco4 (elim_rel_def (SMod.sp_from md)) rr) v
    · rcases H with ⟨itr1, hitr⟩ | H
      · rw [hitr, SRed.tau, SRed._tau, SBRed.tau, SBRed.tau, MIRed.tau, MIRed.tau]
        apply Paco.gpaco4_final (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
        right
        pstep
        exact elim_rel_def.elim_rel_tau (sp := SMod.sp_from md)
          (self := upaco4 (elim_rel_def (SMod.sp_from md)) rr) _ _
          (Or.inl (by
            pstep
            exact elim_rel_def.elim_rel_tau (sp := SMod.sp_from md)
              (self := upaco4 (elim_rel_def (SMod.sp_from md)) rr) _ _
              (Or.inr (CIH _ _ _ _
                ⟨msk', itr1, rfl, rfl, rfl, IMG', CALL'⟩))))
      · rcases H with ⟨P, itr1, hitr⟩ | H
        · rw [hitr, SRed.bind, SRed._bind, SRed.ag, SRed._ag, SBRed.bind, SBRed.bind]
          rw [elimRel_sandbox_trigger_id msk' (agE.Assume P)
            (IMG'.2.2.1 P)]
          rw [MIRed.ag
            (prog := sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
              (∅ : specmap.{g} «Σ») (SMod.cancel md)))
            (ev := agE.Assume P)
            (ktr := fun _ : EventUnit.{g} =>
              SB.sandbox msk'
                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g} «Σ») itr1))]
          rw [MIRed.ag
            (prog := sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
              (SMod.sp_from md) md))
            (ev := agE.Assume P)
            (ktr := fun _ : EventUnit.{g} =>
              SB.sandbox msk'
                (SModTr._trans (Γ := Γ) (α := α) (β := β)
                  (SMod.sp_from md) (some msk') itr1))]
          apply Paco.gpaco4_final (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
          right
          exact elimRel_ag_tau_step (Γ := Γ) (α := α) (β := β)
            (SMod.sp_from md) rr (agE.Assume P)
            (fun _ : EventUnit.{g} => inline_body
              (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g} «Σ») (SMod.cancel md)))
              (SB.sandbox msk'
                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g} «Σ») itr1)))
            (fun _ : EventUnit.{g} => inline_body
              (sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                (SMod.sp_from md) md))
              (SB.sandbox msk'
                (SModTr._trans (Γ := Γ) (α := α) (β := β)
                  (SMod.sp_from md) (some msk') itr1)))
            (fun _ => CIH _ _ _ _ ⟨msk', itr1, rfl, rfl, rfl, IMG', CALL'⟩)
        · rcases H with ⟨r, ktrH', hitr⟩ | H
          · rw [hitr, SRed.bind, SRed._bind, SRed.ag, SRed._ag, SBRed.bind, SBRed.bind]
            rw [elimRel_sandbox_trigger_id msk' (agE.AssumeRes r) (IMG'.2.2.2.1 r)]
            rw [MIRed.ag
              (prog := sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g} «Σ») (SMod.cancel md)))
              (ev := agE.AssumeRes r)
              (ktr := fun x : EventUnit.{g} =>
                SB.sandbox msk'
                  (SModTr.trans (Γ := Γ) (α := α) (β := β)
                    (∅ : specmap.{g} «Σ») (ktrH' x)))]
            rw [MIRed.ag
              (prog := sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                (SMod.sp_from md) md))
              (ev := agE.AssumeRes r)
              (ktr := fun x : EventUnit.{g} =>
                SB.sandbox msk'
                  (SModTr._trans (Γ := Γ) (α := α) (β := β)
                    (SMod.sp_from md) (some msk') (ktrH' x)))]
            apply Paco.gpaco4_final (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
            right
            exact elimRel_ag_tau_step (Γ := Γ) (α := α) (β := β)
              (SMod.sp_from md) rr (agE.AssumeRes r)
              (fun x : EventUnit.{g} => inline_body
                (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                (SB.sandbox msk'
                  (SModTr.trans (Γ := Γ) (α := α) (β := β)
                    (∅ : specmap.{g} «Σ») (ktrH' x))))
              (fun x : EventUnit.{g} => inline_body
                (sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                  (SMod.sp_from md) md))
                (SB.sandbox msk'
                  (SModTr._trans (Γ := Γ) (α := α) (β := β)
                    (SMod.sp_from md) (some msk') (ktrH' x))))
              (fun x => CIH _ _ _ _
                ⟨msk', ktrH' x, rfl, rfl, rfl, IMG', CALL'⟩)
          · rcases H with ⟨P, itr1, hitr⟩ | H
            · rw [hitr, SRed.bind, SRed._bind, SRed.ag, SRed._ag, SBRed.bind, SBRed.bind]
              rw [elimRel_sandbox_trigger_id msk' (agE.Guarantee P) (IMG'.2.2.2.2 P)]
              rw [MIRed.ag
                (prog := sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                (ev := agE.Guarantee P)
                (ktr := fun _ : EventUnit.{g} =>
                  SB.sandbox msk'
                    (SModTr.trans (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap.{g} «Σ») itr1))]
              rw [MIRed.ag
                (prog := sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                  (SMod.sp_from md) md))
                (ev := agE.Guarantee P)
                (ktr := fun _ : EventUnit.{g} =>
                  SB.sandbox msk'
                    (SModTr._trans (Γ := Γ) (α := α) (β := β)
                      (SMod.sp_from md) (some msk') itr1))]
              apply Paco.gpaco4_final (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
              right
              exact elimRel_ag_tau_step (Γ := Γ) (α := α) (β := β)
                (SMod.sp_from md) rr (agE.Guarantee P)
                (fun _ : EventUnit.{g} => inline_body
                  (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                    (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                  (SB.sandbox msk'
                    (SModTr.trans (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap.{g} «Σ») itr1)))
                (fun _ : EventUnit.{g} => inline_body
                  (sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                    (SMod.sp_from md) md))
                  (SB.sandbox msk'
                    (SModTr._trans (Γ := Γ) (α := α) (β := β)
                      (SMod.sp_from md) (some msk') itr1)))
                (fun _ => CIH _ _ _ _ ⟨msk', itr1, rfl, rfl, rfl, IMG', CALL'⟩)
            · rcases H with ⟨V, c, ktrH', hitr⟩ | H
              · cases c with
                | Call fn args =>
                    rw [hitr, SRed.bind, SRed._bind, SBRed.bind]
                    rw [SRed.call, SRed._call]
                    rw [SBRed.tau, MIRed.bind, MIRed.tau]
                    simp [itreeS.bind_tau, SBRed.tau, MIRed.bind, MIRed.tau]
                    rw [itreeS.bind_tau, itreeS.bind_tau]
                    apply Paco.gpaco4_step (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
                    apply elim_rel_def.elim_rel_tau (sp := SMod.sp_from md)
                    apply Paco.gpaco4_step (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
                    apply elim_rel_def.elim_rel_tau (sp := SMod.sp_from md)
                    by_cases M : msk' (Any.t.{g})
                      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (Any.t.{g}) (callE.Call fn args)) = true
                    · have IN : ∀ x : Any.t.{g},
                          msk' (Any.t.{g})
                            (subevent (E := callE.{g})
                              (F := crisE.{g} «Σ»)
                              (Any.t.{g}) (callE.Call fn x)) = true := by
                        intro x
                        exact ((CALL' fn x args).1).trans M
                      cases FIND : PartialMap.get? (SMod.fnsems md) (fname.funid fn) with
                      | none =>
                          rw [SBRed.bind]
                          rw [MIRed.bind]
                          rw [SBRed_HoareCall msk' fn args none
                            (PartialMap.get? (∅ : specmap.{g} «Σ»).1
                              (fname.funid fn)) IN IMG']
                          rw [show PartialMap.get? (∅ : specmap.{g} «Σ»).1
                              (fname.funid fn) = none by
                            exact Iris.Std.lookup_empty]
                          rw [show PartialMap.get? (SMod.sp_from md).1
                              (fname.funid fn) = none by
                            exact lookup_sp_from md fn none FIND]
                          rw [SBRed_HoareCall msk' fn args (some msk') none IN IMG']
                          unfold SModTr.HoareCall
                          simp only
                          rw [MIRed_SModTr_triggerCall]
                          rw [MIRed_SModTr_triggerCall]
                          rw [sandboxed_prog_to_mod_cancelled_none md
                            (∅ : specmap.{g} «Σ») fn args FIND]
                          rw [sandboxed_prog_to_mod_cancel_none md
                            (SMod.sp_from md) fn args FIND]
                          rw [impossibleU_bind]
                          rw [elimRel_inline_impossibleU]
                          rw [elimRel_inline_impossibleU]
                          rw [itreeS.bind_tau]
                          rw [itreeS.bind_tau]
                          apply Paco.gpaco4_final (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
                          right
                          pstep
                          rw [impossibleU_bind]
                          unfold impossibleU
                          change elim_rel_def (SMod.sp_from md)
                            (upaco4 (elim_rel_def (SMod.sp_from md)) rr)
                            T' (cUnit «Σ»)
                            (Tau (ITree.bind (ElimRel.takeFalse («Σ» := «Σ»))
                              (fun x : EventProp.{g} False =>
                                False.elim x.down.down))) _
                          exact elim_rel_def.elim_tau_take_false (sp := SMod.sp_from md)
                            (self := upaco4 (elim_rel_def (SMod.sp_from md)) rr)
                            (fun x : EventProp.{g} False => False.elim x.down.down) _
                      | some opt =>
                          cases opt with
                          | none =>
                              rw [SBRed.bind]
                              rw [MIRed.bind]
                              rw [SBRed_HoareCall msk' fn args none
                                (PartialMap.get? (∅ : specmap.{g} «Σ»).1
                                  (fname.funid fn)) IN IMG']
                              rw [show PartialMap.get? (∅ : specmap.{g} «Σ»).1
                                  (fname.funid fn) = none by
                                exact Iris.Std.lookup_empty]
                              rw [show PartialMap.get? (SMod.sp_from md).1
                                  (fname.funid fn) = none by
                                exact lookup_sp_from md fn
                                  (some (none : Option (fnsem_type.{g} «Σ»))) FIND]
                              rw [SBRed_HoareCall msk' fn args (some msk') none IN IMG']
                              unfold SModTr.HoareCall
                              simp only
                              rw [MIRed_SModTr_triggerCall]
                              rw [MIRed_SModTr_triggerCall]
                              rw [sandboxed_prog_to_mod_cancelled_some_none md
                                (∅ : specmap.{g} «Σ») fn args FIND]
                              rw [sandboxed_prog_to_mod_cancel_some_none md
                                (SMod.sp_from md) fn args FIND]
                              rw [impossibleU_bind]
                              rw [elimRel_inline_impossibleU]
                              rw [elimRel_inline_impossibleU]
                              rw [itreeS.bind_tau]
                              rw [itreeS.bind_tau]
                              rw [impossibleU_bind]
                              apply Paco.gpaco4_final (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
                              right
                              pstep
                              unfold impossibleU
                              change elim_rel_def (SMod.sp_from md)
                                (upaco4 (elim_rel_def (SMod.sp_from md)) rr)
                                T' (cUnit «Σ»)
                                (Tau (ITree.bind (ElimRel.takeFalse («Σ» := «Σ»))
                                  (fun x : EventProp.{g} False =>
                                    False.elim x.down.down))) _
                              exact elim_rel_def.elim_tau_take_false (sp := SMod.sp_from md)
                                (self := upaco4 (elim_rel_def (SMod.sp_from md)) rr)
                                (fun x : EventProp.{g} False => False.elim x.down.down) _
                          | some sem =>
                              rcases sem with ⟨msk1, fspo1, bd1⟩
                              have IMG1 : img_msk msk1 := by
                                unfold SMod.cancellable at WF
                                exact (WF (fname.funid fn)
                                  (some (msk1, (fspo1, bd1))) FIND).1
                              have CALL1 : call_msk msk1 := by
                                unfold SMod.cancellable at WF
                                exact (WF (fname.funid fn)
                                  (some (msk1, (fspo1, bd1))) FIND).2
                              have FINDcancel : PartialMap.get?
                                  (SMod.fnsems (SMod.cancel md)) (fname.funid fn) =
                                  some (some (msk1, (none, bd1))) := by
                                unfold SMod.cancel SMod.fnsems
                                simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
                                rw [show (SMod.fnsems md)[fname.funid fn]? =
                                    some (some (msk1, (fspo1, bd1))) by
                                  simpa [PartialMap.get?] using FIND]
                                rfl
                              have SP : PartialMap.get? (SMod.sp_from md).1
                                  (fname.funid fn) = fspo1 := by
                                exact lookup_sp_from md fn
                                  (some (some (msk1, (fspo1, bd1)))) FIND
                              rw [SBRed.bind]
                              rw [MIRed.bind]
                              rw [SBRed_HoareCall msk' fn args none
                                (PartialMap.get? (∅ : specmap.{g} «Σ»).1
                                  (fname.funid fn)) IN IMG']
                              rw [show PartialMap.get? (∅ : specmap.{g} «Σ»).1
                                  (fname.funid fn) = none by
                                exact Iris.Std.lookup_empty]
                              change gpaco4 (elim_rel_def (SMod.sp_from md))
                                (Paco.cpn4 (elim_rel_def (SMod.sp_from md))) rr rr
                                T' (cUnit «Σ»)
                                (ITree.bind
                                  (inline_body
                                    (sandboxed_prog
                                      (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                                        (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                                    (SModTr.triggerCall («Σ» := «Σ») fn args))
                                  _)
                                _
                              rw [MIRed_SModTr_triggerCall]
                              rw [sandboxed_prog_to_mod_lookup (SMod.cancel md)
                                (∅ : specmap.{g} «Σ») fn args msk1 none bd1
                                FINDcancel]
                              rw [MIRed.bind]
                              rw [MIRed_HoareFun (SMod.cancel md)
                                (∅ : specmap.{g} «Σ») msk1 bd1 none args
                                (fname.funid fn) FINDcancel IMG1]
                              rw [SP]
                              rw [MIRed_HoareCall_cancel md (SMod.sp_from md) fn args
                                msk' msk1 fspo1 fspo1 bd1 WF IN IMG' SP FIND]
                              rw [M]
                              simp only [elim_spawnee_precond, elim_spawnee_postcond]
                              rw [itreeS.bind_bind, itreeS.bind_bind]
                              rw [itreeS.bind_tau, itreeS.bind_tau, itreeS.bind_tau,
                                itreeS.bind_tau]
                              unfold ElimRel.cRet
                              rw [itreeS.bind_ret_l]
                              rw [itreeS.bind_tau]
                              apply Paco.gpaco4_step (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
                              refine elim_rel_def.elim_rel_precond (sp := SMod.sp_from md)
                                (self := gpaco4 (elim_rel_def (SMod.sp_from md))
                                  (Paco.cpn4 (elim_rel_def (SMod.sp_from md))) rr rr)
                                fspo1 fspo1 args
                                (ITree.bind
                                  (ITree.bind
                                    (ITree.bind
                                      (inline_body
                                        (sandboxed_prog
                                          (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                                            (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                                        (SB.sandbox msk1
                                          (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                            (∅ : specmap.{g} «Σ») (bd1 args))))
                                      (fun vret : Any.t.{g} =>
                                        match (none : Option (postRel.{g} «Σ»)) with
                                        | some Q =>
                                            ITree.bind ElimRel.chooseAny (fun ret =>
                                            Tau (ITree.bind
                                              (ElimRel.triggerGuarantee («Σ» := «Σ»)
                                                (Q vret ret)) (fun _ =>
                                            Tau (Ret (E := crisE.{g} «Σ»)
                                              ret))))
                                        | none =>
                                            Ret (E := crisE.{g} «Σ») vret))
                                    (fun x : Any.t.{g} =>
                                      inline_body
                                        (sandboxed_prog
                                          (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                                            (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                                        (Tau (Ret (E := crisE.{g} «Σ») x))))
                                  (fun x : Any.t.{g} =>
                                    inline_body
                                      (sandboxed_prog
                                        (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                                          (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                                      (SB.sandbox msk'
                                        (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                          (∅ : specmap.{g} «Σ») (ktrH' x)))))
                                _
                                (fun r : (elimPrecondResult.{g} «Σ») =>
                                  ITree.bind
                                    (ITree.bind
                                      (inline_body
                                        (sandboxed_prog
                                          (SMod.to_mod_cancel (Γ := Γ) (α := α)
                                            (β := β) (SMod.sp_from md) md))
                                        (SB.sandbox msk1
                                          (SModTr._trans (Γ := Γ) (α := α) (β := β)
                                            (SMod.sp_from md) (some msk1) (bd1 r.2.2))))
                                      (fun vret0 : Any.t.{g} =>
                                        ElimRel.elim_postcond (Γ := Γ) («Σ» := «Σ»)
                                          (α := α) (β := β) r.1 r.2.1 vret0))
                                    (fun x : Any.t.{g} =>
                                      inline_body
                                        (sandboxed_prog
                                          (SMod.to_mod_cancel (Γ := Γ) (α := α)
                                            (β := β) (SMod.sp_from md) md))
                                        (SB.sandbox msk'
                                            (SModTr._trans (Γ := Γ) (α := α) (β := β)
                                              (SMod.sp_from md) (some msk')
                                              (ktrH' x)))))
                                ?REL
                                rfl
                              intro P Q HPQ
                              refine ⟨P, Q, HPQ, ?HP, ?HREL⟩
                              · intro arg
                                iintro HP
                                imodintro
                                iexact HP
                              · apply Paco.gpaco4_uclo _ _ _
                                  (elim_rel_def_mon (sp := SMod.sp_from md)) _ _
                                  (elim_rel_bindC_spec (Γ := Γ) (α := α)
                                    (β := β) (SMod.sp_from md))
                                rw [itreeS.bind_bind, itreeS.bind_bind]
                                simp only [itreeS.bind_bind]
                                refine (elim_rel_bindC.elim_rel_bindC_intro
                                  (r := gpaco4
                                    (elim_rel_def (Γ := Γ) (α := α) (β := β)
                                      (SMod.sp_from md))
                                    (Paco.cpn4
                                      (elim_rel_def (Γ := Γ) (α := α) (β := β)
                                        (SMod.sp_from md))) rr rr)
                                  (r_diff := cUnit «Σ»)
                                  (itrS := inline_body
                                    (sandboxed_prog
                                      (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                                        (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                                    (SB.sandbox msk1
                                      (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                        (∅ : specmap.{g} «Σ») (bd1 args))))
                                  (itrT := inline_body
                                    (sandboxed_prog
                                      (SMod.to_mod_cancel (Γ := Γ) (α := α)
                                        (β := β) (SMod.sp_from md) md))
                                    (SB.sandbox msk1
                                      (SModTr._trans (Γ := Γ) (α := α) (β := β)
                                        (SMod.sp_from md) (some msk1) (bd1 args))))
                                  (ktrS := _)
                                  (ktrT := _)
                                  ?_ ?_)
                                · apply Paco.gpaco4_base
                                  exact CIH _ _ _ _
                                    ⟨msk1, bd1 args, rfl, rfl, rfl, IMG1, CALL1⟩
                                · intro vret
                                  rw [itreeS.bind_ret_l]
                                  rw [MIRed.tau]
                                  rw [MIRed.ret]
                                  rw [itreeS.bind_tau]
                                  rw [itreeS.bind_tau]
                                  rw [itreeS.bind_ret_l]
                                  apply Paco.gpaco4_step (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
                                  refine elim_rel_def.elim_rel_postcond
                                    (sp := SMod.sp_from md)
                                    (self := gpaco4
                                      (elim_rel_def (Γ := Γ) (α := α) (β := β)
                                        (SMod.sp_from md))
                                      (Paco.cpn4
                                        (elim_rel_def (Γ := Γ) (α := α) (β := β)
                                          (SMod.sp_from md))) rr rr)
                                    (if fspo1.isSome = true then some Q else none)
                                    (if fspo1.isSome = true then some Q else none)
                                    vret
                                    (inline_body
                                      (sandboxed_prog
                                        (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                                          (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                                      (SB.sandbox msk'
                                        (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                          (∅ : specmap.{g} «Σ»)
                                          (ktrH' vret))))
                                    _
                                    (fun r : Any.t.{g} =>
                                      inline_body
                                        (sandboxed_prog
                                          (SMod.to_mod_cancel (Γ := Γ) (α := α)
                                            (β := β) (SMod.sp_from md) md))
                                        (SB.sandbox msk'
                                          (SModTr._trans (Γ := Γ) (α := α)
                                            (β := β) (SMod.sp_from md) (some msk')
                                            (ktrH' r))))
                                    ?_ rfl
                                  · cases fspo1 <;> simp
                                    constructor
                                    · intro ret
                                      iintro HP
                                      imodintro
                                      iexact HP
                                    · apply Paco.gpaco4_base
                                      exact CIH _ _ _ _
                                        ⟨msk', ktrH' vret, rfl, rfl, rfl, IMG', CALL'⟩
                                    constructor
                                    · intro ret
                                      iintro HP
                                      imodintro
                                      iexact HP
                                    · apply Paco.gpaco4_base
                                      exact CIH _ _ _ _
                                        ⟨msk', ktrH' vret, rfl, rfl, rfl, IMG', CALL'⟩
                    · have Mfalse : msk' (Any.t.{g})
                          (subevent (E := callE.{g})
                            (F := crisE.{g} «Σ»)
                            (Any.t.{g}) (callE.Call fn args)) = false := by
                        exact Bool.eq_false_iff.mpr M
                      have HM :
                          (msk' (Any.t.{g})
                            (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                              (Any.t.{g}) (callE.Call fn args)) ||
                            SB.msk_default (Any.t.{g})
                              (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                                (Any.t.{g}) (callE.Call fn args))) = false := by
                        rw [Mfalse]; rfl
                      rw [SBRed.bind]
                      rw [MIRed.bind]
                      rw [show PartialMap.get? (∅ : specmap.{g} «Σ»).1
                          (fname.funid fn) = none by
                        exact Iris.Std.lookup_empty]
                      unfold SModTr.HoareCall
                      simp only
                      unfold SModTr.triggerCall
                      rw [elimRel_inline_sandbox_trigger_false_bind
                        (prog := sandboxed_prog
                          (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                            (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                        (msk := msk') (ev := callE.Call fn args) HM
                        (ktr := fun x : Any.t.{g} =>
                          inline_body
                            (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                            (SB.sandbox msk'
                              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                (∅ : specmap.{g} «Σ») (ktrH' x))))]
                      apply Paco.gpaco4_final (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
                      right
                      pstep
                      exact elim_rel_def.elim_take_false (sp := SMod.sp_from md)
                        (self := upaco4 (elim_rel_def (SMod.sp_from md)) rr)
                        (fun x : EventProp.{g} False => False.elim x.down.down) _
                | Spawn fn args =>
                    rw [hitr, SRed.bind, SRed._bind, SBRed.bind]
                    rw [SRed.spawn, SRed._spawn]
                    rw [SBRed.tau]
                    rw [itreeS.bind_tau, itreeS.bind_tau]
                    rw [SBRed.tau]
                    rw [MIRed.tau, MIRed.tau]
                    apply Paco.gpaco4_final (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
                    right
                    pstep
                    apply elim_rel_def.elim_rel_tau (sp := SMod.sp_from md)
                    left
                    pstep
                    apply elim_rel_def.elim_rel_tau (sp := SMod.sp_from md)
                    left
                    by_cases M : msk' (EventNat.{g})
                      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (EventNat.{g}) (callE.Spawn fn args)) = true
                    · have MSKall : ∀ x : Any.t.{g},
                        msk' (EventNat.{g})
                          (subevent (E := callE.{g})
                            (F := crisE.{g} «Σ»)
                            (EventNat.{g}) (callE.Spawn fn x)) = true := by
                        intro x
                        exact ((CALL' fn x args).2).trans M
                      rw [SBRed.bind]
                      rw [MIRed.bind, MIRed.bind]
                      rw [SBRed_HoareSpawn msk' fn args (∅ : specmap.{g} «Σ»).2
                        (PartialMap.get? (∅ : specmap.{g} «Σ»).1 (fname.funid fn))
                        MSKall IMG']
                      rw [SBRed_HoareSpawn msk' fn args (SMod.sp_from md).2
                        (PartialMap.get? (SMod.sp_from md).1 (fname.funid fn))
                        MSKall IMG']
                      rw [MIRed_HoareSpawn, MIRed_HoareSpawn]
                      simp [SMod.sp_from]
                      pstep
                      exact elim_rel_def.elim_rel_spawn (sp := SMod.sp_from md)
                        (self := upaco4 (elim_rel_def (SMod.sp_from md)) rr)
                        fn args _ _ _ _ rfl rfl
                        (fun x => Or.inr (CIH _ _ _ _
                          ⟨msk', ktrH' x, rfl, rfl, rfl, IMG', CALL'⟩))
                    · have Mfalse : msk' (EventNat.{g})
                          (subevent (E := callE.{g})
                            (F := crisE.{g} «Σ»)
                            (EventNat.{g}) (callE.Spawn fn args)) = false := by
                        exact Bool.eq_false_iff.mpr M
                      have HM :
                          (msk' (EventNat.{g})
                            (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                              (EventNat.{g}) (callE.Spawn fn args)) ||
                            SB.msk_default (EventNat.{g})
                              (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                                (EventNat.{g}) (callE.Spawn fn args))) = false := by
                        rw [Mfalse]; rfl
                      rw [SBRed.bind]
                      rw [MIRed.bind]
                      change paco4 (elim_rel_def (SMod.sp_from md)) rr T' (cUnit «Σ»)
                        (ITree.bind
                          (inline_body
                            (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                            (SB.sandbox msk'
                              (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
                                (EventNat.{g}) (callE.Spawn fn args))))
                          (fun x : EventNat.{g} =>
                            inline_body
                              (sandboxed_prog
                                (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                                  (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                              (SB.sandbox msk'
                                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                  (∅ : specmap.{g} «Σ») (ktrH' x)))))
                        _
                      rw [elimRel_inline_sandbox_trigger_false_bind
                        (prog := sandboxed_prog
                          (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                            (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                        (msk := msk') (ev := callE.Spawn fn args) HM
                        (ktr := fun x : EventNat.{g} =>
                          inline_body
                            (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                            (SB.sandbox msk'
                              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                (∅ : specmap.{g} «Σ») (ktrH' x))))]
                      pstep
                      exact elim_rel_def.elim_take_false (sp := SMod.sp_from md)
                        (self := upaco4 (elim_rel_def (SMod.sp_from md)) rr)
                        (fun x : EventProp.{g} False => False.elim x.down.down) _
                | Yield tid =>
                    rw [hitr, SRed.bind, SRed._bind, SBRed.bind]
                    rw [SRed.yield, SRed._yield]
                    rw [SBRed.tau]
                    rw [itreeS.bind_tau, itreeS.bind_tau]
                    rw [SBRed.tau]
                    rw [MIRed.tau, MIRed.tau]
                    apply Paco.gpaco4_final (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
                    right
                    pstep
                    apply elim_rel_def.elim_rel_tau (sp := SMod.sp_from md)
                    left
                    pstep
                    apply elim_rel_def.elim_rel_tau (sp := SMod.sp_from md)
                    left
                    by_cases M : msk' (EventUnit.{g})
                      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (EventUnit.{g}) (callE.Yield tid)) = true
                    · rw [SBRed.bind]
                      rw [MIRed.bind, MIRed.bind]
                      rw [SBRed_HoareYield msk' (∅ : specmap.{g} «Σ»).2 none tid M IMG']
                      rw [SBRed_HoareYield msk' (SMod.sp_from md).2 (some msk') tid
                        M IMG']
                      rw [MIRed_HoareYield
                        (prog := sandboxed_prog
                          (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                            (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                        (sspo := (∅ : specmap.{g} «Σ»).2) (omsk := none)
                        (ntid := tid) rfl]
                      rw [MIRed_HoareYield
                        (prog := sandboxed_prog
                          (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                            (SMod.sp_from md) md))
                        (sspo := (SMod.sp_from md).2) (omsk := some msk')
                        (ntid := tid)
                        (by simpa [SModTr.omask_check] using M)]
                      simp [SMod.sp_from]
                      pstep
                      exact elim_rel_def.elim_rel_yield (sp := SMod.sp_from md)
                        (self := upaco4 (elim_rel_def (SMod.sp_from md)) rr)
                        tid _ _ _ _ rfl rfl
                        (fun x => Or.inr (CIH _ _ _ _
                          ⟨msk', ktrH' x, rfl, rfl, rfl, IMG', CALL'⟩))
                    · have Mfalse : msk' (EventUnit.{g})
                          (subevent (E := callE.{g})
                            (F := crisE.{g} «Σ»)
                            (EventUnit.{g}) (callE.Yield tid)) = false := by
                        exact Bool.eq_false_iff.mpr M
                      have HM :
                          (msk' (EventUnit.{g})
                            (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                              (EventUnit.{g}) (callE.Yield tid)) ||
                            SB.msk_default (EventUnit.{g})
                              (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                                (EventUnit.{g}) (callE.Yield tid))) = false := by
                        rw [Mfalse]; rfl
                      rw [SBRed.bind]
                      rw [MIRed.bind]
                      change paco4 (elim_rel_def (SMod.sp_from md)) rr T' (cUnit «Σ»)
                        (ITree.bind
                          (inline_body
                            (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                            (SB.sandbox msk'
                              (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
                                (EventUnit.{g}) (callE.Yield tid))))
                          (fun x : EventUnit.{g} =>
                            inline_body
                              (sandboxed_prog
                                (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                                  (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                              (SB.sandbox msk'
                                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                  (∅ : specmap.{g} «Σ») (ktrH' x)))))
                        _
                      rw [elimRel_inline_sandbox_trigger_false_bind
                        (prog := sandboxed_prog
                          (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                            (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                        (msk := msk') (ev := callE.Yield tid) HM
                        (ktr := fun x : EventUnit.{g} =>
                          inline_body
                            (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                            (SB.sandbox msk'
                              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                (∅ : specmap.{g} «Σ») (ktrH' x))))]
                      pstep
                      exact elim_rel_def.elim_take_false (sp := SMod.sp_from md)
                        (self := upaco4 (elim_rel_def (SMod.sp_from md)) rr)
                        (fun x : EventProp.{g} False => False.elim x.down.down) _
                | GetTid =>
                    rw [hitr, SRed.bind, SRed._bind, SBRed.bind]
                    rw [SRed.gettid, SRed._gettid]
                    rw [SBRed.tau]
                    rw [itreeS.bind_tau, itreeS.bind_tau]
                    rw [SBRed.tau]
                    rw [MIRed.tau, MIRed.tau]
                    apply Paco.gpaco4_final (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
                    right
                    pstep
                    apply elim_rel_def.elim_rel_tau (sp := SMod.sp_from md)
                    left
                    pstep
                    apply elim_rel_def.elim_rel_tau (sp := SMod.sp_from md)
                    left
                    by_cases M : msk' (EventNat.{g})
                      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (EventNat.{g}) callE.GetTid) = true
                    · rw [SBRed.bind]
                      rw [MIRed.bind, MIRed.bind]
                      rw [SBRed_HoareGetTid msk' (∅ : specmap.{g} «Σ»).2 none M IMG']
                      rw [SBRed_HoareGetTid msk' (SMod.sp_from md).2 (some msk')
                        M IMG']
                      rw [MIRed_HoareGetTid (Γ := Γ) (α := α) (β := β)
                        (prog := sandboxed_prog
                          (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                            (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                        (sspo := (∅ : specmap.{g} «Σ»).2) (omsk := none) rfl]
                      rw [MIRed_HoareGetTid (Γ := Γ) (α := α) (β := β)
                        (prog := sandboxed_prog
                          (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                            (SMod.sp_from md) md))
                        (sspo := (SMod.sp_from md).2) (omsk := some msk')
                        (by simpa [SModTr.omask_check] using M)]
                      simp [SMod.sp_from]
                      pstep
                      exact elim_rel_def.elim_rel_gettid (Γ := Γ) (α := α) (β := β)
                        (sp := SMod.sp_from md)
                        (self := upaco4 (elim_rel_def (SMod.sp_from md)) rr)
                        _ _ _ _ rfl rfl
                        (fun x => Or.inr (CIH _ _ _ _
                          ⟨msk', ktrH' x, rfl, rfl, rfl, IMG', CALL'⟩))
                    · have Mfalse : msk' (EventNat.{g})
                          (subevent (E := callE.{g})
                            (F := crisE.{g} «Σ»)
                            (EventNat.{g}) callE.GetTid) = false := by
                        exact Bool.eq_false_iff.mpr M
                      have HM :
                          (msk' (EventNat.{g})
                            (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                              (EventNat.{g}) callE.GetTid) ||
                            SB.msk_default (EventNat.{g})
                              (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                                (EventNat.{g}) callE.GetTid)) = false := by
                        rw [Mfalse]; rfl
                      rw [SBRed.bind]
                      rw [MIRed.bind]
                      change paco4 (elim_rel_def (SMod.sp_from md)) rr T' (cUnit «Σ»)
                        (ITree.bind
                          (inline_body
                            (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                            (SB.sandbox msk'
                              (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
                                (EventNat.{g}) callE.GetTid)))
                          (fun x : EventNat.{g} =>
                            inline_body
                              (sandboxed_prog
                                (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                                  (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                              (SB.sandbox msk'
                                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                  (∅ : specmap.{g} «Σ») (ktrH' x)))))
                        _
                      rw [elimRel_inline_sandbox_trigger_false_bind
                        (prog := sandboxed_prog
                          (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                            (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                        (msk := msk') (ev := callE.GetTid) HM
                        (ktr := fun x : EventNat.{g} =>
                          inline_body
                            (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                            (SB.sandbox msk'
                              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                (∅ : specmap.{g} «Σ») (ktrH' x))))]
                      pstep
                      exact elim_rel_def.elim_take_false (sp := SMod.sp_from md)
                        (self := upaco4 (elim_rel_def (SMod.sp_from md)) rr)
                        (fun x : EventProp.{g} False => False.elim x.down.down) _
              · rcases H with ⟨V, evPg, ktrH', hitr⟩ | ⟨V, evCore, ktrH', hitr⟩
                · cases evPg with
                  | SPut k v =>
                      rw [hitr, SRed.bind, SRed._bind, SRed.pg, SRed._pg, SBRed.bind,
                        SBRed.bind]
                      apply Paco.gpaco4_final (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
                      right
                      by_cases M : msk' (EventUnit.{g})
                        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                          (EventUnit.{g}) (pgE.SPut k v)) = true
                      · have HM : msk' (EventUnit.{g})
                            (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                              (EventUnit.{g}) (pgE.SPut k v)) = true := by
                          simpa using M
                        rw [elimRel_sandbox_trigger_id msk' (pgE.SPut k v) HM]
                        rw [MIRed.pg
                          (prog := sandboxed_prog
                            (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                          (ev := pgE.SPut k v)
                          (ktr := fun x : EventUnit.{g} =>
                            SB.sandbox msk'
                              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                (∅ : specmap.{g} «Σ») (ktrH' x)))]
                        rw [MIRed.pg
                          (prog := sandboxed_prog
                            (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                              (SMod.sp_from md) md))
                          (ev := pgE.SPut k v)
                          (ktr := fun x : EventUnit.{g} =>
                            SB.sandbox msk'
                              (SModTr._trans (Γ := Γ) (α := α) (β := β)
                                (SMod.sp_from md) (some msk') (ktrH' x)))]
                        exact elimRel_pg_tau_step (Γ := Γ) (α := α) (β := β)
                          (SMod.sp_from md) rr (pgE.SPut k v)
                          (fun x : EventUnit.{g} => inline_body
                            (sandboxed_prog
                              (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                                (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                            (SB.sandbox msk'
                              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                (∅ : specmap.{g} «Σ») (ktrH' x))))
                          (fun x : EventUnit.{g} => inline_body
                            (sandboxed_prog
                              (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                                (SMod.sp_from md) md))
                            (SB.sandbox msk'
                              (SModTr._trans (Γ := Γ) (α := α) (β := β)
                                (SMod.sp_from md) (some msk') (ktrH' x))))
                          (fun x => CIH _ _ _ _
                            ⟨msk', ktrH' x, rfl, rfl, rfl, IMG', CALL'⟩)
                      · have Mfalse : msk' (EventUnit.{g})
                            (subevent (E := pgE.{g})
                              (F := crisE.{g} «Σ»)
                              (EventUnit.{g}) (pgE.SPut k v)) = false := by
                          exact Bool.eq_false_iff.mpr M
                        have HM :
                            (msk' (EventUnit.{g})
                              (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                                (EventUnit.{g}) (pgE.SPut k v)) ||
                              SB.msk_default (EventUnit.{g})
                                (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                                  (EventUnit.{g}) (pgE.SPut k v))) = false := by
                          rw [Mfalse]; rfl
                        rw [MIRed.bind]
                        rw [elimRel_inline_sandbox_trigger_false_bind
                          (prog := sandboxed_prog
                            (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                          (msk := msk') (ev := pgE.SPut k v) HM
                          (ktr := fun x : EventUnit.{g} =>
                            inline_body
                              (sandboxed_prog
                                (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                                  (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                              (SB.sandbox msk'
                                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                  (∅ : specmap.{g} «Σ») (ktrH' x))))]
                        pstep
                        exact elim_rel_def.elim_take_false (sp := SMod.sp_from md)
                          (self := upaco4 (elim_rel_def (SMod.sp_from md)) rr)
                          (fun x : EventProp.{g} False => False.elim x.down.down) _
                  | SGet k =>
                      rw [hitr, SRed.bind, SRed._bind, SRed.pg, SRed._pg, SBRed.bind,
                        SBRed.bind]
                      apply Paco.gpaco4_final (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
                      right
                      by_cases M : msk' (Any.t.{g})
                        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                          (Any.t.{g}) (pgE.SGet k)) = true
                      · have HM : msk' (Any.t.{g})
                            (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                              (Any.t.{g}) (pgE.SGet k)) = true := by
                          simpa using M
                        rw [elimRel_sandbox_trigger_id msk' (pgE.SGet k) HM]
                        rw [MIRed.pg
                          (prog := sandboxed_prog
                            (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                          (ev := pgE.SGet k)
                          (ktr := fun x : Any.t.{g} =>
                            SB.sandbox msk'
                              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                (∅ : specmap.{g} «Σ») (ktrH' x)))]
                        rw [MIRed.pg
                          (prog := sandboxed_prog
                            (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                              (SMod.sp_from md) md))
                          (ev := pgE.SGet k)
                          (ktr := fun x : Any.t.{g} =>
                            SB.sandbox msk'
                              (SModTr._trans (Γ := Γ) (α := α) (β := β)
                                (SMod.sp_from md) (some msk') (ktrH' x)))]
                        exact elimRel_pg_tau_step (Γ := Γ) (α := α) (β := β)
                          (SMod.sp_from md) rr (pgE.SGet k)
                          (fun x : Any.t.{g} => inline_body
                            (sandboxed_prog
                              (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                                (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                            (SB.sandbox msk'
                              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                (∅ : specmap.{g} «Σ») (ktrH' x))))
                          (fun x : Any.t.{g} => inline_body
                            (sandboxed_prog
                              (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                                (SMod.sp_from md) md))
                            (SB.sandbox msk'
                              (SModTr._trans (Γ := Γ) (α := α) (β := β)
                                (SMod.sp_from md) (some msk') (ktrH' x))))
                          (fun x => CIH _ _ _ _
                            ⟨msk', ktrH' x, rfl, rfl, rfl, IMG', CALL'⟩)
                      · have Mfalse : msk' (Any.t.{g})
                            (subevent (E := pgE.{g})
                              (F := crisE.{g} «Σ»)
                              (Any.t.{g}) (pgE.SGet k)) = false := by
                          exact Bool.eq_false_iff.mpr M
                        have HM :
                            (msk' (Any.t.{g})
                              (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                                (Any.t.{g}) (pgE.SGet k)) ||
                              SB.msk_default (Any.t.{g})
                                (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                                  (Any.t.{g}) (pgE.SGet k))) = false := by
                          rw [Mfalse]; rfl
                        rw [MIRed.bind]
                        rw [elimRel_inline_sandbox_trigger_false_bind
                          (prog := sandboxed_prog
                            (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                          (msk := msk') (ev := pgE.SGet k) HM
                          (ktr := fun x : Any.t.{g} =>
                            inline_body
                              (sandboxed_prog
                                (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                                  (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                              (SB.sandbox msk'
                                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                  (∅ : specmap.{g} «Σ») (ktrH' x))))]
                        pstep
                        exact elim_rel_def.elim_take_false (sp := SMod.sp_from md)
                          (self := upaco4 (elim_rel_def (SMod.sp_from md)) rr)
                          (fun x : EventProp.{g} False => False.elim x.down.down) _
                · cases evCore with
                  | Choose =>
                      rw [hitr, SRed.bind, SRed._bind, SRed.core, SRed._core,
                        SBRed.bind, SBRed.bind]
                      exact elimRel_core_sandbox_step (Γ := Γ) (α := α) (β := β)
                        (T := T') (X := V) (SMod.sp_from md) rr
                        (sandboxed_prog
                          (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                            (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                        (sandboxed_prog
                          (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                            (SMod.sp_from md) md))
                        msk'
                        (coreE.Choose V)
                        (fun x : V =>
                          (SB.sandbox msk'
                            (SModTr.trans (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g} «Σ») (ktrH' x))))
                        (fun x : V =>
                          (SB.sandbox msk'
                            (SModTr._trans (Γ := Γ) (α := α) (β := β)
                              (SMod.sp_from md) (some msk') (ktrH' x))))
                        (IMG'.2.1 V)
                        (fun x => CIH _ _ _ _
                          ⟨msk', ktrH' x, rfl, rfl, rfl, IMG', CALL'⟩)
                  | Take =>
                      rw [hitr, SRed.bind, SRed._bind, SRed.core, SRed._core,
                        SBRed.bind, SBRed.bind]
                      have HM : msk' V
                          (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») V
                            (coreE.Take V)) = true := by
                        exact IMG'.1 V
                      exact elimRel_core_sandbox_step (Γ := Γ) (α := α) (β := β)
                        (T := T') (X := V) (SMod.sp_from md) rr
                        (sandboxed_prog
                          (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                            (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                        (sandboxed_prog
                          (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                            (SMod.sp_from md) md))
                        msk'
                        (coreE.Take V)
                        (fun x : V =>
                          (SB.sandbox msk'
                            (SModTr.trans (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g} «Σ») (ktrH' x))))
                        (fun x : V =>
                          (SB.sandbox msk'
                            (SModTr._trans (Γ := Γ) (α := α) (β := β)
                              (SMod.sp_from md) (some msk') (ktrH' x))))
                        HM
                        (fun x => CIH _ _ _ _
                          ⟨msk', ktrH' x, rfl, rfl, rfl, IMG', CALL'⟩)
                  | IO fn arg =>
                      rw [hitr, SRed.bind, SRed._bind, SRed.core, SRed._core,
                        SBRed.bind, SBRed.bind]
                      by_cases M : msk' V
                          (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») V
                            (coreE.IO fn arg)) = true
                      · exact elimRel_core_sandbox_step (Γ := Γ) (α := α) (β := β)
                          (T := T') (X := V) (SMod.sp_from md) rr
                          (sandboxed_prog
                            (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                          (sandboxed_prog
                            (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                              (SMod.sp_from md) md))
                          msk'
                          (coreE.IO fn arg)
                          (fun x : V =>
                            (SB.sandbox msk'
                              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                (∅ : specmap.{g} «Σ») (ktrH' x))))
                          (fun x : V =>
                            (SB.sandbox msk'
                              (SModTr._trans (Γ := Γ) (α := α) (β := β)
                                (SMod.sp_from md) (some msk') (ktrH' x))))
                          M
                          (fun x => CIH _ _ _ _
                            ⟨msk', ktrH' x, rfl, rfl, rfl, IMG', CALL'⟩)
                      · have Mfalse : msk' V
                            (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») V
                              (coreE.IO fn arg)) = false := by
                          exact Bool.eq_false_iff.mpr M
                        have HM :
                            (msk' V
                              (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») V
                                (coreE.IO fn arg)) ||
                              SB.msk_default V
                                (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») V
                                  (coreE.IO fn arg))) = false := by
                          rw [Mfalse]; rfl
                        rw [MIRed.bind]
                        rw [elimRel_inline_sandbox_trigger_false_bind
                          (prog := sandboxed_prog
                            (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                          (msk := msk') (ev := coreE.IO fn arg) HM
                          (ktr := fun x : V =>
                            inline_body
                              (sandboxed_prog
                                (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                                  (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                              (SB.sandbox msk'
                                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                  (∅ : specmap.{g} «Σ») (ktrH' x))))]
                        apply Paco.gpaco4_final (gf_mon := elim_rel_def_mon (sp := SMod.sp_from md))
                        right
                        pstep
                        exact elim_rel_def.elim_take_false (sp := SMod.sp_from md)
                          (self := upaco4 (elim_rel_def (SMod.sp_from md)) rr)
                          (fun x : EventProp.{g} False => False.elim x.down.down) _
  · exact ⟨msk, itr, rfl, rfl, rfl, IMG, CALL⟩

/-! ## Thread-level cancellation relation and goal shape -/

abbrev retIdentityPost (Qo : Option (postRel.{g} «Σ»)) : Prop :=
  match Qo with
  | some Q => ∀ varg arg, Q varg arg ⊢ iprop(⌜varg = arg⌝)
  | none => True

abbrev crisAnyThread («Σ» : GRA.{g+1}) : Type (g+2) :=
  Citree.{g} (crisE.{g} «Σ») (Any.t.{g})

@[rocq_alias thread_rel]
inductive thread_rel (sp : specmap.{g} «Σ») (cid : Nat) :
    Nat → GRAUR «Σ» → lmodThread.{g} «Σ» → lmodThread.{g} «Σ» → Prop where
  | thread_rel_body
      (itrS itrT : crisAnyThread.{g} «Σ»)
      (src tgt : lmodThread.{g} «Σ») (r_diff : GRAUR «Σ»)
      (tid : Nat) (Qo : Option (postRel.{g} «Σ»))
      («RET» : tid = 0 → retIdentityPost («Σ» := «Σ») Qo)
      (TEQ : cid = tid)
      (REL : elim_rel (Γ := Γ) (α := α) (β := β) sp
        (Any.t.{g}) r_diff itrS itrT)
      (SRC : src = ModTr.trans (Any.t.{g}) itrS)
      (TGT : tgt = ModTr.trans (Any.t.{g})
        (ITree.bind itrT (fun vret : Any.t.{g} =>
          elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret))) :
      thread_rel sp cid tid r_diff src tgt
  | thread_rel_spawn
      (src tgt : lmodThread.{g} «Σ») (r_diff : GRAUR «Σ»)
      (tid : Nat) (itrS : crisAnyThread.{g} «Σ»)
      (fspo : Option (fspec_rel.{g} «Σ»)) (varg arg : Any.t.{g})
      (bd : Any.t.{g} → crisAnyThread.{g} «Σ»)
      (NEQ0 : tid ≠ 0) (NEQ : cid ≠ tid)
      (SRC : src = ModTr.trans (Any.t.{g}) (Tau (Tau itrS)))
      (TGT : tgt = ModTr.trans (Any.t.{g})
        (ITree.bind
          (elim_spawnee_precond (Γ := Γ) (α := α) (β := β) fspo arg)
          (fun oa : (elimSpawneePrecondResult.{g} «Σ») =>
            let oQ := oa.1
            let varg := oa.2
            ITree.bind (bd varg) (fun vret : Any.t.{g} =>
              elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) oQ vret))))
      (PRE :
        ∃ P Q, (or_else fspo (fspec_to_rel fspec_trivial)) P Q ∧
          (Own r_diff ⊢ (YIELD tid) -∗ (TID tid) -∗
            (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))) -∗
            P varg arg))
      (REL : elim_rel (Γ := Γ) (α := α) (β := β) sp
        (Any.t.{g}) (cUnit «Σ») itrS (bd varg)) :
      thread_rel sp cid tid r_diff src tgt
  | thread_rel_yield
      (src tgt : lmodThread.{g} «Σ») (r_diff : GRAUR «Σ»)
      (tid : Nat) (itrS itrT : crisAnyThread.{g} «Σ»)
      (Qo : Option (postRel.{g} «Σ»))
      (NEQ : cid ≠ tid)
      («RET» : tid = 0 → retIdentityPost («Σ» := «Σ») Qo)
      (SRC : src = ModTr.trans (Any.t.{g}) (Tau itrS))
      (TGT : tgt = ModTr.trans (Any.t.{g})
        (Tau (ITree.bind
          (ElimRel.triggerAssume
            (iprop((TID tid) ∗ (YIELD tid) ∗
              (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))))))
          (fun _ : EventUnit.{g} =>
            Tau (ITree.bind itrT (fun vret : Any.t.{g} =>
              elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret))))))
      (REL : elim_rel (Γ := Γ) (α := α) (β := β) sp
        (Any.t.{g}) (cUnit «Σ») itrS itrT) :
      thread_rel sp cid tid r_diff src tgt

@[rocq_alias cancel_eq]
def cancel_eq (x y : threadRet.{g} «Σ») : Prop :=
  ∃ (st : GMap key (Option (Any.t.{g}))) (r_s r_t : GRAUR «Σ»),
    x.1 = (st, r_s) ∧ y.1 = (st, r_t) ∧ x.2 = y.2

abbrev ownsList (rs : List (GRAUR «Σ»)) : iProp «Σ» :=
  Iris.BI.bigSepL (fun _ r => Own r) rs

@[rocq_alias CANCEL_GOAL]
def CANCEL_GOAL
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ»)
    (R : Type (g+1))
    (it_src it_tgt : Citree.{g} (crisE.{g} «Σ») R) : Prop :=
  ∀ (r_i r_s r_t : GRAUR «Σ»)
    (rs_diff : List (GRAUR «Σ»))
    (srcs tgts : List (lmodThread.{g} «Σ»))
    (cid : Nat)
    (st : GMap key (Option (Any.t.{g})))
    (ps pt : smj)
    (ktrS ktrT : R → crisAnyThread.{g} «Σ»)
    (Qo : Option (postRel.{g} «Σ»))
    (r : GSimRel.{g,g+1,g+1})
    (WFS : SMod.cancellable md)
    (VP : sp = SMod.sp_from md)
    (CIH :
      ∀ (r_s r_t : GRAUR «Σ»)
        (rs_diff : List (GRAUR «Σ»))
        (srcs tgts : List (lmodThread.{g} «Σ»))
        (cid : Nat) (st : GMap key (Option (Any.t.{g}))) (ps pt : smj),
        Forall3i (thread_rel (Γ := Γ) (α := α) (β := β) sp cid)
          rs_diff srcs tgts →
        ✓ r_s →
        Iris.Std.FinMap.map_Forall (fun _ x => x.isSome) st →
        (Own r_s ⊢ |==>
          ((ownsList («Σ» := «Σ») rs_diff) ∗ Own r_t ∗
            (TIDAUTH cid) ∗ (YIELDAUTH rs_diff.length))) →
        r (threadRet.{g} «Σ») (threadRet.{g} «Σ») cancel_eq
          ps pt
          (interpThread
            (LMod.prog (Mod.to_lmod
              (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g} «Σ») (SMod.cancel md))) r_i))
            cid srcs (st, r_s))
          (interpThread
            (LMod.prog (Mod.to_lmod
              (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                sp md)) r_i))
            cid tgts (st, r_t)))
    (KEY :
      ∀ itr_s itr_t st (r_s r_t r_diff : GRAUR «Σ»),
        ✓ r_s →
        Iris.Std.FinMap.map_Forall (fun _ x => x.isSome) st →
        (Own r_s ⊢ |==>
          ((ownsList («Σ» := «Σ») (rs_diff.set cid r_diff)) ∗ Own r_t ∗
            (TIDAUTH cid) ∗ (YIELDAUTH (rs_diff.set cid r_diff).length))) →
        cid < srcs.length →
        thread_rel (Γ := Γ) (α := α) (β := β) sp cid cid r_diff itr_s itr_t →
        gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) Bot7 r
          (threadRet.{g} «Σ») (threadRet.{g} «Σ») cancel_eq
          smj_top smj_top
          (interpThread
            (LMod.prog (Mod.to_lmod
              (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g} «Σ») (SMod.cancel md))) r_i))
            cid (srcs.set cid itr_s) (st, r_s))
          (interpThread
            (LMod.prog (Mod.to_lmod
              (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                sp md)) r_i))
            cid (tgts.set cid itr_t) (st, r_t)))
    (EQLEN : srcs.length = tgts.length)
    (EQLEN2 : rs_diff.length = srcs.length)
    (REL : ∀ i x y z, srcs[i]? = some x → tgts[i]? = some y → rs_diff[i]? = some z →
      thread_rel (Γ := Γ) (α := α) (β := β) sp cid i z x y)
    (WFR : ✓ r_s)
    (WFST : Iris.Std.FinMap.map_Forall (fun _ x => x.isSome) st)
    (RS : Own r_s ⊢
      |==> ((ownsList («Σ» := «Σ») rs_diff) ∗ Own r_t ∗
        (TIDAUTH cid) ∗ (YIELDAUTH rs_diff.length)))
    (LEN : cid < srcs.length)
    (x0 : srcs[cid]? = some (ModTr.trans (Any.t.{g}
      ) (ITree.bind it_src ktrS)))
    (x1 : tgts[cid]? = some (ModTr.trans (Any.t.{g})
      (ITree.bind it_tgt (fun x =>
        ITree.bind (ktrT x) (fun vret : Any.t.{g} =>
          elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))))
    (x2 : rs_diff[cid]? = some (cUnit «Σ»))
    («RET» : cid = 0 → retIdentityPost («Σ» := «Σ») Qo)
    (KTR : ∀ x, paco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) Bot4
      (Any.t.{g}) (cUnit «Σ») (ktrS x) (ktrT x)),
  gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) Bot7 r
    (threadRet.{g} «Σ») (threadRet.{g} «Σ») cancel_eq ps pt
    (interpThread
      (LMod.prog (Mod.to_lmod
        (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g} «Σ») (SMod.cancel md))) r_i))
      cid srcs (st, r_s))
    (interpThread
      (LMod.prog (Mod.to_lmod
        (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
          sp md)) r_i))
      cid tgts (st, r_t))

end

end CRIS
