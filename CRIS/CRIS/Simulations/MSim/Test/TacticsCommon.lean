/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.TacticsCommon
public import CRIS.Library.Scheduler.SchHeader

@[expose] public section

/-! # Branch tests for `TacticsCommon` -/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Lean Elab Tactic Meta
open itreeS
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private meta def testCProgNorm (className projectionName : Name) : TacticM Unit := do
  let goals ← getUnsolvedGoals
  let main :: rest := goals | throwError "testCProgNorm: no goals"
  main.withContext do
    let target ← instantiateMVars (← main.getType)
    match_expr target with
    | Eq _ lhs rhs =>
        let some result ← cProgNormCollect className projectionName lhs 128 |
          throwError "testCProgNorm: normalization made no progress"
        let newProg ← instantiateMVars result.newProg
        unless ← isDefEq newProg rhs do
          throwError "testCProgNorm: normalized program does not match the expected result"
        let mvarCounter := (← getMCtx).mvarCounter
        let repeated := (← cProgNormCollect className projectionName newProg 1).isSome
        if repeated then
          throwError "testCProgNorm: normalization reports progress at a fixed point"
        unless (← getMCtx).mvarCounter == mvarCounter do
          throwError "testCProgNorm: fixed-point search leaked metavariables"
        let sideGoals ← cProgNormSolveSideGoals result.sideGoals
        main.assign (← instantiateMVars result.eqProof)
        replaceMainGoal (sideGoals ++ rest)
    | _ =>
        throwError "testCProgNorm: expected an equality goal"

elab "_test_cProgNormS" : tactic =>
  testCProgNorm ``CProgNormS ``CProgNormS.eq

elab "_test_cProgNormT" : tactic =>
  testCProgNorm ``CProgNormT ``CProgNormT.eq

private meta def testCProgNormNoProgress
    (className projectionName : Name) : TacticM Unit := do
  let goals ← getUnsolvedGoals
  let main :: rest := goals | throwError "testCProgNormNoProgress: no goals"
  main.withContext do
    let target ← instantiateMVars (← main.getType)
    match_expr target with
    | Eq _ lhs rhs =>
        unless lhs.consumeMData == rhs.consumeMData do
          throwError "testCProgNormNoProgress: expected a reflexive equality"
        let input ← cProgNormCleanExpr lhs
        if input.hasExprMVar then
          throwError "testCProgNormNoProgress: expected a metavariable-free input"
        let mvarCounter := (← getMCtx).mvarCounter
        if (← cProgNormTryClass className projectionName input).isSome then
          throwError "testCProgNormNoProgress: expected the direct class search to miss"
        unless (← getMCtx).mvarCounter == mvarCounter do
          throwError "testCProgNormNoProgress: class search leaked metavariables"
        let progressed := (← cProgNormCollect className projectionName input 1).isSome
        if progressed then
          throwError "testCProgNormNoProgress: normalization reports no-op progress"
        unless (← getMCtx).mvarCounter == mvarCounter do
          throwError "testCProgNormNoProgress: normalization leaked metavariables"
        main.assign (← mkEqRefl rhs)
        replaceMainGoal rest
    | _ =>
        throwError "testCProgNormNoProgress: expected an equality goal"

elab "_test_cProgNormS_no_progress" : tactic =>
  testCProgNormNoProgress ``CProgNormS ``CProgNormS.eq

section Basic

example (p s s' : String) (h : p ++ s = p ++ s') : s = s' := by
  exact string_app_inv p s s' h

-- Coq branch pinned: `cong f` reduces equality under `f` to equality of inputs.
example (f : Nat → Nat) {x y : Nat} (h : x = y) : f x = f y := by
  cong f
  exact h

-- Coq branch pinned: non-dependent `combine_quant`.
example {A B : Type} (P : A → B → Prop) (h : ∀ ab : A × B, P ab.1 ab.2) :
    ∀ a b, P a b := by
  intro a b
  combine_quant b
  exact h

-- Coq branch pinned: dependent `combine_quant_dep`.
example {A : Type} {B : A → Type} (P : ∀ a, B a → Prop)
    (h : ∀ ab : Sigma B, P ab.1 ab.2) : ∀ a b, P a b := by
  intro a b
  combine_quant b
  exact h

-- Coq branch pinned: repeated `destruct_quant` rewrites a paired CIH.
example {A B : Type} (P : A × B → Prop) (h : ∀ ab : A × B, P ab) :
    ∀ a b, P (a, b) := by
  destruct_quant h
  exact h

example : ["a", "b", "c"].Nodup := by
  prove_nodup

end Basic

section DirectBindFacts

universe e ev r s t

variable {E : itreeS.iEvent.{e, ev}}
variable {R : Type r} {S : Type s} {T : Type t}

example (x : R) (k : R → itree E S) :
    ITree.bind (Ret x) k = k x := by
  rw [itreeS.bind_ret_l]

example (tr : itree E R) (k : R → itree E S) :
    ITree.bind (Tau tr) k = Tau (ITree.bind tr k) := by
  rw [itreeS.bind_tau]

example {X : Type e} (ev : E X) (ktr : X → itree E R) (k : R → itree E S) :
    ITree.bind (Vis ev ktr) k = Vis ev (fun x => ITree.bind (ktr x) k) := by
  rw [itreeS.bind_vis]

example (tr : itree E R) (k : R → itree E S) (h : S → itree E T) :
    ITree.bind (ITree.bind tr k) h = ITree.bind tr (fun r => ITree.bind (k r) h) := by
  rw [itreeS.bind_bind]

example (tr : itree E R) (k : R → itree E S) :
    ITree.bind tr k = ITree.bind tr k := by
  rfl

end DirectBindFacts

section CRISBindFacts

universe g r s

variable {σ : GRA.{g+1}}
variable {R : Type r} {S : Type s}
variable (P : Prop)
variable (tr : itree (crisE.{g} σ) R)
variable (k : R → itree (crisE.{g} σ) S)

example :
    ITree.bind (assumeK (E := crisE.{g} σ) P tr) k =
      assumeK P (ITree.bind tr k) := by
  rw [assumeK_bind]

example :
    ITree.bind (guaranteeK (E := crisE.{g} σ) P tr) k =
      guaranteeK P (ITree.bind tr k) := by
  rw [guaranteeK_bind]

example (x : Option R) (ku : R → itree (crisE.{g} σ) R) :
    ITree.bind (unwrapUK (E := crisE.{g} σ) x ku) k =
      unwrapUK x (fun x => ITree.bind (ku x) k) := by
  rw [unwrapUK_bind]

example (x : Option R) (ku : R → itree (crisE.{g} σ) R) :
    ITree.bind (unwrapNK (E := crisE.{g} σ) x ku) k =
      unwrapNK x (fun x => ITree.bind (ku x) k) := by
  rw [unwrapNK_bind]

example (pp : iProp σ → iProp σ → Prop)
    (kr : Unit → itree (crisE.{g} σ) R) :
    ITree.bind (RealUpdateK («Σ» := σ) pp kr) k =
      RealUpdateK pp (fun x => ITree.bind (kr x) k) := by
  rw [RealUpdateK_bind]

end CRISBindFacts

section OptionNormalization

universe g

variable {E : iEvent.{g}}
variable [coreE.{g} -< E]

example (a : Any.t.{g}) :
      unwrapU (E := E)
        (Any.downcast (T := Any.t.{g}) (Any.upcast a)) =
      (Ret a : itree E (Any.t.{g})) := by
  simp [unwrapU, Any.upcast_downcast]

example (a : SAny.t.{g}) :
      unwrapU (E := E)
        (SAny.downcast (T := SAny.t.{g}) (SAny.upcast a)) =
      (Ret a : itree E (SAny.t.{g})) := by
  simp [unwrapU, SAny.upcast_downcast]

example (a : Any.t.{g}) :
      unwrapN (E := E)
        (Any.downcast (T := Any.t.{g}) (Any.upcast a)) =
      (Ret a : itree E (Any.t.{g})) := by
  simp [unwrapN, Any.upcast_downcast]

example (a : SAny.t.{g}) :
      unwrapN (E := E)
        (SAny.downcast (T := SAny.t.{g}) (SAny.upcast a)) =
      (Ret a : itree E (SAny.t.{g})) := by
  simp [unwrapN, SAny.upcast_downcast]

example (a : Any.t.{g}) :
    COptionNorm (Any.downcast (T := Any.t.{g}) (Any.upcast a)) (some a) :=
  inferInstance

end OptionNormalization

section SandboxReductions

universe g r s

variable {σ : GRA.{g+1}}
variable (msk : emask.{g} σ)
variable {R : Type r} {S : Type s}

example (x : R) :
    SB.sandbox msk (Ret (E := crisE.{g} σ) x) =
      (Ret x : itree (crisE.{g} σ) R) := by
  rw [SBRed.ret]

example (tr : itree (crisE.{g} σ) R) :
    SB.sandbox msk (Tau tr) =
      Tau (SB.sandbox msk tr) := by
  rw [SBRed.tau]

example (tr : itree (crisE.{g} σ) R) (k : R → itree (crisE.{g} σ) S) :
    SB.sandbox msk (ITree.bind tr k) =
      ITree.bind (SB.sandbox msk tr)
        (fun a => SB.sandbox msk (k a)) := by
  rw [SBRed.bind]

example {X : Type (g+1)} (ev : crisE.{g} σ X)
    (k : X → itree (crisE.{g} σ) R) :
    SB.sandbox msk (Vis ev k) =
      bif msk X ev || SB.msk_default X ev then
        Vis ev (fun x => SB.sandbox msk (k x))
      else
        itreeS.vis (E := coreE.{g}) (F := crisE.{g} σ)
          (coreE.Take (EventProp.{g} False))
          (fun v => False.elim v.down.down) := by
  rw [SBRed.vis]

end SandboxReductions

section StructuralReductions

universe g r s

variable {Γ : HRA.{g+1}} {σ : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp σ) α}
variable [subHG Γ σ] [invGS Γ σ α] [concGS σ]
variable (sp : specmap.{g} σ)
variable {R : Type r} {S : Type s}

example (x : R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp (Ret (E := crisE.{g} σ) x) =
      (Ret x : itree (crisE.{g} σ) R) := by
  rw [SRed.ret]

example (tr : itree (crisE.{g} σ) R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp (Tau tr) =
      Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) sp tr) := by
  rw [SRed.tau]

example (tr : itree (crisE.{g} σ) R) (k : R → itree (crisE.{g} σ) S) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ITree.bind tr k) =
      ITree.bind (SModTr.trans (Γ := Γ) (α := α) (β := β) sp tr)
        (fun st => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k st)) := by
  rw [SRed.bind]

example (P : iProp σ) (k : EventUnit.{g} → itree (crisE.{g} σ) R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (subevent (E := agE.{g} σ) (F := crisE.{g} σ)
          EventUnit.{g} (agE.Assume P)) k) =
      Vis (subevent (E := agE.{g} σ) (F := crisE.{g} σ)
          EventUnit.{g} (agE.Assume P))
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x)) := by
  rw [SRed.vis_agE]

example (key : key) (v : Any.t.{g})
    (k : EventUnit.{g} → itree (crisE.{g} σ) R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (subevent (E := pgE.{g}) (F := crisE.{g} σ)
          EventUnit.{g} (pgE.SPut key v)) k) =
      Vis (subevent (E := pgE.{g}) (F := crisE.{g} σ)
          EventUnit.{g} (pgE.SPut key v))
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x)) := by
  rw [SRed.vis_pgE]

example {X : Type (g+1)} (k : X → itree (crisE.{g} σ) R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (subevent (E := coreE.{g}) (F := crisE.{g} σ)
          X (coreE.Choose X)) k) =
      Vis (subevent (E := coreE.{g}) (F := crisE.{g} σ) X (coreE.Choose X))
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x)) := by
  rw [SRed.vis_coreE]

example (tid : Nat) (k : EventUnit.{g} → itree (crisE.{g} σ) R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} σ)
          EventUnit.{g} (callE.Yield tid)) k) =
      Tau (ITree.bind (SModTr.HoareYield (Γ := Γ) (α := α) (β := β) sp.2 none tid)
        (fun r => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k r))) := by
  rw [SRed.vis_yield]

end StructuralReductions

section ProgramNormalization

universe g r

variable {Γ : HRA.{g+1}} {σ : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp σ) α}
variable [subHG Γ σ] [invGS Γ σ α] [concGS σ]
variable (sp : specmap.{g} σ)
variable {R : Type r}

-- The child must expose the `pgE` trigger and return immediately so that the
-- surrounding sandbox and bind rules can observe that intermediate shape.
example (k : key) (ktr : Any.t.{g} → itree (crisE.{g} σ) R) :
    ITree.bind
        (SB.sandbox (msk_true («Σ» := σ))
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (trigger (E := pgE.{g}) (F := crisE.{g} σ)
              Any.t.{g} (pgE.SGet k))))
        ktr =
      msim_sget_src k ktr := by
  _test_cProgNormS

example (k : key) (ktr : Any.t.{g} → itree (crisE.{g} σ) R) :
    ITree.bind
        (SB.sandbox (msk_true («Σ» := σ))
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (trigger (E := pgE.{g}) (F := crisE.{g} σ)
              Any.t.{g} (pgE.SGet k))))
        ktr =
      msim_sget_tgt k ktr := by
  _test_cProgNormT

end ProgramNormalization

section ProgramNormalizationNoProgress

universe g

variable {Γ : HRA.{g+2}} {σ : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp σ) α}
variable [subHG Γ σ] [invGS Γ σ α] [concGS σ]

example :
    SModTr.trans (Γ := Γ) (α := α) (β := β) (Std.ExtTreeMap.empty, false)
        (Sch.yield (E := crisE.{g+1} σ)) =
      SModTr.trans (Γ := Γ) (α := α) (β := β) (Std.ExtTreeMap.empty, false)
        (Sch.yield (E := crisE.{g+1} σ)) := by
  _test_cProgNormS_no_progress

end ProgramNormalizationNoProgress

end CRIS
