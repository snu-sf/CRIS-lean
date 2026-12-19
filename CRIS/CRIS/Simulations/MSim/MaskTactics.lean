/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.IrisCompat.Std.SetSolver
public meta import Lean.Elab.Tactic

@[expose] public section

/-! # Mask side conditions

Rocq mapping for `msk_solve` in `TacticsCommon.v` and `solve_msk` in
`SchTactics.v`

* `assumption`, `clear` → `MVarId.assumption`, `MVarId.tryClearMany`.
* `cbn`, `ss` and `done` → `whnfD`, `whnfUntil`, splitting conjunctions,
  introducing quantified variables and testing reflexivity.
* `is_closed_term`, `vm_compute` → `hasFVar`/`hasMVar`, definitional reduction.
* `case_bool_decide` → `MVarId.byCases` and rewriting with
  `bool_decide_eq_true_2` or `bool_decide_eq_false_2`.
* `exfalso; set_solver+a` → `MVarId.exfalso` and Lean's `set_solver`.
  Run its `fast_done` and `set_unfold` steps separately for goals these
  close immediately, since later phases would have no target left.
-/

namespace CRIS

open Iris.Std Lean Meta Elab Tactic

public meta section

namespace Mask

def decision? (target : Expr) : Option Expr :=
  target.find? fun t => t.isAppOfArity ``bool_decide 2 && !t.hasLooseBVars

/-- Reduce masks inside a decision as well. The call filter puts the
enclosed mask in the second conjunct of its decision. Recursion follows
propositional connectives and the enclosed Boolean expressions. -/
partial def cbnExpr (e : Expr) : MetaM Expr := do
  if e.isAppOf ``And || e.isAppOf ``Or then
    return mkApp2 e.getAppFn (← cbnExpr e.appFn!.appArg!) (← cbnExpr e.appArg!)
  if let some (ty, lhs, rhs) := e.eq? then
    if ty.isConstOf ``Bool then
      return ← mkEq (← cbnExpr lhs) (← cbnExpr rhs)
    return e
  unless ← isDefEqGuarded (← inferType e) (mkConst ``Bool) do return e
  let e ← whnfHeadPred e (fun t => pure (decision? t).isNone)
  let_expr bool_decide p inst := e | return e
  return mkApp2 e.getAppFn (← cbnExpr p) inst

def cbn (goal : MVarId) : MetaM MVarId := goal.withContext do
  let target ← whnfD (← goal.getType)
  goal.change (← cbnExpr target)

def decideBranch (branch : ByCasesSubgoal) (lemmaName : Name) (test : Expr) :
    MetaM MVarId := branch.mvarId.withContext do
  let proof := mkAppN (mkConst lemmaName) (test.getAppArgs.push (mkFVar branch.fvarId))
  let goal := branch.mvarId
  let r ← goal.rewrite (← goal.getType) proof
  unless r.mvarIds.isEmpty do throwError "solve_msk: unexpected rewrite premises"
  goal.replaceTargetEq r.eNew r.eqProof

def caseBoolDecide (goal : MVarId) (test : Expr) : MetaM (MVarId × MVarId) := do
  let (pos, neg) ← goal.byCases test.appFn!.appArg! (← mkFreshUserName `hmsk)
  return (← decideBranch pos ``bool_decide_eq_true_2 test,
          ← decideBranch neg ``bool_decide_eq_false_2 test)

def solveSet (goal : MVarId) : TacticM Unit := goal.withContext do
  let rest ← getGoals
  setGoals [goal]
  withoutRecover do
    evalTactic (← `(tactic| first | fast_done | (set_unfold; done) | set_solver))
  unless (← getUnsolvedGoals).isEmpty do throwError "solve_msk: unresolved membership"
  setGoals rest

/-- Coq's `repeat case_bool_decide; set_solver`. Partial recursion removes
one decision at a time, branching on its two possible results. -/
partial def solveCases (goal : MVarId) : TacticM Unit := goal.withContext do
  if ← tryTactic goal.refl then return
  let some test := decision? (← goal.getType) | return ← solveSet goal
  let (pos, neg) ← caseBoolDecide goal test
  solveCases pos
  solveCases neg

def mskSolve (goal : MVarId) (p : Expr) : TacticM MVarId := goal.withContext do
  let target ← goal.getType
  -- Coq: tryif is_closed_term P then ... eval vm_compute in P ...
  if !p.hasFVar && !p.hasMVar then
    let p' ← whnfD p
    return ← goal.change (target.replace fun t => if t == p then some p' else none)
  -- Coq: else ... case_bool_decide ... [exfalso; set_solver+a|] || ... [|exfalso; ...]
  let some test := decision? target | return goal
  let saved ← saveState
  let (pos, neg) ← caseBoolDecide goal test
  if ← tryTactic (do solveSet (← pos.exfalso)) then return neg
  if ← tryTactic (do solveSet (← neg.exfalso)) then return pos
  -- Coq: || idtac
  saved.restore
  return goal

/-- `ss` opens products and quantifiers in `img_msk` and `tame_update_msk`.
Partial recursion follows the strictly smaller components of the mask. -/
partial def solveCore (goal : MVarId) (useContext : Bool) :
    TacticM (List MVarId) := goal.withContext do
  let goal ← cbn goal
  let target ← goal.getType
  if target.isConstOf ``True then
    goal.assign (mkConst ``True.intro)
    return []
  if target.isAppOf ``And then
    let subgoals ← goal.applyConst ``And.intro
    return (← subgoals.mapM (solveCore · useContext)).flatten
  if target.isForall then
    let (_, sub) ← goal.intro1P
    return ← solveCore sub useContext
  -- Coq: first [done | repeat case_bool_decide; set_solver]
  if ← tryTactic goal.refl then return []
  if !useContext then
    solveCases goal
    return []
  -- Coq: | |- context[bool_decide ?P] => try by msk_solve P
  let some test := decision? target |
    throwError "solve_msk: missing Boolean decision"
  let saved ← saveState
  if ← tryTactic (do
      let next ← mskSolve goal test.appFn!.appArg!
      next.refl) then return []
  saved.restore
  return [goal]

end Mask

elab "msk_solve " p:term : tactic => withMainContext do
  let prop ← elabTerm p (some (mkSort .zero))
  replaceMainGoal [← Mask.mskSolve (← getMainGoal) prop]

elab "solve_msk" : tactic => withMainContext do
  let goal ← getMainGoal
  -- Coq: first [ assumption
  if ← tryTactic goal.assumption then
    replaceMainGoal []
    return
  -- Coq: | solve [clear; cbn; first [done | repeat case_bool_decide; set_solver]]
  let saved ← saveState
  if ← tryTactic (do
      let cleared ← goal.tryClearMany (← getLCtx).getFVarIds
      discard <| Mask.solveCore cleared false) then
    replaceMainGoal []
    return
  saved.restore
  -- Coq: | try (clear; by ss); ss; cbn; match goal with ... ]
  -- The cleared reflexivity test has already been performed above.
  replaceMainGoal (← Mask.solveCore goal true)

end

end CRIS
