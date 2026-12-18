/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.ProofMode.HNormClasses
public meta import Lean.Elab.Tactic
public meta import CRIS.Lib.AList

@[expose] public section

/-! # Head normalization tactic

Lean port of `theories/proofmode/HNorm.v`.  The tactic follows the same
`HNormExpand` / `HNormContext` / `HNormReduce` / `HNormFinish` chain as the
Rocq implementation and constructs one equality proof for the normalized
head.

Rocq to Lean mapping:
* `simpl` → `hnormSimplify` at entry to each recursive call.
* `notypeclasses refine` followed by `tc_solve` → `hnormSynth` and the
  corresponding class projection (Expand, Context, Reduce, Finish).
* `HNormContextRes` → `mkCongrArg` followed by transitivity.
* `HNormReduceRes` → inspect the synthesized Boolean before recursing.
* `etransitivity`, `reflexivity` → `hnormTrans`, `hnormRefl` and `isDefEq`.
-/

namespace CRIS

open Lean Elab Tactic Meta

private structure HNormResult where
  term : Expr
  proof : Expr

private meta def hnormRefl (e : Expr) : MetaM Expr :=
  mkAppM ``Eq.refl #[e]

private meta def hnormTrans (p q : Expr) : MetaM Expr :=
  mkAppM ``Eq.trans #[p, q]

/-- Instance search for the `HNorm*` classes. Since Lean v4.36, metavariable
assignments are type-checked at `.implicit` transparency; the normalization
instances unify e.g. `Ret ?x` against values whose types agree only after
unfolding (`val_types_sem [Tint]` vs `Z`), so keep the previous check here. -/
private meta def hnormSynth (classType : Expr) : MetaM (Option Expr) :=
  withOptions (fun o => o.set `backward.isDefEq.respectTransparency.types false) <|
    synthInstance? classType

private meta def hnormTryClass
    (className projectionName : Name) (input : Expr) :
    TacticM (Option HNormResult) := do
  let start ← saveState
  try
    let inputType ← inferType input
    let outputType ← mkAppM ``outParam #[inputType]
    let output ← mkFreshExprMVar outputType
    let classType ← mkAppM className #[input, output]
    let some inst ← hnormSynth classType |
      start.restore
      return none
    let inst ← instantiateMVars inst
    let output ← instantiateMVars output
    if output.isMVar then
      start.restore
      return none
    let proof ← mkAppOptM projectionName
      #[none, some input, some output, some inst]
    return some { term := output, proof := proof }
  catch _ =>
    start.restore
    return none

private meta def hnormTryExpand (input : Expr) : TacticM (Option HNormResult) :=
  hnormTryClass ``HNormExpand ``HNormExpand.HNormExpand_equal input

private meta def hnormTryFinish (input : Expr) : TacticM (Option HNormResult) :=
  hnormTryClass ``HNormFinish ``HNormFinish.HNormFinish_equal input

private structure HNormContextMatch where
  K : Expr
  b : Expr
  proof : Expr

private meta def hnormTryContext (input : Expr) :
    TacticM (Option HNormContextMatch) := do
  let start ← saveState
  try
    let inputType ← inferType input
    let u ← mkFreshLevelMVar
    let B ← mkFreshExprMVar (mkSort (.succ u))
    let KBaseType ← mkArrow B inputType
    let KType ← mkAppM ``outParam #[KBaseType]
    let K ← mkFreshExprMVar KType
    let bType ← mkAppM ``outParam #[B]
    let b ← mkFreshExprMVar bType
    let classType ← mkAppM ``HNormContext #[input, K, b]
    let some inst ← hnormSynth classType |
      start.restore
      return none
    let inst ← instantiateMVars inst
    let K ← instantiateMVars K
    let b ← instantiateMVars b
    if K.isMVar || b.isMVar then
      start.restore
      return none
    let proof ← mkAppOptM ``HNormContext.HNormContext_equal
      #[none, none, some input, some K, some b, some inst]
    return some { K := K, b := b, proof := proof }
  catch _ =>
    start.restore
    return none

private structure HNormReduceMatch where
  term : Expr
  «continue» : Bool
  proof : Expr

private meta def hnormTryReduce (K a : Expr) :
    TacticM (Option HNormReduceMatch) := do
  let start ← saveState
  try
    let resultType ← inferType (mkApp K a)
    let bType ← mkAppM ``outParam #[resultType]
    let b ← mkFreshExprMVar bType
    let continueType ← mkAppM ``outParam #[mkConst ``Bool]
    let «continue» ← mkFreshExprMVar continueType
    let classType ← mkAppM ``HNormReduce #[K, a, b, «continue»]
    let some inst ← hnormSynth classType |
      start.restore
      return none
    let inst ← instantiateMVars inst
    let b ← instantiateMVars b
    let «continue» ← instantiateMVars «continue»
    if b.isMVar || «continue».isMVar then
      start.restore
      return none
    let continueValue ←
      if «continue».isConstOf ``Bool.true then
        pure true
      else if «continue».isConstOf ``Bool.false then
        pure false
      else
        start.restore
        return none
    let proof ← mkAppOptM ``HNormReduce.HNormReduce_equal
      #[none, none, some K, some a, some b, some «continue», some inst]
    return some { term := b, «continue» := continueValue, proof := proof }
  catch _ =>
    start.restore
    return none

/-- The initial `simpl` in Rocq’s `_hnorm_itr`.
With an empty simp set, Lean's simplifier performs precisely the recursive
beta/iota/zeta/projection reduction needed here without unfolding arbitrary
project definitions. -/
private meta def hnormSimplify (input : Expr) : TacticM HNormResult := do
  -- Typeclass-driven reduction can assign output metavariables that occur
  -- below the head of the term.  Rocq's initial `simpl` observes those
  -- assignments before reducing Boolean matches; make that substitution
  -- explicit before invoking Lean's simplifier as well.
  let input ← instantiateMVars input
  let ctx ← mkSimpContext (simpOnly := true)
  -- `bif` elaborates to the ordinary definition `cond`, but Lean's
  -- `simp only` builtins deliberately do not unfold it.  Rocq's `simpl`
  -- does reduce a Boolean match whose scrutinee is known, so add precisely
  -- those two definitional equations while keeping ITree constructors folded.
  let condTheorems ← ({} : SimpTheorems).addDeclToUnfold ``cond
  -- Rocq keeps these two heads transparent specifically so their concrete
  -- `Some`/`None` cases compute during `simpl` (see `HNorm.v`).
  let unwrapTheorems ← ({} : SimpTheorems).addDeclToUnfold ``unwrapUK
  let unwrapTheorems ← unwrapTheorems.addDeclToUnfold ``unwrapNK
  let unwrapTheorems ← unwrapTheorems.addDeclToUnfold ``impossibleU
  let unwrapTheorems ← unwrapTheorems.addDeclToUnfold ``impossibleN
  let unwrapTheorems ← unwrapTheorems.addDeclToUnfold ``itreeS.trigger
  let unwrapTheorems ← unwrapTheorems.addDeclToUnfold ``itreeS.ITree.trigger
  -- In the Rocq ITree implementation, binding a constructor reduces during
  -- this `simpl` call.  Lean's quotient-based ITree exposes the same three
  -- computational equations as theorems, so register exactly those rules
  -- locally without unfolding the internal PFunctor representation.
  let itreeTheorems ← ({} : SimpTheorems).addConst ``itreeS.bind_ret_l
  let itreeTheorems ← itreeTheorems.addConst ``itreeS.bind_tau
  let itreeTheorems ← itreeTheorems.addConst ``itreeS.bind_vis
  let ctx := ctx.setSimpTheorems
    (ctx.simpTheorems.push condTheorems |>.push unwrapTheorems |>.push itreeTheorems)
  let (result, _) ← Simp.main input ctx
    (methods := ← Simp.mkDefaultMethods)
  return {
    term := ← instantiateMVars result.expr
    proof := ← result.getProof
  }

/-- Fuel bounds recursion through user-supplied reduction instances. -/
private meta partial def hnormCore (input : Expr) (fuel : Nat := 128) :
    TacticM HNormResult := do
  if fuel = 0 then
    throwError "_hnorm_itr: normalization recursion exhausted its fuel"
  let simplified ← hnormSimplify input
  let expanded ←
    match ← hnormTryExpand simplified.term with
    -- Coq: try (notypeclasses refine (HNormExpand_apply _ _); [tc_solve|])
    | some result => pure { result with proof := ← hnormTrans simplified.proof result.proof }
    -- Coq: try falls through when expansion does not apply.
    | none => pure simplified
  let some context ← hnormTryContext expanded.term |
    return expanded
  -- Coq: | |- HNormContextRes ?K ?b ?b' ?rhs => econstructor
  let child ← hnormCore context.b (fuel - 1)
  let contextCongr ← mkCongrArg context.K child.proof
  let contextProof ← hnormTrans context.proof contextCongr
  let contextTerm := mkApp context.K child.term
  let some reduction ← hnormTryReduce context.K child.term |
    return {
      term := contextTerm
      proof := ← hnormTrans expanded.proof contextProof
    }
  let reduced ←
    -- Coq: | |- HNormReduceRes ?b true ?rhs => econstructor; _hnorm_itr
    if reduction.continue then
      hnormCore reduction.term (fuel - 1)
    -- Coq: | |- HNormReduceRes ?b false ?rhs => econstructor; reflexivity
    else
      pure { term := reduction.term, proof := ← hnormRefl reduction.term }
  let reductionProof ← hnormTrans reduction.proof reduced.proof
  return {
    term := reduced.term
    proof := ← hnormTrans expanded.proof
      (← hnormTrans contextProof reductionProof)
  }

private meta def hnormAssign (finish : Bool) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let target ← whnf target
    unless target.isAppOfArity ``Eq 3 do
      throwError "hnorm_itr: expected an equality goal, got{indentExpr target}"
    let args := target.getAppArgs
    let lhs := args[1]!
    let rhs := args[2]!
    let core ← hnormCore lhs
    let result ←
      if finish then
        -- `HNormReduce` can introduce a fresh quotient-based ITree bind.
        -- Realize its constructor equations before matching the finish head.
        let reduced ← hnormSimplify core.term
        let core := { reduced with proof := ← hnormTrans core.proof reduced.proof }
        match ← hnormTryFinish core.term with
        | some finished =>
            pure {
              term := finished.term
              proof := ← hnormTrans core.proof finished.proof
            }
        | none => pure core
      else
        pure core
    unless ← isDefEq result.term rhs do
      throwError "hnorm_itr: normalized term{indentExpr result.term}\ndoes not match{indentExpr rhs}"
    goal.assign (← instantiateMVars result.proof)
    replaceMainGoal []

elab "_hnorm_itr" : tactic =>
  hnormAssign false

elab "hnorm_itr" : tactic =>
  hnormAssign true

end CRIS
