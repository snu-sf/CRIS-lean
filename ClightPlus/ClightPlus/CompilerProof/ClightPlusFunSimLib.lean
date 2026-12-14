/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusSkel
public import ClightPlus.Compiler.ClightPlusExprgen
public import ClightPlus.Compiler.ClightPlusFungen
public import ClightPlus.CompilerProof.STS2SmallStep
public import ClightPlus.Mem.ClightPlusMemI
public import ClightPlus.CompilerProof.ClightPlusMatchEnv
public import ClightPlus.CompilerProof.ClightPlusMatchStmt
public import ClightPlus.CompilerProof.ClightPlusLenvSim
public import ClightPlus.CompilerProof.ClightPlusSimLib
public meta import Lean.Elab.Tactic
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Function-simulation helper lemmas and tactics

Lean port of `compiler_proof/ClightPlusFunSimLib.v`.
-/

namespace ClightPlus

open CRIS itreeS Paco
open Iris BI Iris.Std
open Ctypes Clight Smallstep
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace SimAllTAC

open SimTAC

export SimTAC
  (get_tau get_take kill_by_ub get_choose get_ret pull_tau get_get get_put
    get_call)

/-!
Coq-to-Lean tactic mapping for the `SimAllTAC` block:

* The direct and applied `th !! 0` branches use `SimTAC.findLookupMatch?`;
  `eapply SimLEM.get_take/get_choose` uses `SimTAC.applyLookupRule` or the
  choose-specific continuation preparation below.
* `clear th H; intros; rename ...` uses `SimTAC.clearOldLookup`,
  `MVarId.intros`, and `MVarId.rename`.
* The quantified lookup introduced by `get_choose` is recognized by an
  explicit `.forallE`/equality/lookup expression match.
* `pfold; econs; eapply sim_noevent_tgt` and
  `pfold; econs; eapply sim_progress; right` use `pfold`,
  `_sim._sim_intro`, and the identically named `sim_def` constructors.
* Coq `inv` uses Lean constructor elimination (`cases`) followed by explicit
  equality substitution; `et` uses `solve_by_elim`.
* Coq `rewrite -> H in *` uses `rw [H] at *`.  The following `clarify` work is
  reproduced by the local equality-substitution/injection loop rather than a
  blanket simplifier.
* `context G [P]` uses structural `Expr` occurrence testing, and its inner
  `forall _, _` guard is an explicit root `.forallE` match.
* `revert`, `intros`, `hexploit`, and `des` use `MVarId.revert`,
  `MVarId.introN`, `have`, and `rcases`, respectively.
-/

public meta section

open Lean Elab Tactic Meta

def forallAppliedLookupThread? (type : Expr) : MetaM (Option FVarId) := do
  match type.consumeMData with
  -- Coq: H0 : forall _, (?th0 _) !! 0 = _
  | .forallE _ _ body _ =>
      let some container ← lookupContainerFromType? body | return none
      return lookupThread? .applied container
  | _ => return none

def findForallAppliedLookupHyp? : TacticM (Option LookupHyp) :=
    withMainContext do
  for hypId in (← getLCtx).getFVarIds.reverse do
    let decl := (← getLCtx).getFVar! (mkFVar hypId)
    unless decl.isImplementationDetail do
      let some hyp := SimTAC.localIdent? decl | continue
      let type ← instantiateMVars decl.type
      let some threadId ← forallAppliedLookupThread? type | continue
      let threadDecl := (← getLCtx).getFVar! (mkFVar threadId)
      let some thread := SimTAC.localIdent? threadDecl | continue
      return some { hypId, hyp, threadId, thread }
  return none

def prepareChooseIntroGoal (goal : MVarId) (info : LookupHyp) :
    TacticM (List MVarId) := do
  let goal ← clearOldLookup goal info
  let (_, goal) ← goal.withContext goal.intros
  setGoals [goal]
  match ← findForallAppliedLookupHyp? with
  -- Coq: H0 : forall _, (?th0 _) !! 0 = _ |- _ =>
  --       rename H0 into H, th0 into th
  | some fresh =>
      let goal ← getMainGoal
      let goal ← goal.rename fresh.hypId `H
      let goal ← goal.rename fresh.threadId `th
      replaceMainGoal [goal]
  | none =>
      throwError "get_choose: no freshly introduced quantified lookup"
  getUnsolvedGoals

def applyChooseLookupRule (applyTac : TSyntax `tactic) (info : LookupHyp) :
    TacticM Unit := do
  let current ← getUnsolvedGoals
  let main :: rest := current | throwError "get_choose: no goals"
  setGoals [main]
  evalTactic applyTac
  let generated ← getUnsolvedGoals
  let generated ← dischargeRuleGoals generated info.hyp .lookupOnly true
  let mut prepared := []
  for goal in generated do
    prepared := prepared ++ (← prepareChooseIntroGoal goal info)
  setGoals (prepared ++ rest)

/-- Lean counterpart of `SimAllTAC.get_take`. -/
elab "get_take" : tactic => do
  let L ← getSimSemantics
  let L ← Term.exprToSyntax L
  match ← findLookupMatch? with
  -- Coq: | H : ?th !! 0 = _ |- context [paco4 (_sim ?L')] => ...
  | some (.direct info) =>
      let H := info.hyp
      applyLookupRule
        (← `(tactic| eapply SimLEM.get_take
          (L := $L:term) (TH := $H:ident))) info
        .lookupOnly true .none true
  -- Coq: | H : (?th _) !! 0 = _ |- context [paco4 (_sim ?L')] => ...
  | some (.applied info) =>
      let H := info.hyp
      applyLookupRule
        (← `(tactic| eapply SimLEM.get_take
          (L := $L:term) (TH := $H:ident))) info
        .lookupOnly true .none true
  | none => throwError "get_take: no thread-zero lookup hypothesis"

/-- Lean counterpart of `SimAllTAC.get_choose`. -/
elab "get_choose" : tactic => do
  let L ← getSimSemantics
  let L ← Term.exprToSyntax L
  match ← findLookupMatch? with
  -- Coq: | H : ?th !! 0 = _ |- context [paco4 (_sim ?L')] => ...
  | some (.direct info) =>
      let H := info.hyp
      applyChooseLookupRule
        (← `(tactic| eapply SimLEM.get_choose
          (L := $L:term) (TH := $H:ident))) info
  -- Coq: | H : (?th _) !! 0 = _ |- context [paco4 (_sim ?L')] => ...
  | some (.applied info) =>
      let H := info.hyp
      applyChooseLookupRule
        (← `(tactic| eapply SimLEM.get_choose
          (L := $L:term) (TH := $H:ident))) info
  | none => throwError "get_choose: no thread-zero lookup hypothesis"

/-- Lean counterpart of `SimAllTAC.tgtstep`. -/
macro "tgtstep" : tactic =>
  `(tactic|
    (try pfold
     apply _sim._sim_intro
     apply sim_def.sim_noevent_tgt
     · intro tr st_tgt' H
       cases H <;> solve_by_elim
     · eapply Exists.intro
       eapply Exists.intro
       constructor
     intro st_tgt' H
     cases H <;> try simp only))

def isFourArgumentRelationType (type : Expr) : Bool :=
  match type.consumeMData with
  -- Coq: r : bool -> bool -> itree coreE Any.t -> state -> Prop
  | .forallE _ d0 b0 _ =>
      if !d0.consumeMData.isConstOf ``Bool then false else
      match b0.consumeMData with
      | .forallE _ d1 b1 _ =>
          if !d1.consumeMData.isConstOf ``Bool then false else
          match b1.consumeMData with
          | .forallE _ _ b2 _ =>
              match b2.consumeMData with
              | .forallE _ _ result _ => result.consumeMData.isProp
              | _ => false
          | _ => false
      | _ => false
  | _ => false

partial def containsFourArgumentApplication (relationId : FVarId)
    (e : Expr) : Bool :=
  let e := e.consumeMData
  let here :=
    e.getAppFn.consumeMData == mkFVar relationId && e.getAppNumArgs ≥ 4
  if here then true else
    match e with
    | .app f a =>
        containsFourArgumentApplication relationId f ||
          containsFourArgumentApplication relationId a
    | .lam _ d b _ | .forallE _ d b _ =>
        containsFourArgumentApplication relationId d ||
          containsFourArgumentApplication relationId b
    | .letE _ t v b _ =>
        containsFourArgumentApplication relationId t ||
          containsFourArgumentApplication relationId v ||
          containsFourArgumentApplication relationId b
    | .proj _ _ b | .mdata _ b =>
        containsFourArgumentApplication relationId b
    | _ => false

def findEndsimHyp? : TacticM (Option Ident) := withMainContext do
  let lctx ← getLCtx
  for relationId in lctx.getFVarIds.reverse do
    let relationDecl := lctx.getFVar! (mkFVar relationId)
    unless relationDecl.isImplementationDetail do
      let relationType ← instantiateMVars relationDecl.type
      if isFourArgumentRelationType relationType then
        for hypId in lctx.getFVarIds.reverse do
          if hypId != relationId then
            let hypDecl := lctx.getFVar! (mkFVar hypId)
            unless hypDecl.isImplementationDetail do
              let some hyp := SimTAC.localIdent? hypDecl | continue
              let hypType ← instantiateMVars hypDecl.type
              if containsFourArgumentApplication relationId hypType then
                -- Coq inner branch: H : context G [r _ _ _ _] |- _
                return some hyp
  return none

/-- Lean counterpart of `SimAllTAC.endsim`. -/
elab "endsim" : tactic => do
  evalTactic (← `(tactic|
    (try pfold
     apply _sim._sim_intro
     apply sim_def.sim_progress
     right)))
  match ← findEndsimHyp? with
  -- Coq outer branch: r : bool -> bool -> itree coreE Any.t -> state -> Prop
  -- Coq inner branch: H : context G [r _ _ _ _] |- _
  | some H =>
      evalTactic (← `(tactic|
        (eapply $H:ident <;> constructor <;> solve_by_elim)))
  | none =>
      throwError "endsim: no hypothesis containing the simulation relation"

structure EqualityHyp where
  hypId : FVarId
  hyp : Ident
  lhs : Expr
  rhs : Expr

def findEqualityHyp? (nonreflexiveOnly : Bool := false) :
    TacticM (Option EqualityHyp) := withMainContext do
  for hypId in (← getLCtx).getFVarIds.reverse do
    let decl := (← getLCtx).getFVar! (mkFVar hypId)
    unless decl.isImplementationDetail do
      let some hyp := SimTAC.localIdent? decl | continue
      let type ← instantiateMVars decl.type
      let some (lhs, rhs) := SimTAC.eqSides? type | continue
      if nonreflexiveOnly && (← isDefEq lhs rhs) then continue
      -- Coq: H : _ = _ |- _
      return some { hypId, hyp, lhs, rhs }
  return none

def sameAppliedHead (lhs rhs : Expr) : Bool :=
  let lhs := lhs.consumeMData
  let rhs := rhs.consumeMData
  let lhsArgs := lhs.getAppNumArgs
  let rhsArgs := rhs.getAppNumArgs
  1 ≤ lhsArgs && lhsArgs = rhsArgs && lhsArgs ≤ 7 &&
    lhs.getAppFn.consumeMData == rhs.getAppFn.consumeMData

def findInjectiveEqualityHyp? : TacticM (Option EqualityHyp) :=
    withMainContext do
  for hypId in (← getLCtx).getFVarIds.reverse do
    let decl := (← getLCtx).getFVar! (mkFVar hypId)
    unless decl.isImplementationDetail do
      let some hyp := SimTAC.localIdent? decl | continue
      let type ← instantiateMVars decl.type
      let some (lhs, rhs) := SimTAC.eqSides? type | continue
      if sameAppliedHead lhs rhs then
        -- Coq `clarify`: H : ?f _ ... = ?f _ ... (arities one--seven).
        return some { hypId, hyp, lhs, rhs }
  return none

def runBasicClarify : TacticM Unit := do
  evalTactic (← `(tactic|
    (try subst_vars
     try contradiction
     try rfl)))

partial def clarifyInjectionCore : Nat → TacticM Unit
  | 0 => throwError "rewriter: equality-injection recursion limit reached"
  | fuel + 1 => do
      runBasicClarify
      if (← getUnsolvedGoals).isEmpty then return
      match ← findInjectiveEqualityHyp? with
      | some info =>
          let H := info.hyp
          let saved ← saveState
          try
            evalTactic (← `(tactic|
              (injection $H:ident <;> try clear $H:ident)))
            let goals ← getUnsolvedGoals
            let mut remaining := []
            for goal in goals do
              setGoals [goal]
              clarifyInjectionCore fuel
              remaining := remaining ++ (← getUnsolvedGoals)
            setGoals remaining
          catch _ =>
            saved.restore
      | none => pure ()

def tryRewriteEquality : TacticM Bool := do
  match ← findEqualityHyp? true with
  | some info =>
      let H := info.hyp
      let saved ← saveState
      try
        -- Rocq's `in *` rewrites every other hypothesis and the conclusion,
        -- while retaining the equation being used as the rewrite rule.
        let hypIds := (← getLCtx).getFVarIds
        for hypId in hypIds do
          if hypId != info.hypId then
            let decl := (← getLCtx).getFVar! (mkFVar hypId)
            unless decl.isImplementationDetail do
              if let some hyp := SimTAC.localIdent? decl then
                evalTactic (← `(tactic| try rw [$H:ident] at $hyp:ident))
        evalTactic (← `(tactic| try rw [$H:ident]))
        return true
      catch _ =>
        -- Coq wraps its single match-goal rewrite in `try`.
        saved.restore
        return false
  | none => return false

/-- Lean counterpart of `SimAllTAC.rewriter`. -/
elab "rewriter" : tactic => do
  let _ ← tryRewriteEquality
  clarifyInjectionCore 64

partial def repeatRewriterOnMain : Nat → TacticM Unit
  | 0 => throwError "rewriter: repetition limit reached"
  | fuel + 1 => do
      let progressed ← tryRewriteEquality
      clarifyInjectionCore 64
      if (← getUnsolvedGoals).isEmpty then return
      if progressed then repeatRewriterOnMain fuel else return

def repeatRewriterAllGoals (fuel : Nat := 128) : TacticM Unit := do
  let goals ← getUnsolvedGoals
  let mut remaining := []
  for goal in goals do
    setGoals [goal]
    repeatRewriterOnMain fuel
    remaining := remaining ++ (← getUnsolvedGoals)
  setGoals remaining

partial def containsPattern (pattern e : Expr) : Bool :=
  let pattern := pattern.consumeMData
  let e := e.consumeMData
  if pattern == e then true else
    match e with
    | .app f a => containsPattern pattern f || containsPattern pattern a
    | .lam _ d b _ | .forallE _ d b _ =>
        containsPattern pattern d || containsPattern pattern b
    | .letE _ t v b _ =>
        containsPattern pattern t || containsPattern pattern v ||
          containsPattern pattern b
    | .proj _ _ b | .mdata _ b => containsPattern pattern b
    | _ => false

structure PredicateHyp where
  hypId : FVarId
  hyp : Ident

def findPredicateHyp? (pattern : Expr) : TacticM (Option PredicateHyp) :=
    withMainContext do
  for hypId in (← getLCtx).getFVarIds.reverse do
    let decl := (← getLCtx).getFVar! (mkFVar hypId)
    unless decl.isImplementationDetail do
      let some hyp := SimTAC.localIdent? decl | continue
      let type ← instantiateMVars decl.type
      if containsPattern pattern type then
        match type.consumeMData with
        -- Coq inner `lazymatch`: | forall _, _ => fail
        | .forallE _ _ _ _ => continue
        -- Coq inner `lazymatch`: | _ => inv H
        | _ => return some { hypId, hyp }
  return none

partial def invertPredicateOnMain (pattern : Expr) : Nat → TacticM Unit
  | 0 => throwError "inv_pred: inversion recursion limit reached"
  | fuel + 1 => do
      match ← findPredicateHyp? pattern with
      -- Coq outer branch: H : context G [P] |- _
      | some info =>
          let H := info.hyp
          evalTactic (← `(tactic| cases $H:ident <;> subst_vars))
          let goals ← getUnsolvedGoals
          let mut remaining := []
          for goal in goals do
            setGoals [goal]
            invertPredicateOnMain pattern fuel
            remaining := remaining ++ (← getUnsolvedGoals)
          setGoals remaining
      | none => pure ()

syntax (name := invPredSyntax) "inv_pred " term : tactic

/-- Lean counterpart of `SimAllTAC.inv_pred`. -/
elab_rules : tactic
  | `(tactic| inv_pred $P:term) => do
      let pattern ← instantiateMVars (← elabTerm P none)
      invertPredicateOnMain pattern 128
      repeatRewriterAllGoals

syntax (name := invPredSafeSyntax) "inv_pred_safe " term : tactic

/-- Lean counterpart of `SimAllTAC.inv_pred_safe`. -/
elab_rules : tactic
  | `(tactic| inv_pred_safe $P:term) => do
      let saved ← saveState
      try
        let pattern ← instantiateMVars (← elabTerm P none)
        match ← findPredicateHyp? pattern with
        -- Coq outer branch: H : context G [P] |- _
        | some info =>
            let H := info.hyp
            evalTactic (← `(tactic| cases $H:ident <;> subst_vars))
            repeatRewriterAllGoals
            unless (← getUnsolvedGoals).isEmpty do
              throwError "inv_pred_safe: inversion did not solve the goal"
        | none => throwError "inv_pred_safe: no matching hypothesis"
      catch ex =>
        saved.restore
        throw ex

partial def revertPredicateHyps (pattern : Expr) : Nat → TacticM Unit
  | 0 => throwError "determ: hypothesis-reversion limit reached"
  | fuel + 1 => do
      match ← findPredicateHyp? pattern with
      -- Coq: H : context G [P] |- _ (with the same `forall` exclusion)
      | some info =>
          let H := info.hyp
          evalTactic (← `(tactic| revert $H:ident))
          revertPredicateHyps pattern fuel
      | none => pure ()

inductive LogicalHypShape where
  | exists
  | and
  | iff
  | or

def logicalHypShape? (type : Expr) : Option LogicalHypShape :=
  let head := type.consumeMData.getAppFn.constName?
  -- Coq `des1` logical branches, in source order after its `NW` branches.
  if head == some ``Exists then some .exists
  else if head == some ``And then some .and
  else if head == some ``Iff then some .iff
  else if head == some ``Or then some .or
  else none

def findLogicalHyp? : TacticM (Option (Ident × LogicalHypShape)) :=
    withMainContext do
  for hypId in (← getLCtx).getFVarIds.reverse do
    let decl := (← getLCtx).getFVar! (mkFVar hypId)
    unless decl.isImplementationDetail do
      let some hyp := SimTAC.localIdent? decl | continue
      let type ← instantiateMVars decl.type
      if let some shape := logicalHypShape? type then
        return some (hyp, shape)
  return none

partial def destructLogicalHypsOnMain : Nat → TacticM Unit
  | 0 => throwError "determ: logical-decomposition limit reached"
  | fuel + 1 => do
      match ← findLogicalHyp? with
      -- Coq: H : exists x, ?p |- _
      | some (H, .exists) =>
          evalTactic (← `(tactic| cases $H:ident))
          let goals ← getUnsolvedGoals
          let mut remaining := []
          for goal in goals do
            setGoals [goal]
            destructLogicalHypsOnMain fuel
            remaining := remaining ++ (← getUnsolvedGoals)
          setGoals remaining
      -- Coq: H : ?p /\ ?q |- _
      | some (H, .and) =>
          evalTactic (← `(tactic| cases $H:ident))
          let goals ← getUnsolvedGoals
          let mut remaining := []
          for goal in goals do
            setGoals [goal]
            destructLogicalHypsOnMain fuel
            remaining := remaining ++ (← getUnsolvedGoals)
          setGoals remaining
      -- Coq: H : ?p <-> ?q |- _
      | some (H, .iff) =>
          evalTactic (← `(tactic| cases $H:ident))
          let goals ← getUnsolvedGoals
          let mut remaining := []
          for goal in goals do
            setGoals [goal]
            destructLogicalHypsOnMain fuel
            remaining := remaining ++ (← getUnsolvedGoals)
          setGoals remaining
      -- Coq: H : ?p \/ ?q |- _
      | some (H, .or) =>
          evalTactic (← `(tactic| cases $H:ident))
          let goals ← getUnsolvedGoals
          let mut remaining := []
          for goal in goals do
            setGoals [goal]
            destructLogicalHypsOnMain fuel
            remaining := remaining ++ (← getUnsolvedGoals)
          setGoals remaining
      | none => pure ()

def specializeDeterminismLemma (lemmaSyntax : Term)
    (X1 X2 : FVarId) : TacticM Unit := withMainContext do
  let lemmaExpr ← instantiateMVars (← elabTerm lemmaSyntax none)
  let lemmaType ← inferType lemmaExpr
  let ⟨params, _, resultType⟩ ← forallMetaTelescopeReducing lemmaType
  let mut proofParams : Array Expr := #[]
  for param in params do
    if ← isProp (← inferType param) then
      proofParams := proofParams.push param
  unless proofParams.size ≥ 2 do
    throwError "determ: the lemma has fewer than two proof premises"
  let p1 := proofParams[proofParams.size - 2]!
  let p2 := proofParams[proofParams.size - 1]!
  let x1 := mkFVar X1
  let x2 := mkFVar X2
  unless ← isDefEq (← inferType p1) (← inferType x1) do
    throwError "determ: the first selected hypothesis does not fit the lemma"
  p1.mvarId!.assign x1
  unless ← isDefEq (← inferType p2) (← inferType x2) do
    throwError "determ: the second selected hypothesis does not fit the lemma"
  p2.mvarId!.assign x2
  let resultProof ← instantiateMVars (mkAppN lemmaExpr params)
  let resultType ← instantiateMVars resultType
  let proofType ← inferType resultProof
  unless ← isDefEq proofType resultType do
    throwError "determ: failed to specialize the determinism lemma"
  let goal ← getMainGoal
  let resultName ← mkFreshUserName `X
  let (_resultId, goal) ← goal.note resultName resultProof (some resultType)
  replaceMainGoal [goal]

syntax (name := determSyntax) "determ " ident ident : tactic

/-- Lean counterpart of `SimAllTAC.determ`. -/
elab_rules : tactic
  | `(tactic| determ $LEMMA:ident $P:ident) => do
      let lemmaSyntax : Term := ⟨LEMMA.raw⟩
      let patternSyntax : Term := ⟨P.raw⟩
      let pattern ← instantiateMVars (← elabTerm patternSyntax none)
      revertPredicateHyps pattern 128
      let goal ← getMainGoal
      let (introduced, goal) ← goal.withContext <| goal.introN 2 [`X, `X]
      unless introduced.size == 2 do
        throwError "determ: expected exactly two matching hypotheses"
      replaceMainGoal [goal]
      specializeDeterminismLemma lemmaSyntax introduced[0]! introduced[1]!
      destructLogicalHypsOnMain 128
      repeatRewriterAllGoals

end

end SimAllTAC

section DETERM

open SimAllTAC

private theorem deref_loc_determ (ty : Ctypes.type) (m : mem) (vp v0 v1 : val)
    (DEREF0 : deref_loc ty m vp v0) (DEREF1 : deref_loc ty m vp v1) :
    v0 = v1 := by
  cases DEREF0 with
  | deref_loc_value chunk0 v0 MODE0 LOAD0 =>
      cases DEREF1 with
      | deref_loc_value chunk1 v1 MODE1 LOAD1 =>
          have HCHUNK : chunk0 = chunk1 := by
            exact Ctypes.mode.By_value.inj (MODE0.symm.trans MODE1)
          subst chunk1
          exact Option.some.inj (LOAD0.symm.trans LOAD1)
      | deref_loc_reference MODE1 =>
          have H := MODE0.symm.trans MODE1
          cases H
      | deref_loc_copy MODE1 =>
          have H := MODE0.symm.trans MODE1
          cases H
  | deref_loc_reference MODE0 =>
      cases DEREF1 with
      | deref_loc_value chunk1 v1 MODE1 LOAD1 =>
          have H := MODE0.symm.trans MODE1
          cases H
      | deref_loc_reference MODE1 => rfl
      | deref_loc_copy MODE1 =>
          have H := MODE0.symm.trans MODE1
          cases H
  | deref_loc_copy MODE0 =>
      cases DEREF1 with
      | deref_loc_value chunk1 v1 MODE1 LOAD1 =>
          have H := MODE0.symm.trans MODE1
          cases H
      | deref_loc_reference MODE1 =>
          have H := MODE0.symm.trans MODE1
          cases H
      | deref_loc_copy MODE1 => rfl

@[rocq_alias Clight_eval_determ]
theorem Clight_eval_determ (a : Clight.expr) (ge : Clight.genv)
    (e : Clight.env) (le : Clight.temp_env) (m : mem) :
    (∀ v0 v1,
      eval_expr ge e le m a v0 →
      eval_expr ge e le m a v1 → v0 = v1) ∧
    (∀ vp0 vp1,
      eval_lvalue ge e le m a vp0 →
      eval_lvalue ge e le m a vp1 → vp0 = vp1) := by
  induction a with
  | Econst_int i ty =>
      constructor
      · intro v0 v1 EXPR0 EXPR1
        cases EXPR0 with
        | eval_Econst_int =>
            cases EXPR1 with
            | eval_Econst_int => rfl
            | eval_Elvalue a v lv EVAL DEREF => cases EVAL
        | eval_Elvalue a v lv EVAL DEREF => cases EVAL
      · intro vp0 vp1 EXPR0
        cases EXPR0
  | Econst_float f ty =>
      constructor
      · intro v0 v1 EXPR0 EXPR1
        cases EXPR0 with
        | eval_Econst_float =>
            cases EXPR1 with
            | eval_Econst_float => rfl
            | eval_Elvalue a v lv EVAL DEREF => cases EVAL
        | eval_Elvalue a v lv EVAL DEREF => cases EVAL
      · intro vp0 vp1 EXPR0
        cases EXPR0
  | Econst_single f ty =>
      constructor
      · intro v0 v1 EXPR0 EXPR1
        cases EXPR0 with
        | eval_Econst_single =>
            cases EXPR1 with
            | eval_Econst_single => rfl
            | eval_Elvalue a v lv EVAL DEREF => cases EVAL
        | eval_Elvalue a v lv EVAL DEREF => cases EVAL
      · intro vp0 vp1 EXPR0
        cases EXPR0
  | Econst_long i ty =>
      constructor
      · intro v0 v1 EXPR0 EXPR1
        cases EXPR0 with
        | eval_Econst_long =>
            cases EXPR1 with
            | eval_Econst_long => rfl
            | eval_Elvalue a v lv EVAL DEREF => cases EVAL
        | eval_Elvalue a v lv EVAL DEREF => cases EVAL
      · intro vp0 vp1 EXPR0
        cases EXPR0
  | Evar id ty =>
      have HLV : ∀ vp0 vp1,
          eval_lvalue ge e le m (Evar id ty) vp0 →
          eval_lvalue ge e le m (Evar id ty) vp1 → vp0 = vp1 := by
        intro vp0 vp1 LVALUE0 LVALUE1
        cases LVALUE0 with
        | eval_Evar_local id l0 ty GET0 =>
            cases LVALUE1 with
            | eval_Evar_local id l1 ty GET1 =>
                have HPAIR : (l0, ty) = (l1, ty) :=
                  Option.some.inj (GET0.symm.trans GET1)
                have HBLK : l0 = l1 := congrArg Prod.fst HPAIR
                subst l1
                rfl
            | eval_Evar_global id l1 ty NONE1 FIND1 =>
                rw [NONE1] at GET0
                contradiction
        | eval_Evar_global id l0 ty NONE0 FIND0 =>
            cases LVALUE1 with
            | eval_Evar_local id l1 ty GET1 =>
                rw [NONE0] at GET1
                contradiction
            | eval_Evar_global id l1 ty NONE1 FIND1 =>
                have HBLK : l0 = l1 :=
                  Option.some.inj (FIND0.symm.trans FIND1)
                subst l1
                rfl
      constructor
      · intro v0 v1 EXPR0 EXPR1
        cases EXPR0 with
        | eval_Elvalue a v0 lv0 LVALUE0 DEREF0 =>
            cases EXPR1 with
            | eval_Elvalue a v1 lv1 LVALUE1 DEREF1 =>
                have HADDR : lv0 = lv1 := HLV lv0 lv1 LVALUE0 LVALUE1
                subst lv1
                exact deref_loc_determ ty m lv0 v0 v1 DEREF0 DEREF1
      · exact HLV
  | Etempvar id ty =>
      constructor
      · intro v0 v1 EXPR0 EXPR1
        cases EXPR0 with
        | eval_Etempvar id ty v GET0 =>
            cases EXPR1 with
            | eval_Etempvar id ty v GET1 =>
                exact Option.some.inj (GET0.symm.trans GET1)
            | eval_Elvalue a v lv EVAL DEREF => cases EVAL
        | eval_Elvalue a v lv EVAL DEREF => cases EVAL
      · intro vp0 vp1 EXPR0
        cases EXPR0
  | Ederef a ty IH =>
      constructor
      · intro v0 v1 EXPR0 EXPR1
        cases EXPR0 with
        | eval_Elvalue a v0 lv0 LVALUE0 DEREF0 =>
            cases EXPR1 with
            | eval_Elvalue a v1 lv1 LVALUE1 DEREF1 =>
                cases LVALUE0 with
                | eval_Ederef a ty lv0 EVAL0 PTR0 =>
                    cases LVALUE1 with
                    | eval_Ederef a ty lv1 EVAL1 PTR1 =>
                        have HLV : lv0 = lv1 :=
                          IH.1 lv0 lv1 EVAL0 EVAL1
                        subst lv1
                        exact deref_loc_determ ty m lv0 v0 v1
                          DEREF0 DEREF1
      · intro vp0 vp1 EXPR0 EXPR1
        cases EXPR0 with
        | eval_Ederef a ty vp0 EVAL0 PTR0 =>
            cases EXPR1 with
            | eval_Ederef a ty vp1 EVAL1 PTR1 =>
                exact IH.1 vp0 vp1 EVAL0 EVAL1
  | Eaddrof a ty IH =>
      constructor
      · intro v0 v1 EXPR0 EXPR1
        cases EXPR0 with
        | eval_Eaddrof a ty v0 EVAL0 =>
            cases EXPR1 with
            | eval_Eaddrof a ty v1 EVAL1 =>
                exact IH.2 v0 v1 EVAL0 EVAL1
            | eval_Elvalue a v lv EVAL DEREF => cases EVAL
        | eval_Elvalue a v lv EVAL DEREF => cases EVAL
      · intro vp0 vp1 EXPR0
        cases EXPR0
  | Eunop op a ty IH =>
      constructor
      · intro v0 v1 EXPR0 EXPR1
        cases EXPR0 with
        | eval_Eunop op a ty va0 v0 EVAL0 SEM0 =>
            cases EXPR1 with
            | eval_Eunop op a ty va1 v1 EVAL1 SEM1 =>
                have HVA : va0 = va1 := IH.1 va0 va1 EVAL0 EVAL1
                subst va1
                exact Option.some.inj (SEM0.symm.trans SEM1)
            | eval_Elvalue a v lv EVAL DEREF => cases EVAL
        | eval_Elvalue a v lv EVAL DEREF => cases EVAL
      · intro vp0 vp1 EXPR0
        cases EXPR0
  | Ebinop op a1 a2 ty IH1 IH2 =>
      constructor
      · intro v0 v1 EXPR0 EXPR1
        cases EXPR0 with
        | eval_Ebinop op a1 a2 ty va0 vb0 v0 EVALA0 EVALB0 SEM0 =>
            cases EXPR1 with
            | eval_Ebinop op a1 a2 ty va1 vb1 v1 EVALA1 EVALB1 SEM1 =>
                have HVA : va0 = va1 := IH1.1 va0 va1 EVALA0 EVALA1
                have HVB : vb0 = vb1 := IH2.1 vb0 vb1 EVALB0 EVALB1
                subst va1
                subst vb1
                exact Option.some.inj (SEM0.symm.trans SEM1)
            | eval_Elvalue a v lv EVAL DEREF => cases EVAL
        | eval_Elvalue a v lv EVAL DEREF => cases EVAL
      · intro vp0 vp1 EXPR0
        cases EXPR0
  | Ecast a ty IH =>
      constructor
      · intro v0 v1 EXPR0 EXPR1
        cases EXPR0 with
        | eval_Ecast a ty va0 v0 EVAL0 SEM0 =>
            cases EXPR1 with
            | eval_Ecast a ty va1 v1 EVAL1 SEM1 =>
                have HVA : va0 = va1 := IH.1 va0 va1 EVAL0 EVAL1
                subst va1
                exact Option.some.inj (SEM0.symm.trans SEM1)
            | eval_Elvalue a v lv EVAL DEREF => cases EVAL
        | eval_Elvalue a v lv EVAL DEREF => cases EVAL
      · intro vp0 vp1 EXPR0
        cases EXPR0
  | Efield a id ty IH =>
      have HLV : ∀ vp0 vp1,
          eval_lvalue ge e le m (Efield a id ty) vp0 →
          eval_lvalue ge e le m (Efield a id ty) vp1 → vp0 = vp1 := by
        intro vp0 vp1 LVALUE0 LVALUE1
        cases LVALUE0 with
        | eval_Efield_struct a i ty sid0 co0 att0 delta0 va0 vp0
            EVAL0 PTR0 TYPE0 COMP0 FIELD0 VALUE0 =>
            cases LVALUE1 with
            | eval_Efield_struct a i ty sid1 co1 att1 delta1 va1 vp1
                EVAL1 PTR1 TYPE1 COMP1 FIELD1 VALUE1 =>
                have HTYPE := TYPE0.symm.trans TYPE1
                injection HTYPE with HSID HATT
                subst sid1
                subst att1
                have HCO : co0 = co1 :=
                  Option.some.inj (COMP0.symm.trans COMP1)
                subst co1
                have HDELTA : delta0 = delta1 := by
                  exact Errors.res.OK.inj (FIELD0.symm.trans FIELD1)
                subst delta1
                have HVA : va0 = va1 := IH.1 va0 va1 EVAL0 EVAL1
                subst va1
                exact VALUE0.trans VALUE1.symm
            | eval_Efield_union a i ty sid1 co1 att1 va1
                EVAL1 PTR1 TYPE1 COMP1 =>
                rw [TYPE0] at TYPE1
                cases TYPE1
        | eval_Efield_union a i ty sid0 co0 att0 va0
            EVAL0 PTR0 TYPE0 COMP0 =>
            cases LVALUE1 with
            | eval_Efield_struct a i ty sid1 co1 att1 delta1 va1 vp1
                EVAL1 PTR1 TYPE1 COMP1 FIELD1 VALUE1 =>
                rw [TYPE0] at TYPE1
                cases TYPE1
            | eval_Efield_union a i ty sid1 co1 att1 va1
                EVAL1 PTR1 TYPE1 COMP1 =>
                exact IH.1 vp0 vp1 EVAL0 EVAL1
      constructor
      · intro v0 v1 EXPR0 EXPR1
        cases EXPR0 with
        | eval_Elvalue a v0 lv0 LVALUE0 DEREF0 =>
            cases EXPR1 with
            | eval_Elvalue a v1 lv1 LVALUE1 DEREF1 =>
                have HADDR : lv0 = lv1 := HLV lv0 lv1 LVALUE0 LVALUE1
                subst lv1
                exact deref_loc_determ ty m lv0 v0 v1 DEREF0 DEREF1
      · exact HLV
  | Esizeof ty szty =>
      constructor
      · intro v0 v1 EXPR0 EXPR1
        cases EXPR0 with
        | eval_Esizeof =>
            cases EXPR1 with
            | eval_Esizeof => rfl
            | eval_Elvalue a v lv EVAL DEREF => cases EVAL
        | eval_Elvalue a v lv EVAL DEREF => cases EVAL
      · intro vp0 vp1 EXPR0
        cases EXPR0
  | Ealignof ty alty =>
      constructor
      · intro v0 v1 EXPR0 EXPR1
        cases EXPR0 with
        | eval_Ealignof =>
            cases EXPR1 with
            | eval_Ealignof => rfl
            | eval_Elvalue a v lv EVAL DEREF => cases EVAL
        | eval_Elvalue a v lv EVAL DEREF => cases EVAL
      · intro vp0 vp1 EXPR0
        cases EXPR0

@[rocq_alias Clight_eval_expr_determ]
theorem Clight_eval_expr_determ (a : Clight.expr) (ge : Clight.genv)
    (e : Clight.env) (le : Clight.temp_env) (m : mem) :
    ∀ v0 v1,
      eval_expr ge e le m a v0 →
      eval_expr ge e le m a v1 → v0 = v1 := by
  exact (Clight_eval_determ a ge e le m).1

@[rocq_alias Clight_eval_lvalue_determ]
theorem Clight_eval_lvalue_determ (a : Clight.expr) (ge : Clight.genv)
    (e : Clight.env) (le : Clight.temp_env) (m : mem) :
    ∀ vp0 vp1,
      eval_lvalue ge e le m a vp0 →
      eval_lvalue ge e le m a vp1 → vp0 = vp1 := by
  exact (Clight_eval_determ a ge e le m).2

@[rocq_alias Clight_eval_exprlist_determ]
theorem Clight_eval_exprlist_determ (a : List Clight.expr) :
    ∀ v0 v1 ge e le m ty,
      eval_exprlist ge e le m a ty v0 →
      eval_exprlist ge e le m a ty v1 → v0 = v1 := by
  induction a with
  | nil =>
      intro v0 v1 ge e le m ty EXPR0 EXPR1
      cases EXPR0
      cases EXPR1
      rfl
  | cons a al IH =>
      intro v0 v1 ge e le m ty EXPR0 EXPR1
      cases EXPR0 with
      | eval_Econs a bl ty tyl va0 vh0 vl0 EVAL0 CAST0 TAIL0 =>
          cases EXPR1 with
          | eval_Econs a bl ty tyl va1 vh1 vl1 EVAL1 CAST1 TAIL1 =>
              have HVA : va0 = va1 :=
                Clight_eval_expr_determ a ge e le m va0 va1 EVAL0 EVAL1
              subst va1
              have HHEAD : vh0 = vh1 :=
                Option.some.inj (CAST0.symm.trans CAST1)
              have HTAIL : vl0 = vl1 :=
                IH vl0 vl1 ge e le m tyl TAIL0 TAIL1
              subst vh1
              subst vl1
              rfl

@[rocq_alias alloc_variables_determ]
theorem alloc_variables_determ
    (vars : List (ident × Ctypes.type)) :
    ∀ e0 e1 ge ee m m0 m1,
      Clight.alloc_variables ge ee m vars e0 m0 →
      Clight.alloc_variables ge ee m vars e1 m1 →
      e0 = e1 ∧ m0 = m1 := by
  induction vars with
  | nil =>
      intro e0 e1 ge ee m m0 m1 ALLOC0 ALLOC1
      cases ALLOC0
      cases ALLOC1
      exact ⟨rfl, rfl⟩
  | cons var vars IH =>
      rcases var with ⟨id, ty⟩
      intro e0 e1 ge ee m m0 m1 ALLOC0 ALLOC1
      cases ALLOC0 with
      | alloc_variables_cons e m id ty vars m10 b10 m20 e20 ALLOC0 REST0 =>
          cases ALLOC1 with
          | alloc_variables_cons e m id ty vars m11 b11 m21 e21 ALLOC1 REST1 =>
              have HPAIR : (m10, b10) = (m11, b11) :=
                ALLOC0.symm.trans ALLOC1
              have HM : m10 = m11 := congrArg Prod.fst HPAIR
              have HB : b10 = b11 := congrArg Prod.snd HPAIR
              subst m11
              subst b11
              exact IH e0 e1 ge (PTree.set id (b10, ty) ee)
                m10 m0 m1 REST0 REST1

end DETERM

section PROOF

open SimAllTAC

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

variable (res : GRAUR «Σ»)

@[rocq_alias match_envventval_match]
theorem match_envventval_match
    (sk : GEnv.t.{0})
    (tge : Genv.t Clight.fundef Ctypes.type) (publics : List String)
    (e : eventval) (t : typ) (v : val)
    (MGE : match_genv sk tge)
    (WFPUBLIC : List.map Clightdefs.ident_of_string publics =
      tge.genv_public)
    (SE : eventval_match_plus sk publics e t v) :
    eventval_match (Genv.to_senv tge) e t v := by
  cases SE with
  | ev_matchp_int i =>
      exact ev_match_int i
  | ev_matchp_long i =>
      exact ev_match_long i
  | ev_matchp_float fv =>
      exact ev_match_float fv
  | ev_matchp_single fv =>
      exact ev_match_single fv
  | ev_matchp_ptr id b ofs HBLK HPUBLIC =>
      rcases MGE with ⟨WFSK, HMGE, ELEM, MGE_REV⟩
      have HCENV := CEnv.load_genvenv_wf sk WFSK
      have HID : (CEnv.load_genvenv sk).id2blk id =
          some (Nat.pred b.toNat) :=
        (HCENV id (Nat.pred b.toNat)).mpr HBLK
      have HFIND0 := HMGE id (Nat.pred b.toNat) HID
      have HBPRED : Pos.of_succ_nat (Nat.pred b.toNat) = b := by
        apply Pos.Pos_toNat_inj
        unfold Pos.of_succ_nat
        have HTO : ∀ n : Nat, (Pos.ofNat n).toNat = n + 1 := by
          intro n
          induction n with
          | zero => rfl
          | succ n IH =>
              simp only [Pos.ofNat, Pos.succ_toNat, IH]
        rw [HTO]
        exact Nat.succ_pred_eq_of_pos (Pos.Pos_toNat_pos b)
      have HFIND : Genv.find_symbol tge
          (Clightdefs.ident_of_string id) = some b := by
        rw [← HBPRED]
        exact HFIND0
      apply ev_match_ptr (Clightdefs.ident_of_string id) b ofs
      · change Genv.public_symbol tge
          (Clightdefs.ident_of_string id) = true
        unfold Genv.public_symbol
        rw [HFIND]
        apply _root_.decide_eq_true
        rw [← WFPUBLIC]
        exact List.mem_map.mpr ⟨id, HPUBLIC, rfl⟩
      · exact HFIND

@[rocq_alias match_envventval_list_match]
theorem match_envventval_list_match
    (sk : GEnv.t.{0})
    (tge : Genv.t Clight.fundef Ctypes.type) (publics : List String)
    (es : List eventval) (ts : List typ) (vl : List val)
    (MGE : match_genv sk tge)
    (WFPUBLIC : List.map Clightdefs.ident_of_string publics =
      tge.genv_public)
    (SE : eventval_list_match_plus sk publics es ts vl) :
    eventval_list_match (Genv.to_senv tge) es ts vl := by
  induction SE with
  | Forall3_nil =>
      exact evl_match_nil
  | Forall3_cons ev ty v es ts vl HEAD TAIL IH =>
      exact evl_match_cons ev es ty ts v vl
        (match_envventval_match sk tge publics ev ty v MGE WFPUBLIC HEAD)
        IH

@[rocq_alias match_envventval_match_rev]
theorem match_envventval_match_rev
    (sk : GEnv.t.{0})
    (tge : Genv.t Clight.fundef Ctypes.type) (publics : List String)
    (e : eventval) (t : typ) (v : val)
    (MGE : match_genv sk tge)
    (WFPUBLIC : List.map Clightdefs.ident_of_string publics =
      tge.genv_public)
    (TE : eventval_match (Genv.to_senv tge) e t v) :
    eventval_match_plus sk publics e t v := by
  cases TE with
  | ev_match_int i =>
      exact eventval_match_plus.ev_matchp_int i
  | ev_match_long i =>
      exact eventval_match_plus.ev_matchp_long i
  | ev_match_float f =>
      exact eventval_match_plus.ev_matchp_float f
  | ev_match_single f =>
      exact eventval_match_plus.ev_matchp_single f
  | ev_match_ptr id b ofs HPUBLIC HFIND =>
      rcases MGE with ⟨WFSK, HMGE, ELEM, MGE_REV⟩
      have HFIND' : Genv.find_symbol tge id = some b := HFIND
      have HPUB : id ∈ tge.genv_public := by
        change Genv.public_symbol tge id = true at HPUBLIC
        unfold Genv.public_symbol at HPUBLIC
        rw [HFIND'] at HPUBLIC
        exact of_decide_eq_true HPUBLIC
      have HPUBMAP : id ∈ List.map Clightdefs.ident_of_string publics := by
        rw [WFPUBLIC]
        exact HPUB
      rcases List.mem_map.mp HPUBMAP with ⟨str, HSTRPUBLIC, HSTR⟩
      subst id
      have HREV0 := MGE_REV (Clightdefs.ident_of_string str) b HFIND'
      have HREV : (CEnv.load_genvenv sk).id2blk str =
          some (Nat.pred b.toNat) := by
        simpa only [Clightdefs.string_of_ident_of_string] using HREV0
      have HCENV := CEnv.load_genvenv_wf sk WFSK
      have HBLK : (CEnv.load_genvenv sk).blk2id
          (Nat.pred b.toNat) = some str :=
        (HCENV str (Nat.pred b.toNat)).mp HREV
      exact eventval_match_plus.ev_matchp_ptr str b ofs HBLK HSTRPUBLIC

@[rocq_alias match_envventval_list_match_rev]
theorem match_envventval_list_match_rev
    (sk : GEnv.t.{0})
    (tge : Genv.t Clight.fundef Ctypes.type) (publics : List String)
    (es : List eventval) (ts : List typ) (vl : List val)
    (MGE : match_genv sk tge)
    (WFPUBLIC : List.map Clightdefs.ident_of_string publics =
      tge.genv_public)
    (TE : eventval_list_match (Genv.to_senv tge) es ts vl) :
    eventval_list_match_plus sk publics es ts vl := by
  induction TE with
  | evl_match_nil =>
      exact Forall3.Forall3_nil
  | evl_match_cons ev es ty ts v vl HEAD TAIL IH =>
      exact Forall3.Forall3_cons ev ty v es ts vl
        (match_envventval_match_rev sk tge publics ev ty v
          MGE WFPUBLIC HEAD)
        IH

end PROOF

end

end ClightPlus
