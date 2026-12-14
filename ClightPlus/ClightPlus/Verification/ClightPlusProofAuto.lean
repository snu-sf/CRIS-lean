module

public import ClightPlus.Verification.ClightPlusBlockCheck
public import ClightPlus.ProofMode.CProofMode
public import ClightPlus.Verification.ClightPlusProofTactics
public import ClightPlus.Verification.ClightPlusPointerFacts
public import ClightPlus.Verification.ClightPlusMemAccess
public import ClightPlus.Verification.ClightPlusFunction
public meta import Lean

@[expose] public section

/-! Bounded discovery backed by `ClightBlockCheck.sound`. The elaborator only
reduces the checker on runtime states; it never evaluates an itree or Iris goal.
-/
namespace ClightPlus.ClightProofAuto
open CRIS itreeS

open Iris BI Iris.Std in
theorem live_facts {«Σ» : GRA.{1}} [clightmemGS «Σ»] m tg q b :
    (is_alive m tg q (Vptr b Ptrofs.zero) : iProp «Σ») ⊢
    iprop(⌜decode_val Mptr (encode_val Mptr (Vptr b Ptrofs.zero)) = Vptr b Ptrofs.zero ∧
      m.blk = some b ∧ weak_valid m Ptrofs.zero⌝) := by
  iintro LIVE
  ihave %DECODE := decode_encode_ptr_live _ _ _ _ $$ LIVE
  ihave %FACTS := ClightMemoryView.live_pointer_facts _ _ _ _ $$ LIVE
  ipure_intro
  exact ⟨DECODE, FACTS⟩

open Clight in
def branch (le : cp_tenv) (a : expr) : Option Bool :=
  match ClightBlockCheck.step (Sifthenelse a (Sreturn none) Sbreak, Kstop, [], le) with
  | some (Sreturn _, _, _, _) => some true
  | some (Sbreak, _, _, _) => some false
  | _ => none

public meta section
open Lean Meta Elab Tactic Iris.ProofMode

def runState (tree : Expr) : TacticM Expr := do
  -- Require the public folded execution shape, so a nested unrelated run cannot be chosen.
  let tree := tree.consumeMData
  unless tree.isAppOf ``ITree.bind do
    throwError "expected `exec (run ...) >>= continuation`"
  let exec := tree.getAppArgs[tree.getAppArgs.size - 2]!
  unless exec.isAppOf ``ClightStmtSim.exec do
    throwError "expected folded `ClightStmtSim.exec`"
  let run := exec.getAppArgs.back!
  unless run.isAppOf ``ClightStmt.run do
    throwError "expected folded `ClightStmt.run`"
  let rho ← instantiateMVars run.getAppArgs.back!
  if rho.hasExprMVar then throwError "unresolved runtime state"
  return rho

def nextState (rho : Expr) : TacticM (Option Expr) := do
  let next ← whnf (← mkAppM ``ClightBlockCheck.step #[rho])
  if next.isAppOf ``Option.some then return some next.getAppArgs.back!
  if next.isAppOf ``Option.none then return none
  throwError "checker is stuck on symbolic data; supply a pure certificate or branch fact"

def discover (fuel : Nat) (stop : Option Expr) (rho : Expr) :
    TacticM (Nat × Expr) := do
  let mut rho := rho
  let mut n := 0
  for _ in [:fuel + 1] do
    if let some stop := stop then
      let stmt ← whnf (← mkAppM ``Prod.fst #[rho])
      if ← withoutModifyingState (isDefEq stmt stop) then
        if n == 0 then throwError "zero steps do not establish progress"
        return (n, rho)
    let next ← nextState rho
    if let some next := next then
      if n == fuel then throwError "boundary not reached within fuel ({fuel})"
      rho := next
      n := n + 1
    else
      if stop.isSome then throwError "effect or unsupported operation before requested boundary"
      return (n, rho)
  throwError "boundary not reached within fuel"

def certificate (n : Nat) (rho next : Expr) : TacticM Expr := do
  let lhs ← mkAppM ``ClightBlockCheck.check #[mkNatLit n, rho]
  let rhs ← mkAppM ``Option.some #[next]
  unless ← isDefEq lhs rhs do throwError "discovered prefix failed kernel certificate checking"
  mkEqRefl lhs

def autoSteps (fuel : Nat) (stopSyntax : Option (TSyntax `term)) : TacticM Unit := do
  let saved ← saveState
  try
    withMainContext do
      let stop ← stopSyntax.mapM fun stx => do
        let e ← instantiateMVars (← elabTerm stx (some (mkConst ``Clight.statement)))
        if e.hasExprMVar then throwError "unresolved statement boundary"
        pure e
      let (_, iris) ← startProofMode (← getMainGoal)
      let goal ← instantiateMVars iris.goal
      unless goal.isAppOf ``CRIS.wsim do throwError "expected a world simulation"
      let args := goal.getAppArgs
      let rs ← runState args[args.size - 2]!
      let rt ← runState args.back!
      let (ns, nexts) ← discover fuel stop rs
      let (nt, nextt) ← discover fuel stop rt
      if ns == 0 && nt == 0 && stop.isNone then return
      if ns == 0 || nt == 0 then
        throwError "paired prefix requires positive progress on both sides"
      let hs ← Term.exprToSyntax (← certificate ns rs nexts)
      let ht ← Term.exprToSyntax (← certificate nt rt nextt)
      let ns := Syntax.mkNumLit (toString (ns - 1))
      let nt := Syntax.mkNumLit (toString (nt - 1))
      evalTactic (← `(tactic|
        iapply ClightPlus.ClightBlockCheck.wsim_checked
          (n_s := $ns) (n_t := $nt) (CHECK_S := $hs) (CHECK_T := $ht)))
  catch e =>
    saved.restore
    throw e

/-- Stop at the first unsupported operation; an existing boundary preserves progress flags. -/
elab "clNext" fuel:(num)? : tactic =>
  autoSteps (fuel.map (·.getNat) |>.getD 32) none

/-- Discover and certify a positive prefix ending at the caller's statement. -/
elab "clAutoSteps" fuel:(num)? " until " stop:term : tactic =>
  autoSteps (fuel.map (·.getNat) |>.getD 32) (some stop)

/-- Pure certificates only. Failure is atomic; no interpreter or Iris goal is reduced. -/
partial def certCore : TacticM Unit := do
  let saved ← saveState
  try
    let goals ← getGoals
    let main ← getMainGoal
    setGoals [main]
    withMainContext do
      let goal ← instantiateMVars (← main.getType)
      if goal.isAppOf ``And then
        evalTactic (← `(tactic| constructor))
        let parts ← getGoals
        for part in parts do
          setGoals [part]
          certCore
        setGoals goals.tail
        return
      let head := goal.getAppFn
      unless head.isConst && [``Eq, ``Not, ``Dvd.dvd, ``ClightMemAccess.readable,
          ``ClightFunction.identifiers_ok, ``ClightFunction.binds, ``weak_valid, ``Exists].contains head.constName! do
        throwError "clCert: unsupported certificate"
      if goal.isAppOf ``Not && !goal.getAppArgs[0]!.isAppOf ``Eq then
        throwError "clCert: unsupported negation"
      if goal.isAppOf ``Exists &&
          (goal.find? (·.isConstOf ``Vptr)).isNone then
        throwError "clCert: only pointer representation witnesses are supported"
      if goal.hasExprMVar then
        -- Lookup results may be inferred, but all lookup inputs must be fixed.
        unless goal.isAppOf ``Eq do throwError "clCert: unresolved inputs"
        let lhs := goal.getAppArgs[1]!
        unless !lhs.hasExprMVar && lhs.getAppFn.isConst &&
            [``alist_find, ``GetElem?.getElem?].contains lhs.getAppFn.constName! do
          throwError "clCert: unresolved inputs"
      if goal.find? (fun e => e.isAppOf ``itreeS.itree || e.isAppOf ``CRIS.wsim) |>.isSome then
        unless goal.isAppOf ``Eq && goal.getAppArgs[1]!.isAppOf ``cast_to_ptr_mode do
          throwError "clCert: semantic computations are not pure certificates"
      evalTactic (← `(tactic| first
        | assumption
        | rfl
        | (apply ClightMemAccess.readable_encoded
           · first | assumption | decide | simp [Mptr, Archi.ptr64]
           · first | assumption | exact dvd_zero _ | exact one_dvd _ | decide
           · first | assumption | apply ClightPointerFacts.decode_encode_Mptr_is_ptr; assumption)
        | (apply ClightPointerFacts.decode_encode_Mptr_is_ptr; assumption)
        | (apply ClightPointerFacts.decode_encode_Mptr_not_ptr; assumption)
        | (apply ClightPointerFacts.cast_to_ptr_is_ptr; assumption)
        | (simp only [ClightPointerFacts.cast_to_ptr_Vptr, ClightPointerFacts.cast_to_ptr_Vlong])
        | (refine ⟨_, _, rfl⟩)
        | (simp only [*]; contradiction)
        | exact dvd_zero _
        | exact one_dvd _
        | decide))
      unless (← getGoals).isEmpty do throwError "clCert: incomplete certificate"
      setGoals goals.tail
  catch e => saved.restore; throw e

elab "clCert" : tactic => certCore


/-- Validate explicit tactic inputs before attempting certificate synthesis. -/
elab "_clClosedInputs " stx:term : tactic => withMainContext do
  let e ← instantiateMVars (← elabTerm stx none)
  if e.hasExprMVar then throwError "unresolved input: select the footprint and result explicitly"

/-- Fill the chosen rule's pure premises, retaining every spatial obligation. -/
def applyAuto (stx : TSyntax `term) (block : Bool) : TacticM Unit := do
  let saved ← saveState
  try
    let original ← getGoals
    setGoals [← getMainGoal]
    if stx.raw.find? (fun s => s.isOfKind ``Lean.Parser.Term.hole ||
        s.isOfKind ``Lean.Parser.Term.syntheticHole) |>.isSome then
      throwError "clApplyAuto: explicit proof holes are not certificates"
    if block then
      evalTactic (← `(tactic| clApplyBlock $stx))
    else
      evalTactic (← `(tactic| iapply $stx:term))
    let goals ← getGoals
    let mut spatial := []
    for goal in goals do
      let ty ← instantiateMVars (← goal.getType)
      if Iris.ProofMode.isIrisGoal ty || ty.isAppOf ``Iris.BI.Entails ||
          ty.isAppOf ``Iris.BI.BIBase.EmpValid then
        spatial := spatial ++ [goal]
      else
        setGoals [goal]
        evalTactic (← `(tactic| clCert))
    setGoals (spatial ++ original.tail)
  catch e => saved.restore; throw e

elab "clApplyAuto " rule:term : tactic => applyAuto rule false
elab "clApplyBlockAuto " rule:term : tactic => applyAuto rule true
elab "clApplyBlockAuto " rule:term " with " "[" hs:ident* "]" : tactic => do
  let saved ← saveState
  try
    applyAuto rule true
    evalTactic (← `(tactic| isplitl [$hs*]))
  catch e => saved.restore; throw e

/-- Extract pure facts from one explicitly named zero-offset liveness resource. -/
macro "clLive " live:ident : tactic => `(tactic|
  (ihave %CL_LIVE_FACTS := ClightMemoryView.live_pointer_facts _ _ _ _ $$ $live:ident
   ihave %CL_LIVE_DECODE := decode_encode_ptr_live _ _ _ _ $$ $live:ident
   ihave %CL_LIVE_PTR := live_is_ptr _ _ _ _ $$ $live:ident))

end
end ClightPlus.ClightProofAuto
