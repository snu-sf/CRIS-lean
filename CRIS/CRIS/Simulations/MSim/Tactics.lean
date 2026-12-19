/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.ITactics
public import CRIS.Simulations.MSim.WTactics
public import itreeS.EqitFacts
public meta import Lean.Elab.Tactic
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Combined MSim tactics

Lean port of `theories/simulations/msim/Tactics.v`.

Coq-to-Lean tactic mapping used in this file:

* `iwcase itac wtac` -> explicit proof-mode goal-head discrimination on `isim`
  versus `wsim`/`wsim_def`, then execution of the chosen tactic sequence.
* `set_solver` side conditions for CoPset equalities -> the existing Lean
  `set_solver` tactic.
* `match goal` in `cSimpl_copset` -> ordered `Expr` context search for the five
  Coq set-expression branches, followed by the matching rewrite.
* `ss; des_safe; subst` plus the two `cSimpl_des` match branches -> local-context
  inspection for `Unit` hypotheses and pair-equality hypotheses.
* `Any.downcast_upcast`, `Any.upcast_inj`, `SAny.downcast_upcast`,
  `SAny.upcast_inj`, and `Some`-injection branches -> ordered local-context
  inspection and the corresponding Lean theorem/injection step.
* `rewrite -> !Any.pair_split in *` / `upcast_downcast` and the `SAny`
  variants -> named `rw` passes over the local context and goal.
* `cSimpl_in H` → `cSimpl in H`. Repeated rewrites use `MVarId.rewrite` and
  `replaceLocalDecl` only on H. `apply ... in H` uses `MVarId.note`/`tryClear`.
  `JMeq_eq`, `injection` and `pair_equal_spec` become `eq_of_heq`,
  `Option.some.inj` and `Prod.mk.inj`. Heterogeneous injection retains both
  the type equality and the heterogeneous equality.
* Coq marker/show choreography -> direct rewrites over the selected proof-mode
  goal; the old Lean shim tactics were no-ops and are not part of the common
  tactic surface.
* `prependRet*`/`appendRet*` -> rewrites with `itreeS.bind_ret_l` and
  `itreeS.bind_ret_r`.
* `unfoldIter*` -> rewrites with `itreeS.unfold_iter`; `unfoldIterC*` targets
  the Lean `iterV` counterpart and rewrites with `unfold_iterV` when present.
* `cHide*`/`cShow*` abstraction tactics -> Lean-level reducible wrappers
  (`cris_r`, `cris_s`, `cris_t`) plus conservative show/hide shims.  The Coq
  lemmas quantified over `envs_entails`; the Lean lemmas are stated as BI
  entailments, which is the proof-mode surface used by this port.
* Coq wrapper tactics (`cStep*`, `cForce*`, `cCall`, `cSpawn`, `cYield`,
  `cBind`, `cIst`, `cByCoind`, `cCoind`) -> direct wrappers around the already
  branch-dispatched `ITactics.lean` and `WTactics.lean` surfaces.
* Coq `cCoind ... with x y` -> the same two-state Lean spelling.  Parenthesized
  `cCoind ... with (ids)` handles an explicitly delimited nonempty list.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Lean Elab Tactic Meta
open itreeS
open Paco
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false
set_option linter.dupNamespace false

section Copset

@[rocq_alias copset_diff_union]
theorem copset_diff_union (E E' : CoPset) (SUB : E' ⊆ E) :
    (E \ E') ∪ E' = E := by
  set_solver

@[rocq_alias copset_union_diff]
theorem copset_union_diff (E E' : CoPset) (SUB : E ## E') :
    (E ∪ E') \ E' = E := by
  set_solver

end Copset

public meta section

syntax "iwcase" "(" tacticSeq ")" "(" tacticSeq ")" : tactic

elab_rules : tactic
  | `(tactic| iwcase ($itac:tacticSeq) ($wtac:tacticSeq)) => do
      let (_, irisGoal) ← Iris.ProofMode.startProofMode (← getMainGoal)
      let goal ← instantiateMVars irisGoal.goal
      match goal.consumeMData.getAppFn.constName? with
      -- Coq: | [ |- environments.envs_entails _ (isim _ _ _ _ _ _ _ _ _) ] => itac
      | some ``isim => evalSeq itac
      -- Coq: | [ |- environments.envs_entails _ (wsim _ _ _ _ _ _ _ _ _ _ _ _) ] => wtac
      | some ``wsim | some ``wsim_def => evalSeq wtac
      | _ => throwError "iwcase: goal is neither an `isim` nor a `wsim` proof-mode goal"

def appOperands2? (name : Name) (e : Expr) : Option (Expr × Expr) := do
  let e := e.consumeMData
  guard (e.getAppFn.constName? == some name)
  let args := e.getAppArgs
  guard (2 ≤ args.size)
  some (args[args.size - 2]!, args[args.size - 1]!)

def unionOperands? : Expr → Option (Expr × Expr) :=
  appOperands2? ``Union.union

def diffOperands? : Expr → Option (Expr × Expr) :=
  appOperands2? ``SDiff.sdiff

def isEmptyCollection (e : Expr) : Bool :=
  e.consumeMData.getAppFn.constName? == some ``EmptyCollection.emptyCollection

def eqSides? (e : Expr) : Option (Expr × Expr) := do
  let e := e.consumeMData
  guard (e.getAppFn.constName? == some ``Eq)
  let args := e.getAppArgs
  guard (args.size == 3)
  some (args[1]!, args[2]!)

partial def containsCopsetDiffUnion (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if let some (lhs, rhs) := unionOperands? e then
    if let some (_, rhs') := diffOperands? lhs then
      if ← isDefEq rhs' rhs then
        return true
  for arg in e.getAppArgs do
    if ← containsCopsetDiffUnion arg then
      return true
  return false

partial def containsCopsetUnionDiff (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if let some (lhs, rhs) := diffOperands? e then
    if let some (_, rhs') := unionOperands? lhs then
      if ← isDefEq rhs' rhs then
        return true
  for arg in e.getAppArgs do
    if ← containsCopsetUnionDiff arg then
      return true
  return false

partial def containsCopsetSelfDiff (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if let some (lhs, rhs) := diffOperands? e then
    if ← isDefEq lhs rhs then
      return true
  for arg in e.getAppArgs do
    if ← containsCopsetSelfDiff arg then
      return true
  return false

partial def containsCopsetEmptyUnion (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if let some (lhs, _) := unionOperands? e then
    if isEmptyCollection lhs then
      return true
  for arg in e.getAppArgs do
    if ← containsCopsetEmptyUnion arg then
      return true
  return false

partial def containsCopsetUnionEmpty (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if let some (_, rhs) := unionOperands? e then
    if isEmptyCollection rhs then
      return true
  for arg in e.getAppArgs do
    if ← containsCopsetUnionEmpty arg then
      return true
  return false

elab "cSimpl_copset" : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  if ← containsCopsetDiffUnion target then
    -- Coq: | |- context[(@union coPset coPset_union (@difference ... ?E ?E') ?E')] => ...
    evalTac (← `(tactic| (rw [copset_diff_union] <;> first | assumption | set_solver)))
  else if ← containsCopsetUnionDiff target then
    -- Coq: | |- context[(@difference coPset coPset_difference (@union ... ?E ?E') ?E')] => ...
    evalTac (← `(tactic| (rw [copset_union_diff] <;> first | assumption | set_solver)))
  else if ← containsCopsetSelfDiff target then
    -- Coq: | |- context[(@difference coPset coPset_difference ?E ?E)] => ...
    evalTac (← `(tactic| rw [Iris.Std.LawfulSet.diff_all]))
  else if ← containsCopsetEmptyUnion target then
    -- Coq: | |- context[(@union coPset coPset_union ∅ ?E)] => ...
    evalTac (← `(tactic| rw [Iris.Std.LawfulSet.union_empty_left]))
  else if ← containsCopsetUnionEmpty target then
    -- Coq: | |- context[(@union coPset coPset_union ?E ∅)] => ...
    evalTac (← `(tactic| rw [Iris.Std.LawfulSet.union_empty_right]))
  else
    throwError "cSimpl_copset: no CoPset simplification branch applies"

def localIdent? (decl : LocalDecl) : Option (TSyntax `ident) :=
  if decl.userName.isAnonymous then none else some (mkIdent decl.userName)

def isUnitType (e : Expr) : Bool :=
  e.consumeMData.getAppFn.constName? == some ``Unit

def isProdMk (e : Expr) : Bool :=
  e.consumeMData.getAppFn.constName? == some ``Prod.mk

def isOptionSome (e : Expr) : Bool :=
  e.consumeMData.getAppFn.constName? == some ``Option.some

elab "_cSimpl_des_step" : tactic => do
  let lctx ← getLCtx
  for decl in lctx do
    unless decl.isImplementationDetail do
      let some h := localIdent? decl | continue
      let ty ← instantiateMVars decl.type
      if isUnitType ty then
        -- Coq: | [v: () |- _] => destruct v
        evalTac (← `(tactic| (cases $h:ident; try simp_all)))
        return
      if let some (lhs, rhs) := eqSides? ty then
        if isProdMk lhs && isProdMk rhs then
          -- Coq: | [H: (_,_) = (_,_) |- _] => inv H
          evalTac (← `(tactic|
            (cases $h:ident
             subst_vars
             try simp_all)))
          return
  throwError "_cSimpl_des_step: no destructive branch applies"

elab "cSimpl_des" : tactic => do
  try evalTac (← `(tactic| (try simp only; try subst_vars))) catch _ => pure ()
  let rec loop (fuel : Nat) : TacticM Unit := do
    match fuel with
    | 0 => pure ()
    | fuel + 1 =>
        try
          evalTac (← `(tactic| _cSimpl_des_step))
          try evalTac (← `(tactic| (try simp only; try subst_vars; try simp_all))) catch _ => pure ()
          loop fuel
        catch _ =>
          pure ()
  loop 64

elab "_cSimpl_eq_step" : tactic => do
  let lctx ← getLCtx
  for decl in lctx do
    unless decl.isImplementationDetail do
      let some h := localIdent? decl | continue
      let ty ← instantiateMVars decl.type
      if let some (lhs, rhs) := eqSides? ty then
        if containsConst ``Any.downcast lhs && containsConst ``Option.some rhs then
          -- Coq: | [G: Any.downcast _ = Some _ |-_] => apply Any.downcast_upcast in G; inv G; ss
          let tmp := mkIdent (← mkFreshUserName `HcSimpl)
          evalTac (← `(tactic|
            (have $tmp:ident := Any.downcast_upcast _ _ $h:ident
             cases $tmp:ident
             try clear $h:ident
             try simp_all)))
          return
        else if containsConst ``Any.upcast lhs && containsConst ``Any.upcast rhs then
          -- Coq: | [G: Any.upcast _ = Any.upcast _ |-_] => apply Any.upcast_inj in G; ...
          let tmp := mkIdent (← mkFreshUserName `HcSimpl)
          let tmpEq := mkIdent (← mkFreshUserName `HcSimplEq)
          evalTac (← `(tactic|
            (have $tmp:ident := Any.upcast_inj _ _ $h:ident
             rcases $tmp:ident with ⟨_, $tmpEq:ident⟩
             cases $tmpEq:ident
             try clear $h:ident
             try simp_all)))
          return
        else if containsConst ``SAny.downcast lhs && containsConst ``Option.some rhs then
          -- Coq: | [G: SAny.downcast _ = Some _ |-_] => apply SAny.downcast_upcast in G; inv G; ss
          let tmp := mkIdent (← mkFreshUserName `HcSimpl)
          evalTac (← `(tactic|
            (have $tmp:ident := SAny.downcast_upcast _ _ $h:ident
             cases $tmp:ident
             try clear $h:ident
             try simp_all)))
          return
        else if containsConst ``SAny.upcast lhs && containsConst ``SAny.upcast rhs then
          -- Coq: | [G: SAny.upcast _ = SAny.upcast _ |-_] => apply SAny.upcast_inj in G; ...
          let tmp := mkIdent (← mkFreshUserName `HcSimpl)
          let tmpEq := mkIdent (← mkFreshUserName `HcSimplEq)
          evalTac (← `(tactic|
            (have $tmp:ident := SAny.upcast_inj _ _ $h:ident
             rcases $tmp:ident with ⟨_, $tmpEq:ident⟩
             cases $tmpEq:ident
             try clear $h:ident
             try simp_all)))
          return
        else if isOptionSome lhs && isOptionSome rhs then
          -- Coq: | [G: Some _ = Some _ |- _] => depdes G; ss
          evalTac (← `(tactic|
            (cases $h:ident
             subst_vars
             try simp_all)))
          return
  throwError "_cSimpl_eq_step: no equality simplification branch applies"

macro "_cSimpl_rewrites" : tactic =>
  `(tactic|
    (try rw [Any.pair_split] at *
     try rw [Any.upcast_downcast] at *
     try rw [SAny.pair_split] at *
     try rw [SAny.upcast_downcast] at *))

namespace CSimplIn

/-- One `progress (rewrite -> !L in H)` pass. The recursive call only runs
after a proper rewrite, so it follows a shrinking set of redexes. -/
partial def rewriteAll (goal : MVarId) (id : FVarId) (lemmaName : Name) :
    TacticM (Option (MVarId × FVarId)) := goal.withContext do
  let type ← instantiateMVars (← id.getType)
  let some r ← tryTactic? (do
      goal.rewrite type (← mkConstWithFreshMVarLevels lemmaName)) | return none
  unless r.mvarIds.isEmpty && r.eNew != type do return none
  let next ← goal.replaceLocalDecl id r.eNew r.eqProof
  return some ((← rewriteAll next.mvarId next.fvarId lemmaName).getD
    (next.mvarId, next.fvarId))

def upcastInjection (lemmaName : Name) (lhs rhs h : Expr) : TacticM Expr := do
  let inj ← mkAppM lemmaName #[lhs.appArg!, rhs.appArg!, h]
  -- Coq: first [ apply ... in H as [_ H]; eapply JMeq_eq in H | apply ... in H ]
  if let some eq ← tryTactic? (do
      mkAppM ``eq_of_heq #[← mkAppM ``And.right #[inj]]) then
    return eq
  return inj

def simplifyEquality (type h : Expr) : TacticM (Option Expr) := do
  let some (lhs, rhs) := eqSides? type | return none
  match lhs.getAppFn.constName?, rhs.getAppFn.constName? with
  -- Coq: | Any.downcast _ = Some _ => apply Any.downcast_upcast in H
  | some ``Any.downcast, some ``Option.some =>
      return some (← mkAppM ``Any.downcast_upcast #[rhs.appArg!, lhs.appArg!, h])
  -- Coq: | Any.upcast _ = Any.upcast _ => first [ ... | apply Any.upcast_inj in H ]
  | some ``Any.upcast, some ``Any.upcast =>
      return some (← upcastInjection ``Any.upcast_inj lhs rhs h)
  -- Coq: | SAny.downcast _ = Some _ => apply SAny.downcast_upcast in H
  | some ``SAny.downcast, some ``Option.some =>
      return some (← mkAppM ``SAny.downcast_upcast #[rhs.appArg!, lhs.appArg!, h])
  -- Coq: | SAny.upcast _ = SAny.upcast _ => first [ ... | apply SAny.upcast_inj in H ]
  | some ``SAny.upcast, some ``SAny.upcast =>
      return some (← upcastInjection ``SAny.upcast_inj lhs rhs h)
  -- Coq: | Some _ = Some _ => injection H as H
  | some ``Option.some, some ``Option.some =>
      return some (← mkAppM ``Option.some.inj #[h])
  -- Coq: | (_, _) = (_, _) => apply pair_equal_spec in H
  | some ``Prod.mk, some ``Prod.mk =>
      return some (← mkAppM ``Prod.mk.inj #[h])
  -- Coq: no matching equality ends the outer repeat.
  | _, _ => return none

/-- `repeat first` starts over after each successful pass. Each pass removes
a cast, split, or constructor. No substitution is made in the goal or other
hypotheses. -/
partial def run (goal : MVarId) (id : FVarId) : TacticM MVarId := goal.withContext do
  -- Coq: [ progress (rewrite -> !Any.pair_split in H)
  --      | progress (rewrite -> !Any.upcast_downcast in H)
  --      | progress (rewrite -> !SAny.pair_split in H)
  --      | progress (rewrite -> !SAny.upcast_downcast in H)
  for lemmaName in [``Any.pair_split, ``Any.upcast_downcast,
                    ``SAny.pair_split, ``SAny.upcast_downcast] do
    if let some (goal', id') ← rewriteAll goal id lemmaName then
      return ← run goal' id'
  -- Coq: | match type of H with ...
  let some proof ← simplifyEquality (← instantiateMVars (← id.getType)) (mkFVar id) |
    return goal
  let (id', goal') ← goal.note (← id.getUserName) proof
  run (← goal'.tryClear id) id'

end CSimplIn

elab "cSimpl" " in " h:ident : tactic => withMainContext do
  replaceMainGoal [← CSimplIn.run (← getMainGoal) (← getFVarId h)]

elab "cSimpl" : tactic => do
  evalTac (← `(tactic| cSimpl_des))
  try evalTac (← `(tactic| _cSimpl_rewrites)) catch _ => pure ()
  let rec eqLoop (fuel : Nat) : TacticM Unit := do
    match fuel with
    | 0 => pure ()
    | fuel + 1 =>
        try
          evalTac (← `(tactic| _cSimpl_eq_step))
          eqLoop fuel
        catch _ =>
          pure ()
  eqLoop 64
  try evalTac (← `(tactic| _cSimpl_rewrites)) catch _ => pure ()
  evalTac (← `(tactic| cSimpl_des))
  let rec setLoop (fuel : Nat) : TacticM Unit := do
    match fuel with
    | 0 => pure ()
    | fuel + 1 =>
        try
          evalTac (← `(tactic| cSimpl_copset))
          setLoop fuel
        catch _ =>
          pure ()
  setLoop 32
  try evalTac (← `(tactic| simp only)) catch _ => pure ()

end

/-! ## Source/target interaction-tree rewrites -/

syntax (name := prependRetS) "prependRetS" colGt term : tactic
syntax (name := prependRetT) "prependRetT" colGt term : tactic
syntax (name := appendRetS) "appendRetS" : tactic
syntax (name := appendRetT) "appendRetT" : tactic

private meta def cPrependRetItreeArgsRaw? (ty : Expr) : Option (Expr × Expr) := do
  let ty := ty.consumeMData
  if ty.getAppFn.constName? == some ``itreeS.itree then
    let args := ty.getAppArgs
    guard (args.size == 2)
    return (args[0]!, args[1]!)
  if ty.getAppFn.constName? == some ``PFunctor.M then
    let args := ty.getAppArgs
    guard (args.size == 1)
    let functor := args[0]!.consumeMData
    guard (functor.getAppFn.constName? == some ``itreeS.ITreeCore.P)
    let fargs := functor.getAppArgs
    guard (fargs.size == 2)
    return (fargs[0]!, fargs[1]!)
  none

private meta partial def cPrependRetItreeArgs (ty : Expr) (fuel : Nat := 4) :
    TacticM (Expr × Expr) := do
  if let some args := cPrependRetItreeArgsRaw? ty then
    return args
  match fuel with
  | 0 =>
      throwError "prependRet: expected an interaction-tree type, got:{indentExpr ty}"
  | fuel + 1 =>
      cPrependRetItreeArgs (← whnf ty) fuel

private meta def cPrependRetUnitType? (retTy : Expr) : TacticM (Option Expr) := do
  let sort ← whnf (← inferType retTy)
  match sort.consumeMData with
  | .sort u =>
      return some (mkConst ``PUnit [u])
  | _ => return none

private meta def cPrependRetCore (side : CNormSide) (rStx : Syntax)
    (unitAtRetUniverse : Bool := false) : TacticM Unit := do
  let goals ← getUnsolvedGoals
  let main :: rest := goals | throwError "prependRet: no goals"
  let (pmGoal, irisGoal) ← Iris.ProofMode.startProofMode main
  pmGoal.withContext do
    let goal ← instantiateMVars irisGoal.goal
    let (srcIdx, tgtIdx) ← cNormSimArgIndices goal
    let idx := match side with
      | .source => srcIdx
      | .target => tgtIdx
    let simArgs := goal.consumeMData.getAppArgs
    let simArg := simArgs[idx]!
    let stateProg? := cNormStateProg? simArg
    let oldProg := stateProg?.map (·.2) |>.getD simArg
    let progTy ← inferType oldProg
    let (eventFam, progRetTy) ← cPrependRetItreeArgs progTy
    let (rTy, r) ←
      if unitAtRetUniverse then
        let sort ← whnf (← inferType progRetTy)
        match sort.consumeMData with
        | .sort u =>
            pure (mkConst ``PUnit [u], mkConst ``PUnit.unit [u])
        | _ =>
            let r ← elabTerm rStx none
            pure (← inferType r, r)
      else
        let r ← elabTerm rStx none
        pure (← inferType r, r)
    let cont ← withLocalDeclD `_ rTy fun x => mkLambdaFVars #[x] oldProg
    let retFn ← mkConstWithFreshMVarLevels ``itreeS.Ret
    let ret := mkAppN retFn #[eventFam, rTy, r]
    let bindFn ← mkConstWithFreshMVarLevels ``itreeS.ITree.bind
    let newProg := mkAppN bindFn #[eventFam, rTy, progRetTy, ret, cont]
    unless (← isDefEq (← inferType newProg) progTy) do
      throwError "prependRet: constructed program has wrong type:{indentExpr (← inferType newProg)}\nexpected:{indentExpr progTy}"
    let newProg ← instantiateMVars newProg
    let eqTy ← mkEq oldProg newProg
    let eqProof ← mkFreshExprSyntheticOpaqueMVar eqTy (← pmGoal.getTag)
    let eqGoals ← Lean.Elab.Tactic.run eqProof.mvarId! do
      evalTac (← `(tactic| (symm; rw [itreeS.bind_ret_l])))
    if !eqGoals.isEmpty then
      match eqGoals with
      | goal :: _ =>
          let target ← goal.getType
          throwError "prependRet: failed to prove source/target equality:{indentExpr target}"
      | [] =>
          throwError "prependRet: failed to prove source/target equality"
    let eqProof ← instantiateMVars eqProof
    let newSimArg ← match stateProg? with
      | some _ => cNormReplacePairProg simArg newProg
      | none => pure newProg
    let newGoal := cNormReplaceSimArg goal idx newSimArg
    let mainProof ← mkFreshExprSyntheticOpaqueMVar
      (Iris.ProofMode.IrisGoal.toExpr { irisGoal with goal := newGoal }) (← pmGoal.getTag)
    let phi ← withLocalDeclD `itr progTy fun itr => do
      let simArg' ← match stateProg? with
        | some _ => cNormReplacePairProg simArg itr
        | none => pure itr
      let goal' := cNormReplaceSimArg goal idx simArg'
      mkLambdaFVars #[itr] goal'
    let proof ← mkAppM ``cNorm_entails_replace #[phi, eqProof, mainProof]
    pmGoal.assign proof
    replaceMainGoal (mainProof.mvarId! :: rest)

elab_rules : tactic
  | `(tactic| prependRetS ()) => do
      cPrependRetCore .source (← `(term| ())) true
  | `(tactic| prependRetT ()) => do
      cPrependRetCore .target (← `(term| ())) true
  | `(tactic| prependRetS $r:term) => cPrependRetCore .source r
  | `(tactic| prependRetT $r:term) => cPrependRetCore .target r

macro_rules
  | `(tactic| appendRetS) =>
      `(tactic| rw [← itreeS.bind_ret_r])
  | `(tactic| appendRetT) =>
      `(tactic| rw [← itreeS.bind_ret_r])

macro "unfoldIterS" : tactic =>
  `(tactic| rw [itreeS.unfold_iter])

macro "unfoldIterT" : tactic =>
  `(tactic| rw [itreeS.unfold_iter])

macro "unfoldIterCS" : tactic =>
  `(tactic| try rw [unfold_iterV])

macro "unfoldIterCT" : tactic =>
  `(tactic| try rw [unfold_iterV])

/-! ## Hiding and showing return relations and continuations -/

@[reducible, rocq_alias cris_r]
def cris_r {A : Type u} (K : A) := K

@[rocq_alias abstract_ret_rel]
theorem abstract_ret_rel
    {«Σ» : GRA.{g+1}} {Rs : Type rs} {Rt : Type rt}
    (sim : retr_type «Σ» Rs Rt → Bool → Bool →
      retr_type «Σ» (itree (crisE.{g} «Σ») Rs) (itree (crisE.{g} «Σ») Rt))
    (rr : retr_type «Σ» Rs Rt) (ps pt : Bool)
    (src : itree (crisE.{g} «Σ») Rs)
    (tgt : itree (crisE.{g} «Σ») Rt) :
    (let RR := cris_r rr; sim RR ps pt src tgt) ⊢ sim rr ps pt src tgt :=
  BIBase.Entails.rfl

@[rocq_alias abstract_ret_rel_gen]
theorem abstract_ret_rel_gen
    {«Σ» : GRA.{g+1}} {Rs : Type rs} {Rt : Type rt}
    (sim : retr_type «Σ» Rs Rt → Bool → Bool →
      retr_type «Σ» (itree (crisE.{g} «Σ») Rs) (itree (crisE.{g} «Σ») Rt))
    (f : iProp «Σ» → iProp «Σ») (rr : retr_type «Σ» Rs Rt) (ps pt : Bool)
    (src : itree (crisE.{g} «Σ») Rs)
    (tgt : itree (crisE.{g} «Σ») Rt) :
    (let RR := cris_r rr; f (sim RR ps pt src tgt)) ⊢ f (sim rr ps pt src tgt) :=
  BIBase.Entails.rfl

macro "_cShowR" : tactic =>
  `(tactic| try unfold cris_r at *)

macro "cShowR" : tactic =>
  `(tactic| try _cShowR)

macro "_cHideR" : tactic =>
  `(tactic| try skip)

macro "cHideR" : tactic =>
  `(tactic| try (cShowR; _cHideR))

@[reducible, rocq_alias cris_s]
def cris_s {A : Type u} (K : A) := K

@[rocq_alias abstract_cont_src]
theorem abstract_cont_src
    {«Σ» : GRA.{g+1}} {Rs : Type rs} {Rt : Type rt} {T : Type t}
    (sim : retr_type «Σ»
      (itree (crisE.{g} «Σ») Rs) (itree (crisE.{g} «Σ») Rt))
    (itrs : itree (crisE.{g} «Σ») T)
    (K : T → itree (crisE.{g} «Σ») Rs)
    (itrt : itree (crisE.{g} «Σ») Rt) :
    (let CONT := cris_s K; sim (r <- itrs ;; CONT r) itrt) ⊢
      sim (r <- itrs ;; K r) itrt :=
  BIBase.Entails.rfl

@[rocq_alias abstract_cont_src_gen]
theorem abstract_cont_src_gen
    {«Σ» : GRA.{g+1}} {Rs : Type rs} {Rt : Type rt} {T : Type t}
    (sim : retr_type «Σ»
      (itree (crisE.{g} «Σ») Rs) (itree (crisE.{g} «Σ») Rt))
    (f : iProp «Σ» → iProp «Σ»)
    (itrs : itree (crisE.{g} «Σ») T)
    (K : T → itree (crisE.{g} «Σ») Rs)
    (itrt : itree (crisE.{g} «Σ») Rt) :
    (let CONT := cris_s K; f (sim (r <- itrs ;; CONT r) itrt)) ⊢
      f (sim (r <- itrs ;; K r) itrt) :=
  BIBase.Entails.rfl

@[rocq_alias abstract_tau_src]
theorem abstract_tau_src
    {«Σ» : GRA.{g+1}} {Rs : Type rs} {Rt : Type rt}
    (sim : retr_type «Σ»
      (itree (crisE.{g} «Σ») Rs) (itree (crisE.{g} «Σ») Rt))
    (itrs : itree (crisE.{g} «Σ») Rs)
    (itrt : itree (crisE.{g} «Σ») Rt) :
    (let CONT := cris_s itrs; sim (Tau CONT) itrt) ⊢
      sim (Tau itrs) itrt :=
  BIBase.Entails.rfl

@[rocq_alias abstract_tau_src_gen]
theorem abstract_tau_src_gen
    {«Σ» : GRA.{g+1}} {Rs : Type rs} {Rt : Type rt}
    (sim : retr_type «Σ»
      (itree (crisE.{g} «Σ») Rs) (itree (crisE.{g} «Σ») Rt))
    (f : iProp «Σ» → iProp «Σ»)
    (itrs : itree (crisE.{g} «Σ») Rs)
    (itrt : itree (crisE.{g} «Σ») Rt) :
    (let CONT := cris_s itrs; f (sim (Tau CONT) itrt)) ⊢
      f (sim (Tau itrs) itrt) :=
  BIBase.Entails.rfl

macro "_cShowS" : tactic =>
  `(tactic| try unfold cris_s at *)

macro "cShowS" : tactic =>
  `(tactic| try _cShowS)

macro "cHideS" : tactic =>
  `(tactic| (cShowS; cNormS; try skip))

@[reducible, rocq_alias cris_t]
def cris_t {A : Type u} (K : A) := K

@[rocq_alias abstract_cont_tgt]
theorem abstract_cont_tgt
    {«Σ» : GRA.{g+1}} {Rs : Type rs} {Rt : Type rt} {T : Type t}
    (sim : retr_type «Σ»
      (itree (crisE.{g} «Σ») Rs) (itree (crisE.{g} «Σ») Rt))
    (itrs : itree (crisE.{g} «Σ») Rs)
    (itrt : itree (crisE.{g} «Σ») T)
    (K : T → itree (crisE.{g} «Σ») Rt) :
    (let CONT := cris_t K; sim itrs (r <- itrt ;; CONT r)) ⊢
      sim itrs (r <- itrt ;; K r) :=
  BIBase.Entails.rfl

@[rocq_alias abstract_cont_tgt_gen]
theorem abstract_cont_tgt_gen
    {«Σ» : GRA.{g+1}} {Rs : Type rs} {Rt : Type rt} {T : Type t}
    (sim : retr_type «Σ»
      (itree (crisE.{g} «Σ») Rs) (itree (crisE.{g} «Σ») Rt))
    (f : iProp «Σ» → iProp «Σ»)
    (itrs : itree (crisE.{g} «Σ») Rs)
    (itrt : itree (crisE.{g} «Σ») T)
    (K : T → itree (crisE.{g} «Σ») Rt) :
    (let CONT := cris_t K; f (sim itrs (r <- itrt ;; CONT r))) ⊢
      f (sim itrs (r <- itrt ;; K r)) :=
  BIBase.Entails.rfl

@[rocq_alias abstract_tau_tgt]
theorem abstract_tau_tgt
    {«Σ» : GRA.{g+1}} {Rs : Type rs} {Rt : Type rt}
    (sim : retr_type «Σ»
      (itree (crisE.{g} «Σ») Rs) (itree (crisE.{g} «Σ») Rt))
    (itrs : itree (crisE.{g} «Σ») Rs)
    (itrt : itree (crisE.{g} «Σ») Rt) :
    (let CONT := cris_t itrt; sim itrs (Tau CONT)) ⊢
      sim itrs (Tau itrt) :=
  BIBase.Entails.rfl

@[rocq_alias abstract_tau_tgt_gen]
theorem abstract_tau_tgt_gen
    {«Σ» : GRA.{g+1}} {Rs : Type rs} {Rt : Type rt}
    (sim : retr_type «Σ»
      (itree (crisE.{g} «Σ») Rs) (itree (crisE.{g} «Σ») Rt))
    (f : iProp «Σ» → iProp «Σ»)
    (itrs : itree (crisE.{g} «Σ») Rs)
    (itrt : itree (crisE.{g} «Σ») Rt) :
    (let CONT := cris_t itrt; f (sim itrs (Tau CONT))) ⊢
      f (sim itrs (Tau itrt)) :=
  BIBase.Entails.rfl

macro "_cShowT" : tactic =>
  `(tactic| try unfold cris_t at *)

macro "cShowT" : tactic =>
  `(tactic| try _cShowT)

macro "cHideT" : tactic =>
  `(tactic| (cShowT; cNormT; try skip))

/-! ## Main tactic wrappers -/

macro "_cShowTagS" : tactic =>
  `(tactic| try (_cShowS; have TAGS_ : True := True.intro))

macro "_cShowTagT" : tactic =>
  `(tactic| try (_cShowT; have TAGT_ : True := True.intro))

macro "_cShowTagR" : tactic =>
  `(tactic| try (_cShowR; have TAGR_ : True := True.intro))

macro "_cHideTagS" : tactic =>
  `(tactic| try (_cShowS; cHideS))

macro "_cHideTagT" : tactic =>
  `(tactic| try (_cShowT; cHideT))

macro "_cHideTagR" : tactic =>
  `(tactic| try (_cShowR; cHideR))

macro "cStepS" : tactic =>
  `(tactic| (_cShowTagS; iwcase (istep_s) (wstep_s); _cHideTagS))

macro "cStepT" : tactic =>
  `(tactic| (_cShowTagT; iwcase (istep_t) (wstep_t); _cHideTagT))

macro "cStepsS" : tactic =>
  `(tactic| (_cShowTagS; iwcase (isteps_s) (wsteps_s); _cHideTagS))

macro "cStepsT" : tactic =>
  `(tactic| (_cShowTagT; iwcase (isteps_t) (wsteps_t); _cHideTagT))

/- Rocq `_cStateS`/`_cStateT`: apply the side-specific state rule using the
named points-to hypothesis, return the updated points-to resource under the
same name, and then normalize the continuation.  Keeping this separate from
`cStepS`/`cStepT` is important: the user chooses exactly which spatial
hypothesis is consumed, just as with Rocq's `iSplitL H`. -/
macro "_cStateS" irule:ident wrule:ident H:ident : tactic => do
  let irule ← `(pmTerm| $irule:ident)
  let wrule ← `(pmTerm| $wrule:ident)
  let Hpat ← `(introPat| $H:ident)
  `(tactic|
    (_cShowTagS
     cNormS
     iwcase
       (iapply $irule
        isplitl [$H] <;> try iexact $H
        iintro $Hpat)
       (iapply $wrule
        isplitl [$H] <;> try iexact $H
        iintro $Hpat)
     try simp only
     cNormS
     _cHideTagS))

macro "_cStateT" irule:ident wrule:ident H:ident : tactic => do
  let irule ← `(pmTerm| $irule:ident)
  let wrule ← `(pmTerm| $wrule:ident)
  let Hpat ← `(introPat| $H:ident)
  `(tactic|
    (_cShowTagT
     cNormT
     iwcase
       (iapply $irule
        isplitl [$H] <;> try iexact $H
        iintro $Hpat)
       (iapply $wrule
        isplitl [$H] <;> try iexact $H
        iintro $Hpat)
     try simp only
     cNormT
     _cHideTagT))

macro "cGetS" H:ident : tactic =>
  `(tactic| _cStateS isim_sget_src wsim_sget_src $H)

macro "cGetT" H:ident : tactic =>
  `(tactic| _cStateT isim_sget_tgt wsim_sget_tgt $H)

macro "cPutS" H:ident : tactic =>
  `(tactic| _cStateS isim_sput_src wsim_sput_src $H)

macro "cPutT" H:ident : tactic =>
  `(tactic| _cStateT isim_sput_tgt wsim_sput_tgt $H)

syntax (name := cStepAs) "cStep" " as " "(" rcasesPat ")" : tactic

macro "cStep" : tactic =>
  `(tactic|
    (_cShowTagS; _cShowTagT; _cShowTagR
     iwcase (istep) (wstep)
     _cHideTagS; _cHideTagT; _cHideTagR))

macro_rules
  | `(tactic| cStep as ($name:rcasesPat)) =>
      `(tactic|
        (_cShowTagS; _cShowTagT
         iwcase (istep as ($name)) (wstep as ($name))
         _cHideTagS; _cHideTagT))

syntax (name := cForceSArg) "cForceS" colGt term : tactic
syntax (name := cForceTArg) "cForceT" colGt term : tactic

macro "cForceS" : tactic =>
  `(tactic| (_cShowTagS; iwcase (iforce_s) (wforce_s); _cHideTagS))

macro_rules
  | `(tactic| cForceS $p:term) =>
      `(tactic| (_cShowTagS; iwcase (iforce_s $p:term) (wforce_s $p:term); _cHideTagS))

macro "cForceT" : tactic =>
  `(tactic| (_cShowTagT; iwcase (iforce_t) (wforce_t); _cHideTagT))

macro_rules
  | `(tactic| cForceT $p:term) =>
      `(tactic| (_cShowTagT; iwcase (iforce_t $p:term) (wforce_t $p:term); _cHideTagT))

macro "cForcesS" : tactic =>
  `(tactic| (_cShowTagS; iwcase (iforces_s) (wforces_s); _cHideTagS))

macro "cForcesT" : tactic =>
  `(tactic| (_cShowTagT; iwcase (iforces_t) (wforces_t); _cHideTagT))

macro "cInlineS" : tactic =>
  `(tactic| (_cShowTagS; iwcase (iinline_s) (winline_s); _cHideTagS))

syntax (name := cInlineSArg) "cInlineS" colGt term : tactic

macro_rules
  | `(tactic| cInlineS $p:term) =>
      `(tactic| (_cShowTagS; iwcase (iinline_s $p:term) (winline_s $p:term); _cHideTagS))

macro "cInlineT" : tactic =>
  `(tactic| (_cShowTagT; iwcase (iinline_t) (winline_t); _cHideTagT))

syntax (name := cInlineTArg) "cInlineT" colGt term : tactic

macro_rules
  | `(tactic| cInlineT $p:term) =>
      `(tactic| (_cShowTagT; iwcase (iinline_t $p:term) (winline_t $p:term); _cHideTagT))

macro "cCall" "[" hs:ident* "]" " as " "("
    vret:rcasesPat ")" ist:ident : tactic =>
  `(tactic|
    (_cShowTagS; _cShowTagT
     iwcase
       (icall [$hs*] as ($vret) $ist)
       (wcall [$hs*] as ($vret) $ist)
     _cHideTagS; _cHideTagT))

macro "cSpawn" " as " "(" ntid:rcasesPat ")" : tactic =>
  `(tactic|
    (_cShowTagS; _cShowTagT
     iwcase (ispawn as ($ntid)) (wspawn as ($ntid))
     _cHideTagS; _cHideTagT))

macro "cYield" "[" hs:ident* "]" ist:ident : tactic =>
  `(tactic|
    (_cShowTagS; _cShowTagT
     iwcase
       (iyield [$hs*] $ist)
       (wyield [$hs*] $ist)
     _cHideTagS; _cHideTagT))

macro "cBind" RR:term " as " "("
    r_s:rcasesPat r_t:rcasesPat ")" q:ident : tactic =>
  `(tactic|
    (_cShowTagS; _cShowTagT
     iwcase
       (ibind $RR:term as ($r_s $r_t) $q)
       (wbind $RR:term as ($r_s $r_t) $q)
     _cHideTagS; _cHideTagT))

macro "cBind" RR:ident "[" hs:ident* "]" " as " "("
    r_s:rcasesPat r_t:rcasesPat ")" q:ident : tactic =>
  `(tactic|
    (_cShowTagS; _cShowTagT
     iwcase
       (ibind $RR:ident [$hs*] as ($r_s $r_t) $q)
       (wbind $RR:ident [$hs*] as ($r_s $r_t) $q)
     _cHideTagS; _cHideTagT))

macro "cIst " ist:ident " with " h:specPat : tactic =>
  `(tactic| iwcase (iIst $ist with $h) (wIst $ist with $h))

elab "_clear_ibot " h:ident : tactic => do
  let lctx ← getLCtx
  for decl in lctx do
    if decl.userName == h.getId then
      let ty ← instantiateMVars decl.type
      if containsConst ``ibot ty then
        evalTac (← `(tactic| try clear $h:ident))
      return

macro "cByCoind " CIH:ident : tactic =>
  `(tactic| iwcase (iby_coind $CIH) (wby_coind $CIH))

elab "cCoind " CIH:ident g:ident LEg:ident : tactic => do
  evalTac (← `(tactic|
    (istop
     first | apply wsim_coind | apply isim_coind
     intro $g:ident
     intro $LEg:ident
     intro $CIH:ident
     try dsimp only
     try destruct_quant $CIH:ident
     _clear_ibot $LEg:ident)))

elab "cCoind " CIH:ident g:ident LEg:ident " with " "(" ids:ident+ ")" : tactic => do
  -- Coq performs `iStopProof` before packing the generalized variables.
  evalTac (← `(tactic| istop))
  let idArr := ids
  let last := idArr[idArr.size - 1]!
  evalTac (← `(tactic| revert $last:ident))
  for i in [0:idArr.size - 1] do
    let idx := idArr.size - 2 - i
    let id := idArr[idx]!
    evalTac (← `(tactic| combine_quant $id:ident))
  evalTac (← `(tactic|
    (first | apply wsim_coind | apply isim_coind
     intro $g:ident
     intro $LEg:ident
     intro $CIH:ident)))
  if idArr.size == 1 then
    let id := idArr[0]!
    evalTac (← `(tactic| intro $id:ident))
  else
    let pack := mkIdent (← mkFreshUserName `packed)
    evalTac (← `(tactic| intro $pack:ident))
    let mut cur := pack
    for i in [0:idArr.size - 2] do
      let id := idArr[i]!
      let rest := mkIdent (← mkFreshUserName `packed)
      evalTac (← `(tactic| rcases $cur:ident with ⟨$id:ident, $rest:ident⟩))
      cur := rest
    let penultimate := idArr[idArr.size - 2]!
    let last := idArr[idArr.size - 1]!
    evalTac (← `(tactic|
      rcases $cur:ident with ⟨$penultimate:ident, $last:ident⟩))
  evalTac (← `(tactic|
    (try dsimp only
     try destruct_quant $CIH:ident
     _clear_ibot $LEg:ident)))

macro "cCoind " CIH:ident g:ident LEg:ident " with "
    stSrc:ident stTgt:ident : tactic =>
  `(tactic| cCoind $CIH $g $LEg with ($stSrc $stTgt))

end CRIS
