/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.WSim
public import CRIS.Modules.SModTr
public import CRIS.IrisSystem.Invariants
public import CRIS.ProofMode.HNorm
public import CRIS.ProofMode.HNormInstances
public meta import Lean.Elab.Tactic
public meta import Iris.Std.RocqPorting
public meta import CRIS.Lib.AList

@[expose] public section

/-! # Common MSim tactic helpers

Lean port of the helper lemmas and tactics used by the coinduction scripts in
`theories/simulations/msim/TacticsCommon.v`.

Coq-to-Lean tactic mapping used in this file:

* `refine (f_equal f _)` -> `apply congrArg f`.
* `inv X; ...; ss` -> `cases X; ...; simp_all` for the string-specific wrapper.
* `econs` for list `NoDup` -> Lean constructors plus local simplification.
* `iApply precise_sep; iSplit` -> `iapply precise_sep; isplit`.
* `revert tm; first [apply combine_quant | apply combine_quant_dep]` -> the same
  ordered Lean `first` sequence; this Coq tactic is not a goal-pattern match.
* `setoid_rewrite destruct_quant(_dep) in H; simpl in H` -> ordered `rw` under a
  bounded `repeat`; this mirrors the Coq rewrite loop on the named hypothesis.
* `eval cbn`/`change` in mask side conditions -> local `dsimp only`/`simp only`.
* Coq `replace_s`/`replace_t` are represented by an equality subgoal followed
  by the simulation goal with the selected program replaced.
* Coq `cNormS`/`cNormT` and their inline variants discharge that equality with
  the generic `HNorm` class chain, and propagate failure of replacement or normalization.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Lean Elab Tactic Meta
open itreeS
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false
set_option linter.dupNamespace false

@[rocq_alias string_app_inv]
theorem string_app_inv (p s s' : String) (EQ : p ++ s = p ++ s') : s = s' := by
  apply String.ext
  have h := congrArg String.toList EQ
  rw [String.toList_append, String.toList_append] at h
  exact List.append_cancel_left h

@[rocq_alias combine_quant]
theorem combine_quant {A : Type u} {B : Type v} (P : A → B → Prop)
    (PR : ∀ ab : A × B, P ab.1 ab.2) : ∀ a b, P a b := by
  intro a b
  exact PR (a, b)

@[rocq_alias combine_quant_dep]
theorem combine_quant_dep {A : Type u} {B : A → Type v}
    (P : ∀ a, B a → Prop)
    (PR : ∀ ab : Sigma B, P ab.1 ab.2) : ∀ a b, P a b := by
  intro a b
  exact PR ⟨a, b⟩

@[rocq_alias destruct_quant]
theorem destruct_quant {A : Type u} {B : Type v} (P : A × B → Prop) :
    (∀ a : A × B, P a) ↔ (∀ (a : A) (b : B), P (a, b)) := by
  constructor
  · intro h a b
    exact h (a, b)
  · intro h ab
    rcases ab with ⟨a, b⟩
    exact h a b

@[rocq_alias destruct_quant_dep]
theorem destruct_quant_dep {A : Type u} {F : A → Type v} (P : Sigma F → Prop) :
    (∀ a : Sigma F, P a) ↔ (∀ (a : A) (b : F a), P ⟨a, b⟩) := by
  constructor
  · intro h a b
    exact h ⟨a, b⟩
  · intro h ab
    rcases ab with ⟨a, b⟩
    exact h a b

macro "cong " f:term : tactic =>
  `(tactic| apply congrArg $f)

macro "combine_quant " tm:ident : tactic =>
  `(tactic| (revert $tm:ident; first | apply combine_quant | apply combine_quant_dep))

macro "destruct_quant " h:ident : tactic =>
  `(tactic|
    (repeat (first | rw [destruct_quant] at $h:ident | rw [destruct_quant_dep] at $h:ident)
     try dsimp only at $h:ident))

macro "inv_string " h:ident : tactic =>
  `(tactic|
    (cases $h:ident
     repeat
       (first
        | rename_i $h:ident
          replace $h:ident := string_app_inv _ _ _ $h:ident)
     try simp_all))

macro "prove_nodup" : tactic =>
  `(tactic|
    (repeat
      (constructor
       · simp_all
       · skip)
     try simp_all))

macro "prove_precise" : tactic =>
  `(tactic|
    (repeat (iapply precise_sep; isplit)
     first | iapply precise_pure | iapply precise_own | iapply precise_Own))

macro "unfold_mod" : tactic =>
  `(tactic| (try dsimp only [Mod.scopes, Mod.fnsems]))

macro "prove_inline_cond" : tactic =>
  `(tactic|
    (try assumption
     try unfold ISim.fl_src at *
     try unfold ISim.fl_tgt at *
     try assumption
     try dsimp only [SB.sandbox_body]
     try simp only
     try assumption
     try rfl))

macro "prove_sb_cond" : tactic =>
  `(tactic| (repeat intro; try simp_all))

macro "unfold_cris_defs" : tactic =>
  `(tactic|
    (try unfold SB.sandbox_body
     try unfold cfunU cfunN ccallU ccallN cput cgetU cgetN
     try unfold SModTr.trans_fnsem
     -- Rocq's trailing `/=` reduces the now-concrete `fsp_some` branch of
     -- `SModTr.HoareFun`.  Lean's empty `dsimp only` performs only
     -- beta/iota/zeta reduction and therefore used to leave `HoareFun`
     -- stuck, preventing the following `hnorm_itr` from seeing its first
     -- `Take`.  List the two transparent heads that Rocq simplifies here.
     try dsimp only [fsp_some, SModTr.HoareFun]))

theorem cNorm_entails_replace
    {PROP : Type u} [BI PROP] {A : Type v} (Φ : A → PROP)
    {Δ : PROP} {old new : A}
    (EQ : old = new) (H : Δ ⊢ Φ new) : Δ ⊢ Φ old := by
  cases EQ
  exact H

macro "iIntrosFresh " h:ident : tactic =>
  `(tactic| iintro $h:ident)

theorem sandbox_fnsemmap_lookup_dom_of_some.{g} {«Σ» : GRA.{g+1}}
    {m : Mod.t.{g} «Σ»} {k : fname} {f : fbody.{g} «Σ»}
    (hlookup : PartialMap.get? (sandbox_fnsemmap.{g} (Mod.fnsems m)) k =
      some (some f)) :
    k ∈ FinMapDom.dom (Mod.fnsems m) := by
  change (PartialMap.get? (Mod.fnsems m) k).isSome = true
  rw [sandbox_fnsemmap_lookup] at hlookup
  cases h : PartialMap.get? (Mod.fnsems m) k with
  | none => simp [h] at hlookup
  | some opt =>
      cases opt with
      | none => simp [h] at hlookup
      | some _ => simp

theorem sandbox_fnsemmap_lookup_add_l.{g} {«Σ» : GRA.{g+1}}
    {m1 m2 : Mod.t.{g} «Σ»} {k : fname} {f : fbody.{g} «Σ»}
    (hwf : Mod.wf (m1 ★ m2))
    (hlookup : PartialMap.get? (sandbox_fnsemmap.{g} (Mod.fnsems m1)) k =
      some (some f)) :
    PartialMap.get? (sandbox_fnsemmap.{g} (Mod.fnsems (m1 ★ m2))) k =
      some (some f) := by
  rw [sandbox_fnsemmap_lookup, lookup_fnsems_l_2 m1 m2 k hwf
    (sandbox_fnsemmap_lookup_dom_of_some hlookup)]
  simpa only [sandbox_fnsemmap_lookup] using hlookup

theorem sandbox_fnsemmap_lookup_add_r.{g} {«Σ» : GRA.{g+1}}
    {m1 m2 : Mod.t.{g} «Σ»} {k : fname} {f : fbody.{g} «Σ»}
    (hwf : Mod.wf (m1 ★ m2))
    (hlookup : PartialMap.get? (sandbox_fnsemmap.{g} (Mod.fnsems m2)) k =
      some (some f)) :
    PartialMap.get? (sandbox_fnsemmap.{g} (Mod.fnsems (m1 ★ m2))) k =
      some (some f) := by
  rw [sandbox_fnsemmap_lookup, lookup_fnsems_r_2 m1 m2 k hwf
    (sandbox_fnsemmap_lookup_dom_of_some hlookup)]
  simpa only [sandbox_fnsemmap_lookup] using hlookup

public meta section

def evalSeq (tac : TSyntax ``Lean.Parser.Tactic.tacticSeq) : TacticM Unit := do
  evalTactic (← `(tactic| ($tac:tacticSeq)))

def evalTac (stx : TSyntax `tactic) : TacticM Unit :=
  evalTactic stx

def headName? (e : Expr) : Option Name :=
  e.consumeMData.getAppFn.constName?

def hasHead (e : Expr) (name : Name) : Bool :=
  headName? e == some name

partial def exposeReducibleHeadUntil (stop : List Name) (e : Expr)
    (fuel : Nat := 16) : MetaM Expr := do
  let e ← instantiateMVars e
  let e := e.consumeMData
  if stop.any (fun n => e.getAppFn.constName? == some n) then
    return e
  match fuel with
  | 0 => return e
  | fuel + 1 =>
      match (← withTransparency .reducible <| unfoldDefinition? e) with
      | some e' => exposeReducibleHeadUntil stop e' fuel
      | none => return e

def parseModAdd? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← exposeReducibleHeadUntil [``Mod.add] e
  let e := e.consumeMData
  unless e.getAppFn.constName? == some ``Mod.add do
    return none
  let args := e.getAppArgs
  unless 3 ≤ args.size do
    return none
  return some (args[args.size - 2]!, args[args.size - 1]!)

def applySandboxFnsemLookupLift (goal : MVarId) (hwf : Expr)
    (theoremName : Name) : TacticM MVarId :=
  goal.withContext do
    let premises ← goal.applyConst theoremName
      (cfg := { newGoals := .all, synthAssignedInstances := false })
    let [wfGoal, lookupGoal] := premises |
      throwError "function lookup lift produced an unexpected premise shape"
    wfGoal.withContext do
      let proofType ← inferType hwf
      let target ← instantiateMVars (← wfGoal.getType)
      unless (← isDefEq proofType target) do
        throwError "function lookup lift received the wrong well-formedness proof"
      wfGoal.assign hwf
    return lookupGoal

partial def solveSandboxFnsemLookupCore (goal : MVarId) (m hwf : Expr)
    (trySolveLeaf : MVarId → TacticM Bool) : Nat → TacticM Unit
  | 0 => throwError "function lookup search exhausted its recursion fuel"
  | fuel + 1 => goal.withContext do
      match (← parseModAdd? m) with
      | none =>
          unless (← trySolveLeaf goal) do
            throwError "function lookup was not found in the leaf module"
      | some (m1, m2) =>
          let hwfParts ← mkAppM ``Mod.add_wf_inv #[m1, m2, hwf]
          let hwf1 ← mkAppM ``And.left #[hwfParts]
          let hwfTail ← mkAppM ``And.right #[hwfParts]
          let hwf2 ← mkAppM ``And.left #[hwfTail]
          let saved ← saveState
          try
            let child ← applySandboxFnsemLookupLift goal hwf
              ``sandbox_fnsemmap_lookup_add_l
            solveSandboxFnsemLookupCore child m1 hwf1 trySolveLeaf fuel
          catch _ =>
            saved.restore
            let child ← applySandboxFnsemLookupLift goal hwf
              ``sandbox_fnsemmap_lookup_add_r
            solveSandboxFnsemLookupCore child m2 hwf2 trySolveLeaf fuel

/--
Search `m` from left to right for the lookup represented by `goal`.  The leaf
callback must return `true` exactly when it closed its goal.  On failure this
function restores the complete tactic state before rethrowing the error.
-/
def solveSandboxFnsemLookup (goal : MVarId) (m hwf : Expr)
    (trySolveLeaf : MVarId → TacticM Bool) (fuel : Nat := 32) : TacticM Unit := do
  let saved ← saveState
  try
    solveSandboxFnsemLookupCore goal m hwf trySolveLeaf fuel
  catch ex =>
    saved.restore
    throw ex

def setAppArg (args : Array Expr) (idx : Nat) (val : Expr) : Array Expr :=
  (List.zip (List.range args.size) args.toList |>.map (fun (ia : Nat × Expr) =>
    if ia.1 = idx then val else ia.2)).toArray

partial def containsConst (name : Name) (e : Expr) : Bool :=
  let e := e.consumeMData
  hasHead e name ||
    match e with
    | .app f a => containsConst name f || containsConst name a
    | .lam _ ty body _ => containsConst name ty || containsConst name body
    | .forallE _ ty body _ => containsConst name ty || containsConst name body
    | .letE _ ty val body _ =>
        containsConst name ty || containsConst name val || containsConst name body
    | .mdata _ body => containsConst name body
    | .proj _ _ body => containsConst name body
    | _ => false

def hasHeadOrContains (e : Expr) (name : Name) : Bool :=
  hasHead e name || containsConst name e

def lastArg? (e : Expr) : Option Expr :=
  let args := e.consumeMData.getAppArgs
  if h : args.size = 0 then
    none
  else
    some args[args.size - 1]!

def penultimateArg? (e : Expr) : Option Expr :=
  let args := e.consumeMData.getAppArgs
  if h : args.size < 2 then
    none
  else
    some args[args.size - 2]!

inductive CNormSide where
  | source
  | target

def cNormIsimName : Name := .str (.str .anonymous "CRIS") "isim"
def cNormWsimName : Name := .str (.str .anonymous "CRIS") "wsim"
def cNormWsimDefName : Name := .str (.str .anonymous "CRIS") "wsim_def"

def cNormSetArg (args : Array Expr) (idx : Nat) (val : Expr) : Array Expr :=
  (List.zip (List.range args.size) args.toList |>.map (fun (ia : Nat × Expr) =>
    if ia.1 = idx then val else ia.2)).toArray

def cNormSimArgIndices? (goal : Expr) : TacticM (Option (Nat × Nat)) := do
  let goal := goal.consumeMData
  let head := goal.getAppFn.constName?
  let args := goal.getAppArgs
  if head == some cNormIsimName then
    if h : args.size < 2 then
      throwError "cNorm: unexpected `isim` argument shape"
    else
      return some (args.size - 2, args.size - 1)
  else if head == some cNormWsimName || head == some cNormWsimDefName then
    if h : args.size < 2 then
      throwError "cNorm: unexpected `wsim` argument shape"
    else
      return some (args.size - 2, args.size - 1)
  else
    return none

def cNormSimArgIndices (goal : Expr) : TacticM (Nat × Nat) := do
  let some indices ← cNormSimArgIndices? goal |
    throwError "cNorm: goal is not an `isim`/`wsim` proof-mode entailment"
  return indices

def cNormStateProg? (e : Expr) : Option (Expr × Expr) := do
  let e := e.consumeMData
  if e.getAppFn.constName? != some ``Prod.mk then
    none
  let args := e.getAppArgs
  if args.size != 4 then
    none
  some (args[2]!, args[3]!)

def cNormReplacePairProg (pair : Expr) (newProg : Expr) : TacticM Expr := do
  let pair := pair.consumeMData
  unless pair.getAppFn.constName? == some ``Prod.mk do
    throwError "cNorm: simulation state is not a pair"
  let args := pair.getAppArgs
  unless args.size == 4 do
    throwError "cNorm: unexpected state-pair shape"
  return mkAppN pair.getAppFn #[args[0]!, args[1]!, args[2]!, newProg]

def cNormReplaceSimArg (goal : Expr) (idx : Nat) (newPair : Expr) : Expr :=
  let goal := goal.consumeMData
  mkAppN goal.getAppFn (cNormSetArg goal.getAppArgs idx newPair)

structure CNormLocation where
  oldProg : Expr
  replace : Expr → Expr

/-- Locate the simulation under either of the two goal shapes accepted by the
Rocq `replace_s`/`replace_t` tactics: `rel its itt` and `P ∗ rel its itt`. -/
def cNormLocation? (side : CNormSide) (goal : Expr) :
    TacticM (Option CNormLocation) := do
  let goal := goal.consumeMData
  -- Coq: | |- environments.envs_entails ?env (?rel ?its ?itt) =>
  -- Coq: | |- environments.envs_entails ?env (?P ∗ (?rel ?its ?itt))%I =>
  let frame := goal.isAppOfArity ``BIBase.sep 4
  let rel := if frame then goal.appArg!.consumeMData else goal
  if rel.getAppNumArgs < 2 then return none
  -- Changing the penultimate argument of a dependent application (e.g.
  -- the domain of a BI universal) would invalidate the last argument.
  let .forallE _ _ body _ ← whnf (← inferType rel.appFn!.appFn!) | return none
  if body.hasLooseBVars then return none
  let idx := rel.getAppNumArgs - (match side with | .source => 2 | .target => 1)
  return some {
    oldProg := rel.getAppArgs[idx]!
    replace := fun prog =>
      let updated := cNormReplaceSimArg rel idx prog
      if frame then mkApp goal.appFn! updated else updated
  }

/-- Lean implementation of the common core of Rocq's `replace_s` and
`replace_t`.  The equality goal is deliberately first, matching the goal order
expected by the baseline's bracketed tactic. -/
def cNormReplace (side : CNormSide) : TacticM Unit := do
  let goals ← getUnsolvedGoals
  let main :: rest := goals | throwError "replace: no goals"
  let (pmGoal, irisGoal) ← Iris.ProofMode.startProofMode main
  pmGoal.withContext do
    let goal ← instantiateMVars irisGoal.goal
    let some location ← cNormLocation? side goal |
      throwError "replace: goal is not an `isim`/`wsim` proof-mode entailment"
    let progTy ← inferType location.oldProg
    let newProg ← mkFreshExprMVar progTy
    let eqGoal ← mkFreshExprSyntheticOpaqueMVar
      (← mkEq location.oldProg newProg) (← pmGoal.getTag)
    let replacedGoal := location.replace newProg
    let mainProof ← mkFreshExprSyntheticOpaqueMVar
      (Iris.ProofMode.IrisGoal.toExpr { irisGoal with goal := replacedGoal })
      (← pmGoal.getTag)
    let phi ← withLocalDeclD `itr progTy fun itr =>
      mkLambdaFVars #[itr] (location.replace itr)
    let proof ← mkAppM ``cNorm_entails_replace #[phi, eqGoal, mainProof]
    pmGoal.assign proof
    replaceMainGoal (eqGoal.mvarId! :: mainProof.mvarId! :: rest)

elab "replace_s" : tactic =>
  cNormReplace .source

elab "replace_t" : tactic =>
  cNormReplace .target

@[ipm_class]
class CProgNormS {«Σ» : GRA.{g+1}} {R : Type r}
    (old : itree (crisE.{g} «Σ») R)
    (new : outParam (itree (crisE.{g} «Σ») R)) where
  eq : old = new

@[ipm_class]
class CProgNormT {«Σ» : GRA.{g+1}} {R : Type r}
    (old : itree (crisE.{g} «Σ») R)
    (new : outParam (itree (crisE.{g} «Σ») R)) where
  eq : old = new

class COptionNorm {X : Type u} (old : Option X) (new : outParam (Option X)) where
  eq : old = new

class CProgNormNormal {«Σ» : GRA.{g+1}} {R : Type r}
    (prog : itree (crisE.{g} «Σ») R) where
  trivial : True

section CProgNormInstances

universe g r s t u

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}}
variable {α : GAT.t.{g+1}} {β : GATIntp.t (iProp «Σ») α}

instance cOptionNorm_some {X : Type u} (x : X) :
    COptionNorm (some x) (some x) where
  eq := rfl

instance cOptionNorm_map_some {X : Type u} {Y : Type v}
    (f : X → Y) {mx : Option X} {x : X}
    [h : COptionNorm mx (some x)] :
    COptionNorm (Option.map f mx) (some (f x)) where
  eq := by
    rw [h.eq]
    rfl

instance cOptionNorm_any_downcast_upcast {X : aType.{g}} (x : X) :
    COptionNorm (Any.downcast (T := X) (Any.upcast x)) (some x) where
  eq := by
    exact Any.upcast_downcast x

instance cProgNormNormal_call_src {R : Type r} (fn : String) (arg : Any.t.{g})
    (k : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_call_src («Σ» := «Σ») fn arg k) where
  trivial := True.intro

instance cProgNormNormal_call_tgt {R : Type r} (fn : String) (arg : Any.t.{g})
    (k : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_call_tgt («Σ» := «Σ») fn arg k) where
  trivial := True.intro

instance cProgNormNormal_spawn_src {R : Type r} (fn : String) (arg : Any.t.{g})
    (k : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_spawn_src («Σ» := «Σ») fn arg k) where
  trivial := True.intro

instance cProgNormNormal_spawn_tgt {R : Type r} (fn : String) (arg : Any.t.{g})
    (k : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_spawn_tgt («Σ» := «Σ») fn arg k) where
  trivial := True.intro

instance cProgNormNormal_yield_src {R : Type r} (tid : Nat)
    (k : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_yield_src («Σ» := «Σ») tid k) where
  trivial := True.intro

instance cProgNormNormal_yield_tgt {R : Type r} (tid : Nat)
    (k : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_yield_tgt («Σ» := «Σ») tid k) where
  trivial := True.intro

instance cProgNormNormal_gettid_src {R : Type r}
    (k : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_gettid_src («Σ» := «Σ») k) where
  trivial := True.intro

instance cProgNormNormal_gettid_tgt {R : Type r}
    (k : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_gettid_tgt («Σ» := «Σ») k) where
  trivial := True.intro

instance cProgNormNormal_io_src {R : Type r} {O I : Type (g+1)}
    (fn : String) (arg : O) (k : I → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_io_src («Σ» := «Σ») fn arg k) where
  trivial := True.intro

instance cProgNormNormal_io_tgt {R : Type r} {O I : Type (g+1)}
    (fn : String) (arg : O) (k : I → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_io_tgt («Σ» := «Σ») fn arg k) where
  trivial := True.intro

instance cProgNormNormal_choose_src {R : Type r} (X : Type (g+1))
    (k : X → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_choose_src («Σ» := «Σ») (X := X) k) where
  trivial := True.intro

instance cProgNormNormal_choose_tgt {R : Type r} (X : Type (g+1))
    (k : X → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_choose_tgt («Σ» := «Σ») (X := X) k) where
  trivial := True.intro

instance cProgNormNormal_take_src {R : Type r} (X : Type (g+1))
    (k : X → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_take_src («Σ» := «Σ») (X := X) k) where
  trivial := True.intro

instance cProgNormNormal_take_tgt {R : Type r} (X : Type (g+1))
    (k : X → itree (crisE.{g} «Σ») R) :
  CProgNormNormal (msim_take_tgt («Σ» := «Σ») (X := X) k) where
  trivial := True.intro

class CMaskPass {X : Type (g+1)} (msk : emask.{g} «Σ»)
    (ev : crisE.{g} «Σ» X) where
  eq : (msk X ev || SB.msk_default X ev) = true

/- Give the Rocq-style `hnorm` chain the same mask-pass evidence used by the
program normalizer.  Matching `HNormReduce` directly is important here: Lean's
typeclass search cannot reliably reconstruct the dependent mask and event from
the Boolean expression expected by `HNormBool`. -/
instance (priority := default + 10) hNormReduce_SB_vis_pass
    {R : Type r}
    {X : Type (g+1)} (msk : emask.{g} «Σ») (ev : crisE.{g} «Σ» X)
    (k : X → itree (crisE.{g} «Σ») R) [h : CMaskPass msk ev] :
    HNormReduce (SB.sandbox msk) (Vis ev k)
      (Vis ev (fun x => SB.sandbox msk (k x))) false where
  HNormReduce_equal := by
    rw [SBRed.vis, h.eq]
    rfl

instance (priority := default + 30) hNormReduce_SB_vis_ret_pass
    {X : Type (g+1)} (msk : emask.{g} «Σ») (ev : crisE.{g} «Σ» X)
    [h : CMaskPass msk ev] :
    HNormReduce (SB.sandbox msk) (Vis ev (fun x => Ret x))
      (Vis ev (fun x => Ret x)) false where
  HNormReduce_equal := by
    rw [SBRed.vis, h.eq]
    change Vis ev (fun x => SB.sandbox msk (Ret x)) =
      Vis ev (fun x => Ret x)
    simp only [SBRed.ret]

/- The sandbox always exposes the two nondeterministic core events.  State the
raw embedding variants explicitly because `HNormExpand_trigger` has already
erased the source subevent type by the time the surrounding sandbox reduces. -/
instance (priority := default + 20) hNormReduce_SB_vis_core_choose_raw
    {R : Type r} (msk : emask.{g} «Σ») (X : Type (g+1))
    (k : X → itree (crisE.{g} «Σ») R) :
    HNormReduce (SB.sandbox msk)
      (Vis
        (sum1.inr1 (sum1.inr1 (sum1.inr1 (coreE.Choose X))) :
          crisE.{g} «Σ» X) k)
      (Vis
        (sum1.inr1 (sum1.inr1 (sum1.inr1 (coreE.Choose X))) :
          crisE.{g} «Σ» X)
        (fun x => SB.sandbox msk (k x))) false where
  HNormReduce_equal := by
    rw [SBRed.vis]
    simp [SB.msk_default]

instance (priority := default + 20) hNormReduce_SB_vis_core_take_raw
    {R : Type r} (msk : emask.{g} «Σ») (P : Prop)
    (k : EventProp.{g} P → itree (crisE.{g} «Σ») R) :
    HNormReduce (SB.sandbox msk)
      (Vis
        (sum1.inr1 (sum1.inr1
          (sum1.inr1 (coreE.Take (EventProp.{g} P)))) :
          crisE.{g} «Σ» (EventProp.{g} P)) k)
      (Vis
        (sum1.inr1 (sum1.inr1
          (sum1.inr1 (coreE.Take (EventProp.{g} P)))) :
          crisE.{g} «Σ» (EventProp.{g} P))
        (fun x => SB.sandbox msk (k x))) false where
  HNormReduce_equal := by
    rw [SBRed.vis]
    simp [SB.msk_default]

instance cMaskPass_msk_true {X : Type (g+1)} (ev : crisE.{g} «Σ» X) :
    CMaskPass (msk_true («Σ» := «Σ»)) ev where
  eq := by
    simp [msk_true]

instance cMaskPass_msk_scp_true_ag (scp : List String)
    {X : Type (g+1)} (ev : agE.{g} «Σ» X) :
    CMaskPass (msk_scp scp msk_true)
      (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev) where
  eq := by
    cases ev <;> simp [msk_scp, msk_true, SB.msk_default, subevent_ag_cris_eq]

instance cMaskPass_msk_scp_true_ag_raw (scp : List String)
    {X : Type (g+1)} (ev : agE.{g} «Σ» X) :
    CMaskPass (msk_scp scp msk_true)
      (sum1.inl1 ev : crisE.{g} «Σ» X) where
  eq := by
    cases ev <;> simp [msk_scp, msk_true, SB.msk_default]

instance cMaskPass_msk_scp_true_call (scp : List String)
    {X : Type (g+1)} (ev : callE.{g} X) :
    CMaskPass (msk_scp scp msk_true)
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ») X ev) where
  eq := by
    cases ev <;> simp [msk_scp, msk_true, SB.msk_default, subevent_call_cris_eq]

instance cMaskPass_msk_scp_true_call_raw (scp : List String)
    {X : Type (g+1)} (ev : callE.{g} X) :
    CMaskPass (msk_scp scp msk_true)
      (sum1.inr1 (sum1.inl1 ev) : crisE.{g} «Σ» X) where
  eq := by
    cases ev <;> simp [msk_scp, msk_true, SB.msk_default]

/- `Mod.trans` runs function bodies under `msk_real`.  Calls are unaffected by
that restriction, so expose the same pass evidence for the real wrapper.  The
raw form is needed after normalization has reduced the canonical `callE`
embedding. -/
instance cMaskPass_msk_real_scp_true_call (scp : List String)
    {X : Type (g+1)} (ev : callE.{g} X) :
    CMaskPass (msk_real (msk_scp scp msk_true))
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ») X ev) where
  eq := by
    cases ev <;>
      simp [msk_real, msk_scp, msk_true, SB.msk_default,
        subevent_call_cris_eq]

instance cMaskPass_msk_real_scp_true_call_raw (scp : List String)
    {X : Type (g+1)} (ev : callE.{g} X) :
    CMaskPass (msk_real (msk_scp scp msk_true))
      (sum1.inr1 (sum1.inl1 ev) : crisE.{g} «Σ» X) where
  eq := by
    cases ev <;>
      simp [msk_real, msk_scp, msk_true, SB.msk_default]

instance cMaskPass_msk_scp_true_core (scp : List String)
    {X : Type (g+1)} (ev : coreE.{g} X) :
    CMaskPass (msk_scp scp msk_true)
      (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X ev) where
  eq := by
    cases ev <;> simp [msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq]

/- Normalization unfolds the canonical `coreE -< crisE` embedding.  Keep the
raw instance alongside the high-level one because typeclass search does not
invert that reducible embedding when it occurs in an already-normalized term. -/
instance cMaskPass_msk_scp_true_core_raw (scp : List String)
    {X : Type (g+1)} (ev : coreE.{g} X) :
    CMaskPass (msk_scp scp msk_true)
      (sum1.inr1 (sum1.inr1 (sum1.inr1 ev)) : crisE.{g} «Σ» X) where
  eq := by
    cases ev <;> simp [msk_scp, msk_true, SB.msk_default]

abbrev cMaskPass_msk_scp_true_pg_sget (scp : List String) (k : key)
    (h : k.scope ∈ scp) :
    CMaskPass (msk_scp scp msk_true)
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (pgE.SGet k)) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, subevent_pg_cris_eq, h]
    exact bool_decide_eq_true_2 True True.intro

abbrev cMaskPass_msk_scp_true_pg_sget_raw (scp : List String) (k : key)
    (h : k.scope ∈ scp) :
    CMaskPass (msk_scp scp msk_true)
      (sum1.inr1 (sum1.inr1 (sum1.inl1 (pgE.SGet k))) :
        crisE.{g} «Σ» Any.t.{g}) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, h]
    exact bool_decide_eq_true_2 True True.intro

abbrev cMaskPass_msk_scp_true_pg_sput (scp : List String) (k : key) (v : Any.t.{g})
    (h : k.scope ∈ scp) :
    CMaskPass (msk_scp scp msk_true)
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
        EventUnit.{g} (pgE.SPut k v)) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, subevent_pg_cris_eq, h]
    exact bool_decide_eq_true_2 True True.intro

abbrev cMaskPass_msk_scp_true_pg_sput_raw (scp : List String) (k : key)
    (v : Any.t.{g}) (h : k.scope ∈ scp) :
    CMaskPass (msk_scp scp msk_true)
      (sum1.inr1 (sum1.inr1 (sum1.inl1 (pgE.SPut k v))) :
        crisE.{g} «Σ» EventUnit.{g}) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, h]
    exact bool_decide_eq_true_2 True True.intro

instance cMaskPass_ag_assumeRes_default (msk : emask.{g} «Σ») (r : GRAUR «Σ») :
    CMaskPass msk
      (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
        EventUnit.{g} (agE.AssumeRes r)) where
  eq := by
    simp [SB.msk_default, subevent_ag_cris_eq]

instance cMaskPass_ag_assumeRes_default_raw (msk : emask.{g} «Σ»)
    (r : GRAUR «Σ») :
    CMaskPass msk
      (sum1.inl1 (agE.AssumeRes r) : crisE.{g} «Σ» EventUnit.{g}) where
  eq := by
    simp [SB.msk_default]

instance cMaskPass_ag_guarantee_default (msk : emask.{g} «Σ») (P : iProp «Σ») :
    CMaskPass msk
      (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
        EventUnit.{g} (agE.Guarantee P)) where
  eq := by
    simp [SB.msk_default, subevent_ag_cris_eq]

instance cMaskPass_ag_guarantee_default_raw (msk : emask.{g} «Σ»)
    (P : iProp «Σ») :
    CMaskPass msk
      (sum1.inl1 (agE.Guarantee P) : crisE.{g} «Σ» EventUnit.{g}) where
  eq := by
    simp [SB.msk_default]

instance cMaskPass_core_choose_default (msk : emask.{g} «Σ»)
    (X : Type (g+1)) :
    CMaskPass msk
      (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Choose X)) where
  eq := by
    simp [SB.msk_default, subevent_core_cris_eq]

instance cMaskPass_core_choose_default_raw (msk : emask.{g} «Σ»)
    (X : Type (g+1)) :
    CMaskPass msk
      (sum1.inr1 (sum1.inr1 (sum1.inr1 (coreE.Choose X))) :
        crisE.{g} «Σ» X) where
  eq := by
    simp [SB.msk_default]

private theorem cProgNorm_sandbox_trigger_pass_eq
    {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    (msk : emask.{g} «Σ») {X : Type (g+1)} (ev : E X)
    [h : CMaskPass msk (subevent (E := E) (F := crisE.{g} «Σ») X ev)] :
    SB.sandbox msk (trigger (E := E) (F := crisE.{g} «Σ») X ev) =
      trigger (E := E) (F := crisE.{g} «Σ») X ev := by
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  have Hpass :
      (msk X (subevent (E := E) (F := crisE.{g} «Σ») X ev) ||
        SB.msk_default X (subevent (E := E) (F := crisE.{g} «Σ») X ev)) = true :=
    h.eq
  cases Hmask :
      (msk X (subevent (E := E) (F := crisE.{g} «Σ») X ev) ||
        SB.msk_default X (subevent (E := E) (F := crisE.{g} «Σ») X ev))
  · simp [Hmask] at Hpass
  · simp [SBRed.ret]

private theorem cProgNorm_sandbox_trigger_eq
    {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    (msk : emask.{g} «Σ») {X : Type (g+1)} (ev : E X) :
    SB.sandbox msk (trigger (E := E) (F := crisE.{g} «Σ») X ev) =
      if msk X (subevent (E := E) (F := crisE.{g} «Σ») X ev) ||
          SB.msk_default X (subevent (E := E) (F := crisE.{g} «Σ») X ev) then
        trigger (E := E) (F := crisE.{g} «Σ») X ev
      else
        msim_take_src (X := EventProp.{g} False)
          (fun v : EventProp.{g} False => False.elim v.down.down) := by
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  by_cases Hmask :
      msk X (subevent (E := E) (F := crisE.{g} «Σ») X ev) ||
        SB.msk_default X (subevent (E := E) (F := crisE.{g} «Σ») X ev)
  · simp [Hmask, SBRed.ret]
  · simp only [Hmask, Bool.false_eq_true, ite_false]
    unfold itreeS.vis msim_take_src itreeS.trigger ITree.trigger
    simp [itreeS.bind_vis, itreeS.bind_ret_l]

instance cProgNormS_sandbox_bind {R : Type r} {S : Type s}
    (msk : emask.{g} «Σ») (itr : itree (crisE.{g} «Σ») R)
    (ktr : R → itree (crisE.{g} «Σ») S) :
    CProgNormS (SB.sandbox msk (ITree.bind itr ktr))
      (ITree.bind (SB.sandbox msk itr) (fun x => SB.sandbox msk (ktr x))) where
  eq := by
    exact SBRed.bind msk itr ktr

instance cProgNormT_sandbox_bind {R : Type r} {S : Type s}
    (msk : emask.{g} «Σ») (itr : itree (crisE.{g} «Σ») R)
    (ktr : R → itree (crisE.{g} «Σ») S) :
    CProgNormT (SB.sandbox msk (ITree.bind itr ktr))
      (ITree.bind (SB.sandbox msk itr) (fun x => SB.sandbox msk (ktr x))) where
  eq := by
    exact SBRed.bind msk itr ktr

instance cProgNormS_sandbox_ret {R : Type r}
    (msk : emask.{g} «Σ») (x : R) :
    CProgNormS (SB.sandbox msk (Ret (E := crisE.{g} «Σ») x))
      (Ret (E := crisE.{g} «Σ») x) where
  eq := by
    exact SBRed.ret msk x

instance cProgNormT_sandbox_ret {R : Type r}
    (msk : emask.{g} «Σ») (x : R) :
    CProgNormT (SB.sandbox msk (Ret (E := crisE.{g} «Σ») x))
      (Ret (E := crisE.{g} «Σ») x) where
  eq := by
    exact SBRed.ret msk x

instance cProgNormS_sandbox_tau {R : Type r}
    (msk : emask.{g} «Σ») (itr : itree (crisE.{g} «Σ») R) :
    CProgNormS (SB.sandbox msk (Tau itr)) (Tau (SB.sandbox msk itr)) where
  eq := by
    exact SBRed.tau msk itr

instance cProgNormT_sandbox_tau {R : Type r}
    (msk : emask.{g} «Σ») (itr : itree (crisE.{g} «Σ») R) :
    CProgNormT (SB.sandbox msk (Tau itr)) (Tau (SB.sandbox msk itr)) where
  eq := by
    exact SBRed.tau msk itr

instance cProgNormS_sandbox_trigger_pass
    {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    (msk : emask.{g} «Σ») {X : Type (g+1)} (ev : E X)
    [CMaskPass msk (subevent (E := E) (F := crisE.{g} «Σ») X ev)] :
    CProgNormS (SB.sandbox msk (trigger (E := E) (F := crisE.{g} «Σ») X ev))
      (trigger (E := E) (F := crisE.{g} «Σ») X ev) where
  eq := by
    exact cProgNorm_sandbox_trigger_pass_eq msk ev

instance cProgNormT_sandbox_trigger_pass
    {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    (msk : emask.{g} «Σ») {X : Type (g+1)} (ev : E X)
    [CMaskPass msk (subevent (E := E) (F := crisE.{g} «Σ») X ev)] :
    CProgNormT (SB.sandbox msk (trigger (E := E) (F := crisE.{g} «Σ») X ev))
      (trigger (E := E) (F := crisE.{g} «Σ») X ev) where
  eq := by
    exact cProgNorm_sandbox_trigger_pass_eq msk ev

instance (priority := 5) cProgNormS_sandbox_trigger
    {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    (msk : emask.{g} «Σ») {X : Type (g+1)} (ev : E X) :
    CProgNormS (SB.sandbox msk (trigger (E := E) (F := crisE.{g} «Σ») X ev))
      (if msk X (subevent (E := E) (F := crisE.{g} «Σ») X ev) ||
          SB.msk_default X (subevent (E := E) (F := crisE.{g} «Σ») X ev) then
        trigger (E := E) (F := crisE.{g} «Σ») X ev
      else
        msim_take_src (X := EventProp.{g} False)
          (fun v : EventProp.{g} False => False.elim v.down.down)) where
  eq := cProgNorm_sandbox_trigger_eq msk ev

instance (priority := 5) cProgNormT_sandbox_trigger
    {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    (msk : emask.{g} «Σ») {X : Type (g+1)} (ev : E X) :
    CProgNormT (SB.sandbox msk (trigger (E := E) (F := crisE.{g} «Σ») X ev))
      (if msk X (subevent (E := E) (F := crisE.{g} «Σ») X ev) ||
          SB.msk_default X (subevent (E := E) (F := crisE.{g} «Σ») X ev) then
        trigger (E := E) (F := crisE.{g} «Σ») X ev
      else
        msim_take_tgt (X := EventProp.{g} False)
          (fun v : EventProp.{g} False => False.elim v.down.down)) where
  eq := by
    simpa only [msim_take_src, msim_take_tgt] using
      (cProgNorm_sandbox_trigger_eq msk ev)

instance cProgNormS_trans_bind [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {R : Type r} {S : Type s}
    (itr : itree (crisE.{g} «Σ») R)
    (ktr : R → itree (crisE.{g} «Σ») S) :
    CProgNormS (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ITree.bind itr ktr))
      (ITree.bind (SModTr.trans (Γ := Γ) (α := α) (β := β) sp itr)
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x))) where
  eq := by
    exact SRed.bind (Γ := Γ) (α := α) (β := β) sp itr ktr

instance cProgNormT_trans_bind [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {R : Type r} {S : Type s}
    (itr : itree (crisE.{g} «Σ») R)
    (ktr : R → itree (crisE.{g} «Σ») S) :
    CProgNormT (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ITree.bind itr ktr))
      (ITree.bind (SModTr.trans (Γ := Γ) (α := α) (β := β) sp itr)
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x))) where
  eq := by
    exact SRed.bind (Γ := Γ) (α := α) (β := β) sp itr ktr

instance cProgNormS_trans_ret [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {R : Type r} (x : R) :
    CProgNormS (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Ret (E := crisE.{g} «Σ») x))
      (Ret (E := crisE.{g} «Σ») x) where
  eq := by
    exact SRed.ret (Γ := Γ) (α := α) (β := β) sp x

instance cProgNormT_trans_ret [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {R : Type r} (x : R) :
    CProgNormT (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Ret (E := crisE.{g} «Σ») x))
      (Ret (E := crisE.{g} «Σ») x) where
  eq := by
    exact SRed.ret (Γ := Γ) (α := α) (β := β) sp x

instance cProgNormS_trans_tau [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {R : Type r}
    (itr : itree (crisE.{g} «Σ») R) :
    CProgNormS (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (Tau itr))
      (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) sp itr)) where
  eq := by
    exact SRed.tau (Γ := Γ) (α := α) (β := β) sp itr

instance cProgNormT_trans_tau [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {R : Type r}
    (itr : itree (crisE.{g} «Σ») R) :
    CProgNormT (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (Tau itr))
      (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) sp itr)) where
  eq := by
    exact SRed.tau (Γ := Γ) (α := α) (β := β) sp itr

instance cProgNormS_trans_ag {hsub : subHG Γ «Σ»} {hinv : invGS Γ «Σ» α}
    {hconc : concGS «Σ»}
    (sp : specmap.{g} «Σ») {X : Type (g+1)} (ev : agE.{g} «Σ» X) :
    CProgNormS (@SModTr.trans Γ «Σ» α β hsub hinv hconc sp X
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev))
      (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev) where
  eq := by
    exact @SRed.ag Γ «Σ» α β hsub hinv hconc sp X ev

instance cProgNormT_trans_ag {hsub : subHG Γ «Σ»} {hinv : invGS Γ «Σ» α}
    {hconc : concGS «Σ»}
    (sp : specmap.{g} «Σ») {X : Type (g+1)} (ev : agE.{g} «Σ» X) :
    CProgNormT (@SModTr.trans Γ «Σ» α β hsub hinv hconc sp X
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev))
      (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev) where
  eq := by
    exact @SRed.ag Γ «Σ» α β hsub hinv hconc sp X ev

instance cProgNormS_trans_pg {hsub : subHG Γ «Σ»} {hinv : invGS Γ «Σ» α}
    {hconc : concGS «Σ»}
    (sp : specmap.{g} «Σ») {X : Type (g+1)} (ev : pgE.{g} X) :
    CProgNormS (@SModTr.trans Γ «Σ» α β hsub hinv hconc sp X
        (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») X ev))
      (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») X ev) where
  eq := by
    exact @SRed.pg Γ «Σ» α β hsub hinv hconc sp X ev

instance cProgNormT_trans_pg {hsub : subHG Γ «Σ»} {hinv : invGS Γ «Σ» α}
    {hconc : concGS «Σ»}
    (sp : specmap.{g} «Σ») {X : Type (g+1)} (ev : pgE.{g} X) :
    CProgNormT (@SModTr.trans Γ «Σ» α β hsub hinv hconc sp X
        (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») X ev))
      (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») X ev) where
  eq := by
    exact @SRed.pg Γ «Σ» α β hsub hinv hconc sp X ev

instance cProgNormS_trans_core {hsub : subHG Γ «Σ»} {hinv : invGS Γ «Σ» α}
    {hconc : concGS «Σ»}
    (sp : specmap.{g} «Σ») {X : Type (g+1)} (ev : coreE.{g} X) :
    CProgNormS (@SModTr.trans Γ «Σ» α β hsub hinv hconc sp X
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X ev))
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X ev) where
  eq := by
    exact @SRed.core Γ «Σ» α β hsub hinv hconc sp X ev

instance cProgNormT_trans_core {hsub : subHG Γ «Σ»} {hinv : invGS Γ «Σ» α}
    {hconc : concGS «Σ»}
    (sp : specmap.{g} «Σ») {X : Type (g+1)} (ev : coreE.{g} X) :
    CProgNormT (@SModTr.trans Γ «Σ» α β hsub hinv hconc sp X
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X ev))
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X ev) where
  eq := by
    exact @SRed.core Γ «Σ» α β hsub hinv hconc sp X ev

instance cProgNormS_trans_call [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») (fn : String) (arg : Any.t.{g}) :
    CProgNormS (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn arg)))
      (Tau (SModTr.HoareCall (PartialMap.get? sp.1 (fname.funid fn)) none fn arg)) where
  eq := by
    exact SRed.call (Γ := Γ) (α := α) (β := β) sp fn arg

instance cProgNormT_trans_call [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») (fn : String) (arg : Any.t.{g}) :
    CProgNormT (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn arg)))
      (Tau (SModTr.HoareCall (PartialMap.get? sp.1 (fname.funid fn)) none fn arg)) where
  eq := by
    exact SRed.call (Γ := Γ) (α := α) (β := β) sp fn arg

instance cProgNormS_trans_spawn [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») (fn : String) (arg : Any.t.{g}) :
    CProgNormS (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn arg)))
      (Tau (SModTr.HoareSpawn (Γ := Γ) (α := α) (β := β)
        (PartialMap.get? sp.1 (fname.funid fn)) sp.2 fn arg)) where
  eq := by
    exact SRed.spawn (Γ := Γ) (α := α) (β := β) sp fn arg

instance cProgNormT_trans_spawn [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») (fn : String) (arg : Any.t.{g}) :
    CProgNormT (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn arg)))
      (Tau (SModTr.HoareSpawn (Γ := Γ) (α := α) (β := β)
        (PartialMap.get? sp.1 (fname.funid fn)) sp.2 fn arg)) where
  eq := by
    exact SRed.spawn (Γ := Γ) (α := α) (β := β) sp fn arg

instance cProgNormS_trans_yield [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») (tid : Nat) :
    CProgNormS (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid)))
      (Tau (SModTr.HoareYield (Γ := Γ) (α := α) (β := β) sp.2 none tid)) where
  eq := by
    exact SRed.yield (Γ := Γ) (α := α) (β := β) sp tid

instance cProgNormT_trans_yield [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») (tid : Nat) :
    CProgNormT (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid)))
      (Tau (SModTr.HoareYield (Γ := Γ) (α := α) (β := β) sp.2 none tid)) where
  eq := by
    exact SRed.yield (Γ := Γ) (α := α) (β := β) sp tid

instance cProgNormS_trans_gettid [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») :
    CProgNormS (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid))
      (Tau (SModTr.HoareGetTid sp.2 none)) where
  eq := by
    exact SRed.gettid (Γ := Γ) (α := α) (β := β) sp

instance cProgNormT_trans_gettid [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») :
    CProgNormT (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid))
      (Tau (SModTr.HoareGetTid sp.2 none)) where
  eq := by
    exact SRed.gettid (Γ := Γ) (α := α) (β := β) sp

/- `trigger`-headed rules above cover the compact source syntax.  After bind
normalization, Lean exposes the same events as a bare `Vis` carrying the
already-composed continuation.  Rocq's simplification rules handle both
shapes, so register the corresponding `SRed.vis_*` rules as well. -/
instance cProgNormS_trans_vis_ag [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {X : Type (g+1)} {R : Type r}
    (ev : agE.{g} «Σ» X) (ktr : X → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (sum1.inl1 ev) ktr))
      (Vis (sum1.inl1 ev)
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x))) where
  eq := SRed.vis_agE (Γ := Γ) (α := α) (β := β) sp ev ktr

instance cProgNormT_trans_vis_ag [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {X : Type (g+1)} {R : Type r}
    (ev : agE.{g} «Σ» X) (ktr : X → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (sum1.inl1 ev) ktr))
      (Vis (sum1.inl1 ev)
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x))) where
  eq := SRed.vis_agE (Γ := Γ) (α := α) (β := β) sp ev ktr

instance cProgNormS_trans_vis_pg [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {X : Type (g+1)} {R : Type r}
    (ev : pgE.{g} X) (ktr : X → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (sum1.inr1 (sum1.inr1 (sum1.inl1 ev))) ktr))
      (Vis (sum1.inr1 (sum1.inr1 (sum1.inl1 ev)))
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x))) where
  eq := SRed.vis_pgE (Γ := Γ) (α := α) (β := β) sp ev ktr

instance cProgNormT_trans_vis_pg [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {X : Type (g+1)} {R : Type r}
    (ev : pgE.{g} X) (ktr : X → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (sum1.inr1 (sum1.inr1 (sum1.inl1 ev))) ktr))
      (Vis (sum1.inr1 (sum1.inr1 (sum1.inl1 ev)))
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x))) where
  eq := SRed.vis_pgE (Γ := Γ) (α := α) (β := β) sp ev ktr

instance cProgNormS_trans_vis_core [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {X : Type (g+1)} {R : Type r}
    (ev : coreE.{g} X) (ktr : X → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (sum1.inr1 (sum1.inr1 (sum1.inr1 ev))) ktr))
      (Vis (sum1.inr1 (sum1.inr1 (sum1.inr1 ev)))
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x))) where
  eq := SRed.vis_coreE (Γ := Γ) (α := α) (β := β) sp ev ktr

instance cProgNormT_trans_vis_core [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {X : Type (g+1)} {R : Type r}
    (ev : coreE.{g} X) (ktr : X → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (sum1.inr1 (sum1.inr1 (sum1.inr1 ev))) ktr))
      (Vis (sum1.inr1 (sum1.inr1 (sum1.inr1 ev)))
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x))) where
  eq := SRed.vis_coreE (Γ := Γ) (α := α) (β := β) sp ev ktr

instance cProgNormS_trans_vis_call [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {R : Type r} (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (sum1.inr1 (sum1.inl1 (callE.Call fn arg))) ktr))
      (Tau
        (r <- SModTr.HoareCall (PartialMap.get? sp.1 (fname.funid fn)) none fn arg ;;
          SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr r))) where
  eq := SRed.vis_call (Γ := Γ) (α := α) (β := β) sp fn arg ktr

instance cProgNormT_trans_vis_call [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {R : Type r} (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (sum1.inr1 (sum1.inl1 (callE.Call fn arg))) ktr))
      (Tau
        (r <- SModTr.HoareCall (PartialMap.get? sp.1 (fname.funid fn)) none fn arg ;;
          SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr r))) where
  eq := SRed.vis_call (Γ := Γ) (α := α) (β := β) sp fn arg ktr

instance cProgNormS_trans_vis_spawn [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {R : Type r} (fn : String) (arg : Any.t.{g})
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (sum1.inr1 (sum1.inl1 (callE.Spawn fn arg))) ktr))
      (Tau
        (r <- SModTr.HoareSpawn (Γ := Γ) (α := α) (β := β)
            (PartialMap.get? sp.1 (fname.funid fn)) sp.2 fn arg ;;
          SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr r))) where
  eq := SRed.vis_spawn (Γ := Γ) (α := α) (β := β) sp fn arg ktr

instance cProgNormT_trans_vis_spawn [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {R : Type r} (fn : String) (arg : Any.t.{g})
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (sum1.inr1 (sum1.inl1 (callE.Spawn fn arg))) ktr))
      (Tau
        (r <- SModTr.HoareSpawn (Γ := Γ) (α := α) (β := β)
            (PartialMap.get? sp.1 (fname.funid fn)) sp.2 fn arg ;;
          SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr r))) where
  eq := SRed.vis_spawn (Γ := Γ) (α := α) (β := β) sp fn arg ktr

instance cProgNormS_trans_vis_yield [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {R : Type r} (tid : Nat)
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (sum1.inr1 (sum1.inl1 (callE.Yield tid))) ktr))
      (Tau
        (r <- SModTr.HoareYield (Γ := Γ) (α := α) (β := β) sp.2 none tid ;;
          SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr r))) where
  eq := SRed.vis_yield (Γ := Γ) (α := α) (β := β) sp tid ktr

instance cProgNormT_trans_vis_yield [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {R : Type r} (tid : Nat)
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (sum1.inr1 (sum1.inl1 (callE.Yield tid))) ktr))
      (Tau
        (r <- SModTr.HoareYield (Γ := Γ) (α := α) (β := β) sp.2 none tid ;;
          SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr r))) where
  eq := SRed.vis_yield (Γ := Γ) (α := α) (β := β) sp tid ktr

instance cProgNormS_trans_vis_gettid [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {R : Type r}
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (sum1.inr1 (sum1.inl1 callE.GetTid)) ktr))
      (Tau
        (r <- SModTr.HoareGetTid sp.2 none ;;
          SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr r))) where
  eq := SRed.vis_gettid (Γ := Γ) (α := α) (β := β) sp ktr

instance cProgNormT_trans_vis_gettid [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (sp : specmap.{g} «Σ») {R : Type r}
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (sum1.inr1 (sum1.inl1 callE.GetTid)) ktr))
      (Tau
        (r <- SModTr.HoareGetTid sp.2 none ;;
          SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr r))) where
  eq := SRed.vis_gettid (Γ := Γ) (α := α) (β := β) sp ktr

instance cProgNormS_core_choose_trigger (X : Type (g+1)) :
    CProgNormS
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Choose X))
      (msim_choose_src (X := X) (fun x => Ret (E := crisE.{g} «Σ») x)) where
  eq := by
    unfold msim_choose_src
    rw [itreeS.bind_ret_r]

instance cProgNormT_core_choose_trigger (X : Type (g+1)) :
    CProgNormT
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Choose X))
      (msim_choose_tgt (X := X) (fun x => Ret (E := crisE.{g} «Σ») x)) where
  eq := by
    unfold msim_choose_tgt
    rw [itreeS.bind_ret_r]

instance cProgNormS_core_choose {R : Type r}
    (X : Type (g+1)) (ktr : X → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (ITree.bind
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Choose X)) ktr)
      (msim_choose_src (X := X) ktr) where
  eq := by
    rfl

instance cProgNormT_core_choose {R : Type r}
    (X : Type (g+1)) (ktr : X → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (ITree.bind
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Choose X)) ktr)
      (msim_choose_tgt (X := X) ktr) where
  eq := by
    rfl

/- `cProgNormCleanExpr` unfolds the canonical `coreE -< crisE` embedding
before typeclass search in sandboxed programs.  Retain the raw embedding
counterparts of the public `trigger` rules so that normalization still
recognizes the same `Choose` event after that unfolding. -/
instance (priority := default + 10) cProgNormS_core_choose_trigger_raw
    (X : Type (g+1)) :
    CProgNormS
      (ITree.trigger (E := crisE.{g} «Σ») X
        (sum1.inr1 (sum1.inr1 (sum1.inr1 (coreE.Choose X))) :
          crisE.{g} «Σ» X))
      (msim_choose_src (X := X) (fun x => Ret (E := crisE.{g} «Σ») x)) where
  eq := by
    unfold msim_choose_src
    rw [itreeS.bind_ret_r]
    change
      ITree.trigger (E := crisE.{g} «Σ») X
          (sum1.inr1 (sum1.inr1 (sum1.inr1 (coreE.Choose X))) :
            crisE.{g} «Σ» X) =
        ITree.trigger (E := crisE.{g} «Σ») X
          (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X
            (coreE.Choose X))
    rw [subevent_core_cris_eq]

instance (priority := default + 10) cProgNormT_core_choose_trigger_raw
    (X : Type (g+1)) :
    CProgNormT
      (ITree.trigger (E := crisE.{g} «Σ») X
        (sum1.inr1 (sum1.inr1 (sum1.inr1 (coreE.Choose X))) :
          crisE.{g} «Σ» X))
      (msim_choose_tgt (X := X) (fun x => Ret (E := crisE.{g} «Σ») x)) where
  eq := by
    unfold msim_choose_tgt
    rw [itreeS.bind_ret_r]
    change
      ITree.trigger (E := crisE.{g} «Σ») X
          (sum1.inr1 (sum1.inr1 (sum1.inr1 (coreE.Choose X))) :
            crisE.{g} «Σ» X) =
        ITree.trigger (E := crisE.{g} «Σ») X
          (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X
            (coreE.Choose X))
    rw [subevent_core_cris_eq]

instance (priority := default + 10) cProgNormS_core_choose_raw
    {R : Type r} (X : Type (g+1))
    (ktr : X → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (x <- ITree.trigger (E := crisE.{g} «Σ») X
        (sum1.inr1 (sum1.inr1 (sum1.inr1 (coreE.Choose X))) :
          crisE.{g} «Σ» X) ;;
      ktr x)
      (msim_choose_src (X := X) ktr) where
  eq := by
    rfl

instance (priority := default + 10) cProgNormT_core_choose_raw
    {R : Type r} (X : Type (g+1))
    (ktr : X → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (x <- ITree.trigger (E := crisE.{g} «Σ») X
        (sum1.inr1 (sum1.inr1 (sum1.inr1 (coreE.Choose X))) :
          crisE.{g} «Σ» X) ;;
      ktr x)
      (msim_choose_tgt (X := X) ktr) where
  eq := by
    rfl

instance cProgNormS_trans_msim_choose_src
    {hsub : subHG Γ «Σ»} {hinv : invGS Γ «Σ» α} {hconc : concGS «Σ»}
    (sp : specmap.{g} «Σ») {R : Type r}
    (X : Type (g+1)) (ktr : X → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (@SModTr.trans Γ «Σ» α β hsub hinv hconc sp R (msim_choose_src (X := X) ktr))
      (msim_choose_src (X := X)
        (fun x => @SModTr.trans Γ «Σ» α β hsub hinv hconc sp R (ktr x))) where
  eq := by
    unfold msim_choose_src
    rw [SRed.bind, SRed.core]

instance cProgNormT_trans_msim_choose_tgt
    {hsub : subHG Γ «Σ»} {hinv : invGS Γ «Σ» α} {hconc : concGS «Σ»}
    (sp : specmap.{g} «Σ») {R : Type r}
    (X : Type (g+1)) (ktr : X → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (@SModTr.trans Γ «Σ» α β hsub hinv hconc sp R (msim_choose_tgt (X := X) ktr))
      (msim_choose_tgt (X := X)
        (fun x => @SModTr.trans Γ «Σ» α β hsub hinv hconc sp R (ktr x))) where
  eq := by
    unfold msim_choose_tgt
    rw [SRed.bind, SRed.core]

instance cProgNormS_sandbox_msim_choose_src {R : Type r}
    (msk : emask.{g} «Σ») (X : Type (g+1))
    (ktr : X → itree (crisE.{g} «Σ») R)
    [CMaskPass msk
      (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Choose X))] :
    CProgNormS (SB.sandbox msk (msim_choose_src (X := X) ktr))
      (msim_choose_src (X := X) (fun x => SB.sandbox msk (ktr x))) where
  eq := by
    unfold msim_choose_src
    rw [SBRed.bind]
    rw [cProgNorm_sandbox_trigger_pass_eq msk (coreE.Choose X)]

instance cProgNormT_sandbox_msim_choose_tgt {R : Type r}
    (msk : emask.{g} «Σ») (X : Type (g+1))
    (ktr : X → itree (crisE.{g} «Σ») R)
    [CMaskPass msk
      (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Choose X))] :
    CProgNormT (SB.sandbox msk (msim_choose_tgt (X := X) ktr))
      (msim_choose_tgt (X := X) (fun x => SB.sandbox msk (ktr x))) where
  eq := by
    unfold msim_choose_tgt
    rw [SBRed.bind]
    rw [cProgNorm_sandbox_trigger_pass_eq msk (coreE.Choose X)]

instance cProgNormS_bind_msim_choose_src {R : Type r} {S : Type s}
    (X : Type (g+1)) (ktr : X → itree (crisE.{g} «Σ») R)
    (h : R → itree (crisE.{g} «Σ») S) :
    CProgNormS (ITree.bind (msim_choose_src (X := X) ktr) h)
      (msim_choose_src (X := X) (fun x => ITree.bind (ktr x) h)) where
  eq := by
    unfold msim_choose_src
    rw [itreeS.bind_bind]

instance cProgNormT_bind_msim_choose_tgt {R : Type r} {S : Type s}
    (X : Type (g+1)) (ktr : X → itree (crisE.{g} «Σ») R)
    (h : R → itree (crisE.{g} «Σ») S) :
    CProgNormT (ITree.bind (msim_choose_tgt (X := X) ktr) h)
      (msim_choose_tgt (X := X) (fun x => ITree.bind (ktr x) h)) where
  eq := by
    unfold msim_choose_tgt
    rw [itreeS.bind_bind]

instance cProgNormS_core_take_trigger (X : Type (g+1)) :
    CProgNormS
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Take X))
      (msim_take_src (X := X) (fun x => Ret (E := crisE.{g} «Σ») x)) where
  eq := by
    unfold msim_take_src
    rw [itreeS.bind_ret_r]

instance cProgNormT_core_take_trigger (X : Type (g+1)) :
    CProgNormT
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Take X))
      (msim_take_tgt (X := X) (fun x => Ret (E := crisE.{g} «Σ») x)) where
  eq := by
    unfold msim_take_tgt
    rw [itreeS.bind_ret_r]

instance cProgNormS_core_take {R : Type r}
    (X : Type (g+1)) (ktr : X → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (ITree.bind
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Take X)) ktr)
      (msim_take_src (X := X) ktr) where
  eq := by
    rfl

instance cProgNormT_core_take {R : Type r}
    (X : Type (g+1)) (ktr : X → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (ITree.bind
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Take X)) ktr)
      (msim_take_tgt (X := X) ktr) where
  eq := by
    rfl

instance cProgNormS_trans_msim_take_src
    {hsub : subHG Γ «Σ»} {hinv : invGS Γ «Σ» α} {hconc : concGS «Σ»}
    (sp : specmap.{g} «Σ») {R : Type r}
    (X : Type (g+1)) (ktr : X → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (@SModTr.trans Γ «Σ» α β hsub hinv hconc sp R (msim_take_src (X := X) ktr))
      (msim_take_src (X := X)
        (fun x => @SModTr.trans Γ «Σ» α β hsub hinv hconc sp R (ktr x))) where
  eq := by
    unfold msim_take_src
    rw [SRed.bind, SRed.core]

instance cProgNormT_trans_msim_take_tgt
    {hsub : subHG Γ «Σ»} {hinv : invGS Γ «Σ» α} {hconc : concGS «Σ»}
    (sp : specmap.{g} «Σ») {R : Type r}
    (X : Type (g+1)) (ktr : X → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (@SModTr.trans Γ «Σ» α β hsub hinv hconc sp R (msim_take_tgt (X := X) ktr))
      (msim_take_tgt (X := X)
        (fun x => @SModTr.trans Γ «Σ» α β hsub hinv hconc sp R (ktr x))) where
  eq := by
    unfold msim_take_tgt
    rw [SRed.bind, SRed.core]

instance cProgNormS_sandbox_msim_take_src {R : Type r}
    (msk : emask.{g} «Σ») (X : Type (g+1))
    (ktr : X → itree (crisE.{g} «Σ») R)
    [CMaskPass msk
      (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Take X))] :
    CProgNormS (SB.sandbox msk (msim_take_src (X := X) ktr))
      (msim_take_src (X := X) (fun x => SB.sandbox msk (ktr x))) where
  eq := by
    unfold msim_take_src
    rw [SBRed.bind]
    rw [cProgNorm_sandbox_trigger_pass_eq msk (coreE.Take X)]

instance cProgNormT_sandbox_msim_take_tgt {R : Type r}
    (msk : emask.{g} «Σ») (X : Type (g+1))
    (ktr : X → itree (crisE.{g} «Σ») R)
    [CMaskPass msk
      (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Take X))] :
    CProgNormT (SB.sandbox msk (msim_take_tgt (X := X) ktr))
      (msim_take_tgt (X := X) (fun x => SB.sandbox msk (ktr x))) where
  eq := by
    unfold msim_take_tgt
    rw [SBRed.bind]
    rw [cProgNorm_sandbox_trigger_pass_eq msk (coreE.Take X)]

instance cProgNormS_bind_msim_take_src {R : Type r} {S : Type s}
    (X : Type (g+1)) (ktr : X → itree (crisE.{g} «Σ») R)
    (h : R → itree (crisE.{g} «Σ») S) :
    CProgNormS (ITree.bind (msim_take_src (X := X) ktr) h)
      (msim_take_src (X := X) (fun x => ITree.bind (ktr x) h)) where
  eq := by
    unfold msim_take_src
    rw [itreeS.bind_bind]

instance cProgNormT_bind_msim_take_tgt {R : Type r} {S : Type s}
    (X : Type (g+1)) (ktr : X → itree (crisE.{g} «Σ») R)
    (h : R → itree (crisE.{g} «Σ») S) :
    CProgNormT (ITree.bind (msim_take_tgt (X := X) ktr) h)
      (msim_take_tgt (X := X) (fun x => ITree.bind (ktr x) h)) where
  eq := by
    unfold msim_take_tgt
    rw [itreeS.bind_bind]

instance cProgNormS_core_io_trigger {O I : Type (g+1)}
    (fn : String) (arg : I) :
    CProgNormS
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») O (coreE.IO fn arg))
      (msim_io_src (I := I) (O := O) fn arg (fun ret => Ret (E := crisE.{g} «Σ») ret)) where
  eq := by
    unfold msim_io_src
    rw [itreeS.bind_ret_r]

instance cProgNormT_core_io_trigger {O I : Type (g+1)}
    (fn : String) (arg : I) :
    CProgNormT
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») O (coreE.IO fn arg))
      (msim_io_tgt (I := I) (O := O) fn arg (fun ret => Ret (E := crisE.{g} «Σ») ret)) where
  eq := by
    unfold msim_io_tgt
    rw [itreeS.bind_ret_r]

instance cProgNormS_core_io {R : Type r} {O I : Type (g+1)}
    (fn : String) (arg : I) (ktr : O → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (ITree.bind
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») O (coreE.IO fn arg)) ktr)
      (msim_io_src (I := I) (O := O) fn arg ktr) where
  eq := by
    rfl

instance cProgNormT_core_io {R : Type r} {O I : Type (g+1)}
    (fn : String) (arg : I) (ktr : O → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (ITree.bind
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») O (coreE.IO fn arg)) ktr)
      (msim_io_tgt (I := I) (O := O) fn arg ktr) where
  eq := by
    rfl

instance cProgNormS_pg_sput_trigger (k : key) (v : Any.t.{g}) :
    CProgNormS
      (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
        EventUnit.{g} (pgE.SPut k v))
      (msim_sput_src k v (fun u => Ret (E := crisE.{g} «Σ») u)) where
  eq := by
    unfold msim_sput_src itreeS.trigger ITree.trigger
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]

instance cProgNormT_pg_sput_trigger (k : key) (v : Any.t.{g}) :
    CProgNormT
      (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
        EventUnit.{g} (pgE.SPut k v))
      (msim_sput_tgt k v (fun u => Ret (E := crisE.{g} «Σ») u)) where
  eq := by
    unfold msim_sput_tgt itreeS.trigger ITree.trigger
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]

instance cProgNormS_pg_sput {R : Type r}
    (k : key) (v : Any.t.{g})
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (ITree.bind
        (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (pgE.SPut k v)) ktr)
      (msim_sput_src k v ktr) where
  eq := by
    unfold msim_sput_src
    congr

instance cProgNormT_pg_sput {R : Type r}
    (k : key) (v : Any.t.{g})
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (ITree.bind
        (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (pgE.SPut k v)) ktr)
      (msim_sput_tgt k v ktr) where
  eq := by
    unfold msim_sput_tgt
    congr

instance cProgNormS_pg_sget_trigger (k : key) :
    CProgNormS
      (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») Any.t.{g} (pgE.SGet k))
      (msim_sget_src k (fun v => Ret (E := crisE.{g} «Σ») v)) where
  eq := by
    unfold msim_sget_src
    rw [itreeS.bind_ret_r]

instance cProgNormT_pg_sget_trigger (k : key) :
    CProgNormT
      (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») Any.t.{g} (pgE.SGet k))
      (msim_sget_tgt k (fun v => Ret (E := crisE.{g} «Σ») v)) where
  eq := by
    unfold msim_sget_tgt
    rw [itreeS.bind_ret_r]

instance cProgNormS_pg_sget {R : Type r}
    (k : key) (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (ITree.bind
        (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») Any.t.{g} (pgE.SGet k)) ktr)
      (msim_sget_src k ktr) where
  eq := by
    rfl

instance cProgNormT_pg_sget {R : Type r}
    (k : key) (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (ITree.bind
        (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») Any.t.{g} (pgE.SGet k)) ktr)
      (msim_sget_tgt k ktr) where
  eq := by
    rfl

instance cProgNormS_ag_assume_trigger (P : iProp «Σ») :
    CProgNormS
      (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
        EventUnit.{g} (agE.Assume P))
      (msim_assume_src P (fun u => Ret (E := crisE.{g} «Σ») u)) where
  eq := by
    unfold msim_assume_src itreeS.trigger ITree.trigger
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]

instance cProgNormT_ag_assume_trigger (P : iProp «Σ») :
    CProgNormT
      (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
        EventUnit.{g} (agE.Assume P))
      (msim_assume_tgt P (fun u => Ret (E := crisE.{g} «Σ») u)) where
  eq := by
    unfold msim_assume_tgt itreeS.trigger ITree.trigger
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]

instance cProgNormS_ag_assume {R : Type r}
    (P : iProp «Σ») (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Assume P)) ktr)
      (msim_assume_src P ktr) where
  eq := by
    unfold msim_assume_src
    congr

instance cProgNormT_ag_assume {R : Type r}
    (P : iProp «Σ») (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Assume P)) ktr)
      (msim_assume_tgt P ktr) where
  eq := by
    unfold msim_assume_tgt
    congr

instance cProgNormS_ag_assume_res_trigger (r : GRAUR «Σ») :
    CProgNormS
      (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
        EventUnit.{g} (agE.AssumeRes r))
      (msim_assume_res_src r (fun u => Ret (E := crisE.{g} «Σ») u)) where
  eq := by
    unfold msim_assume_res_src itreeS.trigger ITree.trigger
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]

instance cProgNormT_ag_assume_res_trigger (r : GRAUR «Σ») :
    CProgNormT
      (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
        EventUnit.{g} (agE.AssumeRes r))
      (msim_assume_res_tgt r (fun u => Ret (E := crisE.{g} «Σ») u)) where
  eq := by
    unfold msim_assume_res_tgt itreeS.trigger ITree.trigger
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]

instance cProgNormS_ag_assume_res {R : Type r}
    (a : GRAUR «Σ») (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.AssumeRes a)) ktr)
      (msim_assume_res_src a ktr) where
  eq := by
    unfold msim_assume_res_src
    congr

instance cProgNormT_ag_assume_res {R : Type r}
    (a : GRAUR «Σ») (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.AssumeRes a)) ktr)
      (msim_assume_res_tgt a ktr) where
  eq := by
    unfold msim_assume_res_tgt
    congr

instance cProgNormS_ag_guarantee_trigger (P : iProp «Σ») :
    CProgNormS
      (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
        EventUnit.{g} (agE.Guarantee P))
      (msim_guarantee_src P (fun u => Ret (E := crisE.{g} «Σ») u)) where
  eq := by
    unfold msim_guarantee_src itreeS.trigger ITree.trigger
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]

instance cProgNormT_ag_guarantee_trigger (P : iProp «Σ») :
    CProgNormT
      (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
        EventUnit.{g} (agE.Guarantee P))
      (msim_guarantee_tgt P (fun u => Ret (E := crisE.{g} «Σ») u)) where
  eq := by
    unfold msim_guarantee_tgt itreeS.trigger ITree.trigger
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]

instance cProgNormS_ag_guarantee {R : Type r}
    (P : iProp «Σ») (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Guarantee P)) ktr)
      (msim_guarantee_src P ktr) where
  eq := by
    unfold msim_guarantee_src
    congr

instance cProgNormT_ag_guarantee {R : Type r}
    (P : iProp «Σ») (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Guarantee P)) ktr)
      (msim_guarantee_tgt P ktr) where
  eq := by
    unfold msim_guarantee_tgt
    congr

instance cProgNormS_bind_msim_assume_src {R : Type r} {S : Type s}
    (P : iProp «Σ») (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R)
    (h : R → itree (crisE.{g} «Σ») S) :
    CProgNormS (ITree.bind (msim_assume_src P ktr) h)
      (msim_assume_src P (fun u => ITree.bind (ktr u) h)) where
  eq := by
    unfold msim_assume_src
    rw [itreeS.bind_bind]

instance cProgNormT_bind_msim_assume_tgt {R : Type r} {S : Type s}
    (P : iProp «Σ») (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R)
    (h : R → itree (crisE.{g} «Σ») S) :
    CProgNormT (ITree.bind (msim_assume_tgt P ktr) h)
      (msim_assume_tgt P (fun u => ITree.bind (ktr u) h)) where
  eq := by
    unfold msim_assume_tgt
    rw [itreeS.bind_bind]

instance cProgNormS_bind_msim_assume_res_src {R : Type r} {S : Type s}
    (a : GRAUR «Σ») (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R)
    (h : R → itree (crisE.{g} «Σ») S) :
    CProgNormS (ITree.bind (msim_assume_res_src a ktr) h)
      (msim_assume_res_src a (fun u => ITree.bind (ktr u) h)) where
  eq := by
    unfold msim_assume_res_src
    rw [itreeS.bind_bind]

instance cProgNormT_bind_msim_assume_res_tgt {R : Type r} {S : Type s}
    (a : GRAUR «Σ») (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R)
    (h : R → itree (crisE.{g} «Σ») S) :
    CProgNormT (ITree.bind (msim_assume_res_tgt a ktr) h)
      (msim_assume_res_tgt a (fun u => ITree.bind (ktr u) h)) where
  eq := by
    unfold msim_assume_res_tgt
    rw [itreeS.bind_bind]

instance cProgNormS_bind_msim_guarantee_src {R : Type r} {S : Type s}
    (P : iProp «Σ») (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R)
    (h : R → itree (crisE.{g} «Σ») S) :
    CProgNormS (ITree.bind (msim_guarantee_src P ktr) h)
      (msim_guarantee_src P (fun u => ITree.bind (ktr u) h)) where
  eq := by
    unfold msim_guarantee_src
    rw [itreeS.bind_bind]

instance cProgNormT_bind_msim_guarantee_tgt {R : Type r} {S : Type s}
    (P : iProp «Σ») (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R)
    (h : R → itree (crisE.{g} «Σ») S) :
    CProgNormT (ITree.bind (msim_guarantee_tgt P ktr) h)
      (msim_guarantee_tgt P (fun u => ITree.bind (ktr u) h)) where
  eq := by
    unfold msim_guarantee_tgt
    rw [itreeS.bind_bind]

instance cProgNormS_call_call_trigger (fn : String) (arg : Any.t.{g}) :
    CProgNormS
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (callE.Call fn arg))
      (msim_call_src fn arg (fun ret => Ret (E := crisE.{g} «Σ») ret)) where
  eq := by
    unfold msim_call_src
    rw [itreeS.bind_ret_r]

instance cProgNormT_call_call_trigger (fn : String) (arg : Any.t.{g}) :
    CProgNormT
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (callE.Call fn arg))
      (msim_call_tgt fn arg (fun ret => Ret (E := crisE.{g} «Σ») ret)) where
  eq := by
    unfold msim_call_tgt
    rw [itreeS.bind_ret_r]

instance cProgNormS_call_call {R : Type r}
    (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn arg)) ktr)
      (msim_call_src fn arg ktr) where
  eq := by
    rfl

instance cProgNormT_call_call {R : Type r}
    (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn arg)) ktr)
      (msim_call_tgt fn arg ktr) where
  eq := by
    rfl

/- Raw `callE.Call` counterparts for programs whose canonical subevent
embedding has already been unfolded by normalization. -/
instance (priority := default + 10) cProgNormS_call_call_trigger_raw
    (fn : String) (arg : Any.t.{g}) :
    CProgNormS
      (ITree.trigger (E := crisE.{g} «Σ») Any.t.{g}
        (sum1.inr1 (sum1.inl1 (callE.Call fn arg)) :
          crisE.{g} «Σ» Any.t.{g}))
      (msim_call_src fn arg
        (fun ret => Ret (E := crisE.{g} «Σ») ret)) where
  eq := by
    unfold msim_call_src
    rw [itreeS.bind_ret_r]
    change
      ITree.trigger (E := crisE.{g} «Σ») Any.t.{g}
          (sum1.inr1 (sum1.inl1 (callE.Call fn arg)) :
            crisE.{g} «Σ» Any.t.{g}) =
        ITree.trigger (E := crisE.{g} «Σ») Any.t.{g}
          (subevent (E := callE.{g}) (F := crisE.{g} «Σ») Any.t.{g}
            (callE.Call fn arg))
    rw [subevent_call_cris_eq]

instance (priority := default + 10) cProgNormT_call_call_trigger_raw
    (fn : String) (arg : Any.t.{g}) :
    CProgNormT
      (ITree.trigger (E := crisE.{g} «Σ») Any.t.{g}
        (sum1.inr1 (sum1.inl1 (callE.Call fn arg)) :
          crisE.{g} «Σ» Any.t.{g}))
      (msim_call_tgt fn arg
        (fun ret => Ret (E := crisE.{g} «Σ») ret)) where
  eq := by
    unfold msim_call_tgt
    rw [itreeS.bind_ret_r]
    change
      ITree.trigger (E := crisE.{g} «Σ») Any.t.{g}
          (sum1.inr1 (sum1.inl1 (callE.Call fn arg)) :
            crisE.{g} «Σ» Any.t.{g}) =
        ITree.trigger (E := crisE.{g} «Σ») Any.t.{g}
          (subevent (E := callE.{g}) (F := crisE.{g} «Σ») Any.t.{g}
            (callE.Call fn arg))
    rw [subevent_call_cris_eq]

instance (priority := default + 10) cProgNormS_call_call_raw
    {R : Type r} (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (x <- ITree.trigger (E := crisE.{g} «Σ») Any.t.{g}
        (sum1.inr1 (sum1.inl1 (callE.Call fn arg)) :
          crisE.{g} «Σ» Any.t.{g}) ;;
      ktr x)
      (msim_call_src fn arg ktr) where
  eq := by
    rfl

instance (priority := default + 10) cProgNormT_call_call_raw
    {R : Type r} (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (x <- ITree.trigger (E := crisE.{g} «Σ») Any.t.{g}
        (sum1.inr1 (sum1.inl1 (callE.Call fn arg)) :
          crisE.{g} «Σ» Any.t.{g}) ;;
      ktr x)
      (msim_call_tgt fn arg ktr) where
  eq := by
    rfl

instance cProgNormS_call_spawn_trigger (fn : String) (arg : Any.t.{g}) :
    CProgNormS
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        EventNat.{g} (callE.Spawn fn arg))
      (msim_spawn_src fn arg (fun tid => Ret (E := crisE.{g} «Σ») tid)) where
  eq := by
    unfold msim_spawn_src itreeS.trigger ITree.trigger
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]

instance cProgNormT_call_spawn_trigger (fn : String) (arg : Any.t.{g}) :
    CProgNormT
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        EventNat.{g} (callE.Spawn fn arg))
      (msim_spawn_tgt fn arg (fun tid => Ret (E := crisE.{g} «Σ») tid)) where
  eq := by
    unfold msim_spawn_tgt itreeS.trigger ITree.trigger
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]

instance cProgNormS_call_spawn {R : Type r}
    (fn : String) (arg : Any.t.{g})
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn arg)) ktr)
      (msim_spawn_src fn arg ktr) where
  eq := by
    unfold msim_spawn_src
    rfl

instance cProgNormT_call_spawn {R : Type r}
    (fn : String) (arg : Any.t.{g})
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn arg)) ktr)
      (msim_spawn_tgt fn arg ktr) where
  eq := by
    unfold msim_spawn_tgt
    rfl

instance cProgNormS_call_yield_trigger (tid : Nat) :
    CProgNormS
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        EventUnit.{g} (callE.Yield tid))
      (msim_yield_src tid (fun u => Ret (E := crisE.{g} «Σ») u)) where
  eq := by
    unfold msim_yield_src itreeS.trigger ITree.trigger
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]

instance cProgNormT_call_yield_trigger (tid : Nat) :
    CProgNormT
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        EventUnit.{g} (callE.Yield tid))
      (msim_yield_tgt tid (fun u => Ret (E := crisE.{g} «Σ») u)) where
  eq := by
    unfold msim_yield_tgt itreeS.trigger ITree.trigger
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]

instance cProgNormS_call_yield {R : Type r}
    (tid : Nat) (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid)) ktr)
      (msim_yield_src tid ktr) where
  eq := by
    unfold msim_yield_src
    congr

instance cProgNormT_call_yield {R : Type r}
    (tid : Nat) (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid)) ktr)
      (msim_yield_tgt tid ktr) where
  eq := by
    unfold msim_yield_tgt
    congr

instance cProgNormS_call_gettid_trigger :
    CProgNormS
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        EventNat.{g} callE.GetTid)
      (msim_gettid_src (fun tid => Ret (E := crisE.{g} «Σ») tid)) where
  eq := by
    unfold msim_gettid_src itreeS.trigger ITree.trigger
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]

instance cProgNormT_call_gettid_trigger :
    CProgNormT
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        EventNat.{g} callE.GetTid)
      (msim_gettid_tgt (fun tid => Ret (E := crisE.{g} «Σ») tid)) where
  eq := by
    unfold msim_gettid_tgt itreeS.trigger ITree.trigger
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]

instance cProgNormS_call_gettid {R : Type r}
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid) ktr)
      (msim_gettid_src ktr) where
  eq := by
    unfold msim_gettid_src
    rfl

instance cProgNormT_call_gettid {R : Type r}
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid) ktr)
      (msim_gettid_tgt ktr) where
  eq := by
    unfold msim_gettid_tgt
    rfl

instance cProgNormNormal_sput_src {R : Type r} (k : key) (v : Any.t.{g})
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_sput_src («Σ» := «Σ») k v ktr) where
  trivial := True.intro

instance cProgNormNormal_sput_tgt {R : Type r} (k : key) (v : Any.t.{g})
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_sput_tgt («Σ» := «Σ») k v ktr) where
  trivial := True.intro

instance cProgNormNormal_sget_src {R : Type r} (k : key)
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_sget_src («Σ» := «Σ») k ktr) where
  trivial := True.intro

instance cProgNormNormal_sget_tgt {R : Type r} (k : key)
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_sget_tgt («Σ» := «Σ») k ktr) where
  trivial := True.intro

instance cProgNormNormal_assume_src {R : Type r} (P : iProp «Σ»)
    (k : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_assume_src («Σ» := «Σ») P k) where
  trivial := True.intro

instance cProgNormNormal_assume_tgt {R : Type r} (P : iProp «Σ»)
    (k : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_assume_tgt («Σ» := «Σ») P k) where
  trivial := True.intro

instance cProgNormNormal_assume_res_src {R : Type r} (a : GRAUR «Σ»)
    (k : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_assume_res_src («Σ» := «Σ») a k) where
  trivial := True.intro

instance cProgNormNormal_assume_res_tgt {R : Type r} (a : GRAUR «Σ»)
    (k : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_assume_res_tgt («Σ» := «Σ») a k) where
  trivial := True.intro

instance cProgNormNormal_guarantee_src {R : Type r} (P : iProp «Σ»)
    (k : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_guarantee_src («Σ» := «Σ») P k) where
  trivial := True.intro

instance cProgNormNormal_guarantee_tgt {R : Type r} (P : iProp «Σ»)
    (k : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    CProgNormNormal (msim_guarantee_tgt («Σ» := «Σ») P k) where
  trivial := True.intro

instance cProgNormS_bind_ret {R : Type r} {S : Type s}
    (x : R) (k : R → itree (crisE.{g} «Σ») S) :
    CProgNormS (ITree.bind (Ret (E := crisE.{g} «Σ») x) k) (k x) where
  eq := by
    exact itreeS.bind_ret_l x k

instance cProgNormT_bind_ret {R : Type r} {S : Type s}
    (x : R) (k : R → itree (crisE.{g} «Σ») S) :
    CProgNormT (ITree.bind (Ret (E := crisE.{g} «Σ») x) k) (k x) where
  eq := by
    exact itreeS.bind_ret_l x k

instance cProgNormS_bind_tau {R : Type r} {S : Type s}
    (itr : itree (crisE.{g} «Σ») R)
    (k : R → itree (crisE.{g} «Σ») S) :
    CProgNormS (ITree.bind (Tau itr) k) (Tau (ITree.bind itr k)) where
  eq := by
    exact itreeS.bind_tau itr k

instance cProgNormT_bind_tau {R : Type r} {S : Type s}
    (itr : itree (crisE.{g} «Σ») R)
    (k : R → itree (crisE.{g} «Σ») S) :
    CProgNormT (ITree.bind (Tau itr) k) (Tau (ITree.bind itr k)) where
  eq := by
    exact itreeS.bind_tau itr k

instance cProgNormS_bind_bind {R : Type r} {S : Type s} {T : Type t}
    (itr : itree (crisE.{g} «Σ») R)
    (k : R → itree (crisE.{g} «Σ») S)
    (h : S → itree (crisE.{g} «Σ») T) :
    CProgNormS (ITree.bind (ITree.bind itr k) h)
      (ITree.bind itr (fun x => ITree.bind (k x) h)) where
  eq := by
    exact itreeS.bind_bind itr k h

instance cProgNormT_bind_bind {R : Type r} {S : Type s} {T : Type t}
    (itr : itree (crisE.{g} «Σ») R)
    (k : R → itree (crisE.{g} «Σ») S)
    (h : S → itree (crisE.{g} «Σ») T) :
    CProgNormT (ITree.bind (ITree.bind itr k) h)
      (ITree.bind itr (fun x => ITree.bind (k x) h)) where
  eq := by
    exact itreeS.bind_bind itr k h

instance (priority := default - 5) cProgNormS_bind_prog {R : Type r} {S : Type s}
    (itr itr' : itree (crisE.{g} «Σ») R)
    (k : R → itree (crisE.{g} «Σ») S)
    [h : CProgNormS itr itr'] :
    CProgNormS (ITree.bind itr k) (ITree.bind itr' k) where
  eq := by
    rw [h.eq]

instance (priority := default - 5) cProgNormT_bind_prog {R : Type r} {S : Type s}
    (itr itr' : itree (crisE.{g} «Σ») R)
    (k : R → itree (crisE.{g} «Σ») S)
    [h : CProgNormT itr itr'] :
    CProgNormT (ITree.bind itr k) (ITree.bind itr' k) where
  eq := by
    rw [h.eq]

instance cProgNormS_map_bind {R : Type r} {S : Type s} {T : Type t}
    (f : S → T) (itr : itree (crisE.{g} «Σ») R)
    (k : R → itree (crisE.{g} «Σ») S) :
    CProgNormS (ITree.map f (ITree.bind itr k))
      (ITree.bind itr (fun x => ITree.map f (k x))) where
  eq := by
    exact itreeS.map_bind itr k f

instance cProgNormT_map_bind {R : Type r} {S : Type s} {T : Type t}
    (f : S → T) (itr : itree (crisE.{g} «Σ») R)
    (k : R → itree (crisE.{g} «Σ») S) :
    CProgNormT (ITree.map f (ITree.bind itr k))
      (ITree.bind itr (fun x => ITree.map f (k x))) where
  eq := by
    exact itreeS.map_bind itr k f

instance cProgNormS_map_ret {R : Type r} {S : Type s}
    (f : R → S) (x : R) :
    CProgNormS (ITree.map f (Ret (E := crisE.{g} «Σ») x))
      (Ret (E := crisE.{g} «Σ») (f x)) where
  eq := by
    exact itreeS.map_ret f x

instance cProgNormT_map_ret {R : Type r} {S : Type s}
    (f : R → S) (x : R) :
    CProgNormT (ITree.map f (Ret (E := crisE.{g} «Σ») x))
      (Ret (E := crisE.{g} «Σ») (f x)) where
  eq := by
    exact itreeS.map_ret f x

instance cProgNormS_map_tau {R : Type r} {S : Type s}
    (f : R → S) (itr : itree (crisE.{g} «Σ») R) :
    CProgNormS (ITree.map f (Tau itr)) (Tau (ITree.map f itr)) where
  eq := by
    exact itreeS.map_tau f itr

instance cProgNormT_map_tau {R : Type r} {S : Type s}
    (f : R → S) (itr : itree (crisE.{g} «Σ») R) :
    CProgNormT (ITree.map f (Tau itr)) (Tau (ITree.map f itr)) where
  eq := by
    exact itreeS.map_tau f itr

instance (priority := default - 5) cProgNormS_map_prog {R : Type r} {S : Type s}
    (f : R → S) (itr itr' : itree (crisE.{g} «Σ») R)
    [h : CProgNormS itr itr'] :
    CProgNormS (ITree.map f itr) (ITree.map f itr') where
  eq := by
    rw [h.eq]

instance (priority := default - 5) cProgNormT_map_prog {R : Type r} {S : Type s}
    (f : R → S) (itr itr' : itree (crisE.{g} «Σ») R)
    [h : CProgNormT itr itr'] :
    CProgNormT (ITree.map f itr) (ITree.map f itr') where
  eq := by
    rw [h.eq]

instance cProgNormS_unwrapU_some {X : Type u} (x : X) :
    CProgNormS
      (unwrapU (E := crisE.{g} «Σ») (some x))
      (Ret (E := crisE.{g} «Σ») x) where
  eq := by
    rfl

instance cProgNormT_unwrapU_some {X : Type u} (x : X) :
    CProgNormT
      (unwrapU (E := crisE.{g} «Σ») (some x))
      (Ret (E := crisE.{g} «Σ») x) where
  eq := by
    rfl

instance cProgNormS_unwrapN_some {X : Type u} (x : X) :
    CProgNormS
      (unwrapN (E := crisE.{g} «Σ») (some x))
      (Ret (E := crisE.{g} «Σ») x) where
  eq := by
    rfl

instance cProgNormT_unwrapN_some {X : Type u} (x : X) :
    CProgNormT
      (unwrapN (E := crisE.{g} «Σ») (some x))
      (Ret (E := crisE.{g} «Σ») x) where
  eq := by
    rfl

instance cProgNormS_unwrapUK_some {X : Type u} {R : Type r} (x : X)
    (k : X → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (unwrapUK (E := crisE.{g} «Σ») (some x) k)
      (k x) where
  eq := by
    rfl

instance cProgNormT_unwrapUK_some {X : Type u} {R : Type r} (x : X)
    (k : X → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (unwrapUK (E := crisE.{g} «Σ») (some x) k)
      (k x) where
  eq := by
    rfl

instance cProgNormS_unwrapNK_some {X : Type u} {R : Type r} (x : X)
    (k : X → itree (crisE.{g} «Σ») R) :
    CProgNormS
      (unwrapNK (E := crisE.{g} «Σ») (some x) k)
      (k x) where
  eq := by
    rfl

instance cProgNormT_unwrapNK_some {X : Type u} {R : Type r} (x : X)
    (k : X → itree (crisE.{g} «Σ») R) :
    CProgNormT
      (unwrapNK (E := crisE.{g} «Σ») (some x) k)
      (k x) where
  eq := by
    rfl

instance (priority := default - 10) cProgNormS_unwrapU_option {X : Type u}
    (mx : Option X) (x : X) [h : COptionNorm mx (some x)] :
    CProgNormS
      (unwrapU (E := crisE.{g} «Σ») mx)
      (Ret (E := crisE.{g} «Σ») x) where
  eq := by
    rw [h.eq]
    rfl

instance (priority := default - 10) cProgNormT_unwrapU_option {X : Type u}
    (mx : Option X) (x : X) [h : COptionNorm mx (some x)] :
    CProgNormT
      (unwrapU (E := crisE.{g} «Σ») mx)
      (Ret (E := crisE.{g} «Σ») x) where
  eq := by
    rw [h.eq]
    rfl

instance (priority := default - 10) cProgNormS_unwrapN_option {X : Type u}
    (mx : Option X) (x : X) [h : COptionNorm mx (some x)] :
    CProgNormS
      (unwrapN (E := crisE.{g} «Σ») mx)
      (Ret (E := crisE.{g} «Σ») x) where
  eq := by
    rw [h.eq]
    rfl

instance (priority := default - 10) cProgNormT_unwrapN_option {X : Type u}
    (mx : Option X) (x : X) [h : COptionNorm mx (some x)] :
    CProgNormT
      (unwrapN (E := crisE.{g} «Σ») mx)
      (Ret (E := crisE.{g} «Σ») x) where
  eq := by
    rw [h.eq]
    rfl

instance (priority := default - 10) cProgNormS_unwrapUK_option {X : Type u} {R : Type r}
    (mx : Option X) (x : X) (k : X → itree (crisE.{g} «Σ») R)
    [h : COptionNorm mx (some x)] :
    CProgNormS
      (unwrapUK (E := crisE.{g} «Σ») mx k)
      (k x) where
  eq := by
    rw [h.eq]
    rfl

instance (priority := default - 10) cProgNormT_unwrapUK_option {X : Type u} {R : Type r}
    (mx : Option X) (x : X) (k : X → itree (crisE.{g} «Σ») R)
    [h : COptionNorm mx (some x)] :
    CProgNormT
      (unwrapUK (E := crisE.{g} «Σ») mx k)
      (k x) where
  eq := by
    rw [h.eq]
    rfl

instance (priority := default - 10) cProgNormS_unwrapNK_option {X : Type u} {R : Type r}
    (mx : Option X) (x : X) (k : X → itree (crisE.{g} «Σ») R)
    [h : COptionNorm mx (some x)] :
    CProgNormS
      (unwrapNK (E := crisE.{g} «Σ») mx k)
      (k x) where
  eq := by
    rw [h.eq]
    rfl

instance (priority := default - 10) cProgNormT_unwrapNK_option {X : Type u} {R : Type r}
    (mx : Option X) (x : X) (k : X → itree (crisE.{g} «Σ») R)
    [h : COptionNorm mx (some x)] :
    CProgNormT
      (unwrapNK (E := crisE.{g} «Σ») mx k)
      (k x) where
  eq := by
    rw [h.eq]
    rfl

instance (priority := default - 10) cProgNormS_hoare_call_option
    (fspo : Option (fspec_rel.{g} «Σ»)) (fsp : fspec_rel.{g} «Σ»)
    (omsk : Option (emask.{g} «Σ»)) (fn : String) (arg : Any.t.{g})
    [h : COptionNorm fspo (some fsp)] :
    CProgNormS
      (SModTr.HoareCall («Σ» := «Σ») fspo omsk fn arg)
      (SModTr.HoareCall («Σ» := «Σ») (some fsp) omsk fn arg) where
  eq := by
    rw [h.eq]

instance (priority := default - 10) cProgNormT_hoare_call_option
    (fspo : Option (fspec_rel.{g} «Σ»)) (fsp : fspec_rel.{g} «Σ»)
    (omsk : Option (emask.{g} «Σ»)) (fn : String) (arg : Any.t.{g})
    [h : COptionNorm fspo (some fsp)] :
    CProgNormT
      (SModTr.HoareCall («Σ» := «Σ») fspo omsk fn arg)
      (SModTr.HoareCall («Σ» := «Σ») (some fsp) omsk fn arg) where
  eq := by
    rw [h.eq]

/- A translated call is exposed below both its sandbox and the continuation
bind.  Rocq's simplification rewrites a known specification lookup through
that context before stepping the `HoareCall`; make the same congruence step
available to Lean's program normalizers. -/
instance (priority := default + 10) cProgNormS_bind_sandbox_hoare_call_option
    {R : Type r} (msk : emask.{g} «Σ»)
    (fspo : Option (fspec_rel.{g} «Σ»)) (fsp : fspec_rel.{g} «Σ»)
    (omsk : Option (emask.{g} «Σ»))
    (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R)
    [h : COptionNorm fspo (some fsp)] :
    CProgNormS
      (x <- SB.sandbox msk
        (SModTr.HoareCall («Σ» := «Σ») fspo omsk fn arg) ;;
      ktr x)
      (x <- SB.sandbox msk
        (SModTr.HoareCall («Σ» := «Σ») (some fsp) omsk fn arg) ;;
      ktr x) where
  eq := by
    rw [h.eq]

instance (priority := default + 10) cProgNormT_bind_sandbox_hoare_call_option
    {R : Type r} (msk : emask.{g} «Σ»)
    (fspo : Option (fspec_rel.{g} «Σ»)) (fsp : fspec_rel.{g} «Σ»)
    (omsk : Option (emask.{g} «Σ»))
    (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R)
    [h : COptionNorm fspo (some fsp)] :
    CProgNormT
      (x <- SB.sandbox msk
        (SModTr.HoareCall («Σ» := «Σ») fspo omsk fn arg) ;;
      ktr x)
      (x <- SB.sandbox msk
        (SModTr.HoareCall («Σ» := «Σ») (some fsp) omsk fn arg) ;;
      ktr x) where
  eq := by
    rw [h.eq]

instance (priority := default - 10) cProgNormS_hoare_call_none
    (fspo : Option (fspec_rel.{g} «Σ»))
    (omsk : Option (emask.{g} «Σ»)) (fn : String) (arg : Any.t.{g})
    [h : COptionNorm fspo none] :
    CProgNormS
      (SModTr.HoareCall («Σ» := «Σ») fspo omsk fn arg)
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (callE.Call fn arg)) where
  eq := by
    rw [h.eq]
    rfl

instance (priority := default - 10) cProgNormT_hoare_call_none
    (fspo : Option (fspec_rel.{g} «Σ»))
    (omsk : Option (emask.{g} «Σ»)) (fn : String) (arg : Any.t.{g})
    [h : COptionNorm fspo none] :
    CProgNormT
      (SModTr.HoareCall («Σ» := «Σ») fspo omsk fn arg)
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (callE.Call fn arg)) where
  eq := by
    rw [h.eq]
    rfl

/- A translated call can occur directly under a sandbox before the outer
bind has been reassociated.  Rocq's normalization descends through both
constructors in one pass.  Keep that same composite normalization available
to the Lean source- and target-side normalizers. -/
instance (priority := default + 10) cProgNormS_bind_sandbox_hoare_call_none
    {R : Type r} (msk : emask.{g} «Σ»)
    (fspo : Option (fspec_rel.{g} «Σ»))
    (omsk : Option (emask.{g} «Σ»))
    (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R)
    [h : COptionNorm fspo none]
    [CMaskPass msk
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (callE.Call fn arg))] :
    CProgNormS
      (x <- SB.sandbox msk
        (SModTr.HoareCall («Σ» := «Σ») fspo omsk fn arg) ;;
      ktr x)
      (msim_call_src fn arg ktr) where
  eq := by
    rw [h.eq]
    change (x <- SB.sandbox msk
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (callE.Call fn arg)) ;;
    ktr x) = _
    rw [cProgNorm_sandbox_trigger_pass_eq msk (callE.Call fn arg)]
    rfl

instance (priority := default + 10) cProgNormT_bind_sandbox_hoare_call_none
    {R : Type r} (msk : emask.{g} «Σ»)
    (fspo : Option (fspec_rel.{g} «Σ»))
    (omsk : Option (emask.{g} «Σ»))
    (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R)
    [h : COptionNorm fspo none]
    [CMaskPass msk
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (callE.Call fn arg))] :
    CProgNormT
      (x <- SB.sandbox msk
        (SModTr.HoareCall («Σ» := «Σ») fspo omsk fn arg) ;;
      ktr x)
      (msim_call_tgt fn arg ktr) where
  eq := by
    rw [h.eq]
    change (x <- SB.sandbox msk
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (callE.Call fn arg)) ;;
    ktr x) = _
    rw [cProgNorm_sandbox_trigger_pass_eq msk (callE.Call fn arg)]
    rfl

-- `cProgNormCleanExpr` exposes `GMap`'s empty map to this concrete head before
-- instance search. Matching that head keeps this normalization computational.
instance (priority := default + 1) cProgNormT_hoare_call_empty
    (key : fname)
    (omsk : Option (emask.{g} «Σ»)) (fn : String) (arg : Any.t.{g}) :
    CProgNormT
      (SModTr.HoareCall («Σ» := «Σ»)
        (PartialMap.get?
          (M := fun V => Std.ExtTreeMap fname V compare)
          (K := fname)
          (Std.ExtTreeMap.empty :
            Std.ExtTreeMap fname (fspec_rel.{g} «Σ») compare) key)
        omsk fn arg)
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (callE.Call fn arg)) where
  eq := by
    change
      SModTr.HoareCall («Σ» := «Σ») none omsk fn arg =
        trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn arg)
    rfl

instance (priority := default - 10) cProgNormS_hoare_fun_option
    (fspo : Option (fspec_rel.{g} «Σ»)) (fsp : fspec_rel.{g} «Σ»)
    (body : fbody.{g} «Σ») (arg : Any.t.{g})
    [h : COptionNorm fspo (some fsp)] :
    CProgNormS
      (SModTr.HoareFun («Σ» := «Σ») fspo body arg)
      (SModTr.HoareFun («Σ» := «Σ») (some fsp) body arg) where
  eq := by
    rw [h.eq]

instance (priority := default - 10) cProgNormT_hoare_fun_option
    (fspo : Option (fspec_rel.{g} «Σ»)) (fsp : fspec_rel.{g} «Σ»)
    (body : fbody.{g} «Σ») (arg : Any.t.{g})
    [h : COptionNorm fspo (some fsp)] :
    CProgNormT
      (SModTr.HoareFun («Σ» := «Σ») fspo body arg)
      (SModTr.HoareFun («Σ» := «Σ») (some fsp) body arg) where
  eq := by
    rw [h.eq]

end CProgNormInstances
structure CProgNormResult where
  newProg : Expr
  eqProof : Expr
  sideGoals : List MVarId

def cProgNormCleanExpr (e : Expr) : TacticM Expr := do
  let e ← instantiateMVars e
  Meta.transform e
    (pre := fun e => return if e.isHeadBetaTarget then .visit e.headBeta else .continue)
    (post := fun e => do
      let e := e.headBeta
      match ← Meta.reduceProj? e with
      | some e' => return .visit e'
      | none =>
          match e.getAppFn.constName? with
          | some declName =>
              match ← getProjectionFnInfo? declName with
              | some _ =>
                  match ← unfoldDefinition? e (ignoreTransparency := true) with
                  | some e' =>
                      match ← Meta.reduceProj? e'.headBeta with
                      | some e'' => return .visit e''
                      | none => return .done e
                  | none => return .done e
              | none => return .done e
          | none => return .done e)

def cProgNormTryClass (className projectionName : Name) (oldProg : Expr) :
    TacticM (Option CProgNormResult) := do
  -- A failed search is observationally pure: keep its metavariables only when
  -- an actual normalization step is returned.
  let start ← saveState
  try
    let progTy ← inferType oldProg
    let newProg ← mkFreshExprMVar progTy
    let instTy ← mkAppM className #[oldProg, newProg]
    let searchStart ← saveState
    let inst? ←
      match ← Iris.ProofMode.trySynthInstance instTy with
      | .some result => pure (some result)
      | _ =>
          -- Retain `newProg`, but discard partial IPM assignments before the
          -- standard typeclass-search fallback.
          searchStart.restore
          try
            let some inst ← Meta.synthInstance? instTy | pure none
            let inst ← instantiateMVars inst
            pure (some (inst, ← inst.getMVarDependencies))
          catch _ =>
            pure none
    let some (inst, instMVars) := inst? |
      start.restore
      return none
    let inst ← instantiateMVars inst
    let newProg ← instantiateMVars newProg
    if newProg.isMVar then
      start.restore
      return none
    let newProg ← cProgNormCleanExpr newProg
    if oldProg.consumeMData == newProg.consumeMData then
      start.restore
      return none
    let eqProof ← mkAppOptM projectionName #[none, none, some oldProg, some newProg, some inst]
    return some { newProg, eqProof, sideGoals := instMVars.toList }
  catch ex =>
    start.restore
    throw ex

def cProgNormGoalLooksLikeCoPsetSubset : TacticM Bool := do
  let target ← whnf (← instantiateMVars (← getMainTarget))
  match target with
  | .forallE _ dom _ _ => isDefEq dom (mkConst ``Pos)
  | _ => return false

def cProgNormGoalLooksLikeEmaskCheckEq : TacticM Bool := do
  let target ← whnf (← instantiateMVars (← getMainTarget))
  match target.consumeMData with
  | .app (.app (.app (.const ``Eq _) _) lhs) rhs =>
      return containsConst ``SModTr.omask_check lhs || containsConst ``SModTr.omask_check rhs
  | _ => return false

def cProgNormSolveWpSpaceSubset : TacticM Unit := do
  unless ← cProgNormGoalLooksLikeCoPsetSubset do
    throwError "normalization side condition is not a CoPset subset"
  evalTac (← `(tactic|
    (try simp only [WP_space]
     all_goals first
     | exact Iris.Std.LawfulSet.subset_refl
     | set_solver)))

def cProgNormSolveEmaskCheck : TacticM Unit := do
  unless ← cProgNormGoalLooksLikeEmaskCheckEq do
    throwError "normalization side condition is not an event-mask check"
  evalTac (← `(tactic|
    (classical
     simp only [msk_scp, msk_true, msk_real, SModTr.omask_check,
       subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq,
       subevent_core_cris_eq, Bool.or_eq_true, Bool.true_or, Bool.or_true,
       Bool.false_or, Bool.or_false, Bool.and_eq_true, Bool.true_and, Bool.and_true,
       Bool.false_and, Bool.and_false, ite_true, ite_false]
     try simp_all only [msk_scp, msk_true, msk_real, SModTr.omask_check,
       subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq,
       subevent_core_cris_eq, Bool.or_eq_true, Bool.true_or, Bool.or_true,
       Bool.false_or, Bool.or_false, Bool.and_eq_true, Bool.true_and, Bool.and_true,
       Bool.false_and, Bool.and_false, ite_true, ite_false]
     all_goals first
     | rfl
     | assumption
     | exact True.intro
     | decide)))

def cProgNormSolveByAssumption : TacticM Unit := do
  evalTac (← `(tactic| assumption))

def cProgNormSolveSideGoalCore : TacticM Unit := do
  let saved ← saveState
  try
    cProgNormSolveWpSpaceSubset
  catch _ =>
    saved.restore
    let saved ← saveState
    try
      cProgNormSolveEmaskCheck
    catch _ =>
      saved.restore
      cProgNormSolveByAssumption

def cProgNormTrySolveSideGoal (goal : MVarId) : TacticM (List MVarId) := do
  if (← goal.isAssigned) then
    return []
  let saved ← saveState
  try
    let goals ← Lean.Elab.Tactic.run goal do
      cProgNormSolveSideGoalCore
    if goals.isEmpty then
      return []
    else
      saved.restore
      return [goal]
  catch _ =>
    saved.restore
    return [goal]

def cProgNormSolveSideGoals (sideGoals : List MVarId) : TacticM (List MVarId) := do
  let mut remaining := []
  for goal in sideGoals do
    remaining := remaining ++ (← cProgNormTrySolveSideGoal goal)
  return remaining

def cProgNormMayNormalizeHead (prog : Expr) : Bool :=
  match prog.consumeMData.getAppFn.constName? with
  | some ``itreeS.ITree.bind => true
  | some ``itreeS.ITree.map => true
  | some ``itreeS.ITree.trigger => true
  | some ``itreeS.trigger => true
  | some ``SModTr.trans => true
  | some ``SB.sandbox => true
  | some ``unwrapU => true
  | some ``unwrapN => true
  | some ``unwrapUK => true
  | some ``unwrapNK => true
  | _ => false

def cProgNormIsTerminalHead (prog : Expr) : Bool :=
  match prog.consumeMData.getAppFn.constName? with
  | some ``itreeS.Ret => true
  | some ``itreeS.Tau => true
  | some ``itreeS.Vis => true
  | _ => false

def cProgNormIsNormalForm (prog : Expr) : TacticM Bool := do
  let start ← saveState
  try
    let instTy ← mkAppM ``CProgNormNormal #[prog]
    let searchStart ← saveState
    match ← Iris.ProofMode.trySynthInstance instTy with
    | .some _ => return true
    | .none =>
        start.restore
        return false
    | .undef =>
        searchStart.restore
        match ← Lean.Meta.synthInstance? instTy with
        | some _ => return true
        | none =>
            start.restore
            return false
  catch _ =>
    start.restore
    return false

def cProgNormExposeTargetHead (prog : Expr) : TacticM Bool := do
  if cProgNormMayNormalizeHead prog then
    return true
  cProgNormIsNormalForm prog

def cProgNormExposeFuel : Nat := 256

def cProgNormShouldUnfoldDefeqHead (e : Expr) : Bool :=
  match e.consumeMData.getAppFn.constName? with
  | some ``Bind.bind => true
  | some ``Monad.toBind => true
  | some ``itreeS.Monad_itree => true
  | some ``SModTr.HoareCall => true
  | some ``SB.sandbox_body => true
  | some ``SModTr.trans_fnsem => true
  | some ``SModTr.HoareFun => true
  | some ``SModTr.triggerAssume => true
  | some ``SModTr.triggerGuarantee => true
  | some ``SModTr.chooseAny => true
  | some ``SModTr.takeAny => true
  | some ``SModTr.chooseNat => true
  | some ``SModTr.triggerCall => true
  | some ``SModTr.triggerSpawn => true
  | some ``SModTr.triggerYield => true
  | some ``SModTr.triggerGetTid => true
  | some ``SModTr.chooseFSpec => true
  | some ``SModTr.takeFSpec => true
  | some ``fbody_trivial => true
  | some ``msim_call_src => true
  | some ``msim_call_tgt => true
  | some ``msim_spawn_src => true
  | some ``msim_spawn_tgt => true
  | some ``msim_yield_src => true
  | some ``msim_yield_tgt => true
  | some ``msim_gettid_src => true
  | some ``msim_gettid_tgt => true
  | some ``msim_io_src => true
  | some ``msim_io_tgt => true
  | some ``msim_choose_src => true
  | some ``msim_choose_tgt => true
  | some ``msim_take_src => true
  | some ``msim_take_tgt => true
  | some ``msim_sput_src => true
  | some ``msim_sput_tgt => true
  | some ``msim_sget_src => true
  | some ``msim_sget_tgt => true
  | some ``msim_assume_src => true
  | some ``msim_assume_tgt => true
  | some ``msim_assume_res_src => true
  | some ``msim_assume_res_tgt => true
  | some ``msim_guarantee_src => true
  | some ``msim_guarantee_tgt => true
  | _ => false

partial def cProgNormUnfoldOnce? (e : Expr) : TacticM (Option Expr) := withIncRecDepth do
  let e ← instantiateMVars e
  let e := e.consumeMData
  if cProgNormShouldUnfoldDefeqHead e then
    match (← withTransparency .all <| unfoldDefinition? e) with
    | some e' => return some e'
    | none => pure ()
  match e with
  | .app f a =>
      match (← cProgNormUnfoldOnce? f) with
      | some f' => return some (mkApp f' a)
      | none =>
          match (← cProgNormUnfoldOnce? a) with
          | some a' => return some (mkApp f a')
          | none => return none
  | .proj s i b =>
      match (← cProgNormUnfoldOnce? b) with
      | some b' => return some (.proj s i b')
      | none => return none
  | .lam n d b bi =>
      match (← cProgNormUnfoldOnce? d) with
      | some d' => return some (.lam n d' b bi)
      | none =>
          match (← cProgNormUnfoldOnce? b) with
          | some b' => return some (.lam n d b' bi)
          | none => return none
  | .forallE n d b bi =>
      match (← cProgNormUnfoldOnce? d) with
      | some d' => return some (.forallE n d' b bi)
      | none =>
          match (← cProgNormUnfoldOnce? b) with
          | some b' => return some (.forallE n d b' bi)
          | none => return none
  | .letE n t v b nondep =>
      match (← cProgNormUnfoldOnce? t) with
      | some t' => return some (.letE n t' v b nondep)
      | none =>
          match (← cProgNormUnfoldOnce? v) with
          | some v' => return some (.letE n t v' b nondep)
          | none =>
              match (← cProgNormUnfoldOnce? b) with
              | some b' => return some (.letE n t v b' nondep)
              | none => return none
  | .mdata m b =>
      match (← cProgNormUnfoldOnce? b) with
      | some b' => return some (.mdata m b')
      | none => return none
  | _ => return none

def cProgNormExposeDefeq (oldProg : Expr) (force : Bool := false) :
    TacticM (Option CProgNormResult) := do
  let oldProg ← instantiateMVars oldProg
  if !force && (← cProgNormExposeTargetHead oldProg) then
    return none
  let oldKey := oldProg.consumeMData
  let dsimpCtx ← Simp.Context.mkDefault
  let nextDefeq (current : Expr) : TacticM (Option Expr) := do
    match (← cProgNormUnfoldOnce? current) with
    | some exposed =>
        let exposed ← instantiateMVars exposed
        let exposed ← cProgNormCleanExpr exposed
        if current.consumeMData != exposed.consumeMData then
          return some exposed
    | none => pure ()
    let (exposed, _) ← withTransparency .reducible <| Meta.dsimp current dsimpCtx
    let exposed ← instantiateMVars exposed
    if current.consumeMData != exposed.consumeMData then
      return some exposed
    let exposed ← withTransparency .default <| whnf current
    let exposed ← instantiateMVars exposed
    if current.consumeMData != exposed.consumeMData then
      return some exposed
    return none
  let rec expose : Nat → Expr → TacticM (Option Expr)
    | 0, _ => return none
    | fuel + 1, current => do
        let current ← instantiateMVars current
        let some exposed ← nextDefeq current | return none
        if oldKey != exposed.consumeMData && (← cProgNormExposeTargetHead exposed) then
          return some exposed
        expose fuel exposed
  let some exposed ← expose cProgNormExposeFuel oldProg | return none
  let exposed ← cProgNormCleanExpr exposed
  let eqProof ← mkEqRefl oldProg
  return some { newProg := exposed, eqProof, sideGoals := [] }

partial def cProgNormSmart (className projectionName : Name) (oldProg : Expr)
    (fuel : Nat := 24) (skipRebuildClean : Bool := false) :
    TacticM (Option CProgNormResult) := do
  let instantiated ← instantiateMVars oldProg
  let canSkipRebuildClean :=
    skipRebuildClean && !instantiated.hasExprMVar &&
      instantiated.consumeMData == oldProg.consumeMData
  let raw := instantiated.consumeMData
  if let some result ← cProgNormTryClass className projectionName oldProg then
    return some result
  if cProgNormIsTerminalHead raw then
    return none
  if ← cProgNormIsNormalForm raw then
    return none
  unless cProgNormMayNormalizeHead raw do
    return ← cProgNormExposeDefeq raw
  match fuel with
  | 0 => return none
  | fuel + 1 =>
      let childIdx? : Option Nat :=
        match raw.getAppFn.constName? with
        | some ``itreeS.ITree.bind => some 3
        | some ``itreeS.ITree.map => some (raw.getAppArgs.size - 1)
        | some ``SModTr.trans => some (raw.getAppArgs.size - 1)
        | some ``SB.sandbox => some (raw.getAppArgs.size - 1)
        | some ``unwrapUK => some (raw.getAppArgs.size - 1)
        | some ``unwrapNK => some (raw.getAppArgs.size - 1)
        | _ => none
      let some childIdx := childIdx? | return none
      let args := raw.getAppArgs
      unless childIdx < args.size do
        return none
      let child := args[childIdx]!
      let some childResult ← cProgNormSmart className projectionName child fuel
          canSkipRebuildClean |
        -- An unknown masked event must stay opaque until the proof splits on
        -- the mask. We may normalize a sandbox's child, but must never unfold
        -- the sandbox itself merely because that child is already stuck.
        if raw.getAppFn.constName? == some ``SB.sandbox then
          return none
        else
          match ← cProgNormExposeDefeq raw (force := true) with
          | some result => return some result
          | none => return none
      let rebuilt := mkAppN raw.getAppFn (setAppArg args childIdx childResult.newProg)
      -- `raw` has a recognized constant head, and `childResult.newProg` is clean.
      -- After the first collected step, replacing only that child cannot create
      -- a new beta redex or projection in the parent application.  Keep the
      -- first full clean to establish this invariant, and fall back to cleaning
      -- when metavariables could invalidate it.  The final full clean remains
      -- in `cProgNormApplyClassRepeat`.
      let newProg ← if canSkipRebuildClean then
        pure rebuilt
      else
        cProgNormCleanExpr rebuilt
      let childTy ← inferType child
      let eqProof ← withLocalDeclD `itr childTy fun itr => do
        let body := mkAppN raw.getAppFn (setAppArg args childIdx itr)
        let fn ← mkLambdaFVars #[itr] body
        mkAppM ``congrArg #[fn, childResult.eqProof]
      return some {
        newProg := newProg
        eqProof := eqProof
        sideGoals := childResult.sideGoals
      }

def cProgNormApplyClass (side : CNormSide) (className projectionName : Name) : TacticM Unit := do
  let goals ← getUnsolvedGoals
  let main :: rest := goals | throwError "{className}: no goals"
  let (pmGoal, irisGoal) ← Iris.ProofMode.startProofMode main
  pmGoal.withContext do
    let goal ← instantiateMVars irisGoal.goal
    let some (srcIdx, tgtIdx) ← cNormSimArgIndices? goal |
      return
    let idx := match side with
      | .source => srcIdx
      | .target => tgtIdx
    let simArgs := goal.consumeMData.getAppArgs
    let oldProg := simArgs[idx]!
    let some normResult ← cProgNormSmart className projectionName oldProg |
      throwError "{className}: no registered program-normalization instance applies to{indentExpr oldProg}"
    let sideGoals ← cProgNormSolveSideGoals normResult.sideGoals
    let newProg ← cProgNormCleanExpr normResult.newProg
    let eqProof ← instantiateMVars normResult.eqProof
    let progTy ← inferType oldProg
    let newGoal := cNormReplaceSimArg goal idx newProg
    let mainProof ← mkFreshExprSyntheticOpaqueMVar
      (Iris.ProofMode.IrisGoal.toExpr { irisGoal with goal := newGoal }) (← pmGoal.getTag)
    let phi ← withLocalDeclD `itr progTy fun itr => do
      let goal' := cNormReplaceSimArg goal idx itr
      mkLambdaFVars #[itr] goal'
    let proof ← mkAppM ``cNorm_entails_replace #[phi, eqProof, mainProof]
    pmGoal.assign proof
    replaceMainGoal (mainProof.mvarId! :: sideGoals ++ rest)

partial def cProgNormCollect (className projectionName : Name) (oldProg : Expr)
    (fuel : Nat) : TacticM (Option CProgNormResult) := do
  let oldProg ← instantiateMVars oldProg
  let eqProof ← mkEqRefl oldProg
  let rec go (fuel : Nat) (current eqProof : Expr) (sideGoals : List MVarId)
      (progressed : Bool) : TacticM (Option CProgNormResult) := do
    match fuel with
    | 0 =>
        if progressed then
          return some { newProg := current, eqProof := eqProof, sideGoals := sideGoals }
        else
          return none
    | fuel + 1 =>
        let current ← instantiateMVars current
        let saved ← saveState
        match ← cProgNormSmart className projectionName current
            (skipRebuildClean := progressed) with
        | none =>
            saved.restore
            if progressed then
              return some { newProg := current, eqProof := eqProof, sideGoals := sideGoals }
            else
              return none
        | some stepResult =>
            let next ← instantiateMVars stepResult.newProg
            -- Speculative class search and definitional exposure may leave the
            -- program unchanged while mutating the metavariable context.
            if current.consumeMData == next.consumeMData then
              saved.restore
              if progressed then
                return some { newProg := current, eqProof := eqProof, sideGoals := sideGoals }
              else
                return none
            let stepEq ← instantiateMVars stepResult.eqProof
            let eqProof ← mkAppM ``Eq.trans #[eqProof, stepEq]
            go fuel next eqProof (sideGoals ++ stepResult.sideGoals) true
  go fuel oldProg eqProof [] false

def cProgNormApplyClassRepeat (side : CNormSide) (className projectionName : Name)
    (fuel : Nat) : TacticM Unit := do
  let goals ← getUnsolvedGoals
  let main :: rest := goals | throwError "{className}: no goals"
  let (pmGoal, irisGoal) ← Iris.ProofMode.startProofMode main
  pmGoal.withContext do
    let goal ← instantiateMVars irisGoal.goal
    let some (srcIdx, tgtIdx) ← cNormSimArgIndices? goal |
      return
    let idx := match side with
      | .source => srcIdx
      | .target => tgtIdx
    let simArgs := goal.consumeMData.getAppArgs
    let oldProg := simArgs[idx]!
    let some normResult ← cProgNormCollect className projectionName oldProg fuel |
      return
    let sideGoals ← cProgNormSolveSideGoals normResult.sideGoals
    let newProg ← cProgNormCleanExpr normResult.newProg
    let eqProof ← instantiateMVars normResult.eqProof
    let progTy ← inferType oldProg
    let newGoal := cNormReplaceSimArg goal idx newProg
    let mainProof ← mkFreshExprSyntheticOpaqueMVar
      (Iris.ProofMode.IrisGoal.toExpr { irisGoal with goal := newGoal }) (← pmGoal.getTag)
    let phi ← withLocalDeclD `itr progTy fun itr => do
      let goal' := cNormReplaceSimArg goal idx itr
      mkLambdaFVars #[itr] goal'
    let proof ← mkAppM ``cNorm_entails_replace #[phi, eqProof, mainProof]
    pmGoal.assign proof
    replaceMainGoal (mainProof.mvarId! :: sideGoals ++ rest)

partial def cProgNormRepeat (side : CNormSide) (className projectionName : Name) :
    Nat → TacticM Unit
  | 0 => pure ()
  | fuel + 1 => do
      let saved ← saveState
      try
        cProgNormApplyClass side className projectionName
        cProgNormRepeat side className projectionName fuel
      catch _ =>
        saved.restore


def cNormDischargeEquality (inline : Bool) : TacticM Unit := do
  let goals ← getUnsolvedGoals
  let equalityGoal :: continuation := goals |
    throwError "cNorm: replacement produced no equality goal"
  setGoals [equalityGoal]
  if inline then
    evalTactic (← `(tactic| unfold_cris_defs))
  if !(← getUnsolvedGoals).isEmpty then
    evalTactic (← `(tactic| hnorm_itr))
  let remaining ← getUnsolvedGoals
  unless remaining.isEmpty do
    let remainingTypes ← remaining.mapM fun goal => goal.getType
    throwError "cNorm: `hnorm_itr` did not discharge the replacement equality:{indentD remainingTypes}"
  setGoals continuation

def cNorm (side : CNormSide) (inline : Bool) : TacticM Unit := do
  cNormReplace side
  cNormDischargeEquality inline

elab "_cNormS" : tactic =>
  cNorm .source false

elab "_cNormT" : tactic =>
  cNorm .target false

macro "cNormS" : tactic =>
  `(tactic| _cNormS)

macro "cNormT" : tactic =>
  `(tactic| _cNormT)

elab "cNormInlineS" : tactic =>
  cNorm .source true

elab "cNormInlineT" : tactic =>
  cNorm .target true

end

end CRIS
