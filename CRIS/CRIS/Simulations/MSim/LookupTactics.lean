/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.FnsemLookup
public import CRIS.Simulations.MSim.ISim
public import CRIS.IrisCompat.Std.FinMaps
public meta import Lean.Elab.Tactic
public meta import CRIS.Lib.AList

@[expose] public section

/-! # Symbolic specification and function lookup

Rocq mapping for `FnsemLookup.v` and `TacticsCommon.v`

* `typeclasses eauto with fnsem_lookup` → `synthInstance` on the result classes.
* `cbn [SMod.fnsems]`, `unify k k1` → `whnfHeadPred`, `isDefEqGuarded`.
* `eval unfold ...; eval cbv beta zeta` → `deltaOnce?` with `zetaReduce`.
* `eassumption`, `eauto with inline_cond` → `MVarId.assumption`, followed
  by the `ISim.fnsem_ext_subseteq` transport hint.
* `simpl; reflexivity` → `MVarId.refl` with definitional reduction.
* `rewrite H`, `erewrite (lookup_weaken ...)` → `MVarId.rewrite` with the
  local hypothesis or with `Iris.Std.lookup_weaken` applied to the submap lookup.
-/

namespace CRIS

open Iris.Std Lean Meta Elab Tactic

theorem lookup_of_subspec {«Σ» : GRA.{g+1}} {sp' sp : specmap.{g} «Σ»}
    {key : fname} {v : fspec_rel.{g} «Σ»} (h : sp' ⊆ sp)
    (look : PartialMap.get? sp'.1 key = some v) : PartialMap.get? sp.1 key = some v :=
  lookup_weaken look h.1

public meta section
namespace Lookup

/-- Reduce projections and map aliases just far enough to expose the insert
chain. Recursion follows its tail and stops at the first unifiable key. -/
partial def normalizeLeaf (m key : Expr) : MetaM Expr := do
  -- Coq: cbn [SMod.fnsems]. A singleton is an insert into the empty map.
  let m ← whnfHeadPred m fun e =>
    pure (!e.isAppOf ``PartialMap.insert && !e.isAppOf ``EmptyCollection.emptyCollection)
  -- Coq: | |- MapLookupResult (<[?k1 := ?v]> ?m) ?k _ => unify k k1
  let_expr PartialMap.insert _ _ _ _ tail k₁ _ := m | return m
  if ← isDefEqGuarded key k₁ then
    return mkAppN m.getAppFn (m.getAppArgs.set! 5 key)
  -- Coq: | |- MapLookupResult (<[?k1 := ?v1]> ?m) ?k ?out => ... lookup_result_insert
  let tail' ← normalizeLeaf tail key
  return mkAppN m.getAppFn (m.getAppArgs.set! 4 tail')

def lookupEvidence (m key : Expr) (leaf : Bool) : MetaM Expr := do
  let out ← mkFreshExprMVar (← inferType (← mkAppM ``PartialMap.get? #[m, key]))
  let cls := if leaf then ``MapLookupResult else ``FnsemLookupResult
  let inst ← synthInstance (← mkAppM cls #[m, key, out])
  let proj := if leaf then ``MapLookupResult.map_lookup_result_eq
                     else ``FnsemLookupResult.fnsem_lookup_result_eq
  let args := Array.replicate (if leaf then 9 else 4) none
  mkAppOptM proj (args.push (some inst))

def rewriteLookup (goal : MVarId) (eq : Expr) (firstOnly := false) : MetaM MVarId := do
  let r ← goal.rewrite (← goal.getType) eq
    (config := { occs := if firstOnly then .pos [1] else .all, transparency := .default })
  unless r.mvarIds.isEmpty do throwError "lookup: unexpected rewrite premises"
  goal.replaceTargetEq r.eNew r.eqProof

/-- `fnsem_lookup_delta_outer_once_opt`. `getAppFn` and `mkAppN` implement
the two application-spine recursions `outer_head` and `replace_outer_head`.
Rebuild the application before beta/zeta reduction to avoid unfolding a
wrapper's arguments as a side effect. -/
def deltaOnce? (e : Expr) : MetaM (Option Expr) := do
  -- Coq: | ?f ?x => ... | _ => ... (the application spine)
  let .const name us := e.getAppFn | return none
  let info ← getConstInfo name
  let some body := info.value? | return none
  let raw := mkAppN (body.instantiateLevelParams info.levelParams us) e.getAppArgs
  let next ← zetaReduce raw.headBeta (zetaDelta := false)
  if next == e then return none
  return some next.consumeMData

def isModuleType (ty : Expr) : Bool :=
  ty.isAppOf ``Mod.t || ty.isAppOf ``SMod.t

def isFnsemMapType (ty : Expr) : Bool :=
  ty.isAppOf ``fnsemMap || ty.isAppOf ``fnsemmap ||
    (ty.isAppOfArity ``GMap 5 && ty.getAppArgs[0]!.isConstOf ``fname &&
      ty.appArg!.isAppOf ``Option)

/-- `fnsem_lookup_has_module_arg` / `has_map_arg` and `normalize_*_args`.
The two traversals differ only in their argument type predicate. -/
def normalizeArgs? (e : Expr) (accept : Expr → Bool) (go : Expr → MetaM Expr) :
    MetaM (Option Expr) := do
  let mut found := false
  let mut args := #[]
  -- Coq: | ?f ?x => ... (left-to-right traversal of the application spine)
  for x in e.getAppArgs do
    -- Coq: | @Mod.t _ | @SMod.t _ => ... ; likewise the two gmap types.
    if accept (← inferType x) then
      found := true
      args := args.push (← go x)
    else
      -- Coq: | _ => constr:(f' x)
      args := args.push x
  -- Coq: | _ => constr:(false) in has_*_arg
  return if found then some (mkAppN e.getAppFn args) else none

/-- The two module constructors share the order of their seven fields and
the implicit GRA parameter. -/
def isModuleCtor (e : Expr) : Bool :=
  e.isAppOfArity ``Mod.t.mk 8 || e.isAppOfArity ``SMod.t.mk 8

mutual

/-- Partial recursion follows aliases to either a constructor or an opaque
head, then follows module arguments under a registered wrapper. -/
partial def normalizeModule (m key : Expr) : MetaM Expr := do
  match m.getAppFn.constName? with
  -- Coq: | @Mod.mk ... ?fns ... => ... normalize_map fns
  | some ``Mod.t.mk =>
      let args := m.getAppArgs
      return mkAppN m.getAppFn (args.set! 2 (← normalizeMap args[2]! key))
  -- Coq: | @SMod.mk ... ?fns ... => ... normalize_map fns
  | some ``SMod.t.mk =>
      let args := m.getAppArgs
      return mkAppN m.getAppFn (args.set! 2 (← normalizeMap args[2]! key))
  -- Coq: | _ => let delta := fnsem_lookup_delta_outer_once_opt m in ...
  | _ =>
      match ← deltaOnce? m with
      -- Coq: | Some ?m' => lazymatch m' with ...
      | some m' =>
          -- Coq: | @Mod.mk ... / @SMod.mk ... => ... has_module_arg m
          -- Both constructors preserve their wrapper iff it has module arguments.
          if isModuleCtor m' then
            -- Coq: | true => fnsem_lookup_normalize_module_args m
            if let some out ← normalizeArgs? m isModuleType (normalizeModule · key) then
              return out
          -- Coq: | false => normalize_module m' ; | _ => normalize_module m'
          return ← normalizeModule m' key
      -- Coq: | None => constr:(m)
      | none => return m

/-- `fnsem_lookup_normalize_map` keeps composition heads for class search.
The explicit insert case combines the leaf of this recursion with the
priority-5 insert hint so an opaque tail need not be traversed after a hit. -/
partial def normalizeMap (m key : Expr) : MetaM Expr := do
  match m.getAppFn.constName? with
  -- Coq: | Mod.fnsems ?md => ... (@Mod.mk ... ?fns ... | _)
  | some ``Mod.fnsems | some ``Mod.t.fnsems =>
      let md ← normalizeModule m.appArg! key
      if md.isAppOf ``Mod.t.mk then
        return ← normalizeMap md.getAppArgs[2]! key
      return mkApp m.appFn! md
  -- Coq: | SMod.fnsems ?md => ... (@SMod.mk ... ?fns ... | _)
  | some ``SMod.fnsems | some ``SMod.t.fnsems =>
      let md ← normalizeModule m.appArg! key
      if md.isAppOf ``SMod.t.mk then
        return ← normalizeMap md.getAppArgs[2]! key
      return mkApp m.appFn! md
  -- Coq: | @base.empty _ _ => constr:(m)
  | some ``EmptyCollection.emptyCollection => return m
  -- Coq: | |- MapLookupResult (<[?k1 := ?v]> ?m) ?k _ => unify k k1
  | some ``PartialMap.insert => normalizeLeaf m key
  -- Coq: | _ => let has_arg := fnsem_lookup_has_map_arg m in ...
  | _ =>
      -- Coq: | true => fnsem_lookup_normalize_map_args m
      if let some out ← normalizeArgs? m isFnsemMapType (normalizeMap · key) then
        return out
      -- Coq: | false => ... delta_outer_once_opt m
      match ← deltaOnce? m with
      -- Coq: | Some ?m' => fnsem_lookup_normalize_map m'
      | some m' => normalizeMap m' key
      -- Coq: | None => constr:(m)
      | none => return m

end

def rewriteFnsemLookup (goal : MVarId) (m key : Expr) : TacticM MVarId := goal.withContext do
  -- Coq: first [assert (Hlookup : FnsemLookupResult fl fn _) ... | let fl' := ...]
  let proof ← match ← tryTactic? (lookupEvidence m key false) with
    | some eq => pure eq
    | none => lookupEvidence (← normalizeMap m key) key false
  -- Coq: destruct Hlookup as [Hlookup]; rewrite {1}Hlookup; clear Hlookup.
  rewriteLookup goal proof true

/-- The two transport branches both consume a submap. Only `fnsem_ext`
needs the additional projection out of the opaque relation. -/
def transport? (ty h : Expr) (isExt : Bool) : MetaM (Option (Expr × Expr × Expr)) := do
  if isExt then
    -- Coq: | EXT : ISim.fnsem_ext _ ?fl0 ?fl |- ?fl !! ?fn = Some _ =>
    unless ty.isAppOf ``ISim.fnsem_ext do return none
    let sub ← mkAppOptM ``ISim.fnsem_ext_subseteq ((ty.getAppArgs.push h).map some)
    return some (ty.appFn!.appArg!, ty.appArg!, sub)
  -- Coq: | SUB : ?fl0 ⊆ ?fl |- ?fl !! ?fn = Some _ =>
  let_expr HasSubset.Subset _ _ sm lg := ty | return none
  return some (sm, lg, h)

/-- Partial recursion follows strict map inclusions. `seen` also skips
cycles of syntactically different but mutually included maps. -/
partial def proveInlineCond (goal : MVarId) (seen : List Expr := []) :
    TacticM Unit := goal.withContext do
  -- Coq: first [ eassumption
  if ← tryTactic goal.assumption then return
  let target ← instantiateMVars (← goal.getType)
  if let some (_, lhs, rhs) := target.eq? then
    if lhs.isAppOfArity ``PartialMap.get? 6 && rhs.isAppOf ``Option.some then
      let m := lhs.appFn!.appArg!
      let key := lhs.appArg!
      let decls := (← getLCtx).getFVarIds.reverse
      -- Coq: | solve [eauto with inline_cond] | match goal with SUB : ... =>
      -- These alternatives backtrack on failure, in that order.
      for isExt in [true, false] do
        for id in decls do
          if (← id.getDecl).isImplementationDetail then continue
          let ty ← instantiateMVars (← id.getType)
          let some (sm, lg, sub) ← transport? ty (mkFVar id) isExt | continue
          -- Coq: first [constr_eq fl0 fl; fail 1 | idtac]
          unless lg == m && sm != m && !seen.contains sm do continue
          if ← tryTactic (do
              -- Coq: eapply (lookup_weaken fl0 fl fn); [prove_inline_cond | exact SUB]
              let lookup ← mkAppM ``PartialMap.get? #[sm, key]
              let child ← mkFreshExprSyntheticOpaqueMVar (← mkEq lookup rhs)
              proveInlineCond child.mvarId! (m :: seen)
              let proof ← mkAppM ``lookup_weaken #[child, sub]
              unless ← goal.checkedAssign proof do failure) then return
      -- Coq: | lazymatch goal with |- ?fl !! ?fn = Some _ =>
      --   solve [rewrite_fnsem_lookup fl fn; simpl; reflexivity]
      if ← tryTactic (do
          let next ← rewriteFnsemLookup goal m key
          next.refl) then return
      -- Coq: | solve [simpl_map; rewrite /SB.sandbox_body /=; reflexivity]
      -- For a raw concrete map, the same leaf class supplies simpl_map.
      if ← tryTactic (do
          let eq ← lookupEvidence (← normalizeLeaf m key) key true
          let next ← rewriteLookup goal eq
          next.refl) then return
  -- Definitional reduction handles the remaining sandbox_body projections.
  if ← tryTactic goal.refl then return
  -- Coq: | fail 1 "cInline: unable to resolve the function body lookup"
  throwError "cInline: unable to resolve the function body lookup"

def simplifySpec (goal : MVarId) : TacticM MVarId := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  -- Coq: try match goal with |- context [ ?sp.1 !! ?key ] =>
  let some lookup := target.find? (fun e =>
    e.isAppOfArity ``PartialMap.get? 6 &&
      e.appFn!.appArg!.isAppOf ``Prod.fst && !e.hasLooseBVars) | return goal
  let m := lookup.appFn!.appArg!
  let key := lookup.appArg!
  let sp := m.appArg!
  let decls := (← getLCtx).getFVarIds.reverse
  -- Coq: | H : sp.1 !! _ = _ |- _ => rewrite H
  for id in decls do
    if (← id.getDecl).isImplementationDetail then continue
    let some (_, lhs, _) := (← instantiateMVars (← id.getType)).eq? | continue
    unless lhs.isAppOfArity ``PartialMap.get? 6 && lhs.appFn!.appArg! == m do continue
    if let some next ← tryTactic? (rewriteLookup goal (mkFVar id)) then return next
  -- Coq: | H : ?sp' ⊆ sp |- _ => erewrite -> (lookup_weaken sp'.1 sp.1 key)
  for id in decls do
    if (← id.getDecl).isImplementationDetail then continue
    let_expr HasSubset.Subset _ _ sm lg := (← instantiateMVars (← id.getType)) | continue
    unless lg == sp do continue
    if let some next ← tryTactic? (do
        let m' ← mkAppM ``Prod.fst #[sm]
        let eq ← lookupEvidence (← normalizeLeaf m' key) key true
        let proof ← withDefault <| mkAppM ``lookup_of_subspec #[mkFVar id, eq]
        rewriteLookup goal proof) then return next
  -- Coq: the enclosing try leaves the goal unchanged.
  return goal

end Lookup

elab "rewrite_fnsem_lookup " m:term:max ppSpace key:term:max : tactic => withMainContext do
  let mapExpr ← elabTerm m none
  let keyExpr ← elabTerm key (some (mkConst ``fname))
  replaceMainGoal [← Lookup.rewriteFnsemLookup (← getMainGoal) mapExpr keyExpr]

elab "simpl_sp" : tactic => do
  replaceMainGoal [← Lookup.simplifySpec (← getMainGoal)]

end

end CRIS
