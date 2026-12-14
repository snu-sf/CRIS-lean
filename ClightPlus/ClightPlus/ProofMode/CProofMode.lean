/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.ClightPlusMemA
public import ClightPlus.ProofMode.ClightDecompose
public import ClightPlus.Compiler.ClightPlusgen
public meta import CRIS.Simulations.MSim.TacticsInit
public meta import Lean.Elab.Tactic
public meta import Iris.ProofMode.ProofModeM
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # ClightPlus proof-mode helpers

Lean port of `proofmode/CProofMode.v`.

The Rocq file combines four logical declarations with a collection of Ltac
entry points.  The latter are implemented below as Lean tactics with the same
names and the same order of operations: expose one Clight interpreter step,
use the CRIS simulation tactic, resolve the concrete composite environment,
and hide the residual Clight statement again.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Std Iris.ProofMode
open Ctypes Clight Cop
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.style.nameCheck false
set_option linter.iris.style.nameCheck false

noncomputable section

@[rocq_alias unfold_build_composite_env]
theorem unfold_build_composite_env (x : List Ctypes.composite_definition) :
    Ctypes.build_composite_env x =
      Ctypes.add_composite_definitions (PTree.empty Ctypes.composite) x := by
  rfl

/- Rocq's `Global Opaque` declarations.  `equiv_prov` was already sealed by
`ClightPlusMemA`; repeating it here records the exact downstream transparency
boundary established by `CProofMode.v`. -/
set_option allowUnsafeReducibility true in
attribute [irreducible]
  equiv_prov has_offset points_to
  Clightdefs.build_composite_env' Ctypes.build_composite_env
  encode_val cast_to_ptr

/- Rocq's `Global Arguments ... /.` declarations make these heads available
to simplification once fully applied. -/
attribute [simp]
  CRIS.ccallU CRIS.alist_add scall_c deref_loc_c assign_loc_c bool_val_c
  sem_binarith_c sem_cast_c sem_cmp_c sem_add_c sem_sub_c sem_mul_c
  sem_div_c sem_mod_c sem_and_c sem_or_c sem_xor_c Cop.sem_shl Cop.sem_shr

@[rocq_alias guard_ce__]
def guard_ce__ {A : Type u} (a : A) : A := a

@[rocq_alias hide_genv]
def hide_genv {a : GEnv.t.{g}} : GEnv.t.{g} := a

@[rocq_alias genv_incl_false]
theorem genv_incl_false (genv : GEnv.t.{g}) (fn : String) (v : Any.t.{g}) :
    GEnv.wf genv →
    (CEnv.load_genvenv genv).id2blk fn = none →
    (fn, v) ∈ genv → False := by
  intro WF FIND IN
  have Henv := CEnv.incl_incl_env genv genv WF (fun _ h => h)
  obtain ⟨blk, Hblk⟩ := Henv fn v IN
  rw [FIND] at Hblk
  simp at Hblk

public meta section

open Lean Elab Tactic Meta

def evalCPMTac (stx : TSyntax `tactic) : TacticM Unit :=
  evalTactic stx

def localIdent? (decl : LocalDecl) : Option Ident :=
  if decl.userName.isAnonymous then none else some (mkIdent decl.userName)

def isProperApp (e : Expr) : Bool :=
  match e.consumeMData with
  | .app .. => true
  | _ => false

def sequenceAppliedChild? (right : Bool) (e : Expr) : Option Expr := do
  let e := e.consumeMData
  guard <| e.isAppOfArity ``Clight.statement.Ssequence 2
  let args := e.getAppArgs
  let child := if right then args[1]! else args[0]!
  guard <| isProperApp child
  pure child

partial def findExpr? (p : Expr → Option Expr) (e : Expr) : Option Expr :=
  if let some found := p e then
    some found
  else
    match e.consumeMData with
    | .app f a => findExpr? p f <|> findExpr? p a
    | .lam _ d b _ | .forallE _ d b _ => findExpr? p d <|> findExpr? p b
    | .letE _ t v b _ => findExpr? p t <|> findExpr? p v <|> findExpr? p b
    | .proj _ _ b | .mdata _ b => findExpr? p b
    | _ => none

def findSequenceAppliedChild? (e : Expr) : Option Expr :=
  findExpr? (sequenceAppliedChild? true) e <|>
    findExpr? (sequenceAppliedChild? false) e

def alistLookup? (e : Expr) : Option (Expr × Expr × Expr) := do
  let e := e.consumeMData
  guard <| e.getAppFn.constName? == some ``CRIS.alist_find
  let args := e.getAppArgs
  guard <| 2 ≤ args.size
  pure (e, args[args.size - 2]!, args[args.size - 1]!)

partial def findAlistLookup? (e : Expr) : Option (Expr × Expr × Expr) :=
  if let some found := alistLookup? e then
    some found
  else
    match e.consumeMData with
    | .app f a => findAlistLookup? f <|> findAlistLookup? a
    | .lam _ d b _ | .forallE _ d b _ => findAlistLookup? d <|> findAlistLookup? b
    | .letE _ t v b _ => findAlistLookup? t <|> findAlistLookup? v <|> findAlistLookup? b
    | .proj _ _ b | .mdata _ b => findAlistLookup? b
    | _ => none

def listSubsetSides? (e : Expr) : Option (Expr × Expr) := do
  let some args := e.consumeMData.appM? ``List.Subset | none
  guard <| 2 ≤ args.size
  pure (args[args.size - 2]!, args[args.size - 1]!)

def stripGuardCE (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.getAppFn.constName? == some ``guard_ce__ then
    e.getAppArgs.back!
  else
    e

def eqSides? (e : Expr) : Option (Expr × Expr) := do
  let some args := e.consumeMData.appM? ``Eq | none
  guard <| 2 ≤ args.size
  pure (args[args.size - 2]!, args[args.size - 1]!)

def optionSomeValue? (e : Expr) : Option Expr := do
  let e := e.consumeMData
  guard <| e.getAppFn.constName? == some ``Option.some
  pure e.getAppArgs.back!

def findRecordedLookupValue? (key small : Expr) : TacticM (Option Expr) :=
    withMainContext do
  for decl in (← getLCtx) do
    unless decl.isImplementationDetail do
      let ty ← instantiateMVars decl.type
      let some (lhs, rhs) := eqSides? (stripGuardCE ty) | continue
      let some (_, key', small') := alistLookup? lhs | continue
      let some value := optionSomeValue? rhs | continue
      if (← isDefEq key key') && (← isDefEq small small') then
        return some value
  return none

def resolveCEnvCore : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some (lookup, key, large) := findAlistLookup? target |
    throwError "resolve_cenv: no association-list lookup occurs in the goal"
  let mut found : Option (Ident × Expr) := none
  for decl in (← getLCtx) do
    unless decl.isImplementationDetail do
      let some incl := localIdent? decl | continue
      let ty ← instantiateMVars decl.type
      let some (small, large') := listSubsetSides? ty | continue
      if ← isDefEq large large' then
        found := some (incl, small)
        break
  let some (incl, small) := found |
    throwError "resolve_cenv: no matching composite-environment inclusion hypothesis"
  let value ← match ← findRecordedLookupValue? key small with
    | some value => pure value
    | none => do
        let lookupArgs := lookup.getAppArgs
        let lookupSmall := mkAppN lookup.getAppFn
          (lookupArgs.set! (lookupArgs.size - 1) small)
        let lookupTy ← whnf (← inferType lookupSmall)
        let some optionArgs := lookupTy.appM? ``Option |
          throwError "resolve_cenv: association-list lookup does not return an `Option`"
        let valueTy := optionArgs[optionArgs.size - 1]!
        let value ← mkFreshExprMVar valueTy
        let someValue ← mkAppM ``Option.some #[value]
        let findTy ← mkEq lookupSmall someValue
        let findProof ← mkFreshExprMVar findTy MetavarKind.syntheticOpaque `FIND
        let savedGoals ← getGoals
        setGoals [findProof.mvarId!]
        try
          evalCPMTac (← `(tactic|
            (simp_all [guard_ce__, CRIS.alist_find]
             rfl)))
        catch ex =>
          setGoals savedGoals
          throw ex
        unless (← findProof.mvarId!.isAssigned) && (← getGoals).isEmpty do
          setGoals savedGoals
          throwError "resolve_cenv: could not compute the lookup in the source environment"
        setGoals savedGoals
        instantiateMVars value
  let keyStx ← Term.exprToSyntax key
  let smallStx ← Term.exprToSyntax small
  let largeStx ← Term.exprToSyntax large
  let valueStx ← Term.exprToSyntax value
  evalCPMTac (← `(tactic|
    (rw [CRIS.alist_find_incl $keyStx:term $smallStx:term $largeStx:term
      $valueStx:term $incl:ident (by assumption)
        (by simp_all [guard_ce__, CRIS.alist_find])]
     try simp)))

/-- Resolve a composite-environment lookup through the current inclusion. -/
elab "resolve_cenv" : tactic =>
  resolveCEnvCore

partial def clightHideCore : Nat → TacticM Unit
  | 0 => throwError "clight_hide: statement-hiding recursion limit reached"
  | fuel + 1 => withMainContext do
      let target ← instantiateMVars (← getMainTarget)
      let some child := findSequenceAppliedChild? target | return
      let childStx ← Term.exprToSyntax child
      let hidden := mkIdent (← mkFreshUserName `_CMD)
      evalCPMTac (← `(tactic| set $hidden:ident := $childStx:term))
      clightHideCore fuel

/-- Lean counterpart of Rocq's `clight_hide`. -/
elab "clight_hide" : tactic =>
  clightHideCore 128

partial def clightShowCore : Nat → TacticM Unit
  | 0 => throwError "clight_show: statement-exposure recursion limit reached"
  | fuel + 1 => withMainContext do
      let lctx ← getLCtx
      /- `clight_hide` introduces outer statements after their nested
      dependencies.  Expose them in the reverse order so that an inner local
      is available before its value is unfolded.  As in Rocq's backtracking
      `match goal`, statement locals absent from the goal are simply skipped. -/
      for fvarId in lctx.getFVarIds.reverse do
        let decl := lctx.getFVar! (mkFVar fvarId)
        if decl.isLet then
          let some h := localIdent? decl | continue
          let ty ← instantiateMVars decl.type
          if ty.consumeMData.isConstOf ``Clight.statement then
            evalCPMTac
              (← `(tactic| try (unfold $h:ident; try clear $h:ident)))

/-- Lean counterpart of Rocq's `clight_show`. -/
elab "clight_show" : tactic =>
  clightShowCore 128

/-- Expose one `ITree.iter` layer of the Clight small-step interpreter. -/
macro "clight_step1" : tactic =>
  `(tactic|
    (clight_show
     clight_hide
     try simp only [ITree.on_left]
     rw [itreeS.unfold_iter]
     try (first | unfold handle_runtime_env | unfold handle_runtime_env_mode)
     try simp only [FailureMode.fail_U, FailureMode.fail_N,
       FailureMode.unwrap_U, FailureMode.unwrap_N, FailureMode.ccall_U, FailureMode.ccall_N]))

/-- One Clight source step, followed by ordinary CRIS normalization. -/
macro "clStepS" : tactic =>
  `(tactic|
    (cShowS
     clight_step1
     cStepsS
     cShowS
     try resolve_cenv
     cHideS))

/-- One Clight target step, followed by ordinary CRIS normalization. -/
macro "clStepT" : tactic =>
  `(tactic|
    (cShowT
     clight_step1
     cStepsT
     cShowT
     try resolve_cenv
     cHideT))

/-- Repeated Clight source stepping. -/
macro "clStepsS" : tactic =>
  `(tactic|
    (cShowS
     repeat (clight_step1; cStepsS)
     cShowS
     try resolve_cenv
     cHideS))

/-- Repeated Clight target stepping. -/
macro "clStepsT" : tactic =>
  `(tactic|
    (cShowT
     repeat (clight_step1; cStepsT)
     cShowT
     try resolve_cenv
     cHideT))

def buildCompositeEnvPrime? (e : Expr) : Option Expr :=
  findExpr? (fun e =>
    let e := e.consumeMData
    if e.getAppFn.constName? == some ``Clightdefs.build_composite_env' then
      some e
    else
      none) e

def compositeCtor? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.getAppFn.constName? == some ``Ctypes.composite.mk then some e else none

partial def findCompositeCtor? (e : Expr) : Option Expr :=
  findExpr? compositeCtor? e

theorem ptree_get_leaf {A : Type} (i : Pos) :
    PTree.get i (PTree.Leaf : PTree.t A) = none := by
  cases i <;> rfl

def getCompositeCore (e Heqce : Ident) : TacticM Unit := withMainContext do
  let eFVar ← getFVarId e
  let eType ← instantiateMVars (← eFVar.getType)
  let some (lhs, rhs) := eqSides? eType |
    throwErrorAt e "get_composite: expected an equality hypothesis"
  let build ←
    if lhs.getAppFn.constName? == some ``Ctypes.build_composite_env then pure lhs
    else if rhs.getAppFn.constName? == some ``Ctypes.build_composite_env then pure rhs
    else
      throwErrorAt e "get_composite: expected a `build_composite_env` equation"
  let composites := build.getAppArgs.back!
  let runCompositeSimp (extra : Option Ident) : TacticM Unit := do
    match extra with
    | some compositesId =>
        evalCPMTac (← `(tactic|
          (unfold Ctypes.build_composite_env at $e:ident
           simp [$compositesId:ident, Ctypes.add_composite_definitions,
             Ctypes.composite_of_def, Ctypes.complete_members, Ctypes.complete_type,
             ptree_get_leaf, PTree.get, PTree.empty, PTree.set, Ctypes.align_attr,
             Ctypes.alignof_composite, Ctypes.alignof, Ctypes.sizeof_composite,
             Ctypes.sizeof_struct, Ctypes.sizeof_union, Ctypes.sizeof,
             Ctypes.rank_members, Ctypes.rank_type, Coqlib.align,
             Ctypes.attr_of_type, Ctypes.noattr, Archi.align_int64] at $e:ident
           try dsimp at $e:ident
           try simp [Clightdefs.tschar, Clightdefs.tuchar, Clightdefs.tshort,
             Clightdefs.tushort, Clightdefs.tint, Clightdefs.tuint,
             Clightdefs.tbool, Clightdefs.tlong, Clightdefs.tulong,
             Clightdefs.tfloat, Clightdefs.tdouble, Clightdefs.tptr,
             Clightdefs.tarray, Clightdefs.tattr, Ctypes.complete_type,
             PTree.get, PTree.empty,
             Ctypes.align_attr, Ctypes.alignof, Ctypes.sizeof,
             Ctypes.rank_type, Ctypes.attr_of_type, Ctypes.noattr,
             Archi.align_int64] at $e:ident)))
    | none =>
        evalCPMTac (← `(tactic|
          (unfold Ctypes.build_composite_env at $e:ident
           simp [Ctypes.add_composite_definitions, Ctypes.composite_of_def,
             Ctypes.complete_members, Ctypes.complete_type, ptree_get_leaf, PTree.get,
             PTree.empty, PTree.set, Ctypes.align_attr,
             Ctypes.alignof_composite, Ctypes.alignof, Ctypes.sizeof_composite,
             Ctypes.sizeof_struct, Ctypes.sizeof_union, Ctypes.sizeof,
             Ctypes.rank_members, Ctypes.rank_type, Coqlib.align,
             Ctypes.attr_of_type, Ctypes.noattr, Archi.align_int64] at $e:ident
           try dsimp at $e:ident
           try simp [Clightdefs.tschar, Clightdefs.tuchar, Clightdefs.tshort,
             Clightdefs.tushort, Clightdefs.tint, Clightdefs.tuint,
             Clightdefs.tbool, Clightdefs.tlong, Clightdefs.tulong,
             Clightdefs.tfloat, Clightdefs.tdouble, Clightdefs.tptr,
             Clightdefs.tarray, Clightdefs.tattr, Ctypes.complete_type,
             PTree.get, PTree.empty,
             Ctypes.align_attr, Ctypes.alignof, Ctypes.sizeof,
             Ctypes.rank_type, Ctypes.attr_of_type, Ctypes.noattr,
             Archi.align_int64] at $e:ident)))
  runCompositeSimp (composites.getAppFn.constName?.map mkIdent)
  let rec nameComposites (fuel : Nat) : TacticM Unit := withMainContext do
    match fuel with
    | 0 => throwError "get_composite: composite-naming recursion limit reached"
    | fuel + 1 =>
        let eFVar ← getFVarId e
        let eType ← instantiateMVars (← eFVar.getType)
        let some coValue := findCompositeCtor? eType | return
        let coValueStx ← Term.exprToSyntax coValue
        let co := mkIdent (← mkFreshUserName `co)
        evalCPMTac (← `(tactic| set $co:ident := ($coValueStx:term)))
        nameComposites fuel
  nameComposites 128
  let env ← withMainContext do
    let eFVar ← getFVarId e
    let eType ← instantiateMVars (← eFVar.getType)
    let some (lhs, rhs) := eqSides? eType |
      throwErrorAt e "get_composite: computation did not produce an equality"
    let envFVar ←
      if rhs.isFVar then pure rhs.fvarId!
      else if lhs.isFVar then pure lhs.fvarId!
      else throwErrorAt e
        "get_composite: computed environment is not a local variable\n\
         left-hand side: {lhs}\nright-hand side: {rhs}"
    let envDecl := (← getLCtx).getFVar! (mkFVar envFVar)
    pure (mkIdent envDecl.userName)
  evalCPMTac (← `(tactic|
    (subst $env:ident
     simp [PTree.elements, PTree.xelements, PTree.prev,
       PTree.prev_append] at $Heqce:ident)))

syntax (name := getCompositeSyntax) "get_composite " ident ident : tactic

/-- Compute the concrete composite environment recorded by `Heqce`. -/
elab_rules : tactic
  | `(tactic| get_composite $e:ident $Heqce:ident) =>
      getCompositeCore e Heqce

/-- Inline a source-side Clight function and expose its interpreter. -/
macro "clInlineS" : tactic =>
  `(tactic|
    (cInlineS
     cShowS
     clight_hide
     unfold interp_function function_entry_c interp_runtime_env
     cHideS))

/-- Inline a target-side Clight function and expose its interpreter. -/
macro "clInlineT" : tactic =>
  `(tactic|
    (cInlineT
     cShowT
     clight_hide
     unfold interp_function function_entry_c interp_runtime_env
     cHideT))

/- `get_composite` leaves concrete composites as named local definitions.
`clean_composites` exports their fields and then forgets each definition body,
matching the context shape produced by the Rocq tactic. -/
elab "clean_composites" : tactic => do
  let rec loop (fuel : Nat) : TacticM Unit := withMainContext do
    match fuel with
    | 0 => throwError "clean_composites: recursion limit reached"
    | fuel + 1 =>
        let lctx ← getLCtx
        for decl in lctx do
          if decl.isLet then
            let some co := localIdent? decl | continue
            let ty ← instantiateMVars decl.type
            if ty.consumeMData.isConstOf ``Ctypes.composite then
              let some value := decl.value? |
                throwError "clean_composites: composite local has no definition body"
              let value ← whnf value
              unless value.getAppFn.constName? == some ``Ctypes.composite.mk do
                throwError "clean_composites: composite body is not a constructor"
              let fields := value.getAppArgs
              unless 9 ≤ fields.size do
                throwError "clean_composites: malformed composite constructor"
              let first := fields.size - 9
              let suValue ← Term.exprToSyntax fields[first]!
              let membersValue ← Term.exprToSyntax fields[first + 1]!
              let attrValue ← Term.exprToSyntax fields[first + 2]!
              let sizeofValue ← Term.exprToSyntax fields[first + 3]!
              let alignofValue ← Term.exprToSyntax fields[first + 4]!
              let rankValue ← Term.exprToSyntax fields[first + 5]!
              let su := mkIdent (← mkFreshUserName (decl.userName.appendAfter "_co_su"))
              let members := mkIdent (← mkFreshUserName (decl.userName.appendAfter "_co_members"))
              let attr := mkIdent (← mkFreshUserName (decl.userName.appendAfter "_co_attr"))
              let sizeof := mkIdent (← mkFreshUserName (decl.userName.appendAfter "_co_sizeof"))
              let alignof := mkIdent (← mkFreshUserName (decl.userName.appendAfter "_co_alignof"))
              let rank := mkIdent (← mkFreshUserName (decl.userName.appendAfter "_co_rank"))
              evalCPMTac (← `(tactic|
                (have $su:ident : Ctypes.composite.co_su $co = $suValue:term := rfl
                 have $members:ident :
                     Ctypes.composite.co_members $co = $membersValue:term := rfl
                 have $attr:ident : Ctypes.composite.co_attr $co = $attrValue:term := rfl
                 have $sizeof:ident :
                     Ctypes.composite.co_sizeof $co = $sizeofValue:term := rfl
                 have $alignof:ident :
                     Ctypes.composite.co_alignof $co = $alignofValue:term := rfl
                 have $rank:ident : Ctypes.composite.co_rank $co = $rankValue:term := rfl
                 clear_value $co:ident)))
              loop fuel
              return
  loop 128

def computeLinkCore (H : Ident) : TacticM Unit := withMainContext do
  let hFVar ← getFVarId H
  let hType ← instantiateMVars (← hFVar.getType)
  let some (lhs, rhs) := eqSides? hType |
    throwErrorAt H "compute_link: expected an equality hypothesis"
  let some linked := optionSomeValue? rhs |
    throwErrorAt H "compute_link: expected the right-hand side to be `some linked`"
  let computed ← withTransparency .all <|
    reduce lhs (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  let some result := optionSomeValue? computed |
    throwErrorAt H "compute_link: the link computation did not reduce to `some _`"
  let resultType ← whnf (← inferType result)
  unless resultType.getAppFn.constName? == some ``Ctypes.program do
    throwErrorAt H "compute_link: the computed result is not a Ctypes program"
  let resultProof ← withTransparency .all do
    mkAppM ``Option.some.inj #[mkFVar hFVar]
  let resultEqType ← mkEq result linked
  unless ← withTransparency .all <|
      isDefEq (← inferType resultProof) resultEqType do
    throwErrorAt H "compute_link: could not extract the computed program equality"
  let resultStx ← Term.exprToSyntax result
  let ce := mkIdent `ce
  let e := mkIdent `e
  evalCPMTac (← `(tactic|
    (let $ce:ident := Ctypes.program.prog_comp_env $resultStx:term
     have $e:ident :
         Ctypes.build_composite_env
             (Ctypes.program.prog_types $resultStx:term) =
           Errors.OK $ce:ident :=
       Ctypes.program.prog_comp_env_eq $resultStx:term
     clear_value $ce:ident)))
  withMainContext do
    let resultName := `Result
    let goal ← getMainGoal
    let asserted ← withTransparency .all <|
      goal.assert resultName resultEqType resultProof
    let (_, goal) ← asserted.intro1P
    let goal ← goal.clear hFVar
    replaceMainGoal [goal]

syntax (name := computeLinkSyntax) "compute_link " ident : tactic

/-- Compute a concrete program link, retaining the linked composite
environment equation and the resulting program equality. -/
elab_rules : tactic
  | `(tactic| compute_link $H:ident) =>
      computeLinkCore H

def getCeProgram? (e : Expr) : Option Expr := do
  let e := e.consumeMData
  guard <| e.getAppFn.constName? == some ``get_ce
  pure e.getAppArgs.back!

def getPublicProgram? (e : Expr) : Option Expr := do
  let e := e.consumeMData
  guard <| e.getAppFn.constName? == some ``get_public
  pure e.getAppArgs.back!

def clightInitCore : TacticM Unit := withMainContext do
  let mut cenvHyp : Option (Ident × Expr) := none
  let mut publicHyp : Option (Ident × Expr) := none
  for decl in (← getLCtx) do
    unless decl.isImplementationDetail do
      let some h := localIdent? decl | continue
      let ty ← instantiateMVars decl.type
      let some (small, _) := listSubsetSides? ty | continue
      if let some prog := getCeProgram? small then
        cenvHyp := some (h, prog)
      else if let some prog := getPublicProgram? small then
        publicHyp := some (h, prog)
  let some (H, prog) := cenvHyp |
    throwError "_clight_init: no `get_ce` inclusion hypothesis"
  let some (H', prog') := publicHyp |
    throwError "_clight_init: no `get_public` inclusion hypothesis"
  unless ← isDefEq prog prog' do
    throwError "_clight_init: composite and public inclusions use different programs"
  let some progName := prog.getAppFn.constName? |
    throwError "_clight_init: the program must be a named definition"
  let progId := mkIdent progName
  evalCPMTac (← `(tactic|
    (unfold $progId:ident at $H:ident $H':ident
     unfold ClightPlus.get_ce at $H:ident
     unfold ClightPlus.get_public at $H':ident
     unfold Clightdefs.mkprogram at $H:ident $H':ident
     dsimp only [Ctypes.program.prog_comp_env,
       Ctypes.program.prog_public] at $H:ident $H':ident)))
  withMainContext do
    let hFVar ← getFVarId H
    let hType ← instantiateMVars (← hFVar.getType)
    let some build := buildCompositeEnvPrime? hType |
      throwError "_clight_init: could not find `build_composite_env'`"
    let buildStx ← Term.exprToSyntax build
    let sx := mkIdent (← mkFreshUserName `_x)
    let hx := mkIdent (← mkFreshUserName `_hx)
    let x := mkIdent (← mkFreshUserName `_x)
    let e := mkIdent (← mkFreshUserName `_e)
    let ce := mkIdent (← mkFreshUserName `ce)
    let He := mkIdent (← mkFreshUserName `_Heqce)
    let Heqce := mkIdent (← mkFreshUserName `Heqce)
    evalCPMTac (← `(tactic|
      (generalize $hx:ident : $buildStx:term = $sx:ident at $H:ident
       rcases $sx:ident with ⟨$x:ident, $e:ident⟩
       dsimp only [Subtype.val] at $H:ident
       clear $hx:ident
       generalize $He:ident : PTree.elements $x:ident = $ce:ident at $H:ident
       have $Heqce:ident :
           guard_ce__ ($ce:ident = PTree.elements $x:ident) := ($He:ident).symm
       clear $He:ident
       get_composite $e:ident $Heqce:ident
       try simp only [List.map] at $H':ident)))

/-- Prepare the concrete composite and public environments of a Clight program. -/
elab "_clight_init" : tactic =>
  clightInitCore

/-- Start a Clight function simulation and expose its interpreter body. -/
macro "clightStartFunSim" : tactic =>
  `(tactic|
    (cStartFunSim
     _clight_init
     unfold interp_function function_entry_c interp_runtime_env
     dsimp only [Clight.function.fn_body]
     clight_hide))

def genvAddSides? (e : Expr) : Option (Expr × Expr) := do
  let e := e.consumeMData
  guard <| e.getAppFn.constName? == some ``GEnv.add
  let args := e.getAppArgs
  guard <| 2 ≤ args.size
  pure (args[args.size - 2]!, args[args.size - 1]!)

partial def destructGenvCore (fuel : Nat) : TacticM Unit := withMainContext do
  match fuel with
  | 0 => throwError "destruct_genv: recursion limit reached"
  | fuel + 1 =>
      for decl in (← getLCtx) do
        unless decl.isImplementationDetail do
          let some H := localIdent? decl | continue
          let ty ← instantiateMVars decl.type
          let some (small, large) := listSubsetSides? ty | continue
          let some (left, right) := genvAddSides? small | continue
          let leftStx ← Term.exprToSyntax left
          let rightStx ← Term.exprToSyntax right
          let largeStx ← Term.exprToSyntax large
          let Hleft := mkIdent (← mkFreshUserName (decl.userName.appendAfter "_left"))
          let Hright := mkIdent (← mkFreshUserName (decl.userName.appendAfter "_right"))
          evalCPMTac (← `(tactic|
            (have $Hleft:ident : List.Subset $leftStx:term $largeStx:term :=
               fun _ hmem => $H:ident (by
                 simpa only [GEnv.add] using
                   List.mem_append_left $rightStx:term hmem)
             have $Hright:ident : List.Subset $rightStx:term $largeStx:term :=
               fun _ hmem => $H:ident (by
                 simpa only [GEnv.add] using
                   List.mem_append_right $leftStx:term hmem)
             clear $H:ident)))
          destructGenvCore fuel
          return

/-- Split all global-environment inclusions whose source is `GEnv.add`. -/
elab "destruct_genv" : tactic =>
  destructGenvCore 128

def listMembershipArgs? (e : Expr) : Option (Expr × Expr) := do
  let some args := e.consumeMData.appM? ``Membership.mem | none
  guard <| 2 ≤ args.size
  pure (args[args.size - 1]!, args[args.size - 2]!)

def tryCloseGenvMembership (list : Expr) : TacticM Bool := do
  let list ← whnf list
  let head := list.consumeMData.getAppFn.constName?
  if head == some ``List.append || head == some ``GEnv.add then
    return false
  let saved ← saveState
  try
    evalCPMTac (← `(tactic| assumption))
    if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  saved.restore
  let saved ← saveState
  try
    let extra := list.getAppFn.constName?.filter fun name =>
      name != ``List.cons && name != ``List.nil && name != ``List.append
    match extra with
    | some name =>
        let nameStx := mkIdent name
        evalCPMTac (← `(tactic|
          (repeat unfold_mod
           simp_all [$nameStx:ident, GEnv.add]
           try aesop)))
    | none =>
        evalCPMTac (← `(tactic|
          (repeat unfold_mod
           simp_all [GEnv.add]
           try aesop)))
    if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  saved.restore
  return false

partial def proveGenvInclCore (fuel : Nat) : TacticM Unit := withMainContext do
  match fuel with
  | 0 => throwError "prove_genv_incl: recursion limit reached"
  | fuel + 1 =>
      let target ← instantiateMVars (← getMainTarget)
      let some (_, list) := listMembershipArgs? target |
        throwError "prove_genv_incl: goal is not list membership"
      for decl in (← getLCtx) do
        unless decl.isImplementationDetail do
          let some H := localIdent? decl | continue
          let ty ← instantiateMVars decl.type
          let some (small, large) := listSubsetSides? ty | continue
          if (← isDefEq list large) && !(← isDefEq small large) then
            evalCPMTac (← `(tactic| apply $H:ident))
            proveGenvInclCore fuel
            return
      if ← tryCloseGenvMembership list then return
      throwError "prove_genv_incl: no matching inclusion or concrete membership proof"

/-- Prove membership in a global environment through the available inclusions. -/
elab "prove_genv_incl" : tactic =>
  proveGenvInclCore 128

partial def proveGenvIncl2Core (fuel : Nat) : TacticM Unit := do
  match fuel with
  | 0 => throwError "prove_genv_incl2: recursion limit reached"
  | fuel + 1 =>
      let saved ← saveState
      try
        proveGenvInclCore fuel
        return
      catch _ => saved.restore
      let saved ← saveState
      try
        evalCPMTac (← `(tactic| (apply List.mem_append.mpr; left)))
        proveGenvIncl2Core fuel
        return
      catch _ => saved.restore
      evalCPMTac (← `(tactic| (apply List.mem_append.mpr; right)))
      proveGenvIncl2Core fuel

/-- Membership solver that additionally chooses either side of append. -/
elab "prove_genv_incl2" : tactic =>
  proveGenvIncl2Core 128

def syscallId2Blk? (e : Expr) : Option (Expr × Expr × Expr) := do
  let e := e.consumeMData
  guard <| e.getAppFn.constName? == some ``CEnv.t.id2blk
  let args := e.getAppArgs
  guard <| 2 ≤ args.size
  let cenv := args[args.size - 2]!.consumeMData
  guard <| cenv.getAppFn.constName? == some ``CEnv.load_genvenv
  pure (e, cenv.getAppArgs.back!, args.back!)

partial def findSyscallId2Blk? (e : Expr) : Option (Expr × Expr × Expr) :=
  if let some found := syscallId2Blk? e then some found
  else
    match e.consumeMData with
    | .app f a => findSyscallId2Blk? f <|> findSyscallId2Blk? a
    | .lam _ d b _ | .forallE _ d b _ =>
        findSyscallId2Blk? d <|> findSyscallId2Blk? b
    | .letE _ t v b _ =>
        findSyscallId2Blk? t <|> findSyscallId2Blk? v <|> findSyscallId2Blk? b
    | .proj _ _ b | .mdata _ b => findSyscallId2Blk? b
    | _ => none

def clSyscallFindCore : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some (lookup, _, _) := findSyscallId2Blk? target |
    throwError "clSyscallPre: no `CEnv.id2blk` lookup occurs in the goal"
  let lookupStx ← Term.exprToSyntax lookup
  let EQ := mkIdent (← mkFreshUserName `_scall_find)
  let scallId := mkIdent (← mkFreshUserName `_scall_id)
  evalCPMTac (← `(tactic|
    (cases $EQ:ident : $lookupStx:term with
     | some $scallId:ident => simp only
     | none =>
         exfalso
         eapply genv_incl_false
         · assumption
         · exact $EQ:ident
         · destruct_genv
           prove_genv_incl)))

elab "_clSyscallFind" : tactic =>
  clSyscallFindCore

/-- Enter the target-side Clight system-call branch. -/
macro "clSyscallPre" : tactic =>
  `(tactic|
    (simp
     _clSyscallFind
     cStepsT
     cShowT
     try resolve_cenv
     cHideT))

/-- Finish a target-side Clight system call and resume statement execution. -/
macro "clSyscallPost" : tactic =>
  `(tactic|
    (simp only [← Nat.pred_eq_sub_one, SuccNat2Pos.pred_id]
     rw [genv_incl_gd] <;> try assumption
     · simp
       cStepsT
       unfold scall_c_body_main
       cSimpl
       cStepsT
       cShowT
       try resolve_cenv
       cHideT
     · destruct_genv
       repeat unfold_mod
       simp
       prove_genv_incl2
       simp_all))

def isDecomposeRelationType (ty : Expr) : TacticM Bool := do
  forallTelescopeReducing ty fun xs body => do
    unless xs.size == 2 do return false
    try
      let biTy ← mkAppM ``Iris.BI #[body]
      return (← synthInstance? biTy).isSome
    catch _ =>
      return false

def findPendingDecomposeRelation : TacticM MVarId := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let mvars ← getMVarsNoDelayed target
  for mvar in mvars do
    unless ← mvar.isAssignedOrDelayedAssigned do
      let decl ← mvar.getDecl
      if decl.userName == `clDecomposeTail then
        return mvar
  for mvar in mvars do
    unless ← mvar.isAssignedOrDelayedAssigned do
      let ty ← instantiateMVars (← mvar.getType)
      if ← isDecomposeRelationType ty then
        mvar.setUserName `clDecomposeTail
        return mvar
  throwError "clDecompose: no pending binary Iris relation occurs in the goal"

def elaborateSep (body lhs rhs : Expr) : TacticM Expr := do
  let lhsStx ← Term.exprToSyntax lhs
  let rhsStx ← Term.exprToSyntax rhs
  elabTerm (← `(term| iprop($lhsStx:term ∗ $rhsStx:term))) (some body)

def elaboratePure (body proposition : Expr) : TacticM Expr := do
  let propositionStx ← Term.exprToSyntax proposition
  elabTerm (← `(term| iprop(⌜$propositionStx:term⌝))) (some body)

def elaborateEmp (body : Expr) : TacticM Expr := do
  elabTerm (← `(term| iprop(emp))) (some body)

def extendDecomposeRelation
    (mkHead : Expr → Array Expr → Expr → TacticM Expr) : TacticM Unit :=
    withMainContext do
  let relation ← findPendingDecomposeRelation
  let relationTy ← instantiateMVars (← relation.getType)
  let tail ← mkFreshExprMVar relationTy MetavarKind.syntheticOpaque `clDecomposeTail
  tail.mvarId!.setUserName `clDecomposeTail
  forallTelescopeReducing relationTy fun xs body => do
    unless xs.size == 2 do
      throwError "clDecompose: the pending relation is not binary"
    let head ← mkHead relationTy xs body
    let tailBody := mkAppN tail xs
    let combined ← elaborateSep body head tailBody
    relation.assign (← mkLambdaFVars xs combined)

def closeDecomposeRelation : TacticM Unit := withMainContext do
  let relation ← findPendingDecomposeRelation
  let relationTy ← instantiateMVars (← relation.getType)
  forallTelescopeReducing relationTy fun xs body => do
    unless xs.size == 2 do
      throwError "clDecomposeClose: the pending relation is not binary"
    let result ← elaborateEmp body
    relation.assign (← mkLambdaFVars xs result)
  evalCPMTac (← `(tactic| try dsimp only))

partial def findPairSecondFor? (key : Expr) (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if e.getAppFn.constName? == some ``Prod.mk then
    let args := e.getAppArgs
    if let (some key', some value) :=
        (args[args.size - 2]?, args[args.size - 1]?) then
      if ← isDefEq key key' then
        return some value
  match e with
  | .app f a =>
      if let some value ← findPairSecondFor? key f then return some value
      findPairSecondFor? key a
  | .lam _ d b _ | .forallE _ d b _ =>
      if let some value ← findPairSecondFor? key d then return some value
      findPairSecondFor? key b
  | .letE _ t v b _ =>
      if let some value ← findPairSecondFor? key t then return some value
      if let some value ← findPairSecondFor? key v then return some value
      findPairSecondFor? key b
  | .proj _ _ b | .mdata _ b => findPairSecondFor? key b
  | _ => return none

elab "_clDecomposeMark" : tactic => do
  let relation ← findPendingDecomposeRelation
  relation.setUserName `clDecomposeTail

syntax (name := clDecomposePropSyntax) "clDecomposeProp " term : tactic

/-- Add a user-supplied Iris proposition to the intermediate relation. -/
elab_rules : tactic
  | `(tactic| clDecomposeProp $P:term) =>
      extendDecomposeRelation fun relationTy xs body => do
        let p ← elabTerm P (some relationTy)
        let p := mkAppN p xs
        unless ← isDefEq (← inferType p) body do
          throwError "clDecomposeProp: proposition has the wrong carrier"
        return p

syntax (name := clDecomposeVarSyntax) "clDecomposeVar " term : tactic

/-- Record the current target temporary-environment binding for `x`. -/
elab_rules : tactic
  | `(tactic| clDecomposeVar $xStx:term) => do
      withMainContext do
        let x ← instantiateMVars (← elabTerm xStx none)
        let target ← instantiateMVars (← getMainTarget)
        let some value ← findPairSecondFor? x target |
          throwError "clDecomposeVar: no pair with key {x} occurs in the goal"
        extendDecomposeRelation fun _relationTy xs body => do
          let some tgt := xs[1]? |
            throwError "clDecomposeVar: the intermediate relation is not binary"
          let result ← mkAppM ``Prod.snd #[tgt]
          let leRet ← mkAppM ``Prod.snd #[result]
          let le ← mkAppM ``Prod.fst #[leRet]
          let lookup ← mkAppM ``CRIS.alist_find #[x, le]
          let someValue ← mkAppM ``Option.some #[value]
          let proposition ← mkEq lookup someValue
          elaboratePure body proposition

syntax (name := clDecomposeHypStringSyntax) "clDecomposeHyp " str : tactic
syntax (name := clDecomposeHypIdentSyntax) "clDecomposeHyp " ident : tactic

def clDecomposeHypCore (hyp : Ident) : TacticM Unit := do
  let (_, irisGoal) ← startProofMode (← getMainGoal)
  let some (uniq, P) := irisGoal.hyps.find? hyp.getId |
    throwErrorAt hyp "clDecomposeHyp: unknown Iris hypothesis {hyp.getId}"
  addHypInfo hyp hyp.getId uniq irisGoal.prop P
  extendDecomposeRelation fun _relationTy _xs body => do
    unless ← isDefEq (← inferType P) body do
      throwError "clDecomposeHyp: hypothesis has the wrong Iris carrier"
    return P

/-- Add a named proof-mode hypothesis to the intermediate relation. -/
elab_rules : tactic
  | `(tactic| clDecomposeHyp $hyp:ident) =>
      clDecomposeHypCore hyp
  | `(tactic| clDecomposeHyp $hyp:str) =>
      clDecomposeHypCore (mkIdent (Name.mkSimple hyp.getString))

/-- Finish the intermediate relation with `emp`. -/
elab "clDecomposeClose" : tactic =>
  closeDecomposeRelation

/- Decompose a Clight execution at the delimiter continuation and leave the
prefix simulation as the focused goal.  The continuation branch is prepared
exactly as in Rocq: introduce both returned configurations and the relation
resource, destruct the target Clight result, then expose `handle_ct`. -/
macro "clDecompose" : tactic =>
  `(tactic|
    (rw [clight_decompose]
     try rw [CRIS.SRed.bind]
     try rw [CRIS.SBRed.bind]
     try rw [itreeS.bind_bind]
     iapply CRIS.wsim_bind
     isplitr []
     · _clDecomposeMark
     · iintro %src %tgt GRT
       rcases tgt with ⟨st, ct, le, rv⟩
       unfold handle_ct))

end

end


end ClightPlus
