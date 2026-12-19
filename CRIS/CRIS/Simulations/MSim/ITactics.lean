/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.ISim
public import CRIS.Simulations.MSim.TacticsCommon
public meta import Lean.Elab.Tactic
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Iris-level MSim tactics

Lean tactic shorthands mirroring `theories/simulations/msim/ITactics.v`.

* `_istep_s`, `_istep_t`, `_istep`, `_iforce_s`, and `_iforce_t` read the last
  two arguments of `isim`, which are independent of contextuality.
* `ibind` uses the named `QQ` parameter of `isim_bind`.
* `iIst` extracts the invariant from the goal and translates `iAssert` to
  `ihave` with the same proof-mode selection.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Lean Elab Tactic Meta
open itreeS
open Paco
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

public meta section

macro "_isim_norm" : tactic =>
  `(tactic|
    (try simp only [itreeS.bind_ret_l, itreeS.bind_ret_r, itreeS.bind_tau,
      itreeS.bind_vis, itreeS.bind_bind]))

structure IsimGoalParts where
  srcProg : Expr
  tgtProg : Expr

meta def getIsimGoalParts : TacticM IsimGoalParts := do
  let (_, irisGoal) ← Iris.ProofMode.startProofMode (← getMainGoal)
  let goal ← instantiateMVars irisGoal.goal
  if goal.consumeMData.getAppFn.constName? != some ``isim then
    throwError "ITactics: goal is not an `isim` proof-mode entailment"
  let args := goal.consumeMData.getAppArgs
  if args.size < 2 then
    throwError "ITactics: unexpected `isim` argument shape"
  let srcProg := args[args.size - 2]!
  let tgtProg := args[args.size - 1]!
  pure { srcProg, tgtProg }

/- After `cNorm`, primitive event programs are exposed as a raw
`ITree.bind`.  The simulation rules use the same event result type, so the
bind continuation can be passed through unchanged. -/
meta def getBindContinuation? (prog : Expr) : TacticM (Option Expr) := do
  let prog ← exposeReducibleHeadUntil [``itreeS.ITree.bind] prog
  unless prog.consumeMData.getAppFn.constName? == some ``itreeS.ITree.bind do
    return none
  return lastArg? prog

meta def exprToTermSyntax (e : Expr) : TacticM (TSyntax `term) :=
  return ⟨← Term.exprToSyntax e⟩

def looksLikeFSpec (e : Expr) : Bool :=
  containsConst ``FSpec e || containsConst ``fspec_to_rel e

meta def evalITactic (stx : Syntax) : TacticM Unit :=
  evalTactic stx

def userIdent (name : String) : TSyntax `ident :=
  mkIdent (Name.mkSimple name)

elab "_itry_simp" : tactic => do
  try
    evalITactic (← `(tactic| simp only))
  catch _ =>
    pure ()

elab "_itry_iexists" : tactic => do
  let (_, irisGoal) ← Iris.ProofMode.startProofMode (← getMainGoal)
  let goal ← instantiateMVars irisGoal.goal
  if hasHead goal ``Iris.BI.BIBase.exists then
    evalITactic (← `(tactic| iexists _))
  else
    pure ()

elab "_istep_s" : tactic => do
  let parts ← getIsimGoalParts
  let src := parts.srcProg
  let q := userIdent "_q"
  let asm := userIdent "ASM"
  if hasHead src ``itreeS.Tau then
    evalITactic (← `(tactic| iapply isim_tau_src))
  else if hasHeadOrContains src ``msim_take_src && looksLikeFSpec src then
    match ← getBindContinuation? src with
    | some k =>
        let k ← exprToTermSyntax k
        evalITactic (← `(tactic|
          (iapply (isim_take_src_fspec (k_src := $k));
           iintro %$q:ident; try simp only at $q:ident)))
    | none =>
        evalITactic (← `(tactic|
          (iapply isim_take_src_fspec; iintro %$q:ident; try simp only at $q:ident)))
  else if hasHeadOrContains src ``msim_take_src || containsConst ``coreE.Take src then
    match ← getBindContinuation? src with
    | some k =>
        let k ← exprToTermSyntax k
        evalITactic (← `(tactic|
          (iapply (isim_take_src (k_src := $k)); iintro %$q:ident)))
    | none =>
        evalITactic (← `(tactic| (iapply isim_take_src; iintro %$q:ident)))
  else if hasHeadOrContains src ``msim_assume_src || containsConst ``agE.Assume src then
    match ← getBindContinuation? src with
    | some k =>
        let k ← exprToTermSyntax k
        evalITactic (← `(tactic|
          (iapply (isim_assume_src (k_src := $k)); iintro $asm:ident)))
    | none =>
        evalITactic (← `(tactic| (iapply isim_assume_src; iintro $asm:ident)))
  else if hasHeadOrContains src ``msim_assume_res_src || containsConst ``agE.AssumeRes src then
    match ← getBindContinuation? src with
    | some k =>
        let k ← exprToTermSyntax k
        evalITactic (← `(tactic|
          (iapply (isim_assume_res_src (k_src := $k)); iintro $asm:ident)))
    | none =>
        evalITactic (← `(tactic| (iapply isim_assume_res_src; iintro $asm:ident)))
  else if containsConst ``assume src then
    evalITactic (← `(tactic| (iapply isim_asm_src; iintro %$asm:ident)))
  else
    throwError "_istep_s: no source step applies"

macro "istep_s" : tactic =>
  `(tactic|
    (cNormS
     try _istep_s
     try simp only
     cNormS))

macro "isteps_s" : tactic =>
  `(tactic|
    (cNormS
     repeat
       (_istep_s
        try simp only
        cNormS)))

elab "_istep_t" : tactic => do
  let parts ← getIsimGoalParts
  let tgt := parts.tgtProg
  let q := userIdent "_q"
  let grt := userIdent "GRT"
  if hasHead tgt ``itreeS.Tau then
    evalITactic (← `(tactic| iapply isim_tau_tgt))
  else if hasHeadOrContains tgt ``msim_choose_tgt && looksLikeFSpec tgt then
    match ← getBindContinuation? tgt with
    | some k =>
        let k ← exprToTermSyntax k
        evalITactic (← `(tactic|
          (iapply (isim_choose_tgt_fspec (k_tgt := $k));
           iintro %$q:ident; try simp only at $q:ident)))
    | none =>
        evalITactic (← `(tactic|
          (iapply isim_choose_tgt_fspec; iintro %$q:ident; try simp only at $q:ident)))
  else if hasHeadOrContains tgt ``msim_choose_tgt || containsConst ``coreE.Choose tgt then
    match ← getBindContinuation? tgt with
    | some k =>
        let k ← exprToTermSyntax k
        evalITactic (← `(tactic|
          (iapply (isim_choose_tgt (k_tgt := $k)); iintro %$q:ident)))
    | none =>
        evalITactic (← `(tactic| (iapply isim_choose_tgt; iintro %$q:ident)))
  else if hasHeadOrContains tgt ``msim_guarantee_tgt || containsConst ``agE.Guarantee tgt then
    match ← getBindContinuation? tgt with
    | some k =>
        let k ← exprToTermSyntax k
        evalITactic (← `(tactic|
          (iapply (isim_guarantee_tgt (k_tgt := $k)); iintro $grt:ident)))
    | none =>
        evalITactic (← `(tactic| (iapply isim_guarantee_tgt; iintro $grt:ident)))
  else if containsConst ``guarantee tgt then
    evalITactic (← `(tactic| (iapply isim_guar_tgt; iintro %$grt:ident)))
  else
    throwError "_istep_t: no target step applies"

macro "istep_t" : tactic =>
  `(tactic|
    (cNormT
     try _istep_t
     try simp only
     cNormT))

macro "isteps_t" : tactic =>
  `(tactic|
    (cNormT
     repeat
       (_istep_t
        try simp only
        cNormT)))

elab "_istep" " as " "(" name:rcasesPat ")" : tactic => do
  let parts ← getIsimGoalParts
  let src := parts.srcProg
  let tgt := parts.tgtProg
  if hasHead src ``itreeS.Ret && hasHead tgt ``itreeS.Ret then
    evalITactic (← `(tactic| iapply isim_ret))
  else if (hasHeadOrContains src ``msim_io_src || containsConst ``coreE.IO src) &&
      (hasHeadOrContains tgt ``msim_io_tgt || containsConst ``coreE.IO tgt) then
    evalITactic (← `(tactic| (iapply isim_io; iintro %$name)))
  else if (hasHeadOrContains src ``msim_gettid_src || containsConst ``callE.GetTid src) &&
      (hasHeadOrContains tgt ``msim_gettid_tgt || containsConst ``callE.GetTid tgt) then
    match ← getBindContinuation? src, ← getBindContinuation? tgt with
    | some k_src, some k_tgt =>
        let k_src ← exprToTermSyntax k_src
        let k_tgt ← exprToTermSyntax k_tgt
        evalITactic (← `(tactic|
          (iapply (isim_gettid (k_src := $k_src) (k_tgt := $k_tgt));
           iintro %$name)))
    | _, _ =>
        evalITactic (← `(tactic| (iapply isim_gettid; iintro %$name)))
  else if (hasHeadOrContains src ``msim_spawn_src || containsConst ``callE.Spawn src) &&
      (hasHeadOrContains tgt ``msim_spawn_tgt || containsConst ``callE.Spawn tgt) then
    match ← getBindContinuation? src, ← getBindContinuation? tgt with
    | some k_src, some k_tgt =>
        let k_src ← exprToTermSyntax k_src
        let k_tgt ← exprToTermSyntax k_tgt
        evalITactic (← `(tactic|
          (iapply (isim_spawn (k_src := $k_src) (k_tgt := $k_tgt));
           iintro %$name)))
    | _, _ =>
        evalITactic (← `(tactic| (iapply isim_spawn; iintro %$name)))
  else
    throwError "_istep: no synchronized step applies"

macro "istep" " as " "(" name:rcasesPat ")" : tactic =>
  `(tactic|
    (cNormS
     cNormT
     _istep as ($name)
     cNormS
     cNormT))

macro "istep" : tactic =>
  `(tactic| istep as (_))

elab "_iforce_s" : tactic => do
  let parts ← getIsimGoalParts
  let src := parts.srcProg
  if hasHeadOrContains src ``msim_choose_src && looksLikeFSpec src then
    match ← getBindContinuation? src with
    | some k =>
        let k ← exprToTermSyntax k
        evalITactic (← `(tactic| iapply (isim_choose_src_fspec (k_src := $k))))
    | none =>
        evalITactic (← `(tactic| iapply isim_choose_src_fspec))
  else if hasHeadOrContains src ``msim_choose_src || containsConst ``coreE.Choose src then
    match ← getBindContinuation? src with
    | some k =>
        let k ← exprToTermSyntax k
        evalITactic (← `(tactic| iapply (isim_choose_src (k_src := $k))))
    | none =>
        evalITactic (← `(tactic| iapply isim_choose_src))
  else if hasHeadOrContains src ``msim_guarantee_src || containsConst ``agE.Guarantee src then
    match ← getBindContinuation? src with
    | some k =>
        let k ← exprToTermSyntax k
        evalITactic (← `(tactic| iapply (isim_guarantee_src (k_src := $k))))
    | none =>
        evalITactic (← `(tactic| iapply isim_guarantee_src))
  else if containsConst ``unwrapN src then
    evalITactic (← `(tactic| (iapply isim_unwrapN_src; iexists _)))
  else if containsConst ``guarantee src then
    evalITactic (← `(tactic| iapply isim_guar_src))
  else
    throwError "_iforce_s: no source force applies"

macro "iforce_s" : tactic =>
  `(tactic|
    (cNormS
     _iforce_s
     _itry_simp
     _itry_iexists
     cNormS))

syntax (name := iforce_s_arg) "iforce_s" colGt term : tactic

macro_rules
  | `(tactic| iforce_s $p:term) =>
      `(tactic|
        (cNormS
         _iforce_s
         _itry_simp
         iexists $p:term
         cNormS))

macro "iforces_s" : tactic =>
  `(tactic|
    (cNormS
     repeat
       (_iforce_s
        _itry_simp
        _itry_iexists
        cNormS)))

elab "_iforce_t" : tactic => do
  let parts ← getIsimGoalParts
  let tgt := parts.tgtProg
  if hasHeadOrContains tgt ``msim_take_tgt && looksLikeFSpec tgt then
    match ← getBindContinuation? tgt with
    | some k =>
        let k ← exprToTermSyntax k
        evalITactic (← `(tactic| iapply (isim_take_tgt_fspec (k_tgt := $k))))
    | none =>
        evalITactic (← `(tactic| iapply isim_take_tgt_fspec))
  else if hasHeadOrContains tgt ``msim_take_tgt || containsConst ``coreE.Take tgt then
    match ← getBindContinuation? tgt with
    | some k =>
        let k ← exprToTermSyntax k
        evalITactic (← `(tactic| iapply (isim_take_tgt (k_tgt := $k))))
    | none =>
        evalITactic (← `(tactic| iapply isim_take_tgt))
  else if hasHeadOrContains tgt ``msim_assume_tgt || containsConst ``agE.Assume tgt then
    match ← getBindContinuation? tgt with
    | some k =>
        let k ← exprToTermSyntax k
        evalITactic (← `(tactic| iapply (isim_assume_tgt (k_tgt := $k))))
    | none =>
        evalITactic (← `(tactic| iapply isim_assume_tgt))
  else if containsConst ``assume tgt then
    evalITactic (← `(tactic| iapply isim_asm_tgt))
  else if containsConst ``unwrapU tgt then
    evalITactic (← `(tactic| (iapply isim_unwrapU_tgt; iexists _)))
  else if hasHeadOrContains tgt ``msim_assume_res_tgt || containsConst ``agE.AssumeRes tgt then
    match ← getBindContinuation? tgt with
    | some k =>
        let k ← exprToTermSyntax k
        evalITactic (← `(tactic| iapply (isim_assume_res_tgt (k_tgt := $k))))
    | none =>
        evalITactic (← `(tactic| iapply isim_assume_res_tgt))
  else if containsConst ``RealUpdate tgt && containsConst ``idx_to_rel tgt then
    evalITactic (← `(tactic| iapply isim_ru_tgt_simple))
  else if containsConst ``RealUpdate tgt then
    evalITactic (← `(tactic| iapply isim_ru_tgt_simple_general))
  else
    throwError "_iforce_t: no target force applies"

macro "iforce_t" : tactic =>
  `(tactic|
    (cNormT
     _iforce_t
     _itry_simp
     _itry_iexists
     cNormT))

syntax (name := iforce_t_arg) "iforce_t" colGt term : tactic

macro_rules
  | `(tactic| iforce_t $p:term) =>
      `(tactic|
        (cNormT
         _iforce_t
         _itry_simp
         iexists $p:term
         cNormT))

macro "iforces_t" : tactic =>
  `(tactic|
    (cNormT
     repeat
       (_iforce_t
        _itry_simp
        _itry_iexists
        cNormT)))

macro "iinline_s" : tactic =>
  `(tactic|
    (_isim_norm
     iapply isim_inline_src
     · try (first | rfl | simp)
     try simp only
     _isim_norm))

syntax (name := iinline_s_arg) "iinline_s" colGt term : tactic

macro_rules
  | `(tactic| iinline_s $p:term) =>
      `(tactic|
        (_isim_norm
         iapply isim_inline_src (f_s := $p)
         · try (first | rfl | simp)
         try simp only
         _isim_norm))

macro "iinline_t" : tactic =>
  `(tactic|
    (_isim_norm
     iapply isim_inline_tgt
     · try (first | rfl | simp)
     try simp only
     _isim_norm))

syntax (name := iinline_t_arg) "iinline_t" colGt term : tactic

macro_rules
  | `(tactic| iinline_t $p:term) =>
      `(tactic|
        (_isim_norm
         iapply isim_inline_tgt (f_t := $p)
         · try (first | rfl | simp)
         try simp only
         _isim_norm))

macro "icall" "[" hs:ident* "]" " as " "("
    vret:rcasesPat ")" ist:ident : tactic =>
  `(tactic|
    ((cNormS; cNormT; iapply isim_call)
     isplitl [$hs*]
     · try iassumption
     try iclear $ist:ident
     iintro %$vret $ist:ident
     cNormS
     cNormT))

macro "ispawn" " as " "(" ntid:rcasesPat ")" : tactic =>
  `(tactic|
    (cNormS
     cNormT
     iapply isim_spawn
     iintro %$ntid
     cNormS
     cNormT))

elab "_iyield" : tactic => do
  let parts ← getIsimGoalParts
  match ← getBindContinuation? parts.srcProg, ← getBindContinuation? parts.tgtProg with
  | some k_src, some k_tgt =>
      let k_src ← exprToTermSyntax k_src
      let k_tgt ← exprToTermSyntax k_tgt
      evalITactic (← `(tactic|
        iapply (isim_yield (k_src := $k_src) (k_tgt := $k_tgt))))
  | _, _ =>
      evalITactic (← `(tactic| iapply isim_yield))

macro "iyield" "[" hs:ident* "]" ist:ident : tactic =>
  `(tactic|
    ((cNormS; cNormT; _iyield)
     isplitl [$hs*]
     · try iassumption
     try iclear $ist:ident
     iintro $ist:ident
     cNormS
     cNormT))

macro "iby_coind " h:ident : tactic =>
  `(tactic| (iapply isim_progress; iapply $h:ident))

macro (priority := high) "ibind" RR:ident "[" hs:ident* "]" " as " "("
    rS:rcasesPat rT:rcasesPat ")" q:ident : tactic =>
  `(tactic|
    (iapply (isim_bind (QQ := $RR:ident))
     isplitl [$hs*]
     · try iassumption
     try iclear $q:ident
     iintro %$rS %$rT $q:ident
     _isim_norm
     _isim_norm))

macro "ibind" RR:term "[" hs:ident* "]" " as " "("
    rS:rcasesPat rT:rcasesPat ")" q:ident : tactic =>
  `(tactic|
    (iapply (isim_bind (QQ := $RR:term))
     isplitl [$hs*]
     · try iassumption
     try iclear $q:ident
     iintro %$rS %$rT $q:ident
     _isim_norm
     _isim_norm))

macro "ibind" RR:term " as " "("
    rS:rcasesPat rT:rcasesPat ")" q:ident : tactic =>
  `(tactic|
    (iapply (isim_bind (QQ := $RR:term))
     isplitl
     · try iassumption
     try iclear $q:ident
     iintro %$rS %$rT $q:ident
     _isim_norm
     _isim_norm))

elab "iIst " ist:ident " with " h:specPat : tactic => withMainContext do
  let (_, irisGoal) ← Iris.ProofMode.startProofMode (← getMainGoal)
  -- Coq: | |- environments.envs_entails _ (isim _ _ ?Ist _ _ _ _ _ _) =>
  let_expr isim _ _ _ _ inv _ _ _ _ _ _ _ _ := ← instantiateMVars irisGoal.goal
    | throwError "iIst: expected an isim goal"
  let assertion ← exprToTermSyntax inv
  evalITactic (← `(tactic| ihave $ist:ident : $assertion $$ $h:specPat))

end

end CRIS
