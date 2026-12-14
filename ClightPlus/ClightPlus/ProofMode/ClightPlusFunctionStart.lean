/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.ProgramProof.ClightPlusFunctionEntry
public meta import Lean.Elab.Tactic

@[expose] public section


/- Use exact N/U body lookups, introduce the state and well-formedness hypotheses,
and enter the existing function-body proof mode. -/
open Lean Meta Elab Tactic in
elab "clStartFunction " fn:term " using " hn:term ", " hu:term " as " state:ident : tactic =>
  withMainContext do
    -- Inspect the function's type without committing elaboration metavariables.
    -- Trying both entry theorems can spend seconds reducing a mismatched template.
    let checkpoint ← saveState
    let fnExpr ← Term.elabTerm fn none
    let fnType ← withReducible <| whnf (← inferType fnExpr)
    let isProgram := fnType.isAppOf ``ClightPlus.ProgramTemplate.Function
    let isModule := fnType.isAppOf ``ClightPlus.ModuleTemplate.Function
    checkpoint.restore
    if isProgram then
      evalTactic (← `(tactic| (
        refine ClightPlus.ProgramTemplate.sim_fun_intro _ _ _ _ $fn _ _ $hn $hu ?_
        intro $state _ _
        _cStart_fun_body)))
    else if isModule then
      evalTactic (← `(tactic| (
        refine ClightPlus.ModuleTemplate.sim_fun_intro _ _ _ _ _ $fn _ _ $hn $hu ?_
        intro $state _ _
        _cStart_fun_body)))
    else
      throwErrorAt fn "clStartFunction expects a ProgramTemplate.Function or ModuleTemplate.Function"
