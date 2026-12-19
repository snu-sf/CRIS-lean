/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.GSim.GSim
public import CRIS.ProofMode.HNorm
public import CRIS.ProofMode.HNormInstances
public meta import Lean.Elab.Tactic

@[expose] public section

/-! # Global simulation normalization

Rocq mapping for `theories/simulations/gsim/GSimTactics.v`

* `greplace_s` / `greplace_t` → inspect the final two arguments of
  `Paco.gpaco7`. Lean carries seven more implicit type parameters.
* `pattern itr` → `kabstract` all occurrences and form a lambda.
* `refine (eq_ind_r f _ _); cycle 1` → lift the replacement equality
  with `congrArg` and `MVarId.replaceTargetEq`, placing the equality first.
* `gcNormS` / `gcNormT` → `greplace_s` / `greplace_t` followed by
  `hnorm_itr` on that equality.
-/

namespace CRIS

open Lean Meta Elab Tactic Paco

public meta section

inductive GNormSide where
  | source
  | target

def gNormReplace (side : GNormSide) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let itr ← match side, target.getAppFn.constName?, target.getAppNumArgs with
    -- Coq: | |- gpaco7 _ _ _ _ _ _ _ _ _ ?itr _ => pattern itr
    | .source, some ``gpaco7, 18 => pure target.appFn!.appArg!
    -- Coq: | |- gpaco7 _ _ _ _ _ _ _ _ _ _ ?itr => pattern itr
    | .target, some ``gpaco7, 18 => pure target.appArg!
    -- Coq: no gpaco7 branch matches.
    | _, _, _ => throwError "greplace: expected a gpaco7 goal"
  let ty ← inferType itr
  -- Coq: | |- ?f ?a => refine (eq_ind_r f _ _); cycle 1
  -- The pattern operation constructs this application directly, with a = itr.
  let body ← kabstract target itr
  let f := mkLambda `itr .default ty body
  let newItr ← mkFreshExprMVar ty
  let eq ← mkFreshExprSyntheticOpaqueMVar (← mkEq itr newItr) (← goal.getTag)
  let next ← goal.replaceTargetEq (body.instantiate1 newItr) (← mkCongrArg f eq)
  replaceMainGoal [eq.mvarId!, next]

elab "greplace_s" : tactic => gNormReplace .source
elab "greplace_t" : tactic => gNormReplace .target

macro "gcNormS" : tactic =>
  `(tactic| (greplace_s; · hnorm_itr))

macro "gcNormT" : tactic =>
  `(tactic| (greplace_t; · hnorm_itr))

end

end CRIS
