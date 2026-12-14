module

public meta import Lean

/-! Checked unfolding equations for the legacy U interface. -/

open Lean Meta Elab Command

private meta def legacyU (term : Expr) : MetaM Expr :=
  Meta.transform term (pre := fun term => do
    let term := term.headBeta
    let .const name ls := term.getAppFn | return .continue term
    let args := term.getAppArgs
    let some idx := args.findIdx? (·.isConstOf `ClightPlus.FailureMode.t.U)
      | return .continue term
    let replacement := if name == `ClightPlus.FailureMode.fail then some `CRIS.triggerUB
      else if name == `ClightPlus.FailureMode.unwrap then some `CRIS.unwrapU
      else if name == `ClightPlus.FailureMode.ccall then some `CRIS.ccallU
      else if name == `ClightPlus.FailureMode.cfun then some `CRIS.cfunU
      else if name == `ClightPlus.FailureMode.cget then some `CRIS.cgetU
      else if name == `ClightPlus.FailureMode.guard then some `CRIS.assume
      else match name with
        | .str ns s => if s.endsWith "_mode" then some (.str ns (s.dropEnd 5).toString) else none
        | _ => none
    let some target := replacement | return .continue term
    unless (← getEnv).contains target do return .continue term
    let candidate := mkAppN (mkConst target ls)
      (args.extract 0 idx ++ args.extract (idx + 1) args.size)
    if ← withOptions (smartUnfolding.set · false) (withTransparency .all (isDefEq term candidate)) then return .continue candidate
    else return .continue term)

/-- Reduce only the leading pattern matches. Continuations of CRIS events remain suspended. -/
private meta partial def markLegacyMatches (e : Expr) : MetaM Expr := do
  match e with
  | .letE n t v b nondep =>
      mapLetDecl n t v (nondep := nondep) fun x => markLegacyMatches (b.instantiate1 x)
  | _ =>
      if let some app ← matchMatcherApp? e (alsoCasesOn := true) then
        let alts ← app.alts.mapM fun alt =>
          lambdaTelescope alt fun xs body => do
            mkLambdaFVars xs (← markLegacyMatches body)
        return markSmartUnfoldingMatch { app with alts := alts }.toExpr
      else return e

/-- Keep the legacy function's full arity so simplification does not unfold partial applications. -/
elab "legacy_eta% " value:term : term <= expectedType => do
  let value ← Lean.Elab.Term.elabTerm value expectedType
  etaExpand (← instantiateMVars value)

/-- Specialize the mode interpreter's checked equations to the legacy U wrapper.
The theorem proof is the existing equation proof; all name replacements are definitionally equal. -/
elab "legacy_u_equations " oldId:ident " via " modeId:ident : command => do
  liftTermElabM do
    let oldName ← realizeGlobalConstNoOverloadWithInfo oldId
    let modeName ← realizeGlobalConstNoOverloadWithInfo modeId
    let some unfoldEq ← getUnfoldEqnFor? modeName (nonRec := true)
      | throwError "missing mode unfolding equation"
    let eqs ← try
        pure ((← getEqnsFor? modeName).getD #[unfoldEq])
      catch _ => pure #[unfoldEq]
    for (eqn, suffixOverride) in #[(unfoldEq, "eq_def")] ++
        eqs.mapIdx (fun i eqn => (eqn, s!"eq_{i + 1}")) do
      let info ← getConstInfo eqn
      let levels := info.levelParams.map mkLevelParam
      forallTelescope info.type fun xs body => do
        let some mode ← xs.findM? fun x => return (← inferType x).isConstOf `ClightPlus.FailureMode.t
          | throwError "missing mode parameter"
        let u := mkConst `ClightPlus.FailureMode.t.U
        let args := xs.map fun x => if x == mode then u else x
        let body ← legacyU (body.replaceFVar mode u)
        let xs := xs.filter (· != mode)
        if suffixOverride == "eq_def" then
          let some (_, _, rhs) := body.eq? | throwError "expected an equality"
          let rhs ← markLegacyMatches rhs
          let value ← mkLambdaFVars xs rhs
          addDecl (.defnDecl {
            name := mkSmartUnfoldingNameFor oldName
            levelParams := info.levelParams
            type := ← inferType value
            value := value
            hints := .abbrev
            safety := .safe }) (forceExpose := true)
        let proof := mkAppN (mkConst eqn levels) args
        let (type, value) ← if suffixOverride == "eq_def" &&
            oldName == `ClightPlus.interp_function then do
            -- Function equality also supports `unfold` on a partially applied legacy function.
            let some (_, lhs, rhs) := body.eq? | throwError "expected an equality"
            let firstExplicit := xs.size - 1
            let boundPrefix := xs.extract 0 firstExplicit
            let suffix := xs.extract firstExplicit xs.size
            let lhs ← mkLambdaFVars suffix lhs
            let rhs ← mkLambdaFVars suffix rhs
            let mut proof := proof
            for x in suffix.reverse do
              proof ← mkAppM ``funext #[← mkLambdaFVars #[x] proof]
            pure (← mkForallFVars boundPrefix (← mkEq lhs.eta rhs), ← mkLambdaFVars boundPrefix proof)
          else
            pure (← mkForallFVars xs body, ← mkLambdaFVars xs proof)
        addDecl (.thmDecl {
          name := oldName ++ Name.mkSimple suffixOverride
          levelParams := info.levelParams
          type := type
          value := value }) (forceExpose := true)

/-- Expand a helper before the termination checker inspects recursive callbacks.
This returns the definition's body; the kernel still checks structural recursion. -/
elab "inline_recursion% " value:term : term <= expectedType => do
  let value ← Lean.Elab.Term.elabTerm value expectedType
  let value := (← instantiateMVars value).headBeta
  let some expanded ← withOptions (smartUnfolding.set · false)
      (unfoldDefinition? value (ignoreTransparency := true))
    | throwError "expected an unfoldable helper definition"
  return expanded
