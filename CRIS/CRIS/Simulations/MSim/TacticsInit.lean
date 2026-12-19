/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.FnsemLookup
public import CRIS.Simulations.MSim.Tactics
public import CRIS.Simulations.MSim.ISimFacts
public import CRIS.Modules.SModTr
public meta import Lean.Elab.Tactic
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # MSim initialization tactics

Lean port of `theories/simulations/msim/TacticsInit.v` at CRIS HEAD.

The startup tactics retain the original Lean implementation's explicit tactic
state management and recursive function-map lookup.  The only architectural
adaptation is that the current Rocq definitions of `ISim.t`, `ISim.init_ist`,
`ISim.sim_funs`, and `ISim.sim_fun` are Iris propositions, so the generated
proof terms enter and leave Iris proof mode at those boundaries.

Rocq to Lean mapping
* `lazymatch goal` → `cStartEntailsRhs?`, `cStartParseModAdd?` and `cStartParseFunArgs?`.
* `first [ ... | ... ]` at the module boundary → save and restore the tactic state.
* `iApply ISim_reflR` → `iapply (ISim_reflR (Ist := ...))`.
* `iIntros (STATE); iExists (Ist STATE)` → `iintro %STATE; iexists (ist STATE)`.
* `mod_tac` and domain simplification → `_cStart_mod_nodup`, `_cStart_mod_dom`.
* `open_constr:(_ : stateGS _ → iProp _)` → one unification variable for
  the family, with its universe inferred from the goal's GRA.
* `iStartProof` → `Iris.ProofMode.startProofMode`, followed by the ordered
  `ISim.sim_fun` and wand checks in `cStartEnterFunSim`.
* `first [iIntros "#?" | iIntros "?"]` → `first | iintro #Hpre | iintro Hpre`.
* `Hbase`, `lookup_weaken` and injection of `Hfs` → the two module lookups
  and `ISim.fnsem_ext_weaken` in `cStart_sim_fun_intro_ctx`. Passing
  `hyps.tm` to this lemma preserves the Iris environment for the body.
* `iApply wsim_isim` → `iapply wsim_isim` in `_cStart_fun_body`.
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

public meta def evalInitTac (stx : TSyntax `tactic) : TacticM Unit :=
  evalTactic stx

public meta def runInitOnGoal (goal : MVarId) (stx : TSyntax `tactic) :
    TacticM (List MVarId) := do
  setGoals [goal]
  evalInitTac stx
  getUnsolvedGoals

public meta def cStartMakeOpaqueGoal (goal : MVarId) : TacticM MVarId := do
  goal.withContext do
    let target ← goal.getType
    let proof ← mkFreshExprSyntheticOpaqueMVar target (← goal.getTag)
    goal.assign proof
    return proof.mvarId!

public meta def runInitOnGoalOpaque (goal : MVarId) (stx : TSyntax `tactic) :
    TacticM (List MVarId) := do
  let opaqueGoal ← cStartMakeOpaqueGoal goal
  runInitOnGoal opaqueGoal stx

public meta def cStartEntailsRhs? (target : Expr) : Option Expr :=
  let target := target.consumeMData
  if target.getAppFn.constName? == some ``Iris.BI.BIBase.EmpValid ||
      target.getAppFn.constName? == some ``Iris.BI.BIBase.Entails then
    target.getAppArgs.back?
  else
    some target

/-! ## Small pure-side-condition fragments used by `cStartModSim` -/

/-- Lookup through the key-aware map used by `SMod.to_mod`.

This Lean-side bridge was part of the initialization tactic support and is
also used by the explicit startup proofs in examples. -/
theorem cStart_lookup_extTreeMap_map
    {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {V : Type v} {W : Type w} (f : K → V → W)
    (m : Std.ExtTreeMap K V compare) (k : K) :
    PartialMap.get? (M := fun X => Std.ExtTreeMap K X compare)
        (Std.ExtTreeMap.map f m) k =
      (PartialMap.get? (M := fun X => Std.ExtTreeMap K X compare) m k).map (f k) := by
  change (Std.ExtTreeMap.map f m)[k]? = (m[k]?).map (f k)
  rw [Std.ExtTreeMap.getElem?_map]

theorem cStart_map_Forall_extTreeMap_map
    {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {V : Type v} {W : Type w} (P : K → W → Prop) (f : K → V → W)
    (m : Std.ExtTreeMap K V compare) :
    FinMap.map_Forall (M := fun X => Std.ExtTreeMap K X compare)
        P (Std.ExtTreeMap.map f m) ↔
      FinMap.map_Forall (M := fun X => Std.ExtTreeMap K X compare)
        (fun k v => P k (f k v)) m := by
  constructor
  · intro H k v Hlookup
    apply H k (f k v)
    change (Std.ExtTreeMap.map f m)[k]? = some (f k v)
    rw [Std.ExtTreeMap.getElem?_map]
    change m[k]? = some v at Hlookup
    rw [Hlookup]
    rfl
  · intro H k w Hlookup
    change (Std.ExtTreeMap.map f m)[k]? = some w at Hlookup
    rw [Std.ExtTreeMap.getElem?_map] at Hlookup
    cases Hm : m[k]? with
    | none => simp [Hm] at Hlookup
    | some v =>
        simp [Hm] at Hlookup
        subst w
        apply H k v
        exact Hm

theorem cStart_dom_extTreeMap_map
    {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {V : Type v} {W : Type w} (f : K → V → W)
    (m : Std.ExtTreeMap K V compare) :
    FinMapDom.dom (M := fun X => Std.ExtTreeMap K X compare)
        (Std.ExtTreeMap.map f m) =
      FinMapDom.dom (M := fun X => Std.ExtTreeMap K X compare) m := by
  funext k
  apply propext
  change (Std.ExtTreeMap.map f m)[k]?.isSome ↔ m[k]?.isSome
  rw [Std.ExtTreeMap.getElem?_map]
  cases m[k]? <;> simp

theorem cStart_dom_to_mod.{g}
    {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} [α : GAT.t.{g+1}]
    [β : GATIntp.t (iProp «Σ») α] [subHG Γ «Σ»] [invGS Γ «Σ» α]
    [concGS «Σ»] (sp : specmap.{g} «Σ») (ms : SMod.t.{g} «Σ») :
    FinMapDom.dom (Mod.fnsems (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp ms)) =
      FinMapDom.dom (SMod.fnsems ms) := by
  change FinMapDom.dom (M := fun X => Std.ExtTreeMap fname X compare)
      (Std.ExtTreeMap.map
        (fun _ => Option.map (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp))
        (SMod.fnsems ms)) =
      FinMapDom.dom (M := fun X => Std.ExtTreeMap fname X compare)
        (SMod.fnsems ms)
  exact cStart_dom_extTreeMap_map _ _

theorem cStart_sandbox_lookup_fnsems_l_2.{g} {«Σ» : GRA.{g+1}}
    (m1 m2 : Mod.t.{g} «Σ») (k : fname) :
    Mod.wf (m1 ★ m2) →
    k ∈ FinMapDom.dom (Mod.fnsems m1) →
    PartialMap.get? (sandbox_fnsemmap.{g} (Mod.fnsems (m1 ★ m2))) k =
      PartialMap.get? (sandbox_fnsemmap.{g} (Mod.fnsems m1)) k := by
  intro hwf hk
  rw [sandbox_fnsemmap_lookup, sandbox_fnsemmap_lookup]
  rw [lookup_fnsems_l_2 m1 m2 k hwf hk]

theorem cStart_sandbox_lookup_fnsems_r_2.{g} {«Σ» : GRA.{g+1}}
    (m1 m2 : Mod.t.{g} «Σ») (k : fname) :
    Mod.wf (m1 ★ m2) →
    k ∈ FinMapDom.dom (Mod.fnsems m2) →
    PartialMap.get? (sandbox_fnsemmap.{g} (Mod.fnsems (m1 ★ m2))) k =
      PartialMap.get? (sandbox_fnsemmap.{g} (Mod.fnsems m2)) k := by
  intro hwf hk
  rw [sandbox_fnsemmap_lookup, sandbox_fnsemmap_lookup]
  rw [lookup_fnsems_r_2 m1 m2 k hwf hk]

theorem cStart_sandbox_lookup_dom_of_some.{g} {«Σ» : GRA.{g+1}}
    {m : Mod.t.{g} «Σ»} {k : fname} {f : fbody.{g} «Σ»}
    (Hlookup : PartialMap.get? (sandbox_fnsemmap.{g} (Mod.fnsems m)) k =
      some f) :
    k ∈ FinMapDom.dom (Mod.fnsems m) := by
  change (PartialMap.get? (Mod.fnsems m) k).isSome = true
  rw [sandbox_fnsemmap_lookup] at Hlookup
  cases hlookup : PartialMap.get? (Mod.fnsems m) k with
  | none => simp [hlookup] at Hlookup
  | some opt =>
      cases opt with
      | none => simp [hlookup] at Hlookup
      | some _ => simp

syntax "_cStart_simpl_dom" : tactic
syntax "_cStart_simpl_dom" " in " ident : tactic

macro_rules
  | `(tactic| _cStart_simpl_dom) =>
      `(tactic|
        (repeat rw [Mod.dom_fnsems_add]
         try set_unfold
         try dsimp only))
  | `(tactic| _cStart_simpl_dom in $h:ident) =>
      `(tactic|
        (repeat rw [Mod.dom_fnsems_add] at $h:ident
         try set_unfold in $h:ident
         try dsimp only at $h:ident))

macro "_cStart_try_mod_tac" : tactic =>
  `(tactic|
    (try assumption
     try rfl
     try simp only [Mod.fnsems, Mod.scopes]
     try solve_by_elim))

syntax "_cStart_domain_hyp " ident : tactic
syntax "_cStart_mod_nodup" : tactic
syntax "_cStart_mod_dom" : tactic
syntax "_cStart_simpl_map_hyp " ident ident : tactic

macro_rules
  | `(tactic| _cStart_domain_hyp $h:ident) =>
      `(tactic|
        (_cStart_simpl_dom in $h:ident
         repeat (first | rcases $h:ident with $h:ident | $h:ident)
         try subst_vars
         try contradiction
         try simp_all only [Iris.Std.lookup_empty, Option.isSome,
           Bool.false_eq_true]))

/-! ## Starting a module simulation -/

public meta partial def cStartExposeReducibleHeadUntil
    (stop : List Name) (e : Expr) (fuel : Nat := 8) : MetaM Expr := do
  let e ← instantiateMVars e
  let e := e.consumeMData
  if stop.any fun n => e.getAppFn.constName? == some n then
    return e
  match fuel with
  | 0 => return e
  | fuel + 1 =>
      match ← withTransparency .reducible <| unfoldDefinition? e with
      | some e' => cStartExposeReducibleHeadUntil stop e' fuel
      | none => return e

public meta def cStartParseModAdd? (e : Expr) : TacticM (Option (Expr × Expr)) := do
  let e ← cStartExposeReducibleHeadUntil [``Mod.add] e
  let e := e.consumeMData
  unless e.getAppFn.constName? == some ``Mod.add do
    return none
  let args := e.getAppArgs
  unless 3 ≤ args.size do
    return none
  return some (args[args.size - 2]!, args[args.size - 1]!)

public meta def cStartGuardReflRShape : TacticM Unit := do
  let target ← instantiateMVars (← getMainTarget)
  let some target := cStartEntailsRhs? target |
    throwError "cStartModSim: goal has no Iris entailment target"
  let target ← cStartExposeReducibleHeadUntil [``ISim.t] target
  let target := target.consumeMData
  unless target.getAppFn.constName? == some ``ISim.t do
    throwError "cStartModSim: goal is not an `ISim.t` entailment"
  let args := target.getAppArgs
  unless 3 ≤ args.size do
    throwError "cStartModSim: unexpected `ISim.t` argument shape"
  let msSrc := args[args.size - 2]!
  let msTgt := args[args.size - 1]!
  let some (_, srcRight) ← cStartParseModAdd? msSrc |
    throwError "cStartModSim: source module has no common right component"
  let some (_, tgtRight) ← cStartParseModAdd? msTgt |
    throwError "cStartModSim: target module has no common right component"
  unless ← isDefEq srcRight tgtRight do
    throwError "cStartModSim: source and target modules have different right components"

/--
Lean counterpart of Rocq's `cStartModSim`.

The first branch factors a common right-hand module with `ISim_reflR`. The
second branch unfolds `ISim.t` and is the general fallback. As in Rocq, the
tactic intentionally leaves the initial-state and per-function simulation
obligations to the caller.
-/
macro "_cStart_init_ist" : tactic =>
  `(tactic|
    (iunfold ISim.init_ist
     iintro %Hwf
     isplitl [] <;>
       first
       | (ipure_intro
          first
          | rfl
          | assumption
          | exact List.Subperm.refl _
          | exact List.nil_subperm
          | skip)
       | iintro SRC TGT))

macro "_cStart_sim_funs" : tactic =>
  `(tactic|
    (iunfold ISim.sim_funs
     iintro %Hwf
     isplitl []
     · ipure_intro
       constructor
       · first | assumption | solve_by_elim | _cStart_mod_nodup
       · first | assumption | _cStart_mod_dom
     · iintro %fn %Hfn
       _cStart_simpl_map_hyp fn Hfn
       try _cStart_domain_hyp Hfn))

public meta def cStartProcessSimFunsGoal (goal : MVarId) : TacticM (List MVarId) := do
  let splitGoals ← runInitOnGoalOpaque goal
    (← `(tactic|
      (iunfold ISim.sim_funs
       iintro %Hwf
       isplitl [])))
  match splitGoals with
  | gPure :: gFun :: more =>
      let pureGoals ← runInitOnGoalOpaque gPure (← `(tactic| (ipure_intro; constructor)))
      match pureGoals with
      | gNodup :: gDom :: pureMore =>
          -- Keep the two pure obligations separate, exactly as the original
          -- Lean implementation did.  In particular, do not run the set
          -- solver on the `map_Forall` goal.
          let rNodup ← runInitOnGoalOpaque gNodup
            (← `(tactic|
              (first | assumption | solve_by_elim | _cStart_mod_nodup)))
          let rDom ← runInitOnGoalOpaque gDom
            (← `(tactic| (first | assumption | _cStart_mod_dom)))
          let rFun ← runInitOnGoalOpaque gFun
            (← `(tactic|
              (iintro %fn %Hfn
               _cStart_simpl_map_hyp fn Hfn
               try _cStart_domain_hyp Hfn)))
          return rNodup ++ rDom ++ pureMore ++ rFun ++ more
      | _ =>
          throwError "cStartModSim: `ISim.sim_funs` produced an unexpected pure subgoal shape"
  | _ =>
      throwError "cStartModSim: `ISim.sim_funs` produced an unexpected subgoal shape"

public meta def cStartModSimReflRBranch (ist : Term) : TacticM Unit := do
  -- The pre-sync tactic checked this shape before elaborating `ISim_reflR`.
  -- Without the guard, unification searches for a nonexistent shared right
  -- module on ordinary (non-linked) simulations and can exhaust the heartbeat
  -- budget before the direct branch is tried.
  -- Coq: | |- ?P ⊢ ISim.t ?ctx (?ms_src ★ ?md) (?ms_tgt ★ ?md) =>
  cStartGuardReflRShape
  match ← getUnsolvedGoals with
  | [] => throwError "cStartModSim: no goals"
  | mainGoal :: rest =>
      -- Rocq: iApply (ISim_reflR _ _ _ _ Ist); iIntros (STATE).
      let target ← instantiateMVars (← mainGoal.getType)
      let generated ←
        if target.consumeMData.isAppOf ``Iris.BI.BIBase.Entails then
          -- Rocq: iIntros "INIT"; iApply (ISim_reflR ... with "[INIT] []").
          runInitOnGoalOpaque mainGoal
            (← `(tactic| (iintro INIT; iapply (ISim_reflR (Ist := $ist)) $$ [INIT])))
        else
          runInitOnGoalOpaque mainGoal (← `(tactic| iapply (ISim_reflR (Ist := $ist))))
      match generated with
      | gInit :: gSim :: more =>
          -- With an inferred Ist, iapply also returns the family metavariable.
          -- Only the two Iris premises are quantified over STATE.
          let rInit ← runInitOnGoalOpaque gInit
            (← `(tactic| (iintro %STATE; _cStart_init_ist)))
          let gSim :: extra ← runInitOnGoalOpaque gSim (← `(tactic| iintro %STATE)) |
            throwError "cStartModSim: missing function simulation"
          let rSim ← cStartProcessSimFunsGoal gSim
          setGoals (rInit ++ rSim ++ extra ++ more ++ rest)
      | _ =>
          throwError "cStartModSim: `ISim_reflR` produced an unexpected subgoal shape"

public meta def cStartModSimDirectBranch (ist : Term) : TacticM Unit := do
  match ← getUnsolvedGoals with
  | [] => throwError "cStartModSim: no goals"
  | mainGoal :: rest =>
      -- Coq: | |- ?P ⊢ ISim.t ?ctx ?ms_src ?ms_tgt =>
      let hasAntecedent ← mainGoal.withContext do
        let target ← instantiateMVars (← mainGoal.getType)
        return target.consumeMData.getAppFn.constName? == some ``Iris.BI.BIBase.Entails
      let generated ←
        if hasAntecedent then
          -- Rocq's fallback recognizes `P ⊢ ISim.t ...`, introduces `P`, and
          -- assigns it only to the initial-state branch.
          runInitOnGoalOpaque mainGoal
            (← `(tactic|
              (iintro INIT
               iunfold ISim.t
               iintro %STATE
               iexists ($ist STATE)
               isplitl [INIT])))
        else
          runInitOnGoalOpaque mainGoal
            (← `(tactic|
              (iunfold ISim.t
               iintro %STATE
               iexists ($ist STATE)
               isplitl [])))
      match generated with
      | gInit :: gSim :: more =>
          let rInit ← runInitOnGoalOpaque gInit (← `(tactic| _cStart_init_ist))
          let rSim ← cStartProcessSimFunsGoal gSim
          setGoals (rInit ++ rSim ++ more ++ rest)
      | _ =>
          throwError "cStartModSim: `ISim.t` produced an unexpected subgoal shape"

/-- Rocq's `cStartModSim_with` tries the common-right rule before the
direct existential witness. In both branches the caller supplies a family
of invariants. `cStartModSim_infer` leaves the family to unification. -/
elab "cStartModSim" ist:(colGt term)? : tactic => do
  let ist ← match ist with
    | some ist => pure ist
    | none => withMainContext do
        let some target := cStartEntailsRhs? (← instantiateMVars (← getMainTarget)) |
          throwError "cStartModSim: goal has no Iris entailment target"
        let target ← cStartExposeReducibleHeadUntil [``ISim.t] target
        let_expr ISim.t _ sigma _ _ _ _ _ _ _ := target |
          throwError "cStartModSim: expected an ISim.t goal"
        let family ← mkArrow (← mkAppM ``stateGS #[sigma]) (← mkAppM ``iProp #[sigma])
        -- Iris registers every metavariable in an existential witness as a
        -- separate proof-mode goal. Keep the open family behind a local
        -- definition while the two branches are split and introduced.
        let value ← mkFreshExprMVar family
        let named ← (← getMainGoal).define (← mkFreshUserName `Ist) family value
        let (id, body) ← named.intro1P
        replaceMainGoal [body]
        body.withContext <| Term.exprToSyntax (mkFVar id)
  let saved ← saveState
  try
    cStartModSimReflRBranch ist
  catch _ =>
    saved.restore
    cStartModSimDirectBranch ist

/-! ## Starting a function simulation -/

/-- The proof-mode version carries the spatial and persistent context through
the body premise while proving the two lookups outside the proof mode. -/
theorem cStart_sim_fun_intro_ctx.{g}
    {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} [α : GAT.t.{g+1}]
    [β : GATIntp.t (iProp «Σ») α] [subHG Γ «Σ»] [invGS Γ «Σ» α]
    [STATE : stateGS «Σ»] {ctx : contextuality}
    {ms_src ms_tgt : Mod.t.{g} «Σ»}
    {Ist : iProp «Σ»} {fno : fname}
    {fs ft : fbody.{g} «Σ»} {Δ : iProp «Σ»}
    (Hsrc : ∀ (WFS : Mod.wf ms_src) (WFT : Mod.wf ms_tgt),
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems ms_src)) fno = some fs)
    (Htgt : ∀ (WFS : Mod.wf ms_src) (WFT : Mod.wf ms_tgt),
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems ms_tgt)) fno = some ft)
    (Hsim : ∀ (WFS : Mod.wf ms_src) (WFT : Mod.wf ms_tgt),
      ∀ fl_src, ISim.fnsem_ext ctx (sandbox_fnsemmap (Mod.fnsems ms_src)) fl_src →
      ∀ fl_tgt, ISim.fnsem_ext ctx (sandbox_fnsemmap (Mod.fnsems ms_tgt)) fl_tgt →
      Iris.ProofMode.Entails' Δ (isim_fsem (Γ := Γ) (α := α) (β := β)
        fl_src fl_tgt Ist fs ft)) :
    Δ ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      ctx ms_src ms_tgt Ist fno := by
  iintro HΔ
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs' %Hfs
  have Hsrc' := ISim.fnsem_ext_weaken EXTS (Hsrc WFS WFT)
  rw [Hsrc'] at Hfs
  simp only [Option.some.injEq] at Hfs
  subst fs'
  iexists ft
  isplitl []
  · ipure_intro
    exact ISim.fnsem_ext_weaken EXTT (Htgt WFS WFT)
  · have h := Hsim WFS WFT fl_src EXTS fl_tgt EXTT
    unfold Iris.ProofMode.Entails' at h
    iapply h
    iassumption

theorem cStart_sim_fun_intro.{g}
    {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} [α : GAT.t.{g+1}]
    [β : GATIntp.t (iProp «Σ») α] [subHG Γ «Σ»] [invGS Γ «Σ» α]
    [STATE : stateGS «Σ»] {ctx : contextuality}
    {ms_src ms_tgt : Mod.t.{g} «Σ»}
    {Ist : iProp «Σ»} {fno : fname}
    {fs ft : fbody.{g} «Σ»}
    (Hsrc : ∀ (WFS : Mod.wf ms_src) (WFT : Mod.wf ms_tgt),
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems ms_src)) fno = some fs)
    (Htgt : ∀ (WFS : Mod.wf ms_src) (WFT : Mod.wf ms_tgt),
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems ms_tgt)) fno = some ft)
    (Hsim : ∀ (WFS : Mod.wf ms_src) (WFT : Mod.wf ms_tgt),
      ∀ fl_src, ISim.fnsem_ext ctx (sandbox_fnsemmap (Mod.fnsems ms_src)) fl_src →
      ∀ fl_tgt, ISim.fnsem_ext ctx (sandbox_fnsemmap (Mod.fnsems ms_tgt)) fl_tgt →
      ⊢@{iProp «Σ»} isim_fsem (Γ := Γ) (α := α) (β := β)
        fl_src fl_tgt Ist fs ft) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      ctx ms_src ms_tgt Ist fno := by
  exact cStart_sim_fun_intro_ctx (ctx := ctx) (Ist := Ist) (Δ := emp) Hsrc Htgt Hsim

public meta partial def cStartContainsConstDeep (name : Name) (e : Expr) : Bool :=
  let e := e.consumeMData
  hasHead e name ||
    match e with
    | .app f a => cStartContainsConstDeep name f || cStartContainsConstDeep name a
    | .proj _ _ b => cStartContainsConstDeep name b
    | .mdata _ b => cStartContainsConstDeep name b
    | _ => false

public meta def cStartMapLikeType (ty : Expr) : MetaM Bool := do
  let ty ← instantiateMVars ty
  let tyWhnf ← whnf ty
  let has name :=
    cStartContainsConstDeep name ty || cStartContainsConstDeep name tyWhnf
  return has ``Mod.t || has ``SMod.t || has ``fnsemmap || has ``fnsemMap ||
    has ``specmap

public meta def cStartShouldUnfoldMapLike (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if e.isMVar || e.isFVar || e.isBVar || e.isSort then
    return false
  let some _ := e.getAppFn.constName? | return false
  cStartMapLikeType (← inferType e)

public meta partial def cStartUnfoldMapLike? (e : Expr) : MetaM (Option Expr) :=
    withIncRecDepth do
  let e := e.consumeMData
  -- Value-map applications are a normalization boundary.  Their lookup,
  -- `map_Forall`, and domain behavior is exposed only through the dedicated
  -- bridge lemmas above; unfolding the tree implementation is both expensive
  -- and stronger than Rocq's module-start automation.
  if e.getAppFn.constName? == some ``Std.ExtTreeMap.map then
    return none
  if ← cStartShouldUnfoldMapLike e then
    match ← unfoldDefinition? e with
    | some e' => return some e'
    | none => return none
  match e with
  | .app f a =>
      match ← cStartUnfoldMapLike? f with
      | some f' => return some (mkApp f' a)
      | none =>
          match ← cStartUnfoldMapLike? a with
          | some a' => return some (mkApp f a')
          | none => return none
  | .proj s i b =>
      match ← cStartUnfoldMapLike? b with
      | some b' => return some (.proj s i b')
      | none => return none
  | .lam n ty b bi =>
      match ← cStartUnfoldMapLike? ty with
      | some ty' => return some (.lam n ty' b bi)
      | none =>
          match ← cStartUnfoldMapLike? b with
          | some b' => return some (.lam n ty b' bi)
          | none => return none
  | .forallE n ty b bi =>
      match ← cStartUnfoldMapLike? ty with
      | some ty' => return some (.forallE n ty' b bi)
      | none =>
          match ← cStartUnfoldMapLike? b with
          | some b' => return some (.forallE n ty b' bi)
          | none => return none
  | .letE n ty v b nondep =>
      match ← cStartUnfoldMapLike? ty with
      | some ty' => return some (.letE n ty' v b nondep)
      | none =>
          match ← cStartUnfoldMapLike? v with
          | some v' => return some (.letE n ty v' b nondep)
          | none =>
              match ← cStartUnfoldMapLike? b with
              | some b' => return some (.letE n ty v b' nondep)
              | none => return none
  | .mdata md b =>
      match ← cStartUnfoldMapLike? b with
      | some b' => return some (.mdata md b')
      | none => return none
  | _ => return none

public meta def cStartChangeTarget (target : Expr) : TacticM Unit := do
  let goal ← getMainGoal
  let goal' ← goal.change target
  replaceMainGoal [goal']

public meta def cStartMapSimpOnce : TacticM Unit := do
  evalInitTac (← `(tactic|
    (try unfold sandbox_fnsemmap
     try rw [_root_.CRIS.cStart_dom_to_mod]
     try unfold SMod.to_mod
     try unfold Mod.fnsems
     try unfold SMod.fnsems
     try dsimp only
     try rw [Iris.Std.LawfulPartialMap.ofList_cons]
     try rw [Mod.fnsems_add]
     try dsimp only [Mod.fnsems]
     try rw [sandbox_fnsemmap_lookup]
     try rw [lookup_union_with_uwnd]
     try simp only [Iris.Std.dom_singleton]
     try rw [_root_.CRIS.cStart_map_Forall_extTreeMap_map]
     try rw [Iris.Std.map_Forall_singleton]
     try exact Iris.Std.map_Forall_empty _
     try repeat rw [_root_.CRIS.cStart_lookup_extTreeMap_map]
     try rw [Iris.Std.lookup_empty]
     try rw [Iris.Std.lookup_singleton]
     try rw [Iris.Std.lookup_insert_ne (by decide)]
     try rw [Iris.Std.lookup_insert]
     try dsimp only [Option.map]
     try dsimp only
     try rfl)))

public meta partial def cStartSimplMapLoop : Nat → TacticM Unit
  | 0 => return ()
  | fuel + 1 => do
      cStartMapSimpOnce
      if (← getUnsolvedGoals).isEmpty then
        return ()
      let target ← instantiateMVars (← getMainTarget)
      match ← cStartUnfoldMapLike? target with
      | some target' =>
          cStartChangeTarget target'
          cStartSimplMapLoop fuel
      | none => return ()

public meta def cStartMapHypSimpOnce (h : TSyntax `ident) : TacticM Unit := do
  evalInitTac (← `(tactic|
    (try rw [_root_.CRIS.cStart_dom_to_mod] at $h:ident
     try unfold SMod.to_mod at $h:ident
     try unfold Mod.fnsems at $h:ident
     try unfold SMod.fnsems at $h:ident
     try dsimp only at $h:ident
     try repeat rw [Mod.dom_fnsems_add] at $h:ident
     try simp only [Iris.Std.dom_singleton] at $h:ident
     try repeat rw [_root_.CRIS.cStart_lookup_extTreeMap_map] at $h:ident
     try rw [Iris.Std.lookup_empty] at $h:ident
     try rw [Iris.Std.lookup_singleton] at $h:ident
     try dsimp only [Option.map, Option.isSome] at $h:ident)))

public meta partial def cStartSimplMapHypLoop
    (h : TSyntax `ident) : Nat → TacticM Unit
  | 0 => return ()
  | fuel + 1 => do
      cStartMapHypSimpOnce h
      withMainContext do
        let fvarId ← getFVarId h
        let type ← instantiateMVars (← fvarId.getType)
        match ← cStartUnfoldMapLike? type with
        | some type' =>
            let goal ← getMainGoal
            let goal' ← goal.replaceLocalDeclDefEq fvarId type'
            replaceMainGoal [goal']
            cStartSimplMapHypLoop h fuel
        | none => return ()

elab "_cStart_simpl_map" : tactic =>
  cStartSimplMapLoop 32

elab_rules : tactic
  | `(tactic| _cStart_mod_nodup) => cStartSimplMapLoop 32

elab_rules : tactic
  | `(tactic| _cStart_mod_dom) => do
      -- Rocq's domain automation is wrapped in `try`: if normalization and
      -- the set solver cannot close the obligation, the caller receives the
      -- original domain goal.  Preserve that transactional behavior here so
      -- abstract maps (for example `filter bl m`) are not left half-unfolded.
      let saved ← saveState
      try
        cStartSimplMapLoop 32
        evalInitTac (← `(tactic| try (intro fn Hfn; exact Hfn)))
        unless (← getUnsolvedGoals).isEmpty do
          saved.restore
      catch _ =>
        saved.restore

elab_rules : tactic
  | `(tactic| _cStart_simpl_map_hyp $fn:ident $h:ident) => do
      let saved ← saveState
      let fnUserName ← withMainContext do
        let fnFVarId ← getFVarId fn
        return (← fnFVarId.getDecl).userName
      try
        cStartSimplMapHypLoop h 32
        evalInitTac (← `(tactic| try subst_vars))
        let fnStillPresent ← match ← getUnsolvedGoals with
          | [] => pure false
          | goal :: _ => goal.withContext do
              let lctx ← getLCtx
              for decl in lctx do
                if decl.userName == fnUserName then
                  return true
              return false
        if fnStillPresent then
          saved.restore
      catch _ =>
        saved.restore

public meta def cStartMapSimpFocusedOnce : TacticM Unit := do
  evalInitTac (← `(tactic|
    (try simp only [
        Mod.fnsems_add,
        sandbox_fnsemmap_lookup,
        _root_.CRIS.cStart_lookup_extTreeMap_map,
        Iris.Std.LawfulPartialMap.ofList_cons,
        lookup_union_with_uwnd,
        Iris.Std.lookup_empty,
        Iris.Std.lookup_singleton,
        Iris.Std.lookup_insert,
        Iris.Std.lookup_insert_ne,
        Option.map]
     try rfl)))

public meta partial def cStartSimplMapFocusedLoop : Nat → TacticM Unit
  | 0 => return ()
  | fuel + 1 => do
      cStartMapSimpFocusedOnce
      if (← getUnsolvedGoals).isEmpty then
        return ()
      let target ← instantiateMVars (← getMainTarget)
      match ← cStartUnfoldMapLike? target with
      | some target' =>
          cStartChangeTarget target'
          cStartSimplMapFocusedLoop fuel
      | none => return ()

elab "_cStart_simpl_map_focused" : tactic =>
  cStartSimplMapFocusedLoop 16

macro "_cStart_fun_body" : tactic =>
  `(tactic|
    (iunfold isim_fsem
     imodintro
     iintro %arg IST
     iapply wsim_isim
     try unfold SB.sandbox_body
     try dsimp only [Prod.fst, Prod.snd]
     try unfold SMod.fnsem_to_mod
     try dsimp only [Prod.fst, Prod.snd]
     try unfold SModTr.trans_fnsem
     try unfold SModTr.HoareFun
     try unfold fsp_some
     try dsimp only
     try unfold SModTr.takeFSpec
     try unfold SModTr.takeAny
     try unfold SModTr.chooseAny
     try unfold SModTr.triggerAssume
     try unfold SModTr.triggerGuarantee
     try unfold cfunU
     try unfold cfunN
     try dsimp only
     cNormS
     cNormT))

/-- Start the proof and dispatch on the proof-mode conclusion, before doing
any lookup. The only backtracking is Rocq's explicit choice of introduction
pattern inside the wand branch. -/
public meta def cStartEnterFunSim : TacticM Unit := do
  let (goal, irisGoal) ← Iris.ProofMode.startProofMode (← getMainGoal)
  replaceMainGoal [goal]
  let target := (← instantiateMVars irisGoal.goal).consumeMData
  match target.getAppFn.constName? with
  -- Coq: | |- environments.envs_entails _ (ISim.sim_fun _ _ _ _ _) => idtac
  | some ``ISim.sim_fun => pure ()
  -- Coq: | |- environments.envs_entails _ (_ -∗ ISim.sim_fun _ _ _ _ _) =>
  | some ``Iris.BI.BIBase.wand =>
      unless target.appArg!.consumeMData.isAppOf ``ISim.sim_fun do
        throwError "cStartFunSim: the wand must conclude ISim.sim_fun"
      evalInitTac (← `(tactic| first | iintro #Hpre | iintro Hpre))
  -- Coq: no matching branch of the first lazymatch.
  | _ => throwError "cStartFunSim: expected ISim.sim_fun or a wand to it"

structure CStartFunArgs where
  levels : List Level
  Γ : Expr
  «Σ» : Expr
  α : Expr
  β : Expr
  hsub : Expr
  hinv : Expr
  state : Expr
  ctx : Expr
  msSrc : Expr
  msTgt : Expr
  Ist : Expr
  fno : Expr

public meta def cStartParseFunArgs? (target : Expr) : TacticM (Option CStartFunArgs) := do
  let target ← instantiateMVars target
  let some target := cStartEntailsRhs? target | return none
  let target := target.consumeMData
  unless target.getAppFn.constName? == some ``ISim.sim_fun do
    return none
  let args := target.getAppArgs
  unless args.size == 12 do
    return none
  return some {
    levels := target.getAppFn.constLevels!
    Γ := args[0]!
    «Σ» := args[1]!
    α := args[2]!
    β := args[3]!
    hsub := args[4]!
    hinv := args[5]!
    state := args[6]!
    ctx := args[args.size - 5]!
    msSrc := args[args.size - 4]!
    msTgt := args[args.size - 3]!
    Ist := args[args.size - 2]!
    fno := args[args.size - 1]!
  }

structure CStartAppliedFun where
  premises : List MVarId
  rest : List MVarId
  args : CStartFunArgs

public meta def cStartApplyFunExplicit : TacticM CStartAppliedFun := do
  match ← getUnsolvedGoals with
  | [] => throwError "cStartFunSim: no goals"
  | mainGoal :: rest =>
      let opaqueMain ← cStartMakeOpaqueGoal mainGoal
      opaqueMain.withContext do
        let target ← instantiateMVars (← opaqueMain.getType)
        let some irisGoal := Iris.ProofMode.parseIrisGoal? target |
          throwError "cStartFunSim: expected an Iris proof-mode goal"
        -- Coq: | |- environments.envs_entails _ (ISim.sim_fun ?ctx ?ms_src ?ms_tgt ?Ist ?fn) =>
        let some args ← cStartParseFunArgs? irisGoal.goal |
          throwError "cStartFunSim: goal is not an `ISim.sim_fun` entailment"
        let bodyTy := mkApp (mkConst ``fbody args.levels) args.«Σ»
        let fs ← mkFreshExprMVar bodyTy
        let ft ← mkFreshExprMVar bodyTy
        let proof := mkAppN (mkConst ``cStart_sim_fun_intro_ctx args.levels)
          #[args.Γ, args.«Σ», args.α, args.β, args.hsub, args.hinv, args.state,
            args.ctx, args.msSrc, args.msTgt, args.Ist, args.fno, fs, ft, irisGoal.hyps.tm]
        let ⟨premises, _, _⟩ ← forallMetaTelescope (← inferType proof)
        unless premises.size == 3 do
          throwError "cStartFunSim: function introduction produced an unexpected premise shape"
        let term := mkAppN proof premises
        let termType ← inferType term
        unless ← isDefEq termType target do
          throwError "cStartFunSim: function introduction conclusion does not match the goal"
        opaqueMain.assign term
        let newGoals ← premises.toList.foldlM (init := []) fun goals premise => do
          let mvarId := premise.mvarId!
          if !(← mvarId.isAssignedOrDelayedAssigned) then
            return goals ++ [mvarId]
          else
            return goals
        return { premises := newGoals, rest, args }

public meta def cStartTrySolveLookupLeaf (goal : MVarId) : TacticM Bool := do
  let remaining ← runInitOnGoalOpaque goal
    (← `(tactic|
      (first
       | rfl
       | _cStart_simpl_map_focused)))
  return remaining.isEmpty

/-- Coq: assert Hbase by prove_inline_cond; repeat for the target lookup.
The existing linked-module rule handles the remaining well-formed sums. -/
public meta def cStartSolveFunLookup (goal : MVarId) (m hwf : Expr) : TacticM Unit := do
  let saved ← saveState
  try
    Lookup.proveInlineCond goal
  catch _ =>
    saved.restore
    solveSandboxFnsemLookup goal m hwf cStartTrySolveLookupLeaf 32

public meta def cStartFunSimRecursiveFast : TacticM Unit := do
  let applied ← cStartApplyFunExplicit
  match applied.premises with
  | gSrc :: gTgt :: gBody :: more =>
      let (srcWfs, srcLookup) ← gSrc.introNP 2
      unless srcWfs.size == 2 do
        throwError "cStartFunSim: source lookup premise has an unexpected shape"
      cStartSolveFunLookup srcLookup applied.args.msSrc
        (mkFVar srcWfs[0]!)
      let (tgtWfs, tgtLookup) ← gTgt.introNP 2
      unless tgtWfs.size == 2 do
        throwError "cStartFunSim: target lookup premise has an unexpected shape"
      cStartSolveFunLookup tgtLookup applied.args.msTgt
        (mkFVar tgtWfs[1]!)
      let rBody ← runInitOnGoalOpaque gBody
        (← `(tactic| (intro WFS WFT fl_src EXTS fl_tgt EXTT; _cStart_fun_body)))
      setGoals (rBody ++ more ++ applied.rest)
  | _ =>
      throwError "cStartFunSim: function introduction produced an unexpected subgoal shape"

/-- Lean counterpart of Rocq's `cStartFunSim`. -/
elab "cStartFunSim" : tactic => do
  cStartEnterFunSim
  cStartFunSimRecursiveFast

end CRIS
