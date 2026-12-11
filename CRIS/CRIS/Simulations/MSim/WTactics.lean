/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.WSim
public import CRIS.Simulations.MSim.TacticsCommon
public meta import Lean.Elab.Tactic
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # World-invariant MSim tactics

Lean tactic shorthands mirroring `theories/simulations/msim/WTactics.v`.

Coq-to-Lean tactic mapping used in this file:

* `match goal` over a `wsim` proof-mode goal -> `WSimStepS`/`WSimStepT`/
  `WSimStepBoth`/`WSimForceS`/`WSimForceT` instance search.  Each operational
  proof rule is registered as a small instance; the public tactics only create
  the continuation goal and apply the selected entailment.
* `iApply wsim_*` -> Lean proof-mode `iapply wsim_*`.
* `iIntros (x)` / `iIntrosFresh "H"` -> `iintro %x` for pure binders and
  `iintro H` for Iris binders.
* `tcsearch constr:(WP P) ... | fallback` -> normal Lean typeclass search over
  the registered `WSim*` instances.  Head-specific `WP` instances get higher
  priority than the non-`WP` fallback instances.
* `simpl WP_space; simpl WP_remainder; ...` -> local `simp only`/`dsimp only`
  plus `set_solver` on generated set side conditions.
* `simpl_set` -> a bounded set-normalization tactic using the stdpp-named
  empty-union and self-difference simp lemmas plus `set_solver` where applicable.
* `solve_map_lookup_symbolic`, `state_lookup_simpl`, `state_insert_simpl` ->
  branch-annotated Lean tactic shims over `PartialMap`/`GMap` rewrite lemmas
  (`lookup_union_with_l`, `lookup_union_with_r`, `lookup_insert`,
  `lookup_insert_ne`, `lookup_singleton`, `insert_union_with_l'`,
  `insert_union_with_r'`).  The Lean `wsim_sget_*`/`wsim_sput_*` lemmas already
  expose `mstate_lookup_default`/`PartialMap.insert`, so these helpers are
  conservative local normalizers rather than proof-rule side-condition solvers.
* Recursive Coq tactics (`wsteps_*`, `wforces_*`) -> tactic-level `repeat` over
  the instance-selected single-step tactic.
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

public meta section

macro "_wsim_norm" : tactic =>
  `(tactic|
    (try simp only [itreeS.bind_ret_l, itreeS.bind_ret_r, itreeS.bind_tau,
      itreeS.bind_vis, itreeS.bind_bind]))

/-! ## Typeclass-selected world-simulation steps

The user-facing tactics below should not inspect the whole program shape and
choose a hard-coded rewrite/rule branch.  Instead, they ask typeclass search for
an entailment from a generated continuation goal into the current simulation
goal.  This mirrors the HeapLang proof-mode pattern: operational facts are
registered as instances, and the tactic itself is just proof-mode plumbing.
-/

@[ipm_class]
class WSimStepS {«Σ» : GRA.{g+1}} (P : iProp «Σ») (Q : outParam (iProp «Σ»)) where
  proof : Q ⊢ P

@[ipm_class]
class WSimStepT {«Σ» : GRA.{g+1}} (P : iProp «Σ») (Q : outParam (iProp «Σ»)) where
  proof : Q ⊢ P

@[ipm_class]
class WSimStepBoth {«Σ» : GRA.{g+1}} (P : iProp «Σ») (Q : outParam (iProp «Σ»)) where
  proof : Q ⊢ P

@[ipm_class]
class WSimForceS {«Σ» : GRA.{g+1}} (P : iProp «Σ») (Q : outParam (iProp «Σ»)) where
  proof : Q ⊢ P

@[ipm_class]
class WSimForceT {«Σ» : GRA.{g+1}} (P : iProp «Σ») (Q : outParam (iProp «Σ»)) where
  proof : Q ⊢ P


def wsimApplyClass (className projectionName : Name) : TacticM Unit := do
  Iris.ProofMode.ProofModeM.runTactic className fun mvar irisGoal => do
    let goal ← instantiateMVars irisGoal.goal
    let next ← mkFreshExprMVar (← inferType goal)
    let instTy ← mkAppOptM className #[none, some goal, some next]
    let inst? ←
      match ← Iris.ProofMode.trySynthInstance instTy with
      | .some result => pure (some result)
      | _ =>
          try
            let some inst ← Lean.Meta.synthInstance? instTy | pure none
            let inst ← instantiateMVars inst
            pure (some (inst, ← inst.getMVarDependencies))
          catch _ =>
            pure none
    let some (inst, instMVars) := inst? |
      throwError "{className}: no registered simulation rule applies to{indentExpr goal}"
    instMVars.forM Iris.ProofMode.addMVarGoal
    let next ← instantiateMVars next
    if next.isMVar then
      throwError "{className}: no registered simulation rule applies to{indentExpr goal}"
    let nextProof ← mkFreshExprSyntheticOpaqueMVar
      (Iris.ProofMode.IrisGoal.toExpr { irisGoal with goal := next }) (← mvar.getTag)
    Iris.ProofMode.addMVarGoal nextProof.mvarId!
    let stepProof ← mkAppOptM projectionName #[none, some goal, some next, some inst]
    let proof ← mkAppM ``Iris.BI.BIBase.Entails.trans #[nextProof, stepProof]
    mvar.assign proof

elab "_wstep_s_tc" : tactic => wsimApplyClass ``WSimStepS ``WSimStepS.proof
elab "_wstep_t_tc" : tactic => wsimApplyClass ``WSimStepT ``WSimStepT.proof
elab "_wstep_tc" : tactic => wsimApplyClass ``WSimStepBoth ``WSimStepBoth.proof
elab "_wforce_s_tc" : tactic => wsimApplyClass ``WSimForceS ``WSimForceS.proof
elab "_wforce_t_tc" : tactic => wsimApplyClass ``WSimForceT ``WSimForceT.proof


theorem msim_assume_src_as_tgt_eq.{g,r} {«Σ» : GRA.{g+1}} {R : Type r}
    (P : iProp «Σ») (k : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    msim_assume_src.{g,r} («Σ» := «Σ») P k =
      msim_assume_tgt.{g,r} («Σ» := «Σ») P k := by
  rfl

theorem msim_assume_tgt_as_src_eq.{g,r} {«Σ» : GRA.{g+1}} {R : Type r}
    (P : iProp «Σ») (k : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    msim_assume_tgt.{g,r} («Σ» := «Σ») P k =
      msim_assume_src.{g,r} («Σ» := «Σ») P k := by
  rfl

section WSimStepInstances

universe g rs rt u

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}}
variable {α : GAT.t.{g+1}} {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α]
variable [STATE : stateGS «Σ»]
variable {fl_s : GMap fname (Option (fbody.{g} «Σ»))}
variable {fl_t : GMap fname (Option (fbody.{g} «Σ»))}
variable {Ist : iProp «Σ»}
variable {Ep : CoPset × CoPset}
variable {g : isim_rel.{g,rs,rt} «Σ»}
variable {R_s : Type rs} {R_t : Type rt}
variable {RR : retr_type.{g,rs,rt} «Σ» R_s R_t}
variable {ps pt : Bool}
variable {i_s : itree (crisE.{g} «Σ») R_s}
variable {i_t : itree (crisE.{g} «Σ») R_t}

instance wsimStepS_tau_src (src : itree (crisE.{g} «Σ») R_s) :
    WSimStepS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (Tau src) (i_t))
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true pt
        (src) (i_t)) where
  proof := by
    exact wsim_tau_src (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       src i_t

instance wsimStepT_tau_tgt (tgt : itree (crisE.{g} «Σ») R_t) :
    WSimStepT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s) (Tau tgt))
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
        (i_s) (tgt)) where
  proof := by
    exact wsim_tau_tgt (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       i_s tgt

instance wsimStepS_take_src {X : Type (g+1)}
    (k_src : X → itree (crisE.{g} «Σ») R_s) :
    WSimStepS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_take_src (X := X) k_src) (i_t))
      (iprop(∀ (x : X),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true pt
          (k_src x) (i_t))) where
  proof := by
    exact wsim_take_src (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       X k_src i_t

instance (priority := default + 20) wsimStepS_take_src_fspec
    (fsp : fspec.{g} «Σ»)
    (k_src : FSpec.{g} «Σ» (fspec_to_rel fsp) → itree (crisE.{g} «Σ») R_s) :
    WSimStepS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_take_src
          (X := FSpec.{g} «Σ» (fspec_to_rel fsp))
          (fun x => k_src x))
        (i_t))
      (iprop(∀ (x : fsp.«meta»),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true pt
          (k_src (FSpec_mk (fsp.precond x) (fsp.postcond x)
            (fspec_to_rel_satisfy fsp x)))
          (i_t))) where
  proof := by
    exact wsim_take_src_fspec (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       fsp k_src i_t

instance wsimStepT_choose_tgt {X : Type (g+1)}
    (k_tgt : X → itree (crisE.{g} «Σ») R_t) :
    WSimStepT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s) (msim_choose_tgt (X := X) k_tgt))
      (iprop(∀ (x : X),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s) (k_tgt x))) where
  proof := by
    exact wsim_choose_tgt (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       X i_s k_tgt

instance (priority := default + 20) wsimStepT_choose_tgt_fspec
    (fsp : fspec.{g} «Σ»)
    (k_tgt : FSpec.{g} «Σ» (fspec_to_rel fsp) → itree (crisE.{g} «Σ») R_t) :
    WSimStepT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s)
        (msim_choose_tgt
          (X := FSpec.{g} «Σ» (fspec_to_rel fsp))
          (fun x => k_tgt x)))
      (iprop(∀ (x : fsp.«meta»),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s)
          (k_tgt (FSpec_mk (fsp.precond x) (fsp.postcond x)
            (fspec_to_rel_satisfy fsp x))))) where
  proof := by
    exact wsim_choose_tgt_fspec (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       fsp i_s k_tgt

instance wsimStepT_choose_src_tgt {X : Type (g+1)}
    (k_tgt : X → itree (crisE.{g} «Σ») R_t) :
    WSimStepT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s) (msim_choose_src (X := X) k_tgt))
      (iprop(∀ (x : X),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s) (k_tgt x))) where
  proof := by
    change iprop(∀ (x : X),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s) (k_tgt x)) ⊢
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s) (msim_choose_tgt (X := X) k_tgt)
    exact wsim_choose_tgt (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       X i_s k_tgt

instance (priority := default + 20) wsimStepT_choose_src_tgt_fspec
    (fsp : fspec.{g} «Σ»)
    (k_tgt : FSpec.{g} «Σ» (fspec_to_rel fsp) → itree (crisE.{g} «Σ») R_t) :
    WSimStepT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s)
        (msim_choose_src
          (X := FSpec.{g} «Σ» (fspec_to_rel fsp))
          (fun x => k_tgt x)))
      (iprop(∀ (x : fsp.«meta»),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s)
          (k_tgt (FSpec_mk (fsp.precond x) (fsp.postcond x)
            (fspec_to_rel_satisfy fsp x))))) where
  proof := by
    change iprop(∀ (x : fsp.«meta»),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s)
          (k_tgt (FSpec_mk (fsp.precond x) (fsp.postcond x)
            (fspec_to_rel_satisfy fsp x)))) ⊢
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s)
        (msim_choose_tgt
          (X := FSpec.{g} «Σ» (fspec_to_rel fsp))
          (fun x => k_tgt x))
    exact wsim_choose_tgt_fspec (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       fsp i_s k_tgt

instance wsimForceS_choose_src {X : Type (g+1)}
    (k_src : X → itree (crisE.{g} «Σ») R_s) :
    WSimForceS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_choose_src (X := X) k_src) (i_t))
      (iprop(∃ (x : X),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true pt
          (k_src x) (i_t))) where
  proof := by
    exact wsim_choose_src (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       X k_src i_t

instance (priority := default + 20) wsimForceS_choose_src_fspec
    (fsp : fspec.{g} «Σ»)
    (k_src : FSpec.{g} «Σ» (fspec_to_rel fsp) → itree (crisE.{g} «Σ») R_s) :
    WSimForceS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_choose_src
          (X := FSpec.{g} «Σ» (fspec_to_rel fsp))
          (fun x => k_src x))
        (i_t))
      (iprop(∃ (x : fsp.«meta»),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true pt
          (k_src (FSpec_mk (fsp.precond x) (fsp.postcond x)
            (fspec_to_rel_satisfy fsp x)))
          (i_t))) where
  proof := by
    exact wsim_choose_src_fspec (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       fsp k_src i_t

instance wsimForceT_take_tgt {X : Type (g+1)}
    (k_tgt : X → itree (crisE.{g} «Σ») R_t) :
    WSimForceT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s) (msim_take_tgt (X := X) k_tgt))
      (iprop(∃ (x : X),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s) (k_tgt x))) where
  proof := by
    exact wsim_take_tgt (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       X i_s k_tgt

instance (priority := default + 20) wsimForceT_take_tgt_fspec
    (fsp : fspec.{g} «Σ»)
    (k_tgt : FSpec.{g} «Σ» (fspec_to_rel fsp) → itree (crisE.{g} «Σ») R_t) :
    WSimForceT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s)
        (msim_take_tgt
          (X := FSpec.{g} «Σ» (fspec_to_rel fsp))
          (fun x => k_tgt x)))
      (iprop(∃ (x : fsp.«meta»),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s)
          (k_tgt (FSpec_mk (fsp.precond x) (fsp.postcond x)
            (fspec_to_rel_satisfy fsp x))))) where
  proof := by
    exact wsim_take_tgt_fspec (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       fsp i_s k_tgt

instance wsimForceT_take_src_tgt {X : Type (g+1)}
    (k_tgt : X → itree (crisE.{g} «Σ») R_t) :
    WSimForceT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s) (msim_take_src (X := X) k_tgt))
      (iprop(∃ (x : X),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s) (k_tgt x))) where
  proof := by
    change iprop(∃ (x : X),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s) (k_tgt x)) ⊢
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s) (msim_take_tgt (X := X) k_tgt)
    exact wsim_take_tgt (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       X i_s k_tgt

instance (priority := default + 20) wsimForceT_take_src_tgt_fspec
    (fsp : fspec.{g} «Σ»)
    (k_tgt : FSpec.{g} «Σ» (fspec_to_rel fsp) → itree (crisE.{g} «Σ») R_t) :
    WSimForceT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s)
        (msim_take_src
          (X := FSpec.{g} «Σ» (fspec_to_rel fsp))
          (fun x => k_tgt x)))
      (iprop(∃ (x : fsp.«meta»),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s)
          (k_tgt (FSpec_mk (fsp.precond x) (fsp.postcond x)
            (fspec_to_rel_satisfy fsp x))))) where
  proof := by
    change iprop(∃ (x : fsp.«meta»),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s)
          (k_tgt (FSpec_mk (fsp.precond x) (fsp.postcond x)
            (fspec_to_rel_satisfy fsp x)))) ⊢
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s)
        (msim_take_tgt
          (X := FSpec.{g} «Σ» (fspec_to_rel fsp))
          (fun x => k_tgt x))
    exact wsim_take_tgt_fspec (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
      (Ep := Ep) (g := g) (RR := RR) (ps := ps) (pt := pt)
      fsp i_s k_tgt

instance (priority := default + 30) wsimStepS_assume_src_WP_winv
    (Ewp : CoPset) (k_src : EventUnit.{g} → itree (crisE.{g} «Σ») R_s) :
    WSimStepS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_assume_src
          (winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ewp, Ewp))
          k_src)
        (i_t))
      (iprop(True -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          (Ep.1 ∪ Ewp, Ep.2 ∪ Ewp)
          g R_s R_t RR true pt (k_src PUnit.unit) (i_t))) where
  proof := by
    simpa only [WP_remainder, WP_space, WP_refl, WP.remainder, WP.space] using
      (wsim_assume_src_WP (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
        (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
        (g := g) (RR := RR) (ps := ps) (pt := pt)
        (P := winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ewp, Ewp))
        (i := WP_refl (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ewp)
        k_src i_t)

instance (priority := default - 20) wsimStepS_assume_src_WP (P : iProp «Σ»)
    [«WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P]
    (k_src : EventUnit.{g} → itree (crisE.{g} «Σ») R_s) :
    WSimStepS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_assume_src P k_src) (i_t))
      (iprop(WP_remainder (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          (Ep.1 ∪ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P),
           Ep.2 ∪ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P))
          g R_s R_t RR true pt (k_src PUnit.unit) (i_t))) where
  proof := by
    exact wsim_assume_src_WP (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       (P := P) k_src i_t

instance wsimStepS_assume_src (P : iProp «Σ»)
    (k_src : EventUnit.{g} → itree (crisE.{g} «Σ») R_s) :
    WSimStepS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_assume_src P k_src) (i_t))
      (iprop(P -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true pt
          (k_src PUnit.unit) (i_t))) where
  proof := by
    exact wsim_assume_src (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       P k_src i_t

instance (priority := default - 10) wsimStepS_assume_tgt_as_src (P : iProp «Σ»)
    (k_src : EventUnit.{g} → itree (crisE.{g} «Σ») R_s) :
    WSimStepS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_assume_tgt P k_src) (i_t))
      (iprop(P -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true pt
          (k_src PUnit.unit) (i_t))) where
  proof := by
    rw [msim_assume_tgt_as_src_eq]
    exact wsim_assume_src (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       P k_src i_t

instance wsimStepS_assume_res_src (a : GRAUR «Σ»)
    (k_src : EventUnit.{g} → itree (crisE.{g} «Σ») R_s) :
    WSimStepS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_assume_res_src a k_src) (i_t))
      (iprop(Own a -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true pt
          (k_src PUnit.unit) (i_t))) where
  proof := by
    exact wsim_assume_res_src (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       a k_src i_t

abbrev wsimForceT_assume_tgt_WP_winv
    (Ewp Ew E : CoPset)
    (HsubEw : Ewp ⊆ Ew) (HsubE : Ewp ⊆ E)
    (k_tgt : EventUnit.{g} → itree (crisE.{g} «Σ») R_t) :
    WSimForceT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Ew, E) g R_s R_t RR
        ps pt (i_s)
        (msim_assume_tgt
          (winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ewp, Ewp))
          k_tgt))
      (iprop(True ∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          (Ew \ Ewp, E \ Ewp)
          g R_s R_t RR ps true (i_s) (k_tgt PUnit.unit))) where
  proof := by
    simpa only [WP_remainder, WP_space, WP_refl, WP.remainder, WP.space] using
      (wsim_assume_tgt_WP (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
        (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (g := g)
        (RR := RR) (ps := ps) (pt := pt)
        (P := winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ewp, Ewp))
        (i := WP_refl (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ewp)
        i_s k_tgt Ew E HsubEw HsubE)

abbrev wsimForceT_assume_tgt_WP (P : iProp «Σ»)
    [«WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P]
    (Ew E : CoPset)
    (HsubEw : WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ⊆ Ew)
    (HsubE : WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ⊆ E)
    (k_tgt : EventUnit.{g} → itree (crisE.{g} «Σ») R_t) :
    WSimForceT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Ew, E) g R_s R_t RR
        ps pt (i_s) (msim_assume_tgt P k_tgt))
      (iprop(WP_remainder (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          (Ew \ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P),
           E \ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P))
          g R_s R_t RR ps true (i_s) (k_tgt PUnit.unit))) where
  proof := by
    exact wsim_assume_tgt_WP (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (g := g)
      (RR := RR) (ps := ps) (pt := pt)       (P := P) i_s k_tgt Ew E HsubEw HsubE

@[ipm_backtrack]
instance (priority := default + 25) wsimForceT_assume_tgt_WP_of_subset (P : iProp «Σ»)
    [«WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P]
    (Ew E : CoPset)
    [HsubEw : Iris.ProofMode.TCSideCondition (WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ⊆ Ew)]
    [HsubE : Iris.ProofMode.TCSideCondition (WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ⊆ E)]
    (k_tgt : EventUnit.{g} → itree (crisE.{g} «Σ») R_t) :
    WSimForceT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Ew, E) g R_s R_t RR
        ps pt (i_s) (msim_assume_tgt P k_tgt))
      (iprop(WP_remainder (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          (Ew \ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P),
           E \ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P))
          g R_s R_t RR ps true (i_s) (k_tgt PUnit.unit))) :=
  wsimForceT_assume_tgt_WP P Ew E HsubEw.sidecondition HsubE.sidecondition k_tgt

instance wsimForceT_assume_tgt (P : iProp «Σ»)
    (k_tgt : EventUnit.{g} → itree (crisE.{g} «Σ») R_t) :
    WSimForceT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s) (msim_assume_tgt P k_tgt))
      (iprop(P ∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s) (k_tgt PUnit.unit))) where
  proof := by
    exact wsim_assume_tgt (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       P i_s k_tgt

instance (priority := default - 10) wsimForceT_assume_src_as_tgt (P : iProp «Σ»)
    (k_tgt : EventUnit.{g} → itree (crisE.{g} «Σ») R_t) :
    WSimForceT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s) (msim_assume_src P k_tgt))
      (iprop(P ∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s) (k_tgt PUnit.unit))) where
  proof := by
    rw [msim_assume_src_as_tgt_eq]
    exact wsim_assume_tgt (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       P i_s k_tgt

instance wsimForceT_assume_res_tgt (a : GRAUR «Σ»)
    (k_tgt : EventUnit.{g} → itree (crisE.{g} «Σ») R_t) :
    WSimForceT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s) (msim_assume_res_tgt a k_tgt))
      (iprop(Own a ∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s) (k_tgt PUnit.unit))) where
  proof := by
    exact wsim_assume_res_tgt (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       a i_s k_tgt

abbrev wsimForceS_guarantee_src_WP_winv
    (Ewp Ew E : CoPset)
    (HsubEw : Ewp ⊆ Ew) (HsubE : Ewp ⊆ E)
    (k_src : EventUnit.{g} → itree (crisE.{g} «Σ») R_s) :
    WSimForceS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Ew, E) g R_s R_t RR
        ps pt
        (msim_guarantee_src
          (winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ewp, Ewp))
          k_src)
        (i_t))
      (iprop(True ∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          (Ew \ Ewp, E \ Ewp)
          g R_s R_t RR true pt (k_src PUnit.unit) (i_t))) where
  proof := by
    simpa only [WP_remainder, WP_space, WP_refl, WP.remainder, WP.space] using
      (wsim_guarantee_src_WP (Γ := Γ) (α := α) (β := β)
        (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
        (g := g) (RR := RR) (ps := ps) (pt := pt)
        (P := winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ewp, Ewp))
        (i := WP_refl (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ewp)
        k_src i_t Ew E HsubEw HsubE)

abbrev wsimForceS_guarantee_src_WP (P : iProp «Σ»)
    [«WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P]
    (Ew E : CoPset)
    (HsubEw : WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ⊆ Ew)
    (HsubE : WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ⊆ E)
    (k_src : EventUnit.{g} → itree (crisE.{g} «Σ») R_s) :
    WSimForceS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Ew, E) g R_s R_t RR
        ps pt (msim_guarantee_src P k_src) (i_t))
      (iprop(WP_remainder (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          (Ew \ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P),
           E \ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P))
          g R_s R_t RR true pt (k_src PUnit.unit) (i_t))) where
  proof := by
    exact wsim_guarantee_src_WP (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (g := g)
      (RR := RR) (ps := ps) (pt := pt)       (P := P) k_src i_t Ew E HsubEw HsubE

@[ipm_backtrack]
instance (priority := default + 25) wsimForceS_guarantee_src_WP_of_subset (P : iProp «Σ»)
    [«WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P]
    (Ew E : CoPset)
    [HsubEw : Iris.ProofMode.TCSideCondition (WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ⊆ Ew)]
    [HsubE : Iris.ProofMode.TCSideCondition (WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ⊆ E)]
    (k_src : EventUnit.{g} → itree (crisE.{g} «Σ») R_s) :
    WSimForceS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Ew, E) g R_s R_t RR
        ps pt (msim_guarantee_src P k_src) (i_t))
      (iprop(WP_remainder (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          (Ew \ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P),
           E \ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P))
          g R_s R_t RR true pt (k_src PUnit.unit) (i_t))) :=
  wsimForceS_guarantee_src_WP P Ew E HsubEw.sidecondition HsubE.sidecondition k_src

instance wsimForceS_guarantee_src (P : iProp «Σ»)
    (k_src : EventUnit.{g} → itree (crisE.{g} «Σ») R_s) :
    WSimForceS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_guarantee_src P k_src) (i_t))
      (iprop(P ∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true pt
          (k_src PUnit.unit) (i_t))) where
  proof := by
    exact wsim_guarantee_src (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       P k_src i_t

instance (priority := default + 30) wsimStepT_guarantee_tgt_WP_winv
    (Ewp : CoPset) (k_tgt : EventUnit.{g} → itree (crisE.{g} «Σ») R_t) :
    WSimStepT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s)
        (msim_guarantee_tgt
          (winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ewp, Ewp))
          k_tgt))
      (iprop(True -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          (Ep.1 ∪ Ewp, Ep.2 ∪ Ewp)
          g R_s R_t RR ps true (i_s) (k_tgt PUnit.unit))) where
  proof := by
    simpa only [WP_remainder, WP_space, WP_refl, WP.remainder, WP.space] using
      (wsim_guarantee_tgt_WP (Γ := Γ) (α := α) (β := β)
        (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
        (Ep := Ep) (g := g) (RR := RR) (ps := ps) (pt := pt)
        (P := winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ewp, Ewp))
        (i := WP_refl (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ewp)
        i_s k_tgt)

instance (priority := default - 20) wsimStepT_guarantee_tgt_WP (P : iProp «Σ»)
    [«WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P]
    (k_tgt : EventUnit.{g} → itree (crisE.{g} «Σ») R_t) :
    WSimStepT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s) (msim_guarantee_tgt P k_tgt))
      (iprop(WP_remainder (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          (Ep.1 ∪ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P),
           Ep.2 ∪ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P))
          g R_s R_t RR ps true (i_s) (k_tgt PUnit.unit))) where
  proof := by
    exact wsim_guarantee_tgt_WP (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       (P := P) i_s k_tgt

instance wsimStepT_guarantee_tgt (P : iProp «Σ»)
    (k_tgt : EventUnit.{g} → itree (crisE.{g} «Σ») R_t) :
    WSimStepT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s) (msim_guarantee_tgt P k_tgt))
      (iprop(P -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s) (k_tgt PUnit.unit))) where
  proof := by
    exact wsim_guarantee_tgt (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       P i_s k_tgt

instance wsimStepS_asm_src (P : Prop)
    (k_src : Unit → itree (crisE.{g} «Σ») R_s) :
    WSimStepS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (u <- assume (E := crisE.{g} «Σ») P ;; k_src u)
        (i_t))
      (iprop(⌜P⌝ -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true pt
          (k_src ()) (i_t))) where
  proof := by
    exact wsim_asm_src (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       P k_src i_t

instance wsimStepT_guar_tgt (P : Prop)
    (k_tgt : Unit → itree (crisE.{g} «Σ») R_t) :
    WSimStepT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s)
        (u <- guarantee (E := crisE.{g} «Σ») P ;; k_tgt u))
      (iprop(⌜P⌝ -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s) (k_tgt ()))) where
  proof := by
    exact wsim_guar_tgt (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       P i_s k_tgt

instance wsimForceT_asm_tgt (P : Prop)
    (k_tgt : Unit → itree (crisE.{g} «Σ») R_t) :
    WSimForceT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s)
        (u <- assume (E := crisE.{g} «Σ») P ;; k_tgt u))
      (iprop(⌜P⌝ ∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          (i_s) (k_tgt ()))) where
  proof := by
    exact wsim_asm_tgt (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       P i_s k_tgt

instance wsimForceS_guar_src (P : Prop)
    (k_src : Unit → itree (crisE.{g} «Σ») R_s) :
    WSimForceS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (u <- guarantee (E := crisE.{g} «Σ») P ;; k_src u)
        (i_t))
      (iprop(⌜P⌝ ∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true pt
          (k_src ()) (i_t))) where
  proof := by
    exact wsim_guar_src (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       P k_src i_t

instance wsimForceS_unwrapN_src {X : Type u} (x : Option X)
    (k_src : X → itree (crisE.{g} «Σ») R_s) :
    WSimForceS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (x' <- unwrapN (E := crisE.{g} «Σ») x ;; k_src x')
        (i_t))
      (iprop(∃ (x' : X), ⌜x = some x'⌝ ∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
          (k_src x') (i_t))) where
  proof := by
    exact wsim_unwrapN_src (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       X x k_src i_t

instance wsimStepS_sput_src (k : key) (v' : Any.t.{g})
    (k_s : EventUnit.{g} → itree (crisE.{g} «Σ») R_s) :
    WSimStepS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_sput_src k v' k_s) i_t)
      (iprop(∃ v : Any.t.{g}, (k ↦src v) ∗ ((k ↦src v') -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true pt
          (k_s PUnit.unit) i_t))) where
  proof := by
    iintro ⟨%v, H⟩
    iapply wsim_sput_src (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt) k v v' k_s i_t
    iexact H

/- `cNormS` can expose the primitive state event while preserving its
matching `EventUnit` continuation.  Recover the public `msim_sput_src` head so
the ordinary source-step rule remains applicable. -/
instance (priority := default + 10) wsimStepS_sput_src_raw (k : key)
    (v' : Any.t.{g})
    (k_s : EventUnit.{g} → itree (crisE.{g} «Σ») R_s) :
    WSimStepS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (u <- ITree.trigger EventUnit.{g}
          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
            EventUnit.{g} (pgE.SPut k v')) ;;
        k_s u)
        i_t)
      (iprop(∃ v : Any.t.{g}, (k ↦src v) ∗ ((k ↦src v') -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true pt
          (k_s PUnit.unit) i_t))) := by
  change WSimStepS
    (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
      (msim_sput_src k v' k_s) i_t) _
  infer_instance

instance wsimStepS_sget_src (k : key)
    (k_s : Any.t.{g} → itree (crisE.{g} «Σ») R_s) :
    WSimStepS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_sget_src k k_s) i_t)
      (iprop(∃ v : Any.t.{g}, (k ↦src v) ∗ ((k ↦src v) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true pt
          (k_s v) i_t))) where
  proof := by
    iintro ⟨%v, H⟩
    iapply wsim_sget_src (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt) k v k_s i_t
    iexact H

/- `hnorm` faithfully refolds a visible event through `ITree.trigger`, after
the canonical subevent embedding has already been exposed.  These two
side-specific instances recover the public `msim_sget_*` head used by the WSim
rules without unfolding any scheduler definition. -/
instance (priority := default + 10) wsimStepS_sget_src_raw (k : key)
    (k_s : Any.t.{g} → itree (crisE.{g} «Σ») R_s) :
    WSimStepS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (v <- ITree.trigger Any.t.{g}
          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
            Any.t.{g} (pgE.SGet k)) ;;
        k_s v)
        i_t)
      (iprop(∃ v : Any.t.{g}, (k ↦src v) ∗ ((k ↦src v) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true pt
          (k_s v) i_t))) := by
  change WSimStepS
    (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
      (msim_sget_src k k_s) i_t) _
  infer_instance

instance wsimStepT_sput_tgt (k : key) (v' : Any.t.{g})
    (k_t : EventUnit.{g} → itree (crisE.{g} «Σ») R_t) :
    WSimStepT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        i_s (msim_sput_tgt k v' k_t))
      (iprop(∃ v : Any.t.{g}, (k ↦tgt v) ∗ ((k ↦tgt v') -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          i_s (k_t PUnit.unit)))) where
  proof := by
    iintro ⟨%v, H⟩
    iapply wsim_sput_tgt (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt) k v v' i_s k_t
    iexact H

/- Target-side counterpart of `wsimStepS_sput_src_raw`. -/
instance (priority := default + 10) wsimStepT_sput_tgt_raw (k : key)
    (v' : Any.t.{g})
    (k_t : EventUnit.{g} → itree (crisE.{g} «Σ») R_t) :
    WSimStepT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        i_s
        (u <- ITree.trigger EventUnit.{g}
          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
            EventUnit.{g} (pgE.SPut k v')) ;;
        k_t u))
      (iprop(∃ v : Any.t.{g}, (k ↦tgt v) ∗ ((k ↦tgt v') -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          i_s (k_t PUnit.unit)))) := by
  change WSimStepT
    (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
      i_s (msim_sput_tgt k v' k_t)) _
  infer_instance

instance wsimStepT_sget_tgt (k : key)
    (k_t : Any.t.{g} → itree (crisE.{g} «Σ») R_t) :
    WSimStepT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        i_s (msim_sget_tgt k k_t))
      (iprop(∃ v : Any.t.{g}, (k ↦tgt v) ∗ ((k ↦tgt v) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          i_s (k_t v)))) where
  proof := by
    iintro ⟨%v, H⟩
    iapply wsim_sget_tgt (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt) k v i_s k_t
    iexact H

instance (priority := default + 10) wsimStepT_sget_tgt_raw (k : key)
    (k_t : Any.t.{g} → itree (crisE.{g} «Σ») R_t) :
    WSimStepT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        i_s
        (v <- ITree.trigger Any.t.{g}
          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
            Any.t.{g} (pgE.SGet k)) ;;
        k_t v))
      (iprop(∃ v : Any.t.{g}, (k ↦tgt v) ∗ ((k ↦tgt v) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps true
          i_s (k_t v)))) := by
  change WSimStepT
    (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
      i_s (msim_sget_tgt k k_t)) _
  infer_instance

instance wsimStepBoth_ret (v_src : R_s) (v_tgt : R_t) :
    WSimStepBoth
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (Ret (E := crisE.{g} «Σ») v_src)
        (Ret (E := crisE.{g} «Σ») v_tgt))
      (RR (v_src) (v_tgt)) where
  proof := by
    exact wsim_ret (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       v_src v_tgt

instance wsimStepBoth_io (fn : String) (I O : Type (g+1)) (arg : I)
    (k_s : O → itree (crisE.{g} «Σ») R_s)
    (k_t : O → itree (crisE.{g} «Σ») R_t) :
    WSimStepBoth
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_io_src (O := O) (I := I) (fn := fn) (varg := arg) k_s)
        (msim_io_tgt (O := O) (I := I) (fn := fn) (varg := arg) k_t))
      (iprop(∀ (ret : O),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR
          true true (k_s ret) (k_t ret))) where
  proof := by
    exact wsim_io (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt) fn I O arg k_s k_t

/- Translation normalization exposes IO as a primitive trigger on both sides.
Keep the event's actual return type `O` all the way into both continuations. -/
instance (priority := default + 10) wsimStepBoth_io_raw
    (fn : String) (I O : Type (g+1)) (arg : I)
    (k_s : O → itree (crisE.{g} «Σ») R_s)
    (k_t : O → itree (crisE.{g} «Σ») R_t) :
    WSimStepBoth
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (ret <- ITree.trigger O
          (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») O
            (coreE.IO (O := I) (I := O) fn arg)) ;;
        k_s ret)
        (ret <- ITree.trigger O
          (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») O
            (coreE.IO (O := I) (I := O) fn arg)) ;;
        k_t ret))
      (iprop(∀ (ret : O),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR
          true true (k_s ret) (k_t ret))) := by
  change WSimStepBoth
    (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
      (msim_io_src (O := O) (I := I) (fn := fn) (varg := arg) k_s)
      (msim_io_tgt (O := O) (I := I) (fn := fn) (varg := arg) k_t)) _
  infer_instance

instance wsimStepBoth_gettid
    (k_src : EventNat.{g} → itree (crisE.{g} «Σ») R_s)
    (k_tgt : EventNat.{g} → itree (crisE.{g} «Σ») R_t) :
    WSimStepBoth
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_gettid_src k_src) (msim_gettid_tgt k_tgt))
      (iprop(∀ (tid : EventNat.{g}),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR
          true true (k_src tid) (k_tgt tid))) where
  proof := by
    exact wsim_gettid (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       k_src k_tgt

instance wsimStepBoth_yield (tid : Nat)
    (k_src : EventUnit.{g} → itree (crisE.{g} «Σ») R_s)
    (k_tgt : EventUnit.{g} → itree (crisE.{g} «Σ») R_t) :
    WSimStepBoth
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_yield_src tid k_src) (msim_yield_tgt tid k_tgt))
      (iprop(Ist ∗ (Ist -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR
          true true (k_src PUnit.unit) (k_tgt PUnit.unit)))) where
  proof := by
    exact wsim_yield (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt) tid k_src k_tgt

instance wsimStepBoth_spawn (fn : String) (arg : Any.t.{g})
    (k_src : EventNat.{g} → itree (crisE.{g} «Σ») R_s)
    (k_tgt : EventNat.{g} → itree (crisE.{g} «Σ») R_t) :
    WSimStepBoth
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_spawn_src (fn := fn) (varg := arg) k_src)
        (msim_spawn_tgt (fn := fn) (varg := arg) k_tgt))
      (iprop(∀ (tid : EventNat.{g}),
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR
          true true (k_src tid) (k_tgt tid))) where
  proof := by
    exact wsim_spawn (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       fn arg k_src k_tgt

instance wsimForceT_ru_tgt_simple {X : Type u}
    (pre post : X → iProp «Σ»)
    (k_tgt : Unit → itree (crisE.{g} «Σ») R_t) :
    WSimForceT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s)
        (u <- RealUpdate.{g} («Σ» := «Σ») (idx_to_rel pre post) ;;
        k_tgt u))
      (iprop(∃ (x : X), pre x ∗
        (post x -∗
          wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR
            ps true (i_s) (k_tgt ())))) where
  proof := by
    exact wsim_ru_tgt_simple (Γ := Γ) (α := α) (β := β) (fl_s := fl_s)
      (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t) (Ep := Ep)
      (g := g) (RR := RR) (ps := ps) (pt := pt)       pre post i_s k_tgt

instance (priority := default - 10) wsimForceT_ru_tgt_simple_general
    (pp : iProp «Σ» → iProp «Σ» → Prop)
    (k_tgt : Unit → itree (crisE.{g} «Σ») R_t) :
    WSimForceT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (i_s)
        (u <- RealUpdate.{g} («Σ» := «Σ») pp ;; k_tgt u))
      (iprop(∃ pre post : iProp «Σ», ⌜pp pre post⌝ ∗ pre ∗
        (post -∗
          wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR
            ps true (i_s) (k_tgt ())))) where
  proof := by
    exact wsim_ru_tgt_simple_general (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
      (Ep := Ep) (g := g) (RR := RR) (ps := ps) (pt := pt)
      pp i_s k_tgt

end WSimStepInstances

structure WsimGoalParts where
  gamma? : Option Expr
  alpha? : Option Expr
  beta? : Option Expr
  srcProg : Expr
  tgtProg : Expr

def findArgByTypeHead? (args : Array Expr) (head : Name) : MetaM (Option Expr) := do
  for arg in args do
    let ty ← whnf (← inferType arg)
    if ty.consumeMData.getAppFn.constName? == some head then
      return some arg
  return none

meta def getWsimGoalParts : TacticM WsimGoalParts := do
  let (_, irisGoal) ← Iris.ProofMode.startProofMode (← getMainGoal)
  let goal ← instantiateMVars irisGoal.goal
  let goal := goal.consumeMData
  unless goal.getAppFn.constName? == some ``wsim || goal.getAppFn.constName? == some ``wsim_def do
    throwError "WTactics: goal is not a `wsim` proof-mode entailment"
  let args := goal.getAppArgs
  if h : args.size < 2 then
    throwError "WTactics: unexpected `wsim` argument shape"
  let srcProg := args[args.size - 2]!
  let tgtProg := args[args.size - 1]!
  let gamma? ← findArgByTypeHead? args ``HRA
  let alpha? ← findArgByTypeHead? args ``GAT.t
  let beta? ← findArgByTypeHead? args ``GATIntp.t
  pure { gamma?, alpha?, beta?, srcProg, tgtProg }

meta def getWBindContinuation? (prog : Expr) : TacticM (Option Expr) := do
  let prog ← exposeReducibleHeadUntil [``itreeS.ITree.bind] prog
  unless prog.consumeMData.getAppFn.constName? == some ``itreeS.ITree.bind do
    return none
  return lastArg? prog

/- Rocq's `simpl` exposes a bare `Vis` after reducing `trigger` followed by
`Ret`.  The WSim rules use the event continuation in exactly the same way as
the continuation of the unreduced bind, so accept both normal forms. -/
meta def getWEventContinuation? (prog : Expr) : TacticM (Option Expr) := do
  if let some k ← getWBindContinuation? prog then
    return some k
  let prog := prog.consumeMData
  let head := prog.getAppFn.constName?
  if head == some ``itreeS.vis || head == some ``Vis then
    return lastArg? prog
  let prog ← exposeReducibleHeadUntil [``itreeS.vis, ``Vis] prog
  let head := prog.consumeMData.getAppFn.constName?
  unless head == some ``itreeS.vis || head == some ``Vis do
    return none
  return lastArg? prog

meta def wContinuationLooksLikeFSpec (k : Expr) : TacticM Bool := do
  let kType ← whnf (← inferType k)
  let .forallE _ domain _ _ := kType | return false
  return containsConst ``FSpec domain && containsConst ``fspec_to_rel domain

meta def wExprToTermSyntax (e : Expr) : TacticM (TSyntax `term) :=
  return ⟨← Term.exprToSyntax e⟩

def parseWsimBindProg? (prog : Expr) :
    Option (Expr × Expr × Expr × Expr × Expr) := do
  let prog := prog.consumeMData
  unless prog.getAppFn.constName? == some ``itreeS.ITree.bind do
    none
  let args := prog.getAppArgs
  guard (args.size == 5)
  some (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!)

theorem wsim_bind_src_ret_ibot.{g,rs,rt,qs,qt}
    {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α} [subHG Γ «Σ»] [invGS Γ «Σ» α]
    [stateGS «Σ»]
    {fl_s : GMap fname (Option (fbody.{g} «Σ»))}
    {fl_t : GMap fname (Option (fbody.{g} «Σ»))}
    {Ist : iProp «Σ»} {Ep : CoPset × CoPset}
    {Rs : Type rs} {Rt : Type rt} {Qs : Type qs} {Qt : Type qt}
    {RR : retr_type.{g,rs,rt} «Σ» Rs Rt}
    {QQ : retr_type.{g,qs,qt} «Σ» Qs Qt}
    {ps pt : Bool}
    (srcRet : Qs)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Qt)
    (k_tgt : Qt → itree (crisE.{g} «Σ») Rt) :
    iprop(wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep
        (ibot («Σ» := «Σ»)) Qs Qt QQ ps pt
        (Ret (E := crisE.{g} «Σ») srcRet) i_tgt ∗
      (∀ r_src r_tgt, QQ r_src r_tgt -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          ((∅, ∅) : CoPset × CoPset) (ibot («Σ» := «Σ»))
          Rs Rt RR false false i_src (k_tgt r_tgt))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep
      (ibot («Σ» := «Σ»)) Rs Rt RR ps pt
      i_src (r_tgt <- i_tgt ;; k_tgt r_tgt) := by
  simpa only [itreeS.bind_ret_l] using
    (wsim_bind_ibot (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := Rs) (R_t := Rt)
      (Ep := Ep) (RR := RR) (ps := ps) (pt := pt)
      (QQ := QQ) (i_s := Ret (E := crisE.{g} «Σ») srcRet) (i_t := i_tgt)
      (k_s := fun _ => i_src) (k_t := k_tgt))

def parseBIEntails? (ty : Expr) : Option (Expr × Expr) := do
  let ty := ty.consumeMData
  unless ty.getAppFn.constName? == some ``Iris.BI.BIBase.Entails do
    none
  let args := ty.getAppArgs
  guard (args.size >= 2)
  some (args[args.size - 2]!, args[args.size - 1]!)

meta def applyWsimEntailsRule (mvar : MVarId)
    (irisGoal : Iris.ProofMode.IrisGoal) (rule : Expr) :
    Iris.ProofMode.ProofModeM Unit := do
  let rule ← instantiateMVars rule
  let ruleTy ← instantiateMVars (← inferType rule)
  let some (premise, conclusion) := parseBIEntails? ruleTy | do
    let ruleTyWhnf ← whnf ruleTy
    throwError "_wbind_apply: constructed rule is not an entailment:\
      \nraw:{indentExpr ruleTy}\nwhnf:{indentExpr ruleTyWhnf}"
  unless (← isDefEq conclusion irisGoal.goal) do
    throwError
      "_wbind_apply: `wsim_bind` conclusion does not match the current goal\
      \nconclusion:{indentExpr conclusion}\ncurrent:{indentExpr irisGoal.goal}"
  let premiseProof ← Iris.ProofMode.addBIGoal irisGoal.hyps premise
  let proof ← mkAppM ``Iris.BI.BIBase.Entails.trans #[premiseProof, rule]
  mvar.assign proof

elab "_wbind_apply " QQStx:term : tactic => do
  Iris.ProofMode.ProofModeM.runTactic `_wbind_apply fun mvar irisGoal => do
    let goal ← instantiateMVars irisGoal.goal
    let goal := goal.consumeMData
    unless goal.getAppFn.constName? == some ``wsim ||
        goal.getAppFn.constName? == some ``wsim_def do
      throwError "_wbind_apply: goal is not a `wsim` proof-mode entailment"
    let args := goal.getAppArgs
    unless args.size >= 12 do
      throwError "_wbind_apply: unexpected `wsim` argument shape"
    let base := args.size - 12
    let fl_s := args[base]!
    let fl_t := args[base + 1]!
    let Ist := args[base + 2]!
    let Ep := args[base + 3]!
    let g := args[base + 4]!
    let R_s := args[base + 5]!
    let R_t := args[base + 6]!
    let RR := args[base + 7]!
    let ps := args[base + 8]!
    let pt := args[base + 9]!
    let srcProg := args[base + 10]!
    let tgtProg := args[base + 11]!
    let some (_, Qs, _, i_s, k_src) := parseWsimBindProg? srcProg |
      throwError "_wbind_apply: source program is not an `ITree.bind`"
    let some (_, Qt, _, i_t, k_tgt) := parseWsimBindProg? tgtProg |
      throwError "_wbind_apply: target program is not an `ITree.bind`"
    let some gamma ← findArgByTypeHead? args ``HRA |
      throwError "_wbind_apply: could not recover the ambient `HRA` argument"
    let some sigma ← findArgByTypeHead? args ``GRA |
      throwError "_wbind_apply: could not recover the ambient `GRA` argument"
    let some alphaArg ← findArgByTypeHead? args ``GAT.t |
      throwError "_wbind_apply: could not recover the ambient `GAT.t` argument"
    let some betaArg ← findArgByTypeHead? args ``GATIntp.t |
      throwError "_wbind_apply: could not recover the ambient `GATIntp.t` argument"
    let expectedQQ ← mkAppM ``retr_type #[sigma, Qs, Qt]
    let QQ ← mvar.withContext do
      instantiateMVars (← elabTerm QQStx (some expectedQQ))
    let rule ←
      if g.consumeMData.getAppFn.constName? == some ``ibot then
        mkAppOptM ``wsim_bind_ibot
          #[some gamma, some sigma, some alphaArg, some betaArg,
            none, none, none,
            some fl_s, some fl_t, some Ist, some R_s, some R_t, some Ep,
            some RR, some ps, some pt, some Qs, some Qt,
            some QQ, some i_s, some i_t, some k_src, some k_tgt]
      else
        mkAppOptM ``wsim_bind
          #[some gamma, some sigma, some alphaArg, some betaArg,
            none, none, none,
            some fl_s, some fl_t, some Ist, some R_s, some R_t, some Ep, some g,
            some RR, some ps, some pt, some Qs, some Qt,
            some QQ, some i_s, some i_t, some k_src, some k_tgt]
    applyWsimEntailsRule mvar irisGoal rule

def wlooksLikeFSpec (e : Expr) : Bool :=
  containsConst ``FSpec e || containsConst ``fspec_to_rel e

partial def wContainsConstDeep (name : Name) (e : Expr) : Bool :=
  let e := e.consumeMData
  hasHead e name ||
    match e with
    | .app f a => wContainsConstDeep name f || wContainsConstDeep name a
    | .lam _ ty body _ => wContainsConstDeep name ty || wContainsConstDeep name body
    | .forallE _ ty body _ => wContainsConstDeep name ty || wContainsConstDeep name body
    | .letE _ ty val body _ =>
        wContainsConstDeep name ty || wContainsConstDeep name val || wContainsConstDeep name body
    | .proj _ _ body => wContainsConstDeep name body
    | .mdata _ body => wContainsConstDeep name body
    | _ => false

def wlooksLikeFSpecDeep (e : Expr) : Bool :=
  wContainsConstDeep ``FSpec e || wContainsConstDeep ``fspec_to_rel e

def wUserIdent (name : String) : TSyntax `ident :=
  mkIdent (Name.mkSimple name)

def isWMsimPropHead (name : Name) : Bool :=
  name == ``msim_assume_src || name == ``msim_assume_tgt ||
  name == ``msim_guarantee_src || name == ``msim_guarantee_tgt

def isWAgPropHead (name : Name) : Bool :=
  name == ``agE.Assume || name == ``agE.Guarantee

def isWSModTrPropHead (name : Name) : Bool :=
  name == ``SModTr.triggerAssume || name == ``SModTr.triggerGuarantee

def immediateWPropArg? (e : Expr) : Option Expr := do
  let e := e.consumeMData
  let name ← e.getAppFn.constName?
  let args := e.getAppArgs
  if isWMsimPropHead name then
    if h : args.size >= 2 then
      return args[args.size - 2]!
    else
      none
  else if isWAgPropHead name then
    if h : args.size >= 1 then
      return args[args.size - 1]!
    else
      none
  else if isWSModTrPropHead name then
    if h : args.size >= 1 then
      return args[args.size - 1]!
    else
      none
  else
    none

partial def findWPropArg? (e : Expr) : MetaM (Option Expr) := do
  let e ← instantiateMVars e
  let e := e.consumeMData
  if let some P := immediateWPropArg? e then
    return some P
  let args := e.getAppArgs
  for arg in args do
    if let some P ← findWPropArg? arg then
      return some P
  return none

def mkWPTy (parts : WsimGoalParts) (P : Expr) : MetaM Expr := do
  match parts.gamma?, parts.alpha?, parts.beta? with
  | some gamma, some alpha, some beta =>
      mkAppOptM ``«WP» #[some gamma, none, some alpha, some beta, none, none, some P]
  | _, _, _ =>
      mkAppM ``«WP» #[P]

def hasWPInstance? (parts : WsimGoalParts) (prog : Expr) : MetaM Bool := do
  let some P ← findWPropArg? prog | return false
  try
    let wpTy ← mkWPTy parts P
    let some _ ← synthInstance? wpTy | return false
    return true
  catch _ =>
    return false

meta def evalWTactic (stx : Syntax) : TacticM Unit :=
  evalTactic stx

def wHeadBindHasExposedEvent (e : Expr) : Bool :=
  let e := e.consumeMData
  hasHead e ``ITree.bind && (penultimateArg? e).any fun i =>
    let i := i.consumeMData
    hasHead i ``itreeS.trigger || hasHead i ``ITree.trigger ||
      hasHead i ``itreeS.vis || hasHead i ``Vis

def wSandboxHasExposedEvent (e : Expr) : Bool :=
  let e := e.consumeMData
  hasHead e ``SB.sandbox && (lastArg? e).any fun itr =>
    let itr := itr.consumeMData
    hasHead itr ``itreeS.trigger || hasHead itr ``ITree.trigger ||
      hasHead itr ``itreeS.vis || hasHead itr ``Vis

def wHeadBindHasSandboxedExposedEvent (e : Expr) : Bool :=
  let e := e.consumeMData
  hasHead e ``ITree.bind &&
    (penultimateArg? e).any wSandboxHasExposedEvent

theorem wSandboxVisPass_eq
    {«Σ» : GRA.{g+1}} {X : Type (g+1)} {R : Type r}
    (msk : emask.{g} «Σ») (ev : crisE.{g} «Σ» X)
    (k : X → itree (crisE.{g} «Σ») R) [h : CMaskPass msk ev] :
    SB.sandbox msk (Vis ev k) =
      Vis ev (fun x => SB.sandbox msk (k x)) := by
  rw [SBRed.vis, h.eq]
  rfl

theorem wSandboxVisRetPass_eq
    {«Σ» : GRA.{g+1}} {X : Type (g+1)}
    (msk : emask.{g} «Σ») (ev : crisE.{g} «Σ» X)
    [h : CMaskPass msk ev] :
    SB.sandbox msk (Vis ev (fun x => Ret x)) =
      Vis ev (fun x => Ret x) := by
  rw [wSandboxVisPass_eq]
  simp only [SBRed.ret]

theorem wBindTrigger_eq_vis
    {E : iEvent.{g}} {X : Type (g+1)} {R : Type r} (ev : E X)
    (k : X → itree E R) :
    (x <- ITree.trigger X ev ;; k x) = Vis ev k := by
  unfold ITree.trigger
  rw [itreeS.bind_vis]
  simp only [itreeS.bind_ret_l]

elab "_wrewrite_s" "(" tac:Lean.Parser.Tactic.tacticSeq ")" : tactic => do
  let goals ← getUnsolvedGoals
  let main :: rest := goals | throwError "_wrewrite_s: no goals"
  let (pmGoal, irisGoal) ← Iris.ProofMode.startProofMode main
  pmGoal.withContext do
    let goal ← instantiateMVars irisGoal.goal
    let (srcIdx, _) ← cNormSimArgIndices goal
    let simArgs := goal.consumeMData.getAppArgs
    let oldProg := simArgs[srcIdx]!
    let progTy ← inferType oldProg
    let newProg ← mkFreshExprMVar progTy
    let eqTy ← mkEq oldProg newProg
    let eqProof ← mkFreshExprSyntheticOpaqueMVar eqTy (← pmGoal.getTag)
    let rwGoals ← Lean.Elab.Tactic.run eqProof.mvarId! do
      evalSeq tac
      unless (← getUnsolvedGoals).isEmpty do
        try evalTac (← `(tactic| rfl)) catch _ => pure ()
    unless rwGoals.isEmpty do
      match rwGoals with
      | rwGoal :: _ =>
          let target ← rwGoal.getType
          throwError "_wrewrite_s: source rewrite did not close:{indentExpr target}"
      | [] =>
          throwError "_wrewrite_s: source rewrite did not close"
    let newProg ← instantiateMVars newProg
    let eqProof ← instantiateMVars eqProof
    let newGoal := cNormReplaceSimArg goal srcIdx newProg
    let mainProof ← mkFreshExprSyntheticOpaqueMVar
      (Iris.ProofMode.IrisGoal.toExpr { irisGoal with goal := newGoal }) (← pmGoal.getTag)
    let phi ← withLocalDeclD `itr progTy fun itr => do
      let goal' := cNormReplaceSimArg goal srcIdx itr
      mkLambdaFVars #[itr] goal'
    let proof ← mkAppM ``cNorm_entails_replace #[phi, eqProof, mainProof]
    pmGoal.assign proof
    replaceMainGoal (mainProof.mvarId! :: rest)

elab "_wrewrite_t" "(" tac:Lean.Parser.Tactic.tacticSeq ")" : tactic => do
  let goals ← getUnsolvedGoals
  let main :: rest := goals | throwError "_wrewrite_t: no goals"
  let (pmGoal, irisGoal) ← Iris.ProofMode.startProofMode main
  pmGoal.withContext do
    let goal ← instantiateMVars irisGoal.goal
    let (_, tgtIdx) ← cNormSimArgIndices goal
    let simArgs := goal.consumeMData.getAppArgs
    let oldProg := simArgs[tgtIdx]!
    let progTy ← inferType oldProg
    let newProg ← mkFreshExprMVar progTy
    let eqTy ← mkEq oldProg newProg
    let eqProof ← mkFreshExprSyntheticOpaqueMVar eqTy (← pmGoal.getTag)
    let rwGoals ← Lean.Elab.Tactic.run eqProof.mvarId! do
      evalSeq tac
      unless (← getUnsolvedGoals).isEmpty do
        try evalTac (← `(tactic| rfl)) catch _ => pure ()
    unless rwGoals.isEmpty do
      match rwGoals with
      | rwGoal :: _ =>
          let target ← rwGoal.getType
          throwError "_wrewrite_t: target rewrite did not close:{indentExpr target}"
      | [] =>
          throwError "_wrewrite_t: target rewrite did not close"
    let newProg ← instantiateMVars newProg
    let eqProof ← instantiateMVars eqProof
    let newGoal := cNormReplaceSimArg goal tgtIdx newProg
    let mainProof ← mkFreshExprSyntheticOpaqueMVar
      (Iris.ProofMode.IrisGoal.toExpr { irisGoal with goal := newGoal }) (← pmGoal.getTag)
    let phi ← withLocalDeclD `itr progTy fun itr => do
      let goal' := cNormReplaceSimArg goal tgtIdx itr
      mkLambdaFVars #[itr] goal'
    let proof ← mkAppM ``cNorm_entails_replace #[phi, eqProof, mainProof]
    pmGoal.assign proof
    replaceMainGoal (mainProof.mvarId! :: rest)

meta def wPrepareRawSource : TacticM WsimGoalParts := do
  let mut parts ← getWsimGoalParts
  for _ in [0:4] do
    if wHeadBindHasExposedEvent parts.srcProg then
      break
    if wHeadBindHasSandboxedExposedEvent parts.srcProg then
      if containsConst ``SModTr.omask_check parts.srcProg then
        evalWTactic (← `(tactic|
          _wrewrite_s (simp only [SModTr.omask_check, eq_self, ite_true])))
        parts ← getWsimGoalParts
      evalWTactic (← `(tactic|
        _wrewrite_s (first
          | rw [CRIS.wSandboxVisRetPass_eq]
          | rw [CRIS.wSandboxVisPass_eq])))
      parts ← getWsimGoalParts
      continue
    let before := parts.srcProg.consumeMData
    let saved ← saveState
    try
      evalWTactic (← `(tactic| cNormS))
      let normalized ← getWsimGoalParts
      if normalized.srcProg.consumeMData != before then
        parts := normalized
        continue
      saved.restore
    catch _ =>
      saved.restore
    let saved ← saveState
    try
      evalWTactic (← `(tactic| rw [CMaskPass.eq]; simp only))
      parts ← getWsimGoalParts
    catch _ =>
      saved.restore
      let saved ← saveState
      try
        evalWTactic (← `(tactic|
          simp only [msk_scp, msk_true, msk_real, SB.msk_default,
            subevent_ag_cris_eq, subevent_call_cris_eq,
            subevent_pg_cris_eq, subevent_core_cris_eq,
            Bool.or_eq_true, Bool.true_or, Bool.or_true, Bool.false_or,
            Bool.or_false, Bool.and_eq_true, Bool.true_and, Bool.and_true,
            Bool.false_and, Bool.and_false, ite_true, ite_false]))
        parts ← getWsimGoalParts
      catch _ =>
        saved.restore
        break
  if (← getWBindContinuation? parts.srcProg).isNone &&
      (← getWEventContinuation? parts.srcProg).isSome then
    evalWTactic (← `(tactic|
      _wrewrite_s (rw [← CRIS.wBindTrigger_eq_vis])))
    parts ← getWsimGoalParts
  return parts

meta def wPrepareRawTarget : TacticM WsimGoalParts := do
  let mut parts ← getWsimGoalParts
  for _ in [0:4] do
    if wHeadBindHasExposedEvent parts.tgtProg then
      break
    if wHeadBindHasSandboxedExposedEvent parts.tgtProg then
      if containsConst ``SModTr.omask_check parts.tgtProg then
        evalWTactic (← `(tactic|
          _wrewrite_t (simp only [SModTr.omask_check, eq_self, ite_true])))
        parts ← getWsimGoalParts
      evalWTactic (← `(tactic|
        _wrewrite_t (first
          | rw [CRIS.wSandboxVisRetPass_eq]
          | rw [CRIS.wSandboxVisPass_eq])))
      parts ← getWsimGoalParts
      continue
    let before := parts.tgtProg.consumeMData
    let saved ← saveState
    try
      evalWTactic (← `(tactic| cNormT))
      let normalized ← getWsimGoalParts
      if normalized.tgtProg.consumeMData != before then
        parts := normalized
        continue
      saved.restore
    catch _ =>
      saved.restore
    let saved ← saveState
    try
      evalWTactic (← `(tactic| rw [CMaskPass.eq]; simp only))
      parts ← getWsimGoalParts
    catch _ =>
      saved.restore
      let saved ← saveState
      try
        evalWTactic (← `(tactic|
          simp only [msk_scp, msk_true, msk_real, SB.msk_default,
            subevent_ag_cris_eq, subevent_call_cris_eq,
            subevent_pg_cris_eq, subevent_core_cris_eq,
            Bool.or_eq_true, Bool.true_or, Bool.or_true, Bool.false_or,
            Bool.or_false, Bool.and_eq_true, Bool.true_and, Bool.and_true,
            Bool.false_and, Bool.and_false, ite_true, ite_false]))
        parts ← getWsimGoalParts
      catch _ =>
        saved.restore
        break
  if (← getWBindContinuation? parts.tgtProg).isNone &&
      (← getWEventContinuation? parts.tgtProg).isSome then
    evalWTactic (← `(tactic|
      _wrewrite_t (rw [← CRIS.wBindTrigger_eq_vis])))
    parts ← getWsimGoalParts
  return parts

def wExposedEvent (eventName : Name) (e : Expr) : Bool :=
  let e := e.consumeMData
  containsConst eventName e &&
    (hasHead e ``itreeS.trigger || hasHead e ``ITree.trigger ||
      hasHead e ``itreeS.vis || hasHead e ``Vis)

def wHeadBindEvent (eventName : Name) (e : Expr) : Bool :=
  let e := e.consumeMData
  hasHead e ``ITree.bind && (penultimateArg? e).any (wExposedEvent eventName)

def wHeadBindProgram (programName : Name) (e : Expr) : Bool :=
  let e := e.consumeMData
  hasHead e ``ITree.bind && (penultimateArg? e).any fun prog =>
    hasHead prog.consumeMData programName

def wHeadBindMSimChoose (e : Expr) : Bool :=
  let e := e.consumeMData
  hasHead e ``ITree.bind &&
    (penultimateArg? e).any fun i =>
      hasHeadOrContains i ``msim_choose_src || hasHeadOrContains i ``msim_choose_tgt

def wHeadBindMaskedEvent (eventName : Name) (e : Expr) : Bool :=
  let e := e.consumeMData
  hasHead e ``ITree.bind && (penultimateArg? e).any (containsConst eventName)

def wMaskedThenEvent (eventName : Name) (e : Expr) : Bool :=
  let e := e.consumeMData
  (hasHead e ``ite || hasHead e ``dite) && (penultimateArg? e).any (containsConst eventName)

def wHeadBindMaskedThenEvent (eventName : Name) (e : Expr) : Bool :=
  let e := e.consumeMData
  hasHead e ``ITree.bind && (penultimateArg? e).any (wMaskedThenEvent eventName)

def wSandboxedChooseTgt (e : Expr) : Bool :=
  let e := e.consumeMData
  hasHead e ``SB.sandbox && (lastArg? e).any (fun itr => hasHead itr ``msim_choose_tgt)

def wHeadSandboxedChooseTgt (e : Expr) : Bool :=
  let e := e.consumeMData
  hasHead e ``ITree.bind && (penultimateArg? e).any wSandboxedChooseTgt

def wHeadChoose (e : Expr) : Bool :=
  hasHead e ``msim_choose_src || hasHead e ``msim_choose_tgt ||
    wHeadBindEvent ``coreE.Choose e || wHeadBindMSimChoose e ||
    wHeadBindMaskedEvent ``coreE.Choose e ||
    wHeadSandboxedChooseTgt e

def wExposedTake (e : Expr) : Bool :=
  let e := e.consumeMData
  hasHead e ``msim_take_src || hasHead e ``msim_take_tgt || wExposedEvent ``coreE.Take e

def wSandboxedTake (e : Expr) : Bool :=
  let e := e.consumeMData
  hasHead e ``SB.sandbox && (lastArg? e).any wExposedTake

def wHeadTake (e : Expr) : Bool :=
  let e := e.consumeMData
  hasHead e ``msim_take_src || hasHead e ``msim_take_tgt ||
    wHeadBindEvent ``coreE.Take e || wHeadBindMaskedThenEvent ``coreE.Take e ||
    wSandboxedTake e ||
    (hasHead e ``ITree.bind && (penultimateArg? e).any wSandboxedTake)

elab "_wtry_simp" : tactic => do
  if (← getUnsolvedGoals).isEmpty then
    return
  try
    evalWTactic (← `(tactic| simp only [WP_space, WP_remainder, WP_refl,
      Iris.Std.LawfulSet.union_empty_left, Iris.Std.LawfulSet.diff_empty]))
  catch _ =>
    pure ()

elab "_wtry_iexists" : tactic => do
  if (← getUnsolvedGoals).isEmpty then
    return
  let (_, irisGoal) ← Iris.ProofMode.startProofMode (← getMainGoal)
  let goal ← instantiateMVars irisGoal.goal
  if hasHead goal ``Iris.BI.BIBase.exists then
    evalWTactic (← `(tactic| iexists _))
  else
    pure ()

elab "_wset_solver_one" : tactic => do
  let goals ← getGoals
  match goals with
  | [] => throwError "No goals to be solved"
  | goal :: rest =>
      try
        setGoals [goal]
        evalWTactic (← `(tactic| set_solver))
        let newGoals ← getGoals
        setGoals (newGoals ++ rest)
      catch ex =>
        setGoals goals
        throw ex

/-! ## Map/state helper tactics -/

partial def is_key_in (k m : Expr) : MetaM Bool := do
  let m := m.consumeMData
  -- Coq: | {[ ?k1 := _ ]} => tryif (unify k k1) then idtac else fail
  if hasHead m ``Iris.Std.PartialMap.singleton then
    let args := m.getAppArgs
    if args.size >= 2 then
      return (← isDefEq k args[args.size - 2]!)
  -- Coq: | <[ ?k1 := _ ]> ?rest => tryif (unify k k1) then idtac else is_key_in k rest
  if hasHead m ``Iris.Std.insert || hasHead m ``Iris.Std.PartialMap.insert then
    let args := m.getAppArgs
    if args.size >= 3 then
      if (← isDefEq k args[args.size - 2]!) then
        return true
      else
        return (← is_key_in k args[args.size - 3]!)
  -- Coq: | union_with _ ?l ?r => first [ is_key_in k l | is_key_in k r ]
  if hasHead m ``union_with_uwnd then
    let args := m.getAppArgs
    if args.size >= 2 then
      return (← is_key_in k args[args.size - 2]!) || (← is_key_in k args[args.size - 1]!)
  -- Coq: | _ => fail
  return false

elab "solve_map_lookup_symbolic " nod:ident : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  -- Coq: | [ |- union_with ?f ?l ?r !! ?k = _ ] => ...
  if containsConst ``union_with_uwnd target then
    evalWTactic (← `(tactic|
      (first
       | apply lookup_union_with_l <;> try assumption
       | apply lookup_union_with_r <;> try assumption
       | simp only [lookup_union_with_uwnd, Iris.Std.lookup_insert, Iris.Std.lookup_empty])) )
  -- Coq: | [ |- <[ ?k' := ?v ]> ?m !! ?k = _ ] => ...
  else if containsConst ``Iris.Std.insert target then
    evalWTactic (← `(tactic|
      (first
       | rw [Iris.Std.lookup_insert]
       | rw [Iris.Std.lookup_insert_ne] <;> try intro <;> try contradiction
       | simp only [Iris.Std.lookup_insert, Iris.Std.lookup_empty])) )
  -- Coq: | [ |- {[ ?k' := ?v ]} !! ?k = _ ] => unify k' k; apply lookup_singleton
  else if containsConst ``Iris.Std.PartialMap.singleton target then
    evalWTactic (← `(tactic| first | apply Iris.Std.lookup_singleton | simp only))
  -- Coq: | |- ?A => fail
  else
    throwError "solve_map_lookup_symbolic: no symbolic map-lookup branch applies"

macro "state_lookup_simpl " _st:term:max _k:term:max _nod:ident : tactic =>
  `(tactic|
    (try
      (simp only [Iris.Std.lookup_insert, Iris.Std.lookup_empty,
        Iris.Std.lookup_singleton]
       try rw [Iris.Std.lookup_insert]
       try rw [Iris.Std.lookup_singleton])))

macro "state_insert_simpl " _k:term:max _v:term:max _nod:ident : tactic =>
  `(tactic|
    (try
      (simp only [Iris.Std.lookup_insert, Iris.Std.lookup_empty,
        Iris.Std.lookup_singleton])))

macro "simpl_set" : tactic =>
  `(tactic|
    (repeat
      (first
       -- Coq: | |- context [?X ∪ ∅] => rewrite (right_id_L ∅ _ X)
       | rw [Iris.Std.union_empty]
       -- Coq: | |- context [∅ ∪ ?X] => rewrite (left_id_L ∅ _ X)
       | rw [Iris.Std.empty_union]
       -- Coq: | |- context [?A ∖ ?A] => rewrite (difference_diag_L A)
       | rw [Iris.Std.LawfulSet.diff_all]
       -- Coq: | |- context [?A ∖ ?B ∪ ?B] => rewrite ...
       | simp only [Iris.Std.LawfulSet.union_empty_left,
           Iris.Std.LawfulSet.union_empty_right, Iris.Std.LawfulSet.diff_all]
       | set_solver)))

macro "_wsimpl_set_rewrite" : tactic =>
  `(tactic|
    (try simp only [Iris.Std.union_empty, Iris.Std.empty_union,
      Iris.Std.LawfulSet.union_empty_left, Iris.Std.LawfulSet.union_empty_right,
      Iris.Std.LawfulSet.diff_all]))

def wGoalLooksLikeCoPsetSubset : TacticM Bool := do
  let target ← whnf (← instantiateMVars (← getMainTarget))
  match target with
  | .forallE _ dom _ _ => isDefEq dom (mkConst ``Pos)
  | _ => return false

def wGoalLooksLikeEmaskCheckEq : TacticM Bool := do
  let target ← whnf (← instantiateMVars (← getMainTarget))
  match target.consumeMData with
  | .app (.app (.app (.const ``Eq _) _) lhs) rhs =>
      return containsConst ``SModTr.omask_check lhs || containsConst ``SModTr.omask_check rhs
  | _ => return false

elab "_wsolve_wp_space_subset" : tactic => do
  unless ← wGoalLooksLikeCoPsetSubset do
    throwError "_wsolve_wp_space_subset: goal is not a CoPset subset"
  evalWTactic (← `(tactic|
    (try simp only [WP_space, WP_refl]
     all_goals first
     | exact Iris.Std.LawfulSet.subset_refl
     | _wset_solver_one)))

elab "_wsolve_emask_check" : tactic => do
  unless ← wGoalLooksLikeEmaskCheckEq do
    throwError "_wsolve_emask_check: goal is not an event-mask check"
  evalWTactic (← `(tactic|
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

elab "_wsolve_wsim_tc_sideconds" : tactic => do
  let rec loop : Nat → TacticM Unit
    | 0 => pure ()
    | fuel + 1 => do
        if (← getUnsolvedGoals).isEmpty then
          return
        let saved ← saveState
        try
          evalWTactic (← `(tactic| _wsolve_wp_space_subset))
          loop fuel
        catch _ =>
          saved.restore
          let saved ← saveState
          try
            evalWTactic (← `(tactic| _wsolve_emask_check))
            loop fuel
          catch _ =>
            saved.restore
  loop 32

def wCurrentGoalHasHead (name : Name) : TacticM Bool := do
  let (_, irisGoal) ← Iris.ProofMode.startProofMode (← getMainGoal)
  let goal ← whnf (← instantiateMVars irisGoal.goal)
  return goal.consumeMData.getAppFn.constName? == some name

elab "_wintro_forall " name:ident : tactic => do
  if ← wCurrentGoalHasHead ``Iris.BI.BIBase.sForall then
    evalWTactic (← `(tactic| iintro %$name:ident))

elab "_wintro_wand " name:ident : tactic => do
  if ← wCurrentGoalHasHead ``Iris.BI.BIBase.wand then
    evalWTactic (← `(tactic| iintro $name:ident))

/- `cNormS`/`cNormT` faithfully expose Rocq's polymorphic `trigger` binds.
Typeclass search intentionally does not unfold ordinary transparent Lean
definitions, so recover the already visible bind continuation for the four
polymorphic `Choose`/`Take` branches and apply the same WSim rules explicitly. -/
elab "_wstep_s_raw" : tactic => do
  let parts ← wPrepareRawSource
  if wHeadBindEvent ``coreE.Take parts.srcProg then
    let some k ← getWBindContinuation? parts.srcProg |
      throwError "_wstep_s_raw: source Take continuation is not exposed:{indentExpr parts.srcProg}"
    let isFSpec ← wContinuationLooksLikeFSpec k
    let k ← wExprToTermSyntax k
    if isFSpec then
      evalWTactic (← `(tactic| iapply (wsim_take_src_fspec (k_s := $k))))
    else
      evalWTactic (← `(tactic| iapply (wsim_take_src (k_s := $k))))
  else if wHeadBindEvent ``agE.Assume parts.srcProg then
    let some k ← getWEventContinuation? parts.srcProg |
      throwError "_wstep_s_raw: cannot recover the Assume continuation"
    let k ← wExprToTermSyntax k
    if ← hasWPInstance? parts parts.srcProg then
      evalWTactic (← `(tactic| iapply (wsim_assume_src_WP (k_s := $k))))
    else
      evalWTactic (← `(tactic| iapply (wsim_assume_src (k_s := $k))))
  else if wHeadBindEvent ``agE.AssumeRes parts.srcProg then
    let some k ← getWEventContinuation? parts.srcProg |
      throwError "_wstep_s_raw: cannot recover the AssumeRes continuation"
    let k ← wExprToTermSyntax k
    evalWTactic (← `(tactic| iapply (wsim_assume_res_src (k_s := $k))))
  else if wHeadBindProgram ``assume parts.srcProg then
    let some k ← getWBindContinuation? parts.srcProg |
      throwError "_wstep_s_raw: cannot recover the high-level Assume continuation"
    let k ← wExprToTermSyntax k
    evalWTactic (← `(tactic| iapply (wsim_asm_src (k_s := $k))))
  else
    throwError "_wstep_s_raw: no raw source step applies"

elab "_wstep_t_raw" : tactic => do
  let parts ← wPrepareRawTarget
  if wHeadBindEvent ``coreE.Choose parts.tgtProg then
    let some k ← getWBindContinuation? parts.tgtProg |
      throwError "_wstep_t_raw: target Choose continuation is not exposed"
    let isFSpec ← wContinuationLooksLikeFSpec k
    let k ← wExprToTermSyntax k
    if isFSpec then
      evalWTactic (← `(tactic| iapply (wsim_choose_tgt_fspec (k_t := $k))))
    else
      evalWTactic (← `(tactic| iapply (wsim_choose_tgt (k_t := $k))))
  else if wHeadBindEvent ``agE.Guarantee parts.tgtProg then
    let some k ← getWEventContinuation? parts.tgtProg |
      throwError "_wstep_t_raw: cannot recover the Guarantee continuation"
    let k ← wExprToTermSyntax k
    if ← hasWPInstance? parts parts.tgtProg then
      evalWTactic (← `(tactic| iapply (wsim_guarantee_tgt_WP (k_t := $k))))
    else
      evalWTactic (← `(tactic| iapply (wsim_guarantee_tgt (k_t := $k))))
  else if wHeadBindProgram ``guarantee parts.tgtProg then
    let some k ← getWBindContinuation? parts.tgtProg |
      throwError "_wstep_t_raw: cannot recover the high-level Guarantee continuation"
    let k ← wExprToTermSyntax k
    evalWTactic (← `(tactic| iapply (wsim_guar_tgt (k_t := $k))))
  else
    throwError "_wstep_t_raw: no raw target step applies"

elab "_wforce_s_raw" : tactic => do
  let parts ← wPrepareRawSource
  if wHeadBindEvent ``coreE.Choose parts.srcProg then
    let some k ← getWBindContinuation? parts.srcProg |
      throwError "_wforce_s_raw: source Choose continuation is not exposed"
    let isFSpec ← wContinuationLooksLikeFSpec k
    let k ← wExprToTermSyntax k
    if isFSpec then
      evalWTactic (← `(tactic| iapply (wsim_choose_src_fspec (k_s := $k))))
    else
      evalWTactic (← `(tactic| iapply (wsim_choose_src (k_s := $k))))
  else if wHeadBindEvent ``agE.Guarantee parts.srcProg then
    let some k ← getWEventContinuation? parts.srcProg |
      throwError "_wforce_s_raw: cannot recover the Guarantee continuation"
    let k ← wExprToTermSyntax k
    if ← hasWPInstance? parts parts.srcProg then
      evalWTactic (← `(tactic| iapply (wsim_guarantee_src_WP (k_s := $k))))
    else
      evalWTactic (← `(tactic| iapply (wsim_guarantee_src (k_s := $k))))
  else if wHeadBindProgram ``guarantee parts.srcProg then
    let some k ← getWBindContinuation? parts.srcProg |
      throwError "_wforce_s_raw: cannot recover the high-level Guarantee continuation"
    let k ← wExprToTermSyntax k
    evalWTactic (← `(tactic| iapply (wsim_guar_src (k_s := $k))))
  else
    throwError "_wforce_s_raw: no raw source force applies"

elab "_wforce_t_raw" : tactic => do
  let parts ← wPrepareRawTarget
  if wHeadBindEvent ``coreE.Take parts.tgtProg then
    let some k ← getWBindContinuation? parts.tgtProg |
      throwError "_wforce_t_raw: target Take continuation is not exposed"
    let isFSpec ← wContinuationLooksLikeFSpec k
    let k ← wExprToTermSyntax k
    if isFSpec then
      evalWTactic (← `(tactic| iapply (wsim_take_tgt_fspec (k_t := $k))))
    else
      evalWTactic (← `(tactic| iapply (wsim_take_tgt (k_t := $k))))
  else if wHeadBindEvent ``agE.Assume parts.tgtProg then
    let some k ← getWEventContinuation? parts.tgtProg |
      throwError "_wforce_t_raw: cannot recover the Assume continuation"
    let k ← wExprToTermSyntax k
    if ← hasWPInstance? parts parts.tgtProg then
      evalWTactic (← `(tactic| iapply (wsim_assume_tgt_WP (k_t := $k))))
    else
      evalWTactic (← `(tactic| iapply (wsim_assume_tgt (k_t := $k))))
  else if wHeadBindEvent ``agE.AssumeRes parts.tgtProg then
    let some k ← getWEventContinuation? parts.tgtProg |
      throwError "_wforce_t_raw: cannot recover the AssumeRes continuation"
    let k ← wExprToTermSyntax k
    evalWTactic (← `(tactic| iapply (wsim_assume_res_tgt (k_t := $k))))
  else if wHeadBindProgram ``assume parts.tgtProg then
    let some k ← getWBindContinuation? parts.tgtProg |
      throwError "_wforce_t_raw: cannot recover the high-level Assume continuation"
    let k ← wExprToTermSyntax k
    evalWTactic (← `(tactic| iapply (wsim_asm_tgt (k_t := $k))))
  else
    throwError "_wforce_t_raw: no raw target force applies"


macro "_wstep_s_select" : tactic =>
  `(tactic| first | _wstep_s_tc | (cNormS; first | _wstep_s_tc | _wstep_s_raw))

macro "_wstep_t_select" : tactic =>
  `(tactic| first | _wstep_t_tc | (cNormT; first | _wstep_t_tc | _wstep_t_raw))

macro "_wstep_select" : tactic =>
  `(tactic|
    first
    | _wstep_tc
    | (cNormS; _wstep_tc)
    | (cNormT; _wstep_tc)
    | (cNormS; cNormT; _wstep_tc))

macro "_wforce_s_select" : tactic =>
  `(tactic| first | _wforce_s_tc | (cNormS; first | _wforce_s_tc | _wforce_s_raw))

macro "_wforce_t_select" : tactic =>
  `(tactic| first | _wforce_t_tc | (cNormT; first | _wforce_t_tc | _wforce_t_raw))

/-! Finite-yield raw-trigger, `itree_up`, and `emask_check` normalization rules removed for the monomorphic CRIS tactic surface. -/

/-! ## Source stepping -/

macro "wstep_s" : tactic =>
  `(tactic|
    (_wstep_s_select
     _wsolve_wsim_tc_sideconds
     _wintro_forall _q
     _wintro_wand ASM
     _wtry_simp))

macro "wsteps_s" : tactic =>
  `(tactic|
    (repeat
       (_wstep_s_select
        _wsolve_wsim_tc_sideconds
        _wintro_forall _q
        _wintro_wand ASM
        _wtry_simp)))

/-! ## Target stepping -/

macro "wstep_t" : tactic =>
  `(tactic|
    (_wstep_t_select
     _wsolve_wsim_tc_sideconds
     _wintro_forall _q
     _wintro_wand GRT
     _wtry_simp))

macro "wsteps_t" : tactic =>
  `(tactic|
    (repeat
       (_wstep_t_select
        _wsolve_wsim_tc_sideconds
        _wintro_forall _q
        _wintro_wand GRT
        _wtry_simp)))

/-! ## Synchronized stepping -/

macro "wstep" " as " "(" name:rcasesPat ")" : tactic =>
  `(tactic|
    (_wstep_select
     _wsolve_wsim_tc_sideconds
     try iintro %$name))

macro "wstep" : tactic =>
  `(tactic| wstep as (_))

/-! ## Source forcing -/

macro "wforce_s" : tactic =>
  `(tactic|
    (_wforce_s_select
     _wsolve_wsim_tc_sideconds
     _wtry_simp
     _wtry_iexists))

syntax (name := wforce_s_arg) "wforce_s" colGt term : tactic

macro_rules
  | `(tactic| wforce_s $p:term) =>
      `(tactic|
        (_wforce_s_select
         _wsolve_wsim_tc_sideconds
         _wtry_simp
         iexists $p:term))

macro "wforces_s" : tactic =>
  `(tactic|
    (repeat
       (_wforce_s_select
        _wsolve_wsim_tc_sideconds
        _wtry_simp
        _wtry_iexists)))

/-! ## Target forcing -/

macro "wforce_t" : tactic =>
  `(tactic|
    (_wforce_t_select
     _wsolve_wsim_tc_sideconds
     _wtry_simp
     _wtry_iexists))

syntax (name := wforce_t_arg) "wforce_t" colGt term : tactic

macro_rules
  | `(tactic| wforce_t $p:term) =>
      `(tactic|
        (_wforce_t_select
         _wsolve_wsim_tc_sideconds
         _wtry_simp
         iexists $p:term))

macro "wforces_t" : tactic =>
  `(tactic|
    (repeat
       (_wforce_t_select
        _wsolve_wsim_tc_sideconds
        _wtry_simp
        _wtry_iexists)))

/-! ## Structural WSim wrappers -/

macro "winline_s" : tactic =>
  `(tactic|
    (cNormS
     iapply wsim_inline_src
     · try prove_inline_cond
     unfold_cris_defs
     cNormS))

syntax (name := winline_s_arg) "winline_s" colGt term : tactic

macro_rules
  | `(tactic| winline_s $p:term) =>
      `(tactic|
        (cNormS
         iapply wsim_inline_src (f_s := $p)
         · try prove_inline_cond
         unfold_cris_defs
         cNormS))

macro "winline_t" : tactic =>
  `(tactic|
    (cNormT
     iapply wsim_inline_tgt
     · try prove_inline_cond
     unfold_cris_defs
     cNormT))

syntax (name := winline_t_arg) "winline_t" colGt term : tactic

macro_rules
  | `(tactic| winline_t $p:term) =>
      `(tactic|
        (cNormT
         iapply wsim_inline_tgt (f_t := $p)
         · try prove_inline_cond
         unfold_cris_defs
         cNormT))

macro "wcall" "[" hs:ident* "]" " as " "("
    vret:rcasesPat ")" ist:ident : tactic =>
  `(tactic|
    ((cNormS; cNormT; iapply wsim_call)
     isplitl [$hs*]
     · try done
       try iassumption
       try iframe
       try done
     try iclear $ist:ident
     iintro %$vret $ist:ident
     cNormS
     cNormT))

macro "wspawn" " as " "(" ntid:rcasesPat ")" : tactic =>
  `(tactic|
    (cNormS
     cNormS
     cNormT
     cNormT
     first | iapply wsim_spawn | _wstep_tc
     iintro %$ntid
     cNormS
     cNormT))

macro "wyield" "[" hs:ident* "]" ist:ident : tactic =>
  `(tactic|
    ((cNormS; cNormT; first | iapply wsim_yield | _wstep_tc)
     isplitl [$hs*]
     · try done
       try iassumption
       try iframe
       try done
     try iclear $ist:ident
     iintro $ist:ident
     cNormS
     cNormT))

macro "wby_coind " h:ident : tactic =>
  `(tactic|
    (iapply wsim_progress
     iintro WINV
     iapply $h:ident
     try iassumption
     try iframe
     try done))

macro (priority := high) "wbind" RR:ident "[" hs:ident* "]" " as " "("
    r_s:rcasesPat r_t:rcasesPat ")" q:ident : tactic =>
  `(tactic|
    (_wbind_apply $RR:ident
     isplitl [$hs*]
     try iassumption
     try iframe
     try done
     try rotate_left
     try iclear $q:ident
     try iintro %$r_s %$r_t $q:ident
     try cNormS
     try cNormT
     try rotate_left))

macro "wbind" RR:term "[" hs:ident* "]" " as " "("
    r_s:rcasesPat r_t:rcasesPat ")" q:ident : tactic =>
  `(tactic|
    (_wbind_apply $RR:term
     isplitl [$hs*]
     try iassumption
     try iframe
     try done
     try rotate_left
     try iclear $q:ident
     try iintro %$r_s %$r_t $q:ident
     try cNormS
     try cNormT
     try rotate_left))

macro "wbind" RR:term " as " "("
    r_s:rcasesPat r_t:rcasesPat ")" q:ident : tactic =>
  `(tactic|
    (_wbind_apply $RR:term
     isplitl
     try iassumption
     try iframe
     try done
     try rotate_left
     try iclear $q:ident
     try iintro %$r_s %$r_t $q:ident
     try cNormS
     try cNormT
     try rotate_left))

macro "wIst " ist:ident " with " h:specPat : tactic =>
  `(tactic| ihave $ist:ident : Ist $$ $h:specPat)

end

end CRIS
