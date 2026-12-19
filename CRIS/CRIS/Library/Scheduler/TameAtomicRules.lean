/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Scheduler.TameAtomic
public import CRIS.IrisCompat.Std.NamespaceSolver
public import CRIS.Simulations.MSim.MaskTactics
public import CRIS.Simulations.MSim.LookupTactics
public meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS

open Iris Iris.Discrete BI Iris.Std Iris.ProofMode

/-!
# Target tame updates

Ports the accessor rules and proof-mode support of `library/scheduler/TameAtomic.v`.

* `atomic_acc` / `atomic_acc_simple` → `atomicAcc` / `atomicAccSimple`.
* `environments.envs_entails (Envs Γp Γs i)` → entailment from the
  proof-mode context, where Lean stores persistence on individual hypotheses.
* `iApply aacc_intro`, `iModIntro`, `iPoseProof` → `iapply aacc_intro`,
  `imodintro`, `ihave`.
* `ElimInv` → `ElimInvLarge` for arbitrary source and resource types, with
  an `ElimInv` instance for small indices and an `iinv` extension for both.
* `iStartProof`, `lazymatch goal` → `startProofMode`, inspect the resulting
  `Expr`. Each match commits to one branch, including when its body fails.
* `get_head` → `headName?` after contracting the beta redex left by `cNormT`.
  `tForceTProphUpdate` is a tactic elaborator hook for `TameAtomicProph`.
* `cNormS`, `cNormT`, `solve_msk`, `solve_ndisj`, `iAuIntro` retain their names.
  `by simpl_sp` → `simpl_sp` followed by `rfl`.
* `iFrame`, `iExists 0`, `rewrite atomic_acc_equiv_simple` → `iframe`,
  `iexists (0 : Nat)`, `iapply (atomic_acc_equiv_simple ...).mpr`.
* `notypeclasses refine` → `apply tac_tame_update_acc_hide_ist` with
  parameters inferred from the accessor. `done` uses reflexivity, truth or
  a local entailment. `iAaccIntro with ""` → `iAaccIntro with []`.
-/

noncomputable section

universe g
variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α]
variable {X_s X_t : Type (g+2)}

@[rocq_alias tame_update_acc_hide_ist]
theorem tame_update_acc_hide_ist
    (Ist : X_s → iProp «Σ») (αP_t : X_t → iProp «Σ») (Pas : iProp «Σ»)
    (αQ_t : X_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_s → X_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»)
    (HαQ_s : ∀ st ret_s, emp ⊢ αQ_s st ret_s)
    (n : Nat) (Ew Eo Ei : CoPset) :
    atomicAcc (Γ := Γ) (α := α) (β := β) n Ew Eo Ei
      (fun _ : PUnit => iprop(emp)) αP_t Pas αQ_t
      (fun _ _ => iprop(emp))
      (fun _ x_t ret_s ret_t => iprop(∀ st, Ist st -∗ Q st x_t ret_s ret_t)) ⊢
    atomicAcc (Γ := Γ) (α := α) (β := β) n Ew Eo Ei
      Ist αP_t Pas αQ_t αQ_s Q := by
  unfold atomicAcc
  iintro Hacc
  imod Hacc with Hacc
  imodintro
  iintro %st IST
  imod Hacc $$ %PUnit.unit [] with ⟨%x_t, HP, Hclose⟩
  · iemp_intro
  iapply own_bupd_intro
  iexists x_t
  iframe
  isplit
  · iintro HP
    ihave Habort := BI.and_elim_l $$ Hclose
    imod Habort $$ HP with ⟨_, HPas⟩
    imodintro
    iframe
  · iintro %ret_t HQ
    ihave Hcommit := BI.and_elim_r $$ Hclose
    imod Hcommit $$ HQ with ⟨%ret_s, _, Hcont⟩
    iapply own_bupd_intro
    iexists ret_s
    isplitl []
    · iapply HαQ_s
      iemp_intro
    · imod Hcont with Hcont
      imodintro
      iapply Hcont
      iexact IST

@[rocq_alias tac_tame_update_acc_hide_ist]
theorem tac_tame_update_acc_hide_ist
    (Δ : iProp «Σ»)
    (Ist : X_s → iProp «Σ») (αP_t : X_t → iProp «Σ») (Pas : iProp «Σ»)
    (αQ_t : X_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_s → X_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»)
    (HαQ_s : ∀ st ret_s, emp ⊢ αQ_s st ret_s)
    (n : Nat) (Ew Eo Ei : CoPset)
    (H : Entails' Δ (atomicAcc (Γ := Γ) (α := α) (β := β) n Ew Eo Ei
      (fun _ : PUnit => iprop(emp)) αP_t Pas αQ_t
      (fun _ _ => iprop(emp))
      (fun _ x_t ret_s ret_t => iprop(∀ st, Ist st -∗ Q st x_t ret_s ret_t)))) :
    Entails' Δ (atomicAcc (Γ := Γ) (α := α) (β := β) n Ew Eo Ei
      Ist αP_t Pas αQ_t αQ_s Q) :=
  BIBase.Entails.trans H (tame_update_acc_hide_ist Ist αP_t Pas αQ_t αQ_s Q HαQ_s n Ew Eo Ei)

/-- Access a fixed invariant assertion. The state parameters are already
applied in `Ist`. The accessor witness indexes the resources it exposes. -/
@[rocq_alias IstInvAccess]
class IstInvAccess {«Σ» : GRA.{g}} {X_a : outParam (Type _)}
    (Pinv Ist : iProp «Σ») (Pout Pclose : outParam (X_a → iProp «Σ»)) where
  ist_inv_acc : ⊢@{iProp «Σ»} iprop(Pinv -∗ Ist -∗ ∃ x, Pout x ∗ (Pclose x -∗ Ist))

export IstInvAccess (ist_inv_acc)

/-- The closing form of Iris's `ElimInv` for a fixed invariant, with
universe-polymorphic witnesses. In Iris, `ElimInv` restricts the witness to
`Type 0`. In a relational accessor the witness contains the source state
`X_s : Type (g+2)` as well as the invariant's resource index. -/
@[ipm_class]
class ElimInvLarge {PROP : Type _} [BI PROP] (φ : outParam Prop)
    (X : outParam (Type _)) (Pinv : PROP)
    (Pout Pclose : outParam (X → PROP))
    (Q : PROP) (Q' : outParam (X → PROP)) where
  elim_inv : φ → Pinv ∗ True ∗ (∀ x, Pout x ∗ Pclose x -∗ Q' x) ⊢ Q

variable {X_a : Type v}

@[rocq_alias elim_inv_ist_aacc]
instance (priority := high) elim_inv_ist_aacc
    (Pinv Ist : iProp «Σ») (Pout Pclose : X_a → iProp «Σ») [Persistent Pinv]
    [h : IstInvAccess Pinv Ist Pout Pclose]
    (n : Nat) (Ew Eo Ei : CoPset)
    (αP_t : X_t → iProp «Σ») (Pas : iProp «Σ»)
    (αQ_t : X_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_s → X_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ») :
    ElimInvLarge (Ei ⊆ Eo) (X_s × X_a) Pinv
      (fun sx => Pout sx.2)
      (fun sx => iprop(Pclose sx.2 -∗ Ist))
      (atomicAcc (Γ := Γ) (α := α) (β := β) n Ew Eo Ei
        (fun _ : X_s => Ist) αP_t Pas αQ_t αQ_s Q)
      (fun sx => iprop(∃ x_t, αP_t x_t ∗
        ((αP_t x_t =|n,Ew|={Eo}=∗ Ist ∗ Pas) ∧
         (∀ ret_t, αQ_t x_t ret_t o==∗
           ∃ ret_s, αQ_s sx.1 ret_s ∗
             =|n,Ew|={Eo}=> Q sx.1 x_t ret_s ret_t)))) where
  elim_inv HEi := by
    iintro ⟨#Hinv, _, Hcont⟩
    iapply (aacc_intro (Γ := Γ) (α := α) (β := β)
      n Ew Eo Ei (fun _ : X_s => Ist) αP_t Pas αQ_t αQ_s Q HEi)
    iintro %st IST
    iapply own_bupd_intro
    ihave ⟨%x, HP, Hclose⟩ := h.ist_inv_acc $$ Hinv IST
    iapply Hcont $$ %(st, x)
    iframe

@[rocq_alias elim_inv_ist_aacc_simple]
instance (priority := high) elim_inv_ist_aacc_simple
    (Pinv Ist : iProp «Σ») (Pout Pclose : X_a → iProp «Σ») [Persistent Pinv]
    [h : IstInvAccess Pinv Ist Pout Pclose]
    (n : Nat) (Ew Eo Ei : CoPset)
    (P : X_t → iProp «Σ») (B : iProp «Σ»)
    (Q K : X_t → Any.t.{g+1} → iProp «Σ») :
    ElimInvLarge (Ei ⊆ Eo) X_a Pinv Pout (fun a => iprop(Pclose a -∗ Ist))
      (atomicAccSimple (Γ := Γ) (α := α) (β := β) n Ew Eo Ei Ist P B Q K)
      (fun _ => iprop(∃ x, P x ∗
        ((P x =|n,Ew|={Eo}=∗ Ist ∗ B) ∧
         (∀ ret, Q x ret o==∗ =|n,Ew|={Eo}=> K x ret)))) where
  elim_inv HEi := by
    refine .trans ?_ (atomic_acc_equiv_simple n Ew Eo Ei Ist P B Q K).mp
    iintro ⟨#Hinv, _, Hcont⟩
    iapply (aacc_intro (Γ := Γ) (α := α) (β := β) n Ew Eo Ei
      (fun _ : PUnit => Ist) P B Q (fun _ _ => iprop(emp))
      (fun _ x _ ret => K x ret) HEi)
    iintro %u IST
    cases u
    iapply own_bupd_intro
    ihave ⟨%a, Ha, HcloseIST⟩ := h.ist_inv_acc $$ Hinv IST
    ihave ⟨%x, HP, Hclose⟩ := Hcont $$ %a [Ha HcloseIST]
    · iframe
    iexists x
    iframe
    isplit
    · iintro HP
      iapply BI.and_elim_l $$ Hclose
      iexact HP
    · iintro %ret HQ
      ihave Hcommit := BI.and_elim_r $$ Hclose
      imod Hcommit $$ HQ with HK
      iapply own_bupd_intro
      iexists (Any.upcast PUnit.unit)
      iframe

@[rocq_alias tac_tame_update_acc_intro_simple]
theorem tac_tame_update_acc_intro_simple
    (n : Nat) (Ew Eo Ei : CoPset) (Ist B : iProp «Σ») (P : X_t → iProp «Σ»)
    (Q K : X_t → Any.t.{g+1} → iProp «Σ») (HEi : Ei ⊆ Eo) :
    iprop(∃ x, P x ∗
      ((P x =|n,Ew|={Eo}=∗ B) ∧
       (∀ ret, Q x ret o==∗ =|n,Ew|={Eo}=> (Ist -∗ K x ret)))) ⊢
    atomicAccSimple (Γ := Γ) (α := α) (β := β) n Ew Eo Ei Ist P B Q K := by
  refine .trans ?_ (atomic_acc_equiv_simple n Ew Eo Ei Ist P B Q K).mp
  iintro Hcont
  iapply (aacc_intro (Γ := Γ) (α := α) (β := β) n Ew Eo Ei
    (fun _ : PUnit => Ist) P B Q (fun _ _ => iprop(emp))
    (fun _ x _ ret => K x ret) HEi)
  iintro %u IST
  cases u
  iapply own_bupd_intro
  icases Hcont with ⟨%x, HP, Hclose⟩
  iexists x
  iframe
  isplit
  · iintro HP
    ihave Habort := BI.and_elim_l $$ Hclose
    imod Habort $$ HP with HB
    imodintro
    iframe
  · iintro %ret HQ
    ihave Hcommit := BI.and_elim_r $$ Hclose
    imod Hcommit $$ HQ with HK
    iapply own_bupd_intro
    iexists (Any.upcast PUnit.unit)
    isplitl []
    · iemp_intro
    · imod HK with HK
      imodintro
      iapply HK
      iexact IST

/-- For small resource indices, expose the same instance to Iris's native
`ElimInv` search (which can also be used independently of `iinv`). -/
instance (priority := high) elim_inv_ist_aacc_simple_small
    {A : Type} (Pinv Ist : iProp «Σ») (Pout Pclose : A → iProp «Σ») [Persistent Pinv]
    [h : IstInvAccess Pinv Ist Pout Pclose]
    (n : Nat) (Ew Eo Ei : CoPset)
    (P : X_t → iProp «Σ») (B : iProp «Σ»)
    (Q K : X_t → Any.t.{g+1} → iProp «Σ») :
    ElimInv (Ei ⊆ Eo) A Pinv iprop(True) Pout true (some (fun a => iprop(Pclose a -∗ Ist)))
      (atomicAccSimple (Γ := Γ) (α := α) (β := β) n Ew Eo Ei Ist P B Q K)
      (fun _ => iprop(∃ x, P x ∗
        ((P x =|n,Ew|={Eo}=∗ Ist ∗ B) ∧
         (∀ ret, Q x ret o==∗ =|n,Ew|={Eo}=> K x ret)))) where
  elim_inv := (elim_inv_ist_aacc_simple (Γ := Γ) (α := α) (β := β)
    Pinv Ist Pout Pclose n Ew Eo Ei P B Q K).elim_inv

theorem tac_inv_large [BI PROP] {X : Type _} {φ : Prop} {p : Bool} {Pinv e e' goal : PROP}
    {Pout Pclose Q' : X → PROP}
    (inst : ElimInvLarge φ X Pinv Pout Pclose goal Q') (hφ : φ)
    (pf : ∀ x, e' ∗ Pout x ∗ Pclose x ⊢ Q' x)
    (pfEq : e ⊣⊢ e' ∗ □?p Pinv) : e ⊢ goal := by
  refine .trans pfEq.mp <| .trans BI.sep_comm.mp <| .trans ?_ (inst.elim_inv hφ)
  refine BI.sep_mono intuitionisticallyIf_elim ?_
  refine .trans BI.emp_sep.mpr <| BI.sep_mono BI.true_intro ?_
  exact BI.forall_intro fun x => BI.wand_intro (pf x)

end

public meta section

open Lean Meta Elab Tactic Qq

def tameInvLarge {u} {prop : Q(Type u)} {bi} {e}
    (hyps : Hyps bi e) (goal : Q($prop)) (ivar : IVarId)
    (casesPat closePat : iCasesPat) : ProofModeM Q($e ⊢ $goal) := do
  let ⟨e', hyps', _, Pinv, _, _, pfEq⟩ := hyps.remove false ivar
  let v ← mkFreshLevelMVar
  let X ← mkFreshExprMVarQ q(Type v)
  let Pout ← mkFreshExprMVarQ q($X → $prop)
  let Pclose ← mkFreshExprMVarQ q($X → $prop)
  let Q' ← mkFreshExprMVarQ q($X → $prop)
  let φ ← mkFreshExprMVarQ q(Prop)
  let some inst ← ProofModeM.trySynthInstanceQ q(ElimInvLarge $φ $X $Pinv $Pout $Pclose $goal $Q')
    | throwUnsupportedSyntax
  let hφ ← iSolveSidecondition q($φ) (failOnUnsolved := false)
  let pf : Q(∀ x, $e' ∗ $Pout x ∗ $Pclose x ⊢ $Q' x) ←
    withLocalDeclDQ (← mkFreshUserName .anonymous) X fun x => do
      let pat := ⟨closePat.ref, .conjunction [casesPat, closePat]⟩
      let pf' ← iCasesCore hyps' q($Q' $x) pat q(false) q(iprop($Pout $x ∗ $Pclose $x))
      mkLambdaFVars #[x] pf'
  return q(tac_inv_large $inst $hφ $pf $pfEq)

/-- Extend Iris's `iinv` with the universe-polymorphic case only for the
target accessors introduced above. Other invariant forms use Iris's tactic. -/
elab_rules : tactic
  | `(tactic| iinv $t:term with $p:icasesPat $pc:icasesPat) => do
    let some g := parseIrisGoal? (← instantiateMVars (← getMainTarget))
      | throwUnsupportedSyntax
    let goal := (← instantiateMVars g.goal).consumeMData
    unless goal.isAppOf ``atomicAcc || goal.isAppOf ``atomicAccSimple do
      throwUnsupportedSyntax
    let pat ← liftMacroM <| iCasesPat.parse p
    let closePat ← liftMacroM <| iCasesPat.parse pc
    ProofModeM.runTactic `iinv fun mvar {hyps, goal, ..} => do
      let some ivar ← ProofMode.try? (hyps.findWithInfo ⟨t⟩) | throwUnsupportedSyntax
      mvar.assign (← tameInvLarge hyps goal ivar pat closePat)

open itreeS

/-- Prophecy-backed updates register an extra elaborator on this hook. -/
syntax (name := tForceTProphUpdate) "tForceTProphUpdate" ident ident : tactic

elab_rules : tactic
  | `(tactic| tForceTProphUpdate $strict:ident $_:ident) =>
    -- Coq: | true => fail 1 "tForceT: target head is not a supported tame update"
    if strict.getId == `true then
      throwError "tForceT: target head is not a supported tame update"
    -- Coq: | false => idtac
    else pure ()

def tForceTFallback (strict : Bool) (msg : String) : TacticM Unit :=
  match strict with
  -- Coq: | true => fail 1 msg
  | true => throwError msg
  -- Coq: | false => idtac
  | false => pure ()

/-- The outer bind can be written with either the type-class notation or
the explicit itree operation. No unfolding of the update itself is needed. -/
def tameTargetBody? (itt : Expr) : Option Expr := do
  let itt := itt.consumeMData.headBeta
  guard (itt.isAppOf ``ITree.bind || itt.isAppOf ``Bind.bind)
  let sandbox := (← penultimateArg? itt).consumeMData.headBeta
  guard (hasHead sandbox ``SB.sandbox)
  let trans := (← lastArg? sandbox).consumeMData.headBeta
  guard (hasHead trans ``SModTr.trans)
  return (← lastArg? trans).consumeMData.headBeta

/-- Keep all unframed spatial resources in the retry assertion. -/
def tApplyTameUpdate : TacticM Unit := do
  evalTactic (← `(tactic|
    (iapply tame_update_tgt
     · simpl_sp
       rfl
     · simpl_sp
       rfl
     · solve_msk
     · solve_msk
     iframe
     iexists (0 : Nat)
     iAuIntro
     iapply (atomic_acc_equiv_simple _ _ _ _ _ _ _ _ _).mpr)))

def tForceTUpdate (strict : Bool) : TacticM Unit := focus do
  evalTactic (← `(tactic| cNormS))
  evalTactic (← `(tactic| cNormT))
  let (mvar, g) ← startProofMode (← getMainGoal)
  setGoals [mvar]
  let target := (← instantiateMVars g.goal).consumeMData
  -- Coq: | |- environments.envs_entails _ (wsim ... _ ?itt) =>
  if hasHead target ``wsim then
    let itt := target.appArg!
    -- Coq: | (⇓sbox(?msk) (⇓smod(?sp) ?body) >>= ?ktr) =>
    if let some body := tameTargetBody? itt then
      let hd := (headName? body).getD `unknown
      -- Coq: | @tame_update => tApplyTameUpdate
      if hd == ``tame_update then
        tApplyTameUpdate
      -- Coq: | _ => tForceTProphUpdate strict hd
      else
        let flag := mkIdent (if strict then `true else `false)
        evalTactic (← `(tactic| tForceTProphUpdate $flag:ident $(mkIdent hd):ident))
    -- Coq: | _ => tForceTFallback strict "tForceT: unsupported target computation"
    else tForceTFallback strict "tForceT: unsupported target computation"
  -- Coq: | _ => tForceTFallback strict "tForceT: unsupported simulation goal"
  else tForceTFallback strict "tForceT: unsupported simulation goal"

elab "tForceT" : tactic => tForceTUpdate true

elab "tForceT " colGt x:term " as " hr:introPat : tactic => focus do
  evalTactic (← `(tactic| cNormS))
  evalTactic (← `(tactic| cNormT))
  evalTactic (← `(tactic| iapply (tame_triple_tgt _ _ _ _ $x)))
  let [pre, body] ← getUnsolvedGoals
    | throwError "tForceT: unexpected tame_triple_tgt subgoals"
  setGoals [body]
  evalTactic (← `(tactic| iintro %_ $hr:introPat))
  tForceTUpdate false
  setGoals (pre :: (← getUnsolvedGoals))

elab "tAaccIntro" : tactic => focus do
  let (mvar, g) ← startProofMode (← getMainGoal)
  setGoals [mvar]
  let target := (← instantiateMVars g.goal).consumeMData
  -- Coq: | |- environments.envs_entails _ (atomic_acc_simple ... ) =>
  if target.isAppOf ``atomicAccSimple then
    evalTactic (← `(tactic| iapply tac_tame_update_acc_intro_simple))
    evalTactic (← `(tactic| try solve_ndisj))
  -- Coq: | |- environments.envs_entails (Envs ...) (@atomic_acc ... ?Q) =>
  else if target.isAppOf ``atomicAcc then
    evalTactic (← `(tactic| apply tac_tame_update_acc_hide_ist))
    -- Coq: first [done | fail "tAaccIntro: source post is not discharged by emp"]
    try
      evalTactic (← `(tactic|
        (intro _ _
         first
         | exact BIBase.Entails.rfl
         | exact BI.true_intro
         | assumption)))
    catch _ => throwError "tAaccIntro: source post is not discharged by emp"
    evalTactic (← `(tactic| iAaccIntro with []))
  -- Coq: | _ => fail "tAaccIntro: goal is not a target tame-update accessor"
  else throwError "tAaccIntro: goal is not a target tame-update accessor"

end

end CRIS
