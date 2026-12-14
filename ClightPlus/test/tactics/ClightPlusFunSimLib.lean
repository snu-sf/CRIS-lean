/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import ClightPlus.CompilerProof.ClightPlusFunSimLib

/-! Branch-covering tests for the Lean port of `compiler_proof/ClightPlusFunSimLib.v`. -/

namespace ClightPlus.SimAllTACTest

open CRIS itreeS Paco
open Iris BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

-- Pins `rewriter`'s equality-hypothesis branch and forward orientation.
example (x y : Nat) (H : x = y) : y = x := by
  rewriter

-- Pins the `try match goal` miss path: clarification still closes reflexivity.
example (x : Nat) : x = x := by
  rewriter

-- Pins the constructor-injection portion of the source `clarify` tail.
example (x y : Nat) (H : some x = some y) : x = y := by
  rewriter

inductive Tagged : Nat → Prop where
  | zero : Tagged 0
  | succ (n : Nat) : Tagged (n + 1)

-- Pins `inv_pred`'s non-`forall` arm and its repeated inversion behavior.
example (H0 : Tagged 0) (H1 : Tagged 0) : True := by
  inv_pred Tagged
  exact True.intro

-- Pins the inner `forall _, _ => fail` guard: quantified occurrences are retained.
set_option linter.unusedTactic false in
example (Hforall : ∀ n, Tagged n) : True := by
  inv_pred Tagged
  exact True.intro

inductive Never : Prop

-- Pins `inv_pred_safe`'s `solve` wrapper on a genuinely closing inversion.
example (H : Never) : False := by
  inv_pred_safe Never

-- Pins `inv_pred_safe` failure when its one inversion leaves a live goal.
example (H : Tagged 0) : True := by
  fail_if_success inv_pred_safe Tagged
  exact True.intro

inductive DetermEval : Nat → Nat → Prop where
  | eval (n : Nat) : DetermEval n n

theorem determinEval_determ (n v0 v1 : Nat)
    (H0 : DetermEval n v0) (H1 : DetermEval n v1) : v0 = v1 := by
  cases H0
  cases H1
  rfl

-- Pins `determ`'s repeated context match, including its quantified-hypothesis guard.
example (n v0 v1 : Nat) (H0 : DetermEval n v0) (H1 : DetermEval n v1)
    (Hforall : ∀ v, DetermEval n v) : v0 = v1 := by
  determ determinEval_determ DetermEval

inductive PairEval : Nat → Nat → Nat → Prop where
  | eval (n : Nat) : PairEval n n n

theorem pairEval_determ (n v0 v1 w0 w1 : Nat)
    (H0 : PairEval n v0 w0) (H1 : PairEval n v1 w1) :
    v0 = v1 ∧ w0 = w1 := by
  cases H0
  cases H1
  exact ⟨rfl, rfl⟩

-- Pins the `/\` arm of the source `des` tail used by `determ`.
example (n v0 v1 w0 w1 : Nat)
    (H0 : PairEval n v0 w0) (H1 : PairEval n v1 w1) :
    v0 = v1 ∧ w0 = w1 := by
  determ pairEval_determ PairEval
  exact ⟨rfl, rfl⟩

inductive Seed : Prop where
  | intro : Seed

theorem seed_exists (H0 H1 : Seed) : ∃ n : Nat, n = 0 := ⟨0, rfl⟩
theorem seed_iff (H0 H1 : Seed) : True ↔ True := Iff.rfl
theorem seed_or (H0 H1 : Seed) : True ∨ False := Or.inl True.intro

-- Pins the `exists` arm of the source `des` tail used by `determ`.
example (H0 H1 : Seed) : True := by
  determ seed_exists Seed
  exact True.intro

-- Pins the `<->` arm of the source `des` tail used by `determ`.
example (H0 H1 : Seed) : True := by
  determ seed_iff Seed
  exact True.intro

-- Pins the `\/` arm of the source `des` tail used by `determ`.
example (H0 H1 : Seed) : True := by
  determ seed_or Seed
  all_goals exact True.intro

section SimulationRules

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

abbrev Thread :=
  Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}

abbrev runThreads
    (prog : String → Option (Any.t.{0} → Thread («Σ» := «Σ»)))
    (thl : List (Thread («Σ» := «Σ»)))
    (st : lstateT.{0} (GRAUR «Σ»)) : Beh.L.{0} :=
  x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
      (iterV (LModTr.handle_callE prog)
        ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» ))) st ;;
  Ret x.2

inductive SilentStep : Unit → trace → Unit → Prop where
  | step : SilentStep () E0 ()

def silentSemantics (se : Senv.t) : Smallstep.semantics where
  state := Unit
  genvtype := Unit
  step := fun _ => SilentStep
  initial_state := fun _ => True
  initial_capture := fun _ _ => True
  initial_pimap := fun _ _ => none
  final_state := fun _ _ => False
  is_external := fun _ _ => False
  globalenv := ()
  symbolenv := se

-- Pins `tgtstep`'s successful `pfold` path and all three no-event premises.
example (se : Senv.t)
    (r : Bool → Bool → Beh.L.{0} → Unit → Prop)
    (b b' : Bool) (src : Beh.L.{0})
    (NEXT : _sim (silentSemantics se) (upaco4 (_sim (silentSemantics se)) r)
      b' true src ()) :
    paco4 (_sim (silentSemantics se)) r b' b src () := by
  tgtstep
  exact NEXT

-- Pins `tgtstep`'s `try pfold` failure path on an already-unfolded goal.
example (se : Senv.t)
    (r : Bool → Bool → Beh.L.{0} → Unit → Prop)
    (b b' : Bool) (src : Beh.L.{0})
    (NEXT : _sim (silentSemantics se) r b' true src ()) :
    _sim (silentSemantics se) r b' b src () := by
  tgtstep
  exact NEXT

-- Pins both nested `endsim` match-goal branches: the four-place relation is
-- selected first, then a hypothesis containing an application of that relation.
example (se : Senv.t)
    (r : Bool → Bool → Beh.L.{0} → Unit → Prop)
    (src : Beh.L.{0})
    (FINISH : True → r false false src ()) :
    paco4 (_sim (silentSemantics se)) r true true src () := by
  endsim

-- Pins `get_take`, Coq's first/direct-thread branch and its three introductions.
theorem getTakeDirectTest {P : Prop} {Y : Type 1}
    (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (scopes : List String)
    (thl : List (Thread («Σ» := «Σ»)))
    (ktr : P → Citree.{0} (crisE.{0} «Σ») Y)
    (ktr' : Y → Thread («Σ» := «Σ»))
    (tstate : L.state)
    (prog : String → Option (Any.t.{0} → Thread («Σ» := «Σ»)))
    (b b' : Bool) (st : lstateT.{0} (GRAUR «Σ»))
    (NEXT : ∀ thl : P → List (Thread («Σ» := «Σ»)), ∀ p : P,
      (thl p)[0]? = some
        (x <- ModTr.trans Y
            (SB.sandbox
              (msk_real (msk_scp scopes msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr p))) ;;
         ktr' x) →
      paco4 (_sim L) r true b (runThreads prog (thl p) st) tstate)
    (H : thl[0]? = some
      (x <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (p <- trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
                  (EventProp.{0} P) (coreE.Take (EventProp.{0} P)) ;;
               ktr p.down.down))) ;;
       ktr' x)) :
    paco4 (_sim L) r b' b (runThreads prog thl st) tstate := by
  get_take
  exact NEXT th _ H

-- Pins `get_take`, Coq's second/applied-thread branch and head-variable clearing.
theorem getTakeAppliedTest {P : Prop} {Y : Type 1}
    (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (scopes : List String)
    (thl0 : Unit → List (Thread («Σ» := «Σ»)))
    (ktr : P → Citree.{0} (crisE.{0} «Σ») Y)
    (ktr' : Y → Thread («Σ» := «Σ»))
    (tstate : L.state)
    (prog : String → Option (Any.t.{0} → Thread («Σ» := «Σ»)))
    (b b' : Bool) (st : lstateT.{0} (GRAUR «Σ»))
    (NEXT : ∀ thl : P → List (Thread («Σ» := «Σ»)), ∀ p : P,
      (thl p)[0]? = some
        (x <- ModTr.trans Y
            (SB.sandbox
              (msk_real (msk_scp scopes msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr p))) ;;
         ktr' x) →
      paco4 (_sim L) r true b (runThreads prog (thl p) st) tstate)
    (H : (thl0 ())[0]? = some
      (x <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (p <- trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
                  (EventProp.{0} P) (coreE.Take (EventProp.{0} P)) ;;
               ktr p.down.down))) ;;
       ktr' x)) :
    paco4 (_sim L) r b' b (runThreads prog (thl0 ()) st) tstate := by
  get_take
  exact NEXT th _ H

-- Pins `get_choose`, Coq's first/direct-thread branch and quantified lookup renaming.
theorem getChooseDirectTest {X Y : Type 1}
    (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (scopes : List String)
    (thl : List (Thread («Σ» := «Σ»)))
    (ktr : X → Citree.{0} (crisE.{0} «Σ») Y)
    (ktr' : Y → Thread («Σ» := «Σ»))
    (tstate : L.state)
    (prog : String → Option (Any.t.{0} → Thread («Σ» := «Σ»)))
    (b b' : Bool) (st : lstateT.{0} (GRAUR «Σ»))
    (NEXT : ∀ thl : X → List (Thread («Σ» := «Σ»)),
      (∀ x : X, (thl x)[0]? = some
        (y <- ModTr.trans Y
            (SB.sandbox
              (msk_real (msk_scp scopes msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr x))) ;;
         ktr' y)) →
      ∃ x : X,
        paco4 (_sim L) r true b (runThreads prog (thl x) st) tstate)
    (H : thl[0]? = some
      (y <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (x <- trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
                  X (coreE.Choose X) ;;
               ktr x))) ;;
       ktr' y)) :
    paco4 (_sim L) r b' b (runThreads prog thl st) tstate := by
  get_choose
  exact NEXT th H

-- Pins `get_choose`, Coq's second/applied-thread branch.
theorem getChooseAppliedTest {X Y : Type 1}
    (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (scopes : List String)
    (thl0 : Unit → List (Thread («Σ» := «Σ»)))
    (ktr : X → Citree.{0} (crisE.{0} «Σ») Y)
    (ktr' : Y → Thread («Σ» := «Σ»))
    (tstate : L.state)
    (prog : String → Option (Any.t.{0} → Thread («Σ» := «Σ»)))
    (b b' : Bool) (st : lstateT.{0} (GRAUR «Σ»))
    (NEXT : ∀ thl : X → List (Thread («Σ» := «Σ»)),
      (∀ x : X, (thl x)[0]? = some
        (y <- ModTr.trans Y
            (SB.sandbox
              (msk_real (msk_scp scopes msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr x))) ;;
         ktr' y)) →
      ∃ x : X,
        paco4 (_sim L) r true b (runThreads prog (thl x) st) tstate)
    (H : (thl0 ())[0]? = some
      (y <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (x <- trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
                  X (coreE.Choose X) ;;
               ktr x))) ;;
       ktr' y)) :
    paco4 (_sim L) r b' b (runThreads prog (thl0 ()) st) tstate := by
  get_choose
  exact NEXT th H

end SimulationRules

end

end ClightPlus.SimAllTACTest
