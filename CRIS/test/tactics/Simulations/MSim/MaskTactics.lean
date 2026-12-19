/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CRIS.Simulations.MSim.MaskTactics

open CRIS Iris.Std

-- An opaque mask is discharged before clearing the hypothesis.
example (b : Bool) (h : b = true) : b = true := by solve_msk

-- The cleared branch opens both quantifiers and products.
example {«Σ» : GRA.{g+1}} : img_msk (msk_scp [] (msk_true («Σ» := «Σ»))) := by
  solve_msk

-- An open symbolic key is in its singleton without any context.
example (k : String) : bool_decide (k ∈ ({k} : GSet String)) = true := by
  solve_msk

-- An opaque remainder needs the hypothesis in the final context-sensitive branch.
example (k : String) (s : GSet String) (h : k ∈ s) :
    bool_decide (k ∈ s) = true := by
  solve_msk

-- The opposite set-solver branch discharges the false decision.
example (k : String) (s : GSet String) (h : k ∉ s) :
    bool_decide (k ∈ s) = false := by
  solve_msk

-- No decision occurs in this unrelated goal.
example (P : Prop) (h : True → P) : P := by
  fail_if_success solve_msk
  exact h trivial

-- Multiple decisions must be split under a Boolean expression.
example (k : String) (s : GSet String) :
    (bool_decide (k ∈ s) || bool_decide (k ∉ s)) = true := by
  solve_msk

-- A closed proposition uses definitional reduction instead of the set solver.
example : bool_decide ((fun p : Prop => p) True) = true := by
  msk_solve ((fun p : Prop => p) True)
  rfl

-- Failure to exclude either branch leaves the original decision intact.
set_option linter.unusedTactic false in
example (k : String) (s : GSet String) :
    bool_decide (k ∈ s) = true ∨ bool_decide (k ∈ s) = false := by
  msk_solve (k ∈ s)
  guard_target =ₛ bool_decide (k ∈ s) = true ∨ bool_decide (k ∈ s) = false
  cases bool_decide (k ∈ s) <;> simp

-- In the first open branch the positive case is impossible.
example (k : String) (s : GSet String) (h : k ∉ s) :
    bool_decide (k ∈ s) = false := by
  msk_solve (k ∈ s)
  guard_target =ₛ false = false
  rfl

-- In the second open branch the negative case is impossible.
example (k : String) (s : GSet String) (h : k ∈ s) :
    bool_decide (k ∈ s) = true := by
  msk_solve (k ∈ s)
  guard_target =ₛ true = true
  rfl

-- The outer try keeps an undecided side condition instead of solving it.
set_option linter.unusedTactic false in
example (k : String) (s : GSet String) (h : ∀ _ : Fin 123, k ∈ s) :
    bool_decide (k ∈ s) = true := by
  solve_msk
  guard_target =ₛ bool_decide (k ∈ s) = true
  exact bool_decide_eq_true_2 _ (h 0)

-- An allowed call in a filter also checks the enclosing mask inside the
-- second conjunct of a Boolean decision.
example {«Σ» : GRA.{g+1}} (n : String) (arg : Any.t.{g}) (x : GSet String) :
    bool_decide (n ∈ ({n} ∪ x) ∧
      msk_true («Σ» := «Σ») _ (itreeS.subevent (E := callE.{g}) (F := crisE.{g} «Σ») _
        (callE.Call n arg)) = true) = true := by
  solve_msk
