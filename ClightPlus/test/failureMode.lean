/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusFailureMode

@[expose] public section

/-! Kernel-checked boundary tests: inspect the real Call/SGet continuations and failure events. -/

namespace ClightPlus.FailureModeTests

open CRIS itreeS FailureMode

noncomputable section

-- Use a concrete sum so tests also exercise the call/state/core event embeddings.
abbrev E := callE.{0} +' pgE.{0} +' coreE.{0}

def signature : fnsig_t Nat Nat := fnsig "test" (fntyp Nat Nat)

-- A genuinely malformed dynamic value: a function-shaped box cannot decode as a Nat.
def malformed : Any.t.{0} := Any.upf (fun _ : Unit => Any.upcast ())

theorem malformed_downcast : Any.downcast (T := Nat) malformed = none := rfl

theorem successful_option (mode : t) :
    unwrap (E := E) mode (some 42) = Ret 42 := rfl

theorem missing_U : unwrap (E := E) .U (none : Option Nat) =
    Vis (sum1.inr1 (sum1.inr1 (coreE.Take (EventProp.{0} False))))
      (fun h => False.elim h.down.down) := bind_trigger_vis _ _

theorem missing_N : unwrap (E := E) .N (none : Option Nat) =
    Vis (sum1.inr1 (sum1.inr1 (coreE.Choose (EventProp.{0} False))))
      (fun h => False.elim h.down.down) := bind_trigger_vis _ _

theorem successful_function (mode : t) (arg : Nat) :
    cfun (E := E) mode (fntyp Nat Nat) (fun n => Ret (n + 1)) (Any.upcast arg) =
      Ret (Any.upcast (arg + 1)) := by
  simp only [cfun, Any.upcast_downcast, unwrap, bind_ret_l]

theorem bad_function (mode : t) (body : Nat → itree E Nat) :
    cfun mode (fntyp Nat Nat) body malformed = fail mode := by
  cases mode <;>
    simp only [cfun, malformed_downcast, unwrap, fail, triggerUB, triggerNB,
      unwrapU, unwrapN, impossibleU_bind, impossibleN_bind]

-- The actual call node preserves the name and argument. Its continuation handles both
-- a correctly boxed result and a malformed one. The same test runs for each mode.
theorem call_boundary (mode : t) (arg result : Nat) :
    ∃ k : Any.t.{0} → itree E Nat,
      ccall mode signature arg = Vis (sum1.inl1 (callE.Call "test" (Any.upcast arg))) k ∧
      k (Any.upcast result) = Ret result ∧ k malformed = fail mode := by
  refine ⟨fun ret => unwrap mode (Any.downcast (T := Nat) ret), ?_, ?_, ?_⟩
  · exact bind_trigger_vis _ _
  · simp only [Any.upcast_downcast, unwrap]
  · simp only [malformed_downcast, unwrap]

theorem state_boundary (mode : t) (key : CRIS.key) (value : Nat) :
    ∃ k : Any.t.{0} → itree E Nat,
      cget mode key = Vis (sum1.inr1 (sum1.inl1 (pgE.SGet key))) k ∧
      k (Any.upcast value) = Ret value ∧ k malformed = fail mode := by
  refine ⟨fun ret => unwrap mode (Any.downcast (T := Nat) ret), ?_, ?_, ?_⟩
  · exact bind_trigger_vis _ _
  · simp only [Any.upcast_downcast, unwrap]
  · simp only [malformed_downcast, unwrap]

-- Successful proposition checks retain their choice event; the continuation returns Unit.
theorem true_guard_U : guard (E := E) .U True =
    Vis (sum1.inr1 (sum1.inr1 (coreE.Take (EventProp.{0} True)))) (fun _ => Ret ()) :=
  bind_trigger_vis _ _

theorem true_guard_N : guard (E := E) .N True =
    Vis (sum1.inr1 (sum1.inr1 (coreE.Choose (EventProp.{0} True)))) (fun _ => Ret ()) :=
  bind_trigger_vis _ _

theorem false_guard_U : guard (E := E) .U False =
    Vis (sum1.inr1 (sum1.inr1 (coreE.Take (EventProp.{0} False))))
      (fun h => False.elim h.down.down) := by
  change ITree.bind _ _ = _
  rw [bind_trigger_vis]
  congr 1
  funext h
  exact False.elim h.down.down

theorem false_guard_N : guard (E := E) .N False =
    Vis (sum1.inr1 (sum1.inr1 (coreE.Choose (EventProp.{0} False))))
      (fun h => False.elim h.down.down) := by
  change ITree.bind _ _ = _
  rw [bind_trigger_vis]
  congr 1
  funext h
  exact False.elim h.down.down

-- The generic API must also instantiate above universe zero and with only core events.
theorem higher_universe (mode : t) (arg : ULift.{1} Nat) :
    cfun (E := coreE.{1}) mode (fntyp (ULift.{1} Nat) (ULift.{1} Nat))
      (fun n => Ret n) (Any.upcast arg) = Ret (Any.upcast arg) := by
  simp only [cfun, Any.upcast_downcast, unwrap, bind_ret_l]

end

end ClightPlus.FailureModeTests

-- Inspect transitive assumptions directly with `lake env lean test/failureMode.lean`.
-- Expected: only propext, Classical.choice, and Quot.sound (or a subset).
#print axioms ClightPlus.FailureMode.fail_U
#print axioms ClightPlus.FailureMode.fail_N
#print axioms ClightPlus.FailureMode.unwrap_some
#print axioms ClightPlus.FailureMode.unwrap_none
#print axioms ClightPlus.FailureMode.unwrap_U
#print axioms ClightPlus.FailureMode.unwrap_N
#print axioms ClightPlus.FailureMode.ccall_U
#print axioms ClightPlus.FailureMode.ccall_N
#print axioms ClightPlus.FailureMode.cfun_U
#print axioms ClightPlus.FailureMode.cfun_N
#print axioms ClightPlus.FailureMode.cget_U
#print axioms ClightPlus.FailureMode.cget_N
#print axioms ClightPlus.FailureMode.guard_U
#print axioms ClightPlus.FailureMode.guard_N
#print axioms ClightPlus.FailureModeTests.successful_option
#print axioms ClightPlus.FailureModeTests.missing_U
#print axioms ClightPlus.FailureModeTests.missing_N
#print axioms ClightPlus.FailureModeTests.successful_function
#print axioms ClightPlus.FailureModeTests.bad_function
#print axioms ClightPlus.FailureModeTests.call_boundary
#print axioms ClightPlus.FailureModeTests.state_boundary
#print axioms ClightPlus.FailureModeTests.true_guard_U
#print axioms ClightPlus.FailureModeTests.true_guard_N
#print axioms ClightPlus.FailureModeTests.false_guard_U
#print axioms ClightPlus.FailureModeTests.false_guard_N
#print axioms ClightPlus.FailureModeTests.higher_universe
