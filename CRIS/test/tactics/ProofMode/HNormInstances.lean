/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CRIS.ProofMode.HNormInstances

open CRIS Iris.Std

-- A symbolic singleton consumes exactly one unit of fuel.
example (x : String) : HNormSetMember 1 x {x} := by
  fail_if_success have : HNormSetMember 0 x {x} := inferInstance
  infer_instance

-- The left branch needs no information about the right operand.
example (x : String) (s : GSet String) : HNormSetMember 2 x ({x} ∪ s) := by
  fail_if_success have : HNormSetMember 1 x ({x} ∪ s) := inferInstance
  infer_instance

-- Failed search on the left must allow search on the right.
example (x y : String) (s : GSet String) : HNormSetMember 3 x (s ∪ ({y} ∪ {x})) := by
  fail_if_success have : HNormSetMember 32 x ({y} ∪ s) := inferInstance
  infer_instance

-- Membership in a union lets normalization continue on the second conjunct.
example (x : String) (s : GSet String) (b : Bool) :
    HNormBool (bool_decide (x ∈ ({x} ∪ s) ∧ (b || true) = true)) true := by
  infer_instance

example (x : String) :
    HNormBool (bool_decide (x ∈ ({x} : GSet String) ∧ false = true)) false := by
  infer_instance

-- No computable equality test on the key is required.
example {A : Type u} (x : A) (xs : List A) [Decidable (x ∈ x :: xs)] :
    HNormBool (bool_decide (x ∈ x :: xs)) true := by
  infer_instance
