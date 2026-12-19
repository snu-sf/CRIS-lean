import CRIS.IrisCompat.Std.NamespaceSolver

open Iris.Std

variable {X Y Z W : CoPset} {N : Namespace}

-- Union hypotheses are recursively split before the bounded search.
example (h : (X ∪ Y) ∪ Z ⊆ W) : Y ⊆ W := by solve_ndisj
-- Search without union hypotheses uses direct evidence first.
example (h : X ⊆ Y) : X ⊆ Y := by solve_ndisj
example : X ⊆ X := by solve_ndisj
example : X ⊆ ⊤ := by solve_ndisj
example : (∅ : CoPset) ⊆ X := by solve_ndisj
example (h : X ⊆ Z) (h' : Y ⊆ Z) : X ∪ Y ⊆ Z := by solve_ndisj
example : X ⊆ X ∪ Y := by solve_ndisj
example : Y ⊆ X ∪ Y := by solve_ndisj
example (h : X ⊆ Z) : X \ Y ⊆ Z := by solve_ndisj
example : (↑(N.@"left") : CoPset) ⊆ (↑N : CoPset) := by solve_ndisj
-- The right-difference rule recurses to disjointness of distinct siblings.
example : (↑(N.@"left") : CoPset) ⊆ (↑N : CoPset) \ ↑(N.@"right") := by solve_ndisj
example : N.@"left" ## N.@"right" := by solve_ndisj
-- Congruence closes symbolic siblings when equality contradicts a hypothesis.
example {x y : Nat} (f : Nat → Nat) (h : f x ≠ f y) : N.@x ## N.@y := by solve_ndisj
example : (∅ : CoPset) ## X := by solve_ndisj
example : X ## (∅ : CoPset) := by solve_ndisj
example (h : X ## Z) (h' : Y ## Z) : X ∪ Y ## Z := by solve_ndisj
example (h : X ## Y) (h' : X ## Z) : X ## Y ∪ Z := by solve_ndisj
-- Only the right operand is a difference, so symmetry is needed.
example : X ## Y \ X := by solve_ndisj
-- Differences on both sides skip symmetry and use a left-difference hint.
example : X \ Z ## Z \ Y := by solve_ndisj
-- Nested differences are normalized to one difference of a union.
example : (X \ Y) \ Z ## Y ∪ Z := by solve_ndisj
example (h : X ## Z) : X \ Y ## Z := by solve_ndisj
example : (↑((N.@"a").@"b") : CoPset) ## (↑(N.@"c") : CoPset) := by solve_ndisj
example : (↑(N.@"c") : CoPset) ## (↑((N.@"a").@"b") : CoPset) := by solve_ndisj
-- Equal siblings and unrelated non-set goals must fail.
example : True := by
  fail_if_success solve_ndisj
  have : ¬ ((N.@"a") ## (N.@"a")) := by
    intro hd
    exact hd _ ⟨coPpick_nclose _, coPpick_nclose _⟩
  fail_if_success
    have : (N.@"a") ## (N.@"a") := by solve_ndisj
  trivial
