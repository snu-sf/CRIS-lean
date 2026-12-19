/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Std.Namespaces
public meta import Lean.Elab.Tactic

/-! # Namespace disjointness

`stdpp/namespaces.v` mapping for `solve_ndisj`

* `repeat match goal` and `apply union_subseteq in H as [??]` use
  `splitUnionSubsets` with `unionSubsetLeft` and `unionSubsetRight`.
* `eauto 12 with ndisj` uses `search` with fuel 12, the ordered hints below,
  and ordinary backtracking between hint applications.
* `coPset_subseteq_difference_r`, `coPset_empty_subseteq`, `coPset_union_least`
  map to `subsetDiff`, `LawfulSet.empty_subset`, `unionLeast`.
* `coPset_union_subseteq_l'`, `coPset_union_subseteq_r'`,
  `coPset_subseteq_difference_l` use `subsetUnionLeft`, `subsetUnionRight`,
  `diffSubset`. `nclose_subseteq'` keeps its name.
* `ndot_ne_disjoint` and `congruence` use `siblingDisjoint` and
  `grind only` for congruence closure on the resulting inequality.
* `coPset_disjoint_empty_l/r`, `coPset_disjoint_union_l/r` use
  `LawfulSet.disjoint_empty_left/right`, `disjointUnionLeft/Right`.
* The `lazymatch` in the right-difference hint uses a committed match on
  the left operand. `symmetry` uses `LawfulSet.disjoint_symm`.
* `coPset_difference_difference` and `coPset_disjoint_difference_l1/l2`
  use `diffDiffDisjoint` and `diffDisjointLeft/Right`.
  `ndot_preserve_disjoint_l/r` retain their names.
-/

open Iris.Std

namespace CRIS.NamespaceSolver

variable {X Y Z W : CoPset}

private theorem unionSubsetLeft (h : X ∪ Y ⊆ Z) : X ⊆ Z :=
  fun i hi => h i (CoPset.in_union.mpr (.inl hi))

private theorem unionSubsetRight (h : X ∪ Y ⊆ Z) : Y ⊆ Z :=
  fun i hi => h i (CoPset.in_union.mpr (.inr hi))

private theorem subsetDiff (h : X ⊆ Y) (hd : X ## Z) : X ⊆ Y \ Z :=
  fun i hi => CoPset.in_diff.mpr ⟨h i hi, fun hz => hd i ⟨hi, hz⟩⟩

private theorem unionLeast (hx : X ⊆ Z) (hy : Y ⊆ Z) : X ∪ Y ⊆ Z :=
  fun i hi => (CoPset.in_union.mp hi).elim (hx i) (hy i)

private theorem subsetUnionLeft (h : X ⊆ Y) : X ⊆ Y ∪ Z :=
  fun i hi => CoPset.in_union.mpr (.inl (h i hi))

private theorem subsetUnionRight (h : X ⊆ Z) : X ⊆ Y ∪ Z :=
  fun i hi => CoPset.in_union.mpr (.inr (h i hi))

private theorem diffSubset (h : X ⊆ Z) : X \ Y ⊆ Z :=
  fun i hi => h i (CoPset.in_diff.mp hi).1

private theorem siblingDisjoint {A : Type} [Pos.Countable A] (N : Namespace)
    {x y : A} (h : x ≠ y) : (↑(N.@x) : CoPset) ## (↑(N.@y) : CoPset) :=
  ndot_ne_disjoint N h

private theorem disjointUnionLeft (hx : X ## Z) (hy : Y ## Z) : X ∪ Y ## Z :=
  LawfulSet.disjoint_union_left.mpr ⟨hx, hy⟩

private theorem disjointUnionRight (hy : X ## Y) (hz : X ## Z) : X ## Y ∪ Z :=
  LawfulSet.disjoint_union_right.mpr ⟨hy, hz⟩

private theorem diffDiffDisjoint (h : X \ (Y ∪ Z) ## W) : (X \ Y) \ Z ## W := by
  intro i hi
  obtain ⟨hxy, hz⟩ := CoPset.in_diff.mp hi.1
  obtain ⟨hx, hy⟩ := CoPset.in_diff.mp hxy
  exact h i ⟨CoPset.in_diff.mpr ⟨hx, fun h' => (CoPset.in_union.mp h').elim hy hz⟩, hi.2⟩

private theorem diffDisjointLeft (h : Z ⊆ Y) : X \ Y ## Z :=
  fun i hi => (CoPset.in_diff.mp hi.1).2 (h i hi.2)

private theorem diffDisjointRight (h : X ## Z) : X \ Y ## Z :=
  fun i hi => h i ⟨(CoPset.in_diff.mp hi.1).1, hi.2⟩

public meta section

open Lean Meta Elab Tactic

/-- The number of union nodes on the left of subset hypotheses decreases.
An already processed dependent hypothesis may have to stay in the context. -/
private partial def splitUnionSubsets (goal : MVarId) (seen : FVarIdSet := {}) :
    TacticM MVarId := goal.withContext do
  for decl in (← getLCtx) do
    if decl.isImplementationDetail || seen.contains decl.fvarId then continue
    -- Coq: | H : _ ∪ _ ⊆ _ |- _ => apply union_subseteq in H as [??]
    let_expr HasSubset.Subset ty _ lhs _ := (← instantiateMVars decl.type) | continue
    unless ty.isConstOf ``CoPset do continue
    let_expr Union.union _ _ _ _ := lhs | continue
    let mut next := goal
    for rule in [``unionSubsetLeft, ``unionSubsetRight] do
      let pf ← mkAppM rule #[decl.toExpr]
      let tmp ← next.assert (← mkFreshUserName `hsub) (← inferType pf) pf
      next := (← tmp.intro1P).2
    next ← next.tryClear decl.fvarId
    return ← splitUnionSubsets next (seen.insert decl.fvarId)
  -- Coq: repeat stops when no such hypothesis remains.
  return goal

/-- Explicit fuel mirrors the depth bound of `eauto 12`. -/
private def search (goal : MVarId) (fuel : Nat) : TacticM Unit := goal.withContext do
  if (← observing? goal.assumption).isSome then return
  match fuel with
  | 0 => failure
  | fuel + 1 =>
    let target ← instantiateMVars (← goal.getType)
    let applyHint := fun (name : Name) => do
      let subgoals ← withReducible <| goal.applyConst name
      for subgoal in subgoals do
        search subgoal fuel
    let mut hints := #[]
    match_expr target with
    -- Coq: Rules for goals of the form [_ ⊆ _].
    | HasSubset.Subset _ _ _ _ =>
      hints := #[``CoPset.subseteq_refl, ``CoPset.subseteq_top, ``subsetDiff,
        ``LawfulSet.empty_subset, ``unionLeast, ``subsetUnionLeft, ``subsetUnionRight,
        ``diffSubset, ``nclose_subseteq']
    -- Coq: Rules for goals of the form [_ ## _].
    | Iris.Std.Disjoint.disjoint _ _ lhs rhs =>
      hints := #[``siblingDisjoint, ``ndot_ne_disjoint, ``LawfulSet.disjoint_empty_left,
        ``LawfulSet.disjoint_empty_right, ``disjointUnionLeft, ``disjointUnionRight]
      -- Coq: Hint Extern 10 (_ ## (_ ∖ _)) => lazymatch goal with ...
      if rhs.isAppOf ``SDiff.sdiff then
        match_expr lhs with
        -- Coq: | |- (_ ∖ _) ## _ => fail (this hint only).
        | SDiff.sdiff _ _ _ _ => pure ()
        -- Coq: | |- _ => symmetry
        | _ => hints := hints.push ``LawfulSet.disjoint_symm
      hints := hints ++ #[``diffDiffDisjoint, ``diffDisjointLeft, ``diffDisjointRight,
        ``ndot_preserve_disjoint_l, ``ndot_preserve_disjoint_r]
    -- Coq: apply ndot_ne_disjoint; congruence (inequality subgoal).
    | Ne _ _ _ =>
      let [] ← evalTacticAt (← `(tactic| grind only)) goal | failure
      return
    -- Coq: no matching hint.
    | _ => failure
    for hint in hints do
      if (← observing? (applyHint hint)).isSome then return
    failure

elab "solve_ndisj" : tactic => do
  let goal ← splitUnionSubsets (← getMainGoal)
  search goal 12
  replaceMainGoal []

end
end CRIS.NamespaceSolver
