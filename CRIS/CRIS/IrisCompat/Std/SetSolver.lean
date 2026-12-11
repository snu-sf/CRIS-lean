/-
Copyright (c) 2025 Sunho Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sunho Park
-/
module

public import Iris.Std.GenSets
public import CRIS.IrisCompat.Std.Decidable
public import CRIS.IrisCompat.Std.Tactic
public meta import Iris.Std.RocqPorting

public meta import Lean.Elab.Tactic
public meta import Lean.Meta.Tactic.Util
public meta import Lean.Meta.Tactic.Rewrite

/-!
# `set_solver` — port of stdpp's automation tactic

Reference: `stdpp/stdpp/sets.v` lines 1–323. Detailed spec lives in
`Iris/Std/SetSolver.spec.md`.

This file ports stdpp's `set_solver` infrastructure:

* The typeclasses `SetUnfold` and `SetUnfoldElemOf`, with `Q` as an
  `outParam Prop` so that TC search drives the unfolding direction.
* The bridge instances `set_unfold_elem_of_default`,
  `set_unfold_elem_of_set_unfold`, `set_unfold_default`, and the
  `SetUnfoldSimpl` placeholder.
* The logical-connective unfolding lemmas (`set_unfold_impl`, `_and`,
  `_or`, `_iff`, `_not`, `_forall`, `_exist`).
* Set-shape unfolding instances against the `LawfulSet` interface.
* List-membership unfolding instances.
* The `set_unfold` tactic and the `set_solver` tactic with all six
  surface forms.

The leaf solver is a Lean approximation of Coq's `naive_solver`,
combining `intros`/`subst`/`tauto`/`grind` plus a user-supplied
tactic.

## Coq → Lean priority mapping

Lean's instance priorities are *higher = more important*; Coq's are
*lower = more important*.

| Coq priority | Lean priority |
|---|---|
| `\| 1`    | `high` (10000)            |
| `\| 5`    | `default + 100` (1100)    |
| `\| 10`   | `default` (1000)          |
| `\| 1000` | `low` (100)               |

-/

@[expose] public section

namespace Iris.Std

/-! ## SetUnfold typeclass and core bridge instances -/

/-- `SetUnfold P Q` carries an `Iff` between propositions `P` and `Q`.
The class is the central engine of `set_unfold` / `set_solver`: when
the tactic is given a goal `P`, it looks up an instance and rewrites
to `Q`. Mirrors Coq stdpp `SetUnfold` at sets.v:35.

`Q` is an `outParam` so TC synthesis drives it from the input shape
of `P` (Coq's `Hint Mode SetUnfold + -`). -/
class SetUnfold (P : Prop) (Q : outParam Prop) where
  set_unfold : P ↔ Q

/-- `SetUnfoldElemOf x X Q` is the membership-specialised version of
`SetUnfold`. Mirrors Coq stdpp `SetUnfoldElemOf` at sets.v:41. -/
class SetUnfoldElemOf {A : Type u} {C : Type v} [Membership A C]
    (x : A) (X : C) (Q : outParam Prop) where
  set_unfold_elem_of : x ∈ X ↔ Q

/-- The Coq Lemma `set_unfold` with `P, Q` as the explicit positional
arguments and the instance implicit, mirroring Coq's
`Global Arguments set_unfold _ _ {_} : assert`. -/
@[reducible] def set_unfold (P : Prop) (Q : outParam Prop) [inst : SetUnfold P Q] : P ↔ Q :=
  inst.set_unfold

/-- The Coq Lemma `set_unfold_elem_of` with `x, X, Q` as the explicit
positional arguments — matches Coq's
`Global Arguments set_unfold_elem_of {_ _ _} _ _ _ {_} : assert`. -/
@[reducible] def set_unfold_elem_of {A : Type u} {C : Type v} [Membership A C]
    (x : A) (X : C) (Q : outParam Prop) [inst : SetUnfoldElemOf x X Q] : x ∈ X ↔ Q :=
  inst.set_unfold_elem_of

/-- The catch-all instance: any membership reduces to itself. Coq:
`set_unfold_elem_of_default | 1000` (sets.v:46). -/
instance (priority := low) set_unfold_elem_of_default
    {A : Type u} {C : Type v} [Membership A C] (x : A) (X : C) :
    SetUnfoldElemOf x X (x ∈ X) where
  set_unfold_elem_of := Iff.rfl

/-- The bridge: any `SetUnfoldElemOf` instance lifts to a `SetUnfold`
on the membership shape. Coq: `set_unfold_elem_of_set_unfold`
(sets.v:49). -/
instance set_unfold_elem_of_set_unfold
    {A : Type u} {C : Type v} [Membership A C] (x : A) (X : C) (Q : Prop)
    [SetUnfoldElemOf x X Q] : SetUnfold (x ∈ X) Q where
  set_unfold := SetUnfoldElemOf.set_unfold_elem_of

/-- `SetUnfoldSimpl` is a `SetUnfold` variant that runs simplification
before TC search. Coq: sets.v:53. Placeholder in the Lean port. -/
class SetUnfoldSimpl (P : Prop) (Q : outParam Prop) where
  set_unfold_simpl : SetUnfold P Q

/-- The catch-all instance for `SetUnfold` itself. Coq:
`set_unfold_default | 1000` (sets.v:56). -/
instance (priority := low) set_unfold_default (P : Prop) : SetUnfold P P where
  set_unfold := Iff.rfl

/-- Forward direction of a `SetUnfold` lookup. Coq: `set_unfold_1`
(sets.v:57). -/
@[reducible] def set_unfold_1 {P Q : Prop} [SetUnfold P Q] : P → Q :=
  (SetUnfold.set_unfold (P := P) (Q := Q)).mp

/-- Backward direction of a `SetUnfold` lookup. Coq: `set_unfold_2`
(sets.v:58). -/
@[reducible] def set_unfold_2 {P Q : Prop} [SetUnfold P Q] : Q → P :=
  (SetUnfold.set_unfold (P := P) (Q := Q)).mpr

/-! ## Logical-connective unfolding instances

Coq registers these as `Lemma`s with `Hint Extern 0` rules. Lean has
no `Hint Extern` analogue; we register them as plain `instance`s. -/

/-- Coq: `set_unfold_impl` (sets.v:60). -/
instance set_unfold_impl (P Q P' Q' : Prop)
    [SetUnfold P P'] [SetUnfold Q Q'] : SetUnfold (P → Q) (P' → Q') where
  set_unfold := by
    constructor
    · intro h hp'; exact set_unfold_1 (h (set_unfold_2 hp'))
    · intro h hp; exact set_unfold_2 (h (set_unfold_1 hp))

/-- Coq: `set_unfold_and` (sets.v:63). -/
instance set_unfold_and (P Q P' Q' : Prop)
    [SetUnfold P P'] [SetUnfold Q Q'] : SetUnfold (P ∧ Q) (P' ∧ Q') where
  set_unfold := by
    constructor
    · rintro ⟨hp, hq⟩; exact ⟨set_unfold_1 hp, set_unfold_1 hq⟩
    · rintro ⟨hp, hq⟩; exact ⟨set_unfold_2 hp, set_unfold_2 hq⟩

/-- Coq: `set_unfold_or` (sets.v:66). -/
instance set_unfold_or (P Q P' Q' : Prop)
    [SetUnfold P P'] [SetUnfold Q Q'] : SetUnfold (P ∨ Q) (P' ∨ Q') where
  set_unfold := by
    constructor
    · rintro (hp | hq)
      · exact .inl (set_unfold_1 hp)
      · exact .inr (set_unfold_1 hq)
    · rintro (hp | hq)
      · exact .inl (set_unfold_2 hp)
      · exact .inr (set_unfold_2 hq)

/-- Coq: `set_unfold_iff` (sets.v:69). -/
instance set_unfold_iff (P Q P' Q' : Prop)
    [SetUnfold P P'] [SetUnfold Q Q'] : SetUnfold (P ↔ Q) (P' ↔ Q') where
  set_unfold := by
    constructor
    · intro h
      exact ⟨fun hp' => set_unfold_1 (h.mp (set_unfold_2 hp')),
             fun hq' => set_unfold_1 (h.mpr (set_unfold_2 hq'))⟩
    · intro h
      exact ⟨fun hp => set_unfold_2 (h.mp (set_unfold_1 hp)),
             fun hq => set_unfold_2 (h.mpr (set_unfold_1 hq))⟩

/-- Coq: `set_unfold_not` (sets.v:72). -/
instance set_unfold_not (P P' : Prop) [SetUnfold P P'] : SetUnfold (¬P) (¬P') where
  set_unfold := by
    constructor
    · intro h hp'; exact h (set_unfold_2 hp')
    · intro h hp; exact h (set_unfold_1 hp)

/-- Coq: `set_unfold_forall` (sets.v:74). -/
instance set_unfold_forall {α : Type u} (P P' : α → Prop)
    [∀ x, SetUnfold (P x) (P' x)] : SetUnfold (∀ x, P x) (∀ x, P' x) where
  set_unfold := by
    constructor
    · intro h x; exact set_unfold_1 (h x)
    · intro h x; exact set_unfold_2 (h x)

/-- Coq: `set_unfold_exist` (sets.v:77). -/
instance set_unfold_exist {α : Type u} (P P' : α → Prop)
    [∀ x, SetUnfold (P x) (P' x)] : SetUnfold (∃ x, P x) (∃ x, P' x) where
  set_unfold := by
    constructor
    · rintro ⟨x, hp⟩; exact ⟨x, set_unfold_1 hp⟩
    · rintro ⟨x, hp⟩; exact ⟨x, set_unfold_2 hp⟩

/-! ## SemiSet/Set unfolding instances -/

section SetUnfoldSimple
variable {S : Type _} {A : Type _} [LawfulSet S A]

/-- Coq: `set_unfold_empty` (sets.v:103). -/
instance set_unfold_empty (x : A) : SetUnfoldElemOf x (∅ : S) False where
  set_unfold_elem_of :=
    ⟨fun h => (LawfulSet.mem_empty (S := S) (x := x) h).elim, fun h => h.elim⟩

/-- Coq: `set_unfold_singleton` (sets.v:105). -/
instance set_unfold_singleton (x y : A) : SetUnfoldElemOf x ({y} : S) (x = y) where
  set_unfold_elem_of := LawfulSet.mem_singleton

/-- Coq: `set_unfold_union` (sets.v:107). -/
instance set_unfold_union (x : A) (X Y : S) (P Q : Prop)
    [SetUnfoldElemOf x X P] [SetUnfoldElemOf x Y Q] :
    SetUnfoldElemOf x (X ∪ Y) (P ∨ Q) where
  set_unfold_elem_of := by
    rw [LawfulSet.mem_union]
    constructor
    · rintro (h | h)
      · exact .inl ((set_unfold_elem_of x X P).mp h)
      · exact .inr ((set_unfold_elem_of x Y Q).mp h)
    · rintro (h | h)
      · exact .inl ((set_unfold_elem_of x X P).mpr h)
      · exact .inr ((set_unfold_elem_of x Y Q).mpr h)

/-- Coq: `set_unfold_equiv_same | 1` (sets.v:115). -/
instance (priority := high) set_unfold_equiv_same (X : S) :
    SetUnfold (X = X) True where
  set_unfold := ⟨fun _ => trivial, fun _ => rfl⟩

/-- Coq: `set_unfold_equiv_empty_l | 5` (sets.v:117). -/
instance (priority := default + 100) set_unfold_equiv_empty_l
    (X : S) (P : A → Prop) [∀ x, SetUnfoldElemOf x X (P x)] :
    SetUnfold ((∅ : S) = X) (∀ x, ¬P x) where
  set_unfold := by
    constructor
    · intro hX x hPx
      have hin : x ∈ X := (set_unfold_elem_of x X (P x)).mpr hPx
      rw [← hX] at hin
      exact LawfulSet.mem_empty (S := S) (x := x) hin
    · intro hnotP
      apply LawfulSet.ext
      intro x
      constructor
      · intro h; exact (LawfulSet.mem_empty (S := S) (x := x) h).elim
      · intro h; exfalso; exact (hnotP x) ((set_unfold_elem_of x X (P x)).mp h)

/-- Coq: `set_unfold_equiv_empty_r | 5` (sets.v:129). -/
instance (priority := default + 100) set_unfold_equiv_empty_r
    (X : S) (P : A → Prop) [∀ x, SetUnfoldElemOf x X (P x)] :
    SetUnfold (X = (∅ : S)) (∀ x, ¬P x) where
  set_unfold := by
    constructor
    · intro hX x hPx
      have hin : x ∈ X := (set_unfold_elem_of x X (P x)).mpr hPx
      rw [hX] at hin
      exact LawfulSet.mem_empty (S := S) (x := x) hin
    · intro hnotP
      apply LawfulSet.ext
      intro x
      constructor
      · intro h; exfalso; exact (hnotP x) ((set_unfold_elem_of x X (P x)).mp h)
      · intro h; exact (LawfulSet.mem_empty (S := S) (x := x) h).elim

/-- Coq: `set_unfold_equiv | 10` (sets.v:141). -/
instance set_unfold_equiv (P Q : A → Prop) (X Y : S)
    [∀ x, SetUnfoldElemOf x X (P x)] [∀ x, SetUnfoldElemOf x Y (Q x)] :
    SetUnfold (X = Y) (∀ x, P x ↔ Q x) where
  set_unfold := by
    constructor
    · intro hXY x
      have hPiff : x ∈ X ↔ P x := set_unfold_elem_of x X (P x)
      have hQiff : x ∈ Y ↔ Q x := set_unfold_elem_of x Y (Q x)
      have hMem : x ∈ X ↔ x ∈ Y := by rw [hXY]
      exact hPiff.symm.trans (hMem.trans hQiff)
    · intro hPQ
      apply LawfulSet.ext
      intro x
      have hPiff : x ∈ X ↔ P x := set_unfold_elem_of x X (P x)
      have hQiff : x ∈ Y ↔ Q x := set_unfold_elem_of x Y (Q x)
      exact hPiff.trans ((hPQ x).trans hQiff.symm)

/-- Coq: `set_unfold_subseteq` (sets.v:153). -/
instance set_unfold_subseteq (P Q : A → Prop) (X Y : S)
    [∀ x, SetUnfoldElemOf x X (P x)] [∀ x, SetUnfoldElemOf x Y (Q x)] :
    SetUnfold (X ⊆ Y) (∀ x, P x → Q x) where
  set_unfold := by
    constructor
    · intro h x hPx
      exact (set_unfold_elem_of x Y (Q x)).mp (h x ((set_unfold_elem_of x X (P x)).mpr hPx))
    · intro h x hxX
      exact (set_unfold_elem_of x Y (Q x)).mpr (h x ((set_unfold_elem_of x X (P x)).mp hxX))

/-- Coq: `set_unfold_subset` (sets.v:157). The Lean encoding of `⊂` is
`X ≠ Y ∧ X ⊆ Y` (per `GenSets.lean`'s `ssubset_subset`). -/
instance set_unfold_subset (P Q : A → Prop) (X Y : S)
    [∀ x, SetUnfoldElemOf x X (P x)] [∀ x, SetUnfoldElemOf x Y (Q x)] :
    SetUnfold (X ⊂ Y) ((∀ x, P x → Q x) ∧ ¬∀ x, Q x → P x) where
  set_unfold := by
    rw [LawfulSet.ssubset_subset]
    constructor
    · rintro ⟨hsub, hne⟩
      refine ⟨fun x hPx => (set_unfold_elem_of x Y (Q x)).mp
        (hsub x ((set_unfold_elem_of x X (P x)).mpr hPx)), ?_⟩
      intro hcontra; apply hne
      apply LawfulSet.ext
      intro x
      refine ⟨fun h => hsub x h, fun h => ?_⟩
      exact (set_unfold_elem_of x X (P x)).mpr
        (hcontra x ((set_unfold_elem_of x Y (Q x)).mp h))
    · rintro ⟨hsub, hne⟩
      refine ⟨fun x hxX => (set_unfold_elem_of x Y (Q x)).mpr
        (hsub x ((set_unfold_elem_of x X (P x)).mp hxX)), ?_⟩
      intro heq; apply hne
      intro x hQx
      have hxY : x ∈ Y := (set_unfold_elem_of x Y (Q x)).mpr hQx
      rw [← heq] at hxY
      exact (set_unfold_elem_of x X (P x)).mp hxY

/-- Coq: `set_unfold_disjoint` (sets.v:164). -/
instance set_unfold_disjoint (P Q : A → Prop) (X Y : S)
    [∀ x, SetUnfoldElemOf x X (P x)] [∀ x, SetUnfoldElemOf x Y (Q x)] :
    SetUnfold (X ## Y) (∀ x, P x → Q x → False) where
  set_unfold := by
    show (∀ x, ¬(x ∈ X ∧ x ∈ Y)) ↔ _
    constructor
    · intro h x hPx hQx
      exact h x ⟨(set_unfold_elem_of x X (P x)).mpr hPx,
                 (set_unfold_elem_of x Y (Q x)).mpr hQx⟩
    · rintro h x ⟨hxX, hxY⟩
      exact h x ((set_unfold_elem_of x X (P x)).mp hxX)
                ((set_unfold_elem_of x Y (Q x)).mp hxY)

end SetUnfoldSimple

/-! ### Set_ instances (intersection and difference) -/

section SetUnfold
variable {S : Type _} {A : Type _} [LawfulSet S A]

/-- Coq: `set_unfold_intersection` (sets.v:189). -/
instance set_unfold_intersection (x : A) (X Y : S) (P Q : Prop)
    [SetUnfoldElemOf x X P] [SetUnfoldElemOf x Y Q] :
    SetUnfoldElemOf x (X ∩ Y) (P ∧ Q) where
  set_unfold_elem_of := by
    rw [LawfulSet.mem_inter]
    constructor
    · rintro ⟨hX, hY⟩
      exact ⟨(set_unfold_elem_of x X P).mp hX, (set_unfold_elem_of x Y Q).mp hY⟩
    · rintro ⟨hP, hQ⟩
      exact ⟨(set_unfold_elem_of x X P).mpr hP, (set_unfold_elem_of x Y Q).mpr hQ⟩

/-- Coq: `set_unfold_difference` (sets.v:196). -/
instance set_unfold_difference (x : A) (X Y : S) (P Q : Prop)
    [SetUnfoldElemOf x X P] [SetUnfoldElemOf x Y Q] :
    SetUnfoldElemOf x (X \ Y) (P ∧ ¬Q) where
  set_unfold_elem_of := by
    rw [LawfulSet.mem_diff]
    constructor
    · rintro ⟨hX, hY⟩
      refine ⟨(set_unfold_elem_of x X P).mp hX, fun hQ => hY ?_⟩
      exact (set_unfold_elem_of x Y Q).mpr hQ
    · rintro ⟨hP, hnQ⟩
      refine ⟨(set_unfold_elem_of x X P).mpr hP, fun hY => hnQ ?_⟩
      exact (set_unfold_elem_of x Y Q).mp hY

end SetUnfold

/-! ### List-membership unfolding instances -/

section SetUnfoldList
variable {A : Type _}

/-- Coq: `set_unfold_nil` (sets.v:234). -/
instance set_unfold_nil (x : A) : SetUnfoldElemOf x ([] : List A) False where
  set_unfold_elem_of := ⟨fun h => (List.not_mem_nil h).elim, fun h => h.elim⟩

/-- Coq: `set_unfold_cons` (sets.v:236). -/
instance set_unfold_cons (x y : A) (l : List A) (P : Prop)
    [SetUnfoldElemOf x l P] :
    SetUnfoldElemOf x (y :: l) (x = y ∨ P) where
  set_unfold_elem_of := by
    rw [List.mem_cons]
    constructor
    · rintro (h | h)
      · exact .inl h
      · exact .inr ((set_unfold_elem_of x l P).mp h)
    · rintro (h | h)
      · exact .inl h
      · exact .inr ((set_unfold_elem_of x l P).mpr h)

/-- Coq: `set_unfold_app` (sets.v:239). -/
instance set_unfold_app (x : A) (l k : List A) (P Q : Prop)
    [SetUnfoldElemOf x l P] [SetUnfoldElemOf x k Q] :
    SetUnfoldElemOf x (l ++ k) (P ∨ Q) where
  set_unfold_elem_of := by
    rw [List.mem_append]
    constructor
    · rintro (h | h)
      · exact .inl ((set_unfold_elem_of x l P).mp h)
      · exact .inr ((set_unfold_elem_of x k Q).mp h)
    · rintro (h | h)
      · exact .inl ((set_unfold_elem_of x l P).mpr h)
      · exact .inr ((set_unfold_elem_of x k Q).mpr h)

/-- Coq: `set_unfold_included` (sets.v:255). -/
instance set_unfold_included (l k : List A) (P Q : A → Prop)
    [∀ x, SetUnfoldElemOf x l (P x)] [∀ x, SetUnfoldElemOf x k (Q x)] :
    SetUnfold (l ⊆ k) (∀ x, P x → Q x) where
  set_unfold := by
    constructor
    · intro h x hPx
      exact (set_unfold_elem_of x k (Q x)).mp (h ((set_unfold_elem_of x l (P x)).mpr hPx))
    · intro h x hxL
      exact (set_unfold_elem_of x k (Q x)).mpr (h x ((set_unfold_elem_of x l (P x)).mp hxL))

/-- Coq: `set_unfold_list_fmap` (sets.v:267). -/
instance set_unfold_list_fmap {B : Type _} (f : A → B) (l : List A) (P : A → Prop) (y : B)
    [∀ x, SetUnfoldElemOf x l (P x)] :
    SetUnfoldElemOf y (l.map f) (∃ x, y = f x ∧ P x) where
  set_unfold_elem_of := by
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, heq⟩
      exact ⟨x, heq.symm, (set_unfold_elem_of x l (P x)).mp hx⟩
    · rintro ⟨x, heq, hP⟩
      exact ⟨x, (set_unfold_elem_of x l (P x)).mpr hP, heq.symm⟩

end SetUnfoldList

end Iris.Std

/-! ## The `set_unfold` and `set_solver` tactics

These are the Coq tactics ported as Lean macros and elaborators.
The structure mirrors `sets.v:284–319` exactly. -/

namespace Iris.Std

open Lean Lean.Elab.Tactic Lean.Meta

/-- Lean equivalent of Coq's `fast_done` (`tactics.v:45`). A cheap
up-front check; failure is harmless under `try`. -/
syntax "fast_done" : tactic
macro_rules
  | `(tactic| fast_done) => `(tactic|
      first
      | exact ‹_›
      | (symm; exact ‹_›)
      | rfl
      | assumption)

/-- Lean equivalent of Coq's `setoid_subst` (`tactics.v:381`). In the
setoid-free CRIS port, `≡` collapses to `=`. -/
syntax "setoid_subst" : tactic
macro_rules
  | `(tactic| setoid_subst) => `(tactic| try subst_eqs)

/-- Apply `dec_stable` to the goal only if the goal has shape `_ ∈ _`.
Mirrors Coq's `try match goal with |- _ ∈ _ => apply dec_stable end`
(sets.v:311). -/
elab "dec_stable_on_elem_of" : tactic => do
  let goal ← getMainGoal
  let goalType ← goal.getType
  -- Membership is `Membership.mem x s` (or with implicit args).
  if goalType.isAppOf ``Membership.mem then
    try evalTactic (← `(tactic| apply Iris.Std.dec_stable))
    catch _ => pure ()

/-- Apply `set_unfold_1` to every propositional hypothesis exactly
once. Each hypothesis is rewritten via `replace`. Mirrors Coq's
`unfold_hyps` Ltac fixpoint at sets.v:285–294. -/
elab "set_unfold_hyps" : tactic => do
  -- Collect propositional hypothesis names first (their fvarIds may
  -- shift when we apply `replace`, but the userName persists).
  let goal ← getMainGoal
  let names ← goal.withContext do
    let lctx ← getLCtx
    let mut names : Array Name := #[]
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let typTyp ← inferType ldecl.type
      if typTyp.isProp then
        names := names.push ldecl.userName
    return names
  -- Apply set_unfold_1 to each name. We use `try` to swallow any
  -- failures from instance synthesis edge cases.
  for name in names do
    try
      evalTactic (← `(tactic|
        replace $(mkIdent name):ident := Iris.Std.set_unfold_1 $(mkIdent name):ident))
    catch _ => pure ()

/-- The `set_unfold` tactic. Coq: sets.v:284–295.

The Coq tactic ends with `csimpl in *` which folds operational typeclass
projections. In Lean, our analogue is `dsimp only []` on the goal — but
*not* `at *` because `dsimp at *` with a `False` hypothesis would close
the goal eagerly (closing intermediate states is fine for the Coq port,
but it makes downstream tactic chains report "No goals to be solved"
spuriously). -/
syntax (name := setUnfoldTac) "set_unfold" : tactic
macro_rules
  | `(tactic| set_unfold) => `(tactic|
      ( (try set_unfold_hyps);
        (try (apply Iris.Std.set_unfold_2));
        (try (dsimp only [])) ))

/-- The `set_unfold in H` form: rewrite a single hypothesis. Coq:
sets.v:297. -/
syntax (name := setUnfoldInTac) "set_unfold" "in" ident : tactic
macro_rules
  | `(tactic| set_unfold in $h:ident) => `(tactic|
      replace $h:ident := Iris.Std.set_unfold_1 $h)

/-- The `naive_solver` tactic — Lean approximation of Coq's
`tactics.v:853`. Lean's `grind` and `tauto` together cover the same
range of first-order goals. The user-supplied `tac` is tried first. -/
syntax "naive_solver" tacticSeq : tactic
syntax "naive_solver" : tactic

macro_rules
  | `(tactic| naive_solver) => `(tactic|
      first
      | fast_done
      | ((repeat intro); (try setoid_subst); (first | fast_done | grind)))
  | `(tactic| naive_solver $tac:tacticSeq) => `(tactic|
      first
      | fast_done
      | $tac
      | ((repeat intro); (try setoid_subst); (first | $tac | fast_done | grind)))

/-- The `set_solver` tactic. Coq: sets.v:306-319.

```
Tactic Notation "set_solver" "by" tactic3(tac) :=
  try fast_done;
  intros; setoid_subst;
  set_unfold;
  intros; setoid_subst;
  try match goal with |- _ ∈ _ => apply dec_stable end;
  naive_solver tac.
```

Lean port: identical structure. The `dec_stable` step is wrapped in
`try` because Lean does not match on goal shape syntactically — it
just attempts the rewrite and succeeds when the goal is decidable
membership.
-/
syntax (name := setSolverBy) "set_solver" "by" tacticSeq : tactic
syntax (name := setSolverMinusBy) "set_solver" "-" (ppSpace colGt term:max)+ "by" tacticSeq : tactic
syntax (name := setSolverPlusBy) "set_solver" "+" (ppSpace colGt term:max)+ "by" tacticSeq : tactic
syntax (name := setSolverMinus) "set_solver" "-" (ppSpace colGt term:max)+ : tactic
syntax (name := setSolverPlus) "set_solver" "+" (ppSpace colGt term:max)+ : tactic
syntax (name := setSolverDefault) "set_solver" : tactic

macro_rules
  | `(tactic| set_solver by $tac:tacticSeq) => `(tactic|
      ( (try fast_done);
        (repeat intro);
        setoid_subst;
        set_unfold;
        (repeat intro);
        setoid_subst;
        dec_stable_on_elem_of;
        naive_solver $tac ))
  | `(tactic| set_solver - $hs:term* by $tac:tacticSeq) => `(tactic|
      (clear $hs:term*; set_solver by $tac))
  | `(tactic| set_solver + $hs:term* by $tac:tacticSeq) => `(tactic|
      (clear $hs:term*; set_solver by $tac))
  | `(tactic| set_solver) => `(tactic|
      set_solver by assumption)
  | `(tactic| set_solver - $hs:term*) => `(tactic|
      (clear $hs:term*; set_solver))
  | `(tactic| set_solver + $hs:term*) => `(tactic|
      (clear $hs:term*; set_solver))

end Iris.Std
