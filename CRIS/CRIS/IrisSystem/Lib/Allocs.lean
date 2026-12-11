/-
Copyright (c) 2026 Iris-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.CMRA
public import CRIS.IrisCompat.Algebra.Csum
public import CRIS.IrisCompat.Algebra.Excl
public import CRIS.IrisCompat.Algebra.Functions
public import CRIS.IrisCompat.Algebra.Updates
meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS

open Iris Iris.Discrete Iris.Discrete.CMRA

/-!
# The `allocs` resource algebra (CRIS-style, setoid-free)

A pointwise lifting designed as a workaround for CRIS's weak-update problems
by reserving every index up front.  This is the Lean port of
`theories/iris_system/lib/allocs.v`.

For each key `k : K` we keep an `Option (Csum (Excl Unit) A)`:

* `none` = the slot is free,
* `some (Cinl (Excl ()))` = "owned by the authority",
* `some (Cinr a)` = "fragment with value `a`".

The authority `allocs_auth P` populates every key satisfying `P` with
`Cinl (Excl ())`, and the fragment `allocs_frag k a` populates a single key
with `Cinr a`.
-/

/-! ## Underlying CMRA -/

@[rocq_alias allocsUR]
abbrev AllocsUR (K : Type u) (A : Type v) [CMRA A] : Type (max u v) :=
  K → Option (Csum (Excl Unit) A)

instance (K : Type u) (A : Type v) [CMRA A] : UCMRA (AllocsUR K A) := inferInstance

@[rocq_alias allocsUR_lookup_op]
theorem allocsUR_lookup_op {K : Type u} {A : Type v} [CMRA A]
    (f g : AllocsUR K A) (x : K) : (f • g) x = f x • g x := rfl

/-! ## Core constructors -/

/-- The authority element: every `k` satisfying `P` is locked. -/
@[rocq_alias allocs_auth]
def allocsAuth {K : Type u} (A : Type v) [CMRA A] (P : K → Prop) [∀ k, Decidable (P k)] :
    AllocsUR K A :=
  fun k => if P k then some (Csum.inl (Excl.excl ())) else none

/-- A fragment with value `a` at key `k`, and `none` everywhere else. -/
@[rocq_alias allocs_frag]
def allocsFrag {K : Type u} [DecidableEq K] {A : Type v} [CMRA A]
    (k : K) (a : A) : AllocsUR K A :=
  fun k' => if k = k' then some (Csum.inr a) else none

/-- Setoid-free image of Rocq's `NonExpansive (allocs_frag γ)` instance. -/
@[rocq_alias allocs_frag_ne]
theorem allocsFrag_ne {K : Type u} [DecidableEq K] {A : Type v} [CMRA A]
    (γ : K) {a b : A} (H : a = b) : allocsFrag γ a = allocsFrag γ b := by
  cases H
  rfl

/-- Setoid-free `Proper` adapter for `allocs_frag`. -/
@[rocq_alias allocs_frag_proper]
def allocsFrag_proper {K : Type u} [DecidableEq K] {A : Type v} [CMRA A]
    (γ : K) : ∀ a b : A, a = b → allocsFrag γ a = allocsFrag γ b :=
  fun _ _ H => allocsFrag_ne γ H

/-! ## Helper lemmas about `allocsFrag` -/

theorem allocsFrag_apply_self {K : Type u} [DecidableEq K] {A : Type v} [CMRA A]
    (k : K) (a : A) : allocsFrag k a k = some (Csum.inr a) := by
  simp [allocsFrag]

theorem allocsFrag_apply_ne {K : Type u} [DecidableEq K] {A : Type v} [CMRA A]
    {k k' : K} (a : A) (h : k ≠ k') : allocsFrag k a k' = none := by
  simp [allocsFrag, h]

@[rocq_alias allocs_frag_op]
theorem allocsFrag_op {K : Type u} [DecidableEq K] {A : Type v} [CMRA A]
    (γ : K) (a b : A) :
    allocsFrag γ a • allocsFrag γ b = allocsFrag γ (a • b) := by
  funext k
  by_cases h : γ = k
  · subst h
    show allocsFrag γ a γ • allocsFrag γ b γ = allocsFrag γ (a • b) γ
    simp [allocsFrag]
    rfl
  · show allocsFrag γ a k • allocsFrag γ b k = allocsFrag γ (a • b) k
    rw [allocsFrag_apply_ne a h, allocsFrag_apply_ne b h, allocsFrag_apply_ne (a • b) h]
    rfl

/-! ## Validity -/

@[rocq_alias allocs_auth_valid]
theorem allocsAuth_valid {K : Type u} {A : Type v} [CMRA A] (P : K → Prop)
    [∀ k, Decidable (P k)] : ✓ (allocsAuth A P) := by
  intro k
  show OptionCMRA.optValid _
  by_cases h : P k
  · rw [show allocsAuth A P k = some (Csum.inl (Excl.excl ())) from by simp [allocsAuth, h]]
    show ✓ (Csum.inl (Excl.excl ()) : Csum (Excl Unit) A)
    show ✓ Excl.excl ()
    trivial
  · rw [show allocsAuth A P k = none from by simp [allocsAuth, h]]
    trivial

@[rocq_alias allocs_frag_valid]
theorem allocsFrag_valid {K : Type u} [DecidableEq K] {A : Type v} [CMRA A]
    (γ : K) (a : A) : ✓ allocsFrag γ a ↔ ✓ a := by
  constructor
  · intro hv
    have hg := hv γ
    rw [allocsFrag_apply_self] at hg
    exact hg
  · intro hv k
    show OptionCMRA.optValid _
    by_cases h : γ = k
    · subst h
      rw [allocsFrag_apply_self]
      show ✓ (Csum.inr a : Csum (Excl Unit) A)
      exact hv
    · rw [allocsFrag_apply_ne a h]
      trivial

@[rocq_alias allocs_both_valid]
theorem allocsBoth_valid {K : Type u} [DecidableEq K] {A : Type v} [CMRA A]
    {P : K → Prop} [∀ k, Decidable (P k)] (γ : K) (a : A) :
    ✓ (allocsAuth A P • allocsFrag γ a) → ¬ P γ ∧ ✓ a := by
  intro hv
  have hvg := hv γ
  show ¬ P γ ∧ ✓ a
  rw [allocsUR_lookup_op] at hvg
  by_cases hP : P γ
  · -- If P γ, then allocsAuth = some (Cinl ()) and allocsFrag = some (Cinr a) — invalid.
    exfalso
    have hauth : allocsAuth A P γ = some (Csum.inl (Excl.excl ())) := by simp [allocsAuth, hP]
    have hfrag : allocsFrag γ a γ = some (Csum.inr a) := by simp [allocsFrag]
    rw [hauth, hfrag] at hvg
    -- some (Cinl ()) • some (Cinr a) = some (Cinl • Cinr) = some invalid
    show False
    have : (some (Csum.inl (Excl.excl ())) • some (Csum.inr a) :
              Option (Csum (Excl Unit) A)) =
            some Csum.invalid := rfl
    rw [this] at hvg
    exact hvg
  · refine ⟨hP, ?_⟩
    have hauth : allocsAuth A P γ = none := by simp [allocsAuth, hP]
    have hfrag : allocsFrag γ a γ = some (Csum.inr a) := by simp [allocsFrag]
    rw [hauth, hfrag] at hvg
    show ✓ a
    have : (none • some (Csum.inr a) : Option (Csum (Excl Unit) A))
            = some (Csum.inr a) := rfl
    rw [this] at hvg
    show ✓ a
    exact hvg

/-! ## Frame-preserving updates -/

/-- A pointwise lift of `Update`: if `a x ~~>₀ b x` for every `x`, then
    `(fun x => a x) ~~>₀ (fun x => b x)`. -/
private theorem discreteFunUpdate' {K : Type u} {β : K → Type v}
    [∀ x, UCMRA (β x)] (f g : (x : K) → β x)
    (h : ∀ k, f k ~~>₀ g k) : f ~~>₀ g :=
  discreteFunUpdate f g h

@[rocq_alias allocs_frag_update]
theorem allocsFrag_update {K : Type u} [DecidableEq K] {A : Type v} [CMRA A]
    (γ : K) (a b : A) (UPD : a ~~>₀ b) : allocsFrag γ a ~~>₀ allocsFrag γ b := by
  apply discreteFunUpdate' (allocsFrag γ a) (allocsFrag γ b)
  intro k
  by_cases h : γ = k
  · subst h
    rw [allocsFrag_apply_self, allocsFrag_apply_self]
    show (some (Csum.inr a) : Option (Csum (Excl Unit) A)) ~~>₀ some (Csum.inr b)
    exact Update.option _ _ (Csum.update_r (α := Excl Unit) UPD)
  · rw [allocsFrag_apply_ne a h, allocsFrag_apply_ne b h]
    exact Update.id

/-- The `allocs_alloc` update: turn an authority covering `P` into a smaller
    authority covering `Q` plus a fresh fragment at `γ`. -/
@[rocq_alias allocs_alloc]
theorem allocsAuth_alloc {K : Type u} [DecidableEq K] {A : Type v} [CMRA A]
    (a : A) (P Q : K → Prop) (γ : K) (WF : ✓ a) [∀ k, Decidable (P k)] [∀ k, Decidable (Q k)]
    (IMPL : ∀ k, Q k → P k) (DISJ : P γ ∧ ¬ Q γ) :
    allocsAuth A P ~~>₀ allocsAuth A Q • allocsFrag γ a := by
  apply discreteFunUpdate' (allocsAuth A P)
  intro k
  by_cases hQk : Q k
  · -- Q k → P k by IMPL, so original is some (Cinl ()) and target is also (Cinl ()) at k.
    have hPk : P k := IMPL k hQk
    have h1 : allocsAuth A P k = some (Csum.inl (Excl.excl ())) := by
      simp [allocsAuth, hPk]
    have h2 : (allocsAuth A Q • allocsFrag γ a) k = some (Csum.inl (Excl.excl ())) := by
      rw [allocsUR_lookup_op]
      have hQ : allocsAuth A Q k = some (Csum.inl (Excl.excl ())) := by
        simp [allocsAuth, hQk]
      rw [hQ]
      by_cases hγk : γ = k
      · subst hγk
        -- DISJ: ¬ Q γ but we have hQk : Q γ — contradiction
        exact absurd hQk DISJ.2
      · rw [allocsFrag_apply_ne a hγk]
        rfl
    rw [h1, h2]
    exact Update.id
  · -- ¬ Q k.  Two sub-cases on γ = k.
    by_cases hγk : γ = k
    · -- γ = k, so target at k is `(allocsAuth Q) k • Some (Cinr a)` = none • some (Cinr a) = some (Cinr a).
      subst hγk
      -- We had P γ ∧ ¬ Q γ, so allocsAuth A P γ = some (Cinl ()).
      have hPγ : P γ := DISJ.1
      have h1 : allocsAuth A P γ = some (Csum.inl (Excl.excl ())) := by
        simp [allocsAuth, hPγ]
      have h2 : (allocsAuth A Q • allocsFrag γ a) γ = some (Csum.inr a) := by
        rw [allocsUR_lookup_op]
        have hQ : allocsAuth A Q γ = none := by simp [allocsAuth, hQk]
        rw [hQ, allocsFrag_apply_self]
        rfl
      rw [h1, h2]
      -- Update from `some (Cinl ())` to `some (Cinr a)`.  `Cinl ()` is exclusive
      -- in the Csum, so we lift the exclusive update through `Update.option`.
      have hCsum : (Csum.inl (Excl.excl ()) : Csum (Excl Unit) A) ~~>₀ Csum.inr a := by
        apply Discrete.Update.exclusive
        show ✓ a
        exact WF
      exact Update.option _ _ hCsum
    · -- γ ≠ k, ¬ Q k.  Target at k is `none • none = none`.  Source: depends on P k.
      have h2 : (allocsAuth A Q • allocsFrag γ a) k = none := by
        rw [allocsUR_lookup_op]
        rw [show allocsAuth A Q k = none from by simp [allocsAuth, hQk]]
        rw [allocsFrag_apply_ne a hγk]
        rfl
      rw [h2]
      by_cases hPk : P k
      · -- We have P k but ¬ Q k.  Source is `some (Cinl ())`, target is `none`.
        -- Use `Update.included` since `none ≼ some (Cinl ())` (none is the unit).
        rw [show allocsAuth A P k = some (Csum.inl (Excl.excl ())) from by simp [allocsAuth, hPk]]
        exact Update.included (unit_least _)
      · rw [show allocsAuth A P k = none from by simp [allocsAuth, hPk]]
        exact Update.id

/-- Splitting an authority along a partition into `Q ∪ R`. -/
@[rocq_alias allocs_auth_split]
theorem allocsAuth_split {K : Type u} {A : Type v} [CMRA A]
    (P Q R : K → Prop)
    [∀ k, Decidable (P k)] [∀ k, Decidable (Q k)] [∀ k, Decidable (R k)]
    (DISJ : ∀ k, ¬ (Q k ∧ R k))
    (IMPL : ∀ k, Q k ∨ R k → P k) :
    allocsAuth A P ~~>₀ allocsAuth A Q • allocsAuth A R := by
  apply discreteFunUpdate' (allocsAuth A P) (allocsAuth A Q • allocsAuth A R)
  intro k
  by_cases hQk : Q k
  · have hPk : P k := IMPL k (Or.inl hQk)
    have hRk : ¬ R k := fun hR => DISJ k ⟨hQk, hR⟩
    rw [show allocsAuth A P k = some (Csum.inl (Excl.excl ())) from by simp [allocsAuth, hPk]]
    rw [allocsUR_lookup_op,
        show allocsAuth A Q k = some (Csum.inl (Excl.excl ())) from by simp [allocsAuth, hQk],
        show allocsAuth A R k = none from by simp [allocsAuth, hRk]]
    exact Update.id
  · by_cases hRk : R k
    · have hPk : P k := IMPL k (Or.inr hRk)
      rw [show allocsAuth A P k = some (Csum.inl (Excl.excl ())) from by simp [allocsAuth, hPk]]
      rw [allocsUR_lookup_op,
          show allocsAuth A Q k = none from by simp [allocsAuth, hQk],
          show allocsAuth A R k = some (Csum.inl (Excl.excl ())) from by simp [allocsAuth, hRk]]
      exact Update.id
    · -- Both ¬ Q k and ¬ R k. The target is `none • none = none`.
      rw [allocsUR_lookup_op,
          show allocsAuth A Q k = none from by simp [allocsAuth, hQk],
          show allocsAuth A R k = none from by simp [allocsAuth, hRk]]
      have hnn :
          (none : Option (Csum (Excl Unit) A)) • (none : Option (Csum (Excl Unit) A)) =
          (none : Option (Csum (Excl Unit) A)) := rfl
      rw [hnn]
      by_cases hPk : P k
      · rw [show allocsAuth A P k = some (Csum.inl (Excl.excl ())) from by simp [allocsAuth, hPk]]
        exact Update.included (unit_least _)
      · rw [show allocsAuth A P k = none from by simp [allocsAuth, hPk]]
        exact Update.id

/-- Equality form: when `P = Q ∪ R` (disjointly) the authority *is* a sum. -/
@[rocq_alias allocs_auth_split_2]
theorem allocsAuth_split_2 {K : Type u} {A : Type v} [CMRA A]
    (P Q R : K → Prop)
    [∀ k, Decidable (P k)] [∀ k, Decidable (Q k)] [∀ k, Decidable (R k)]
    (Hiff : ∀ k, P k ↔ Q k ∨ R k) (Hdisj : ∀ k, ¬ (Q k ∧ R k)) :
    (allocsAuth A P : AllocsUR K A) = allocsAuth A Q • allocsAuth A R := by
  funext i
  rw [allocsUR_lookup_op]
  by_cases hQ : Q i
  · have hP : P i := (Hiff i).mpr (Or.inl hQ)
    have hR : ¬ R i := fun hR => Hdisj i ⟨hQ, hR⟩
    rw [show allocsAuth A P i = some (Csum.inl (Excl.excl ())) from by simp [allocsAuth, hP],
        show allocsAuth A Q i = some (Csum.inl (Excl.excl ())) from by simp [allocsAuth, hQ],
        show allocsAuth A R i = none from by simp [allocsAuth, hR]]
    rfl
  · by_cases hR : R i
    · have hP : P i := (Hiff i).mpr (Or.inr hR)
      rw [show allocsAuth A P i = some (Csum.inl (Excl.excl ())) from by simp [allocsAuth, hP],
          show allocsAuth A Q i = none from by simp [allocsAuth, hQ],
          show allocsAuth A R i = some (Csum.inl (Excl.excl ())) from by simp [allocsAuth, hR]]
      rfl
    · have hP : ¬ P i := fun hP => ((Hiff i).mp hP).elim hQ hR
      rw [show allocsAuth A P i = none from by simp [allocsAuth, hP],
          show allocsAuth A Q i = none from by simp [allocsAuth, hQ],
          show allocsAuth A R i = none from by simp [allocsAuth, hR]]
      rfl

/-- Alias for backwards compatibility. -/
@[rocq_alias allocs_auth_split_2_L]
theorem allocsAuth_split_2_L {K : Type u} {A : Type v} [CMRA A]
    (P Q R : K → Prop)
    [∀ k, Decidable (P k)] [∀ k, Decidable (Q k)] [∀ k, Decidable (R k)]
    (Hiff : ∀ k, P k ↔ Q k ∨ R k) (Hdisj : ∀ k, ¬ (Q k ∧ R k)) :
    (allocsAuth A P : AllocsUR K A) = allocsAuth A Q • allocsAuth A R :=
  allocsAuth_split_2 P Q R Hiff Hdisj

/-! ## Core-id of fragments -/

@[rocq_alias allocs_frag_core_id]
instance allocsFrag_core_id {K : Type u} [DecidableEq K] {A : Type v} [CMRA A]
    (k : K) (a : A) [CoreId a] : CoreId (allocsFrag k a) where
  core_id := by
    show Discrete.CMRA.pcore (allocsFrag k a) = some (allocsFrag k a)
    show some (fun x => Discrete.CMRA.core (allocsFrag k a x)) = some (allocsFrag k a)
    congr 1
    funext x
    by_cases h : k = x
    · subst h
      rw [allocsFrag_apply_self]
      show Discrete.CMRA.core (some (Csum.inr a)) = some (Csum.inr a)
      have : (Discrete.CMRA.core (some (Csum.inr a) : Option (Csum (Excl Unit) A)))
             = some (Csum.inr a) := by
        show OptionCMRA.optCore (some (Csum.inr a)) = some (Csum.inr a)
        show (some (Csum.inr a)).bind Discrete.CMRA.pcore = some (Csum.inr a)
        show Discrete.CMRA.pcore (Csum.inr a) = some (Csum.inr a)
        show (Discrete.CMRA.pcore a).map Csum.inr = some (Csum.inr a)
        have hp : Discrete.CMRA.pcore a = some a := Iris.ORA.core_id (x := a)
        rw [hp]; rfl
      exact this
    · rw [allocsFrag_apply_ne a h]
      show Discrete.CMRA.core (none : Option (Csum (Excl Unit) A)) = none
      rfl

end CRIS
