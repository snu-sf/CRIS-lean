/-
Copyright (c) 2026 Zongyuan Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zongyuan Liu, Markus de Medeiros, Sergei Stepanenko
-/
module

public import Iris.Algebra.BigOp
public import CRIS.IrisCompat.Algebra.Monoid
public import CRIS.IrisCompat.Std.GMultiset

/-! Commutation of Iris big operators with maps preserving the unindexed resource operation. -/

@[expose] public section

namespace Iris.Discrete.Algebra

open Iris.Algebra Iris.Std Iris.Algebra.MonoidOps

variable {M₁ : Type u} {M₂ : Type v} [OFE M₁] [OFE M₂]
variable {op₁ : M₁ → M₁ → M₁} {op₂ : M₂ → M₂ → M₂} {unit₁ : M₁} {unit₂ : M₂}
variable [MonoidOps op₁ unit₁] [MonoidOps op₂ unit₂]
variable {B : Type w} {f : M₁ → M₂}

/-- Monoid homomorphisms distribute over big ops. -/
@[rocq_alias cris.big_opL_commute]
theorem bigOpL_hom [H : MonoidHomomorphism op₁ op₂ unit₁ unit₂ f]
    (Φ : Nat → B → M₁) (l : List B) :
    f ([^ op₁ list] k ↦ x ∈ l, Φ k x) = [^ op₂ list] k ↦ x ∈ l, f (Φ k x) := by
  induction l generalizing Φ with
  | nil => simpa [bigOpL] using H.map_unit
  | cons _ xs ih =>
      simp [bigOpL, H.map_op, ih (fun n x => Φ (n + 1) x)]

/-- Relation-valued monoid homomorphisms commute with list big operators in
the direction selected by their target relation. -/
theorem bigOpL_rel_hom {R : M₂ → M₂ → Prop}
    [H : RelMonoidHomomorphism op₁ op₂ unit₁ unit₂ R f]
    (Φ : Nat → B → M₁) (l : List B) :
    R (f ([^ op₁ list] k ↦ x ∈ l, Φ k x))
      ([^ op₂ list] k ↦ x ∈ l, f (Φ k x)) := by
  induction l generalizing Φ with
  | nil => exact H.map_unit
  | cons x xs ih =>
      exact H.rel_trans H.map_op (H.op_mono H.rel_refl (ih (fun n y => Φ (n + 1) y)))

/-- Weak monoid homomorphisms distribute over non-empty big ops. -/
@[rocq_alias cris.big_opL_commute1]
theorem bigOpL_hom_weak [H : WeakMonoidHomomorphism op₁ op₂ unit₁ unit₂ f] {l : List B}
    (Φ : Nat → B → M₁) (hne : l ≠ []) :
    f ([^ op₁ list] k ↦ x ∈ l, Φ k x) = [^ op₂ list] k ↦ x ∈ l, f (Φ k x) := by
  induction l generalizing Φ with
  | nil => exact False.elim (hne rfl)
  | cons _ xs ih =>
      cases xs with
      | nil => simp [bigOpL, op_right_id]
      | cons y ys =>
          rw [bigOpL, H.map_op, ih (fun n x => Φ (n + 1) x) (List.cons_ne_nil y ys)]
          rfl


theorem bigOpM_hom {M : Type _ → Type _} [LawfulFiniteMap M K]
    [H : Discrete.Algebra.MonoidHomomorphism op₁ op₂ unit₁ unit₂ f]
    (Φ : K → B → M₁) (m : M B) :
    f (bigOpM op₁ Φ m) = bigOpM op₂ (fun k x => f (Φ k x)) m :=
  bigOpL_hom _ _

end Iris.Discrete.Algebra
