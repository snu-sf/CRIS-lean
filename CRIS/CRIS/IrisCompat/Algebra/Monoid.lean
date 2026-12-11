/-
Copyright (c) 2026 Zongyuan Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zongyuan Liu
-/
module

public import Iris.Algebra.Monoid

@[expose] public section

namespace Iris.Discrete.Algebra

/-! Homomorphisms used by the unindexed semantics of ownership. -/

/-- A weak monoid homomorphism preserves the operation but not necessarily the unit. -/
class WeakMonoidHomomorphism {M₁ : Type u} {M₂ : Type v}
    (op₁ : M₁ → M₁ → M₁) (op₂ : M₂ → M₂ → M₂) (unit₁ : M₁) (unit₂ : M₂)
    (f : M₁ → M₂) : Prop where
  /-- The homomorphism property -/
  map_op : ∀ {x y}, f (op₁ x y) = op₂ (f x) (f y)

/-- A monoid homomorphism preserves both the operation and the unit. -/
class MonoidHomomorphism {M₁ : Type u} {M₂ : Type v}
    (op₁ : M₁ → M₁ → M₁) (op₂ : M₂ → M₂ → M₂) (unit₁ : M₁) (unit₂ : M₂)
    (f : M₁ → M₂) : Prop
    extends WeakMonoidHomomorphism op₁ op₂ unit₁ unit₂ f where
  /-- The unit is preserved -/
  map_unit : f unit₁ = unit₂

/-- Relation-valued monoid homomorphism.  Rocq stdpp parameterizes its
homomorphism classes by the target relation; the setoid-free equality
specialization above is insufficient for BI entailment, so this record keeps
the relation explicit. -/
class RelMonoidHomomorphism {M₁ : Type u} {M₂ : Type v}
    (op₁ : M₁ → M₁ → M₁) (op₂ : M₂ → M₂ → M₂) (unit₁ : M₁) (unit₂ : M₂)
    (R : M₂ → M₂ → Prop) (f : M₁ → M₂) : Prop where
  map_op : ∀ {x y}, R (f (op₁ x y)) (op₂ (f x) (f y))
  map_unit : R (f unit₁) unit₂
  rel_refl : ∀ {x}, R x x
  rel_trans : ∀ {x y z}, R x y → R y z → R x z
  op_mono : ∀ {x x' y y'}, R x x' → R y y' → R (op₂ x y) (op₂ x' y')

end Iris.Discrete.Algebra
