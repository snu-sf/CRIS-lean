/-
Copyright (c) 2022 Lars König. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König
-/
module

public import Iris.Std.Classes

@[expose] public section

namespace Iris.Std

/-- Require that a relation `R` on `a` is reflexive. -/
class Reflexive (R : Relation α) where
  refl {x : α} : R x x
export Reflexive (refl)
attribute [simp] refl

/-- Require that a relation `R` on `α` is transitive. -/
class Transitive (R : Relation α) where
  trans {x y z : α} : R x y → R y z → R x z
export Transitive (trans)

/-- Require that a relation `R` on `α` is a preorder, i.e. that it is reflexive and transitive. -/
class Preorder (R : Relation α) extends Reflexive R, Transitive R


end Iris.Std
