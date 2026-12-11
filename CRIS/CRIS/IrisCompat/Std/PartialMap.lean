/-
Copyright (c) 2026 Zongyuan Liu, Markus de Medeiros. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zongyuan Liu, Markus de Medeiros
-/
module

public import Iris.Std.PartialMap

@[expose] public section

namespace Iris.Std

/-- IsoFunStore: The map T is isomorphic to the type of functions out of `K`. In
other words, equality of T is the same as equality of functions, so the CMRA on
these partial functions is leibniz. -/
class IsoFunMap (T : Type _ → Type _) (K : outParam (Type _)) [PartialMap T K]
  extends RepFunMap T K where
  of_fun_get {t : T V} : of_fun (get? t) = t
export IsoFunMap (of_fun_get)

@[ext]
theorem IsoFunMap.ext [PartialMap T K] [IsoFunMap T K] {t1 t2 : T V}
    (h : ∀ k, get? t1 k = get? t2 k) : t1 = t2 := by
  rw [← of_fun_get (t := t1), ← of_fun_get (t := t2)]
  congr 1
  funext k
  exact h k

class ExtensionalPartialMap (M : Type _ → Type _) (K : outParam (Type _))
    extends PartialMap M K where
  equiv_iff_eq {m₁ m₂ : M V} : PartialMap.equiv m₁ m₂ ↔ m₁ = m₂

instance [LawfulPartialMap M K] : ExtensionalPartialMap M K where
  equiv_iff_eq := LawfulPartialMap.equiv_iff_eq

end Iris.Std
