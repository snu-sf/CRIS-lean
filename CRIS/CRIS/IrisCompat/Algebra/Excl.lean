/-
Copyright (c) 2025 Oliver Soeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Soeser, Mario Carneiro
-/
module

public import CRIS.IrisCompat.Algebra.CMRA
public import Iris.Algebra.Excl

@[expose] public section

namespace Iris.Discrete

export Iris (Excl)

namespace Excl

export Iris.Excl (excl invalid map Valid map_id map_comp)

/-- Specialize the upstream exclusive camera to an ordinary carrier. -/
instance (priority := low) {α : Type _} : CMRA (Iris.Excl α) :=
  letI := OFE.ofDiscrete α
  Iris.ORA.ofCMRAData Iris.Excl.cmraData

instance excl_exclusive {x : Excl α} : CMRA.Exclusive x where
  exclusive_l _ := id

theorem excl_inc_iff {a b : α} :
    (some (excl a) : Option (Excl α)) ≼ some (excl b) ↔ a = b := by
  letI := OFE.ofDiscrete α
  exact Iris.Excl.excl_included

@[rocq_alias cris.excl_map_cmra_morphism]
def hom (f : α → β) : Excl α -D> Excl β where
  f := map f
  valid {x} hv := by cases x with | excl _ => trivial | invalid => cases hv
  pcore _ := rfl
  op x y := by cases x <;> cases y <;> rfl

end Excl

end Iris.Discrete
