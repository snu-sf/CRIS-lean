/-
Copyright (c) 2026 Iris-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.Frac
public import CRIS.IrisCompat.Std.Qp
public import CRIS.IrisCompat.Std.Orders

meta import Iris.Std.RocqPorting

@[expose] public section

namespace Iris.Discrete

open Iris.Std

/-!
# Qp as a `NumericFraction` / `UFraction`

Wires `Qp` (positive rationals from `Iris.Std.Qp`) into the
`Fraction` / `UFraction` typeclass hierarchy used by the Frac /
DFrac / DFracAgree CMRAs.  This mirrors Coq's `frac := Qp` notation
in `iris.algebra.frac`.

After this file is in scope, `Frac Qp` (the wrapped CMRA),
`DFrac Qp`, and `DFracAgreeR Qp A` are all usable.
-/

instance : One Qp := ⟨pos_to_Qp Pos.xH⟩

theorem Qp.one_eq : (1 : Qp) = pos_to_Qp Pos.xH := rfl

instance Qp.instNumericFraction : NumericFraction Qp where
  add_comm := Qp.add_comm_eq
  add_assoc := Qp.add_assoc_eq
  add_left_cancel := by
    intro a b c h
    exact Inj.inj (f := fun x => a + x) h
  le_def := by
    intro a b
    rw [Qp.le_lteq]
    exact ⟨fun h => h.elim .inr .inl, fun h => h.elim .inr .inl⟩
  lt_def := by
    intro a b
    rw [Qp.lt_sum]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩
    · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  lt_irrefl := by
    intro a h
    exact Iris.Std.Irreflexive.irreflexivity a h

instance Qp.instIsSplitFraction : IsSplitFraction Qp where
  split q := (q / 2, q / 2)
  split_add := Qp.div_2 _

end Iris.Discrete
