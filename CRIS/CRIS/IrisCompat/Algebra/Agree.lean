/-
Copyright (c) 2025 Leo Stefanesco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leo Stefanesco, Puming Liu, Mario Carneiro
-/
module

public import CRIS.IrisCompat.Algebra.CMRA
public import Iris.Algebra.Agree

@[expose] public section

namespace Iris.Discrete

/-- Upstream agreement over a carrier with the discrete OFE. -/
abbrev Agree (α : Type _) := Iris.Agree (Carrier α)

namespace Agree

abbrev toAgree (a : α) : Agree α := Iris.toAgree (α := Carrier α) a
abbrev Valid (x : Agree α) : Prop := ✓ x

theorem toAgree_inj {a b : α} (h : toAgree a = toAgree b) : a = b :=
  Iris.Agree.toAgree_inj (α := Carrier α) h

theorem agree_idemp (x : Agree α) : x • x = x := Iris.Agree.idemp

theorem toAgree_op_eq {a b : α} (h : a = b) : toAgree a • toAgree b = toAgree a :=
  h ▸ agree_idemp _

theorem toAgree_op_valid {a b : α} : ✓ (toAgree a • toAgree b) ↔ a = b :=
  Iris.toAgree_op_valid_iff_eq (α := Carrier α)

theorem toAgree_op_inv {a b : α} : ✓ (toAgree a • toAgree b) → a = b := toAgree_op_valid.mp

theorem toAgree_op_valid_L {a b : α} : ✓ (toAgree a • toAgree b) ↔ a = b := toAgree_op_valid
theorem toAgree_op_inv_L {a b : α} : ✓ (toAgree a • toAgree b) → a = b := toAgree_op_inv

theorem toAgree_included {a b : α} : toAgree a ≼ toAgree b ↔ a = b :=
  Iris.Agree.toAgree_included (α := Carrier α)

theorem toAgree_included_L {a b : α} : toAgree a ≼ toAgree b → a = b := toAgree_included.mp

end Agree
end Iris.Discrete
