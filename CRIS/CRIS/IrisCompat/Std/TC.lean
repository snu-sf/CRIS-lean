/-
Copyright (c) 2022 Lars König. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König
-/
module

public import Iris.Std.TC

@[expose] public section

namespace Iris.Std

/-- Type class for natural number cancellation. Given a number `n` and a number `m` that should
be cancelled (subtracted) from `n`, compute a new `n'` and a remainder `m'` that could not be cancelled. -/
class NatCancel (n m : Nat) (n' m' : outParam Nat) : Prop where
  nat_cancel : n' + m = n + m'
export NatCancel (nat_cancel)

instance (priority := low) : NatCancel n m n m where
  nat_cancel := by simp

instance (priority := high) : NatCancel 0 m 0 m where
  nat_cancel := rfl

instance (priority := high) : NatCancel n 0 n 0 where
  nat_cancel := Nat.add_zero n

instance (priority := high) : NatCancel n n 0 0 where
  nat_cancel := by simp

instance [h : NatCancel n m n' m'] : NatCancel (n + 1) (m + 1) n' m' where
  nat_cancel := by have := h.nat_cancel; grind

end Iris.Std
