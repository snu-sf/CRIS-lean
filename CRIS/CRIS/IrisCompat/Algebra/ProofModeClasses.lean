/-
Copyright (c) 2026 Iris-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.CMRA
public import Iris.Algebra.IsOp

@[expose] public section

namespace Iris.Discrete

/-- Resource decompositions used by the CRIS proof-mode instances. -/
abbrev IsOp [CMRA α] (a b1 b2 : α) := Iris.IsOp .split a b1 b2
abbrev IsOp' [CMRA α] (a b1 b2 : α) := Iris.IsOp .split a b1 b2
abbrev IsOp'LR [CMRA α] (a b1 b2 : α) := Iris.IsOp .split a b1 b2

theorem IsOp.is_op [CMRA α] {a b1 b2 : α} [IsOp a b1 b2] : a = b1 • b2 :=
  Iris.IsOp.is_op (d := .split)

export IsOp (is_op)

end Iris.Discrete
