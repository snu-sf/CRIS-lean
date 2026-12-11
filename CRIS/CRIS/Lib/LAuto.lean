/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Lib.sflib
public meta import Iris.Std.RocqPorting

/-! # `LAuto`

Lean port of the ordinary declaration in `theories/lib/LAuto.v`. The
`Lauto_*` tactic implementation is maintained separately.
-/

@[expose] public section

namespace CRIS

section TEST

variable (P : List Nat → Prop)
variable (old new : Nat)
variable (P_change : ∀ l l', P (l ++ [new] ++ l') → P (l ++ [old] ++ l'))

include P_change

set_option linter.unusedVariables false in
@[rocq_alias test0]
theorem test0 (x1 x2 x3 x4 x5 : Nat) (l1 l2 l3 l4 : List Nat)
    (SAT : P ([x1] ++ (x2 :: l1) ++ ([x3, new] ++ l3) ++ [x4] ++ l4 ++ [x5])) :
    P ([x1] ++ (x2 :: l1) ++ ([x3, old] ++ l3) ++ [x4] ++ l4 ++ [x5]) := by
  let l := [x1] ++ (x2 :: l1) ++ [x3]
  let l' := l3 ++ [x4] ++ l4 ++ [x5]
  have SAT' : P (l ++ [new] ++ l') := by
    simpa [l, l', List.append_assoc] using SAT
  simpa [l, l', List.append_assoc] using P_change l l' SAT'

end TEST

end CRIS
