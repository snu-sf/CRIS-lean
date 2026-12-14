/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Coqlib
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Additional CompCert library lemmas

Dependency slice of `CompCert-intptr/lib/CoqlibC.v`.
-/

namespace ClightPlus
namespace CoqlibC

@[rocq_alias CoqlibC.Forall2_length]
theorem Forall2_length {X : Type u} {Y : Type v}
    (P : X → Y → Prop) (xs : List X) (ys : List Y)
    (FORALL2 : List.Forall₂ P xs ys) :
    xs.length = ys.length := by
  induction FORALL2 with
  | nil => rfl
  | cons _ _ IH =>
      exact congrArg Nat.succ IH

end CoqlibC
end ClightPlus
