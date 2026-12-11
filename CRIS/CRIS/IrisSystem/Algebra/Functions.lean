/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.CMRA
public import CRIS.IrisCompat.Algebra.Functions
meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS

open Iris Iris.Discrete Iris.Discrete.CMRA

/-! # Functions on discrete-function CMRAs (CRIS port)

Lean port of `theories/iris_system/algebra/functions.v`. -/

/-- Decompose a discrete-function element into "everything except `i`" plus
    the singleton at `i`.  Mirrors the Coq `discrete_fun_delete` lemma. -/
@[rocq_alias discrete_fun_delete]
theorem discreteFun_delete {A : Type _} [DecidableEq A] {B : A → Type _}
    [∀ i, UCMRA (B i)] (i : A) (f : (a : A) → B a) :
    f = (fun x => if x = i then (Discrete.CMRA.unit : B x) else f x) •
        Iris.Discrete.discreteFunSingleton i (f i) := by
  funext x
  rw [Iris.Discrete.discreteFunLookupOp]
  by_cases hx : x = i
  · subst hx
    rw [ite_eq_left rfl, Iris.Discrete.discreteFunLookupSingleton]
    exact Discrete.CMRA.unit_left_id.symm
  · rw [ite_eq_right hx, Iris.Discrete.discreteFunLookupSingleton_ne (h := fun h => hx h.symm)]
    exact (Discrete.CMRA.unit_right_id (f x)).symm

end CRIS
