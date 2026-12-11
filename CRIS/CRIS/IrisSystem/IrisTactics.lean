/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.Auth
public import CRIS.IrisCompat.Algebra.Excl
public meta import Iris.Std.RocqPorting

/-! # Iris-style tactics (CRIS port — tactic stub)

Lean port of `theories/iris_system/IrisTactics.v`.  The Coq file is a
collection of `Ltac` macros that automate CMRA-validity / pair / option
manipulations (`simple_rewrite_id`, `pair_des`, `option_des_hypothsis`,
etc.).

Lean 4 already provides `simp`, `omega`, `aesop`, and the Iris-Lean
proof-mode tactics that subsume these convenience macros.  We do not
port the Ltac scripts.
-/

@[expose] public section

namespace CRIS

open Iris Iris.Discrete Iris.Discrete.CMRA

@[rocq_alias excl_eq]
theorem excl_eq {A : Type _} (a b c : A) :
    (Excl.excl b : Excl A) = Excl.excl c →
    (Excl.excl a : Excl A) = Excl.excl b →
    (Excl.excl a : Excl A) = Excl.excl c := by
  intro Hbc Hab
  exact Hab.trans Hbc

@[rocq_alias tmp]
theorem tmp {A : Type _} [UCMRA A] (a1 a2 : A) :
    ✓ ((Auth.authFull (F := PNat) a1 : Auth PNat A) •
      Auth.authFull (F := PNat) a2) → False := by
  intro Hvalid
  exact (Auth.auth_op_valid (F := PNat) (a1 := a1) (a2 := a2)).mp Hvalid

end CRIS
