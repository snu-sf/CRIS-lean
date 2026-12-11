/-
Copyright (c) 2026 Iris-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.Auth
public import CRIS.IrisCompat.Algebra.Excl
public import CRIS.IrisCompat.Algebra.LocalUpdates

meta import Iris.Std.RocqPorting

@[expose] public section

namespace Iris.Discrete

open Iris.Discrete.CMRA

noncomputable section

namespace ExclAuth

@[rocq_alias cris.excl_authR]
abbrev ExclAuthR (A : Type _) : Type _ := Auth PNat (Option (Excl A))

@[rocq_alias cris.excl_authUR]
abbrev ExclAuthUR (A : Type _) : Type _ := Auth PNat (Option (Excl A))

/-- Keep the discrete exclusive camera chosen in `ExclAuthR` when specializing its carrier. -/
instance : UCMRA (ExclAuthR A) := inferInstanceAs (UCMRA (Auth PNat (Option (Excl A))))

@[rocq_alias cris.excl_auth_auth]
def auth (a : A) : ExclAuthR A :=
  ● (some (Excl.excl a))

@[rocq_alias cris.excl_auth_frag]
def frag (a : A) : ExclAuthR A :=
  ◯ (some (Excl.excl a))

scoped notation "●E " a => ExclAuth.auth a
scoped notation "◯E " a => ExclAuth.frag a

@[rocq_alias cris.excl_auth_valid]
theorem valid (a : A) : ✓ (auth a • frag a : ExclAuthR A) := by
  unfold auth frag
  exact Auth.both_valid_2 (F := PNat) trivial (CMRA.inc_refl _)

@[rocq_alias cris.excl_auth_frag_op_valid]
theorem frag_op_valid (a b : A) : ✓ (frag a • frag b : ExclAuthR A) ↔ False := by
  unfold frag
  rw [← Auth.frag_op, Auth.frag_valid]
  rfl

@[rocq_alias cris.excl_auth_auth_op_valid]
theorem auth_op_valid (a b : A) : ✓ (auth a • auth b : ExclAuthR A) ↔ False := by
  unfold auth
  exact Auth.auth_op_valid (F := PNat)

@[rocq_alias cris.excl_auth_agree]
theorem agree {a b : A} (h : ✓ (auth a • frag b : ExclAuthR A)) : a = b := by
  unfold auth frag at h
  have hinc := (Auth.both_valid (F := PNat)).mp h |>.1
  exact (Excl.excl_inc_iff.mp hinc).symm

@[rocq_alias cris.excl_auth_agree_L]
theorem agree_L {a b : A} (h : ✓ (auth a • frag b : ExclAuthR A)) : a = b :=
  agree h

@[rocq_alias cris.excl_auth_update]
theorem update (a b a' : A) : (auth a • frag b : ExclAuthR A) ~~>₀ auth a' • frag a' := by
  unfold auth frag
  exact Auth.auth_update (F := PNat)
    (LocalUpdate.option (LocalUpdate.exclusive (x := Excl.excl a) (y := Excl.excl b)
      (x' := Excl.excl a') trivial))

end ExclAuth

end

end Iris.Discrete
