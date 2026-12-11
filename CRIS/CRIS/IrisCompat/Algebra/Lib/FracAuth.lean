/-
Copyright (c) 2026 Iris-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.Auth
public import CRIS.IrisCompat.Algebra.LocalUpdates
public import CRIS.IrisCompat.Algebra.ProofModeClasses

meta import Iris.Std.RocqPorting

@[expose] public section

namespace Iris.Discrete

open Iris.Discrete.CMRA

noncomputable section

namespace FracAuth

variable [UFraction F] [CMRA A]

@[rocq_alias cris.frac_authR]
abbrev FracAuth : Type _ := Auth F (Option (Frac F × A))

@[rocq_alias cris.frac_authUR]
abbrev FracAuthUR : Type _ := Auth F (Option (Frac F × A))

-- Fix the camera while the fraction and resource carriers are still abstract.
-- Concrete carriers may also provide independent upstream Iris camera instances.
instance instCMRA : CMRA (FracAuth (F := F) (A := A)) := View.instCMRA

instance instUCMRA : UCMRA (FracAuth (F := F) (A := A)) := View.instUCMRA

@[rocq_alias cris.frac_auth_auth]
def auth (a : A) : FracAuth (F := F) (A := A) :=
  ● (some ((1 : Frac F), a))

@[rocq_alias cris.frac_auth_frag]
def frag (q : Frac F) (a : A) : FracAuth (F := F) (A := A) :=
  ◯ (some (q, a))

def fragFull (a : A) : FracAuth (F := F) (A := A) :=
  frag (1 : Frac F) a

scoped notation "●F " a => FracAuth.auth a
scoped notation "◯F{" q "} " a => FracAuth.frag q a
scoped notation "◯F " a => FracAuth.fragFull a

private theorem same_full_fraction_included_eq {a b : A}
    (h : (some ((1 : Frac F), b) : Option (Frac F × A)) ≼ some ((1 : Frac F), a)) :
    b = a := by
  rcases h with ⟨mz, hz⟩
  cases mz with
  | none =>
      change some ((1 : Frac F), a) = some ((1 : Frac F), b) at hz
      exact (congrArg Prod.snd (Option.some.inj hz)).symm
  | some z =>
      rcases z with ⟨r, c⟩
      change some ((1 : Frac F), a) = some (((1 : Frac F), b) • (r, c)) at hz
      have hpair := Option.some.inj hz
      have hcar : (1 : F) = (1 : F) + r := congrArg Prod.fst hpair
      have hcar' : (1 : F) = r + (1 : F) := by
        rwa [Fraction.add_comm (1 : F) r] at hcar
      exact (Fraction.add_ne (a := (1 : F)) (b := r) hcar').elim

private theorem some_pair_included_snd {q p : Frac F} {a b : A}
    (h : (some (q, b) : Option (Frac F × A)) ≼ some (p, a)) :
    (some b : Option A) ≼ some a := by
  rcases h with ⟨mz, hz⟩
  cases mz with
  | none =>
      change some (p, a) = some (q, b) at hz
      have hsnd : a = b := congrArg Prod.snd (Option.some.inj hz)
      refine ⟨none, ?_⟩
      change some a = some b
      rw [hsnd]
  | some z =>
      rcases z with ⟨r, c⟩
      change some (p, a) = some ((q, b) • (r, c)) at hz
      have hsnd : a = b • c := congrArg Prod.snd (Option.some.inj hz)
      refine ⟨some c, ?_⟩
      change some a = some (b • c)
      rw [hsnd]

private theorem some_included_total [CMRA.IsTotal A] {a b : A} :
    (some b : Option A) ≼ some a → b ≼ a := by
  rintro ⟨mz, hz⟩
  cases mz with
  | none =>
      change some a = some b at hz
      have hab : a = b := Option.some.inj hz
      subst a
      exact CMRA.inc_refl b
  | some c =>
      change some a = some (b • c) at hz
      exact ⟨c, Option.some.inj hz⟩

@[rocq_alias cris.frac_auth_valid]
theorem valid {a : A} (ha : ✓ a) : ✓ (auth a • fragFull a : FracAuth (F := F) (A := A)) := by
  unfold auth fragFull frag
  apply Auth.both_valid_2
  · exact ⟨UFraction.one_whole.1, ha⟩
  · exact CMRA.inc_refl _

@[rocq_alias cris.frac_auth_agree]
theorem agree {a b : A} (h : ✓ (auth a • fragFull b : FracAuth (F := F) (A := A))) :
    a = b := by
  unfold auth fragFull frag at h
  exact (same_full_fraction_included_eq ((Auth.both_valid (F := F)).mp h).1).symm

@[rocq_alias cris.frac_auth_agree_L]
theorem agree_L {a b : A} (h : ✓ (auth a • fragFull b : FracAuth (F := F) (A := A))) :
    a = b :=
  agree h

@[rocq_alias cris.frac_auth_included]
theorem included (q : Frac F) {a b : A}
    (h : ✓ (auth a • frag q b : FracAuth (F := F) (A := A))) :
    (some b : Option A) ≼ some a := by
  unfold auth frag at h
  exact some_pair_included_snd ((Auth.both_valid (F := F)).mp h).1

@[rocq_alias cris.frac_auth_included_total]
theorem included_total [CMRA.IsTotal A] (q : Frac F) {a b : A}
    (h : ✓ (auth a • frag q b : FracAuth (F := F) (A := A))) : b ≼ a :=
  some_included_total (included q h)

@[rocq_alias cris.frac_auth_auth_valid]
theorem auth_valid (a : A) : ✓ (auth a : FracAuth (F := F) (A := A)) ↔ ✓ a := by
  unfold auth
  rw [Auth.auth_valid]
  exact ⟨fun h => h.2, fun ha => ⟨UFraction.one_whole.1, ha⟩⟩

@[rocq_alias cris.frac_auth_frag_valid]
theorem frag_valid (q : Frac F) (a : A) :
    ✓ (frag q a : FracAuth (F := F) (A := A)) ↔ Fraction.Proper q ∧ ✓ a := by
  unfold frag
  rw [Auth.frag_valid]
  rfl

@[rocq_alias cris.frac_auth_frag_op]
theorem frag_op (q₁ q₂ : Frac F) (a₁ a₂ : A) :
    frag (q₁ + q₂) (a₁ • a₂) =
      (frag q₁ a₁ : FracAuth (F := F) (A := A)) • frag q₂ a₂ := by
  unfold frag
  rw [← Auth.frag_op]
  rfl

@[rocq_alias cris.frac_auth_frag_op_valid]
theorem frag_op_valid (q₁ q₂ : Frac F) (a b : A) :
    ✓ ((frag q₁ a : FracAuth (F := F) (A := A)) • frag q₂ b) ↔
      Fraction.Proper (q₁ + q₂) ∧ ✓ (a • b) := by
  rw [← frag_op]
  exact frag_valid (q₁ + q₂) (a • b)

@[rocq_alias cris.frac_auth_is_op]
instance frag_is_op (q q₁ q₂ : Frac F) (a a₁ a₂ : A)
    [hq : Iris.IsOp d q q₁ q₂] [ha : Iris.IsOp d a a₁ a₂] :
    Iris.IsOp d (frag q a : FracAuth (F := F) (A := A)) (frag q₁ a₁) (frag q₂ a₂) where
  is_op := by
    have hq : q = q₁ • q₂ := hq.is_op
    have ha : a = a₁ • a₂ := ha.is_op
    subst q
    subst a
    exact frag_op q₁ q₂ a₁ a₂

set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.frac_auth_is_op_core_id]
instance frag_is_op_core_id (q q₁ q₂ : Frac F) (a : A) [CoreId a]
    [hq : Iris.IsOp d q q₁ q₂] :
    Iris.IsOp d (frag q a : FracAuth (F := F) (A := A)) (frag q₁ a) (frag q₂ a) where
  is_op := by
    have hq : q = q₁ • q₂ := hq.is_op
    subst q
    change frag (q₁ + q₂) a = (frag q₁ a : FracAuth (F := F) (A := A)) • frag q₂ a
    rw [← frag_op]
    rw [← (CMRA.core_id_dup a : a = a • a)]

@[rocq_alias cris.frac_auth_update]
theorem update (q : Frac F) {a b a' b' : A} (h : (a, b) ~l~>₀ (a', b')) :
    (auth a • frag q b : FracAuth (F := F) (A := A)) ~~>₀ auth a' • frag q b' :=
  Auth.auth_update (F := F)
    (LocalUpdate.option (LocalUpdate.prod_2 (1 : Frac F) q h))

@[rocq_alias cris.frac_auth_update_1]
theorem update_full {a b a' : A} (ha' : ✓ a') :
    (auth a • fragFull b : FracAuth (F := F) (A := A)) ~~>₀ auth a' • fragFull a' := by
  unfold auth fragFull frag
  letI : Exclusive (1 : Frac F) := {
    exclusive_l := fun y h => UFraction.one_whole.2 ⟨y, h⟩
  }
  exact Auth.auth_update (F := F)
    (LocalUpdate.option (LocalUpdate.exclusive (x := ((1 : Frac F), a))
      (y := ((1 : Frac F), b)) (x' := ((1 : Frac F), a')) ⟨UFraction.one_whole.1, ha'⟩))

end FracAuth

end

end Iris.Discrete
