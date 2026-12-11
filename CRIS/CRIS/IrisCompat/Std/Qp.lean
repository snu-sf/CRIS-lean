/-
Copyright (c) 2026 Iris Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Std.Base
public import CRIS.IrisCompat.Std.Classes
public import CRIS.IrisCompat.Std.Decidable
public import CRIS.IrisCompat.Std.Orders
public import Iris.Algebra.Frac
public import Iris.Std.Positives
public meta import Iris.Std.RocqPorting

/-! Positive rationals (`Qp`).

This file is a port of stdpp's `Qp` module from `stdpp/numbers.v` (lines
999-1536).  The Coq side uses canonical rationals (`Qcanon.Qc`); we use
Lean's built-in `Rat` type, which provides reduced rational numbers with
their own arithmetic.  Decidable equality holds because `Rat` is a
proof-irrelevant record. -/

@[expose] public section

namespace Iris.Std

/-! ## Internal `Rat` helpers.

Lean's core `Rat` library does not expose all of the order/arithmetic
combinators we need to mirror stdpp's `Qcanon` development, so we prove
the missing pieces here. -/

namespace Rat

/-- `lt`-`le` transitivity for `Rat`.  Lean does not provide this directly. -/
private theorem _root_.Iris.Std.Rat.lt_of_lt_of_le {a b c : Rat}
    (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases _root_.Rat.le_iff_lt_or_eq.mp h2 with hlt | heq
  · exact Trans.trans h1 hlt
  · rw [← heq]; exact h1

/-- `le`-`lt` transitivity for `Rat`. -/
private theorem _root_.Iris.Std.Rat.lt_of_le_of_lt {a b c : Rat}
    (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases _root_.Rat.le_iff_lt_or_eq.mp h1 with hlt | heq
  · exact Trans.trans hlt h2
  · rw [heq]; exact h2

/-- Cancellation lemma for positive multipliers. -/
private theorem _root_.Iris.Std.Rat.mul_left_cancel_of_pos
    {p q1 q2 : Rat} (hp : 0 < p) (heq : p * q1 = p * q2) : q1 = q2 := by
  rcases (_root_.Rat.le_total : q1 ≤ q2 ∨ q2 ≤ q1) with h | h
  · rcases _root_.Rat.le_iff_lt_or_eq.mp h with hlt | heq'
    · exfalso
      have := (_root_.Rat.mul_lt_mul_left hp).mpr hlt
      rw [heq] at this
      exact _root_.Rat.lt_irrefl this
    · exact heq'
  · rcases _root_.Rat.le_iff_lt_or_eq.mp h with hlt | heq'
    · exfalso
      have := (_root_.Rat.mul_lt_mul_left hp).mpr hlt
      rw [heq] at this
      exact _root_.Rat.lt_irrefl this
    · exact heq'.symm

end Rat

/-- `Qp` is the type of positive rational numbers, represented as a `Rat`
together with a proof that it is strictly positive. -/
abbrev Qp := Iris.Qp

/-- Convert a `Pos` to a positive rational. -/
@[rocq_alias cris.pos_to_Qp]
def pos_to_Qp (n : Pos) : Qp :=
  ⟨(n.toNat : Rat), Rat.natCast_pos.mpr (Pos.Pos_toNat_pos n)⟩

namespace Qp

/-- Equality on `Qp` is determined by the underlying rational. -/
@[rocq_alias cris.to_Qc_inj_iff]
theorem to_Rat_inj_iff (p q : Qp) : p.val = q.val ↔ p = q := by
  refine ⟨?_, ?_⟩
  · intro h; cases p; cases q; congr
  · intro h; rw [h]

@[rocq_alias cris.eq_dec]
instance instDecidableEq : DecidableEq Qp := fun p q =>
  if h : p.val = q.val then
    isTrue ((to_Rat_inj_iff p q).mp h)
  else
    isFalse (fun heq => h (by rw [heq]))

/-- Addition of positive rationals. -/
@[rocq_alias cris.add]
abbrev add := Iris.Qp.add

/-- Subtraction of positive rationals.  Returns `none` when the result
would be ≤ 0. -/
@[rocq_alias cris.sub]
def sub (p q : Qp) : Option Qp :=
  if h : 0 < p.val - q.val then
    some ⟨p.val - q.val, h⟩
  else
    none

/-- Multiplication of positive rationals. -/
@[rocq_alias cris.mul]
def mul (p q : Qp) : Qp :=
  ⟨p.val * q.val, Rat.mul_pos p.property q.property⟩

/-- Inverse of a positive rational. -/
@[rocq_alias cris.inv]
def inv (q : Qp) : Qp :=
  ⟨q.val⁻¹, Rat.inv_pos.mpr q.property⟩

/-- Division of positive rationals. -/
@[rocq_alias cris.div]
def div (p q : Qp) : Qp := mul p (inv q)

/-- Order on positive rationals. -/
@[rocq_alias cris.le]
def le (p q : Qp) : Prop := p.val ≤ q.val

/-- Strict order on positive rationals. -/
@[rocq_alias cris.lt]
def lt (p q : Qp) : Prop := p.val < q.val

@[rocq_alias cris.le_dec]
instance instDecidableLe (p q : Qp) : Decidable (le p q) := Rat.instDecidableLe _ _

@[rocq_alias cris.lt_dec]
instance instDecidableLt (p q : Qp) : Decidable (lt p q) := Rat.instDecidableLt _ _

/-- Maximum of two positive rationals. -/
@[rocq_alias cris.max]
def max (p q : Qp) : Qp := if le p q then q else p

/-- Minimum of two positive rationals. -/
@[rocq_alias cris.min]
def min (p q : Qp) : Qp := if le p q then p else q

/-! ## Notations -/

instance : Add Qp := ⟨add⟩
instance : HSub Qp Qp (Option Qp) := ⟨sub⟩
instance : Mul Qp := ⟨mul⟩
instance : Div Qp := ⟨div⟩
instance : Inv Qp := ⟨inv⟩
instance : LE Qp := ⟨le⟩
instance : LT Qp := ⟨lt⟩

instance : OfNat Qp 1 := ⟨pos_to_Qp Pos.xH⟩
instance : OfNat Qp 2 := ⟨pos_to_Qp (Pos.xH~0)⟩
instance : OfNat Qp 3 := ⟨pos_to_Qp (Pos.xH~1)⟩
instance : OfNat Qp 4 := ⟨pos_to_Qp ((Pos.xH~0)~0)⟩

theorem one_def : (1 : Qp) = pos_to_Qp Pos.xH := rfl
theorem two_def : (2 : Qp) = pos_to_Qp (Pos.xH~0) := rfl
theorem three_def : (3 : Qp) = pos_to_Qp (Pos.xH~1) := rfl
theorem four_def : (4 : Qp) = pos_to_Qp ((Pos.xH~0)~0) := rfl

@[simp] theorem one_toRat : (1 : Qp).val = 1 := by
  show ((Pos.xH.toNat : Nat) : Rat) = 1
  rw [show Pos.xH.toNat = 1 from by decide]
  rfl

@[simp] theorem two_toRat : (2 : Qp).val = 2 := by
  show (((Pos.xH~0).toNat : Nat) : Rat) = 2
  rw [show (Pos.xH~0).toNat = 2 from by decide]
  rfl

@[simp] theorem three_toRat : (3 : Qp).val = 3 := by
  show (((Pos.xH~1).toNat : Nat) : Rat) = 3
  rw [show (Pos.xH~1).toNat = 3 from by decide]
  rfl

@[simp] theorem four_toRat : (4 : Qp).val = 4 := by
  show ((((Pos.xH~0)~0).toNat : Nat) : Rat) = 4
  rw [show ((Pos.xH~0)~0).toNat = 4 from by decide]
  rfl

/-! ## Conversion lemmas. -/

@[rocq_alias cris.to_Qc_inj_add]
theorem to_Rat_inj_add (p q : Qp) : (p + q).val = p.val + q.val := rfl

@[rocq_alias cris.to_Qc_inj_mul]
theorem to_Rat_inj_mul (p q : Qp) : (p * q).val = p.val * q.val := rfl

@[rocq_alias cris.to_Qc_inj_le]
theorem to_Rat_inj_le (p q : Qp) : le p q ↔ p.val ≤ q.val := Iff.rfl

@[rocq_alias cris.to_Qc_inj_lt]
theorem to_Rat_inj_lt (p q : Qp) : lt p q ↔ p.val < q.val := Iff.rfl

theorem add_def (p q : Qp) : p + q = add p q := rfl
theorem mul_def (p q : Qp) : p * q = mul p q := rfl
theorem inv_def (p : Qp) : p⁻¹ = inv p := rfl
theorem div_def (p q : Qp) : p / q = div p q := rfl
theorem le_def_eq (p q : Qp) : (p ≤ q) = le p q := rfl
theorem lt_def_eq (p q : Qp) : (p < q) = lt p q := rfl

/-! ## ProofIrrel for `lt`. -/

@[rocq_alias cris.lt_pi]
instance lt_pi (p q : Qp) : ProofIrrel (lt p q) := inferInstance

@[rocq_alias cris.inhabited]
instance inhabited : Inhabited Qp := ⟨1⟩

/-! ## Algebraic lemmas. -/

@[rocq_alias cris.add_assoc]
instance add_assoc' : Assoc (@Eq Qp) (· + ·) where
  assoc p q r := by
    apply (to_Rat_inj_iff _ _).mp
    show p.val + (q.val + r.val) = (p.val + q.val) + r.val
    rw [Rat.add_assoc]

@[rocq_alias cris.add_comm]
instance add_comm' : Comm (@Eq Qp) (· + ·) where
  comm p q := by
    apply (to_Rat_inj_iff _ _).mp
    show p.val + q.val = q.val + p.val
    exact Rat.add_comm _ _

theorem add_assoc_eq (p q r : Qp) : p + (q + r) = (p + q) + r :=
  Assoc.assoc p q r

theorem add_comm_eq (p q : Qp) : p + q = q + p := Comm.comm p q

@[rocq_alias cris.add_inj_r]
instance add_inj_r (p : Qp) : Inj (@Eq Qp) (@Eq Qp) (p + ·) where
  inj {q1 q2} h := by
    apply (to_Rat_inj_iff _ _).mp
    have heq : p.val + q1.val = p.val + q2.val := congrArg Subtype.val h
    exact Rat.add_left_cancel _ heq

@[rocq_alias cris.add_inj_l]
instance add_inj_l (p : Qp) : Inj (@Eq Qp) (@Eq Qp) (· + p) where
  inj {q1 q2} h := by
    apply (to_Rat_inj_iff _ _).mp
    have heq : q1.val + p.val = q2.val + p.val := congrArg Subtype.val h
    rw [Rat.add_comm q1.val, Rat.add_comm q2.val] at heq
    exact Rat.add_left_cancel _ heq

@[rocq_alias cris.mul_assoc]
instance mul_assoc' : Assoc (@Eq Qp) (· * ·) where
  assoc p q r := by
    apply (to_Rat_inj_iff _ _).mp
    show p.val * (q.val * r.val) = (p.val * q.val) * r.val
    rw [Rat.mul_assoc]

@[rocq_alias cris.mul_comm]
instance mul_comm' : Comm (@Eq Qp) (· * ·) where
  comm p q := by
    apply (to_Rat_inj_iff _ _).mp
    show p.val * q.val = q.val * p.val
    exact Rat.mul_comm _ _

theorem mul_assoc_eq (p q r : Qp) : p * (q * r) = (p * q) * r :=
  Assoc.assoc p q r

theorem mul_comm_eq (p q : Qp) : p * q = q * p := Comm.comm p q

@[rocq_alias cris.mul_inj_r]
instance mul_inj_r (p : Qp) : Inj (@Eq Qp) (@Eq Qp) (p * ·) where
  inj {q1 q2} h := by
    apply (to_Rat_inj_iff _ _).mp
    have heq : p.val * q1.val = p.val * q2.val := congrArg Subtype.val h
    exact Rat.mul_left_cancel_of_pos p.property heq

@[rocq_alias cris.mul_inj_l]
instance mul_inj_l (p : Qp) : Inj (@Eq Qp) (@Eq Qp) (· * p) where
  inj {q1 q2} h := by
    apply (to_Rat_inj_iff _ _).mp
    have heq : q1.val * p.val = q2.val * p.val := congrArg Subtype.val h
    rw [Rat.mul_comm q1.val, Rat.mul_comm q2.val] at heq
    exact Rat.mul_left_cancel_of_pos p.property heq

@[rocq_alias cris.mul_add_distr_l]
theorem mul_add_distr_l (p q r : Qp) : p * (q + r) = p * q + p * r := by
  apply (to_Rat_inj_iff _ _).mp
  show p.val * (q.val + r.val) = p.val * q.val + p.val * r.val
  exact Rat.mul_add _ _ _

@[rocq_alias cris.mul_add_distr_r]
theorem mul_add_distr_r (p q r : Qp) : (p + q) * r = p * r + q * r := by
  apply (to_Rat_inj_iff _ _).mp
  show (p.val + q.val) * r.val = p.val * r.val + q.val * r.val
  exact Rat.add_mul _ _ _

@[rocq_alias cris.mul_1_l]
theorem mul_1_l (p : Qp) : 1 * p = p := by
  apply (to_Rat_inj_iff _ _).mp
  show (1 : Qp).val * p.val = p.val
  rw [one_toRat, Rat.one_mul]

@[rocq_alias cris.mul_1_r]
theorem mul_1_r (p : Qp) : p * 1 = p := by
  apply (to_Rat_inj_iff _ _).mp
  show p.val * (1 : Qp).val = p.val
  rw [one_toRat, Rat.mul_one]

@[rocq_alias cris.mul_left_id]
instance mul_left_id : LeftId (@Eq Qp) 1 (· * ·) where
  left_id := mul_1_l _

@[rocq_alias cris.mul_right_id]
instance mul_right_id : RightId (@Eq Qp) 1 (· * ·) where
  right_id := mul_1_r _

@[rocq_alias cris.add_1_1]
theorem add_1_1 : (1 : Qp) + 1 = 2 := by
  apply (to_Rat_inj_iff _ _).mp
  show (1 : Qp).val + (1 : Qp).val = (2 : Qp).val
  rw [one_toRat, two_toRat]
  show Rat.add 1 1 = 2
  unfold Rat.add
  rfl

@[rocq_alias cris.add_diag]
theorem add_diag (p : Qp) : p + p = 2 * p := by
  rw [← add_1_1, mul_add_distr_r, mul_1_l]

@[rocq_alias cris.mul_inv_l]
theorem mul_inv_l (p : Qp) : p⁻¹ * p = 1 := by
  apply (to_Rat_inj_iff _ _).mp
  show p.val⁻¹ * p.val = (1 : Qp).val
  rw [one_toRat]
  exact Rat.inv_mul_cancel _ (Rat.ne_of_gt p.property)

@[rocq_alias cris.mul_inv_r]
theorem mul_inv_r (p : Qp) : p * p⁻¹ = 1 := by
  rw [mul_comm_eq]; exact mul_inv_l p

@[rocq_alias cris.inv_mul_distr]
theorem inv_mul_distr (p q : Qp) : (p * q)⁻¹ = p⁻¹ * q⁻¹ := by
  apply (to_Rat_inj_iff _ _).mp
  show (p.val * q.val)⁻¹ = p.val⁻¹ * q.val⁻¹
  rw [Rat.inv_mul_rev, Rat.mul_comm]

@[rocq_alias cris.inv_involutive]
theorem inv_involutive (p : Qp) : p⁻¹⁻¹ = p := by
  apply (to_Rat_inj_iff _ _).mp
  show p.val⁻¹⁻¹ = p.val
  exact Rat.inv_inv _

@[rocq_alias cris.inv_inj]
instance inv_inj : Inj (@Eq Qp) (@Eq Qp) inv where
  inj {p1 p2} h := by
    -- h : inv p1 = inv p2, i.e. p1⁻¹ = p2⁻¹
    -- Apply inv to both sides: p1⁻¹⁻¹ = p2⁻¹⁻¹
    have h1 : p1⁻¹⁻¹ = p2⁻¹⁻¹ := by
      change inv (inv p1) = inv (inv p2)
      rw [h]
    rw [inv_involutive, inv_involutive] at h1
    exact h1

@[rocq_alias cris.inv_1]
theorem inv_1 : (1 : Qp)⁻¹ = 1 := by
  apply (to_Rat_inj_iff _ _).mp
  show (1 : Qp).val⁻¹ = (1 : Qp).val
  rw [one_toRat]
  show Rat.inv 1 = 1
  unfold Rat.inv
  rfl

@[rocq_alias cris.inv_half_half]
theorem inv_half_half : (2 : Qp)⁻¹ + (2 : Qp)⁻¹ = 1 := by
  apply (to_Rat_inj_iff _ _).mp
  show (2 : Qp).val⁻¹ + (2 : Qp).val⁻¹ = (1 : Qp).val
  rw [one_toRat, two_toRat]
  show Rat.add (Rat.inv 2) (Rat.inv 2) = 1
  unfold Rat.add Rat.inv
  rfl

@[rocq_alias cris.inv_quarter_quarter]
theorem inv_quarter_quarter : (4 : Qp)⁻¹ + (4 : Qp)⁻¹ = (2 : Qp)⁻¹ := by
  apply (to_Rat_inj_iff _ _).mp
  show (4 : Qp).val⁻¹ + (4 : Qp).val⁻¹ = (2 : Qp).val⁻¹
  rw [two_toRat, four_toRat]
  show Rat.add (Rat.inv 4) (Rat.inv 4) = Rat.inv 2
  unfold Rat.add Rat.inv
  rfl

@[rocq_alias cris.div_diag]
theorem div_diag (p : Qp) : p / p = 1 := mul_inv_r p

@[rocq_alias cris.mul_div_l]
theorem mul_div_l (p q : Qp) : (p / q) * q = p := by
  show (p * q⁻¹) * q = p
  rw [← mul_assoc_eq, mul_inv_l, mul_1_r]

@[rocq_alias cris.mul_div_r]
theorem mul_div_r (p q : Qp) : q * (p / q) = p := by
  rw [mul_comm_eq]; exact mul_div_l p q

@[rocq_alias cris.div_add_distr]
theorem div_add_distr (p q r : Qp) : (p + q) / r = p / r + q / r :=
  mul_add_distr_r p q r⁻¹

@[rocq_alias cris.div_div]
theorem div_div (p q r : Qp) : (p / q) / r = p / (q * r) := by
  show (p * q⁻¹) * r⁻¹ = p * (q * r)⁻¹
  rw [inv_mul_distr, mul_assoc_eq]

@[rocq_alias cris.div_mul_cancel_l]
theorem div_mul_cancel_l (p q r : Qp) : (r * p) / (r * q) = p / q := by
  rw [← div_div]
  congr 1
  show (r * p) * r⁻¹ = p
  rw [mul_comm_eq r p, ← mul_assoc_eq, mul_inv_r, mul_1_r]

@[rocq_alias cris.div_mul_cancel_r]
theorem div_mul_cancel_r (p q r : Qp) : (p * r) / (q * r) = p / q := by
  rw [mul_comm_eq p r, mul_comm_eq q r]; exact div_mul_cancel_l _ _ _

@[rocq_alias cris.div_1]
theorem div_1 (p : Qp) : p / 1 = p := by
  show p * 1⁻¹ = p
  rw [inv_1, mul_1_r]

@[rocq_alias cris.div_2]
theorem div_2 (p : Qp) : p / 2 + p / 2 = p := by
  rw [← div_add_distr, add_diag]
  -- Goal: 2 * p / 2 = p
  -- Approach: 2 * p / 2 = (2 / 1) * p / 2 ... but easier is direct manipulation.
  show (2 * p) * 2⁻¹ = p
  rw [mul_comm_eq 2 p, ← mul_assoc_eq, mul_inv_r, mul_1_r]

@[rocq_alias cris.div_2_mul]
theorem div_2_mul (p q : Qp) : p / (2 * q) + p / (2 * q) = p / q := by
  rw [← div_add_distr, add_diag, div_mul_cancel_l]

@[rocq_alias cris.div_right_id]
instance div_right_id : RightId (@Eq Qp) 1 (· / ·) where
  right_id := div_1 _

@[rocq_alias cris.half_half]
theorem half_half : (1 : Qp) / 2 + 1 / 2 = 1 := by
  apply (to_Rat_inj_iff _ _).mp
  show (1 : Qp).val * (2 : Qp).val⁻¹ + (1 : Qp).val * (2 : Qp).val⁻¹ = (1 : Qp).val
  rw [one_toRat, two_toRat]
  show Rat.add (Rat.mul 1 (Rat.inv 2)) (Rat.mul 1 (Rat.inv 2)) = 1
  unfold Rat.add Rat.mul Rat.inv
  rfl

@[rocq_alias cris.quarter_quarter]
theorem quarter_quarter : (1 : Qp) / 4 + 1 / 4 = 1 / 2 := by
  apply (to_Rat_inj_iff _ _).mp
  show (1 : Qp).val * (4 : Qp).val⁻¹ + (1 : Qp).val * (4 : Qp).val⁻¹
       = (1 : Qp).val * (2 : Qp).val⁻¹
  rw [one_toRat, two_toRat, four_toRat]
  show Rat.add (Rat.mul 1 (Rat.inv 4)) (Rat.mul 1 (Rat.inv 4))
       = Rat.mul 1 (Rat.inv 2)
  unfold Rat.add Rat.mul Rat.inv
  rfl

@[rocq_alias cris.quarter_three_quarter]
theorem quarter_three_quarter : (1 : Qp) / 4 + 3 / 4 = 1 := by
  apply (to_Rat_inj_iff _ _).mp
  show (1 : Qp).val * (4 : Qp).val⁻¹ + (3 : Qp).val * (4 : Qp).val⁻¹ = (1 : Qp).val
  rw [one_toRat, three_toRat, four_toRat]
  show Rat.add (Rat.mul 1 (Rat.inv 4)) (Rat.mul 3 (Rat.inv 4)) = 1
  unfold Rat.add Rat.mul Rat.inv
  rfl

@[rocq_alias cris.three_quarter_quarter]
theorem three_quarter_quarter : (3 : Qp) / 4 + 1 / 4 = 1 := by
  apply (to_Rat_inj_iff _ _).mp
  show (3 : Qp).val * (4 : Qp).val⁻¹ + (1 : Qp).val * (4 : Qp).val⁻¹ = (1 : Qp).val
  rw [one_toRat, three_toRat, four_toRat]
  show Rat.add (Rat.mul 3 (Rat.inv 4)) (Rat.mul 1 (Rat.inv 4)) = 1
  unfold Rat.add Rat.mul Rat.inv
  rfl

@[rocq_alias cris.div_inj_r]
instance div_inj_r (p : Qp) : Inj (@Eq Qp) (@Eq Qp) (p / ·) where
  inj {q1 q2} h := by
    have h1 : p * q1⁻¹ = p * q2⁻¹ := h
    have h2 : q1⁻¹ = q2⁻¹ := mul_inj_r p |>.inj h1
    exact inv_inj.inj h2

@[rocq_alias cris.div_inj_l]
instance div_inj_l (p : Qp) : Inj (@Eq Qp) (@Eq Qp) (· / p) where
  inj h := mul_inj_l p⁻¹ |>.inj h

/-! ## Order lemmas. -/

@[rocq_alias cris.le_po]
instance le_po : PartialOrder (α := Qp) (· ≤ ·) where
  refl := show _ ≤ _ from Rat.le_refl
  trans := Rat.le_trans
  antisymm h1 h2 := (to_Rat_inj_iff _ _).mp (Rat.le_antisymm h1 h2)

@[rocq_alias cris.lt_strict]
instance lt_strict : StrictOrder (α := Qp) (· < ·) where
  irreflexivity p := fun h => Rat.lt_irrefl (a := p.val) h
  trans {p q r} h1 h2 := by
    show p.val < r.val
    have h1' : p.val < q.val := h1
    have h2' : q.val < r.val := h2
    exact Trans.trans h1' h2'

@[rocq_alias cris.le_total]
instance le_total : Total (α := Qp) (· ≤ ·) where
  total _ _ := Rat.le_total

@[rocq_alias cris.lt_le_incl]
theorem lt_le_incl (p q : Qp) : p < q → p ≤ q := Rat.le_of_lt

@[rocq_alias cris.le_lteq]
theorem le_lteq (p q : Qp) : p ≤ q ↔ p < q ∨ p = q := by
  show p.val ≤ q.val ↔ p < q ∨ p = q
  rw [Rat.le_iff_lt_or_eq]
  refine Iff.intro ?_ ?_
  · rintro (h | h)
    · left; exact h
    · right; exact (to_Rat_inj_iff _ _).mp h
  · rintro (h | h)
    · left; exact h
    · right; exact congrArg Subtype.val h

@[rocq_alias cris.lt_ge_cases]
def lt_ge_cases (p q : Qp) : (p < q) ⊕' (q ≤ p) :=
  match Rat.instDecidableLt p.val q.val with
  | isTrue h => PSum.inl (show p.val < q.val from h)
  | isFalse h => PSum.inr (show q.val ≤ p.val from Rat.not_lt.mp h)

@[rocq_alias cris.le_lt_trans]
theorem le_lt_trans (p q r : Qp) : p ≤ q → q < r → p < r := by
  intro h1 h2
  show p.val < r.val
  exact Rat.lt_of_le_of_lt h1 h2

@[rocq_alias cris.lt_le_trans]
theorem lt_le_trans (p q r : Qp) : p < q → q ≤ r → p < r := by
  intro h1 h2
  show p.val < r.val
  exact Rat.lt_of_lt_of_le h1 h2

@[rocq_alias cris.le_ngt]
theorem le_ngt (p q : Qp) : p ≤ q ↔ ¬ q < p := by
  show p.val ≤ q.val ↔ ¬ q.val < p.val
  exact Rat.not_lt.symm

@[rocq_alias cris.lt_nge]
theorem lt_nge (p q : Qp) : p < q ↔ ¬ q ≤ p := by
  show p.val < q.val ↔ ¬ q.val ≤ p.val
  exact Rat.not_le.symm

@[rocq_alias cris.add_le_mono_l]
theorem add_le_mono_l (p q r : Qp) : p ≤ q ↔ r + p ≤ r + q := by
  show p.val ≤ q.val ↔ r.val + p.val ≤ r.val + q.val
  exact Rat.add_le_add_left.symm

@[rocq_alias cris.add_le_mono_r]
theorem add_le_mono_r (p q r : Qp) : p ≤ q ↔ p + r ≤ q + r := by
  show p.val ≤ q.val ↔ p.val + r.val ≤ q.val + r.val
  exact Rat.add_le_add_right.symm

@[rocq_alias cris.add_le_mono]
theorem add_le_mono (q p n m : Qp) : q ≤ n → p ≤ m → q + p ≤ n + m := by
  intro h1 h2
  have hl : q + p ≤ q + m := (add_le_mono_l p m q).mp h2
  have hr : q + m ≤ n + m := (add_le_mono_r q n m).mp h1
  exact Rat.le_trans hl hr

@[rocq_alias cris.add_lt_mono_l]
theorem add_lt_mono_l (p q r : Qp) : p < q ↔ r + p < r + q := by
  rw [lt_nge, lt_nge, ← add_le_mono_l]

@[rocq_alias cris.add_lt_mono_r]
theorem add_lt_mono_r (p q r : Qp) : p < q ↔ p + r < q + r := by
  rw [lt_nge, lt_nge, ← add_le_mono_r]

@[rocq_alias cris.add_lt_mono]
theorem add_lt_mono (q p n m : Qp) : q < n → p < m → q + p < n + m := by
  intro h1 h2
  have hl : (q + p).val < (q + m).val := (add_lt_mono_l p m q).mp h2
  have hr : (q + m).val < (n + m).val := (add_lt_mono_r q n m).mp h1
  show (q + p).val < (n + m).val
  exact Trans.trans hl hr

@[rocq_alias cris.mul_le_mono_l]
theorem mul_le_mono_l (p q r : Qp) : p ≤ q ↔ r * p ≤ r * q := by
  show p.val ≤ q.val ↔ r.val * p.val ≤ r.val * q.val
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases Rat.le_iff_lt_or_eq.mp h with hlt | heq
    · exact Rat.le_of_lt ((Rat.mul_lt_mul_left r.property).mpr hlt)
    · rw [heq]; exact Rat.le_refl
  · -- Contrapositive: ¬(p ≤ q) → q < p → r * q < r * p, contradicting r * p ≤ r * q.
    apply Rat.not_lt.mp
    intro hlt
    have hmul : r.val * q.val < r.val * p.val :=
      (Rat.mul_lt_mul_left r.property).mpr hlt
    exact absurd hmul (Rat.not_lt.mpr h)

@[rocq_alias cris.mul_le_mono_r]
theorem mul_le_mono_r (p q r : Qp) : p ≤ q ↔ p * r ≤ q * r := by
  rw [mul_comm_eq p r, mul_comm_eq q r]; exact mul_le_mono_l p q r

@[rocq_alias cris.mul_le_mono]
theorem mul_le_mono (q p n m : Qp) : q ≤ n → p ≤ m → q * p ≤ n * m := by
  intro h1 h2
  have hl : q * p ≤ q * m := (mul_le_mono_l p m q).mp h2
  have hr : q * m ≤ n * m := (mul_le_mono_r q n m).mp h1
  exact Rat.le_trans hl hr

@[rocq_alias cris.mul_lt_mono_l]
theorem mul_lt_mono_l (p q r : Qp) : p < q ↔ r * p < r * q := by
  show p.val < q.val ↔ r.val * p.val < r.val * q.val
  exact (Rat.mul_lt_mul_left r.property).symm

@[rocq_alias cris.mul_lt_mono_r]
theorem mul_lt_mono_r (p q r : Qp) : p < q ↔ p * r < q * r := by
  rw [mul_comm_eq p r, mul_comm_eq q r]; exact mul_lt_mono_l p q r

@[rocq_alias cris.mul_lt_mono]
theorem mul_lt_mono (q p n m : Qp) : q < n → p < m → q * p < n * m := by
  intro h1 h2
  have hl : (q * p).val < (q * m).val := (mul_lt_mono_l p m q).mp h2
  have hr : (q * m).val < (n * m).val := (mul_lt_mono_r q n m).mp h1
  show (q * p).val < (n * m).val
  exact Trans.trans hl hr

@[rocq_alias cris.lt_add_l]
theorem lt_add_l (p q : Qp) : p < p + q := by
  show p.val < p.val + q.val
  have h : p.val + 0 < p.val + q.val := Rat.add_lt_add_left.mpr q.property
  rw [Rat.add_zero] at h
  exact h

@[rocq_alias cris.lt_add_r]
theorem lt_add_r (p q : Qp) : q < p + q := by
  rw [add_comm_eq]; exact lt_add_l q p

@[rocq_alias cris.not_add_le_l]
theorem not_add_le_l (p q : Qp) : ¬ (p + q ≤ p) := by
  rw [← lt_nge]; exact lt_add_l p q

@[rocq_alias cris.not_add_le_r]
theorem not_add_le_r (p q : Qp) : ¬ (p + q ≤ q) := by
  rw [← lt_nge]; exact lt_add_r p q

@[rocq_alias cris.add_id_free]
theorem add_id_free (q p : Qp) : q + p ≠ q := by
  intro heq
  apply not_add_le_l q p
  rw [heq]
  show q.val ≤ q.val
  exact Rat.le_refl

@[rocq_alias cris.le_add_l]
theorem le_add_l (p q : Qp) : p ≤ p + q := lt_le_incl _ _ (lt_add_l p q)

@[rocq_alias cris.le_add_r]
theorem le_add_r (p q : Qp) : q ≤ p + q := lt_le_incl _ _ (lt_add_r p q)

/-! ## Subtraction lemmas. -/

@[rocq_alias cris.sub_Some]
theorem sub_Some (p q r : Qp) : (p - q : Option Qp) = some r ↔ p = q + r := by
  show sub p q = some r ↔ p = q + r
  refine ⟨?_, ?_⟩
  · intro h
    unfold sub at h
    by_cases hpos : 0 < p.val - q.val
    · rw [dite_eq_left hpos] at h
      injection h with h
      apply (to_Rat_inj_iff _ _).mp
      show p.val = q.val + r.val
      have h1 : r.val = p.val - q.val := (congrArg Subtype.val h).symm
      rw [h1, Rat.add_comm, Rat.sub_add_cancel]
    · rw [dite_eq_right hpos] at h
      cases h
  · intro h
    have heq : p.val = q.val + r.val := congrArg Subtype.val h
    have hpos : 0 < p.val - q.val := by
      rw [heq, Rat.add_comm, Rat.add_sub_cancel]
      exact r.property
    unfold sub
    rw [dite_eq_left hpos]
    apply congrArg some
    apply (to_Rat_inj_iff _ _).mp
    show p.val - q.val = r.val
    rw [heq, Rat.add_comm, Rat.add_sub_cancel]

@[rocq_alias cris.lt_sum]
theorem lt_sum (p q : Qp) : p < q ↔ ∃ r : Qp, q = p + r := by
  refine ⟨?_, ?_⟩
  · intro h
    have hlt : p.val < q.val := h
    have hpos : 0 < q.val - p.val := by
      have h1 : p.val - p.val < q.val - p.val := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
        exact Rat.add_lt_add_right.mpr hlt
      rw [Rat.sub_self] at h1
      exact h1
    refine ⟨⟨q.val - p.val, hpos⟩, ?_⟩
    apply (to_Rat_inj_iff _ _).mp
    show q.val = p.val + (q.val - p.val)
    rw [Rat.add_comm, Rat.sub_add_cancel]
  · rintro ⟨r, rfl⟩
    exact lt_add_l p r

@[rocq_alias cris.sub_None]
theorem sub_None (p q : Qp) : (p - q : Option Qp) = none ↔ p ≤ q := by
  show sub p q = none ↔ p ≤ q
  rw [le_ngt, lt_sum]
  refine ⟨?_, ?_⟩
  · intro h ⟨r, hr⟩
    have heq : p.val = q.val + r.val := congrArg Subtype.val hr
    have hlt : q.val < p.val := by
      rw [heq]
      have h1 : q.val + 0 < q.val + r.val := Rat.add_lt_add_left.mpr r.property
      rw [Rat.add_zero] at h1
      exact h1
    have hpos : 0 < p.val - q.val := by
      have h1 : q.val - q.val < p.val - q.val := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
        exact Rat.add_lt_add_right.mpr hlt
      rw [Rat.sub_self] at h1
      exact h1
    unfold sub at h
    rw [dite_eq_left hpos] at h
    cases h
  · intro hex
    by_cases hpos : 0 < p.val - q.val
    · -- We have ¬ ∃ r, p = q + r, but 0 < p - q. Contradiction.
      exfalso
      apply hex
      refine ⟨⟨p.val - q.val, hpos⟩, ?_⟩
      apply (to_Rat_inj_iff _ _).mp
      show p.val = q.val + (p.val - q.val)
      rw [Rat.add_comm, Rat.sub_add_cancel]
    · unfold sub
      rw [dite_eq_right hpos]

@[rocq_alias cris.sub_diag]
theorem sub_diag (p : Qp) : (p - p : Option Qp) = none := by
  rw [sub_None]
  show p.val ≤ p.val
  exact Rat.le_refl

@[rocq_alias cris.add_sub]
theorem add_sub (p q : Qp) : ((p + q) - q : Option Qp) = some p := by
  rw [sub_Some]
  rw [add_comm_eq]

/-! ## Inverse / division order lemmas. -/

@[rocq_alias cris.inv_lt_mono]
theorem inv_lt_mono (p q : Qp) : p < q ↔ q⁻¹ < p⁻¹ := by
  suffices h : ∀ p q : Qp, p < q → q⁻¹ < p⁻¹ by
    refine ⟨h p q, ?_⟩
    intro hinv
    -- hinv : q⁻¹ < p⁻¹, apply h with the args (q⁻¹) (p⁻¹) to get (p⁻¹)⁻¹ < (q⁻¹)⁻¹
    have hinvinv : (p⁻¹)⁻¹ < (q⁻¹)⁻¹ := h q⁻¹ p⁻¹ hinv
    rw [inv_involutive, inv_involutive] at hinvinv
    exact hinvinv
  intro p q hpq
  apply (mul_lt_mono_l _ _ q).mpr
  rw [mul_inv_r]
  apply (mul_lt_mono_r _ _ p).mpr
  rw [← mul_assoc_eq, mul_inv_l, mul_1_l, mul_1_r]
  exact hpq

@[rocq_alias cris.inv_le_mono]
theorem inv_le_mono (p q : Qp) : p ≤ q ↔ q⁻¹ ≤ p⁻¹ := by
  rw [le_ngt, le_ngt, inv_lt_mono]

@[rocq_alias cris.div_le_mono_l]
theorem div_le_mono_l (p q r : Qp) : q ≤ p ↔ r / p ≤ r / q := by
  show q ≤ p ↔ r * p⁻¹ ≤ r * q⁻¹
  rw [← mul_le_mono_l, inv_le_mono]

@[rocq_alias cris.div_le_mono_r]
theorem div_le_mono_r (p q r : Qp) : p ≤ q ↔ p / r ≤ q / r := mul_le_mono_r p q r⁻¹

@[rocq_alias cris.div_lt_mono_l]
theorem div_lt_mono_l (p q r : Qp) : q < p ↔ r / p < r / q := by
  show q < p ↔ r * p⁻¹ < r * q⁻¹
  rw [← mul_lt_mono_l, inv_lt_mono]

@[rocq_alias cris.div_lt_mono_r]
theorem div_lt_mono_r (p q r : Qp) : p < q ↔ p / r < q / r := mul_lt_mono_r p q r⁻¹

@[rocq_alias cris.div_lt]
theorem div_lt (p q : Qp) : 1 < q → p / q < p := by
  intro h
  -- div_lt_mono_l : q ≤ p ↔ r / p ≤ r / q, so taking (q := 1) (p := q) (r := p) gives:
  --   1 < q ↔ p / q < p / 1
  have := (div_lt_mono_l q 1 p).mp h
  rw [div_1] at this
  exact this

@[rocq_alias cris.div_le]
theorem div_le (p q : Qp) : 1 ≤ q → p / q ≤ p := by
  intro h
  have := (div_le_mono_l q 1 p).mp h
  rw [div_1] at this
  exact this

/-! ## Lower bounds and splitting lemmas. -/

@[rocq_alias cris.lower_bound]
theorem lower_bound (q1 q2 : Qp) : ∃ q q1' q2' : Qp, q1 = q + q1' ∧ q2 = q + q2' := by
  suffices h : ∀ q1 q2 : Qp, q1 ≤ q2 →
      ∃ q q1' q2' : Qp, q1 = q + q1' ∧ q2 = q + q2' by
    rcases lt_ge_cases q2 q1 with hlt | hle
    · rcases h q2 q1 (lt_le_incl _ _ hlt) with ⟨q, q2', q1', heq2, heq1⟩
      exact ⟨q, q1', q2', heq1, heq2⟩
    · exact h q1 q2 hle
  intro q1 q2 hle
  refine ⟨q1 / 2, q1 / 2, ?_⟩
  have h_one_lt_two : (1 : Qp) < 2 := by
    show (1 : Qp).val < (2 : Qp).val
    rw [one_toRat, two_toRat]
    decide
  have h_half_lt : q1 / 2 < q2 := by
    have hq1 : q1 / 2 < q1 := div_lt q1 2 h_one_lt_two
    exact lt_le_trans _ _ _ hq1 hle
  rcases (lt_sum (q1 / 2) q2).mp h_half_lt with ⟨q2', heq⟩
  refine ⟨q2', ?_, heq⟩
  exact (div_2 q1).symm

@[rocq_alias cris.lower_bound_lt]
theorem lower_bound_lt (q1 q2 : Qp) : ∃ q : Qp, q < q1 ∧ q < q2 := by
  rcases lower_bound q1 q2 with ⟨q, q1', q2', heq1, heq2⟩
  refine ⟨q, ?_, ?_⟩
  · rw [heq1]; exact lt_add_l q q1'
  · rw [heq2]; exact lt_add_l q q2'

@[rocq_alias cris.cross_split]
theorem cross_split (a b c d : Qp) :
    a + b = c + d →
    ∃ ac ad bc bd : Qp, ac + ad = a ∧ bc + bd = b ∧ ac + bc = c ∧ ad + bd = d := by
  intro habcd
  suffices h : ∀ a b c d : Qp, a < c → a + b = c + d →
      ∃ ac ad bc bd : Qp, ac + ad = a ∧ bc + bd = b ∧ ac + bc = c ∧ ad + bd = d by
    rcases lt_ge_cases a c with hlt | hle
    · exact h a b c d hlt habcd
    · rw [le_lteq] at hle
      rcases hle with hlt | heq
      · -- swap a↔c, b↔d
        rcases h c d a b hlt habcd.symm with ⟨ac', ad', bc', bd', h1, h2, h3, h4⟩
        -- h1: ac' + ad' = c, h2: bc' + bd' = d, h3: ac' + bc' = a, h4: ad' + bd' = b
        -- Want: result ac + ad = a, bc + bd = b, ac + bc = c, ad + bd = d
        -- Map: ac := ac', ad := bc', bc := ad', bd := bd'
        exact ⟨ac', bc', ad', bd', h3, h4, h1, h2⟩
      · -- heq : a = c, so subst replaces a with c
        subst heq
        -- habcd : c + b = c + d
        have hbd : b = d := (add_inj_r c).inj habcd
        subst hbd
        -- now goal : ∃ ac ad bc bd, ac + ad = c ∧ bc + bd = b ∧ ac + bc = c ∧ ad + bd = b
        rcases lower_bound c b with ⟨q, c', b', hc, hb⟩
        -- c = q + c', b = q + b'
        -- Pick: ac := c', ad := q, bc := q, bd := b'
        -- Verify:
        --   ac + ad = c' + q = q + c' = c (hc.symm with comm)
        --   bc + bd = q + b' = b (hb.symm)
        --   ac + bc = c' + q = q + c' = c
        --   ad + bd = q + b' = b
        exact ⟨c', q, q, b',
          by rw [add_comm_eq]; exact hc.symm,
          hb.symm,
          by rw [add_comm_eq]; exact hc.symm,
          hb.symm⟩
  intro a b c d hac habcd
  rcases (lt_sum a c).mp hac with ⟨e, he⟩
  subst he
  -- habcd: a + b = (a + e) + d
  rw [← add_assoc_eq] at habcd
  -- habcd: a + b = a + (e + d)
  have hbed : b = e + d := (add_inj_r a).inj habcd
  subst hbed
  -- Now: a, e + d, a + e, d
  -- lower_bound a d gives q, a', d' with a = q + a', d = q + d'
  rcases lower_bound a d with ⟨q, a', d', ha, hd⟩
  -- Want: ac + ad = a, bc + bd = e+d, ac + bc = a+e, ad + bd = d
  -- Pick: ac = a', ad = q, bc = q + e, bd = d'
  -- Verify:
  -- ac+ad = a' + q = q + a' = a ✓ (ha.symm with comm)
  -- bc+bd = (q+e) + d' = e + (q+d') = e + d ✓
  -- ac+bc = a' + (q+e) = (q+a') + e = a+e ✓
  -- ad+bd = q + d' = d ✓ (hd.symm)
  refine ⟨a', q, q + e, d', ?_, ?_, ?_, ?_⟩
  · rw [add_comm_eq]; exact ha.symm
  · -- (q + e) + d' = e + d
    rw [hd]
    -- Goal: q + e + d' = e + (q + d')
    rw [← add_assoc_eq]
    -- q + (e + d') = e + (q + d')
    rw [add_comm_eq q (e + d'), ← add_assoc_eq, add_comm_eq d' q]
  · -- a' + (q + e) = a + e
    rw [ha, add_assoc_eq, add_comm_eq a' q]
  · exact hd.symm

@[rocq_alias cris.bounded_split]
theorem bounded_split (p r : Qp) : ∃ q1 q2 : Qp, q1 ≤ r ∧ p = q1 + q2 := by
  rcases lt_ge_cases r p with hlt | hle
  · rcases (lt_sum r p).mp hlt with ⟨q, hq⟩
    refine ⟨r, q, ?_, hq⟩
    show r.val ≤ r.val
    exact Rat.le_refl
  · refine ⟨p / 2, p / 2, ?_, ?_⟩
    · -- p / 2 ≤ p ≤ r
      have h_one_lt_two : (1 : Qp) ≤ 2 := by
        show (1 : Qp).val ≤ (2 : Qp).val
        rw [one_toRat, two_toRat]
        decide
      have hp2p : p / 2 ≤ p := div_le p 2 h_one_lt_two
      exact Rat.le_trans hp2p hle
    · exact (div_2 p).symm

/-! ## Max / min lemmas. -/

@[rocq_alias cris.max_spec]
theorem max_spec (q p : Qp) :
    (q < p ∧ max q p = p) ∨ (p ≤ q ∧ max q p = q) := by
  unfold max
  by_cases hqp : le q p
  · rcases (le_lteq q p).mp hqp with hlt | heq
    · left
      refine ⟨hlt, ?_⟩
      rw [ite_eq_left hqp]
    · right
      subst heq
      refine ⟨?_, ?_⟩
      · show q.val ≤ q.val; exact Rat.le_refl
      · rw [ite_eq_left hqp]
  · right
    have hple : p ≤ q := by
      have hnle : ¬ q.val ≤ p.val := hqp
      exact Rat.le_of_lt (Rat.not_le.mp hnle)
    refine ⟨hple, ?_⟩
    rw [ite_eq_right hqp]

@[rocq_alias cris.max_spec_le]
theorem max_spec_le (q p : Qp) :
    (q ≤ p ∧ max q p = p) ∨ (p ≤ q ∧ max q p = q) := by
  rcases max_spec q p with ⟨hlt, heq⟩ | ⟨hle, heq⟩
  · left; exact ⟨lt_le_incl _ _ hlt, heq⟩
  · right; exact ⟨hle, heq⟩

@[rocq_alias cris.max_assoc]
instance max_assoc' : Assoc (@Eq Qp) max where
  assoc q p o := by
    unfold max
    by_cases hqp : le q p
    all_goals by_cases hpo : le p o
    · have hqo : le q o := Rat.le_trans hqp hpo
      simp [hqp, hpo, hqo]
    · simp [hqp, hpo]
    · simp [hqp, hpo]
    · have hnqo : ¬ le q o := by
        intro hqo
        have hpq : p.val < q.val := Rat.not_le.mp hqp
        have hop : o.val < p.val := Rat.not_le.mp hpo
        have hoq : o.val < q.val := Trans.trans hop hpq
        have hqo' : q.val ≤ o.val := hqo
        exact absurd hqo' (Rat.not_le.mpr hoq)
      simp [hqp, hpo, hnqo]

@[rocq_alias cris.max_comm]
instance max_comm' : Comm (@Eq Qp) max where
  comm q p := by
    rcases max_spec_le q p with ⟨h1, heq1⟩ | ⟨h1, heq1⟩
    -- max_spec_le q p left: h1 : q ≤ p, heq1 : max q p = p
    -- max_spec_le q p right: h1 : p ≤ q, heq1 : max q p = q
    · -- h1 : q ≤ p, heq1 : max q p = p
      rcases max_spec_le p q with ⟨h2, heq2⟩ | ⟨h2, heq2⟩
      · -- h2 : p ≤ q, heq2 : max p q = q. Goal after rw: p = q. Use antisymm.
        rw [heq1, heq2]
        have hr1 : p.val ≤ q.val := h2
        have hr2 : q.val ≤ p.val := h1
        exact (to_Rat_inj_iff _ _).mp (Rat.le_antisymm hr1 hr2)
      · -- h2 : q ≤ p, heq2 : max p q = p. Goal after rw: p = p. Done.
        rw [heq1, heq2]
    · -- h1 : p ≤ q, heq1 : max q p = q
      rcases max_spec_le p q with ⟨h2, heq2⟩ | ⟨h2, heq2⟩
      · -- h2 : p ≤ q, heq2 : max p q = q. Goal after rw: q = q. Done.
        rw [heq1, heq2]
      · -- h2 : q ≤ p, heq2 : max p q = p. Goal after rw: q = p. Use antisymm.
        rw [heq1, heq2]
        have hr1 : q.val ≤ p.val := h2
        have hr2 : p.val ≤ q.val := h1
        exact (to_Rat_inj_iff _ _).mp (Rat.le_antisymm hr1 hr2)

@[rocq_alias cris.max_id]
theorem max_id (q : Qp) : max q q = q := by
  rcases max_spec q q with ⟨_, heq⟩ | ⟨_, heq⟩ <;> exact heq

@[rocq_alias cris.le_max_l]
theorem le_max_l (q p : Qp) : q ≤ max q p := by
  unfold max
  by_cases h : le q p
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; show q.val ≤ q.val; exact Rat.le_refl

@[rocq_alias cris.le_max_r]
theorem le_max_r (q p : Qp) : p ≤ max q p := by
  rw [show max q p = max p q from Comm.comm q p]
  exact le_max_l p q

@[rocq_alias cris.max_add]
theorem max_add (q p : Qp) : max q p ≤ q + p := by
  unfold max
  by_cases h : le q p
  · rw [ite_eq_left h]; exact le_add_r q p
  · rw [ite_eq_right h]; exact le_add_l q p

@[rocq_alias cris.max_lub_l]
theorem max_lub_l (q p o : Qp) : max q p ≤ o → q ≤ o := by
  intro h
  unfold max at h
  by_cases hqp : le q p
  · rw [ite_eq_left hqp] at h; exact Rat.le_trans hqp h
  · rw [ite_eq_right hqp] at h; exact h

@[rocq_alias cris.max_lub_r]
theorem max_lub_r (q p o : Qp) : max q p ≤ o → p ≤ o := by
  intro h
  rw [show max q p = max p q from Comm.comm q p] at h
  exact max_lub_l p q o h

@[rocq_alias cris.min_spec]
theorem min_spec (q p : Qp) :
    (q < p ∧ min q p = q) ∨ (p ≤ q ∧ min q p = p) := by
  unfold min
  by_cases hqp : le q p
  · rcases (le_lteq q p).mp hqp with hlt | heq
    · left
      refine ⟨hlt, ?_⟩
      rw [ite_eq_left hqp]
    · right
      subst heq
      refine ⟨?_, ?_⟩
      · show q.val ≤ q.val; exact Rat.le_refl
      · rw [ite_eq_left hqp]
  · right
    have hple : p ≤ q := by
      have hnle : ¬ q.val ≤ p.val := hqp
      exact Rat.le_of_lt (Rat.not_le.mp hnle)
    refine ⟨hple, ?_⟩
    rw [ite_eq_right hqp]

@[rocq_alias cris.min_spec_le]
theorem min_spec_le (q p : Qp) :
    (q ≤ p ∧ min q p = q) ∨ (p ≤ q ∧ min q p = p) := by
  rcases min_spec q p with ⟨hlt, heq⟩ | ⟨hle, heq⟩
  · left; exact ⟨lt_le_incl _ _ hlt, heq⟩
  · right; exact ⟨hle, heq⟩

@[rocq_alias cris.min_assoc]
instance min_assoc' : Assoc (@Eq Qp) min where
  assoc q p o := by
    unfold min
    by_cases hqp : le q p
    all_goals by_cases hpo : le p o
    · have hqo : le q o := Rat.le_trans hqp hpo
      simp [hqp, hpo, hqo]
    · simp [hqp, hpo]
    · simp [hqp, hpo]
    · -- ¬ q ≤ p, ¬ p ≤ o ⇒ ¬ q ≤ o
      have hnqo : ¬ le q o := by
        intro hqo
        have hpq : p.val < q.val := Rat.not_le.mp hqp
        have hop : o.val < p.val := Rat.not_le.mp hpo
        have hoq : o.val < q.val := Trans.trans hop hpq
        exact absurd (hqo : q.val ≤ o.val) (Rat.not_le.mpr hoq)
      simp [hqp, hpo, hnqo]

@[rocq_alias cris.min_comm]
instance min_comm' : Comm (@Eq Qp) min where
  comm q p := by
    rcases min_spec_le q p with ⟨h1, heq1⟩ | ⟨h1, heq1⟩
    -- min_spec_le q p left branch: h1 : q ≤ p, heq1 : min q p = q
    -- min_spec_le q p right branch: h1 : p ≤ q, heq1 : min q p = p
    · -- h1 : q ≤ p, heq1 : min q p = q
      rcases min_spec_le p q with ⟨h2, heq2⟩ | ⟨h2, heq2⟩
      · -- h2 : p ≤ q, heq2 : min p q = p. Goal after rw: q = p. Use antisymm.
        rw [heq1, heq2]
        have hr1 : q.val ≤ p.val := h1
        have hr2 : p.val ≤ q.val := h2
        exact (to_Rat_inj_iff _ _).mp (Rat.le_antisymm hr1 hr2)
      · -- h2 : q ≤ p, heq2 : min p q = q. Goal after rw: q = q. Done.
        rw [heq1, heq2]
    · -- h1 : p ≤ q, heq1 : min q p = p
      rcases min_spec_le p q with ⟨h2, heq2⟩ | ⟨h2, heq2⟩
      · -- h2 : p ≤ q, heq2 : min p q = p. Goal after rw: p = p. Done.
        rw [heq1, heq2]
      · -- h2 : q ≤ p, heq2 : min p q = q. Goal after rw: p = q. Use antisymm.
        rw [heq1, heq2]
        have hr1 : p.val ≤ q.val := h1
        have hr2 : q.val ≤ p.val := h2
        exact (to_Rat_inj_iff _ _).mp (Rat.le_antisymm hr1 hr2)

@[rocq_alias cris.min_id]
theorem min_id (q : Qp) : min q q = q := by
  rcases min_spec q q with ⟨_, heq⟩ | ⟨_, heq⟩ <;> exact heq

@[rocq_alias cris.le_min_r]
theorem le_min_r (q p : Qp) : min q p ≤ p := by
  rcases min_spec_le q p with ⟨h, heq⟩ | ⟨_, heq⟩
  · rw [heq]; exact h
  · rw [heq]; show p.val ≤ p.val; exact Rat.le_refl

@[rocq_alias cris.le_min_l]
theorem le_min_l (p q : Qp) : min p q ≤ p := by
  rw [show min p q = min q p from Comm.comm p q]
  exact le_min_r q p

@[rocq_alias cris.min_l_iff]
theorem min_l_iff (q p : Qp) : min q p = q ↔ q ≤ p := by
  rcases min_spec_le q p with ⟨h, heq⟩ | ⟨h, heq⟩
  · refine ⟨fun _ => h, fun _ => heq⟩
  · refine ⟨fun heq' => ?_, fun hqp => ?_⟩
    · rw [heq] at heq'
      have hpeq : p = q := heq'
      subst hpeq
      exact h
    · rw [heq]
      exact (to_Rat_inj_iff _ _).mp (Rat.le_antisymm h hqp)

@[rocq_alias cris.min_r_iff]
theorem min_r_iff (q p : Qp) : min q p = p ↔ p ≤ q := by
  rw [show min q p = min p q from Comm.comm q p]
  exact min_l_iff p q

end Qp

/-! ## `pos_to_Qp` lemmas. -/

@[rocq_alias cris.pos_to_Qp_1]
theorem pos_to_Qp_1 : pos_to_Qp Pos.xH = (1 : Qp) := rfl

@[rocq_alias cris.pos_to_Qp_inj]
theorem pos_to_Qp_inj (n m : Pos) : pos_to_Qp n = pos_to_Qp m → n = m := by
  intro h
  apply Pos.Pos_toNat_inj
  have h1 : (n.toNat : Rat) = (m.toNat : Rat) := congrArg Subtype.val h
  exact_mod_cast h1

@[rocq_alias cris.pos_to_Qp_inj_iff]
theorem pos_to_Qp_inj_iff (n m : Pos) : pos_to_Qp n = pos_to_Qp m ↔ n = m :=
  ⟨pos_to_Qp_inj n m, fun h => by rw [h]⟩

@[rocq_alias cris.pos_to_Qp_inj_le]
theorem pos_to_Qp_inj_le (n m : Pos) : n.toNat ≤ m.toNat ↔ pos_to_Qp n ≤ pos_to_Qp m := by
  show n.toNat ≤ m.toNat ↔ (n.toNat : Rat) ≤ (m.toNat : Rat)
  exact Rat.natCast_le_natCast.symm

@[rocq_alias cris.pos_to_Qp_inj_lt]
theorem pos_to_Qp_inj_lt (n m : Pos) : n.toNat < m.toNat ↔ pos_to_Qp n < pos_to_Qp m := by
  show n.toNat < m.toNat ↔ (n.toNat : Rat) < (m.toNat : Rat)
  exact Rat.natCast_lt_natCast.symm

/-! ### Internal `Pos` arithmetic helpers used by `pos_to_Qp_add/mul`. -/

namespace Pos

/-- `Pos.succ` increments `toNat` by one. -/
private theorem succ_toNat' (p : Pos) : (Pos.succ p).toNat = p.toNat + 1 := by
  induction p with
  | xH => decide
  | xI p ih =>
    show (Pos.succ p).xO.toNat = p.xI.toNat + 1
    simp only [Pos.toNat]; rw [ih]; omega
  | xO _ _ => rfl

-- `Pos.add` is a homomorphism into `Nat` via `toNat`.
mutual
  private theorem add_toNat' :
      ∀ (x y : Pos), (Pos.add x y).toNat = x.toNat + y.toNat
    | p~1, q~1 => by
      show (Pos.addCarry p q).xO.toNat = p.xI.toNat + q.xI.toNat
      simp only [Pos.toNat]; rw [addCarry_toNat']; omega
    | p~1, q~0 => by
      show (Pos.add p q).xI.toNat = p.xI.toNat + q.xO.toNat
      simp only [Pos.toNat]; rw [add_toNat']; omega
    | p~1, .xH => by
      show (Pos.succ p).xO.toNat = p.xI.toNat + Pos.xH.toNat
      simp only [Pos.toNat]; rw [succ_toNat']; omega
    | p~0, q~1 => by
      show (Pos.add p q).xI.toNat = p.xO.toNat + q.xI.toNat
      simp only [Pos.toNat]; rw [add_toNat']; omega
    | p~0, q~0 => by
      show (Pos.add p q).xO.toNat = p.xO.toNat + q.xO.toNat
      simp only [Pos.toNat]; rw [add_toNat']; omega
    | p~0, .xH => by
      show p.xI.toNat = p.xO.toNat + Pos.xH.toNat
      simp only [Pos.toNat]
    | .xH, q~1 => by
      show (Pos.succ q).xO.toNat = Pos.xH.toNat + q.xI.toNat
      simp only [Pos.toNat]; rw [succ_toNat']; omega
    | .xH, q~0 => by
      show q.xI.toNat = Pos.xH.toNat + q.xO.toNat
      simp only [Pos.toNat]; omega
    | .xH, .xH => by decide

  private theorem addCarry_toNat' :
      ∀ (x y : Pos), (Pos.addCarry x y).toNat = x.toNat + y.toNat + 1
    | p~1, q~1 => by
      show (Pos.addCarry p q).xI.toNat = p.xI.toNat + q.xI.toNat + 1
      simp only [Pos.toNat]; rw [addCarry_toNat']; omega
    | p~1, q~0 => by
      show (Pos.addCarry p q).xO.toNat = p.xI.toNat + q.xO.toNat + 1
      simp only [Pos.toNat]; rw [addCarry_toNat']; omega
    | p~1, .xH => by
      show (Pos.succ p).xI.toNat = p.xI.toNat + Pos.xH.toNat + 1
      simp only [Pos.toNat]; rw [succ_toNat']; omega
    | p~0, q~1 => by
      show (Pos.addCarry p q).xO.toNat = p.xO.toNat + q.xI.toNat + 1
      simp only [Pos.toNat]; rw [addCarry_toNat']; omega
    | p~0, q~0 => by
      show (Pos.add p q).xI.toNat = p.xO.toNat + q.xO.toNat + 1
      simp only [Pos.toNat]; rw [add_toNat']; omega
    | p~0, .xH => by
      show (Pos.succ p).xO.toNat = p.xO.toNat + Pos.xH.toNat + 1
      simp only [Pos.toNat]; rw [succ_toNat']; omega
    | .xH, q~1 => by
      show (Pos.succ q).xI.toNat = Pos.xH.toNat + q.xI.toNat + 1
      simp only [Pos.toNat]; rw [succ_toNat']; omega
    | .xH, q~0 => by
      show (Pos.succ q).xO.toNat = Pos.xH.toNat + q.xO.toNat + 1
      simp only [Pos.toNat]; rw [succ_toNat']; omega
    | .xH, .xH => by decide
end

/-- `Pos.mul` is a homomorphism into `Nat` via `toNat`. -/
private theorem mul_toNat' :
    ∀ (x y : Pos), (Pos.mul x y).toNat = x.toNat * y.toNat
  | .xH, _ => by simp [Pos.mul, Pos.toNat]
  | x~0, y => by
    show (Pos.mul x y).xO.toNat = x.xO.toNat * y.toNat
    simp only [Pos.toNat]
    rw [mul_toNat', Nat.mul_assoc]
  | x~1, y => by
    show (Pos.add (Pos.mul x y).xO y).toNat = x.xI.toNat * y.toNat
    rw [add_toNat']
    simp only [Pos.toNat]
    rw [mul_toNat', Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc]

end Pos

@[rocq_alias cris.pos_to_Qp_add]
theorem pos_to_Qp_add (x y : Pos) :
    pos_to_Qp x + pos_to_Qp y = pos_to_Qp (x + y) := by
  apply (Qp.to_Rat_inj_iff _ _).mp
  show (x.toNat : Rat) + (y.toNat : Rat) = (((x + y).toNat : Nat) : Rat)
  have h : (x + y : Pos).toNat = x.toNat + y.toNat := Pos.add_toNat' x y
  rw [h, Rat.natCast_add]

@[rocq_alias cris.pos_to_Qp_mul]
theorem pos_to_Qp_mul (x y : Pos) :
    pos_to_Qp x * pos_to_Qp y = pos_to_Qp (x * y) := by
  apply (Qp.to_Rat_inj_iff _ _).mp
  show (x.toNat : Rat) * (y.toNat : Rat) = (((x * y).toNat : Nat) : Rat)
  have h : (x * y : Pos).toNat = x.toNat * y.toNat := Pos.mul_toNat' x y
  rw [h, Rat.natCast_mul]

end Iris.Std
