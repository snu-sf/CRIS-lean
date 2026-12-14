/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Std.Positives
public import Mathlib.Data.Int.Bitwise
public import Mathlib.Data.Nat.Size
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Integer bit-list utilities

Necessary declaration-order slice of `CompCert-intptr/lib/Zbits.v`.
-/

namespace ClightPlus

@[rocq_alias two_p]
def two_p (x : _root_.Int) : _root_.Int :=
  if x < 0 then 0 else (2 : _root_.Int) ^ x.toNat

@[rocq_alias two_p_is_exp]
theorem two_p_is_exp (x y : _root_.Int) (HX : 0 ≤ x) (HY : 0 ≤ y) :
    two_p (x + y) = two_p x * two_p y := by
  have HNX : ¬x < 0 := by omega
  have HNY : ¬y < 0 := by omega
  have HNXY : ¬x + y < 0 := by omega
  simp only [two_p, if_neg HNX, if_neg HNY, if_neg HNXY]
  rw [_root_.Int.toNat_add HX HY, _root_.Int.pow_add]

@[rocq_alias two_p_gt_ZERO]
theorem two_p_gt_ZERO (x : _root_.Int) (HX : 0 ≤ x) :
    0 < two_p x := by
  have HNX : ¬x < 0 := by omega
  simp only [two_p, if_neg HNX]
  exact _root_.Int.pow_pos (by decide)

@[rocq_alias two_p_monotone]
theorem two_p_monotone (x y : _root_.Int) (HXY : 0 ≤ x ∧ x ≤ y) :
    two_p x ≤ two_p y := by
  have HD : 0 ≤ y - x := by omega
  have HEQ : y = x + (y - x) := by omega
  rw [HEQ, two_p_is_exp x (y - x) HXY.1 HD]
  have HXPOS : 0 < two_p x := two_p_gt_ZERO x HXY.1
  have HDPOS : 0 < two_p (y - x) := two_p_gt_ZERO (y - x) HD
  calc
    two_p x = two_p x * 1 := by simp
    _ ≤ two_p x * two_p (y - x) :=
      _root_.Int.mul_le_mul_of_nonneg_left (by omega)
        (_root_.Int.le_of_lt HXPOS)

@[rocq_alias two_p_monotone_strict]
theorem two_p_monotone_strict (x y : _root_.Int)
    (HXY : 0 ≤ x ∧ x < y) :
    two_p x < two_p y := by
  have HYM1 : 0 ≤ y - 1 := by omega
  have HMONO : two_p x ≤ two_p (y - 1) :=
    two_p_monotone x (y - 1) ⟨HXY.1, by omega⟩
  have HPOS : 0 < two_p (y - 1) := two_p_gt_ZERO (y - 1) HYM1
  have HEQ : y = (y - 1) + 1 := by omega
  rw [HEQ, two_p_is_exp (y - 1) 1 HYM1 (by omega)]
  have HONE : two_p 1 = 2 := by decide
  rw [HONE]
  omega

/-! ## Size of integers, in bits -/

@[rocq_alias Zsize]
def Zsize (x : _root_.Int) : _root_.Int :=
  Nat.size x.toNat

@[rocq_alias Zsize_pos]
theorem Zsize_pos (x : _root_.Int) : 0 ≤ Zsize x := by
  unfold Zsize
  omega

@[rocq_alias Zsize_pos']
theorem Zsize_pos' (x : _root_.Int) (H : 0 < x) :
    0 < Zsize x := by
  unfold Zsize
  have HtoNat : 0 < x.toNat := by omega
  exact_mod_cast Nat.size_pos.mpr HtoNat

@[rocq_alias Zsize_monotone]
theorem Zsize_monotone (x y : _root_.Int)
    (H : 0 ≤ x ∧ x ≤ y) : Zsize x ≤ Zsize y := by
  have Hxy : x.toNat ≤ y.toNat :=
    _root_.Int.toNat_le_toNat H.2
  have Hy : y.toNat < 2 ^ Nat.size y.toNat :=
    Nat.size_le.mp (by rfl)
  have Hx : x.toNat < 2 ^ Nat.size y.toNat :=
    Nat.lt_of_le_of_lt Hxy Hy
  have Hsize : Nat.size x.toNat ≤ Nat.size y.toNat :=
    Nat.size_le.mpr Hx
  unfold Zsize
  exact_mod_cast Hsize

@[rocq_alias Z_one_bits]
def Z_one_bits : Nat → _root_.Int → _root_.Int → List _root_.Int
  | 0, _, _ => []
  | n + 1, x, i =>
      if x % 2 = 1 then
        i :: Z_one_bits n (x / 2) (i + 1)
      else
        Z_one_bits n (x / 2) (i + 1)

@[rocq_alias powerserie]
def powerserie : List _root_.Int → _root_.Int
  | [] => 0
  | x :: xs => two_p x + powerserie xs

@[rocq_alias Z_one_bits_powerserie]
theorem Z_one_bits_powerserie (n : Nat) (x : _root_.Int)
    (HX0 : 0 ≤ x) (HXN : x < (2 : _root_.Int) ^ n) :
    x = powerserie (Z_one_bits n x 0) := by
  have HSTEP (i : _root_.Int) (HI : 0 ≤ i) :
      two_p (i + 1) = 2 * two_p i := by
    have HNI : ¬i < 0 := by omega
    have HNIP : ¬i + 1 < 0 := by omega
    simp only [two_p, if_neg HNI, if_neg HNIP]
    rw [_root_.Int.toNat_add (by omega) (by omega)]
    change (2 : _root_.Int) ^ Nat.succ i.toNat =
      2 * (2 : _root_.Int) ^ i.toNat
    rw [_root_.Int.pow_succ]
    exact _root_.Int.mul_comm _ _
  have AUX : ∀ n x i, 0 ≤ i → 0 ≤ x →
      x < (2 : _root_.Int) ^ n →
      x * two_p i = powerserie (Z_one_bits n x i) := by
    intro n
    induction n with
    | zero =>
        intro x i HI HX0 HXN
        have HX : x = 0 := by omega
        subst x
        simp [Z_one_bits, powerserie]
    | succ n IH =>
        intro x i HI HX0 HXN
        have HQ0 : 0 ≤ x / 2 :=
          _root_.Int.ediv_nonneg HX0 (by omega)
        have HQN : x / 2 < (2 : _root_.Int) ^ n := by
          apply _root_.Int.ediv_lt_of_lt_mul (by omega)
          simpa [_root_.Int.pow_succ] using HXN
        have HREC := IH (x / 2) (i + 1) (by omega) HQ0 HQN
        have HREM0 : 0 ≤ x % 2 :=
          _root_.Int.emod_nonneg x (by omega)
        have HREM2 : x % 2 < 2 :=
          _root_.Int.emod_lt_of_pos x (by omega)
        have HDECOMP : 2 * (x / 2) + x % 2 = x :=
          _root_.Int.mul_ediv_add_emod x 2
        simp only [Z_one_bits]
        by_cases HODD : x % 2 = 1
        · rw [if_pos HODD]
          simp only [powerserie]
          rw [← HREC, HSTEP i HI]
          have HX : x = 2 * (x / 2) + 1 := by omega
          calc
            x * two_p i = (2 * (x / 2) + 1) * two_p i :=
              congrArg (fun z => z * two_p i) HX
            _ =
                2 * ((x / 2) * two_p i) + two_p i := by
              rw [_root_.Int.add_mul, _root_.Int.mul_assoc]
              simp
            _ = two_p i + (x / 2) * (2 * two_p i) := by
              rw [← _root_.Int.mul_assoc (x / 2) 2 (two_p i)]
              rw [_root_.Int.mul_comm (x / 2) 2]
              rw [_root_.Int.add_comm, _root_.Int.mul_assoc]
        · rw [if_neg HODD]
          rw [← HREC, HSTEP i HI]
          have HREM : x % 2 = 0 := by omega
          have HX : x = 2 * (x / 2) := by omega
          calc
            x * two_p i = (2 * (x / 2)) * two_p i :=
              congrArg (fun z => z * two_p i) HX
            _ = ((x / 2) * 2) * two_p i := by
              rw [_root_.Int.mul_comm 2 (x / 2)]
            _ = (x / 2) * (2 * two_p i) :=
              _root_.Int.mul_assoc _ _ _
  simpa [two_p] using AUX n x 0 (by omega) HX0 HXN

@[rocq_alias Z_one_bits_range]
theorem Z_one_bits_range (n : Nat) (x i : _root_.Int)
    (HIN : i ∈ Z_one_bits n x 0) :
    0 ≤ i ∧ i < (n : _root_.Int) := by
  have AUX : ∀ n x first j, j ∈ Z_one_bits n x first →
      first ≤ j ∧ j < first + (n : _root_.Int) := by
    intro n
    induction n with
    | zero =>
        intro x first j H
        simp [Z_one_bits] at H
    | succ n IH =>
        intro x first j H
        simp only [Z_one_bits] at H
        split at H
        · simp only [List.mem_cons] at H
          rcases H with H | H
          · subst j
            omega
          · have HR := IH (x / 2) (first + 1) j H
            push_cast
            omega
        · have HR := IH (x / 2) (first + 1) j H
          push_cast
          omega
  have H := AUX n x 0 i HIN
  simpa using H

@[rocq_alias P_is_power2]
def P_is_power2 : Pos → Bool
  | Pos.xH => true
  | Pos.xO q => P_is_power2 q
  | Pos.xI _ => false

@[rocq_alias Z_is_power2]
def Z_is_power2 : _root_.Int → Option _root_.Int
  | .ofNat 0 => none
  | .ofNat (n + 1) =>
      let p := Pos.ofNat n
      if P_is_power2 p then some (Nat.log2 (n + 1)) else none
  | .negSucc _ => none

private theorem pos_toNat_succ (p : Pos) :
    p.succ.toNat = p.toNat + 1 := by
  induction p with
  | xH => rfl
  | xI p IH =>
      simp [Pos.succ, Pos.toNat, IH]
      omega
  | xO p IH =>
      rfl

private theorem pos_toNat_ofNat (n : Nat) :
    (Pos.ofNat n).toNat = n + 1 := by
  induction n with
  | zero => rfl
  | succ n IH =>
      simp only [Pos.ofNat]
      rw [pos_toNat_succ, IH]

private theorem P_is_power2_sound_nat (p : Pos)
    (H : P_is_power2 p = true) :
    p.toNat = 2 ^ Nat.log2 p.toNat := by
  induction p with
  | xH => rfl
  | xI p IH =>
      simp [P_is_power2] at H
  | xO p IH =>
      simp only [P_is_power2] at H
      simp only [Pos.toNat]
      rw [Nat.log2_two_mul (Nat.ne_of_gt (Pos.Pos_toNat_pos p))]
      rw [Nat.pow_succ, ← IH H]
      omega

@[rocq_alias P_is_power2_sound]
theorem P_is_power2_sound (p : Pos) (H : P_is_power2 p = true) :
    (p.toNat : _root_.Int) =
      two_p (_root_.Int.ofNat (Nat.log2 p.toNat)) := by
  have HP := P_is_power2_sound_nat p H
  unfold two_p
  rw [if_neg (by simp)]
  change (p.toNat : _root_.Int) =
    (2 : _root_.Int) ^ Nat.log2 p.toNat
  exact_mod_cast HP

@[rocq_alias Z_is_power2_nonneg]
theorem Z_is_power2_nonneg (x i : _root_.Int)
    (H : Z_is_power2 x = some i) :
    0 ≤ i := by
  cases x with
  | ofNat n =>
      cases n with
      | zero => simp [Z_is_power2] at H
      | succ n =>
          simp only [Z_is_power2] at H
          split at H
          · cases H
            omega
          · contradiction
  | negSucc n =>
      simp [Z_is_power2] at H

@[rocq_alias Z_is_power2_sound]
theorem Z_is_power2_sound (x i : _root_.Int)
    (H : Z_is_power2 x = some i) :
    x = two_p i ∧
      i = _root_.Int.ofNat (Nat.log2 x.natAbs) := by
  cases x with
  | ofNat n =>
      cases n with
      | zero => simp [Z_is_power2] at H
      | succ n =>
          simp only [Z_is_power2] at H
          split at H
          · rename_i HP
            cases H
            have HS := P_is_power2_sound (Pos.ofNat n) HP
            rw [pos_toNat_ofNat] at HS
            exact ⟨HS, by rfl⟩
          · contradiction
  | negSucc n =>
      simp [Z_is_power2] at H

@[rocq_alias Z_is_power2_range]
theorem Z_is_power2_range (n x i : _root_.Int) (HN : 0 ≤ n)
    (HXRANGE : 0 ≤ x ∧ x < two_p n)
    (HPOWER : Z_is_power2 x = some i) :
    0 ≤ i ∧ i < n := by
  have HI : 0 ≤ i := Z_is_power2_nonneg x i HPOWER
  have HX : x = two_p i := (Z_is_power2_sound x i HPOWER).1
  constructor
  · exact HI
  · by_cases HIN : i < n
    · exact HIN
    · have HNI : n ≤ i := _root_.Int.le_of_not_gt HIN
      have HMONO : two_p n ≤ two_p i :=
        two_p_monotone n i ⟨HN, HNI⟩
      rw [HX] at HXRANGE
      omega

end ClightPlus
