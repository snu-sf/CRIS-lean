module

public import CRIS.IrisCompat.Std.Option
public import CRIS.IrisCompat.Std.Orders

/-! Basic numeric lemmas used by the stdpp compatibility layer.

This file is a partial port of `stdpp/numbers.v`.  Since the Lean/Mathlib
core libraries already provide most of the basic arithmetic theory, the
ported lemmas here mostly re-state stdpp-named results so that downstream
modules can reuse them.  Proofs typically dispatch to Lean's `omega`,
`decide`, or `simp` tactics. -/

@[expose] public section

namespace Iris.Std

/-! ## `Nat` lemmas (stdpp's `Module Nat`) -/

namespace Nat

/-- stdpp: `Nat.eq_dec`. -/
def eq_dec (n m : Nat) : Decidable (n = m) := inferInstance

/-- stdpp: `Nat.le_dec`. -/
instance le_dec : RelDecision (α := Nat) (β := Nat) (· ≤ ·) where
  decide_rel _ _ := inferInstance

/-- stdpp: `Nat.lt_dec`. -/
instance lt_dec : RelDecision (α := Nat) (β := Nat) (· < ·) where
  decide_rel _ _ := inferInstance

/-- stdpp: `Nat.inhabited`. -/
instance inhabited : Inhabited Nat := ⟨0⟩

/-- stdpp: `Nat.succ_inj`. -/
instance succ_inj : Inj (@Eq Nat) (@Eq Nat) Nat.succ where
  inj h := Nat.succ.inj h

/-! ### Algebraic instances. -/

instance add_assoc' : Assoc (@Eq Nat) Nat.add where
  assoc x y z := (Nat.add_assoc x y z).symm

instance add_comm' : Comm (@Eq Nat) Nat.add where
  comm x y := Nat.add_comm x y

instance add_left_id : LeftId (@Eq Nat) 0 Nat.add where
  left_id := Nat.zero_add _

instance add_right_id : RightId (@Eq Nat) 0 Nat.add where
  right_id := Nat.add_zero _

instance sub_right_id : RightId (@Eq Nat) 0 Nat.sub where
  right_id := Nat.sub_zero _

instance mul_assoc' : Assoc (@Eq Nat) Nat.mul where
  assoc x y z := (Nat.mul_assoc x y z).symm

instance mul_comm' : Comm (@Eq Nat) Nat.mul where
  comm x y := Nat.mul_comm x y

instance mul_left_id : LeftId (@Eq Nat) 1 Nat.mul where
  left_id := Nat.one_mul _

instance mul_right_id : RightId (@Eq Nat) 1 Nat.mul where
  right_id := Nat.mul_one _

instance mul_left_absorb : LeftAbsorb (@Eq Nat) 0 Nat.mul where
  left_absorb := Nat.zero_mul _

instance mul_right_absorb : RightAbsorb (@Eq Nat) 0 Nat.mul where
  right_absorb := Nat.mul_zero _

/-! ### Order instances. -/

instance le_po : PartialOrder (α := Nat) (· ≤ ·) where
  refl := Nat.le_refl _
  trans := Nat.le_trans
  antisymm := Nat.le_antisymm

instance le_total_inst : Total (α := Nat) (· ≤ ·) where
  total x y := _root_.Nat.le_total x y

/-! ### Conversions and basic identities. -/

theorem lt_succ_r (n m : Nat) : n < m + 1 ↔ n ≤ m := by
  omega

theorem le_lteq (n m : Nat) : n ≤ m ↔ n < m ∨ n = m := by
  omega

theorem le_sum (x y : Nat) : x ≤ y ↔ ∃ z, y = x + z := by
  refine ⟨fun h => ⟨y - x, by omega⟩, ?_⟩
  rintro ⟨z, rfl⟩
  omega

theorem add_sub' (n m : Nat) : n + m - n = m := by omega

theorem le_add_sub (n m : Nat) : n ≤ m → m = n + (m - n) := by
  intro h; omega

theorem mul_reg_l (n m p : Nat) : p ≠ 0 → p * n = p * m → n = m := by
  intro hp h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) h

theorem mul_reg_r (n m p : Nat) : p ≠ 0 → n * p = m * p → n = m := by
  intro hp h
  rw [Nat.mul_comm n p, Nat.mul_comm m p] at h
  exact mul_reg_l n m p hp h

theorem lt_succ_succ (n : Nat) : n < n + 1 + 1 := by omega

theorem mul_split_l (n x1 x2 y1 y2 : Nat) :
    x2 < n → y2 < n → x1 * n + x2 = y1 * n + y2 → x1 = y1 ∧ x2 = y2 := by
  intro hx2 hy2 h
  have hpos : 0 < n := by omega
  -- The Euclidean division uniquely splits a number into quotient and remainder.
  have hdiv1 : x1 = (x1 * n + x2) / n := by
    have h1 : (x1 * n + x2) / n = x1 + x2 / n := by
      rw [Nat.add_comm (x1 * n) x2, Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
    rw [h1, Nat.div_eq_of_lt hx2, Nat.add_zero]
  have hdiv2 : y1 = (y1 * n + y2) / n := by
    have h2 : (y1 * n + y2) / n = y1 + y2 / n := by
      rw [Nat.add_comm (y1 * n) y2, Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
    rw [h2, Nat.div_eq_of_lt hy2, Nat.add_zero]
  have hxy : x1 = y1 := by rw [hdiv1, hdiv2, h]
  refine ⟨hxy, ?_⟩
  subst hxy; omega

theorem mul_split_r (n x1 x2 y1 y2 : Nat) :
    x1 < n → y1 < n → x1 + x2 * n = y1 + y2 * n → x1 = y1 ∧ x2 = y2 := by
  intro hx1 hy1 h
  have h' : x2 * n + x1 = y2 * n + y1 := by omega
  rcases mul_split_l n x2 x1 y2 y1 hx1 hy1 h' with ⟨h1, h2⟩
  exact ⟨h2, h1⟩

theorem divide_ne_0 (x y : Nat) : x ∣ y → y ≠ 0 → x ≠ 0 := by
  intro hxy hy hx
  apply hy
  subst hx
  exact Nat.eq_zero_of_zero_dvd hxy

/-! ### Iteration lemmas. -/

/-- Nat-indexed iteration. -/
def iter {A : Type u} : Nat → (A → A) → A → A
  | 0, _, x => x
  | n+1, f, x => f (iter n f x)

theorem iter_succ {A : Type u} (n : Nat) (f : A → A) (x : A) :
    iter (n + 1) f x = f (iter n f x) := rfl

theorem iter_succ_r {A : Type u} (n : Nat) (f : A → A) (x : A) :
    iter (n + 1) f x = iter n f (f x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    -- iter (k+2) f x = f (iter (k+1) f x) = f (iter k f (f x)) = iter (k+1) f (f x)
    show f (iter (k + 1) f x) = f (iter k f (f x))
    rw [ih]

theorem iter_add {A : Type u} (n1 n2 : Nat) (f : A → A) (x : A) :
    iter (n1 + n2) f x = iter n1 f (iter n2 f x) := by
  induction n1 with
  | zero =>
    show iter (0 + n2) f x = iter n2 f x
    rw [Nat.zero_add]
  | succ k ih =>
    -- iter (k+1+n2) f x = iter ((k+n2)+1) f x = f (iter (k+n2) f x) = f (iter k f (iter n2 f x))
    show iter (k + 1 + n2) f x = f (iter k f (iter n2 f x))
    have heq : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [heq]
    show f (iter (k + n2) f x) = f (iter k f (iter n2 f x))
    rw [ih]

theorem iter_mul {A : Type u} (n1 n2 : Nat) (f : A → A) (x : A) :
    iter (n1 * n2) f x = iter n1 (iter n2 f) x := by
  induction n1 with
  | zero =>
    show iter (0 * n2) f x = x
    rw [Nat.zero_mul]; rfl
  | succ k ih =>
    show iter ((k + 1) * n2) f x = iter n2 f (iter k (iter n2 f) x)
    have heq : (k + 1) * n2 = n2 + k * n2 := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [heq, iter_add, ih]

theorem iter_ind {A : Type u} (P : A → Prop) (f : A → A) (x : A) (k : Nat) :
    P x → (∀ y, P y → P (f y)) → P (iter k f x) := by
  intro hx hf
  induction k with
  | zero => exact hx
  | succ k ih => exact hf _ ih

/-! ### Modular arithmetic. -/

theorem add_mod_idemp_l (a b n : Nat) : n ≠ 0 → (a % n + b) % n = (a + b) % n := by
  intro _hn
  rw [Nat.add_mod, Nat.mod_mod]
  rw [← Nat.add_mod]

theorem div_lt_upper_bound (a b q : Nat) : b ≠ 0 → a < b * q → a / b < q := by
  intro hb h
  exact Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hb) |>.mpr (by rw [Nat.mul_comm]; exact h)

end Nat

/-! ## `Int` (`Z`) lemmas (stdpp's `Module Z`) -/

namespace Z

/-- stdpp: `Z.eq_dec`. -/
def eq_dec (n m : Int) : Decidable (n = m) := inferInstance

/-- stdpp: `Z.le_dec`. -/
instance le_dec : RelDecision (α := Int) (β := Int) (· ≤ ·) where
  decide_rel _ _ := inferInstance

/-- stdpp: `Z.lt_dec`. -/
instance lt_dec : RelDecision (α := Int) (β := Int) (· < ·) where
  decide_rel _ _ := inferInstance

/-- stdpp: `Z.inhabited`. -/
instance inhabited : Inhabited Int := ⟨1⟩

/-! ### Algebraic instances. -/

instance add_assoc' : Assoc (@Eq Int) Int.add where
  assoc x y z := (Int.add_assoc x y z).symm

instance add_comm' : Comm (@Eq Int) Int.add where
  comm x y := Int.add_comm x y

instance add_left_id : LeftId (@Eq Int) 0 Int.add where
  left_id := Int.zero_add _

instance add_right_id : RightId (@Eq Int) 0 Int.add where
  right_id := Int.add_zero _

instance sub_right_id : RightId (@Eq Int) 0 Int.sub where
  right_id := Int.sub_zero _

instance mul_assoc' : Assoc (@Eq Int) Int.mul where
  assoc x y z := (Int.mul_assoc x y z).symm

instance mul_comm' : Comm (@Eq Int) Int.mul where
  comm x y := Int.mul_comm x y

instance mul_left_id : LeftId (@Eq Int) 1 Int.mul where
  left_id := Int.one_mul _

instance mul_right_id : RightId (@Eq Int) 1 Int.mul where
  right_id := Int.mul_one _

instance mul_left_absorb : LeftAbsorb (@Eq Int) 0 Int.mul where
  left_absorb := Int.zero_mul _

instance mul_right_absorb : RightAbsorb (@Eq Int) 0 Int.mul where
  right_absorb := Int.mul_zero _

/-! ### Order instances. -/

instance le_po : PartialOrder (α := Int) (· ≤ ·) where
  refl := Int.le_refl _
  trans := Int.le_trans
  antisymm := Int.le_antisymm

instance le_total : Total (α := Int) (· ≤ ·) where
  total x y := Int.le_total x y

theorem mod_pos (x y : Int) : 0 < y → 0 ≤ x % y := by
  intro hy
  exact Int.emod_nonneg x (Int.ne_of_gt hy)

end Z

/-! ## Conversions between `Nat` and `Int` (stdpp's `Nat2Z` / `Z2Nat`) -/

namespace Nat2Z

theorem inj_add (m n : Nat) : Int.ofNat (m + n) = (m : Int) + (n : Int) := by
  simp

theorem inj_mul (m n : Nat) : Int.ofNat (m * n) = (m : Int) * (n : Int) := by
  simp

theorem inj_sub (m n : Nat) : n ≤ m → Int.ofNat (m - n) = (m : Int) - (n : Int) := by
  intro h
  exact Int.ofNat_sub h

theorem inj_succ (m : Nat) : Int.ofNat (m + 1) = (m : Int) + 1 := by
  simp

theorem inj_le (m n : Nat) : m ≤ n ↔ (m : Int) ≤ (n : Int) := by
  exact_mod_cast Iff.rfl

theorem inj_lt (m n : Nat) : m < n ↔ (m : Int) < (n : Int) := by
  exact_mod_cast Iff.rfl

theorem inj (m n : Nat) : (m : Int) = (n : Int) → m = n := by
  intro h; exact_mod_cast h

instance inj' : Inj (@Eq Nat) (@Eq Int) (Int.ofNat) where
  inj h := Nat2Z.inj _ _ h

end Nat2Z

namespace Z2Nat

theorem neq_0_pos (x : Int) : x.toNat ≠ 0 → 0 < x := by
  intro h
  cases x with
  | ofNat n =>
    cases n with
    | zero => simp [Int.toNat] at h
    | succ k => omega
  | negSucc n => simp [Int.toNat] at h

theorem neq_0_nonneg (x : Int) : x.toNat ≠ 0 → 0 ≤ x := by
  intro h
  exact Int.le_of_lt (neq_0_pos x h)

theorem nonpos (x : Int) : x ≤ 0 → x.toNat = 0 := by
  intro h
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => omega
  | negSucc n => rfl

end Z2Nat

/-! ## `bool_to_Z` -/

/-- stdpp's `bool_to_Z`. -/
def bool_to_Z (b : Bool) : Int := if b then 1 else 0

theorem bool_to_Z_bound (b : Bool) : 0 ≤ bool_to_Z b ∧ bool_to_Z b < 2 := by
  cases b <;> simp [bool_to_Z]

theorem bool_to_Z_eq_0 (b : Bool) : bool_to_Z b = 0 ↔ b = false := by
  cases b <;> simp [bool_to_Z]

theorem bool_to_Z_neq_0 (b : Bool) : bool_to_Z b ≠ 0 ↔ b = true := by
  cases b <;> simp [bool_to_Z]

/-! ## Helpers for working with rotations and wraparound

These come from the bottom of `stdpp/numbers.v`. -/

/-- stdpp's `rotate_nat_add`. -/
def rotate_nat_add (base offset len : Nat) : Nat :=
  ((base : Int) + (offset : Int)).emod (len : Int) |>.toNat

/-- stdpp's `rotate_nat_sub`. -/
def rotate_nat_sub (base offset len : Nat) : Nat :=
  ((len : Int) + (offset : Int) - (base : Int)).emod (len : Int) |>.toNat

theorem rotate_nat_add_lt (base offset len : Nat) :
    0 < len → rotate_nat_add base offset len < len := by
  intro hlen
  unfold rotate_nat_add
  have hpos : (0 : Int) < (len : Int) := by exact_mod_cast hlen
  have hb : 0 ≤ ((base : Int) + (offset : Int)).emod (len : Int) :=
    Int.emod_nonneg _ (Int.ne_of_gt hpos)
  have hub := Int.emod_lt_of_pos ((base : Int) + (offset : Int)) hpos
  -- Convert the bound to `Nat` via `Int.toNat`.
  have : (((base : Int) + (offset : Int)).emod (len : Int)).toNat < (len : Int).toNat := by
    rw [Int.toNat_lt_toNat]
    · exact hub
    · exact hpos
  simpa using this

theorem rotate_nat_sub_lt (base offset len : Nat) :
    0 < len → rotate_nat_sub base offset len < len := by
  intro hlen
  unfold rotate_nat_sub
  have hpos : (0 : Int) < (len : Int) := by exact_mod_cast hlen
  have hub := Int.emod_lt_of_pos
    ((len : Int) + (offset : Int) - (base : Int)) hpos
  have : (((len : Int) + (offset : Int) - (base : Int)).emod (len : Int)).toNat < (len : Int).toNat := by
    rw [Int.toNat_lt_toNat]
    · exact hub
    · exact hpos
  simpa using this

end Iris.Std
