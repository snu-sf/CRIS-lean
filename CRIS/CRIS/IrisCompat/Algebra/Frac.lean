/-
Copyright (c) 2025 Markus de Medeiros. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus de Medeiros, Shreyas Srinivas, Mario Carneiro
-/
module

public import CRIS.IrisCompat.Algebra.CMRA

/-!
# The Frac CMRA (setoid-free)

This CMRA captures the notion of fractional ownership of another resource.
Traditionally the underlying set is assumed to be the half open interval $$(0,1]$$.
-/

@[expose] public section

namespace Iris.Discrete

class Fraction (α : Type _) extends Add α where
  /-- Validity predicate on fractions. Generalizes the notion of `(· ≤ 1)` from rational
  fractions. -/
  Proper : α → Prop
  add_comm : ∀ a b : α, a + b = b + a
  add_assoc : ∀ a b c : α, a + (b + c) = (a + b) + c
  add_left_cancel : ∀ {a b c : α}, a + b = a + c → b = c
  /-- There does not exist a zero fraction. -/
  add_ne : ∀ {a b : α}, a ≠ b + a
  proper_add_mono_left : ∀ {a b : α}, Proper (a + b) → Proper a

class IsSplitFraction (α : Type _) [Fraction α] where
  split : α → α × α
  split_add {a : α} : (split a).1 + (split a).2 = a

namespace Fraction

/-- A fraction does not represent the entire resource.
Generalizes the notion of `(· < 1)` from rational fractions. -/
def Fractional [Fraction α] (a : α) : Prop := ∃ b, Proper (a + b)

/-- A fraction that is the entire resource.
Generalizes the notion of `1` from rational fractions. -/
def Whole [Fraction α] (a : α) : Prop := Proper a ∧ ¬Fractional a

variable [Fraction α]

theorem Proper.fractional_or_whole {a : α} (H : Proper a) : Fractional a ∨ Whole a := by
  if h : ∃ b, Proper (a + b) then exact .inl h
  else exact .inr ⟨H, h⟩

theorem Fractional.not_whole {a : α} (H : Fractional a) : ¬Whole a :=
  H.elim fun a' Ha' Hk => Hk.2 ⟨a', Ha'⟩

theorem Whole.not_fractional {a : α} (H : Whole a) : ¬Fractional a :=
  H.elim fun _ Hk1 Hk2 => Hk1 Hk2

theorem add_right_cancel {a b c : α} (H : b + a = c + a) : b = c :=
  add_left_cancel <| add_comm c _ ▸ add_comm b _ ▸ H

theorem Fractional.proper {a : α} : Fractional a → Proper a :=
  fun H => H.elim fun _ H' => proper_add_mono_left H'

theorem Fractional.of_add_left {a a' : α} (H : Fractional (a + a')) : Fractional a := by
  let ⟨z, Hz⟩ := H
  exists a' + z
  rw [add_assoc]
  exact Hz

theorem Fractional.of_add_right {a a' : α} (H : Fractional (a + a')) : Fractional a' := by
  let ⟨z, Hz⟩ := H
  exists a + z
  rw [add_assoc, add_comm (a := a')]
  exact Hz

end Fraction

open Fraction Iris.Discrete.CMRA

/-- The Frac type, an alias for the underlying carrier `α`. -/
abbrev Frac (α : Type _) := α

instance Frac_CMRA [Fraction α] : CMRA (Frac α) := Iris.Discrete.ofLaws {
  pcore _ := none
  op := Add.add
  Valid x := Proper x
  assoc {x y z} := by show x + (y + z) = (x + y) + z; exact Fraction.add_assoc x y z
  comm {x y} := by show x + y = y + x; exact Fraction.add_comm x y
  pcore_op_left h := by cases h
  pcore_idem h := by cases h
  pcore_op_mono h _ := by cases h
  valid_op_left {x y} := proper_add_mono_left }

theorem Frac.exclusive_of_whole [Fraction α] {a : Frac α} (Hw : Whole a) : Exclusive a where
  exclusive_l _ Hk := (not_exists.mp Hw.2) _ Hk

instance [Fraction α] {a : Frac α} : CMRA.Cancelable a where
  cancelable {x y} _ (H : a • x = a • y) :=
    Fraction.add_left_cancel H

instance [Fraction α] {a : Frac α} : CMRA.IdFree a where
  id_free_r b _ H := by
    have hop : a • b = a + b := rfl
    have heq : a + b = a := hop ▸ H
    have heq' : b + a = a := (Fraction.add_comm a b) ▸ heq
    exact add_ne (a := a) (b := b) heq'.symm

/-- A type of fractions with a unique whole element. -/
class UFraction (α : Type _) extends Fraction α, One α where
  one_whole : Fraction.Whole (1 : α)

section NumericFraction

/-- Generic fractional instance for types with comparison and 1 operators. -/
class NumericFraction (α : Type _) extends One α, Add α, LE α, LT α where
  add_comm : ∀ a b : α, a + b = b + a
  add_assoc : ∀ a b c : α, a + (b + c) = (a + b) + c
  add_left_cancel : ∀ {a b c : α}, a + b = a + c → b = c
  le_def : ∀ {a b : α}, a ≤ b ↔ a = b ∨ a < b
  lt_def : ∀ {a b : α}, a < b ↔ ∃ c : α, a + c = b
  lt_irrefl : ∀ {a : α}, ¬a < a

variable {α} [NumericFraction α]

open NumericFraction

theorem le_rfl {a : α} : a ≤ a := le_def.2 (.inl rfl)

theorem lt_trans {a b c : α} : a < b → b < c → a < c := by
  simp only [lt_def] at *
  exact fun ⟨ac, hac⟩ ⟨bc, hbc⟩ => ⟨ac + bc, by rwa [← hac, ←add_assoc] at hbc⟩

theorem le_trans {a b c : α} : a ≤ b → b ≤ c → a ≤ c := by
  simp only [le_def] at *
  intro
  | .inl ha_eq_b, .inl hb_eq_c => exact .inl (ha_eq_b.trans hb_eq_c)
  | .inl ha_eq_b, .inr hb_lt_c => exact .inr (ha_eq_b ▸ hb_lt_c)
  | .inr ha_lt_b, .inl hb_eq_c => exact .inr (hb_eq_c ▸ ha_lt_b)
  | .inr ha_lt_b, .inr hb_lt_c => exact .inr (lt_trans ha_lt_b hb_lt_c)

theorem add_le_mono {a b c : α} : a + b ≤ c → a ≤ c := by
  simp only [le_def, lt_def]
  rintro (rfl | ⟨d, hltd⟩)
  · exact .inr ⟨b, rfl⟩
  · exact .inr ⟨b + d, (add_assoc ..).trans hltd⟩

theorem lt_le {a b : α} : a < b → a ≤ b := by simp +contextual [le_def]

theorem add_ne_self {a b : α} : a + b ≠ a := mt (lt_def.2 ⟨b, ·⟩) lt_irrefl

theorem not_add_lt_self {a b : α} : ¬a + b < a := fun H => by
  have ⟨c1, H⟩ := lt_def.1 H
  exact add_ne_self ((add_assoc ..).trans H)

theorem not_add_le_self {a b : α} : ¬ a + b ≤ a := fun H => by
  obtain H | H := le_def.mp H
  · exact add_ne_self H
  · exact not_add_lt_self H

instance : UFraction α where
  Proper x := x ≤ 1
  add_comm := add_comm
  add_assoc := add_assoc
  add_left_cancel := add_left_cancel
  add_ne H := add_ne_self ((add_comm ..).trans H.symm)
  proper_add_mono_left := add_le_mono
  one_whole := by
    simp [Fraction.Whole, Fraction.Fractional]
    exact ⟨le_rfl, fun _ => not_add_le_self⟩

theorem Frac.inc_iff_lt {p q : Frac α} : p ≼ q ↔ p < q := by
  constructor
  · intro ⟨r, Hr⟩; exact lt_def.mpr ⟨r, Hr.symm⟩
  · intro H
    let ⟨r, Hr⟩ := lt_def.mp H
    exact ⟨r, Hr.symm⟩

theorem Frac.le_of_inc {p q : Frac α} (H : p ≼ q) : p ≤ q :=
  lt_le (inc_iff_lt.mp H)

end NumericFraction

/-- Positive naturals, the simplest `UFraction` instance. -/
def PNat := { n : Nat // 0 < n }

namespace PNat

instance : One PNat := ⟨⟨1, Nat.one_pos⟩⟩
instance : Add PNat := ⟨fun a b => ⟨a.1 + b.1, Nat.add_pos_left a.2 b.1⟩⟩
instance : LE PNat := ⟨fun a b => a.1 ≤ b.1⟩
instance : LT PNat := ⟨fun a b => a.1 < b.1⟩

instance : NumericFraction PNat where
  add_comm _ _ := Subtype.ext (Nat.add_comm ..)
  add_assoc _ _ _ := Subtype.ext (Nat.add_assoc ..).symm
  add_left_cancel h := Subtype.ext (Nat.add_left_cancel (Subtype.ext_iff.mp h))
  le_def.mp h := Nat.eq_or_lt_of_le h |>.elim (.inl ∘ Subtype.ext) .inr
  le_def.mpr h := h.elim (· ▸ Nat.le_refl _) Nat.le_of_lt
  lt_def.mp h := ⟨⟨_, Nat.sub_pos_of_lt h⟩, Subtype.ext (Nat.add_sub_cancel' (Nat.le_of_lt h))⟩
  lt_def.mpr := fun ⟨c, h⟩ => h ▸ Nat.lt_add_of_pos_right c.2
  lt_irrefl := Nat.lt_irrefl _

end PNat

end Iris.Discrete
