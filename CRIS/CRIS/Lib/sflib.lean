/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Std.ProofIrrel
public meta import Iris.Std.RocqPorting

/-! # `sflib`

Lean port of the non-tactic declarations in `theories/lib/sflib.v`.
Rocq's Ltac support is intentionally maintained separately, but its ordinary
definitions and lemmas remain part of CRIS's public interface.
-/

@[expose] public section

namespace CRIS

@[rocq_alias eq_ind_1]
opaque eq_ind_1 {A1 : Type _} (x y : A1) (P : A1 → Type _)
    (PF : P x) (EQ1 : x = y) : P y := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_2]
opaque eq_ind_2 {A1 : Type _} {A2 : Type _} (x y : A1) (a2 : A2)
    (P : A1 → A2 → Type _) (PF : P x a2) (EQ1 : x = y) : P y a2 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_3]
opaque eq_ind_3 {A1 : Type _} {A2 : Type _} {A3 : Type _}
    (x y : A1) (a2 : A2) (a3 : A3) (P : A1 → A2 → A3 → Type _)
    (PF : P x a2 a3) (EQ1 : x = y) : P y a2 a3 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_4]
opaque eq_ind_4 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    (x y : A1) (a2 : A2) (a3 : A3) (a4 : A4)
    (P : A1 → A2 → A3 → A4 → Type _)
    (PF : P x a2 a3 a4) (EQ1 : x = y) : P y a2 a3 a4 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_5]
opaque eq_ind_5 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    {A5 : Type _} (x y : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5)
    (P : A1 → A2 → A3 → A4 → A5 → Type _)
    (PF : P x a2 a3 a4 a5) (EQ1 : x = y) : P y a2 a3 a4 a5 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_6]
opaque eq_ind_6 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    {A5 : Type _} {A6 : Type _} (x y : A1) (a2 : A2) (a3 : A3) (a4 : A4)
    (a5 : A5) (a6 : A6) (P : A1 → A2 → A3 → A4 → A5 → A6 → Type _)
    (PF : P x a2 a3 a4 a5 a6) (EQ1 : x = y) : P y a2 a3 a4 a5 a6 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_7]
opaque eq_ind_7 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    {A5 : Type _} {A6 : Type _} {A7 : Type _} (x y : A1) (a2 : A2) (a3 : A3)
    (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7)
    (P : A1 → A2 → A3 → A4 → A5 → A6 → A7 → Type _)
    (PF : P x a2 a3 a4 a5 a6 a7) (EQ1 : x = y) : P y a2 a3 a4 a5 a6 a7 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_8]
opaque eq_ind_8 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    {A5 : Type _} {A6 : Type _} {A7 : Type _} {A8 : Type _}
    (x y : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7) (a8 : A8)
    (P : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → Type _)
    (PF : P x a2 a3 a4 a5 a6 a7 a8) (EQ1 : x = y) : P y a2 a3 a4 a5 a6 a7 a8 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_9]
opaque eq_ind_9 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    {A5 : Type _} {A6 : Type _} {A7 : Type _} {A8 : Type _} {A9 : Type _}
    (x y : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7)
    (a8 : A8) (a9 : A9)
    (P : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → Type _)
    (PF : P x a2 a3 a4 a5 a6 a7 a8 a9) (EQ1 : x = y) :
    P y a2 a3 a4 a5 a6 a7 a8 a9 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_10]
opaque eq_ind_10 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    {A5 : Type _} {A6 : Type _} {A7 : Type _} {A8 : Type _} {A9 : Type _}
    {A10 : Type _} (x y : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5)
    (a6 : A6) (a7 : A7) (a8 : A8) (a9 : A9) (a10 : A10)
    (P : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → Type _)
    (PF : P x a2 a3 a4 a5 a6 a7 a8 a9 a10) (EQ1 : x = y) :
    P y a2 a3 a4 a5 a6 a7 a8 a9 a10 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_11]
opaque eq_ind_11 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    {A5 : Type _} {A6 : Type _} {A7 : Type _} {A8 : Type _} {A9 : Type _}
    {A10 : Type _} {A11 : Type _} (x y : A1) (a2 : A2) (a3 : A3) (a4 : A4)
    (a5 : A5) (a6 : A6) (a7 : A7) (a8 : A8) (a9 : A9) (a10 : A10) (a11 : A11)
    (P : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → Type _)
    (PF : P x a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) (EQ1 : x = y) :
    P y a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_12]
opaque eq_ind_12 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    {A5 : Type _} {A6 : Type _} {A7 : Type _} {A8 : Type _} {A9 : Type _}
    {A10 : Type _} {A11 : Type _} {A12 : Type _} (x y : A1) (a2 : A2) (a3 : A3)
    (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7) (a8 : A8) (a9 : A9) (a10 : A10)
    (a11 : A11) (a12 : A12)
    (P : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → Type _)
    (PF : P x a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) (EQ1 : x = y) :
    P y a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_13]
opaque eq_ind_13 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    {A5 : Type _} {A6 : Type _} {A7 : Type _} {A8 : Type _} {A9 : Type _}
    {A10 : Type _} {A11 : Type _} {A12 : Type _} {A13 : Type _}
    (x y : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7)
    (a8 : A8) (a9 : A9) (a10 : A10) (a11 : A11) (a12 : A12) (a13 : A13)
    (P : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → Type _)
    (PF : P x a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) (EQ1 : x = y) :
    P y a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_14]
opaque eq_ind_14 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    {A5 : Type _} {A6 : Type _} {A7 : Type _} {A8 : Type _} {A9 : Type _}
    {A10 : Type _} {A11 : Type _} {A12 : Type _} {A13 : Type _} {A14 : Type _}
    (x y : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7)
    (a8 : A8) (a9 : A9) (a10 : A10) (a11 : A11) (a12 : A12) (a13 : A13) (a14 : A14)
    (P : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → Type _)
    (PF : P x a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) (EQ1 : x = y) :
    P y a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_15]
opaque eq_ind_15 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    {A5 : Type _} {A6 : Type _} {A7 : Type _} {A8 : Type _} {A9 : Type _}
    {A10 : Type _} {A11 : Type _} {A12 : Type _} {A13 : Type _} {A14 : Type _}
    {A15 : Type _} (x y : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5)
    (a6 : A6) (a7 : A7) (a8 : A8) (a9 : A9) (a10 : A10) (a11 : A11)
    (a12 : A12) (a13 : A13) (a14 : A14) (a15 : A15)
    (P : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → A15 → Type _)
    (PF : P x a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) (EQ1 : x = y) :
    P y a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_16]
opaque eq_ind_16 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    {A5 : Type _} {A6 : Type _} {A7 : Type _} {A8 : Type _} {A9 : Type _}
    {A10 : Type _} {A11 : Type _} {A12 : Type _} {A13 : Type _} {A14 : Type _}
    {A15 : Type _} {A16 : Type _} (x y : A1) (a2 : A2) (a3 : A3) (a4 : A4)
    (a5 : A5) (a6 : A6) (a7 : A7) (a8 : A8) (a9 : A9) (a10 : A10)
    (a11 : A11) (a12 : A12) (a13 : A13) (a14 : A14) (a15 : A15) (a16 : A16)
    (P : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → A15 → A16 → Type _)
    (PF : P x a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) (EQ1 : x = y) :
    P y a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_17]
opaque eq_ind_17 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    {A5 : Type _} {A6 : Type _} {A7 : Type _} {A8 : Type _} {A9 : Type _}
    {A10 : Type _} {A11 : Type _} {A12 : Type _} {A13 : Type _} {A14 : Type _}
    {A15 : Type _} {A16 : Type _} {A17 : Type _} (x y : A1) (a2 : A2) (a3 : A3)
    (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7) (a8 : A8) (a9 : A9) (a10 : A10)
    (a11 : A11) (a12 : A12) (a13 : A13) (a14 : A14) (a15 : A15) (a16 : A16) (a17 : A17)
    (P : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → A15 → A16 → A17 → Type _)
    (PF : P x a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17)
    (EQ1 : x = y) : P y a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_18]
opaque eq_ind_18 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    {A5 : Type _} {A6 : Type _} {A7 : Type _} {A8 : Type _} {A9 : Type _}
    {A10 : Type _} {A11 : Type _} {A12 : Type _} {A13 : Type _} {A14 : Type _}
    {A15 : Type _} {A16 : Type _} {A17 : Type _} {A18 : Type _}
    (x y : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7)
    (a8 : A8) (a9 : A9) (a10 : A10) (a11 : A11) (a12 : A12) (a13 : A13)
    (a14 : A14) (a15 : A15) (a16 : A16) (a17 : A17) (a18 : A18)
    (P : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → A15 → A16 → A17 → A18 → Type _)
    (PF : P x a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18)
    (EQ1 : x = y) :
    P y a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_19]
opaque eq_ind_19 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    {A5 : Type _} {A6 : Type _} {A7 : Type _} {A8 : Type _} {A9 : Type _}
    {A10 : Type _} {A11 : Type _} {A12 : Type _} {A13 : Type _} {A14 : Type _}
    {A15 : Type _} {A16 : Type _} {A17 : Type _} {A18 : Type _} {A19 : Type _}
    (x y : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7)
    (a8 : A8) (a9 : A9) (a10 : A10) (a11 : A11) (a12 : A12) (a13 : A13)
    (a14 : A14) (a15 : A15) (a16 : A16) (a17 : A17) (a18 : A18) (a19 : A19)
    (P : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → A15 → A16 → A17 → A18 → A19 → Type _)
    (PF : P x a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19)
    (EQ1 : x = y) :
    P y a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 := by
  cases EQ1
  exact PF

@[rocq_alias eq_ind_20]
opaque eq_ind_20 {A1 : Type _} {A2 : Type _} {A3 : Type _} {A4 : Type _}
    {A5 : Type _} {A6 : Type _} {A7 : Type _} {A8 : Type _} {A9 : Type _}
    {A10 : Type _} {A11 : Type _} {A12 : Type _} {A13 : Type _} {A14 : Type _}
    {A15 : Type _} {A16 : Type _} {A17 : Type _} {A18 : Type _} {A19 : Type _}
    {A20 : Type _} (x y : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5)
    (a6 : A6) (a7 : A7) (a8 : A8) (a9 : A9) (a10 : A10) (a11 : A11)
    (a12 : A12) (a13 : A13) (a14 : A14) (a15 : A15) (a16 : A16) (a17 : A17)
    (a18 : A18) (a19 : A19) (a20 : A20)
    (P : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → A15 → A16 → A17 → A18 → A19 → A20 → Type _)
    (PF : P x a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20)
    (EQ1 : x = y) :
    P y a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 := by
  cases EQ1
  exact PF

@[rocq_alias sflib__true_is_true]
theorem sflib__true_is_true : Iris.Std.Is_true true := by
  rfl

@[rocq_alias sflib__not_false_is_true]
theorem sflib__not_false_is_true : ¬ Iris.Std.Is_true false := by
  simp [Iris.Std.Is_true]

@[rocq_alias sflib__negb_rewrite]
theorem sflib__negb_rewrite {b : Bool} : Iris.Std.Is_true (!b) → b = false := by
  cases b <;> simp [Iris.Std.Is_true]

@[rocq_alias sflib__andb_split]
theorem sflib__andb_split {b1 b2 : Bool} :
    Iris.Std.Is_true (b1 && b2) → Iris.Std.Is_true b1 ∧ Iris.Std.Is_true b2 := by
  cases b1 <;> cases b2 <;> simp [Iris.Std.Is_true]

@[rocq_alias NW]
def NW (A : Type _) (P : Unit → A) : A := P ()

@[rocq_alias _HID_]
def _HID_ (A : Type _) (a : A) : A := a

@[rocq_alias mp]
def mp : ∀ (P : Type _) (Q : Type _), P → (P → Q) → Q :=
  fun _ _ HP HPQ => HPQ HP

@[rocq_alias mp']
opaque mp' : ∀ (P : Type _) (Q : Type _), (P → Q) → P → Q := by
  intro P Q HPQ HP
  exact HPQ HP

@[rocq_alias __guard__]
def __guard__ (A : Type _) (a : A) : A := a

@[rocq_alias __GUARD__]
def __GUARD__ (A : Type _) (a : A) : A := a

@[rocq_alias all_conj_dist]
theorem all_conj_dist : ∀ (A : Type _) (P Q : A → Prop),
    (∀ a, P a ∧ Q a) → (∀ a, P a) ∧ (∀ a, Q a) := by
  intro A P Q H
  exact ⟨fun a => (H a).1, fun a => (H a).2⟩

@[rocq_alias __mark__]
def __mark__ (A : Type _) (a : A) : A := a

@[rocq_alias beq_str]
def beq_str (s1 s2 : String) : Bool := decide (s1 = s2)

@[rocq_alias _Evar_sflib_]
def _Evar_sflib_ (A : Type _) (x : A) : A := x

@[rocq_alias eqimpl]
theorem eqimpl : ∀ P Q : Prop, P = Q → P → Q := by
  intro P Q EQ HP
  cases EQ
  exact HP

@[rocq_alias f_equal6]
theorem f_equal6 (A1 : Type _) (A2 : Type _) (A3 : Type _) (A4 : Type _)
    (A5 : Type _) (A6 : Type _) (B : Type _)
    (f : A1 → A2 → A3 → A4 → A5 → A6 → B)
    (x1 y1 : A1) (EQ1 : x1 = y1) (x2 y2 : A2) (EQ2 : x2 = y2)
    (x3 y3 : A3) (EQ3 : x3 = y3) (x4 y4 : A4) (EQ4 : x4 = y4)
    (x5 y5 : A5) (EQ5 : x5 = y5) (x6 y6 : A6) (EQ6 : x6 = y6) :
    f x1 x2 x3 x4 x5 x6 = f y1 y2 y3 y4 y5 y6 := by
  subst y1
  subst y2
  subst y3
  subst y4
  subst y5
  subst y6
  rfl

@[rocq_alias f_equal7]
theorem f_equal7 (A1 : Type _) (A2 : Type _) (A3 : Type _) (A4 : Type _)
    (A5 : Type _) (A6 : Type _) (A7 : Type _) (B : Type _)
    (f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → B)
    (x1 y1 : A1) (EQ1 : x1 = y1) (x2 y2 : A2) (EQ2 : x2 = y2)
    (x3 y3 : A3) (EQ3 : x3 = y3) (x4 y4 : A4) (EQ4 : x4 = y4)
    (x5 y5 : A5) (EQ5 : x5 = y5) (x6 y6 : A6) (EQ6 : x6 = y6)
    (x7 y7 : A7) (EQ7 : x7 = y7) :
    f x1 x2 x3 x4 x5 x6 x7 = f y1 y2 y3 y4 y5 y6 y7 := by
  subst y1
  subst y2
  subst y3
  subst y4
  subst y5
  subst y6
  subst y7
  rfl

@[rocq_alias f_equal8]
theorem f_equal8 (A1 : Type _) (A2 : Type _) (A3 : Type _) (A4 : Type _)
    (A5 : Type _) (A6 : Type _) (A7 : Type _) (A8 : Type _) (B : Type _)
    (f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → B)
    (x1 y1 : A1) (EQ1 : x1 = y1) (x2 y2 : A2) (EQ2 : x2 = y2)
    (x3 y3 : A3) (EQ3 : x3 = y3) (x4 y4 : A4) (EQ4 : x4 = y4)
    (x5 y5 : A5) (EQ5 : x5 = y5) (x6 y6 : A6) (EQ6 : x6 = y6)
    (x7 y7 : A7) (EQ7 : x7 = y7) (x8 y8 : A8) (EQ8 : x8 = y8) :
    f x1 x2 x3 x4 x5 x6 x7 x8 = f y1 y2 y3 y4 y5 y6 y7 y8 := by
  subst y1
  subst y2
  subst y3
  subst y4
  subst y5
  subst y6
  subst y7
  subst y8
  rfl

end CRIS
