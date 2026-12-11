module

public import CRIS.IrisCompat.Std.ProofIrrel

/-!
stdpp-style decidability aliases.
-/

@[expose] public section

namespace Iris.Std

/-- stdpp's `Decision P` is Lean's `Decidable P`. -/
abbrev Decision (P : Prop) := Decidable P

/-- Decidable binary relations. -/
class RelDecision {α β : Sort u} (R : α → β → Prop) where
  decide_rel : ∀ x y, Decidable (R x y)

instance {α β : Sort u} {R : α → β → Prop} [RelDecision R] (x : α) (y : β) :
    Decidable (R x y) :=
  RelDecision.decide_rel x y

/-- stdpp's `EqDecision`. -/
abbrev EqDecision (α : Type u) := DecidableEq α

instance (α : Type u) [DecidableEq α] : RelDecision (@Eq α) where
  decide_rel := inferInstance

theorem dec_stable {P : Prop} [Decidable P] : ¬¬P → P := by
  by_cases h : P
  · exact fun _ => h
  · exact fun hnn => False.elim (hnn h)

theorem decide_True {α : Sort u} (P : Prop) [Decidable P] (x y : α) :
    P → (if decide P then x else y) = x := by
  intro hP
  simp [hP]

theorem decide_False {α : Sort u} (P : Prop) [Decidable P] (x y : α) :
    ¬P → (if decide P then x else y) = y := by
  intro hP
  simp [hP]

theorem decide_ext {α : Sort u} (P Q : Prop) [Decidable P] [Decidable Q] (x y : α) :
    (P ↔ Q) → (if decide P then x else y) = (if decide Q then x else y) := by
  intro hPQ
  by_cases hP : P
  · have hQ : Q := hPQ.mp hP
    simp [hP, hQ]
  · have hQ : ¬Q := fun hQ => hP (hPQ.mpr hQ)
    simp [hP, hQ]

theorem decide_eq_true (P : Prop) [Decidable P] : decide P = true ↔ P := by
  by_cases h : P <;> simp [h]

theorem decide_eq_false (P : Prop) [Decidable P] : decide P = false ↔ ¬P := by
  by_cases h : P <;> simp [h]

/-- Convert a decidable proposition to a Boolean, as in stdpp. -/
def bool_decide (P : Prop) [Decidable P] : Bool :=
  decide P

def implb (p q : Bool) : Bool :=
  !p || q

def eqb (p q : Bool) : Bool :=
  p == q

theorem bool_decide_decide (P : Prop) [Decidable P] :
    bool_decide P = if decide P then true else false := by
  by_cases hP : P <;> simp [bool_decide, hP]

theorem decide_bool_decide (P : Prop) [Decidable P] {α : Sort u} (x₁ x₂ : α) :
    (if decide P then x₁ else x₂) = (if bool_decide P then x₁ else x₂) :=
  rfl

theorem bool_decide_spec (P : Prop) [Decidable P] : bool_decide P = true ↔ P :=
  decide_eq_true P

theorem bool_decide_unpack (P : Prop) [Decidable P] : bool_decide P = true → P :=
  (bool_decide_spec P).mp

theorem bool_decide_pack (P : Prop) [Decidable P] : P → bool_decide P = true :=
  (bool_decide_spec P).mpr

theorem bool_decide_eq_true (P : Prop) [Decidable P] : bool_decide P = true ↔ P :=
  bool_decide_spec P

theorem bool_decide_eq_false (P : Prop) [Decidable P] :
    bool_decide P = false ↔ ¬P :=
  decide_eq_false P

theorem bool_decide_ext (P Q : Prop) [Decidable P] [Decidable Q] :
    (P ↔ Q) → bool_decide P = bool_decide Q := by
  intro hPQ
  by_cases hP : P
  · have hQ : Q := hPQ.mp hP
    simp [bool_decide, hP, hQ]
  · have hQ : ¬Q := fun hQ => hP (hPQ.mpr hQ)
    simp [bool_decide, hP, hQ]

theorem bool_decide_eq_true_1 (P : Prop) [Decidable P] : bool_decide P = true → P :=
  bool_decide_unpack P

theorem bool_decide_eq_true_2 (P : Prop) [Decidable P] : P → bool_decide P = true :=
  bool_decide_pack P

theorem bool_decide_eq_false_1 (P : Prop) [Decidable P] :
    bool_decide P = false → ¬P :=
  (bool_decide_eq_false P).mp

theorem bool_decide_eq_false_2 (P : Prop) [Decidable P] :
    ¬P → bool_decide P = false :=
  (bool_decide_eq_false P).mpr

theorem bool_decide_True : bool_decide True = true :=
  rfl

theorem bool_decide_False : bool_decide False = false :=
  rfl

theorem bool_decide_not (P : Prop) [Decidable P] :
    bool_decide (¬P) = !(bool_decide P) := by
  by_cases hP : P <;> simp [bool_decide, hP]

theorem bool_decide_or (P Q : Prop) [Decidable P] [Decidable Q] :
    bool_decide (P ∨ Q) = (bool_decide P || bool_decide Q) := by
  by_cases hP : P <;> by_cases hQ : Q
  · rw [bool_decide_pack (P ∨ Q) (Or.inl hP), bool_decide_pack P hP,
      bool_decide_pack Q hQ]
    rfl
  · rw [bool_decide_pack (P ∨ Q) (Or.inl hP), bool_decide_pack P hP,
      bool_decide_eq_false_2 Q hQ]
    rfl
  · rw [bool_decide_pack (P ∨ Q) (Or.inr hQ), bool_decide_eq_false_2 P hP,
      bool_decide_pack Q hQ]
    rfl
  · have hPQ : ¬(P ∨ Q) := by
      rintro (hP' | hQ') <;> contradiction
    rw [bool_decide_eq_false_2 (P ∨ Q) hPQ, bool_decide_eq_false_2 P hP, bool_decide_eq_false_2 Q hQ]
    rfl

theorem bool_decide_and (P Q : Prop) [Decidable P] [Decidable Q] :
    bool_decide (P ∧ Q) = (bool_decide P && bool_decide Q) := by
  by_cases hP : P <;> by_cases hQ : Q
  · rw [bool_decide_pack (P ∧ Q) ⟨hP, hQ⟩, bool_decide_pack P hP,
      bool_decide_pack Q hQ]
    rfl
  · have hPQ : ¬(P ∧ Q) := fun h => hQ h.2
    rw [bool_decide_eq_false_2 (P ∧ Q) hPQ, bool_decide_pack P hP, bool_decide_eq_false_2 Q hQ]
    rfl
  · have hPQ : ¬(P ∧ Q) := fun h => hP h.1
    rw [bool_decide_eq_false_2 (P ∧ Q) hPQ, bool_decide_eq_false_2 P hP, bool_decide_pack Q hQ]
    rfl
  · have hPQ : ¬(P ∧ Q) := fun h => hP h.1
    rw [bool_decide_eq_false_2 (P ∧ Q) hPQ, bool_decide_eq_false_2 P hP, bool_decide_eq_false_2 Q hQ]
    rfl

theorem bool_decide_impl (P Q : Prop) [Decidable P] [Decidable Q] :
    bool_decide (P → Q) = (implb (bool_decide P) (bool_decide Q)) := by
  by_cases hP : P <;> by_cases hQ : Q
  · have hImp : P → Q := fun _ => hQ
    rw [bool_decide_pack (P → Q) hImp, bool_decide_pack P hP, bool_decide_pack Q hQ]
    rfl
  · have hImp : ¬(P → Q) := fun hpq => hQ (hpq hP)
    rw [bool_decide_eq_false_2 (P → Q) hImp, bool_decide_pack P hP, bool_decide_eq_false_2 Q hQ]
    rfl
  · have hImp : P → Q := fun hP' => False.elim (hP hP')
    rw [bool_decide_pack (P → Q) hImp, bool_decide_eq_false_2 P hP, bool_decide_pack Q hQ]
    rfl
  · have hImp : P → Q := fun hP' => False.elim (hP hP')
    rw [bool_decide_pack (P → Q) hImp, bool_decide_eq_false_2 P hP, bool_decide_eq_false_2 Q hQ]
    rfl

theorem bool_decide_iff (P Q : Prop) [Decidable P] [Decidable Q] :
    bool_decide (P ↔ Q) = (eqb (bool_decide P) (bool_decide Q)) := by
  by_cases hP : P <;> by_cases hQ : Q
  · have hIff : P ↔ Q := ⟨fun _ => hQ, fun _ => hP⟩
    rw [bool_decide_pack (P ↔ Q) hIff, bool_decide_pack P hP, bool_decide_pack Q hQ]
    rfl
  · have hIff : ¬(P ↔ Q) := fun hpq => hQ (hpq.mp hP)
    rw [bool_decide_eq_false_2 (P ↔ Q) hIff, bool_decide_pack P hP, bool_decide_eq_false_2 Q hQ]
    rfl
  · have hIff : ¬(P ↔ Q) := fun hpq => hP (hpq.mpr hQ)
    rw [bool_decide_eq_false_2 (P ↔ Q) hIff, bool_decide_eq_false_2 P hP, bool_decide_pack Q hQ]
    rfl
  · have hIff : P ↔ Q := ⟨fun hP' => False.elim (hP hP'), fun hQ' => False.elim (hQ hQ')⟩
    rw [bool_decide_pack (P ↔ Q) hIff, bool_decide_eq_false_2 P hP, bool_decide_eq_false_2 Q hQ]
    rfl

theorem bool_decide_true (P : Prop) [Decidable P] : P → bool_decide P = true :=
  bool_decide_eq_true_2 P

theorem bool_decide_false (P : Prop) [Decidable P] : ¬P → bool_decide P = false :=
  bool_decide_eq_false_2 P

/-! ## Additional `Decision` instances ported from `stdpp/decidable.v` -/

/-- stdpp `True_dec`. -/
instance True_dec : Decision True := isTrue trivial

/-- stdpp `False_dec`. -/
instance False_dec : Decision False := isFalse id

/-- stdpp `Is_true_dec`: decidability of `Is_true b` (i.e. `b = true`). -/
def Is_true_dec_proof (b : Bool) : Decidable (b = true) := inferInstance

/-- stdpp `not_dec`. -/
def not_dec_proof (P : Prop) [Decidable P] : Decidable (¬P) := inferInstance

/-- stdpp `and_dec`. -/
def and_dec_proof (P Q : Prop) [Decidable P] [Decidable Q] : Decidable (P ∧ Q) := inferInstance

/-- stdpp `or_dec`. -/
def or_dec_proof (P Q : Prop) [Decidable P] [Decidable Q] : Decidable (P ∨ Q) := inferInstance

/-- stdpp `impl_dec`. -/
def impl_dec_proof (P Q : Prop) [Decidable P] [Decidable Q] : Decidable (P → Q) := inferInstance

/-- stdpp `iff_dec`. -/
def iff_dec_proof (P Q : Prop) [Decidable P] [Decidable Q] : Decidable (P ↔ Q) := inferInstance

/-- stdpp `bool_eq_dec`. -/
def bool_eq_dec_proof : DecidableEq Bool := inferInstance

/-- stdpp `unit_eq_dec`. -/
def unit_eq_dec_proof : DecidableEq Unit := inferInstance

/-- stdpp `Empty_set_eq_dec`. -/
def Empty_set_eq_dec_proof : DecidableEq Empty := inferInstance

/-- stdpp `nat_eq_dec`. -/
def nat_eq_dec_proof : DecidableEq Nat := inferInstance

/-- stdpp `prod_eq_dec`. -/
def prod_eq_dec_proof {α β : Type u} [DecidableEq α] [DecidableEq β] :
    DecidableEq (α × β) := inferInstance

/-- stdpp `sum_eq_dec`. -/
def sum_eq_dec_proof {α β : Type u} [DecidableEq α] [DecidableEq β] :
    DecidableEq (α ⊕ β) := inferInstance

/-- stdpp `option_eq_dec`. -/
def option_eq_dec_proof {α : Type u} [DecidableEq α] : DecidableEq (Option α) := inferInstance

/-- stdpp `list_eq_dec`. -/
def list_eq_dec_proof {α : Type u} [DecidableEq α] : DecidableEq (List α) := inferInstance

/-- stdpp's [decide_True_pi]: when P is proof-irrelevant, [decide P] is uniquely [left HP]. -/
theorem decide_True_pi {P : Prop} [Decidable P] [Subsingleton P] (hP : P) :
    decide P = true := (decide_eq_true P).mpr hP

/-- stdpp's [decide_False_pi]: similar. -/
theorem decide_False_pi {P : Prop} [Decidable P] (hP : ¬ P) :
    decide P = false := (decide_eq_false P).mpr hP

/-- The `cast_if` combinator: lifts a `Decidable` to a different proposition. -/
def cast_if {P Q : Prop} (h : Decidable P) (hPQ : P ↔ Q) : Decidable Q :=
  match h with
  | isTrue hp => isTrue (hPQ.mp hp)
  | isFalse hnp => isFalse (fun hq => hnp (hPQ.mpr hq))

/-- For convenience: stdpp's `solve_decision` is just `infer_instance` here. -/
abbrev solve_decision : True := True.intro

end Iris.Std
