module

/-!
Proof irrelevance compatibility for stdpp.
-/

@[expose] public section

namespace Iris.Std

/-- stdpp-style proof irrelevance marker.  For propositions this is Lean's
built-in proof irrelevance. -/
class ProofIrrel (α : Sort u) : Prop where
  proof_irrel : ∀ x y : α, x = y

export ProofIrrel (proof_irrel)

instance (P : Prop) : ProofIrrel P where
  proof_irrel := _root_.proof_irrel

instance True_pi : ProofIrrel True := inferInstance

instance False_pi : ProofIrrel False := inferInstance

instance unit_pi : ProofIrrel Unit where
  proof_irrel
    | (), () => rfl

instance and_pi (A B : Prop) [ProofIrrel A] [ProofIrrel B] : ProofIrrel (A ∧ B) :=
  inferInstance

instance prod_pi (A B : Type u) [ProofIrrel A] [ProofIrrel B] : ProofIrrel (A × B) where
  proof_irrel x y := by
    cases x with
    | mk x₁ x₂ =>
        cases y with
        | mk y₁ y₂ =>
            rw [proof_irrel x₁ y₁, proof_irrel x₂ y₂]

instance eq_pi {A : Sort u} (x y : A) : ProofIrrel (x = y) :=
  inferInstance

abbrev Is_true (b : Bool) : Prop := b = true

instance Is_true_pi (b : Bool) : ProofIrrel (Is_true b) :=
  inferInstance

theorem sig_eq_pi {A : Type u} {P : A → Prop} [∀ x, ProofIrrel (P x)]
    (x y : Subtype P) : x = y ↔ x.1 = y.1 := by
  constructor
  · intro h
    cases h
    rfl
  · exact Subtype.ext

theorem exists_proj1_pi {A : Type u} {P : A → Prop} [∀ x, ProofIrrel (P x)]
    (x : Subtype P) (p : P x.1) : (⟨x.1, p⟩ : Subtype P) = x :=
  (sig_eq_pi _ _).mpr rfl

end Iris.Std
