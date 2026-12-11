/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Standard logical axioms (CRIS port)

Lean port of `theories/lib/StdAxioms.v`.  Lean's classical layer already
provides these axioms (or proves them), so this file just re-exports them
under the names used in the Coq development. -/

namespace CRIS

/-- Function extensionality (dependent). -/
@[rocq_alias func_ext_dep]
theorem func_ext_dep {A : Type _} {B : A → Type _} (f g : (x : A) → B x)
    (h : ∀ x, f x = g x) : f = g :=
  funext h

/-- Function extensionality. -/
@[rocq_alias func_ext]
theorem func_ext {A B : Type _} (f g : A → B) (h : ∀ x, f x = g x) : f = g :=
  funext h

/-- Dependent functional choice. -/
@[rocq_alias dependent_functional_choice]
theorem dependent_functional_choice {A : Type _} (B : A → Type _)
    (R : (x : A) → B x → Prop) (h : ∀ x : A, ∃ y : B x, R x y) :
    ∃ f : (x : A) → B x, ∀ x : A, R x (f x) :=
  Classical.axiomOfChoice h

/-- Proof irrelevance for `Prop`. -/
@[rocq_alias proof_irr]
theorem proof_irr {A : Prop} (p q : A) : p = q :=
  proof_irrel p q

/-- Excluded middle. -/
@[rocq_alias classic]
theorem classic (P : Prop) : P ∨ ¬ P :=
  Classical.em P

/-- Propositional extensionality. -/
@[rocq_alias cris.prop_ext]
theorem prop_ext (P Q : Prop) (h : P ↔ Q) : P = Q :=
  propext h

end CRIS
