module

public import itreeS.Eqit

@[expose] public section

/-!
Strong bisimulation as propositional equality.
-/

/- universe e ev r u v -/

namespace itreeS

axiom bisim_is_eq.{e, ev, r} {E : iEvent.{e, ev}} {R : Type r} {t₁ t₂ : itree E R} :
    t₁ ≅ t₂ → t₁ = t₂

theorem eq_univ_up.{u} (X Y : Type u) : X = Y → X = Y := by
  intro h
  cases h
  rfl

/- Axiom eq_univ_down@{u v|u <= v}: -/
/-   forall (X Y : Type@{u}), -/
/-     @eq Type@{v} X Y -> @eq Type@{u} X Y. -/

axiom eq_univ_down.{u, v} {X Y : Type u} :
    ULift.{max u v} X = ULift.{max u v} Y → X = Y

axiom ULift.compose.{u,v,w} {α : Type u} :
    ULift.{w} (ULift.{v} α) = ULift.{max v w} α

axiom ULift.compose_cast_down.{u,v,w} {α : Type u}
    (x : ULift.{w} (ULift.{v} α)) :
    (cast (ULift.compose.{u,v,w} (α := α)) x).down = x.down.down

axiom ULift.id.{u} {α : Type u} :
    ULift.{u} α = α

end itreeS
