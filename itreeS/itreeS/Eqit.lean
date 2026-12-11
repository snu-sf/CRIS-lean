module

public import itreeS.ITreeDefinition
public import Paco.gpaco2
public import Paco.pacotac

@[expose] public section

set_option linter.style.nameCheck false
set_option linter.unusedVariables false

/-!
Strong bisimulation interface.
-/

universe e ev r₁ r₂

namespace itreeS

inductive eqitF {E : iEvent.{e, ev}} {R₁ : Type r₁} {R₂ : Type r₂}
    (RR : R₁ → R₂ → Prop) (sim : itree E R₁ → itree E R₂ → Prop) :
    itree' E R₁ → itree' E R₂ → Prop where
  | EqRet (x₁ : R₁) (x₂ : R₂) (REL : RR x₁ x₂) :
      eqitF RR sim (itreeF.RetF x₁) (itreeF.RetF x₂)
  | EqTau (t₁ : itree E R₁) (t₂ : itree E R₂) (REL : sim t₁ t₂) :
      eqitF RR sim (itreeF.TauF t₁) (itreeF.TauF t₂)
  | EqVis {X : Type e} (ev : E X) (k₁ : X → itree E R₁) (k₂ : X → itree E R₂)
      (REL : ∀ x, sim (k₁ x) (k₂ x)) :
      eqitF RR sim (itreeF.VisF ev k₁) (itreeF.VisF ev k₂)

def eqit_ {E : iEvent.{e, ev}} {R₁ : Type r₁} {R₂ : Type r₂}
    (RR : R₁ → R₂ → Prop) (sim : itree E R₁ → itree E R₂ → Prop)
    (t₁ : itree E R₁) (t₂ : itree E R₂) : Prop :=
  eqitF RR sim (observe t₁) (observe t₂)

theorem eqitF_mono {E : iEvent.{e, ev}} {R₁ : Type r₁} {R₂ : Type r₂}
    {RR : R₁ → R₂ → Prop} {x₀ : itree' E R₁} {x₁ : itree' E R₂}
    {sim sim' : itree E R₁ → itree E R₂ → Prop}
    (h : eqitF RR sim x₀ x₁)
    (le : ∀ t₁ t₂, sim t₁ t₂ → sim' t₁ t₂) : eqitF RR sim' x₀ x₁ := by
  cases h with
  | EqRet x₁ x₂ rel => exact eqitF.EqRet x₁ x₂ rel
  | EqTau t₁ t₂ rel => exact eqitF.EqTau t₁ t₂ (le _ _ rel)
  | EqVis ev k₁ k₂ rel => exact eqitF.EqVis ev k₁ k₂ (fun x => le _ _ (rel x))

@[paco]
theorem eqit__mono {E : iEvent.{e, ev}} {R₁ : Type r₁} {R₂ : Type r₂}
    (RR : R₁ → R₂ → Prop) : Paco.Monotone2 (eqit_ (E := E) RR) := by
  intro t₁ t₂ sim sim' h le
  exact eqitF_mono h le

def eqit {E : iEvent.{e, ev}} {R₁ : Type r₁} {R₂ : Type r₂}
    (RR : R₁ → R₂ → Prop) : itree E R₁ → itree E R₂ → Prop :=
  Paco.paco2 (eqit_ (E := E) RR) Paco.Bot2

infix:70 " ≅ " => eqit Eq

theorem id_wcompat {E : iEvent.{e, ev}} {R₁ : Type r₁} {R₂ : Type r₂}
    (RR : R₁ → R₂ → Prop) : Paco.wcompatible2 (eqit_ (E := E) RR) id := by
  constructor
  · intro t₁ t₂ rel rel' h le
    exact le _ _ h
  · intro rel t₁ t₂ h
    exact eqitF_mono h (fun x y hrel =>
      Paco.gpaco2_base (eqit_ (E := E) RR) id rel rel x y hrel)

end itreeS
