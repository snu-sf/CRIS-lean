module

public import itreeS.Basics

@[expose] public section

/-!
Sums of indexed event families.
-/

universe e ev₁ ev₂ ev₃

namespace itreeS

inductive sum1 (E₁ : iEvent.{e, ev₁}) (E₂ : iEvent.{e, ev₂}) (X : Type e) :
    Type (max ev₁ ev₂) where
  | inl1 : E₁ X → sum1 E₁ E₂ X
  | inr1 : E₂ X → sum1 E₁ E₂ X

infixr:59 " +' " => sum1

def inl1 {E₁ : iEvent.{e, ev₁}} {E₂ : iEvent.{e, ev₂}} {X : Type e}
    (x : E₁ X) : (E₁ +' E₂) X :=
  sum1.inl1 x

def inr1 {E₁ : iEvent.{e, ev₁}} {E₂ : iEvent.{e, ev₂}} {X : Type e}
    (x : E₂ X) : (E₁ +' E₂) X :=
  sum1.inr1 x

def case_sum1 {A : iEvent.{e, ev₁}} {B : iEvent.{e, ev₂}} {C : iEvent.{e, ev₃}}
    (f : A ~> C) (g : B ~> C) : (A +' B) ~> C :=
  fun _ ab =>
    match ab with
    | sum1.inl1 a => f _ a
    | sum1.inr1 b => g _ b

inductive void1 : Type e → Type ev₁

def elim_void1 {E : iEvent.{e, ev₂}} : void1.{e, ev₁} ~> E :=
  fun _ v => nomatch v

end itreeS
