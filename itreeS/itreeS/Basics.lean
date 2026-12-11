module

@[expose] public section

/-!
General-purpose definitions used by the PITree port.
-/

universe u v w z

namespace itreeS

/-- Coq baseline spelling for universe-polymorphic types. -/
abbrev iType := Type u

/-- Indexed event families.  The first universe is the event payload universe. -/
abbrev iEvent := Type u → Type v

/-- Same-payload event morphisms, matching Coq's `E ~> F := forall T, E T -> F T`. -/
abbrev EffHom (E : Type u → Type v) (F : Type u → Type z) :=
  (T : Type u) → E T → F T

infixr:99 " ~> " => EffHom

namespace Monads

/-- Identity monad. -/
abbrev identity (α : Type u) : Type u := α

/-- State transformer, matching the Coq baseline order of the state/result pair. -/
abbrev stateT (S : Type u) (M : Type (max u w) → Type v) (A : Type w) :
    Type (max u v) :=
  S → M (S × A)

instance Functor_stateT {S : Type u} {M : Type (max u w) → Type v} [Functor M] :
    Functor (stateT S M) where
  map f run := fun s => Functor.map (fun sa => (sa.1, f sa.2)) (run s)

instance Monad_stateT {S : Type u} {M : Type u → Type v} [Monad M] :
    Monad (stateT S M) where
  pure a := fun s => pure (s, a)
  bind t k := fun s => do
    let sa ← t s
    k sa.2 sa.1

end Monads

/-- A monad with an iteration operator. -/
class MonadIter (M : Type u → Type v) where
  iter {I R : Type u} : (I → M (I ⊕ R)) → I → M R

export MonadIter (iter)

instance MonadIter_stateT {S : Type u} {M : Type u → Type v} [Monad M] [MonadIter M] :
    MonadIter (Monads.stateT S M) where
  iter step i s :=
    iter (fun si => do
      let out ← step si.2 si.1
      pure <|
        match out.2 with
        | Sum.inl i' => Sum.inl (out.1, i')
        | Sum.inr r => Sum.inr (out.1, r)) (s, i)

/-- Identity morphism. -/
def idM {E : iEvent.{u, v}} : E ~> E :=
  fun _ e => e

end itreeS
