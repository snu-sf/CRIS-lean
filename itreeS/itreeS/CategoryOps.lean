module

public import itreeS.Basics

@[expose] public section

/-!
Category-operation typeclasses used by the event-sum machinery.
-/

universe u

namespace itreeS

abbrev binop (obj : Type u) := obj → obj → obj

class Id_ {obj : Type u} (C : obj → obj → Type v) where
  id_ : (a : obj) → C a a

class Cat {obj : Type u} (C : obj → obj → Type v) where
  cat : {a b c : obj} → C a b → C b c → C a c

class Initial {obj : Type u} (C : obj → obj → Type v) (i : obj) where
  empty : (a : obj) → C i a

class Case {obj : Type u} (C : obj → obj → Type v) (tensor : binop obj) where
  case_ : {a b c : obj} → C a c → C b c → C (tensor a b) c

class Inl {obj : Type u} (C : obj → obj → Type v) (tensor : binop obj) where
  inl_ : {a b : obj} → C a (tensor a b)

class Inr {obj : Type u} (C : obj → obj → Type v) (tensor : binop obj) where
  inr_ : {a b : obj} → C b (tensor a b)

export Id_ (id_)
export Cat (cat)
export Initial (empty)
export Case (case_)
export Inl (inl_)
export Inr (inr_)

infixl:50 " >>> " => cat

class ReSum {obj : Type u} (C : obj → obj → Type v) (tensor : binop obj)
    [Id_ C] [Cat C] [Case C tensor] [Inl C tensor] [Inr C tensor] (a b : obj) where
  resum : C a b

export ReSum (resum)

instance ReSum_id {obj : Type u} {C : obj → obj → Type v} {tensor : binop obj}
    [Id_ C] [Cat C] [Case C tensor] [Inl C tensor] [Inr C tensor] (a : obj) :
    ReSum C tensor a a where
  resum := id_ a

instance ReSum_sum {obj : Type u} {C : obj → obj → Type v} {tensor : binop obj}
    [Id_ C] [Cat C] [Case C tensor] [Inl C tensor] [Inr C tensor]
    {a b c : obj} [ReSum C tensor a c] [ReSum C tensor b c] :
    ReSum C tensor (tensor a b) c where
  resum := case_ (resum (C := C) (tensor := tensor) (a := a) (b := c))
    (resum (C := C) (tensor := tensor) (a := b) (b := c))

instance ReSum_inl {obj : Type u} {C : obj → obj → Type v} {tensor : binop obj}
    [Id_ C] [Cat C] [Case C tensor] [Inl C tensor] [Inr C tensor]
    {a b c : obj} [ReSum C tensor a b] : ReSum C tensor a (tensor b c) where
  resum := cat (resum (C := C) (tensor := tensor) (a := a) (b := b)) inl_

instance ReSum_inr {obj : Type u} {C : obj → obj → Type v} {tensor : binop obj}
    [Id_ C] [Cat C] [Case C tensor] [Inl C tensor] [Inr C tensor]
    {a b c : obj} [ReSum C tensor a b] : ReSum C tensor a (tensor c b) where
  resum := cat (resum (C := C) (tensor := tensor) (a := a) (b := b)) inr_

instance ReSum_empty {obj : Type u} {C : obj → obj → Type v} {tensor : binop obj}
    [Id_ C] [Cat C] [Case C tensor] [Inl C tensor] [Inr C tensor]
    {i a : obj} [Initial C i] : ReSum C tensor i a where
  resum := empty a

end itreeS
