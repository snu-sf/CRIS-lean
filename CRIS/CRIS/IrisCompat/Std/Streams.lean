/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Std.Base
public import CRIS.IrisCompat.Std.ListBasics
public meta import Iris.Std.RocqPorting

/-! # Streams

Lean port of stdpp's `streams.v`.
-/

@[expose] public section

namespace Iris.Std

/-- Infinite streams, represented by their lookup function. -/
@[rocq_alias cris.stream]
structure stream (A : Type u) : Type u where
  lookup : Nat → A

@[ext]
theorem stream_ext {A : Type u} {s t : stream A} :
    (∀ n, s.lookup n = t.lookup n) → s = t := by
  intro h
  cases s with
  | mk sf =>
      cases t with
      | mk tf =>
          simp only at h
          have hfun : sf = tf := funext h
          subst hfun
          rfl

@[rocq_alias cris.scons]
def scons {A : Type u} (x : A) (s : stream A) : stream A where
  lookup
    | 0 => x
    | n + 1 => s.lookup n

infixr:60 " :.: " => scons

@[rocq_alias cris.shead]
def shead {A : Type u} (s : stream A) : A :=
  s.lookup 0

@[rocq_alias cris.stail]
def stail {A : Type u} (s : stream A) : stream A where
  lookup n := s.lookup (n + 1)

@[rocq_alias cris.stream_equiv']
def stream_equiv' {A : Type u} (s1 s2 : stream A) : Prop :=
  ∀ n, s1.lookup n = s2.lookup n

@[rocq_alias cris.stream_equiv]
instance (priority := 2000) stream_equiv {A : Type u} : Equiv (stream A) where
  equiv := stream_equiv'

@[rocq_alias cris.scons_equiv']
theorem scons_equiv' {A : Type u} {s1 s2 : stream A} :
    shead s1 = shead s2 → stream_equiv' (stail s1) (stail s2) →
      stream_equiv' s1 s2 := by
  intro Hhead Htail n
  cases n with
  | zero => exact Hhead
  | succ n => exact Htail n

@[rocq_alias cris.slookup]
def slookup {A : Type u} (i : Nat) (s : stream A) : A :=
  s.lookup i

def slookupNotation {A : Type u} (s : stream A) (i : Nat) : A :=
  slookup i s

infixl:70 " !.! " => slookupNotation

@[rocq_alias cris.stream_fmap]
instance stream_fmap : FMapOp stream where
  fmap := fun f s => ⟨fun n => f (s !.! n)⟩

@[rocq_alias cris.stake]
def stake {A : Type u} : Nat → stream A → List A
  | 0, _ => []
  | n + 1, s => shead s :: stake n (stail s)

@[rocq_alias cris.srepeat]
def srepeat {A : Type u} (x : A) : stream A where
  lookup _ := x

section stream_properties

variable {A : Type u}
variable (x : A)
variable (s1 s2 : stream A)

@[rocq_alias cris.scons_equiv]
theorem scons_equiv :
    shead s1 = shead s2 → stail s1 ≡ stail s2 → s1 ≡ s2 :=
  scons_equiv'

@[rocq_alias cris.equal_equivalence]
theorem equal_equivalence : Equivalence (equiv (α := stream A)) where
  refl _ _ := rfl
  symm h n := (h n).symm
  trans h12 h23 n := (h12 n).trans (h23 n)

@[rocq_alias cris.scons_proper]
theorem scons_proper : s1 ≡ s2 → scons x s1 ≡ scons x s2 := by
  intro Hs n
  cases n with
  | zero => rfl
  | succ n => exact Hs n

@[rocq_alias cris.shead_proper]
theorem shead_proper : s1 ≡ s2 → shead s1 = shead s2 := by
  intro Hs
  exact Hs 0

@[rocq_alias cris.stail_proper]
theorem stail_proper : s1 ≡ s2 → stail s1 ≡ stail s2 := by
  intro Hs n
  exact Hs (n + 1)

@[rocq_alias cris.slookup_proper]
theorem slookup_proper (i : Nat) : s1 ≡ s2 → slookup i s1 = slookup i s2 := by
  intro Hs
  exact Hs i

end stream_properties

end Iris.Std
