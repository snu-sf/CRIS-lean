/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CRIS.Simulations.MSim.Tactics

open CRIS

-- Rewriting a split exposes a Some equality and then the product branch.
example (a b c d : Any.t.{0}) (h : Any.split (Any.pair a b) = some (c, d)) :
    a = c ∧ b = d := by
  cSimpl in h
  guard_hyp h :ₛ a = c ∧ b = d
  exact h

-- All redexes under a predicate are rewritten, even when the hypothesis
-- is not itself an equality. No other hypothesis is touched.
example (a b : Nat) (P : Option Nat → Option Nat → Prop)
    (h : P (Any.downcast (Any.upcast a)) (Any.downcast (Any.upcast b)))
    (_other : Any.downcast (Any.upcast a) = some b) :
    P (some a) (some b) := by
  cSimpl in h
  guard_hyp _other :ₛ Any.downcast (Any.upcast a) = some b
  exact h

-- The small-universe pair and cast have distinct rewrite lemmas.
example (a b : SAny.t.{0}) (P : Option (SAny.t.{0} × SAny.t.{0}) → Prop)
    (h : P (SAny.split (SAny.pair a b))) : P (some (a, b)) := by
  cSimpl in h
  exact h

example (a b : Nat) (h : SAny.downcast (SAny.upcast a) = some b) : a = b := by
  cSimpl in h
  guard_hyp h :ₛ a = b
  exact h

-- A cast with unknown argument is reversed, without substituting that argument.
example (a : Any.t.{0}) (b : Nat) (h : Any.downcast a = some b) :
    Any.upcast b = a := by
  cSimpl in h
  guard_hyp h :ₛ Any.upcast b = a
  guard_target =ₛ Any.upcast b = a
  exact h

-- Same-type injection extracts an ordinary equality.
example (a b : Nat) (h : Any.upcast a = Any.upcast b) : a = b := by
  cSimpl in h
  guard_hyp h :ₛ a = b
  exact h

-- Different types retain both components of the injection.
example (A B : Type) (a : A) (b : B) (h : Any.upcast a = Any.upcast b) :
    A = B ∧ HEq a b := by
  cSimpl in h
  guard_hyp h : A = B ∧ HEq a b
  exact h

-- The equivalent three SAny branches are not aliases of Any.
example (a : SAny.t.{0}) (b : Nat) (h : SAny.downcast a = some b) :
    SAny.upcast b = a := by
  cSimpl in h
  guard_hyp h :ₛ SAny.upcast b = a
  exact h

example (a b : Nat) (h : SAny.upcast a = SAny.upcast b) : a = b := by
  cSimpl in h
  guard_hyp h :ₛ a = b
  exact h

example (A B : Type) (a : A) (b : B) (h : SAny.upcast a = SAny.upcast b) :
    A = B ∧ HEq a b := by
  cSimpl in h
  guard_hyp h : A = B ∧ HEq a b
  exact h

-- Nested option injection iterates, but does not substitute a or b.
example (a b : Nat) (h : some (some a) = some (some b)) : a = b := by
  cSimpl in h
  guard_target =ₛ a = b
  guard_hyp h :ₛ a = b
  exact h

-- The pair arm stops at a conjunction instead of destructing or substituting.
example (a b c d : Nat) (h : (a, b) = (c, d)) : a = c ∧ b = d := by
  cSimpl in h
  guard_hyp h :ₛ a = c ∧ b = d
  exact h

-- A nested equality alone is not an outer equality branch.
set_option linter.unusedTactic false in
example (a b : Nat) (h : some a = some b ∧ True) : some a = some b ∧ True := by
  cSimpl in h
  guard_hyp h :ₛ some a = some b ∧ True
  exact h
