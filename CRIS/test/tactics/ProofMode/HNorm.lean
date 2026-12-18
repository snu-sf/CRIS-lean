module

import CRIS.Simulations.MSim.TacticsCommon

namespace CRIS.Test.HNorm

open itreeS
open scoped itreeS.ITreeNotations

-- Both source and target replacement must fail outside a simulation.
example : True := by
  fail_if_success cNormS
  fail_if_success cNormT
  trivial

-- No context instance applies. The leading simplification must still run,
-- including in the internal tactic without the final refolding step.
example {E : itreeS.iEvent} {A B : Type} (x : A) (k : A → itree E B) :
    ITree.bind (Ret x) k = k x := by
  _hnorm_itr

-- Non-definitional equalities make continuation and stopping observable.
private def next (n : Nat) : Nat := 0 + n
private def resume (n : Nat) : Nat := n + 0
private def stop (n : Nat) : Nat := n * 1

local instance (n : Nat) : HNormExpand (next n) n := ⟨Nat.zero_add n⟩
local instance (n : Nat) : HNormContext (resume n) resume n := ⟨rfl⟩
local instance (n : Nat) : HNormContext (stop n) stop n := ⟨rfl⟩
local instance (n : Nat) : HNormReduce resume n (next n) true :=
  ⟨by simp [resume, next]⟩
local instance (n : Nat) : HNormReduce stop n (next n) false :=
  ⟨by simp [stop, next]⟩

-- HNormContextRes normalizes the argument. The true branch expands again.
example (n : Nat) : resume (next n) = n := by
  _hnorm_itr

-- The false branch must leave the output unexpanded.
example (n : Nat) : stop n = n := by
  fail_if_success _hnorm_itr
  exact Nat.mul_one n

example (n : Nat) : stop n = next n := by
  _hnorm_itr

open Iris Iris.Discrete BI
universe g
variable {sigma : GRA.{g+1}} (P : iProp sigma) (R : Nat → Nat → iProp sigma)

-- The two sides must select different arguments, even after the simulation
-- returns and exposes a plain binary relation.
example (n m : Nat) : R n m ⊢ R (next n) (next m) := by
  iintro H
  cNormS
  cNormT
  iexact H

-- The frame stays intact when reducing the right-hand relation.
example (n m : Nat) :
    iprop(P ∗ R n m) ⊢ iprop(P ∗ R (next n) (next m)) := by
  iintro H
  cNormS
  cNormT
  iexact H

-- The implicit domain of a universal is a dependent argument.
example : P ⊢ iprop(∀ _ : Nat, P) := by
  iintro H
  fail_if_success cNormS
  iintro %n
  iexact H

end CRIS.Test.HNorm
