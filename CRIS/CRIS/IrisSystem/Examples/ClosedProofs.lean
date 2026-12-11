/-
Copyright (c) 2026 Sergei Stepanenko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.ProofMode
public import CRIS.IrisSystem.IProp
public import CRIS.IrisSystem.BaseLogic.Bi

@[expose] public section

namespace CRIS.Examples.ClosedProofs
open Iris Iris.Discrete Iris.BI Iris.Discrete.CMRA CRIS

@[reducible] noncomputable def EmptyGRA : GRA.{0} where
  len := 0
  lookup i := nomatch i

private theorem upred_pure_soundness {M : Type u} [UCMRA M] {φ : Prop} :
    (⊢ (⌜φ⌝ : UPred M)) → φ := by
  intro h
  have hemp : (UPred.emp : UPred M).holds unit := by
    rw [UPred.emp, UPred.pure_apply]
    exact fun _ => trivial
  have h' : (UPred.pure φ : UPred M).holds unit := h unit unit_valid hemp
  rw [UPred.pure_apply] at h'
  exact h' unit_valid

example : True := by
  apply upred_pure_soundness (M := GRAUR EmptyGRA)
  ipureintro
  trivial

example (P : Prop) (hP : P) : P := by
  apply upred_pure_soundness (M := GRAUR EmptyGRA)
  ipureintro
  exact hP

end CRIS.Examples.ClosedProofs
