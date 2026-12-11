/-
Copyright (c) 2025 Markus de Medeiros. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus de Medeiros
-/
module

public import Iris.ProofMode
public import CRIS.IrisCompat.Algebra.Agree
public import CRIS.IrisSystem.BaseLogic.Bi

@[expose] public section

namespace CRIS.Examples
open Iris Iris.Discrete Iris.BI Iris.Discrete.CMRA CRIS

section no_resources

variable [UCMRA M]

example (P Q : UPred M) : P ∗ Q ⊢ ⌜True⌝ := by
  iintro ⟨_HP, _HQ⟩
  ipureintro
  trivial

example (P Q R : UPred M) : P ∗ Q ∗ □ R ⊢ R ∗ P ∗ Q := by
  iintro ⟨HP, HQ, #HR⟩
  isplitl [HR]
  · iexact HR
  isplitl [HP]
  · iexact HP
  · iexact HQ

end no_resources

section const_agree

open Discrete.Agree

noncomputable def AgreeString (S : String) : UPred (Option (Discrete.Agree String)) :=
  UPred.ownM (some (Discrete.Agree.toAgree S))

private theorem ownM_op_invalid {M : Type u} [UCMRA M] {a b : M} (hinv : ¬ ✓ (a • b)) :
    (UPred.ownM a ∗ UPred.ownM b : UPred M) ⊢ False := by
  intro x Hvalid Hsep
  have Hsep' : (UPred.sep (UPred.ownM a) (UPred.ownM b) : UPred M).holds x := Hsep
  rw [UPred.sep_apply] at Hsep'
  show (UPred.pure False).holds x
  rw [UPred.pure_apply]
  intro Hvalid'
  rcases Hsep' Hvalid with ⟨x1, x2, hx, Ha, Hb⟩
  have HopValid : ✓ (x1 • x2) := by simpa [hx] using Hvalid
  have Ha' : (UPred.ownM a).holds x1 := Ha
  have Hb' : (UPred.ownM b).holds x2 := Hb
  rw [UPred.ownM_apply] at Ha' Hb'
  have ha : a ≼ x1 := Ha' (valid_op_left HopValid)
  have hb : b ≼ x2 := Hb' (valid_op_right HopValid)
  exact hinv (valid_of_included (op_mono ha hb) HopValid)

example : AgreeString "I <3 iris-lean!" ∗ AgreeString "I don't :<" ⊢ False := by
  apply ownM_op_invalid
  intro hv
  exact (by decide : "I <3 iris-lean!" ≠ "I don't :<") (toAgree_op_valid.mp hv)

end const_agree

end CRIS.Examples
