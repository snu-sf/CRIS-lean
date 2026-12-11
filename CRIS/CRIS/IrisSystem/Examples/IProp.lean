/-
Copyright (c) 2025-2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus de Medeiros, Software Foundations Lab
-/
module

public import Iris.ProofMode
public import CRIS.IrisCompat.Algebra.Agree
public import CRIS.IrisSystem.IProp
public import CRIS.IrisSystem.Lib.Allocs
public import CRIS.IrisSystem.BaseLogic.Bi

@[expose] public section

namespace CRIS.Examples
open Iris Iris.Discrete Iris.BI Iris.Discrete.CMRA CRIS

@[reducible] noncomputable def ExampleGRA : GRA where
  len := 1
  lookup _ := ⟨Discrete.Agree String, inferInstance⟩

abbrev ExampleIProp : Type :=
  iProp ExampleGRA

noncomputable def ownString (s : String) : ExampleIProp :=
  UPred.ownM (fun _ : gid ExampleGRA => allocsFrag base_γ (Agree.toAgree s))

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

theorem ownString_conflict {s t : String} (hne : s ≠ t) :
    ownString s ∗ ownString t ⊢ False := by
  apply ownM_op_invalid
  intro hv
  have hv0 :
      ✓ ((fun _ : gid ExampleGRA => allocsFrag base_γ (Agree.toAgree s)) •
         (fun _ : gid ExampleGRA => allocsFrag base_γ (Agree.toAgree t))) := hv
  have hidx : ✓ (allocsFrag base_γ (Agree.toAgree s) • allocsFrag base_γ (Agree.toAgree t) :
                 AllocsUR GName (Discrete.Agree String)) :=
    hv0 ⟨0, by decide⟩
  rw [allocsFrag_op] at hidx
  have hagree : ✓ (Agree.toAgree s • Agree.toAgree t) := (allocsFrag_valid _ _).mp hidx
  exact hne (Agree.toAgree_op_valid.mp hagree)

example (P Q R : ExampleIProp) : P ∗ Q ∗ □ R ⊢ R ∗ P ∗ Q := by
  iintro ⟨HP, HQ, #HR⟩
  isplitl [HR]
  · iexact HR
  isplitl [HP]
  · iexact HP
  · iexact HQ

example : ownString "left" ∗ ownString "right" ⊢ False :=
  ownString_conflict (by decide)

end CRIS.Examples
