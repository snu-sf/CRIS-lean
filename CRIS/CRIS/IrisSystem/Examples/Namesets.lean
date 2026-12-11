/-
Copyright (c) 2026 Sergei Stepanenko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.ProofMode
public import CRIS.IrisCompat.Algebra.LeibnizSet
public import CRIS.IrisSystem.BaseLogic.Bi
public import Iris.Std.GenSetsInstances
public import Iris.Std.CoPset
public import Iris.Std.GenSets

@[expose] public section

namespace CRIS.Examples.Set
open Iris Iris.Discrete Iris.BI Iris.Discrete.CMRA Std.LawfulSet Iris.Std DisjointLeibnizSet CRIS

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

section sets

variable {α : Type _} {cmp : α → α → Ordering}
variable [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

abbrev SetImpl α cmp := Std.ExtTreeSet α cmp

instance : LawfulSet (SetImpl α cmp) α :=
  inferInstanceAs (LawfulSet (Std.ExtTreeSet α cmp) α)

instance : DecidableDisj (SetImpl α cmp) :=
  disjoint_dec

@[simp]
def MySet (S : SetImpl α cmp) : DisjointLeibnizSet (SetImpl α cmp) :=
  .valid S

def SetOwn (S : SetImpl α cmp) : UPred (DisjointLeibnizSet (SetImpl α cmp)) :=
  UPred.ownM (MySet S)

example {x y : α} : SetOwn {x, y} ∗ SetOwn ({x} : SetImpl α cmp) ⊢ False := by
  apply ownM_op_invalid
  intro hv
  have hdisj : ({x, y} : SetImpl α cmp) ## ({x} : SetImpl α cmp) :=
    valid_op_iff_disj.mp hv
  exact hdisj x (by simp)

abbrev gname := Pos

@[simp]
def MyCoPSet (S : CoPset) : DisjointLeibnizSet CoPset :=
  .valid S

def CoPSetOwn (S : CoPset) : UPred (DisjointLeibnizSet CoPset) :=
  UPred.ownM (MyCoPSet S)

example {x y : gname} : CoPSetOwn {x, y} ∗ CoPSetOwn CoPset.full ⊢ False := by
  apply ownM_op_invalid
  intro hv
  have hdisj : ({x, y} : CoPset) ## CoPset.full :=
    valid_op_iff_disj.mp hv
  exact hdisj x (by grind only [mem_singleton, mem_insert, CoPset.mem_full])

end sets

end CRIS.Examples.Set
