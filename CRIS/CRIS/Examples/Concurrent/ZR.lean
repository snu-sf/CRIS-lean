/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Imp.ImpPrelude
public import CRIS.IrisCompat.Algebra.CMRA
public import CRIS.IrisCompat.Algebra.LocalUpdates
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Additive integer camera for concurrent examples

Lean representative for Coq/Iris `ZR` used by the concurrent examples.
-/

namespace CRIS

open Iris Iris.Discrete Iris.Discrete.CMRA

@[rocq_alias ZR]
abbrev ZR.{g} : Type g := Z.{g}

namespace ZR

def op.{g} (x y : ZR.{g}) : ZR.{g} :=
  zOfInt (x.down + y.down)

instance instCMRAZR : CMRA ZR.{g} := Iris.Discrete.ofLaws {
  pcore _ := some (zOfInt 0)
  op := op
  Valid _ := True
  assoc := by
    intro x y z
    cases x; cases y; cases z
    simp [op, zOfInt, Int.add_assoc]
  comm := by
    intro x y
    cases x; cases y
    simp [op, zOfInt, Int.add_comm]
  pcore_op_left := by
    intro x cx h
    injection h with hcx
    cases x; cases cx
    simp [op, zOfInt] at hcx ⊢
    exact hcx.symm
  pcore_idem := by
    intro x cx h
    injection h with hcx
    cases cx
    simp [zOfInt] at hcx ⊢
    exact hcx
  pcore_op_mono := by
    intro x cx h y
    exists (zOfInt 0 : ZR.{g})
    injection h with hcx
    cases x; cases cx; cases y
    simp [op, zOfInt] at hcx ⊢
    exact hcx
  valid_op_left := by
    intro _ _ _
    trivial }

instance instUCMRAZR : UCMRA ZR.{g} := Iris.UORA.ofUCMRAData {
  unit := zOfInt 0
  unit_valid := trivial
  unit_left_id := by
    intro x
    cases x
    change op (zOfInt 0 : ZR.{g}) _ = _
    simp [op, zOfInt]
  pcore_unit := rfl }

@[rocq_alias cris.Z_local_update]
theorem local_update (x y x' y' : ZR.{g})
    (h : x.down + y'.down = x'.down + y.down) :
    (x, y) ~l~>₀ (x', y') := by
  rw [Iris.Discrete.local_update_unital]
  intro z _ hz
  constructor
  · trivial
  · apply ULift.ext
    change x'.down = (op y' z).down
    have hz' : x.down = (op y z).down := by
      have hh := congrArg ULift.down hz
      change x.down = (op y z).down at hh
      exact hh
    simp [op, zOfInt] at hz' ⊢
    omega

end ZR

end CRIS
