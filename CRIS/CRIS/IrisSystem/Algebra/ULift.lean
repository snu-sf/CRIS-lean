/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.Updates
meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS

open Iris Iris.ORA

/-! # `ULift` CMRA / UCMRA instances

`ULift.{u, v} A` for `A : Type v` lives at `Type (max u v)`.  This file
provides CMRA and UCMRA instances for `ULift`-wrapped carriers, used to
embed a lower-universe CMRA (notably the `Type 0` resource `OwnERA`)
into a higher-universe `GRA.{u}` slot.

The CMRA structure on `ULift A` is the pointwise lift of `A`'s structure
through `ULift.up` / `ULift.down`. -/

instance ULift.cmra.{u, v} (A : Type v) [CMRA A] : CMRA (ULift.{u,v} A) :=
  Iris.CMRA.ofIso (fun x ↦ (pcore x.down).map ULift.up) (fun x y ↦ ⟨x.down • y.down⟩)
    (fun x ↦ ✓ x.down) (fun n x ↦ ✓{n} x.down) ULift.up ULift.down
    (fun _ _ _ ↦ Iff.rfl) (fun _ ↦ rfl)
    (fun x ↦ by cases h : pcore x.down <;> rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)

instance ULift.ucmra.{u, v} (A : Type v) [UCMRA A] : UCMRA (ULift.{u,v} A) :=
  UORA.ofUCMRAData {
    unit := ⟨unit⟩
    unit_valid := unit_valid
    unit_left_id := by
      intro x
      exact congrArg ULift.up unit_left_id
    pcore_unit := by
      change (pcore (unit : A)).map ULift.up = _
      rw [pcore_unit]
      rfl
  }

/-- Core-id elements remain core-id after lifting their carrier universe. -/
instance ULift.coreId.{u, v} {A : Type v} [CMRA A] (x : ULift.{u, v} A)
    [CoreId x.down] : CoreId x where
  core_id := by
    cases x with
    | up x =>
        show (Iris.ORA.pcore x).map ULift.up = some (ULift.up x)
        rw [Iris.ORA.core_id]
        rfl

/-- Inclusion is preserved when a CMRA carrier is lifted to a higher universe. -/
theorem ulift_included {A : Type v} [CMRA A] {x y : A}
    (INCL : x ≼ y) :
    (ULift.up x : ULift.{u,v} A) ≼ ULift.up y := by
  obtain ⟨z, hz⟩ := INCL
  refine ⟨ULift.up z, ?_⟩
  exact congrArg ULift.up hz

/-- Lift a frame-preserving update along the universe lift. -/
theorem ulift_update {A : Type v} [CMRA A] {x y : A}
    (UPDATE : x ~~>₀ y) :
    (ULift.up x : ULift.{u,v} A) ~~>₀ ULift.up y := by
  intro mz VALID
  cases mz with
  | none => exact UPDATE none VALID
  | some z => exact UPDATE (some z.down) VALID

end CRIS
