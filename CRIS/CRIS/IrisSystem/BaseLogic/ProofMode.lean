/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.ProofModeClasses
public import Iris.ProofMode
public import CRIS.IrisSystem.BaseLogic.Derived
meta import Iris.Std.RocqPorting

@[expose] public section

/-! # UPred proof-mode instances

Faithful setoid-free Lean port of
`theories/iris_system/base_logic/proofmode.v`.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA
open Iris.Std

namespace UPred

variable [UCMRA M]

set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.from_sep_ownM, instance]
theorem from_sep_ownM (a b1 b2 : M) [IsOp a b1 b2] :
    ProofMode.FromSep (PROP := UPred M)
      (UPred.ownM a) (UPred.ownM b1) (UPred.ownM b2) :=
  { from_sep := by
      rw [IsOp.is_op (a := a) (b1 := b1) (b2 := b2)]
      exact BIBase.Entails.of_eq (UPred.ownM_op b1 b2).symm }

/-!
Rocq assigns cost 60 so fractional-combination instances are preferred.
Lean tries larger priorities first; `default - 10` keeps this ownership
instance above the generic `default - 50` fallback while leaving default-cost
specialized instances ahead of it.
-/
set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.combine_sep_as_ownM, instance default - 10]
theorem combine_sep_as_ownM (a b1 b2 : M) [h : Iris.IsOp .merge a b1 b2] :
    ProofMode.CombineSepAs (PROP := UPred M)
      (UPred.ownM b1) (UPred.ownM b2) (UPred.ownM a) :=
  { combine_sep_as := by
      rw [h.is_op]
      exact BIBase.Entails.of_eq (UPred.ownM_op b1 b2).symm }

@[rocq_alias cris.combine_sep_gives_ownM, instance]
theorem combine_sep_gives_ownM (b1 b2 : M) :
    ProofMode.CombineSepGives (PROP := UPred M)
      (UPred.ownM b1) (UPred.ownM b2)
      (BIBase.pure (PROP := UPred M) (✓ (b1 • b2))) :=
  { combine_sep_gives := by
      have Hop : BIBase.Entails (PROP := UPred M)
          (BIBase.sep (UPred.ownM b1) (UPred.ownM b2))
          (UPred.ownM (b1 • b2)) :=
        BIBase.Entails.of_eq (UPred.ownM_op b1 b2).symm
      have Hvalid : BIBase.Entails (PROP := UPred M)
          (UPred.ownM (b1 • b2))
          (BIBase.pure (PROP := UPred M) (✓ (b1 • b2))) :=
        UPred.ownM_valid (b1 • b2)
      exact Hop.trans (Hvalid.trans BI.persistently_intro) }

set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.from_sep_ownM_core_id, instance]
theorem from_sep_ownM_core_id (a b1 b2 : M) [IsOp a b1 b2]
    [H : TCOr (CoreId b1) (CoreId b2)] :
    ProofMode.FromAnd (PROP := UPred M)
      (UPred.ownM a) (UPred.ownM b1) (UPred.ownM b2) :=
  { from_and := by
      rw [IsOp.is_op (a := a) (b1 := b1) (b2 := b2)]
      have Hop : BIBase.Entails (PROP := UPred M)
          (BIBase.sep (UPred.ownM b1) (UPred.ownM b2))
          (UPred.ownM (b1 • b2)) :=
        BIBase.Entails.of_eq (UPred.ownM_op b1 b2).symm
      cases H with
      | l =>
          exact BI.persistent_and_sep_mp.trans Hop
      | r =>
          exact BI.persistent_and_sep_mp.trans Hop }

set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.into_and_ownM, instance]
theorem into_and_ownM (p : Bool) (a b1 b2 : M) [IsOp a b1 b2] :
    ProofMode.IntoAnd p (PROP := UPred M)
      (UPred.ownM a) (UPred.ownM b1) (UPred.ownM b2) :=
  { into_and := BI.intuitionisticallyIf_mono <| by
      rw [IsOp.is_op (a := a) (b1 := b1) (b2 := b2)]
      exact (BIBase.Entails.of_eq (UPred.ownM_op b1 b2)).trans BI.sep_and }

set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.into_sep_ownM, instance]
theorem into_sep_ownM (a b1 b2 : M) [IsOp a b1 b2] :
    ProofMode.IntoSep (PROP := UPred M)
      (UPred.ownM a) (UPred.ownM b1) (UPred.ownM b2) :=
  { into_sep := by
      rw [IsOp.is_op (a := a) (b1 := b1) (b2 := b2)]
      exact BIBase.Entails.of_eq (UPred.ownM_op b1 b2) }

@[rocq_alias uPred_except_0, instance]
theorem uPred_except_0 (P : UPred M) : ProofMode.IsExcept0 P where
  is_except0 :=
    BI.or_elim
      ((BIBase.Entails.of_eq (UPred.later_eq (UPred.pure False : UPred M))).trans
        BI.false_elim)
      .rfl

end UPred

end CRIS
