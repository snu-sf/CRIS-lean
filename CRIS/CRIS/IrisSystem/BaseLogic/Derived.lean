/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.Frac
public import CRIS.IrisCompat.Algebra.Monoid
public import Iris.BI.BigOp.BigOp
public import CRIS.ProofMode.Compat
public import CRIS.IrisSystem.BaseLogic.Bi
meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Derived UPred laws

Faithful setoid-free Lean port of
`theories/iris_system/base_logic/derived.v`.  The proofs in this file use the
BI interface; the primitive UPred semantics remain confined to `UPred.lean`.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA
open Iris.Discrete.Algebra

namespace UPred

variable [UCMRA M]

/-! ## Properness, ownership, and validity -/

/-- Setoid-free image of Rocq's derived `Proper ((≡) ==> (⊣⊢))` instance.

The carrier equivalence is Leibniz equality in Lean. -/
@[rocq_alias uPred.ownM_proper]
def ownM_proper (M : Type _) [UCMRA M] :
    ∀ a b : M, a = b →
      BIBase.BiEntails (PROP := UPred M) (UPred.ownM a) (UPred.ownM b) :=
  fun a b Hab => BIBase.BiEntails.of_eq (UPred.ownM_proper_primitive a b Hab)

@[rocq_alias cris.uPred.intuitionistically_ownM]
theorem intuitionistically_ownM (a : M) :
    CoreId a →
      BIBase.BiEntails (PROP := UPred M)
        (BIBase.intuitionistically (UPred.ownM a)) (UPred.ownM a) := by
  intro _
  constructor
  · exact BI.intuitionistically_elim
  · have H : BIBase.Entails (PROP := UPred M) (UPred.ownM a)
        (BIBase.persistently (UPred.ownM (Discrete.CMRA.core a))) :=
      UPred.persistently_ownM_core a
    rw [Discrete.CMRA.core_eq_self] at H
    exact H.trans BI.intuitionistically_iff_persistently.2

@[rocq_alias cris.uPred.ownM_invalid]
theorem ownM_invalid (a : M) :
    ¬ ✓ a → BIBase.Entails (PROP := UPred M) (UPred.ownM a) (UPred.pure False) := by
  intro Hinvalid
  have H : BIBase.Entails (PROP := UPred M) (UPred.ownM a) (UPred.pure (✓ a)) :=
    UPred.ownM_valid a
  exact H.trans (BI.pure_elim' fun Ha => False.elim (Hinvalid Ha))

/-- Setoid-free image of Rocq's `Proper (flip (≼) ==> (⊢))` instance. -/
@[rocq_alias cris.uPred.ownM_mono]
theorem ownM_mono (a b : M) (Hab : b ≼ a) :
    BIBase.Entails (PROP := UPred M) (UPred.ownM a) (UPred.ownM b) := by
  rcases Hab with ⟨b', rfl⟩
  exact (BIBase.Entails.of_eq (UPred.ownM_op b b')).trans BI.sep_elim_left

@[rocq_alias cris.uPred.ownM_unit']
theorem ownM_unit' :
    BIBase.BiEntails (PROP := UPred M)
      (UPred.ownM (Discrete.CMRA.unit : M)) (UPred.pure True) := by
  constructor
  · exact BI.true_intro
  · exact UPred.ownM_unit _

/-! ## Timelessness and persistence -/

@[rocq_alias uPred.upred_timeless, instance]
theorem upred_timeless (P : UPred M) : Timeless P :=
  { timeless :=
      (BIBase.Entails.of_eq (UPred.later_eq P)).trans BI.except0_intro }

@[rocq_alias cris.uPred.ownM_persistent, instance]
theorem ownM_persistent (a : M) [CoreId a] :
    Persistent (PROP := UPred M) (UPred.ownM a) :=
  { persistent := by
      have H : BIBase.Entails (PROP := UPred M) (UPred.ownM a)
          (BIBase.persistently (UPred.ownM (Discrete.CMRA.core a))) :=
        UPred.persistently_ownM_core a
      rw [Discrete.CMRA.core_eq_self] at H
      exact H }

/-! ## Big operations -/

@[rocq_alias cris.uPred.uPred_ownM_sep_homomorphism, instance]
theorem uPred_ownM_sep_homomorphism :
    MonoidHomomorphism Discrete.CMRA.op (BIBase.sep (PROP := UPred M))
      (Discrete.CMRA.unit : M) (BIBase.emp : UPred M) UPred.ownM :=
  { map_op := UPred.ownM_op _ _
    map_unit := BI.equiv_iff.mpr ownM_unit' }

/-! ## Soundness under modalities -/

@[rocq_alias cris.uPred.bupd_soundness]
theorem bupd_soundness (P : UPred M) [Plain P] :
    (⊢@{UPred M} BUpd.bupd P) → ⊢@{UPred M} P :=
  fun H => H.trans CRIS.bupd_elim_plain

@[rocq_alias uPred.laterN_soundness]
theorem laterN_soundness (P : UPred M) (n : Nat) :
    (⊢@{UPred M} BIBase.laterN n P) → ⊢@{UPred M} P := by
  induction n with
  | zero => exact id
  | succ n IH =>
      intro H
      exact IH (UPred.later_soundness (BIBase.laterN n P) H)

@[rocq_alias cris.uPred.modality]
inductive modality
  | MBUpd
  | MLater
  | MPersistently
  | MPlainly

@[rocq_alias cris.uPred.denote_modality]
def denote_modality (m : modality) : UPred M → UPred M :=
  match m with
  | .MBUpd => BUpd.bupd
  | .MLater => BIBase.later
  | .MPersistently => BIBase.persistently
  | .MPlainly => BIBase.Plainly.plainly

@[rocq_alias cris.uPred.denote_modalities]
def denote_modalities (ms : List modality) : UPred M → UPred M :=
  fun P => List.foldr denote_modality P ms

@[rocq_alias cris.uPred.modal_soundness]
theorem modal_soundness (P : UPred M) [Plain P] (ms : List modality) :
    (⊢@{UPred M} denote_modalities ms P) → ⊢@{UPred M} P := by
  have Hmodal : BIBase.Entails (PROP := UPred M) (denote_modalities ms P) P := by
    induction ms with
    | nil => exact .rfl
    | cons m ms IH =>
        change BIBase.Entails (denote_modality m (denote_modalities ms P)) P
        cases m with
        | MBUpd => exact (BIUpdate.mono IH).trans CRIS.bupd_elim_plain
        | MLater =>
            change UPred.later _ ⊢ _
            rw [UPred.later_eq]
            exact IH
        | MPersistently => exact BI.persistently_elim.trans IH
        | MPlainly => exact BIPlainly.elim_persistently.trans (BI.persistently_elim.trans IH)
  exact fun H ↦ H.trans Hmodal

@[rocq_alias cris.uPred.consistency]
theorem consistency : ¬ (⊢@{UPred M} UPred.pure False) :=
  fun H => UPred.pure_soundness False H

end UPred

end CRIS
