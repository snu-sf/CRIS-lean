/-
Copyright (c) 2025 Markus de Medeiros. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus de Medeiros, Mario Carneiro
-/
module

public import CRIS.IrisCompat.Algebra.CMRA
public import CRIS.IrisCompat.Algebra.Frac
public import CRIS.IrisCompat.Algebra.Updates
public import CRIS.IrisCompat.Algebra.LocalUpdates
meta import Iris.Std.RocqPorting

@[expose] public section

namespace Iris.Discrete

/-- Knowledge about a discardable fraction. -/
@[rocq_alias cris.dfrac]
inductive DFrac (F : Type _) where
/-- Ownership of `F` plus knowledge that no fraction has been discarded. -/
| own (f : F) : DFrac F
/-- Knowledge that a fraction has been discarded. -/
| discard : DFrac F
/-- Ownership of `F` plus knowledge that a fraction has been discarded. -/
| ownDiscard (f : F) : DFrac F

namespace DFrac

open DFrac Fraction

variable [UFraction F]

@[rocq_alias cris.dfrac_inhabited]
instance : Inhabited (DFrac F) := ⟨discard⟩

def valid : DFrac F → Prop
  | .own f        => Proper f
  | .discard      => True
  | .ownDiscard f => Fractional f

def pcore : DFrac F → Option (DFrac F)
  | own _        => none
  | .discard     => some discard
  | ownDiscard _ => some discard

def op : DFrac F → DFrac F → DFrac F
  | .discard, .discard => discard
  | own f, .discard
  | ownDiscard f, .discard
  | .discard, own f
  | .discard, ownDiscard f => ownDiscard f
  | own f, own f' => own (f + f')
  | own f, ownDiscard f'
  | ownDiscard f, own f'
  | ownDiscard f, ownDiscard f' => ownDiscard (f + f')

instance DFrac_CMRA : CMRA (DFrac F) := Iris.Discrete.ofLaws {
  pcore := pcore
  op := op
  Valid := valid
  assoc {x y z} := by
    rcases x with x|_|x <;> rcases y with y|_|y <;> rcases z with z|_|z <;>
      simp [op] <;>
    first
    | rfl
    | exact Fraction.add_assoc _ _ _
  comm {x y} := by
    rcases x with x|_|x <;> rcases y with y|_|y <;> simp [op] <;>
    first
    | rfl
    | exact Fraction.add_comm _ _
  pcore_op_left {x cx} h := by
    rcases x with x|_|x <;> rcases cx with cx|_|cx <;> simp [pcore] at h
    all_goals cases h; rfl
  pcore_idem {x cx} h := by
    rcases x with x|_|x <;> rcases cx with cx|_|cx <;> simp [pcore] at h
    all_goals cases h; rfl
  pcore_op_mono {x cx} h y := by
    rcases x with x|_|x <;> simp [pcore] at h
    · cases h
      refine ⟨discard, ?_⟩
      rcases y with y|_|y <;> rfl
    · cases h
      refine ⟨discard, ?_⟩
      rcases y with y|_|y <;> rfl
  valid_op_left {x y} := by
    rcases x with x|_|x <;> rcases y with y|_|y <;> simp [valid, op]
    · exact proper_add_mono_left
    · exact Fractional.proper
    · exact Fractional.proper ∘ Fractional.of_add_left
    · exact Fractional.of_add_left
    · exact Fractional.of_add_left }

theorem own_whole_exclusive {w : F} (Hw : Whole w) : CMRA.Exclusive (own w) where
  exclusive_l := by
    rintro (y|_|y)
    · show ¬ Proper _
      exact fun Hp => Hw.not_fractional ⟨y, Hp⟩
    · show ¬ Fractional _
      exact Hw.not_fractional
    · show ¬ Fractional _
      exact fun Hk => Hw.not_fractional Hk.of_add_left

@[rocq_alias cris.dfrac_full_exclusive]
instance : CMRA.Exclusive (own (1 : F)) :=
  own_whole_exclusive UFraction.one_whole

@[rocq_alias cris.dfrac_cancelable]
instance {f : F} : CMRA.Cancelable (own f) where
  cancelable {x y} hv h := by
    rcases x with x|_|x <;> rcases y with y|_|y <;> simp [Op.op, op] at h
    all_goals first
      | exact congrArg own (Fraction.add_left_cancel h)
      | exact congrArg ownDiscard (Fraction.add_left_cancel h)
      | exact (Fraction.add_ne (h.trans (Fraction.add_comm _ _))).elim
      | exact (Fraction.add_ne (h.symm.trans (Fraction.add_comm _ _))).elim
      | rfl

@[rocq_alias cris.dfrac_own_id_free]
instance {f : F} : CMRA.IdFree (own f) where
  id_free_r y _ h := by
    rcases y with y|_|y <;> simp [Op.op, op] at h
    -- (own y): h : f + y = f, contradicts add_ne
    exact (Fraction.add_ne (h.symm.trans (Fraction.add_comm _ _))).elim

@[rocq_alias cris.dfrac_valid_own_1]
theorem valid_own_one : ✓ own (One.one : F) := UFraction.one_whole.1

@[rocq_alias cris.dfrac_valid_discarded]
theorem valid_discard : ✓ (discard : DFrac F) := trivial

@[rocq_alias cris.dfrac_discarded_core_id]
instance : CMRA.CoreId (DFrac.discard (F := F)) where
  core_id := rfl

@[rocq_alias cris.dfrac_discard_update]
theorem update_discard (d : DFrac F) : d ~~>₀ discard := by
  intro mz hv
  cases mz with
  | none => trivial
  | some mz =>
      cases d with
      | own f =>
          cases mz with
          | own g =>
              have hv' : Proper (f + g) := hv
              exact ⟨f, by rwa [Fraction.add_comm]⟩
          | discard => trivial
          | ownDiscard g =>
              have hv' : Fractional (f + g) := hv
              exact Fractional.of_add_right hv'
      | discard =>
          cases mz with
          | own _ => exact hv
          | discard => trivial
          | ownDiscard _ => exact hv
      | ownDiscard f =>
          cases mz with
          | own g =>
              have hv' : Fractional (f + g) := hv
              exact Fractional.of_add_right hv'
          | discard => trivial
          | ownDiscard g =>
              have hv' : Fractional (f + g) := hv
              exact Fractional.of_add_right hv'

end DFrac

end Iris.Discrete
