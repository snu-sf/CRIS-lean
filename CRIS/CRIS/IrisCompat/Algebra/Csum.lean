/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus de Medeiros
-/
module

public import Iris.Algebra.Csum

public import CRIS.IrisCompat.Algebra.CMRA
public import CRIS.IrisCompat.Algebra.Updates
public import CRIS.IrisCompat.Algebra.LocalUpdates
meta import Iris.Std.RocqPorting

/-!
# The Csum CMRA (setoid-free)

The "constructive sum" CMRA on `α + β` (with an extra `invalid` element used when
combining values from different sides). The OFE/Functor layer of the original
Coq development has been stripped: equivalence is Leibniz, validity is
non-step-indexed.
-/

@[expose] public section

namespace Iris.Discrete

export Iris (Csum)

namespace Csum

open CMRA
export Iris.Csum (inl inr invalid op pcore map inl_included inr_included)

/-! ## Exclusive -/

@[rocq_alias cris.Cinl_exclusive]
instance [CMRA α] [CMRA β] {a : α} [Exclusive a] : Exclusive (inl (β := β) a) where
  exclusive_l y hv := by
    cases y with
    | inl a' => exact Exclusive.exclusive_l a' hv
    | inr _ => exact hv
    | invalid => exact hv

@[rocq_alias cris.Cinr_exclusive]
instance [CMRA α] [CMRA β] {b : β} [Exclusive b] : Exclusive (inr (α := α) b) where
  exclusive_l y hv := by
    cases y with
    | inr b' => exact Exclusive.exclusive_l b' hv
    | inl _ => exact hv
    | invalid => exact hv

/-! ## Cancelable -/

@[rocq_alias cris.Cinl_cancelable]
instance [CMRA α] [CMRA β] {a : α} [Cancelable a] : Cancelable (inl (β := β) a) where
  cancelable {y z} hv he := by
    cases y with
    | inl ay => cases z with
      | inl az =>
        have hv' : ✓ a • ay := hv
        have he' : a • ay = a • az := by injection he
        exact congrArg _ (cancelable hv' he')
      | inr _ => cases he
      | invalid => cases he
    | inr _ => exact hv.elim
    | invalid => exact hv.elim

@[rocq_alias cris.Cinr_cancelable]
instance [CMRA α] [CMRA β] {b : β} [Cancelable b] : Cancelable (inr (α := α) b) where
  cancelable {y z} hv he := by
    cases y with
    | inr by_ => cases z with
      | inr bz =>
        have hv' : ✓ b • by_ := hv
        have he' : b • by_ = b • bz := by injection he
        exact congrArg _ (cancelable hv' he')
      | inl _ => cases he
      | invalid => cases he
    | inl _ => exact hv.elim
    | invalid => exact hv.elim

/-! ## IdFree -/

@[rocq_alias cris.Cinl_id_free]
instance [CMRA α] [CMRA β] {a : α} [IdFree a] : IdFree (inl (β := β) a) where
  id_free_r y hv he := by
    cases y with
    | inl a' =>
      have he' : a • a' = a := by injection he
      exact id_free_r (x := a) a' hv he'
    | inr _ => cases he
    | invalid => cases he

@[rocq_alias cris.Cinr_id_free]
instance [CMRA α] [CMRA β] {b : β} [IdFree b] : IdFree (inr (α := α) b) where
  id_free_r y hv he := by
    cases y with
    | inr b' =>
      have he' : b • b' = b := by injection he
      exact id_free_r (x := b) b' hv he'
    | inl _ => cases he
    | invalid => cases he

/-! ## Included -/

theorem update_l [CMRA α] [CMRA β] {a₁ a₂ : α}
    (h : a₁ ~~>₀ a₂) : (inl (β := β) a₁) ~~>₀ inl a₂ := by
  intro mz hv; cases mz with
  | none => exact h none hv
  | some z => cases z with
    | inl a' => exact h (some a') hv
    | inr _ => exact hv.elim
    | invalid => exact hv.elim

@[rocq_alias cris.csum_update_r]
theorem update_r [CMRA α] [CMRA β] {b₁ b₂ : β}
    (h : b₁ ~~>₀ b₂) : (inr (α := α) b₁) ~~>₀ inr b₂ := by
  intro mz hv; cases mz with
  | none => exact h none hv
  | some z => cases z with
    | inr b' => exact h (some b') hv
    | inl _ => exact hv.elim
    | invalid => exact hv.elim

@[rocq_alias cris.csum_updateP_l]
theorem updateP_l [CMRA α] [CMRA β] {P : α → Prop} {Q : Csum α β → Prop} {a : α}
    (h : a ~~>:₀ P) (hPQ : ∀ a', P a' → Q (inl a')) : (inl (β := β) a) ~~>:₀ Q := by
  intro mz hv; cases mz with
  | none => obtain ⟨c, hc, hvc⟩ := h none hv; exact ⟨inl c, hPQ c hc, hvc⟩
  | some z => cases z with
    | inl a' => obtain ⟨c, hc, hvc⟩ := h (some a') hv; exact ⟨inl c, hPQ c hc, hvc⟩
    | inr _ => exact hv.elim
    | invalid => exact hv.elim

@[rocq_alias cris.csum_updateP_r]
theorem updateP_r [CMRA α] [CMRA β] {P : β → Prop} {Q : Csum α β → Prop} {b : β}
    (h : b ~~>:₀ P) (hPQ : ∀ b', P b' → Q (inr b')) : (inr (α := α) b) ~~>:₀ Q := by
  intro mz hv; cases mz with
  | none => obtain ⟨c, hc, hvc⟩ := h none hv; exact ⟨inr c, hPQ c hc, hvc⟩
  | some z => cases z with
    | inr b' => obtain ⟨c, hc, hvc⟩ := h (some b') hv; exact ⟨inr c, hPQ c hc, hvc⟩
    | inl _ => exact hv.elim
    | invalid => exact hv.elim

@[rocq_alias cris.csum_updateP'_l]
theorem updateP'_l [CMRA α] [CMRA β] {P : α → Prop} {a : α}
    (h : a ~~>:₀ P) : (inl (β := β) a) ~~>:₀ fun m' => ∃ a', m' = inl a' ∧ P a' :=
  updateP_l h fun a' ha' => ⟨a', rfl, ha'⟩

@[rocq_alias cris.csum_updateP'_r]
theorem updateP'_r [CMRA α] [CMRA β] {P : β → Prop} {b : β}
    (h : b ~~>:₀ P) : (inr (α := α) b) ~~>:₀ fun m' => ∃ b', m' = inr b' ∧ P b' :=
  updateP_r h fun b' hb' => ⟨b', rfl, hb'⟩

/-! ## Local Updates -/

@[rocq_alias cris.csum_local_update_l]
theorem local_update_l [CMRA α] [CMRA β] {a₁ a₂ a₁' a₂' : α}
    (h : (a₁, a₂) ~l~>₀ (a₁', a₂')) :
    ((inl (β := β) a₁, inl a₂) ~l~>₀ (inl a₁', inl a₂')) := by
  intro mz hv he; cases mz with
  | none =>
    have he' : a₁ = a₂ := by injection he
    obtain ⟨hv', heq⟩ := h none hv he'
    refine ⟨hv', ?_⟩
    show (inl a₁' : Csum α β) = inl a₂'
    exact congrArg _ heq
  | some z => cases z with
    | inl a' =>
      have he' : a₁ = a₂ • a' := by injection he
      obtain ⟨hv', heq⟩ := h (some a') hv he'
      refine ⟨hv', ?_⟩
      show (inl a₁' : Csum α β) = Csum.op (inl a₂') (inl a')
      exact congrArg _ heq
    | inr _ => cases he
    | invalid => cases he

@[rocq_alias cris.csum_local_update_r]
theorem local_update_r [CMRA α] [CMRA β] {b₁ b₂ b₁' b₂' : β}
    (h : (b₁, b₂) ~l~>₀ (b₁', b₂')) :
    ((inr (α := α) b₁, inr b₂) ~l~>₀ (inr b₁', inr b₂')) := by
  intro mz hv he; cases mz with
  | none =>
    have he' : b₁ = b₂ := by injection he
    obtain ⟨hv', heq⟩ := h none hv he'
    refine ⟨hv', ?_⟩
    show (inr b₁' : Csum α β) = inr b₂'
    exact congrArg _ heq
  | some z => cases z with
    | inr b' =>
      have he' : b₁ = b₂ • b' := by injection he
      obtain ⟨hv', heq⟩ := h (some b') hv he'
      refine ⟨hv', ?_⟩
      show (inr b₁' : Csum α β) = Csum.op (inr b₂') (inr b')
      exact congrArg _ heq
    | inl _ => cases he
    | invalid => cases he

@[rocq_alias cris.csum_map_cmra_morphism]
def cMap [CMRA α] [CMRA α'] [CMRA β] [CMRA β']
    (fa : α -D> α') (fb : β -D> β') : Csum α β -D> Csum α' β' where
  f := map fa fb
  valid {x} hv := by cases x with
    | inl a => exact fa.valid hv
    | inr b => exact fb.valid hv
    | invalid => exact hv
  pcore x := by
    cases x with
    | inl a =>
      show ((CMRA.pcore a).map inl).map (map fa fb) = (CMRA.pcore (fa a)).map inl
      rw [Option.map_map]
      show (CMRA.pcore a).map (inl ∘ ⇑fa) = _
      rw [show (CMRA.pcore a).map (inl ∘ ⇑fa) = ((CMRA.pcore a).map fa).map inl from
        (Option.map_map ..).symm, fa.pcore]
    | inr b =>
      show ((CMRA.pcore b).map inr).map (map fa fb) = (CMRA.pcore (fb b)).map inr
      rw [Option.map_map]
      show (CMRA.pcore b).map (inr ∘ ⇑fb) = _
      rw [show (CMRA.pcore b).map (inr ∘ ⇑fb) = ((CMRA.pcore b).map fb).map inr from
        (Option.map_map ..).symm, fb.pcore]
    | invalid => rfl
  op x y := by cases x <;> cases y <;>
    first
    | rfl
    | exact congrArg _ (fa.op _ _)
    | exact congrArg _ (fb.op _ _)

end Csum

end Iris.Discrete
