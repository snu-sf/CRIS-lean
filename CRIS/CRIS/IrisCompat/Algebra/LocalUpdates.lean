/-
Copyright (c) 2025 Сухарик. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Сухарик (@suhr), Mario Carneiro
-/
module

public import Iris.Algebra.LocalUpdates

public import CRIS.IrisCompat.Algebra.CMRA

@[expose] public section

namespace Iris.Discrete

/-! ## Local updates (setoid-free, non-step-indexed) -/

def LocalUpdate [CMRA α] (x y : α × α) : Prop :=
  ∀ mz, ✓ x.1 → x.1 = x.2 •? mz → ✓ y.1 ∧ y.1 = y.2 •? mz

infixr:50 " ~l~>₀ " => LocalUpdate

theorem localUpdate_iff [CMRA α] [ORA.Discrete α] {x y : α × α} :
    Iris.LocalUpdate x y ↔ LocalUpdate x y := Iris.LocalUpdate.discrete _ _ _ _

section localUpdate

variable [CMRA α]

theorem LocalUpdate.id (x : α × α) : x ~l~>₀ x := fun _ vx e => ⟨vx, e⟩

theorem LocalUpdate.exclusive [CMRA.Exclusive y] {x x' : α}
    (vx' : ✓ x') : (x, y) ~l~>₀ (x', x') := by
  intro mz vx e
  show ✓ x' ∧ x' = x' •? mz
  -- e : x = y •? mz; ✓ x; want mz = none
  have : ✓ (y •? mz) := e ▸ vx
  have hmz : mz = none := CMRA.exclusive_opM mz this
  rw [hmz]
  exact ⟨vx', rfl⟩

theorem LocalUpdate.op {x y z : α}
    (h : ✓ x → ✓ (z • x)) : (x, y) ~l~>₀ (z • x, z • y) := by
  intro mz vx e
  refine ⟨h vx, ?_⟩
  show z • x = (z • y) •? mz
  have he : x = y •? mz := e
  rw [he]
  show z • (y •? mz) = (z • y) •? mz
  rw [CMRA.op_opM_assoc]

theorem LocalUpdate.op_frame (x y x' y' yf : α)
    (h : (x, y) ~l~>₀ (x', y')) : (x, y • yf) ~l~>₀ (x', y' • yf) := by
  intro mz vx e
  show ✓ x' ∧ x' = (y' • yf) •? mz
  -- e : x = (y • yf) •? mz
  have he : x = (y • yf) •? mz := e
  have e' : x = y •? (some yf • mz) := by
    rw [he]
    rcases mz with _|w
    · show (y • yf) = y • yf; rfl
    · show (y • yf) • w = y • (yf • w); exact CMRA.assoc.symm
  obtain ⟨h1, h2⟩ := h (some yf • mz) vx e'
  refine ⟨h1, ?_⟩
  have h2' : x' = y' •? (some yf • mz) := h2
  rw [h2']
  rcases mz with _|w
  · show y' • yf = y' • yf; rfl
  · show y' • (yf • w) = (y' • yf) • w; exact CMRA.assoc

theorem LocalUpdate.cancel (x y z : α) [CMRA.Cancelable x] : (x • y, x • z) ~l~>₀ (y, z) := by
  intro mz vx e
  -- e : x • y = (x • z) •? mz
  -- We want ✓ y ∧ y = z •? mz
  refine ⟨CMRA.valid_op_right vx, ?_⟩
  match mz with
  | none =>
    show y = z
    have he : x • y = x • z := e
    exact CMRA.cancelable vx he
  | some w =>
    show y = z • w
    have he : x • y = (x • z) • w := e
    have e' : x • y = x • (z • w) := he.trans CMRA.assoc.symm
    exact CMRA.cancelable vx e'

theorem LocalUpdate.replace (x y : α) [CMRA.IdFree x] (h : ✓ y) : (x, x) ~l~>₀ (y, y) := by
  intro mz vx e
  match mz with
  | none =>
    show ✓ y ∧ y = y; exact ⟨h, rfl⟩
  | some z =>
    -- e : x = x • z, contradicts IdFree x
    exfalso
    exact CMRA.id_free_r z vx e.symm

theorem LocalUpdate.core_id (x y z : α) [CMRA.IsTotal α] [CMRA.CoreId y] (inc : y ≼ x) :
    (x, z) ~l~>₀ (x, z • y) := by
  intro mz vx e
  refine ⟨vx, ?_⟩
  -- e : x = z •? mz; want x = (z • y) •? mz
  -- x = x • y by core_id_extract
  have hx : x = x • y := CMRA.core_id_extract inc
  -- chain: x = x • y = (z •? mz) • y. Need to express this as (z • y) •? mz
  have : x = (z •? mz) • y := by rw [hx]; rw [show x = z •? mz from e]
  rw [this]
  match mz with
  | none =>
    show z • y = z • y; rfl
  | some w =>
    show (z • w) • y = (z • y) • w
    have h1 : (z • w) • y = z • (w • y) := CMRA.assoc.symm
    have h2 : z • (w • y) = z • (y • w) := by rw [show w • y = y • w from CMRA.comm]
    have h3 : z • (y • w) = (z • y) • w := CMRA.assoc
    rw [h1, h2, h3]

end localUpdate

section UCMRA

variable [UCMRA α]

theorem local_update_unital {x y x' y' : α} :
    (x, y) ~l~>₀ (x', y') ↔ ∀ z, ✓ x → x = y • z → (✓ x' ∧ x' = y' • z) where
  mp h z := fun vx e => h (some z) vx e
  mpr h mz vx e := by
    match mz with
    | none =>
      have e' : x = y • CMRA.unit := by
        show x = y • (CMRA.unit : α)
        rw [CMRA.unit_right_id]; exact e
      let ⟨h1, h2⟩ := h CMRA.unit vx e'
      refine ⟨h1, ?_⟩
      show x' = y'
      rw [h2, CMRA.unit_right_id]
    | some z => exact h z vx e

theorem cancel_local_update_unit (x y : α) [CMRA.Cancelable x] : (x • y, x) ~l~>₀ (y, CMRA.unit) := by
  -- (x • y, x • CMRA.unit) ~l~>₀ (y, CMRA.unit), and x = x • CMRA.unit
  have heq : x • CMRA.unit = x := CMRA.unit_right_id x
  intro mz vx e
  -- e : x • y = x •? mz; want ✓ y ∧ y = CMRA.unit •? mz
  refine ⟨CMRA.valid_op_right vx, ?_⟩
  match mz with
  | none =>
    show y = CMRA.unit
    -- e : x • y = x = x • CMRA.unit
    have : x • y = x • CMRA.unit := by rw [heq]; exact e
    exact CMRA.cancelable vx this
  | some w =>
    show y = CMRA.unit • w
    -- e : x • y = x • w
    have e' : x • y = x • w := e
    have := CMRA.cancelable vx e'
    rw [this]
    show w = CMRA.unit • w
    rw [CMRA.unit_left_id]

end UCMRA

section
variable [CMRA α] [CMRA β]

theorem LocalUpdate.prod {x y x' y' : α × β}
    (hl : (x.1, y.1) ~l~>₀ (x'.1, y'.1)) (hr : (x.2, y.2) ~l~>₀ (x'.2, y'.2)) :
    (x, y) ~l~>₀ (x', y') := by
  intro mz vx e
  match mz with
  | none =>
    have ⟨v₁, e₁⟩ := hl none vx.left (congrArg Prod.fst e)
    have ⟨v₂, e₂⟩ := hr none vx.right (congrArg Prod.snd e)
    refine ⟨⟨v₁, v₂⟩, ?_⟩
    show x' = y'
    cases x'; cases y'
    show (_, _) = (_, _)
    exact Prod.mk.injEq .. |>.mpr ⟨e₁, e₂⟩
  | some z =>
    have ⟨v₁, e₁⟩ := hl (some z.1) vx.left (congrArg Prod.fst e)
    have ⟨v₂, e₂⟩ := hr (some z.2) vx.right (congrArg Prod.snd e)
    refine ⟨⟨v₁, v₂⟩, ?_⟩
    show x' = y' • z
    cases x'; cases y'; cases z
    show (_, _) = (_, _)
    exact Prod.mk.injEq .. |>.mpr ⟨e₁, e₂⟩

end

section productHelpers
variable [CMRA α] [CMRA β]

theorem LocalUpdate.prod_2 (x y : α) {a b a' b' : β}
    (h : (a, b) ~l~>₀ (a', b')) :
    ((x, a), (y, b)) ~l~>₀ ((x, a'), (y, b')) := by
  intro mz hv e
  match mz with
  | none =>
    have ex : x = y := congrArg Prod.fst e
    have ey : a = b := congrArg Prod.snd e
    obtain ⟨hva', hea'⟩ := h none hv.2 ey
    refine ⟨⟨ex ▸ hv.1, hva'⟩, ?_⟩
    cases ex
    cases hea'
    rfl
  | some z =>
    have ex : x = y • z.1 := congrArg Prod.fst e
    have ey : a = b • z.2 := congrArg Prod.snd e
    obtain ⟨hva', hea'⟩ := h (some z.2) hv.2 ey
    refine ⟨⟨hv.1, hva'⟩, ?_⟩
    show (x, a') = (y • z.1, b' • z.2)
    exact Prod.mk.injEq .. |>.mpr ⟨ex, hea'⟩

end productHelpers

section optionHelpers
variable [CMRA α]

theorem LocalUpdate.option {a b a' b' : α} (h : (a, b) ~l~>₀ (a', b')) :
    (some a, some b) ~l~>₀ (some a', some b') := by
  intro mz hv e
  match mz with
  | none =>
    change some a = some b at e
    obtain ⟨hva', hea'⟩ := h none hv (Option.some.inj e)
    exact ⟨hva', congrArg some hea'⟩
  | some none =>
    change some a = some b at e
    obtain ⟨hva', hea'⟩ := h none hv (Option.some.inj e)
    exact ⟨hva', congrArg some hea'⟩
  | some (some z) =>
    change some a = some (b • z) at e
    obtain ⟨hva', hea'⟩ := h (some z) hv (Option.some.inj e)
    exact ⟨hva', congrArg some hea'⟩

end optionHelpers

end Iris.Discrete
