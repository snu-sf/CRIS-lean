/-
Copyright (c) 2025 Сухарик. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Сухарик (@suhr)
-/
module

public import CRIS.IrisCompat.Algebra.CMRA
public import Iris.Algebra.Updates

@[expose] public section

namespace Iris.Discrete

open Iris.Discrete.CMRA

/-! ## Frame-preserving updates (setoid-free, non-step-indexed) -/

def UpdateP [CMRA α] (x : α) (P : α → Prop) := ∀ mz,
  ✓ (x •? mz) → ∃ y, P y ∧ ✓ (y •? mz)
infixr:50 " ~~>:₀ " => UpdateP

def Update [CMRA α] (x y : α) := ∀ mz,
  ✓ (x •? mz) → ✓ (y •? mz)
infixr:50 " ~~>₀ " => Update

theorem update_iff [CMRA α] [ORA.Discrete α] {x y : α} : Iris.Update x y ↔ Update x y :=
  Iris.Update.discrete

theorem updateP_iff [CMRA α] [ORA.Discrete α] {x : α} {P : α → Prop} :
    Iris.UpdateP x P ↔ UpdateP x P := Iris.UpdateP.discrete

section updates

variable [CMRA α] [CMRA β]

theorem Update.of_updateP {x y : α} (h : x ~~>:₀ (y = ·)) : x ~~>₀ y :=
  fun mz v => let ⟨_, e, v⟩ := (h mz v); e ▸ v

theorem UpdateP.of_update {x y : α} (h : x ~~>₀ y) : x ~~>:₀ (y = ·) :=
  fun mz v => ⟨y, rfl, h mz v⟩

theorem UpdateP.id {P : α → Prop} {x} (h : P x) : x ~~>:₀ P :=
  fun _ v => ⟨x, h, v⟩

theorem Update.id {x : α} : x ~~>₀ x := fun _ h => h

theorem Update.trans {x y z : α} (uxy : x ~~>₀ y) (uyz : y ~~>₀ z) : x ~~>₀ z :=
  fun mz v => uyz mz (uxy mz v)

theorem UpdateP.trans {x : α} {P Q} (ux : x ~~>:₀ P) (upq : ∀ y, P y → y ~~>:₀ Q) : x ~~>:₀ Q :=
  fun mz v => let ⟨y, py, vy⟩ := ux mz v; upq y py mz vy

theorem Update.transP {x y : α} {Q} (uxy : x ~~>₀ y) (uyq : y ~~>:₀ Q) : x ~~>:₀ Q :=
  fun mz v => uyq mz (uxy mz v)

theorem UpdateP.weaken {x : α} {P Q} (uxp : x ~~>:₀ P) (pq : ∀ y, P y → Q y) : x ~~>:₀ Q :=
  fun mz v => let ⟨y, py, vy⟩ := uxp mz v; ⟨y, pq y py, vy⟩

instance [CMRA α] : Trans (Update (α := α)) Update Update where
  trans := Update.trans

instance [CMRA α] : Trans (Update (α := α)) UpdateP UpdateP where
  trans := Update.transP

theorem UpdateP.op {P Q R : α → Prop} {x y : α}
    (uxp : x ~~>:₀ P) (uyq : y ~~>:₀ Q) (pqr : ∀ z w, P z → Q w → R (z • w)) : x • y ~~>:₀ R := by
  intro mz v
  -- v : ✓ ((x • y) •? mz) ⇒ ✓ (y •? some (x •? mz))
  have e1 : (x • y) •? mz = y •? some (x •? mz) := by
    rcases mz with _|z
    · show x • y = y • x; exact CMRA.comm
    · show (x • y) • z = y • (x • z)
      have : (x • y) • z = y • (x • z) := by
        rw [show x • y = y • x from CMRA.comm, ← CMRA.assoc]
      exact this
  rw [e1] at v
  obtain ⟨w, pw, vw⟩ := uyq (some (x •? mz)) v
  -- vw : ✓ (w •? some (x •? mz)) = ✓ (w • (x •? mz))
  have e2 : w •? some (x •? mz) = x •? some (w •? mz) := by
    rcases mz with _|z
    · show w • x = x • w; exact CMRA.comm
    · show w • (x • z) = x • (w • z)
      have h1 : w • (x • z) = (w • x) • z := CMRA.assoc
      have h2 : (w • x) • z = (x • w) • z := by rw [show w • x = x • w from CMRA.comm]
      have h3 : (x • w) • z = x • (w • z) := CMRA.assoc.symm
      rw [h1, h2, h3]
  rw [e2] at vw
  obtain ⟨z, pz, vz⟩ := uxp (some (w •? mz)) vw
  refine ⟨z • w, pqr z w pz pw, ?_⟩
  have e3 : (z • w) •? mz = z •? some (w •? mz) := by
    rcases mz with _|y'
    · show z • w = z • w; rfl
    · show (z • w) • y' = z • (w • y')
      exact CMRA.assoc.symm
  rw [e3]
  exact vz

theorem UpdateP.op' {P Q : α → Prop} {x y : α} (uxp : x ~~>:₀ P) (uyq : y ~~>:₀ Q) :
    (x • y : α) ~~>:₀ λ t ↦ ∃ z w, t = (z • w : α) ∧ P z ∧ Q w :=
  .op uxp uyq fun z w pz qw => ⟨z, w, rfl, pz, qw⟩

theorem Update.op {x₁ x₂ y₁ y₂ : α} (xy₁ : x₁ ~~>₀ y₁) (xy₂ : x₂ ~~>₀ y₂) : x₁ • x₂ ~~>₀ y₁ • y₂ :=
  .of_updateP <| .op (.of_update xy₁) (.of_update xy₂) fun _ _ ez ew => ez ▸ ew ▸ rfl

theorem Update.exclusive {x y : α} [CMRA.Exclusive x] (vy : ✓ y) : x ~~>₀ y := by
  intro mz hv
  have : mz = none := exclusive_opM mz hv
  rw [this]; exact vy

theorem Update.included {x y : α} : x ≼ y → y ~~>₀ x := by
  rintro ⟨z, hz⟩ mz v
  match mz with
  | none =>
    show ✓ x
    have hv : ✓ y := v
    rw [hz] at hv
    exact valid_op_left hv
  | some w =>
    show ✓ x • w
    have hv : ✓ y • w := v
    rw [hz] at hv
    -- hv : ✓ (x • z) • w
    -- Want: ✓ x • w
    -- (x • z) • w = (x • w) • z (using comm and assoc)
    have e : (x • z) • w = (x • w) • z := by
      have h1 : (x • z) • w = x • (z • w) := CMRA.assoc.symm
      have h2 : x • (z • w) = x • (w • z) := by rw [show z • w = w • z from CMRA.comm]
      have h3 : x • (w • z) = (x • w) • z := CMRA.assoc
      rw [h1, h2, h3]
    rw [e] at hv
    exact valid_op_left hv

/-! ## Product -/
theorem UpdateP.prod {P : α → Prop} {Q : β → Prop} {R : α × β → Prop} {x : α × β}
    (uxp : x.fst ~~>:₀ P) (uxq : x.snd ~~>:₀ Q) (pq : ∀ a b, P a → Q b → R (a, b)) :
    x ~~>:₀ R := by
  intro mz v
  match mz with
  | none =>
    have ⟨y₁, py, vy₁⟩ := uxp none v.1
    have ⟨y₂, qy, vy₂⟩ := uxq none v.2
    exact ⟨(y₁, y₂), pq y₁ y₂ py qy, ⟨vy₁, vy₂⟩⟩
  | some z =>
    have ⟨y₁, py, vy₁⟩ := uxp (some z.fst) v.1
    have ⟨y₂, qy, vy₂⟩ := uxq (some z.snd) v.2
    exact ⟨(y₁, y₂), pq y₁ y₂ py qy, ⟨vy₁, vy₂⟩⟩

theorem UpdateP.prod' (P : α → Prop) (Q : β → Prop) (x : α × β)
    (uxp : x.fst ~~>:₀ P) (uxq : x.snd ~~>:₀ Q) : x ~~>:₀ λ y ↦ P y.fst ∧ Q y.snd :=
  .prod uxp uxq fun _ _ px qy => ⟨px, qy⟩

theorem Update.prod {x y : α × β} (uxy₁ : x.fst ~~>₀ y.fst) (uxy₂ : x.snd ~~>₀ y.snd) : x ~~>₀ y :=
  .of_updateP <| .prod (.of_update uxy₁) (.of_update uxy₂) fun _ _ ya yb => Prod.ext ya yb

/-! ## Option -/
theorem UpdateP.option {P : α → Prop} {Q : Option α → Prop} {x : α}
    (uxp : x ~~>:₀ P) (pq : ∀ y, P y → Q (some y)) : some x ~~>:₀ Q := by
  intro mz v
  match mz with
  | none =>
    let ⟨w, pw, vw⟩ := uxp none v
    exact ⟨some w, pq w pw, vw⟩
  | some none =>
    let ⟨w, pw, vw⟩ := uxp none v
    exact ⟨some w, pq w pw, vw⟩
  | some (some z) =>
    let ⟨w, pw, vw⟩ := uxp (some z) v
    exact ⟨some w, pq w pw, vw⟩

theorem Update.option (x y : α) (uxy : x ~~>₀ y) : some x ~~>₀ some y :=
  .of_updateP <| .option (.of_update uxy) fun _ => congrArg some

end updates

end Iris.Discrete
