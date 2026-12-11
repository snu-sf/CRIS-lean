/-
Copyright (c) 2026 Iris-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.Auth
public import CRIS.IrisCompat.Algebra.MaxPrefixList
public import CRIS.IrisCompat.Algebra.ProofModeClasses
public import CRIS.IrisCompat.Algebra.Updates

meta import Iris.Std.RocqPorting

@[expose] public section

namespace Iris.Discrete

open Iris.Discrete.CMRA

noncomputable section

namespace MonoList

private theorem op_rearrange [CMRA α] (x y z w : α) :
    (x • y) • (z • w) = (x • z) • (y • w) := by
  calc
    (x • y) • (z • w) = x • (y • (z • w)) := CMRA.assoc.symm
    _ = x • ((y • z) • w) := by rw [CMRA.assoc (x := y) (y := z) (z := w)]
    _ = x • ((z • y) • w) := by rw [CMRA.comm (x := y) (y := z)]
    _ = x • (z • (y • w)) := by rw [← CMRA.assoc (x := z) (y := y) (z := w)]
    _ = (x • z) • (y • w) := CMRA.assoc

@[rocq_alias cris.mono_listR]
abbrev MonoList (F : Type _) [UFraction F] (α : Type _) : Type _ :=
  Auth F (MaxPrefixList α)

@[rocq_alias cris.mono_listUR]
abbrev MonoListUR (F : Type _) [UFraction F] (α : Type _) : Type _ :=
  Auth F (MaxPrefixList α)

variable {F : Type _} [UFraction F]

@[rocq_alias cris.mono_list_auth]
def auth (dq : DFrac F) (l : List α) : MonoList F α :=
  (●{dq} (MaxPrefixList.toMaxPrefixList l)) • ◯ (MaxPrefixList.toMaxPrefixList l)

@[rocq_alias cris.mono_list_lb]
def lb (l : List α) : MonoList F α :=
  ◯ (MaxPrefixList.toMaxPrefixList l)

scoped notation "●ML{" dq "} " l => MonoList.auth dq l
scoped notation "◯ML " l => MonoList.lb l

@[rocq_alias cris.mono_list_lb_core_id]
instance lb_core_id (l : List α) : CoreId (lb (F := F) l) := by
  unfold lb
  infer_instance

@[rocq_alias cris.mono_list_auth_core_id]
instance auth_discard_core_id (l : List α) : CoreId (auth (F := F) DFrac.discard l) := by
  unfold auth
  infer_instance

@[rocq_alias cris.mono_list_auth_dfrac_op]
theorem auth_dfrac_op (dq₁ dq₂ : DFrac F) (l : List α) :
    auth (dq₁ • dq₂) l = auth (F := F) dq₁ l • auth dq₂ l := by
  let a : MaxPrefixList α := MaxPrefixList.toMaxPrefixList l
  let A₁ : MonoList F α := ●{dq₁} a
  let A₂ : MonoList F α := ●{dq₂} a
  let A₁₂ : MonoList F α := ●{dq₁ • dq₂} a
  let B : MonoList F α := ◯ a
  change A₁₂ • B = (A₁ • B) • (A₂ • B)
  calc
    A₁₂ • B = (A₁ • A₂) • B := by rw [← Auth.auth_dfrac_op]
    _ = (A₁ • A₂) • (B • B) := by rw [← (CMRA.core_id_dup B : B = B • B)]
    _ = (A₁ • B) • (A₂ • B) := op_rearrange A₁ A₂ B B

@[rocq_alias cris.mono_list_lb_op_l]
theorem lb_op_l {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    lb (F := F) l₁ • lb l₂ = lb l₂ := by
  unfold lb
  rw [← Auth.frag_op]
  rw [MaxPrefixList.toMaxPrefixList_op_eq h]

@[rocq_alias cris.mono_list_lb_op_r]
theorem lb_op_r {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    lb (F := F) l₂ • lb l₁ = lb l₂ := by
  rw [CMRA.comm (x := lb l₂) (y := lb l₁)]
  exact lb_op_l h

@[rocq_alias cris.mono_list_auth_lb_op]
theorem auth_lb_op (dq : DFrac F) (l : List α) :
    auth dq l = auth (F := F) dq l • lb l := by
  let A : MonoList F α := ●{dq} (MaxPrefixList.toMaxPrefixList l)
  let B : MonoList F α := ◯ (MaxPrefixList.toMaxPrefixList l)
  change A • B = (A • B) • B
  calc
    A • B = A • (B • B) := by rw [← (CMRA.core_id_dup B : B = B • B)]
    _ = (A • B) • B := CMRA.assoc

set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.mono_list_auth_dfrac_is_op]
instance auth_dfrac_is_op (dq dq₁ dq₂ : DFrac F) (l : List α) [hd : Iris.IsOp d dq dq₁ dq₂] :
    Iris.IsOp d (auth (F := F) dq l) (auth dq₁ l) (auth dq₂ l) where
  is_op := by
    rw [hd.is_op, auth_dfrac_op]

@[rocq_alias cris.mono_list_auth_dfrac_valid]
theorem auth_dfrac_valid (dq : DFrac F) (l : List α) :
    ✓ auth (F := F) dq l ↔ ✓ dq := by
  unfold auth
  rw [Auth.both_dfrac_valid]
  exact ⟨fun h => h.1, fun hdq => ⟨hdq, CMRA.inc_refl _,
    MaxPrefixList.toMaxPrefixList_valid l⟩⟩

@[rocq_alias cris.mono_list_auth_valid]
theorem auth_valid (l : List α) : ✓ (auth (DFrac.own (1 : F)) l) :=
  (auth_dfrac_valid (DFrac.own (1 : F)) l).mpr DFrac.valid_own_one

@[rocq_alias cris.mono_list_auth_dfrac_op_valid]
theorem auth_dfrac_op_valid (dq₁ dq₂ : DFrac F) (l₁ l₂ : List α) :
    ✓ (auth dq₁ l₁ • auth dq₂ l₂) ↔ ✓ (dq₁ • dq₂) ∧ l₁ = l₂ := by
  constructor
  · intro hv
    let a₁ : MaxPrefixList α := MaxPrefixList.toMaxPrefixList l₁
    let a₂ : MaxPrefixList α := MaxPrefixList.toMaxPrefixList l₂
    let A₁ : MonoList F α := ●{dq₁} a₁
    let A₂ : MonoList F α := ●{dq₂} a₂
    let B₁ : MonoList F α := ◯ a₁
    let B₂ : MonoList F α := ◯ a₂
    have hvpack : ✓ ((A₁ • A₂) • (B₁ • B₂)) := by
      rw [← op_rearrange A₁ B₁ A₂ B₂]
      simpa [auth, a₁, a₂, A₁, A₂, B₁, B₂] using hv
    have hv' : ✓ ((●{dq₁} (MaxPrefixList.toMaxPrefixList l₁) : MonoList F α) •
        ●{dq₂} (MaxPrefixList.toMaxPrefixList l₂)) := by
      simpa [a₁, a₂, A₁, A₂] using (CMRA.valid_op_left hvpack)
    have h := (Auth.auth_dfrac_op_valid (F := F) (A := MaxPrefixList α)
      (dq1 := dq₁) (dq2 := dq₂) (a1 := MaxPrefixList.toMaxPrefixList l₁)
      (a2 := MaxPrefixList.toMaxPrefixList l₂)).mp hv'
    have heq : MaxPrefixList.toMaxPrefixList l₁ = MaxPrefixList.toMaxPrefixList l₂ := h.2.1
    exact ⟨h.1, Iris.MaxPrefixList.toMaxPrefixList_inj (α := Carrier α) heq⟩
  · rintro ⟨hdq, rfl⟩
    rw [← auth_dfrac_op]
    exact (auth_dfrac_valid (dq₁ • dq₂) l₁).mpr hdq

@[rocq_alias cris.mono_list_auth_op_valid]
theorem auth_op_valid (l₁ l₂ : List α) :
    ✓ (auth (DFrac.own (1 : F)) l₁ • auth (DFrac.own (1 : F)) l₂) ↔ False := by
  rw [auth_dfrac_op_valid]
  constructor
  · intro h
    exact CMRA.exclusive_l (x := DFrac.own (1 : F)) (DFrac.own (1 : F)) h.1
  · exact False.elim

@[rocq_alias cris.mono_list_auth_dfrac_op_valid_L]
theorem auth_dfrac_op_valid_L (dq₁ dq₂ : DFrac F) (l₁ l₂ : List α) :
    ✓ (auth dq₁ l₁ • auth dq₂ l₂) ↔ ✓ (dq₁ • dq₂) ∧ l₁ = l₂ :=
  auth_dfrac_op_valid dq₁ dq₂ l₁ l₂

@[rocq_alias cris.mono_list_both_dfrac_valid]
theorem both_dfrac_valid (dq : DFrac F) (l₁ l₂ : List α) :
    ✓ (auth dq l₁ • lb l₂) ↔ ✓ dq ∧ l₂ <+: l₁ := by
  let a : MaxPrefixList α := MaxPrefixList.toMaxPrefixList l₁
  let b : MaxPrefixList α := MaxPrefixList.toMaxPrefixList l₂
  constructor
  · intro hv
    have hv' : ✓ ((●{dq} a : MonoList F α) •
        (◯ (a • b : MaxPrefixList α) : MonoList F α)) := by
      simpa [auth, lb, a, b, CMRA.assoc, Auth.frag_op] using hv
    have h := (Auth.both_dfrac_valid (F := F) (A := MaxPrefixList α)
      (dq := dq) (a := a) (b := a • b)).mp hv'
    have hbinc : b ≼ a := CMRA.Included.trans (CMRA.inc_op_right a b) h.2.1
    exact ⟨h.1, (MaxPrefixList.toMaxPrefixList_included l₂ l₁).mp hbinc⟩
  · rintro ⟨hdq, hpref⟩
    have hinc : (a • b : MaxPrefixList α) ≼ a := by
      have heq : a • b = a := MaxPrefixList.toMaxPrefixList_op_l hpref
      rw [heq]
    have hv' : ✓ ((●{dq} a : MonoList F α) •
        (◯ (a • b : MaxPrefixList α) : MonoList F α)) :=
      (Auth.both_dfrac_valid (F := F) (A := MaxPrefixList α)).mpr
        ⟨hdq, hinc, MaxPrefixList.toMaxPrefixList_valid l₁⟩
    simpa [auth, lb, a, b, CMRA.assoc, Auth.frag_op] using hv'

@[rocq_alias cris.mono_list_both_valid]
theorem both_valid (l₁ l₂ : List α) :
    ✓ (auth (DFrac.own (1 : F)) l₁ • lb l₂) ↔ l₂ <+: l₁ := by
  rw [both_dfrac_valid]
  exact ⟨fun h => h.2, fun h => ⟨DFrac.valid_own_one, h⟩⟩

@[rocq_alias cris.mono_list_both_dfrac_valid_L]
theorem both_dfrac_valid_L (dq : DFrac F) (l₁ l₂ : List α) :
    ✓ (auth dq l₁ • lb l₂) ↔ ✓ dq ∧ l₂ <+: l₁ :=
  both_dfrac_valid dq l₁ l₂

@[rocq_alias cris.mono_list_both_valid_L]
theorem both_valid_L (l₁ l₂ : List α) :
    ✓ (auth (DFrac.own (1 : F)) l₁ • lb l₂) ↔ l₂ <+: l₁ :=
  both_valid l₁ l₂

@[rocq_alias cris.mono_list_lb_op_valid]
theorem lb_op_valid (l₁ l₂ : List α) :
    ✓ (lb l₁ • lb l₂ : MonoList F α) ↔ l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  unfold lb
  rw [← Auth.frag_op, Auth.frag_valid]
  exact MaxPrefixList.toMaxPrefixList_op_valid l₁ l₂

@[rocq_alias cris.mono_list_lb_op_valid_L]
theorem lb_op_valid_L (l₁ l₂ : List α) :
    ✓ (lb l₁ • lb l₂ : MonoList F α) ↔ l₁ <+: l₂ ∨ l₂ <+: l₁ :=
  lb_op_valid l₁ l₂

@[rocq_alias cris.mono_list_lb_op_valid_1_L]
theorem lb_op_valid_1_L (l₁ l₂ : List α) :
    ✓ (lb l₁ • lb l₂ : MonoList F α) → l₁ <+: l₂ ∨ l₂ <+: l₁ :=
  (lb_op_valid_L l₁ l₂).mp

@[rocq_alias cris.mono_list_lb_op_valid_2_L]
theorem lb_op_valid_2_L (l₁ l₂ : List α) :
    l₁ <+: l₂ ∨ l₂ <+: l₁ → ✓ (lb l₁ • lb l₂ : MonoList F α) :=
  (lb_op_valid_L l₁ l₂).mpr

@[rocq_alias cris.mono_list_lb_mono]
theorem lb_mono {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    lb (F := F) l₁ ≼ lb l₂ :=
  Auth.frag_inc_of_inc (F := F) ((MaxPrefixList.toMaxPrefixList_included l₁ l₂).mpr h)

@[rocq_alias cris.mono_list_included]
theorem included (dq : DFrac F) (l : List α) : lb (F := F) l ≼ auth dq l :=
  CMRA.inc_op_right _ _

@[rocq_alias cris.mono_list_update]
theorem update {l₁ : List α} (l₂ : List α) (h : l₁ <+: l₂) :
    auth (DFrac.own (1 : F)) l₁ ~~>₀ auth (DFrac.own (1 : F)) l₂ :=
  Auth.auth_update (F := F) (MaxPrefixList.local_update h)

end MonoList

end

end Iris.Discrete
