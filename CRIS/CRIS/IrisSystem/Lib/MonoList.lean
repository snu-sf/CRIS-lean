/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.CMRA
public import CRIS.IrisCompat.Algebra.Frac
public import CRIS.IrisCompat.Algebra.QpFrac
public import CRIS.IrisCompat.Algebra.DFrac
public import CRIS.IrisCompat.Algebra.Auth
public import CRIS.IrisCompat.Algebra.MaxPrefixList
public import CRIS.IrisCompat.Algebra.Lib.MonoList
public import CRIS.IrisCompat.Algebra.Updates
public import Iris.BI.Lib.Fractional
public import CRIS.IrisSystem.IProp
public import CRIS.IrisSystem.Own
public import CRIS.IrisSystem.SProp
public import CRIS.IrisSystem.BaseLogic.Derived
public import CRIS.IrisSystem.BaseLogic.Bi
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Monotone list (CRIS port)

Lean port of `theories/iris_system/lib/mono_list.v`.  The implementation
follows that CRIS baseline directly, using the corresponding fully ported
`Iris.Algebra.MaxPrefixList` and `Iris.Algebra.Lib.MonoList` infrastructure.

This file ports:
* `mono_listG A Σ` — the typeclass.
* `mono_list_auth_own γ q l`, `mono_list_lb_own γ l`,
  `mono_list_idx_own γ i a` — the three assertions.
* The agreement, inclusion, allocation, and append-only update rules.
* The HRA lifting and syntactic-sProp reduction instances.

**Note:** The fractional carrier matches the Coq baseline: `Qp` (positive
rationals), wired through the `UFraction` typeclass. -/

namespace CRIS

open Iris hiding Qp DFrac Agree
open Iris.Discrete Iris.Std BI Iris.Discrete.CMRA Iris.ProofMode Iris.Discrete.MonoList

noncomputable section

universe g

/-! `A` lives one universe below the ghost-state environment.  The internal
camera therefore stores `ULift A`; all public assertions continue to expose
ordinary `List A`, exactly as in the Rocq interface. -/

def monoListLift {A : Type g} (l : List A) : List (ULift.{g+1,g} A) :=
  l.map (fun a ↦ ULift.up a)

theorem monoListLift_injective {A : Type g} :
    Function.Injective (monoListLift (A := A)) := by
  intro l₁ l₂ h
  have h' := congrArg (List.map (fun a : ULift.{g+1,g} A ↦ a.down)) h
  simpa [monoListLift, Function.comp_def] using h'

theorem monoListLift_prefix_iff {A : Type g} {l₁ l₂ : List A} :
    monoListLift l₁ <+: monoListLift l₂ ↔ l₁ <+: l₂ := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h
    have ht' := congrArg (List.map (fun a : ULift.{g+1,g} A ↦ a.down)) ht
    refine ⟨t.map (fun a ↦ a.down), ?_⟩
    simpa [monoListLift, Function.comp_def] using ht'
  · intro h
    obtain ⟨t, rfl⟩ := h
    exact ⟨monoListLift t, by simp [monoListLift]⟩

/-- The CMRA we need: `Iris.Discrete.MonoList.MonoList Qp (ULift A)`. -/
@[rocq_alias cris.mono_listG]
class mono_listG (A : Type g) («Σ» : GRA.{g+1}) where
  mono_list_inG : inG (Iris.Discrete.MonoList.MonoList Qp (ULift.{g+1,g} A)) «Σ»

attribute [reducible, instance] mono_listG.mono_list_inG

/-- The pre-allocated GRA singleton for `mono_list`. -/
@[implicit_reducible, rocq_alias «mono_listΣ»]
def «mono_listΣ» (A : Type g) : GRA.{g+1} where
  len := 1
  lookup _ := ⟨Iris.Discrete.MonoList.MonoList Qp (ULift.{g+1,g} A), inferInstance⟩

@[rocq_alias «subG_mono_listΣ»]
noncomputable instance «subG_mono_listΣ» («Σ» : GRA.{g+1}) (A : Type g)
    [h : subG («mono_listΣ» A) «Σ»] : mono_listG A «Σ» where
  mono_list_inG := by
    obtain ⟨j, hd⟩ := h.subG_in ⟨0, Nat.zero_lt_one⟩
    refine { inG_id := j, inG_prf := ?_, inG_heq := ?_ }
    · exact (congrArg DRA.RA hd).symm
    · have hcmra : ∀ {d d' : DRA.{g+1}}, d = d' → HEq d.cmra d'.cmra := by
        intros d d' h; cases h; rfl
      exact (hcmra hd).symm

-- The Rocq baseline makes `mono_listΣ` globally opaque after proving the
-- singleton-subG instance above.
attribute [irreducible] «mono_listΣ»

/-- Unsealed body of fractional authoritative ownership. -/
@[rocq_alias mono_list_auth_own_def]
def mono_list_auth_own_def {A : Type g} {«Σ» : GRA.{g+1}} [mono_listG A «Σ»]
    (γ : GName) (q : Qp) (l : List A) : iProp «Σ» :=
  own γ (Iris.Discrete.MonoList.auth (F := Qp) (DFrac.own q) (monoListLift l))

@[rocq_alias mono_list_auth_own_aux]
noncomputable opaque mono_list_auth_own_aux : Iris.Std.Seal (@mono_list_auth_own_def) :=
  ⟨@mono_list_auth_own_def, rfl⟩

/-- Fractional authoritative ownership of `l`, sealed as in Rocq. -/
@[rocq_alias cris.mono_list_auth_own]
noncomputable def mono_list_auth_own :=
  @Iris.Std.«unseal» _ (@mono_list_auth_own_def) mono_list_auth_own_aux

@[rocq_alias mono_list_auth_own_unseal]
def mono_list_auth_own_unseal : @mono_list_auth_own = @mono_list_auth_own_def :=
  Iris.Std.seal_eq mono_list_auth_own_aux

/-- Unsealed body of the persistent lower-bound assertion. -/
@[rocq_alias mono_list_lb_own_def]
def mono_list_lb_own_def {A : Type g} {«Σ» : GRA.{g+1}} [mono_listG A «Σ»]
    (γ : GName) (l : List A) : iProp «Σ» :=
  own γ (Iris.Discrete.MonoList.lb (F := Qp) (monoListLift l))

@[rocq_alias mono_list_lb_own_aux]
noncomputable opaque mono_list_lb_own_aux : Iris.Std.Seal (@mono_list_lb_own_def) :=
  ⟨@mono_list_lb_own_def, rfl⟩

/-- Persistent lower-bound that the authoritative list extends `l`, sealed as in Rocq. -/
@[rocq_alias cris.mono_list_lb_own]
noncomputable def mono_list_lb_own :=
  @Iris.Std.«unseal» _ (@mono_list_lb_own_def) mono_list_lb_own_aux

@[rocq_alias mono_list_lb_own_unseal]
def mono_list_lb_own_unseal : @mono_list_lb_own = @mono_list_lb_own_def :=
  Iris.Std.seal_eq mono_list_lb_own_aux

/-- Persistent witness that index `i` of the authoritative list is `a`. -/
@[rocq_alias cris.mono_list_idx_own]
def mono_list_idx_own {A : Type g} {«Σ» : GRA.{g+1}} [mono_listG A «Σ»]
    (γ : GName) (i : Nat) (a : A) : iProp «Σ» :=
  iprop(∃ l : List A, ⌜l[i]? = some a⌝ ∗ mono_list_lb_own γ l)

section lemmas

variable {A : Type g} {«Σ» : GRA.{g+1}} [mono_listG A «Σ»]

/-- Two authoritative ownerships agree on the value (sep-form). -/
theorem mono_list_auth_own_agree_sep (γ : GName) (q₁ q₂ : Qp) (l₁ l₂ : List A) :
    (iprop(mono_list_auth_own γ q₁ l₁ ∗ mono_list_auth_own γ q₂ l₂ : iProp «Σ»)) ⊢
      iprop(⌜✓ ((DFrac.own q₁ : DFrac Qp) • DFrac.own q₂) ∧ l₁ = l₂⌝) := by
  rw [mono_list_auth_own_unseal]
  unfold mono_list_auth_own_def
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») γ
      (Iris.Discrete.MonoList.auth (DFrac.own q₁) (monoListLift l₁))
      (Iris.Discrete.MonoList.auth (DFrac.own q₂) (monoListLift l₂))) ?_
  apply pure_mono
  intro h
  have h' := (Iris.Discrete.MonoList.auth_dfrac_op_valid_L _ _ _ _).mp h
  exact ⟨h'.1, monoListLift_injective h'.2⟩

/-- Two authoritative ownerships agree on the value. -/
@[rocq_alias cris.mono_list_auth_own_agree]
theorem mono_list_auth_own_agree (γ : GName) (q₁ q₂ : Qp) (l₁ l₂ : List A) :
    ⊢@{iProp «Σ»} iprop(mono_list_auth_own γ q₁ l₁ -∗ mono_list_auth_own γ q₂ l₂ -∗
      ⌜✓ ((DFrac.own q₁ : DFrac Qp) • DFrac.own q₂) ∧ l₁ = l₂⌝) := by
  iintro H1 H2
  iapply (mono_list_auth_own_agree_sep γ q₁ q₂ l₁ l₂)
  isplitl [H1]
  · iexact H1
  · iexact H2

/-- Two full-fraction authoritative ownerships are inconsistent (sep-form). -/
theorem mono_list_auth_own_exclusive_sep (γ : GName) (l₁ l₂ : List A) :
    (iprop(mono_list_auth_own γ (1 : Qp) l₁ ∗ mono_list_auth_own γ (1 : Qp) l₂ :
            iProp «Σ»)) ⊢
      iprop(False) := by
  refine BIBase.Entails.trans (mono_list_auth_own_agree_sep γ 1 1 l₁ l₂) ?_
  apply pure_mono
  intro h
  exact Discrete.CMRA.exclusive_l (Discrete.DFrac.own (1 : Qp)) h.1

/-- Two full-fraction authoritative ownerships are inconsistent. -/
@[rocq_alias cris.mono_list_auth_own_exclusive]
theorem mono_list_auth_own_exclusive (γ : GName) (l₁ l₂ : List A) :
    ⊢@{iProp «Σ»} iprop(mono_list_auth_own γ (1 : Qp) l₁ -∗
      mono_list_auth_own γ (1 : Qp) l₂ -∗ False) := by
  iintro H1 H2
  iapply (mono_list_auth_own_exclusive_sep γ l₁ l₂)
  isplitl [H1]
  · iexact H1
  · iexact H2

/-- Auth + lower-bound: validity implies prefix relation (sep-form). -/
theorem mono_list_auth_lb_valid_sep (γ : GName) (q : Qp) (l₁ l₂ : List A) :
    (iprop(mono_list_auth_own γ q l₁ ∗ mono_list_lb_own γ l₂ : iProp «Σ»)) ⊢
      iprop(⌜✓ (DFrac.own q : DFrac Qp) ∧ l₂ <+: l₁⌝) := by
  rw [mono_list_auth_own_unseal, mono_list_lb_own_unseal]
  unfold mono_list_auth_own_def mono_list_lb_own_def
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») γ
      (Iris.Discrete.MonoList.auth (DFrac.own q) (monoListLift l₁))
      (Iris.Discrete.MonoList.lb (monoListLift l₂))) ?_
  apply pure_mono
  intro h
  have h' := (Iris.Discrete.MonoList.both_dfrac_valid_L _ _ _).mp h
  exact ⟨h'.1, monoListLift_prefix_iff.mp h'.2⟩

/-- Auth + lower-bound: validity implies prefix relation. -/
@[rocq_alias mono_list_auth_lb_valid]
theorem mono_list_auth_lb_valid (γ : GName) (q : Qp) (l₁ l₂ : List A) :
    ⊢@{iProp «Σ»} iprop(mono_list_auth_own γ q l₁ -∗ mono_list_lb_own γ l₂ -∗
      ⌜✓ (DFrac.own q : DFrac Qp) ∧ l₂ <+: l₁⌝) := by
  iintro Hauth Hlb
  iapply (mono_list_auth_lb_valid_sep γ q l₁ l₂)
  isplitl [Hauth]
  · iexact Hauth
  · iexact Hlb

/-- Two lower-bounds: prefix relation in either direction (sep-form). -/
theorem mono_list_lb_valid_sep (γ : GName) (l₁ l₂ : List A) :
    (iprop(mono_list_lb_own γ l₁ ∗ mono_list_lb_own γ l₂ : iProp «Σ»)) ⊢
      iprop(⌜l₁ <+: l₂ ∨ l₂ <+: l₁⌝) := by
  rw [mono_list_lb_own_unseal]
  unfold mono_list_lb_own_def
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») γ
      (Iris.Discrete.MonoList.lb (monoListLift l₁)) (Iris.Discrete.MonoList.lb (monoListLift l₂))) ?_
  apply pure_mono
  intro h
  rcases (Iris.Discrete.MonoList.lb_op_valid_L (monoListLift l₁) (monoListLift l₂)).mp h with h | h
  · exact Or.inl (monoListLift_prefix_iff.mp h)
  · exact Or.inr (monoListLift_prefix_iff.mp h)

/-- Two lower-bounds: prefix relation in either direction. -/
@[rocq_alias mono_list_lb_valid]
theorem mono_list_lb_valid (γ : GName) (l₁ l₂ : List A) :
    ⊢@{iProp «Σ»} iprop(mono_list_lb_own γ l₁ -∗ mono_list_lb_own γ l₂ -∗
      ⌜l₁ <+: l₂ ∨ l₂ <+: l₁⌝) := by
  iintro H1 H2
  iapply (mono_list_lb_valid_sep γ l₁ l₂)
  isplitl [H1]
  · iexact H1
  · iexact H2

/-- The lower-bound can be derived from the authoritative ownership. -/
@[rocq_alias cris.mono_list_lb_own_get]
theorem mono_list_lb_own_get (γ : GName) (q : Qp) (l : List A) :
    (mono_list_auth_own («Σ» := «Σ») γ q l : iProp «Σ») ⊢ mono_list_lb_own γ l := by
  rw [mono_list_auth_own_unseal, mono_list_lb_own_unseal]
  unfold mono_list_auth_own_def mono_list_lb_own_def
  apply own_mono («Σ» := «Σ»)
  exact Iris.Discrete.MonoList.included (DFrac.own q) (monoListLift l)

/-- The lower-bound can be weakened to a prefix. -/
@[rocq_alias cris.mono_list_lb_own_le]
theorem mono_list_lb_own_le {γ : GName} {l : List A} (l' : List A) (h : l' <+: l) :
    (mono_list_lb_own («Σ» := «Σ») γ l : iProp «Σ») ⊢ mono_list_lb_own γ l' := by
  rw [mono_list_lb_own_unseal]
  unfold mono_list_lb_own_def
  apply own_mono («Σ» := «Σ»)
  exact Iris.Discrete.MonoList.lb_mono (monoListLift_prefix_iff.mpr h)

/-- A lower-bound at a list witnesses an idx witness whenever the list has the index. -/
@[rocq_alias cris.mono_list_idx_own_get]
theorem mono_list_idx_own_get {γ : GName} {l : List A} (i : Nat) (a : A)
    (Hi : l[i]? = some a) :
    ⊢@{iProp «Σ»} iprop(mono_list_lb_own γ l -∗ mono_list_idx_own γ i a) := by
  iintro H
  unfold mono_list_idx_own
  iexists l
  isplitl []
  · ipure_intro
    exact Hi
  · iexact H

/-- Update the authoritative list to a longer prefix (BI ⊢ form). -/
theorem mono_list_auth_own_update_BI {γ : GName} {l : List A} (l' : List A)
    (h : l <+: l') :
    (mono_list_auth_own («Σ» := «Σ») γ (1 : Qp) l : iProp «Σ») ⊢
      iprop(|==> mono_list_auth_own («Σ» := «Σ») γ (1 : Qp) l') := by
  rw [mono_list_auth_own_unseal]
  unfold mono_list_auth_own_def
  apply own_update («Σ» := «Σ»)
  exact Iris.Discrete.MonoList.update (monoListLift l') (monoListLift_prefix_iff.mpr h)

/-- An authoritative ownership entails an authoritative ownership and the
matching lower bound (BI ⊢ form), via `auth_lb_op`. -/
private theorem mono_list_auth_split (γ : GName) (q : Qp) (l : List A) :
    (mono_list_auth_own («Σ» := «Σ») γ q l : iProp «Σ») ⊢
      iprop(mono_list_auth_own γ q l ∗ mono_list_lb_own γ l) := by
  rw [mono_list_auth_own_unseal, mono_list_lb_own_unseal]
  unfold mono_list_auth_own_def mono_list_lb_own_def
  show (own γ (Iris.Discrete.MonoList.auth (F := Qp) (DFrac.own q) (monoListLift l)) :
      iProp «Σ») ⊢
    UPred.sep
      (own γ (Iris.Discrete.MonoList.auth (F := Qp) (DFrac.own q) (monoListLift l)))
      (own γ (Iris.Discrete.MonoList.lb (F := Qp) (monoListLift l)))
  rw [show (UPred.sep
        (own γ (Iris.Discrete.MonoList.auth (F := Qp) (DFrac.own q) (monoListLift l)))
        (own γ (Iris.Discrete.MonoList.lb (F := Qp) (monoListLift l))) : iProp «Σ») =
      own γ (Iris.Discrete.MonoList.auth (F := Qp) (DFrac.own q) (monoListLift l) •
        Iris.Discrete.MonoList.lb (F := Qp) (monoListLift l)) from
    (own_op γ (Iris.Discrete.MonoList.auth (F := Qp) (DFrac.own q) (monoListLift l))
      (Iris.Discrete.MonoList.lb (F := Qp) (monoListLift l))).symm]
  rw [← Iris.Discrete.MonoList.auth_lb_op]

/-- Update the authoritative list to a longer prefix and produce the new lower-bound. -/
@[rocq_alias cris.mono_list_auth_own_update]
theorem mono_list_auth_own_update {γ : GName} {l : List A} (l' : List A)
    (h : l <+: l') :
    ⊢@{iProp «Σ»} iprop(mono_list_auth_own γ (1 : Qp) l ==∗
      mono_list_auth_own γ (1 : Qp) l' ∗ mono_list_lb_own γ l') := by
  iintro HauthIn
  ihave Hupd := mono_list_auth_own_update_BI l' h
  ihave Hauth' := Hupd $$ HauthIn
  imod Hauth'
  imodintro
  iapply (mono_list_auth_split γ (1 : Qp) l')
  iexact Hauth'

/-- Update the authoritative list by appending. -/
@[rocq_alias cris.mono_list_auth_own_update_app]
theorem mono_list_auth_own_update_app {γ : GName} (l : List A) (l' : List A) :
    ⊢@{iProp «Σ»} iprop(mono_list_auth_own γ (1 : Qp) l ==∗
      mono_list_auth_own γ (1 : Qp) (l ++ l') ∗ mono_list_lb_own γ (l ++ l')) := by
  apply mono_list_auth_own_update
  exact List.prefix_append l l'

/-- Two `idx_own`s at the same index agree on the value. -/
@[rocq_alias cris.mono_list_idx_agree]
theorem mono_list_idx_agree (γ : GName) (i : Nat) (a₁ a₂ : A) :
    ⊢@{iProp «Σ»} iprop(mono_list_idx_own γ i a₁ -∗ mono_list_idx_own γ i a₂ -∗
      ⌜a₁ = a₂⌝) := by
  iintro H1 H2
  unfold mono_list_idx_own
  icases H1 as (l₁) ⟨%Hl₁, H1⟩
  icases H2 as (l₂) ⟨%Hl₂, H2⟩
  ihave Hpre := mono_list_lb_valid γ l₁ l₂
  ihave Hpre := Hpre $$ H1
  ihave Hpre := Hpre $$ H2
  icases Hpre with %hpre
  ipure_intro
  rcases hpre with hpre | hpre
  · have h := Iris.Std.List.prefix_lookup_Some hpre Hl₁
    rw [h] at Hl₂
    exact Option.some.inj Hl₂
  · have h := Iris.Std.List.prefix_lookup_Some hpre Hl₂
    rw [h] at Hl₁
    exact (Option.some.inj Hl₁).symm

/-- An `idx_own` at index `i` and value `a`, together with the auth at `l`,
witness that `l[i]? = some a`. -/
@[rocq_alias cris.mono_list_auth_idx_lookup]
theorem mono_list_auth_idx_lookup (γ : GName) (q : Qp) (l : List A) (i : Nat) (a : A) :
    ⊢@{iProp «Σ»} iprop(mono_list_auth_own γ q l -∗ mono_list_idx_own γ i a -∗
      ⌜l[i]? = some a⌝) := by
  iintro Hauth Hidx
  unfold mono_list_idx_own
  icases Hidx as (l₁) ⟨%Hl₁, Hl₁lb⟩
  ihave Hpre := mono_list_auth_lb_valid γ q l l₁
  ihave Hpre := Hpre $$ Hauth
  ihave Hpre := Hpre $$ Hl₁lb
  icases Hpre with %hpre
  ipure_intro
  exact Iris.Std.List.prefix_lookup_Some hpre.2 Hl₁

/-- Allocate a new authoritative list together with its lower-bound. -/
@[rocq_alias cris.mono_list_own_alloc]
theorem mono_list_own_alloc (l : List A) :
    ⊢@{iProp «Σ»} o=> ∃ γ : GName,
      mono_list_auth_own («Σ» := «Σ») γ (1 : Qp) l ∗ mono_list_lb_own γ l := by
  rw [mono_list_auth_own_unseal, mono_list_lb_own_unseal]
  unfold mono_list_auth_own_def mono_list_lb_own_def own_bupd
  iintro Hadm
  ihave Halloc := own_admin_alloc_gen («Σ» := «Σ»)
    (a := Iris.Discrete.MonoList.auth (DFrac.own (1 : Qp)) (monoListLift l) •
      Iris.Discrete.MonoList.lb (monoListLift l))
    (by
      rw [← Iris.Discrete.MonoList.auth_lb_op]
      exact Iris.Discrete.MonoList.auth_valid (monoListLift l))
  ihave Halloc := Halloc $$ Hadm
  imod Halloc with ⟨Hadm, Halloc⟩
  imodintro
  isplitl [Hadm]
  · iexact Hadm
  · icases Halloc as (γ) Hown
    iexists γ
    ieval (rewrite [own_op]) in Hown
    iexact Hown

/-! ### Persistent / Timeless instances -/

/-- `Persistent (mono_list_lb_own γ l)`. -/
@[rocq_alias cris.mono_list_lb_own_persistent]
instance mono_list_lb_own_persistent (γ : GName) (l : List A) :
    Iris.BI.Persistent (mono_list_lb_own («Σ» := «Σ») γ l) := by
  rw [mono_list_lb_own_unseal]
  unfold mono_list_lb_own_def
  exact own_core_persistent γ (Iris.Discrete.MonoList.lb (F := Qp) (monoListLift l))

/-- `Persistent (mono_list_idx_own γ i a)`. -/
@[rocq_alias cris.mono_list_idx_own_persistent]
instance mono_list_idx_own_persistent (γ : GName) (i : Nat) (a : A) :
    Iris.BI.Persistent (mono_list_idx_own («Σ» := «Σ») γ i a) := by
  unfold mono_list_idx_own
  -- Existential over l of `⌜...⌝ ∗ mono_list_lb_own γ l`.
  -- Inner is sep of pure (persistent) and lb_own (persistent).
  infer_instance

/-- `Timeless (mono_list_auth_own γ q l)` (universal in CRIS). -/
@[rocq_alias cris.mono_list_auth_own_timeless]
instance mono_list_auth_own_timeless (γ : GName) (q : Qp) (l : List A) :
    Iris.BI.Timeless (mono_list_auth_own («Σ» := «Σ») γ q l) :=
  CRIS.UPred.upred_timeless _

/-- `Timeless (mono_list_lb_own γ l)` (universal in CRIS). -/
@[rocq_alias cris.mono_list_lb_own_timeless]
instance mono_list_lb_own_timeless (γ : GName) (l : List A) :
    Iris.BI.Timeless (mono_list_lb_own («Σ» := «Σ») γ l) :=
  CRIS.UPred.upred_timeless _

/-- `Timeless (mono_list_idx_own γ i a)` (universal in CRIS). -/
@[rocq_alias cris.mono_list_idx_own_timeless]
instance mono_list_idx_own_timeless (γ : GName) (i : Nat) (a : A) :
    Iris.BI.Timeless (mono_list_idx_own («Σ» := «Σ») γ i a) :=
  CRIS.UPred.upred_timeless _

/-! ### Fractional instances -/

/-- `Fractional (λ q. mono_list_auth_own γ q l)`. -/
@[rocq_alias cris.mono_list_auth_own_fractional]
instance mono_list_auth_own_fractional (γ : GName) (l : List A) :
    Iris.Fractional (PROP := iProp «Σ»)
      (fun q => mono_list_auth_own γ q l) where
  fractional p q := by
    show iprop(mono_list_auth_own γ (p + q) l ⊣⊢
                mono_list_auth_own γ p l ∗ mono_list_auth_own γ q l)
    rw [mono_list_auth_own_unseal]
    unfold mono_list_auth_own_def
    rw [show (Discrete.DFrac.own (p + q) : DFrac Qp) = Discrete.DFrac.own p • Discrete.DFrac.own q from rfl]
    rw [Iris.Discrete.MonoList.auth_dfrac_op, own_op]
    exact ⟨.rfl, .rfl⟩

/-- `AsFractional (mono_list_auth_own γ q l) (λ q. mono_list_auth_own γ q l) q`. -/
@[rocq_alias cris.mono_list_auth_own_as_fractional]
instance mono_list_auth_own_as_fractional (γ : GName) (q : Qp) (l : List A) :
    Iris.AsFractional (PROP := iProp «Σ»)
      (mono_list_auth_own γ q l) ioΦ (fun q => mono_list_auth_own γ q l) ioq q where
  as_fractional := BIBase.BiEntails.rfl
  as_fractional_fractional := mono_list_auth_own_fractional γ l

/-! ### Proof-mode instances for splitting a sum of fractions -/
private theorem mono_list_auth_own_op_eq (γ : GName) (q₁ q₂ : Qp) (l : List A) :
    (iprop(mono_list_auth_own γ q₁ l ∗ mono_list_auth_own γ q₂ l : iProp «Σ»)) =
    (mono_list_auth_own γ (q₁ + q₂) l : iProp «Σ») := by
  rw [mono_list_auth_own_unseal]
  unfold mono_list_auth_own_def
  rw [show (Discrete.DFrac.own (q₁ + q₂) : DFrac Qp) = Discrete.DFrac.own q₁ • Discrete.DFrac.own q₂ from rfl]
  rw [Iris.Discrete.MonoList.auth_dfrac_op, own_op]

/-- `IntoSep` for `mono_list_auth_own γ (q₁ + q₂) l`. -/
instance into_sep_mono_list_auth_own (γ : GName) (q₁ q₂ : Qp) (l : List A) :
    Iris.ProofMode.IntoSep
      (mono_list_auth_own («Σ» := «Σ») γ (q₁ + q₂) l)
      (mono_list_auth_own γ q₁ l) (mono_list_auth_own γ q₂ l) where
  into_sep := by rw [← mono_list_auth_own_op_eq γ q₁ q₂ l]

/-- `FromSep` for `mono_list_auth_own γ (q₁ + q₂) l`. -/
instance from_sep_mono_list_auth_own (γ : GName) (q₁ q₂ : Qp) (l : List A) :
    Iris.ProofMode.FromSep
      (mono_list_auth_own («Σ» := «Σ») γ (q₁ + q₂) l)
      (mono_list_auth_own γ q₁ l) (mono_list_auth_own γ q₂ l) where
  from_sep := by rw [← mono_list_auth_own_op_eq γ q₁ q₂ l]

/-- `CombineSepAs` for `mono_list_auth_own γ q₁ l ∗ mono_list_auth_own γ q₂ l`. -/
instance (priority := default - 10)
    combine_sep_as_mono_list_auth_own (γ : GName) (q₁ q₂ : Qp) (l : List A) :
    Iris.ProofMode.CombineSepAs
      (mono_list_auth_own («Σ» := «Σ») γ q₁ l) (mono_list_auth_own γ q₂ l)
      (mono_list_auth_own γ (q₁ + q₂) l) where
  combine_sep_as := by rw [← mono_list_auth_own_op_eq γ q₁ q₂ l]

/-- `CombineSepGives` for `mono_list_auth_own γ q₁ l₁ ∗ mono_list_auth_own γ q₂ l₂`:
extracts validity of the combined fraction and equality of the lists. -/
instance combine_sep_gives_mono_list_auth_own (γ : GName) (q₁ q₂ : Qp) (l₁ l₂ : List A) :
    Iris.ProofMode.CombineSepGives
      (mono_list_auth_own («Σ» := «Σ») γ q₁ l₁) (mono_list_auth_own γ q₂ l₂)
      (iprop(⌜✓ ((DFrac.own q₁ : DFrac Qp) • DFrac.own q₂) ∧ l₁ = l₂⌝)
        : iProp «Σ») where
  combine_sep_gives :=
    BIBase.Entails.trans (mono_list_auth_own_agree_sep γ q₁ q₂ l₁ l₂)
                         persistently_pure.2

end lemmas

/-! ## Lifting `mono_listG` through HRA / `subHG` -/

@[rocq_alias «subG_mono_listΓ»]
noncomputable instance «subG_mono_listΓ» {A : Type g} {Γ : HRA.{g+1}}
    [subG («mono_listΣ» A) Γ.toGRA] : mono_listG A Γ.toGRA :=
  «subG_mono_listΣ» Γ.toGRA A

/-- The Rocq instance `subHG_mono_list` lifts `mono_listG A Γ` to
`mono_listG A Σ` along `subHG Γ Σ`.  It is an explicit reducible definition
in Lean because instance search cannot recover `Γ` from the target alone. -/
@[reducible, rocq_alias subHG_mono_list]
noncomputable def subHG_mono_list {A : Type g} {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}}
    [subHG Γ «Σ»] (_ML : mono_listG A Γ.toGRA) : mono_listG A «Σ» where
  mono_list_inG := in_subG_general Γ «Σ»
    (M := Iris.Discrete.MonoList.MonoList Qp (ULift.{g+1,g} A))

/-- FIXME: Ideally automatic, but unification of HRA and GRA is problematic. -/
@[rocq_alias inGΓ_mono_list]
noncomputable instance inGΓ_mono_list {A : Type g} {Γ : HRA.{g+1}}
    [_ML : mono_listG A Γ.toGRA] :
    inG (Iris.Discrete.MonoList.MonoList Qp (ULift.{g+1,g} A)) Γ.toGRA :=
  _ML.mono_list_inG

/-! ## Syntactic monotone-list ownership -/

section syn_mono_list_own

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}}
variable {τ : TypG.t.{g+1}} {α : GAT.t.{g+1}}
variable [subHG Γ «Σ»] [STτ.t.{g} τ] [SL.synG Γ τ α]
variable [β : GATIntp.t (iProp «Σ») α] [semG0 : SL.semG Γ τ α «Σ» β]
variable {A : Type g} [ML : mono_listG A Γ.toGRA]

/-- Syntactic authoritative monotone-list ownership. -/
@[rocq_alias syn_mono_list_auth_own]
noncomputable def syn_mono_list_auth_own {n : level}
    (γ : GName) (q : Qp) (l : List A) : GTerm.t α n :=
  SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
    (M := Iris.Discrete.MonoList.MonoList Qp (ULift.{g+1,g} A))
    (INM := inGΓ_mono_list (Γ := Γ)) γ
    (Iris.Discrete.MonoList.auth (F := Qp) (DFrac.own q) (monoListLift l))

/-- Syntactic persistent lower-bound ownership. -/
@[rocq_alias syn_mono_list_lb_own]
noncomputable def syn_mono_list_lb_own {n : level}
    (γ : GName) (l : List A) : GTerm.t α n :=
  SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
    (M := Iris.Discrete.MonoList.MonoList Qp (ULift.{g+1,g} A))
    (INM := inGΓ_mono_list (Γ := Γ)) γ
    (Iris.Discrete.MonoList.lb (F := Qp) (monoListLift l))

/-- Syntactic persistent index ownership. -/
@[rocq_alias syn_mono_list_idx_own]
noncomputable def syn_mono_list_idx_own {n : level}
    (γ : GName) (i : Nat) (a : A) : GTerm.t α n :=
  SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+1}))
    (ST.type.baseT (List A))
    (fun l => SPropBi.syn_sep (τ := τ)
      (SPropBi.syn_pure (τ := τ) (l.down[i]? = some a))
      (syn_mono_list_lb_own (Γ := Γ) (τ := τ) (α := α) γ l.down))

/-- Reduction of syntactic authoritative ownership. -/
@[rocq_alias mono_list_auth_own_red]
instance mono_list_auth_own_red (n : level) (γ : GName) (q : Qp) (l : List A) :
    SLRed n (syn_mono_list_auth_own (Γ := Γ) (τ := τ) (α := α) (n := n) γ q l)
      (let _ : mono_listG A «Σ» := subHG_mono_list ML
       (mono_list_auth_own («Σ» := «Σ») γ q l : iProp «Σ»)) where
  sl_red := by
    letI : SPropiProp.synG Γ α :=
      (inferInstance : SL.synG Γ τ α).synG_iProp
    letI : SPropiProp.semG Γ α «Σ» β := semG0.semG_iProp
    show (GTermSem.t (β := β) n
      (syn_mono_list_auth_own (Γ := Γ) (τ := τ) (α := α) γ q l) : iProp «Σ») ⊣⊢ _
    have h := (SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
      (M := Iris.Discrete.MonoList.MonoList Qp (ULift.{g+1,g} A))
      (INM := inGΓ_mono_list (Γ := Γ)) n γ
      (Iris.Discrete.MonoList.auth (F := Qp) (DFrac.own q) (monoListLift l))).sl_red
    rw [mono_list_auth_own_unseal]
    unfold mono_list_auth_own_def
    exact h

/-- Reduction of syntactic lower-bound ownership. -/
@[rocq_alias mono_list_lb_own_red]
instance mono_list_lb_own_red (n : level) (γ : GName) (l : List A) :
    SLRed n (syn_mono_list_lb_own (Γ := Γ) (τ := τ) (α := α) (n := n) γ l)
      (let _ : mono_listG A «Σ» := subHG_mono_list ML
       (mono_list_lb_own («Σ» := «Σ») γ l : iProp «Σ»)) where
  sl_red := by
    letI : SPropiProp.synG Γ α :=
      (inferInstance : SL.synG Γ τ α).synG_iProp
    letI : SPropiProp.semG Γ α «Σ» β := semG0.semG_iProp
    show (GTermSem.t (β := β) n
      (syn_mono_list_lb_own (Γ := Γ) (τ := τ) (α := α) γ l) : iProp «Σ») ⊣⊢ _
    have h := (SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
      (M := Iris.Discrete.MonoList.MonoList Qp (ULift.{g+1,g} A))
      (INM := inGΓ_mono_list (Γ := Γ)) n γ
      (Iris.Discrete.MonoList.lb (F := Qp) (monoListLift l))).sl_red
    rw [mono_list_lb_own_unseal]
    unfold mono_list_lb_own_def
    exact h

/-- Reduction of syntactic index ownership. -/
@[rocq_alias mono_list_idx_own_red]
instance mono_list_idx_own_red (n : level) (γ : GName) (i : Nat) (a : A) :
    SLRed n (syn_mono_list_idx_own (Γ := Γ) (τ := τ) (α := α) (n := n) γ i a)
      (let _ : mono_listG A «Σ» := subHG_mono_list ML
       (mono_list_idx_own («Σ» := «Σ») γ i a : iProp «Σ»)) where
  sl_red := by
    unfold syn_mono_list_idx_own mono_list_idx_own
    haveI hf : ∀ l : ULift.{g+1,g} (List A),
        SLRed n
          (SPropBi.syn_sep (τ := τ)
            (SPropBi.syn_pure (τ := τ) (l.down[i]? = some a))
            (syn_mono_list_lb_own (Γ := Γ) (τ := τ) (α := α) γ l.down))
          (let _ : mono_listG A «Σ» := subHG_mono_list ML
           iprop(⌜l.down[i]? = some a⌝ ∗
             mono_list_lb_own («Σ» := «Σ») γ l.down)) := by
      intro l
      infer_instance
    have Hred :
        SLRed n
          (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+1}))
            (ST.type.baseT (List A))
            (fun l => SPropBi.syn_sep (τ := τ)
              (SPropBi.syn_pure (τ := τ) (l.down[i]? = some a))
              (syn_mono_list_lb_own (Γ := Γ) (τ := τ) (α := α) γ l.down)))
          (BIBase.exists (fun l : ULift.{g+1,g} (List A) =>
            let _ : mono_listG A «Σ» := subHG_mono_list ML
            iprop(⌜l.down[i]? = some a⌝ ∗
              mono_list_lb_own («Σ» := «Σ») γ l.down))) := by
      exact SPropBi.exist_red_ST (τ' := τ) (α' := α) (PROP' := iProp «Σ»)
        (β' := β) n (A := ST.type.baseT (List A))
        (fun l => SPropBi.syn_sep (τ := τ)
          (SPropBi.syn_pure (τ := τ) (l.down[i]? = some a))
          (syn_mono_list_lb_own (Γ := Γ) (τ := τ) (α := α) γ l.down))
        (fun l =>
          let _ : mono_listG A «Σ» := subHG_mono_list ML
          iprop(⌜l.down[i]? = some a⌝ ∗
            mono_list_lb_own («Σ» := «Σ») γ l.down))
    exact Hred.sl_red.trans (by
      isplit
      · iintro H
        icases H as (l) Hl
        iexists l.down
        iexact Hl
      · iintro H
        icases H as (l) Hl
        iexists ULift.up l
        iexact Hl)

end syn_mono_list_own

end -- noncomputable section

end CRIS
