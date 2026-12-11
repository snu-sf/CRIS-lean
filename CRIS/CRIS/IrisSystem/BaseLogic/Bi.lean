/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import CRIS.IrisCompat.BI
public import CRIS.IrisSystem.BaseLogic.UPred

@[expose] public section

namespace CRIS
open Iris Iris.Discrete BI Iris.Discrete.CMRA

namespace UPred

variable [UCMRA M]

protected def sForall (Ψ : UPred M → Prop) : UPred M where
  holds x := ∀ P, Ψ P → P x
  invalid x Hinvalid P _ := P.invalid x Hinvalid
  mono HΨ Hinc P HP := P.mono (HΨ P HP) Hinc

protected def sExists (Ψ : UPred M → Prop) : UPred M where
  holds x := ✓ x → ∃ P, Ψ P ∧ P x
  invalid _ Hinvalid Hvalid := False.elim (Hinvalid Hvalid)
  mono HΨ Hinc Hvalid := by
    rcases HΨ (valid_of_included Hinc Hvalid) with ⟨P, HΨP, HP⟩
    exact ⟨P, HΨP, P.mono HP Hinc⟩

@[rocq_alias cris.uPred_emp]
abbrev uPred_emp : UPred M := UPred.emp

instance instBIBase : BIBase (UPred M) where
  Entails := Entails
  emp := uPred_emp
  pure := pure
  and := and
  or := or
  imp := imp
  sForall := UPred.sForall
  sExists := UPred.sExists
  sep := sep
  wand := wand
  persistently := persistently
  later := later

instance instEntailsPreorder : Std.Preorder (BIBase.Entails (PROP := UPred M)) where
  refl := by
    intro P x Hvalid HP
    exact HP
  trans := by
    intro P Q R HPQ HQR x Hvalid HP
    exact HQR x Hvalid (HPQ x Hvalid HP)

instance : COFE (UPred M) := COFE.ofDiscrete _

instance : OFE.Discrete (UPred M) := ⟨fun h => h⟩

@[rocq_alias cris.uPredI]
instance uPredI : BI (UPred M) where
  toBIBase := instBIBase
  entails_refl := fun _ _ h => h
  entails_trans := fun h₁ h₂ x hv hp => h₂ x hv (h₁ x hv hp)
  and_ne := ⟨fun {_ _ _} h₁ {_ _} h₂ => (h₁ : _ = _) ▸ (h₂ : _ = _) ▸ rfl⟩
  or_ne := ⟨fun {_ _ _} h₁ {_ _} h₂ => (h₁ : _ = _) ▸ (h₂ : _ = _) ▸ rfl⟩
  imp_ne := ⟨fun {_ _ _} h₁ {_ _} h₂ => (h₁ : _ = _) ▸ (h₂ : _ = _) ▸ rfl⟩
  sep_ne := ⟨fun {_ _ _} h₁ {_ _} h₂ => (h₁ : _ = _) ▸ (h₂ : _ = _) ▸ rfl⟩
  wand_ne := ⟨fun {_ _ _} h₁ {_ _} h₂ => (h₁ : _ = _) ▸ (h₂ : _ = _) ▸ rfl⟩
  persistently_ne := inferInstance
  later_ne := inferInstance
  sForall_ne {_ P Q} h := (liftRel_eq.1 (h : liftRel Eq P Q)) ▸ rfl
  sExists_ne {_ P Q} h := (liftRel_eq.1 (h : liftRel Eq P Q)) ▸ rfl
  equiv_iff {P Q} := by
    constructor
    · intro h
      subst h
      exact ⟨entails_refl P, entails_refl P⟩
    · intro h
      exact entails_antisymm h.1 h.2
  pure_intro {φ P} h := by
    intro x Hvalid _
    show (UPred.pure φ).holds x
    rw [UPred.pure_apply]
    intro _
    exact h
  pure_elim' {φ P} h := by
    intro x Hvalid Hpure
    have Hpure' : (UPred.pure φ).holds x := Hpure
    rw [UPred.pure_apply] at Hpure'
    apply h (Hpure' Hvalid) x Hvalid
    show (UPred.pure True).holds x
    rw [UPred.pure_apply]
    intro _; trivial
  and_elim_l := by
    intro P Q x Hvalid HPQ
    have HPQ' : (UPred.and P Q).holds x := HPQ
    rw [UPred.and_apply] at HPQ'
    exact HPQ'.1
  and_elim_r := by
    intro P Q x Hvalid HPQ
    have HPQ' : (UPred.and P Q).holds x := HPQ
    rw [UPred.and_apply] at HPQ'
    exact HPQ'.2
  and_intro := by
    intro P Q R HPQ HPR x Hvalid HP
    show (UPred.and Q R).holds x
    rw [UPred.and_apply]
    exact ⟨HPQ x Hvalid HP, HPR x Hvalid HP⟩
  or_intro_l := by
    intro P Q x Hvalid HP
    show (UPred.or P Q).holds x
    rw [UPred.or_apply]
    exact .inl HP
  or_intro_r := by
    intro P Q x Hvalid HQ
    show (UPred.or P Q).holds x
    rw [UPred.or_apply]
    exact .inr HQ
  or_elim := by
    intro P Q R HPR HQR x Hvalid HPQ
    have HPQ' : (UPred.or P Q).holds x := HPQ
    rw [UPred.or_apply] at HPQ'
    cases HPQ' with
    | inl HP => exact HPR x Hvalid HP
    | inr HQ => exact HQR x Hvalid HQ
  imp_intro := by
    intro P Q R HPQR x Hvalid HP
    show (UPred.imp Q R).holds x
    rw [UPred.imp_apply]
    intro x' Hinc Hvalid' HQ
    apply HPQR x' Hvalid'
    show (UPred.and P Q).holds x'
    rw [UPred.and_apply]
    exact ⟨UPred.mono _ HP Hinc, HQ⟩
  imp_elim := by
    intro P Q R HPQR x Hvalid HPQ
    have HPQ' : (UPred.and P Q).holds x := HPQ
    rw [UPred.and_apply] at HPQ'
    have h := HPQR x Hvalid HPQ'.1
    have h' : (UPred.imp Q R).holds x := h
    rw [UPred.imp_apply] at h'
    exact h' x (inc_refl x) Hvalid HPQ'.2
  sForall_intro := by
    intro P Ψ H x Hvalid HP Q HQ
    exact H Q HQ x Hvalid HP
  sForall_elim := by
    intro Ψ P HPred x Hvalid Hforall
    exact Hforall P HPred
  sExists_intro := by
    intro Ψ P HPred x Hvalid HP Hvalid'
    exact ⟨P, HPred, HP⟩
  sExists_elim := by
    intro Φ Q H x Hvalid Hexists
    rcases Hexists Hvalid with ⟨P, HPred, HP⟩
    exact H P HPred x Hvalid HP
  sep_mono := by
    intro P P' Q Q' HPQ HP'Q' x Hvalid Hsep
    have Hsep' : (UPred.sep P P').holds x := Hsep
    rw [UPred.sep_apply] at Hsep'
    show (UPred.sep Q Q').holds x
    rw [UPred.sep_apply]
    intro Hvalid'
    rcases Hsep' Hvalid' with ⟨x1, x2, hx, HP, HP'⟩
    have HopValid : ✓ (x1 • x2) := by simpa [hx] using Hvalid
    exact ⟨x1, x2, hx, HPQ x1 (valid_op_left HopValid) HP,
      HP'Q' x2 (valid_op_right HopValid) HP'⟩
  emp_sep {P} := by
    constructor
    · intro x Hvalid Hsep
      have Hsep' : (UPred.sep UPred.emp P).holds x := Hsep
      rw [UPred.sep_apply] at Hsep'
      rcases Hsep' Hvalid with ⟨x1, x2, hx, _, HP⟩
      exact UPred.mono _ HP ⟨x1, by rw [hx, comm]⟩
    · intro x Hvalid HP
      show (UPred.sep UPred.emp P).holds x
      rw [UPred.sep_apply]
      intro _
      have Hemp : UPred.emp.holds (unit : M) := by
        unfold UPred.emp
        rw [UPred.pure_apply]
        intro _
        trivial
      exact ⟨unit, x, unit_left_id.symm, Hemp, HP⟩
  sep_symm := by
    intro P Q x Hvalid Hsep
    have Hsep' : (UPred.sep P Q).holds x := Hsep
    rw [UPred.sep_apply] at Hsep'
    show (UPred.sep Q P).holds x
    rw [UPred.sep_apply]
    intro Hvalid'
    rcases Hsep' Hvalid' with ⟨x1, x2, hx, HP, HQ⟩
    exact ⟨x2, x1, by rw [hx, comm], HQ, HP⟩
  sep_assoc_l := by
    intro P Q R x Hvalid Hsep
    have Hsep' : (UPred.sep (UPred.sep P Q) R).holds x := Hsep
    rw [UPred.sep_apply] at Hsep'
    show (UPred.sep P (UPred.sep Q R)).holds x
    rw [UPred.sep_apply]
    intro Hvalid'
    rcases Hsep' Hvalid' with ⟨x1, x2, hx, HPQ, HR⟩
    have Hx1valid : ✓ x1 := by
      have HopValid : ✓ (x1 • x2) := by simpa [hx] using Hvalid
      exact valid_op_left HopValid
    rw [UPred.sep_apply] at HPQ
    rcases HPQ Hx1valid with ⟨y1, y2, hy, HP, HQ⟩
    refine ⟨y1, y2 • x2, ?_, HP, ?_⟩
    · rw [hx, hy, assoc]
    · show (UPred.sep Q R).holds (y2 • x2)
      rw [UPred.sep_apply]
      intro _
      exact ⟨y2, x2, rfl, HQ, HR⟩
  wand_intro := by
    intro P Q R HPQR x Hvalid HP
    show (UPred.wand Q R).holds x
    rw [UPred.wand_apply]
    intro x' HopValid HQ
    apply HPQR (x • x') HopValid
    show (UPred.sep P Q).holds (x • x')
    rw [UPred.sep_apply]
    intro _
    exact ⟨x, x', rfl, HP, HQ⟩
  wand_elim := by
    intro P Q R HPQR x Hvalid Hsep
    have Hsep' : (UPred.sep P Q).holds x := Hsep
    rw [UPred.sep_apply] at Hsep'
    rcases Hsep' Hvalid with ⟨x1, x2, hx, HP, HQ⟩
    have HopValid : ✓ (x1 • x2) := by simpa [hx] using Hvalid
    have h := HPQR x1 (valid_op_left HopValid) HP
    have h' : (UPred.wand Q R).holds x1 := h
    rw [UPred.wand_apply] at h'
    simpa [hx] using h' x2 HopValid HQ
  persistently_mono := by
    intro P Q HPQ x Hvalid HP
    have HP' : (UPred.persistently P).holds x := HP
    rw [UPred.persistently_apply] at HP'
    show (UPred.persistently Q).holds x
    rw [UPred.persistently_apply]
    intro Hvalid'
    exact HPQ (core x) (core_valid Hvalid') (HP' Hvalid')
  persistently_idem_2 := by
    intro P x Hvalid HP
    have HP' : (UPred.persistently P).holds x := HP
    rw [UPred.persistently_apply] at HP'
    show (UPred.persistently (UPred.persistently P)).holds x
    rw [UPred.persistently_apply]
    intro Hvalid'
    show (UPred.persistently P).holds (Discrete.CMRA.core x)
    rw [UPred.persistently_apply]
    intro _
    simpa [core_idem] using HP' Hvalid'
  persistently_emp_2 := by
    intro x Hvalid _
    show (UPred.persistently UPred.emp).holds x
    rw [UPred.persistently_apply]
    intro _
    unfold UPred.emp
    rw [UPred.pure_apply]
    intro _
    trivial
  persistently_and_2 := by
    intro P Q x Hvalid HPQ
    have HPQ' : (UPred.and (UPred.persistently P) (UPred.persistently Q)).holds x := HPQ
    rw [UPred.and_apply] at HPQ'
    show (UPred.persistently (UPred.and P Q)).holds x
    rw [UPred.persistently_apply]
    intro Hvalid'
    show (UPred.and P Q).holds (Discrete.CMRA.core x)
    rw [UPred.and_apply]
    have h1 : (UPred.persistently P).holds x := HPQ'.1
    have h2 : (UPred.persistently Q).holds x := HPQ'.2
    rw [UPred.persistently_apply] at h1 h2
    exact ⟨h1 Hvalid', h2 Hvalid'⟩
  persistently_absorb_l := by
    intro P Q x Hvalid Hsep
    have Hsep' : (UPred.sep (UPred.persistently P) Q).holds x := Hsep
    rw [UPred.sep_apply] at Hsep'
    show (UPred.persistently P).holds x
    rw [UPred.persistently_apply]
    intro Hvalid'
    rcases Hsep' Hvalid with ⟨x1, x2, hx, HP, _⟩
    have HopValid : ✓ (x1 • x2) := by simpa [hx] using Hvalid
    have Hinc : x1 ≼ x := ⟨x2, by rw [hx]⟩
    have HP' : (UPred.persistently P).holds x1 := HP
    rw [UPred.persistently_apply] at HP'
    exact UPred.mono _ (HP' (valid_op_left HopValid)) (core_mono Hinc)
  persistently_and_l := by
    intro P Q x Hvalid HPQ
    have HPQ' : (UPred.and (UPred.persistently P) Q).holds x := HPQ
    rw [UPred.and_apply] at HPQ'
    show (UPred.sep P Q).holds x
    rw [UPred.sep_apply]
    intro Hvalid'
    have hP : (UPred.persistently P).holds x := HPQ'.1
    rw [UPred.persistently_apply] at hP
    exact ⟨core x, x, (core_op x).symm, hP Hvalid', HPQ'.2⟩
  later_mono := by
    intro P Q HPQ
    show (UPred.later P : UPred M) ⊢ UPred.later Q
    unfold UPred.later
    exact HPQ
  later_intro := by
    intro P x Hvalid HP
    show (UPred.later P).holds x
    unfold UPred.later
    exact HP
  later_sForall_2 := by
    intro Φ x Hvalid Hforall
    -- Hforall : iprop(∀ p, ⌜Φ p⌝ → ▷ p).holds x
    -- Goal: iprop(▷ sForall Φ).holds x
    show (UPred.later (UPred.sForall Φ)).holds x
    unfold UPred.later
    -- Goal: (UPred.sForall Φ).holds x = ∀ R, Φ R → R.holds x
    intro R HR
    -- Hforall has the form (UPred.sForall ...).holds x for the unfolded forall.
    -- Instantiate it at iprop(⌜Φ R⌝ → ▷ R).
    have hImp : (UPred.imp (UPred.pure (Φ R)) (UPred.later R)).holds x :=
      Hforall iprop(⌜Φ R⌝ → ▷ R) ⟨R, rfl⟩
    rw [UPred.imp_apply] at hImp
    -- Apply with x (via inc_refl), Hvalid, and a proof of pure (Φ R) at x.
    have hT : (UPred.pure (Φ R) : UPred M).holds x := by
      rw [UPred.pure_apply]; intro _; exact HR
    have hLater : (UPred.later R).holds x := hImp x (inc_refl x) Hvalid hT
    rw [show (UPred.later R).holds x = R.holds x from by unfold UPred.later; rfl] at hLater
    exact hLater
  later_sExists_false := by
    intro Φ x Hvalid Hexists
    -- Hexists : iprop(▷ sExists Φ).holds x
    have HE : (UPred.later (UPred.sExists Φ) : UPred M).holds x := Hexists
    unfold UPred.later at HE
    -- HE : (UPred.sExists Φ).holds x = ✓ x → ∃ p, Φ p ∧ p.holds x
    show (UPred.or (UPred.later (UPred.pure False)) _).holds x
    rw [UPred.or_apply]
    refine .inr ?_
    rcases HE Hvalid with ⟨P, HPred, HP⟩
    intro _
    refine ⟨iprop(⌜Φ P⌝ ∧ ▷ P), ⟨P, rfl⟩, ?_⟩
    show (UPred.and (UPred.pure (Φ P)) (UPred.later P)).holds x
    rw [UPred.and_apply]
    refine ⟨?_, ?_⟩
    · show (UPred.pure (Φ P)).holds x
      rw [UPred.pure_apply]
      intro _; exact HPred
    · show (UPred.later P).holds x
      unfold UPred.later
      exact HP
  later_sep := by
    refine ⟨?_, ?_⟩
    · intro x Hvalid HSep
      have HSep' : (UPred.later (UPred.sep _ _) : UPred M).holds x := HSep
      unfold UPred.later at HSep'
      show (UPred.sep (UPred.later _) (UPred.later _)).holds x
      rw [UPred.sep_apply] at HSep' ⊢
      intro Hvalid'
      rcases HSep' Hvalid' with ⟨x1, x2, hx, HP, HQ⟩
      exact ⟨x1, x2, hx,
        by show (UPred.later _).holds x1; unfold UPred.later; exact HP,
        by show (UPred.later _).holds x2; unfold UPred.later; exact HQ⟩
    · intro x Hvalid HSep
      have HSep' : (UPred.sep (UPred.later _) (UPred.later _) : UPred M).holds x := HSep
      rw [UPred.sep_apply] at HSep'
      show (UPred.later (UPred.sep _ _)).holds x
      unfold UPred.later
      rw [UPred.sep_apply]
      intro Hvalid'
      rcases HSep' Hvalid' with ⟨x1, x2, hx, HP, HQ⟩
      have HP' : _ := HP
      unfold UPred.later at HP'
      have HQ' : _ := HQ
      unfold UPred.later at HQ'
      exact ⟨x1, x2, hx, HP', HQ'⟩
  later_persistently := by
    refine ⟨?_, ?_⟩
    · intro x Hvalid HP
      have HP' : (UPred.later (UPred.persistently _) : UPred M).holds x := HP
      unfold UPred.later at HP'
      show (UPred.persistently (UPred.later _)).holds x
      rw [UPred.persistently_apply] at HP' ⊢
      intro Hvalid'
      have h := HP' Hvalid'
      show (UPred.later _).holds (Discrete.CMRA.core x)
      unfold UPred.later
      exact h
    · intro x Hvalid HP
      have HP' : (UPred.persistently (UPred.later _) : UPred M).holds x := HP
      rw [UPred.persistently_apply] at HP'
      show (UPred.later (UPred.persistently _)).holds x
      unfold UPred.later
      rw [UPred.persistently_apply]
      intro Hvalid'
      have h := HP' Hvalid'
      have h' : (UPred.later _).holds (Discrete.CMRA.core x) := h
      unfold UPred.later at h'
      exact h'
  later_false_em := by
    intro P x Hvalid HP
    show (UPred.or (UPred.later (UPred.pure False)) (UPred.imp (UPred.later (UPred.pure False)) P)).holds x
    rw [UPred.or_apply]
    have HP' : (UPred.later P : UPred M).holds x := HP
    unfold UPred.later at HP'
    refine .inr ?_
    show (UPred.imp (UPred.later (UPred.pure False)) P).holds x
    rw [UPred.imp_apply]
    intro x' Hinc Hvalid' _
    exact UPred.mono _ HP' Hinc

instance : BIPersistentlyExist (UPred M) where
  persistently_sExists_1 := by
    intro Ψ x Hvalid HP
    have HP' : (UPred.persistently (UPred.sExists Ψ)).holds x := HP
    rw [UPred.persistently_apply] at HP'
    intro Hvalid'
    have hcore : ✓ (Discrete.CMRA.core x) := core_valid Hvalid'
    rcases HP' Hvalid' hcore with ⟨P, HPred, HPcore⟩
    refine ⟨iprop(⌜Ψ P⌝ ∧ <pers> P), ⟨P, rfl⟩, ?_⟩
    show (UPred.and (UPred.pure (Ψ P)) (UPred.persistently P)).holds x
    rw [UPred.and_apply]
    refine ⟨?_, ?_⟩
    · show (UPred.pure (Ψ P)).holds x
      rw [UPred.pure_apply]
      intro _; exact HPred
    · show (UPred.persistently P).holds x
      rw [UPred.persistently_apply]
      intro _; exact HPcore

/-- Concrete UPred support for moving persistence through BI's encoded
proposition quantifier.  Rocq obtains this instance from
`uPred_primitive.persistently_forall_2`; the Lean BI represents quantifiers
through `sForall`, so the same model argument is specialized to that encoding.
-/
@[rocq_alias cris.uPred_persistently_forall, instance]
theorem uPred_persistently_forall : BIPersistentlyForall (UPred M) :=
  { persistently_sForall_2 := by
      intro Ψ x Hvalid Hforall
      show (UPred.persistently (UPred.sForall Ψ)).holds x
      rw [UPred.persistently_apply]
      intro Hvalid'
      intro P HP
      have Himp :
          (UPred.imp (UPred.pure (Ψ P)) (UPred.persistently P)).holds x :=
        Hforall _ ⟨P, rfl⟩
      rw [UPred.imp_apply] at Himp
      have Hpure : (UPred.pure (Ψ P) : UPred M).holds x := by
        rw [UPred.pure_apply]
        intro _
        exact HP
      have Hpersistently := Himp x (inc_refl x) Hvalid Hpure
      rw [UPred.persistently_apply] at Hpersistently
      exact Hpersistently Hvalid' }

instance instInternalEq : InternalEq (UPred M) where
  internalEqCore := UPred.internalEq

instance instBIInternalEq : BIInternalEq (UPred M) where
  refl := by
    intro A P a x Hvalid HP
    show (UPred.internalEq a a).holds x
    rw [UPred.internalEq_apply]
    intro _; rfl
  rewrite := by
    intro A a b Ψ x Hvalid Heq
    have Heq' : (UPred.internalEq a b : UPred M).holds x := Heq
    rw [UPred.internalEq_apply] at Heq'
    show (UPred.imp (Ψ a) (Ψ b)).holds x
    rw [UPred.imp_apply]
    intro x' Hinc Hvalid' HΨ
    have hEq : a = b := Heq' Hvalid
    cases hEq
    exact HΨ

instance uPred_plainly : BIPlainly (UPred M) where
  plainly := UPred.plainly
  mono := by
    intro P Q HPQ x Hvalid HP
    have HP' : (UPred.plainly P : UPred M).holds x := HP
    rw [UPred.plainly_apply] at HP'
    show (UPred.plainly Q).holds x
    rw [UPred.plainly_apply]
    intro Hvalid'
    exact HPQ unit unit_valid (HP' Hvalid)
  elim_persistently := by
    intro P x Hvalid HP
    have HP' : (UPred.plainly P : UPred M).holds x := HP
    rw [UPred.plainly_apply] at HP'
    show (UPred.persistently P).holds x
    rw [UPred.persistently_apply]
    intro Hvalid'
    exact UPred.mono _ (HP' Hvalid) (unit_least _)
  idemp_2 := by
    intro P x Hvalid HP
    have HP' : (UPred.plainly P : UPred M).holds x := HP
    rw [UPred.plainly_apply] at HP'
    show (UPred.plainly (UPred.plainly P)).holds x
    rw [UPred.plainly_apply]
    intro _
    show (UPred.plainly P).holds Discrete.CMRA.unit
    rw [UPred.plainly_apply]
    intro _
    exact HP' Hvalid
  forall_2 := by
    intro A Ψ x Hvalid Hforall
    show (UPred.plainly _).holds x
    rw [UPred.plainly_apply]
    intro Hvalid'
    intro R HR
    rcases HR with ⟨a, rfl⟩
    have h := Hforall (UPred.plainly (Ψ a)) ⟨a, rfl⟩
    have h' : (UPred.plainly (Ψ a)).holds x := h
    rw [UPred.plainly_apply] at h'
    exact h' Hvalid
  impl_plainly := by
    -- impl_plainly : (■ P → ■ Q) ⊢ ■ (■ P → Q)
    intro P Q x Hvalid HPQ
    have HPQ' : (UPred.imp (UPred.plainly P) (UPred.plainly Q) : UPred M).holds x := HPQ
    rw [UPred.imp_apply] at HPQ'
    show (UPred.plainly (UPred.imp (UPred.plainly P) Q)).holds x
    rw [UPred.plainly_apply]
    intro Hvalid'
    show (UPred.imp (UPred.plainly P) Q).holds Discrete.CMRA.unit
    rw [UPred.imp_apply]
    intro x' Hinc Hvalidx' HP
    have HP' : (UPred.plainly P : UPred M).holds x' := HP
    rw [UPred.plainly_apply] at HP'
    have HPunit : P unit := HP' Hvalidx'
    -- Build (plainly P).holds x.
    have HPx : (UPred.plainly P : UPred M).holds x := by
      rw [UPred.plainly_apply]; intro _; exact HPunit
    have hQ := HPQ' x (inc_refl x) Hvalid HPx
    have hQ' : (UPred.plainly Q : UPred M).holds x := hQ
    rw [UPred.plainly_apply] at hQ'
    have HQunit : Q unit := hQ' Hvalid
    exact UPred.mono _ HQunit (unit_least _)
  emp_intro := by
    intro P x Hvalid _
    show (UPred.plainly _).holds x
    rw [UPred.plainly_apply]
    intro _
    change UPred.emp.holds (unit : M)
    unfold UPred.emp
    rw [UPred.pure_apply]
    intro _
    trivial
  absorb := by
    -- absorb : ■ P ∗ Q ⊢ ■ P
    intro P Q x Hvalid Hsep
    have Hsep' : (UPred.sep (UPred.plainly P) Q).holds x := Hsep
    rw [UPred.sep_apply] at Hsep'
    show (UPred.plainly P).holds x
    rw [UPred.plainly_apply]
    intro Hvalid'
    rcases Hsep' Hvalid with ⟨x1, x2, hx, HP, _⟩
    have HopValid : ✓ (x1 • x2) := by simpa [hx] using Hvalid
    have HP' : (UPred.plainly P).holds x1 := HP
    rw [UPred.plainly_apply] at HP'
    exact HP' (valid_op_left HopValid)
  later_1 := by
    -- ▷ ■ P ⊢ ■ ▷ P
    intro P x Hvalid HP
    have HP' : (UPred.later (UPred.plainly P) : UPred M).holds x := HP
    unfold UPred.later at HP'
    show (UPred.plainly (UPred.later P)).holds x
    rw [UPred.plainly_apply]
    intro Hvalid'
    rw [UPred.plainly_apply] at HP'
    have h := HP' Hvalid
    show (UPred.later P).holds Discrete.CMRA.unit
    unfold UPred.later
    exact h
  later_2 := by
    -- ■ ▷ P ⊢ ▷ ■ P
    intro P x Hvalid HP
    have HP' : (UPred.plainly (UPred.later P) : UPred M).holds x := HP
    rw [UPred.plainly_apply] at HP'
    show (UPred.later (UPred.plainly P)).holds x
    unfold UPred.later
    rw [UPred.plainly_apply]
    intro Hvalid'
    have h := HP' Hvalid
    have h' : (UPred.later P).holds Discrete.CMRA.unit := h
    unfold UPred.later at h'
    exact h'

instance pure_plain (φ : Prop) : Iris.BI.Plain (iprop(⌜φ⌝) : UPred M) where
  plain := by
    intro x hx hp
    change (UPred.pure φ).holds x at hp
    change (UPred.plainly (UPred.pure φ)).holds x
    rw [UPred.pure_apply] at hp
    rw [UPred.plainly_apply, UPred.pure_apply]
    exact fun _ _ => hp hx

@[rocq_alias uPred_persistently_impl_plainly, instance]
theorem uPred_persistently_impl_plainly : BIPersistentlyImplPlainly (UPred M) :=
  { persistently_impl_plainly := by
      intro P Q
      change Entails (UPred.imp (UPred.plainly P) (UPred.persistently Q))
        (UPred.persistently (UPred.imp (UPred.plainly P) Q))
      exact UPred.persistently_impl_plainly P Q }

/-- UPred's plainly modality distributes over the Lean BI encoding of
existentials, matching Rocq's `uPred_plainly_exist_1` instance. -/
@[rocq_alias uPred_plainly_exist_1, instance]
theorem uPred_plainly_exist_1 : BIPlainlyExist (UPred M) :=
  { plainly_exist_1 := by
      intro A Ψ x Hvalid Hexists
      have Hexists' :
          (UPred.plainly (UPred.sExists fun P => ∃ a : A, Ψ a = P)).holds x :=
        Hexists
      rw [UPred.plainly_apply] at Hexists'
      show (UPred.sExists fun P => ∃ a : A, UPred.plainly (Ψ a) = P).holds x
      intro _
      rcases Hexists' Hvalid Discrete.CMRA.unit_valid with ⟨P, ⟨a, rfl⟩, HP⟩
      refine ⟨UPred.plainly (Ψ a), ⟨a, rfl⟩, ?_⟩
      rw [UPred.plainly_apply]
      intro _
      exact HP }

instance instBUpd : BUpd (UPred M) where
  bupd := UPred.bupd

@[rocq_alias cris.uPred_bi_bupd]
instance uPred_bi_bupd : BIUpdate (UPred M) where
  intro := by
    intro P x Hvalid HP
    show (UPred.bupd P).holds x
    rw [UPred.bupd_apply]
    exact ⟨x, fun yf Hyf => ⟨Hyf, HP⟩⟩
  mono := by
    intro P Q HPQ x Hvalid Hbupd
    have Hbupd' : (UPred.bupd P : UPred M).holds x := Hbupd
    rw [UPred.bupd_apply] at Hbupd'
    show (UPred.bupd Q).holds x
    rw [UPred.bupd_apply]
    rcases Hbupd' with ⟨x', Hx'⟩
    have Hxunit : ✓ (x • (unit : M)) := by simpa [unit_right_id] using Hvalid
    have Hx'unit := Hx' unit Hxunit
    have Hx'valid : ✓ x' := valid_op_left Hx'unit.1
    have HQ : Q x' := HPQ x' Hx'valid Hx'unit.2
    exact ⟨x', fun yf Hyf => ⟨(Hx' yf Hyf).1, HQ⟩⟩
  trans := by
    intro P x Hvalid Hbupd
    have Hbupd' : (UPred.bupd (UPred.bupd P) : UPred M).holds x := Hbupd
    rw [UPred.bupd_apply] at Hbupd'
    show (UPred.bupd P).holds x
    rw [UPred.bupd_apply]
    rcases Hbupd' with ⟨x', Hx'⟩
    have Hxunit : ✓ (x • (unit : M)) := by simpa [unit_right_id] using Hvalid
    have Hinner := Hx' unit Hxunit
    have Hinner2 : (UPred.bupd P : UPred M).holds x' := Hinner.2
    rw [UPred.bupd_apply] at Hinner2
    rcases Hinner2 with ⟨x'', Hx''⟩
    refine ⟨x'', fun yf Hyf => ?_⟩
    have Hx'yf := Hx' yf Hyf
    exact Hx'' yf Hx'yf.1
  frame_right := by
    intro P R x Hvalid Hsep
    have Hsep' : (UPred.sep (UPred.bupd P) R).holds x := Hsep
    rw [UPred.sep_apply] at Hsep'
    show (UPred.bupd (UPred.sep P R)).holds x
    rw [UPred.bupd_apply]
    rcases Hsep' Hvalid with ⟨x1, x2, hx, Hbupd, HR⟩
    have Hbupd' : (UPred.bupd P : UPred M).holds x1 := Hbupd
    rw [UPred.bupd_apply] at Hbupd'
    rcases Hbupd' with ⟨x1', Hx1'⟩
    refine ⟨x1' • x2, fun yf Hyf => ?_⟩
    have Hsource : ✓ (x1 • (x2 • yf)) := by
      simpa [hx, assoc] using Hyf
    have Hx1' := Hx1' (x2 • yf) Hsource
    have Htarget : ✓ ((x1' • x2) • yf) := by
      simpa [assoc] using Hx1'.1
    refine ⟨Htarget, ?_⟩
    show (UPred.sep P R).holds (x1' • x2)
    rw [UPred.sep_apply]
    intro _
    exact ⟨x1', x2, rfl, Hx1'.2, HR⟩

/-- UPred over a UCMRA is `BIAffine`: `emp` is trivially true (every state
satisfies `emp`), so every proposition entails `emp`. -/
@[rocq_alias cris.uPred_affine, instance]
theorem uPred_affine : BIAffine (UPred M) :=
  { affine := fun P =>
      { affine := by
          intro x _ _
          change UPred.emp.holds x
          unfold UPred.emp
          rw [UPred.pure_apply]
          intro _
          trivial } }

/-- The BIBUpdatePlainly instance, exposing `(|==> ■ P) ⊢ P` at the BI level.

Coq baseline: `theories/iris_system/base_logic/bi.v` (the BiBUpdPlainly instance
is built from `uPred_primitive.bupd_plainly`). -/
@[rocq_alias uPred_bi_bupd_plainly, instance]
theorem uPred_bi_bupd_plainly : BIBUpdatePlainly (UPred M) :=
  { bupd_plainly := by
      intro P
      change Entails (UPred.bupd (UPred.plainly P)) P
      exact UPred.bupd_plainly P }

/-! ### BI-facing re-exports of UPred-specific connectives -/

@[rocq_alias cris.uPred.ownM_op]
theorem ownM_op (a1 a2 : M) :
    UPred.ownM (a1 • a2) = UPred.sep (UPred.ownM a1) (UPred.ownM a2) :=
  UPred.ownM_op_primitive a1 a2

@[rocq_alias cris.uPred.persistently_ownM_core]
theorem persistently_ownM_core (a : M) :
    Entails (UPred.ownM a) (UPred.persistently (UPred.ownM (Discrete.CMRA.core a))) :=
  UPred.persistently_ownM_core_primitive a

@[rocq_alias cris.uPred.ownM_unit]
theorem ownM_unit (P : UPred M) : Entails P (UPred.ownM (Discrete.CMRA.unit : M)) :=
  UPred.ownM_unit_primitive P

@[rocq_alias cris.uPred.bupd_ownM_update]
theorem bupd_ownM_update (x y : M) :
    x ~~>₀ y → Entails (UPred.ownM x) (UPred.bupd (UPred.ownM y)) :=
  fun Hup => UPred.bupd_ownM_update_primitive Hup

@[rocq_alias uPred.bupd_ownM_update_2]
theorem bupd_ownM_update_2 (x y : M)
    (UPD : Entails (UPred.ownM x) (UPred.bupd (UPred.ownM y))) (VAL : ✓ x) : ✓ y :=
  UPred.bupd_ownM_update_2_primitive UPD VAL

@[rocq_alias uPred.bupd_ownM_update_3]
theorem bupd_ownM_update_3 (x : M) (P Q : UPred M)
    (UPD : Entails (UPred.ownM x) (UPred.bupd (UPred.sep P Q))) (VALID : ✓ x) :
    ∃ y z : M,
      Entails (UPred.ownM x)
        (UPred.bupd (UPred.sep (UPred.ownM y) (UPred.ownM z))) ∧
      Entails (UPred.ownM y) P ∧ Entails (UPred.ownM z) Q :=
  UPred.bupd_ownM_update_3_primitive UPD VALID

@[rocq_alias uPred.ownM_pure_soundness]
theorem ownM_pure_soundness (x : M) (φ : Prop) (VALID : ✓ x)
    (DERIV : Entails (UPred.ownM x) (UPred.pure φ)) : φ :=
  UPred.ownM_pure_soundness_primitive VALID DERIV

@[rocq_alias uPred.ownM_general_soundness]
theorem ownM_general_soundness (x : M) (P : UPred M) (VALID : ✓ x)
    (DERIV : Entails (UPred.ownM x) P) : P x :=
  UPred.ownM_general_soundness_primitive VALID DERIV

@[rocq_alias cris.uPred.ownM_valid]
theorem ownM_valid (a : M) : Entails (UPred.ownM a) (UPred.pure (✓ a)) :=
  UPred.ownM_valid_primitive a

@[rocq_alias uPred.pure_soundness]
theorem pure_soundness (φ : Prop) :
    Entails (UPred.emp : UPred M) (UPred.pure φ) → φ :=
  UPred.pure_soundness_primitive

@[rocq_alias uPred.later_soundness]
theorem later_soundness (P : UPred M) :
    Entails (UPred.emp : UPred M) (UPred.later P) →
      Entails (UPred.emp : UPred M) P :=
  UPred.later_soundness_primitive P

@[rocq_alias uPred.later_eq]
theorem later_eq (P : UPred M) : UPred.later P = P :=
  UPred.later_eq_primitive P

end UPred

namespace UPred

/-! The Rocq BI library packages its laws through separate mixin records.
Lean's setoid-free Iris interface merges those records into the `BI`,
`BIPlainly`, and `BIUpdate` classes.  These opaque witnesses preserve the
Rocq declaration names and their explicit `M` binder at that boundary. -/

@[rocq_alias uPred_bi_mixin]
opaque uPred_bi_mixin (M : Type u) [UCMRA M] : BI (UPred M) := inferInstance

@[rocq_alias uPred_bi_persistently_mixin]
opaque uPred_bi_persistently_mixin (M : Type u) [UCMRA M] : BI (UPred M) :=
  inferInstance

@[rocq_alias uPred_bi_later_mixin]
opaque uPred_bi_later_mixin (M : Type u) [UCMRA M] : BI (UPred M) := inferInstance

@[rocq_alias uPred_plainly_mixin]
opaque uPred_plainly_mixin (M : Type u) [UCMRA M] : BIPlainly (UPred M) :=
  inferInstance

@[rocq_alias uPred_bupd_mixin]
opaque uPred_bupd_mixin (M : Type u) [UCMRA M] : BIUpdate (UPred M) := inferInstance

/-- Rocq packages this law as `BiPureForall`.  Lean Iris proves it for every
BI, so the concrete UPred witness is retained as an opaque named theorem. -/
@[rocq_alias uPred_pure_forall]
theorem uPred_pure_forall (M : Type u) [UCMRA M] {A : Type u} (φ : A → Prop) :
    BIBase.Entails
      (BIBase.«forall» (PROP := UPred M) fun x : A =>
        BIBase.pure (PROP := UPred M) (φ x))
      (BIBase.pure (PROP := UPred M) (∀ x : A, φ x)) :=
  Iris.BI.pure_forall.2

set_option linter.unusedVariables false in
/-- Transparent setoid-free image of Rocq's exported `ownM_ne` instance. -/
@[rocq_alias cris.uPred.ownM_ne]
def ownM_ne_inst (M : Type u) [UCMRA M] :
    ∀ (n : Nat) (a b : M), a = b → UPred.ownM a = UPred.ownM b :=
  fun n a b Ha => UPred.ownM_ne n a b Ha

/-- Transparent setoid-free image of the `ownM_proper` instance restated by
`base_logic/bi.v`. Its short Rocq name is reused by `derived.v`; Lean's flat
alias registry records that short alias on the derived instance. -/
def ownM_proper_inst (M : Type u) [UCMRA M] :
    ∀ a b : M, a = b → UPred.ownM a = UPred.ownM b :=
  fun a b Ha => UPred.ownM_proper_primitive a b Ha

end UPred
end CRIS
