/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import CRIS.IrisCompat.Algebra.CMRA
public import CRIS.IrisCompat.Algebra.Updates
public import CRIS.IrisCompat.Std.Base
meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS
open Iris Iris.Discrete Iris.Discrete.CMRA

/--
The non-step-indexed version of Iris `uPred` used by the CRIS fork.

The carrier is a monotone predicate over resources.  Invalid resources satisfy
every predicate, following the canonical-representative trick used by Iris.
-/
@[ext, rocq_alias cris.uPred]
structure UPred (M : Type u) [UCMRA M] where
  holds : M → Prop
  invalid : ∀ x, ¬ ✓ x → holds x
  mono : ∀ {x y}, holds x → x ≼ y → holds y

namespace UPred

instance [UCMRA M] : CoeFun (UPred M) (fun _ => M → Prop) where
  coe P := P.holds

@[rocq_alias cris.uPredO]
abbrev O (M : Type u) [UCMRA M] : Type u :=
  UPred M

@[rocq_alias uPred_equiv']
def Equiv [UCMRA M] (P Q : UPred M) : Prop :=
  ∀ x, ✓ x → (P x ↔ Q x)

/-- Rocq's local `Equiv (uPred M)` instance, kept as an explicit value in the
setoid-free Lean port. -/
@[rocq_alias uPred_equiv, reducible]
def equivInst [UCMRA M] : Iris.Std.Equiv (UPred M) where
  equiv := UPred.Equiv

@[rocq_alias uPred_equiv_equivalence]
theorem equiv_equivalence [UCMRA M] : Equivalence (@UPred.Equiv M _) := by
  constructor
  · intro P x _
    rfl
  · intro P Q HPQ x Hx
    exact (HPQ x Hx).symm
  · intro P Q Q' HPQ HQQ' x Hx
    exact (HPQ x Hx).trans (HQQ' x Hx)

theorem equiv_iff_eq [UCMRA M] (P Q : UPred M) : Equiv P Q ↔ P = Q := by
  constructor
  · intro HPQ
    cases P with
    | mk Ph Pi Pm =>
    cases Q with
    | mk Qh Qi Qm =>
      have hholds : Ph = Qh := by
        funext x
        apply propext
        by_cases Hv : ✓ x
        · exact HPQ x Hv
        · constructor
          · intro _; exact Qi x Hv
          · intro _; exact Pi x Hv
      subst hholds
      congr
      all_goals apply proof_irrel
  · intro HPQ
    subst HPQ
    intro _ _
    rfl

@[rocq_alias cris.uPred_holds_ne]
theorem holds_ne [UCMRA M] (P Q : UPred M) (x : M) :
    Equiv P Q → ✓ x → Q x → P x := by
  intro HPQ Hx HQ
  exact (HPQ x Hx).mpr HQ

@[rocq_alias cris.uPred_entails]
def Entails [UCMRA M] (P Q : UPred M) : Prop :=
  ∀ x, ✓ x → P x → Q x

/-- Completion of a discrete UPred chain. Rocq's `chain` proof is erased by
the setoid-free Lean OFE translation, leaving its carrier sequence. -/
@[rocq_alias uPred_compl]
def compl [UCMRA M] (c : Nat → UPred M) : UPred M := c 0

/-- Setoid-free image of Rocq's `Cofe (uPredO M)` instance: a discrete COFE
is completely determined by its completion operation. -/
@[rocq_alias cris.uPred_cofe]
def cofe [UCMRA M] : (Nat → UPred M) → UPred M := compl

@[rocq_alias uPred_proper]
theorem proper [UCMRA M] (P : UPred M) (x1 x2 : M) (Hx : x1 = x2) :
    P x1 ↔ P x2 := by
  cases Hx
  rfl

@[refl]
theorem entails_refl [UCMRA M] (P : UPred M) : Entails P P :=
  fun _ _ HP => HP

theorem entails_trans [UCMRA M] {P Q R : UPred M} :
    Entails P Q → Entails Q R → Entails P R := by
  intro HPQ HQR x Hvalid HP
  exact HQR x Hvalid (HPQ x Hvalid HP)

theorem entails_antisymm [UCMRA M] {P Q : UPred M}
    (HPQ : Entails P Q) (HQP : Entails Q P) : P = Q :=
  (equiv_iff_eq P Q).mp fun x Hvalid => ⟨HPQ x Hvalid, HQP x Hvalid⟩

@[rocq_alias cris.uPred_primitive.entails_po]
theorem entails_po [UCMRA M] : Iris.Std.Preorder (@Entails M _) where
  refl := fun {P} => entails_refl P
  trans := fun {_ _ _} HP HQ => entails_trans HP HQ

@[rocq_alias uPred_primitive.entails_anti_sym]
theorem entails_anti_sym [UCMRA M] :
    Iris.Std.AntiSymm (@UPred.Equiv M _) (@Entails M _) where
  anti_symm := fun HPQ HQP x Hx => ⟨HPQ x Hx, HQP x Hx⟩

@[rocq_alias uPred_primitive.equiv_entails]
theorem equiv_entails [UCMRA M] (P Q : UPred M) :
    P = Q ↔ Entails P Q ∧ Entails Q P := by
  constructor
  · intro h
    subst h
    exact ⟨entails_refl P, entails_refl P⟩
  · intro h
    exact entails_antisymm h.1 h.2

@[rocq_alias uPred_map]
def map [UCMRA M1] [UCMRA M2] (f : M2 -D> M1) (P : UPred M1) : UPred M2 where
  holds x := ✓ x → P (f x)
  invalid _ Hinvalid Hvalid := False.elim (Hinvalid Hvalid)
  mono HP Hinc Hvalid :=
    P.mono (HP (valid_of_included Hinc Hvalid)) (Discrete.CMRA.Hom.mono f Hinc)

@[rocq_alias uPred_map_ne]
theorem map_ne [UCMRA M1] [UCMRA M2] (f : M2 -D> M1) (P Q : UPred M1)
    (HPQ : P = Q) : map f P = map f Q := by
  cases HPQ
  rfl

@[rocq_alias uPred_map_id]
theorem map_id [UCMRA M] (P : UPred M) : map Discrete.CMRA.Hom.id P = P := by
  apply (equiv_iff_eq _ _).mp
  intro x Hx
  change (✓ x → P x) ↔ P x
  exact ⟨fun HP => HP Hx, fun HP _ => HP⟩

@[rocq_alias uPred_map_compose]
theorem map_compose [UCMRA M1] [UCMRA M2] [UCMRA M3]
    (f : M1 -D> M2) (g : M2 -D> M3) (P : UPred M3) :
    map (Discrete.CMRA.Hom.comp g f) P = map f (map g P) := by
  apply (equiv_iff_eq _ _).mp
  intro x Hx
  change (✓ x → P (g (f x))) ↔ (✓ x → ✓ (f x) → P (g (f x)))
  constructor
  · intro HP Hx' _
    exact HP Hx'
  · intro HP Hx'
    exact HP Hx' (f.valid Hx')

@[rocq_alias uPred_map_ext]
theorem map_ext [UCMRA M1] [UCMRA M2] (f g : M1 -D> M2)
    (Hf : ∀ x, f x = g x) (P : UPred M2) : map f P = map g P := by
  apply (equiv_iff_eq _ _).mp
  intro x _
  change (✓ x → P (f x)) ↔ (✓ x → P (g x))
  rw [Hf x]

@[rocq_alias cris.uPredO_map]
def O_map [UCMRA M1] [UCMRA M2] (f : M2 -D> M1) : O M1 → O M2 := map f

@[rocq_alias uPredO_map_ne]
theorem O_map_ne [UCMRA M1] [UCMRA M2] (f g : M2 -D> M1) (Hfg : f = g) :
    O_map f = O_map g := by
  cases Hfg
  rfl

@[rocq_alias uPred_pure_def, rocq_alias cris.uPred_pure]
def pure [UCMRA M] (φ : Prop) : UPred M where
  holds x := ✓ x → φ
  invalid _ Hinvalid Hvalid := False.elim (Hinvalid Hvalid)
  mono HP Hinc Hvalid := HP (valid_of_included Hinc Hvalid)

@[rocq_alias uPred_and_def, rocq_alias cris.uPred_and]
def and [UCMRA M] (P Q : UPred M) : UPred M where
  holds x := P x ∧ Q x
  invalid x Hinvalid := ⟨P.invalid x Hinvalid, Q.invalid x Hinvalid⟩
  mono HPQ Hinc := ⟨P.mono HPQ.1 Hinc, Q.mono HPQ.2 Hinc⟩

@[rocq_alias uPred_or_def, rocq_alias cris.uPred_or]
def or [UCMRA M] (P Q : UPred M) : UPred M where
  holds x := P x ∨ Q x
  invalid x Hinvalid := Or.inl (P.invalid x Hinvalid)
  mono HPQ Hinc :=
    HPQ.elim (fun HP => Or.inl (P.mono HP Hinc)) (fun HQ => Or.inr (Q.mono HQ Hinc))

@[rocq_alias uPred_impl_def, rocq_alias cris.uPred_impl]
def imp [UCMRA M] (P Q : UPred M) : UPred M where
  holds x := ∀ x', x ≼ x' → ✓ x' → P x' → Q x'
  invalid _ Hinvalid _ Hinc Hvalid _ :=
    False.elim (Hinvalid (valid_of_included Hinc Hvalid))
  mono HPQ Hinc12 x3 Hinc23 Hvalid HP :=
    HPQ x3 (Included.trans Hinc12 Hinc23) Hvalid HP

@[rocq_alias uPred_forall_def, rocq_alias cris.uPred_forall]
def all [UCMRA M] {A : Type v} (Ψ : A → UPred M) : UPred M where
  holds x := ∀ a, Ψ a x
  invalid x Hinvalid a := (Ψ a).invalid x Hinvalid
  mono HΨ Hinc a := (Ψ a).mono (HΨ a) Hinc

@[rocq_alias uPred_exist_def, rocq_alias cris.uPred_exist]
def ex [UCMRA M] {A : Type v} (Ψ : A → UPred M) : UPred M where
  holds x := ✓ x → ∃ a, Ψ a x
  invalid _ Hinvalid Hvalid := False.elim (Hinvalid Hvalid)
  mono HΨ Hinc Hvalid := by
    rcases HΨ (valid_of_included Hinc Hvalid) with ⟨a, HΨa⟩
    exact ⟨a, (Ψ a).mono HΨa Hinc⟩

@[rocq_alias uPred_internal_eq_def, rocq_alias uPred_internal_eq]
def internalEq [UCMRA M] {A : Type v} (a b : A) : UPred M where
  holds x := ✓ x → a = b
  invalid _ Hinvalid Hvalid := False.elim (Hinvalid Hvalid)
  mono HP Hinc Hvalid := HP (valid_of_included Hinc Hvalid)

@[rocq_alias uPred_sep_def, rocq_alias cris.uPred_sep]
def sep [UCMRA M] (P Q : UPred M) : UPred M where
  holds x := ✓ x → ∃ x1 : M, ∃ x2 : M, x = x1 • x2 ∧ P x1 ∧ Q x2
  invalid _ Hinvalid Hvalid := False.elim (Hinvalid Hvalid)
  mono HP Hinc Hvalid := by
    rcases Hinc with ⟨z, rfl⟩
    have HvalidLeft : ✓ _ := valid_op_left Hvalid
    rcases HP HvalidLeft with ⟨x1, x2, hxeq, HPx1, HQx2⟩
    refine ⟨x1, x2 • z, ?_, HPx1, ?_⟩
    · rw [hxeq]; exact Discrete.CMRA.assoc.symm
    · exact Q.mono HQx2 (inc_op_left x2 z)

@[rocq_alias uPred_wand_def, rocq_alias cris.uPred_wand]
def wand [UCMRA M] (P Q : UPred M) : UPred M where
  holds x := ∀ x', ✓ (x • x') → P x' → Q (x • x')
  invalid x Hinvalid x' _ _ :=
    Q.invalid (x • x') (fun Hvalid => Hinvalid (valid_op_left Hvalid))
  mono HPQ Hinc x3 Hvalid HP :=
    Q.mono (HPQ x3 (valid_of_included (op_mono_left x3 Hinc) Hvalid) HP)
      (op_mono_left x3 Hinc)

@[rocq_alias uPred_plainly_def, rocq_alias uPred_plainly]
def plainly [UCMRA M] (P : UPred M) : UPred M where
  holds x := ✓ x → P unit
  invalid _ Hinvalid Hvalid := False.elim (Hinvalid Hvalid)
  mono HP Hinc Hvalid := HP (valid_of_included Hinc Hvalid)

@[rocq_alias uPred_persistently_def, rocq_alias cris.uPred_persistently]
def persistently [UCMRA M] (P : UPred M) : UPred M where
  holds x := ✓ x → P (core x)
  invalid _ Hinvalid Hvalid := False.elim (Hinvalid Hvalid)
  mono HP Hinc Hvalid :=
    P.mono (HP (valid_of_included Hinc Hvalid)) (core_mono Hinc)

/-- The `later` modality is the identity in the non-step-indexed version. -/
@[rocq_alias uPred_later_def, rocq_alias cris.uPred_later]
def later [UCMRA M] (P : UPred M) : UPred M :=
  P

@[simp]
theorem later_apply [UCMRA M] (P : UPred M) (x : M) : later P x = P x :=
  rfl

@[rocq_alias uPred_ownM_def, rocq_alias cris.uPred_ownM]
def ownM [UCMRA M] (a : M) : UPred M where
  holds x := ✓ x → a ≼ x
  invalid _ Hinvalid Hvalid := False.elim (Hinvalid Hvalid)
  mono HP Hinc Hvalid := Included.trans (HP (valid_of_included Hinc Hvalid)) Hinc

@[rocq_alias uPred_cmra_valid_def]
def cmraValid [UCMRA M] {A : Type v} [CMRA A] (a : A) : UPred M where
  holds x := ✓ x → ✓ a
  invalid _ Hinvalid Hvalid := False.elim (Hinvalid Hvalid)
  mono HP Hinc Hvalid := HP (valid_of_included Hinc Hvalid)

@[rocq_alias uPred_bupd_def, rocq_alias cris.uPred_bupd]
def bupd [UCMRA M] (Q : UPred M) : UPred M where
  holds x := ∃ x', ∀ yf, ✓ (x • yf) → ✓ (x' • yf) ∧ Q x'
  invalid x Hinvalid := by
    refine ⟨x, fun yf Hvalid => ?_⟩
    exact False.elim (Hinvalid (valid_op_left Hvalid))
  mono HQ Hinc := by
    rcases HQ with ⟨x', Hx'⟩
    refine ⟨x', fun yf Hvalid => ?_⟩
    exact Hx' yf (valid_of_included (op_mono_left yf Hinc) Hvalid)

def emp [UCMRA M] : UPred M := pure True

/-! ## Primitive lemmas

This section ports the model-level lemmas from
`theories/iris_system/base_logic/upred.v`.  The proofs work directly on the
unfolded definitions (no proof-mode tactics), so they remain available before
the BI / proof-mode layer is built on top of `UPred`. -/

section primitives
variable [UCMRA M]

/-! ### Non-expansiveness and properness

The Rocq development states these laws using OFE distances.  CRIS's Lean Iris
uses Leibniz equality for the corresponding setoid-free carriers, so the
distance index is proof-irrelevant here.  It is nevertheless retained, with
the same binder name, wherever it is part of the Rocq declaration's surface.
-/

set_option linter.unusedVariables false in
@[rocq_alias uPred_primitive.pure_ne]
theorem pure_ne (n : Nat) (φ1 φ2 : Prop) (Hφ : φ1 ↔ φ2) :
    pure (M := M) φ1 = pure φ2 := by
  have H : φ1 = φ2 := propext Hφ
  cases H
  rfl

set_option linter.unusedVariables false in
@[rocq_alias uPred_primitive.and_ne]
theorem and_ne (n : Nat) (P P' : UPred M) (HP : P = P')
    (Q Q' : UPred M) (HQ : Q = Q') :
    UPred.and P Q = UPred.and P' Q' := by
  cases HP
  cases HQ
  rfl

set_option linter.unusedVariables false in
@[rocq_alias uPred_primitive.or_ne]
theorem or_ne (n : Nat) (P P' : UPred M) (HP : P = P')
    (Q Q' : UPred M) (HQ : Q = Q') :
    UPred.or P Q = UPred.or P' Q' := by
  cases HP
  cases HQ
  rfl

set_option linter.unusedVariables false in
@[rocq_alias uPred_primitive.impl_ne]
theorem impl_ne (n : Nat) (P P' : UPred M) (HP : P = P')
    (Q Q' : UPred M) (HQ : Q = Q') :
    UPred.imp P Q = UPred.imp P' Q' := by
  cases HP
  cases HQ
  rfl

set_option linter.unusedVariables false in
@[rocq_alias uPred_primitive.sep_ne]
theorem sep_ne (n : Nat) (P P' : UPred M) (HP : P = P')
    (Q Q' : UPred M) (HQ : Q = Q') :
    UPred.sep P Q = UPred.sep P' Q' := by
  cases HP
  cases HQ
  rfl

set_option linter.unusedVariables false in
@[rocq_alias uPred_primitive.wand_ne]
theorem wand_ne (n : Nat) (P P' : UPred M) (HP : P = P')
    (Q Q' : UPred M) (HQ : Q = Q') :
    UPred.wand P Q = UPred.wand P' Q' := by
  cases HP
  cases HQ
  rfl

@[rocq_alias uPred_primitive.internal_eq_ne]
theorem internal_eq_ne (A : Type v) (x x' : A) (Hx : x = x')
    (y y' : A) (Hy : y = y') :
    internalEq (M := M) x y = internalEq x' y' := by
  cases Hx
  cases Hy
  rfl

set_option linter.unusedVariables false in
@[rocq_alias uPred_primitive.forall_ne]
theorem forall_ne (A : Type v) (n : Nat) (Ψ1 Ψ2 : A → UPred M)
    (HΨ : ∀ a, Ψ1 a = Ψ2 a) :
    UPred.all Ψ1 = UPred.all Ψ2 := by
  have H : Ψ1 = Ψ2 := funext HΨ
  cases H
  rfl

set_option linter.unusedVariables false in
@[rocq_alias uPred_primitive.exist_ne]
theorem exist_ne (A : Type v) (n : Nat) (Ψ1 Ψ2 : A → UPred M)
    (HΨ : ∀ a, Ψ1 a = Ψ2 a) :
    UPred.ex Ψ1 = UPred.ex Ψ2 := by
  have H : Ψ1 = Ψ2 := funext HΨ
  cases H
  rfl

set_option linter.unusedVariables false in
@[rocq_alias uPred_primitive.later_ne]
theorem later_ne (n : Nat) (P1 P2 : UPred M) (HP : P1 = P2) :
    UPred.later P1 = UPred.later P2 := by
  cases HP
  rfl

set_option linter.unusedVariables false in
@[rocq_alias uPred_primitive.plainly_ne]
theorem plainly_ne (n : Nat) (P1 P2 : UPred M) (HP : P1 = P2) :
    UPred.plainly P1 = UPred.plainly P2 := by
  cases HP
  rfl

set_option linter.unusedVariables false in
@[rocq_alias cris.uPred_primitive.persistently_ne]
theorem persistently_ne (n : Nat) (P1 P2 : UPred M) (HP : P1 = P2) :
    UPred.persistently P1 = UPred.persistently P2 := by
  cases HP
  rfl

set_option linter.unusedVariables false in
@[rocq_alias cris.uPred_primitive.ownM_ne]
theorem ownM_ne (n : Nat) (a b : M) (Ha : a = b) :
    ownM a = ownM b := by
  cases Ha
  rfl

@[rocq_alias uPred_primitive.ownM_proper]
theorem ownM_proper_primitive (a b : M) (Ha : a = b) : ownM a = ownM b := by
  cases Ha
  rfl

set_option linter.unusedVariables false in
@[rocq_alias cris.uPred_primitive.bupd_ne]
theorem bupd_ne (n : Nat) (P Q : UPred M) (HPQ : P = Q) :
    UPred.bupd P = UPred.bupd Q := by
  cases HPQ
  rfl

/-! ### Pure -/

@[rocq_alias uPred_primitive.pure_intro]
theorem pure_intro {φ : Prop} {P : UPred M} : φ → Entails P (pure φ) :=
  fun Hφ _ _ _ _ => Hφ

@[rocq_alias uPred_primitive.pure_elim']
theorem pure_elim' {φ : Prop} {P : UPred M} :
    (φ → Entails (emp : UPred M) P) → Entails (pure φ) P := by
  intro HP x Hvalid Hpure
  exact HP (Hpure Hvalid) x Hvalid (fun _ => trivial)

set_option linter.unusedVariables false in
@[rocq_alias uPred_primitive.pure_forall_2]
theorem pure_forall_2 {A : Type v} (φ : A → Prop) :
    Entails (UPred.all fun x => pure (φ x)) (pure (∀ x : A, φ x) : UPred M) :=
  fun x Hx Hφ _ a => Hφ a Hx

/-! ### And -/

@[rocq_alias uPred_primitive.and_elim_l]
theorem and_elim_l {P Q : UPred M} : Entails (UPred.and P Q) P := fun _ _ HPQ => HPQ.1

@[rocq_alias uPred_primitive.and_elim_r]
theorem and_elim_r {P Q : UPred M} : Entails (UPred.and P Q) Q := fun _ _ HPQ => HPQ.2

@[rocq_alias uPred_primitive.and_intro]
theorem and_intro {P Q R : UPred M} :
    Entails P Q → Entails P R → Entails P (UPred.and Q R) :=
  fun HPQ HPR x Hv HP => ⟨HPQ x Hv HP, HPR x Hv HP⟩

/-! ### Or -/

@[rocq_alias uPred_primitive.or_intro_l]
theorem or_intro_l {P Q : UPred M} : Entails P (UPred.or P Q) := fun _ _ HP => Or.inl HP

@[rocq_alias uPred_primitive.or_intro_r]
theorem or_intro_r {P Q : UPred M} : Entails Q (UPred.or P Q) := fun _ _ HQ => Or.inr HQ

@[rocq_alias uPred_primitive.or_elim]
theorem or_elim {P Q R : UPred M} :
    Entails P R → Entails Q R → Entails (UPred.or P Q) R := by
  intro HP HQ x Hv HPQ
  cases HPQ with
  | inl HP' => exact HP x Hv HP'
  | inr HQ' => exact HQ x Hv HQ'

/-! ### Implication -/

@[rocq_alias uPred_primitive.impl_intro_r]
theorem impl_intro_r (P Q R : UPred M) :
    Entails (UPred.and P Q) R → Entails P (UPred.imp Q R) := by
  intro HQ x Hx HP x' Hxx' Hx' HQ'
  exact HQ x' Hx' ⟨P.mono HP Hxx', HQ'⟩

@[rocq_alias uPred_primitive.impl_elim_l']
theorem impl_elim_l' (P Q R : UPred M) :
    Entails P (UPred.imp Q R) → Entails (UPred.and P Q) R := by
  intro HP x Hx HPQ
  exact HP x Hx HPQ.1 x (inc_refl x) Hx HPQ.2

/-! ### Forall / Exists -/

@[rocq_alias uPred_primitive.forall_intro]
theorem all_intro {A : Type v} {Ψ : A → UPred M} {P : UPred M}
    (h : ∀ a, Entails P (Ψ a)) : Entails P (UPred.all Ψ) :=
  fun x Hv HP a => h a x Hv HP

@[rocq_alias uPred_primitive.forall_elim]
theorem all_elim {A : Type v} {Ψ : A → UPred M} (a : A) : Entails (UPred.all Ψ) (Ψ a) :=
  fun _ _ Hforall => Hforall a

@[rocq_alias uPred_primitive.exist_intro]
theorem ex_intro {A : Type v} {Ψ : A → UPred M} (a : A) : Entails (Ψ a) (UPred.ex Ψ) :=
  fun _ _ HP _ => ⟨a, HP⟩

@[rocq_alias uPred_primitive.exist_elim]
theorem ex_elim {A : Type v} {Ψ : A → UPred M} {Q : UPred M}
    (h : ∀ a, Entails (Ψ a) Q) : Entails (UPred.ex Ψ) Q := by
  intro x Hv Hex
  rcases Hex Hv with ⟨a, HΨ⟩
  exact h a x Hv HΨ

/-! ### Sep -/

@[rocq_alias uPred_primitive.sep_mono]
theorem sep_mono (P P' Q Q' : UPred M) :
    Entails P Q → Entails P' Q' → Entails (UPred.sep P P') (UPred.sep Q Q') := by
  intro HQ HQ' x Hx HPP' Hx'
  rcases HPP' Hx with ⟨x1, x2, EQ, HP, HP'⟩
  have Hx12 : ✓ (x1 • x2) := by rw [← EQ]; exact Hx'
  exact ⟨x1, x2, EQ, HQ x1 (valid_op_left Hx12) HP,
    HQ' x2 (valid_op_right Hx12) HP'⟩

@[rocq_alias uPred_primitive.True_sep_1]
theorem true_sep_1 (P : UPred M) : Entails P (UPred.sep (pure True) P) := by
  intro x _ HP _
  exact ⟨Discrete.CMRA.core x, x, (Discrete.CMRA.core_op x).symm, fun _ => True.intro, HP⟩

@[rocq_alias uPred_primitive.True_sep_2]
theorem true_sep_2 {P : UPred M} : Entails (UPred.sep (pure True) P) P := by
  intro x Hv Hsep
  rcases Hsep Hv with ⟨x1, x2, hx, _, HP⟩
  exact P.mono HP ⟨x1, by rw [hx, Discrete.CMRA.comm]⟩

@[rocq_alias uPred_primitive.sep_comm']
theorem sep_comm' (P Q : UPred M) : Entails (UPred.sep P Q) (UPred.sep Q P) := by
  intro x Hx HPQ _
  rcases HPQ Hx with ⟨x1, x2, EQ, HP, HQ⟩
  exact ⟨x2, x1, EQ.trans Discrete.CMRA.comm, HQ, HP⟩

@[rocq_alias uPred_primitive.sep_assoc']
theorem sep_assoc' (P Q R : UPred M) :
    Entails (UPred.sep (UPred.sep P Q) R) (UPred.sep P (UPred.sep Q R)) := by
  intro x Hx HPQR _
  rcases HPQR Hx with ⟨x1, x2, Hx, HPQ, HR⟩
  have Hx1x2 : ✓ (x1 • x2) := by rw [← Hx]; assumption
  rcases HPQ (valid_op_left Hx1x2) with ⟨y1, y2, Hy, HP, HQ⟩
  refine ⟨y1, y2 • x2, ?_, HP, ?_⟩
  · calc
      x = x1 • x2 := Hx
      _ = (y1 • y2) • x2 := congrArg (fun z => z • x2) Hy
      _ = y1 • (y2 • x2) := Discrete.CMRA.assoc.symm
  · intro _
    exact ⟨y2, x2, rfl, HQ, HR⟩

@[rocq_alias uPred_primitive.wand_intro_r]
theorem wand_intro_r (P Q R : UPred M) :
    Entails (UPred.sep P Q) R → Entails P (UPred.wand Q R) := by
  intro HPQR x Hx HP x' Hxx' HQ
  exact HPQR (x • x') Hxx' (fun _ => ⟨x, x', rfl, HP, HQ⟩)

@[rocq_alias uPred_primitive.wand_elim_l']
theorem wand_elim_l' (P Q R : UPred M) :
    Entails P (UPred.wand Q R) → Entails (UPred.sep P Q) R := by
  intro HPQR x Hx HPQ
  rcases HPQ Hx with ⟨x1, x2, EQ, HP, HQ⟩
  have Hx1x2 : ✓ (x1 • x2) := by rw [← EQ]; exact Hx
  rw [EQ]
  exact HPQR x1 (valid_op_left Hx1x2) HP x2 Hx1x2 HQ

/-! ### Persistently -/

@[rocq_alias uPred_primitive.persistently_mono]
theorem persistently_mono (P Q : UPred M) :
    Entails P Q → Entails (UPred.persistently P) (UPred.persistently Q) := by
  intro HP x Hx HP' _
  exact HP (Discrete.CMRA.core x) (Discrete.CMRA.core_valid Hx) (HP' Hx)

@[rocq_alias cris.uPred_primitive.persistently_elim]
theorem persistently_elim (P : UPred M) : Entails (UPred.persistently P) P := by
  intro x Hx HP
  exact P.mono (HP Hx) (Discrete.CMRA.core_inc_self x)

@[rocq_alias uPred_primitive.persistently_idemp_2]
theorem persistently_idemp_2 (P : UPred M) :
    Entails (UPred.persistently P) (UPred.persistently (UPred.persistently P)) := by
  intro x Hx HP _ _
  rw [Discrete.CMRA.core_idem]
  exact HP Hx

@[rocq_alias uPred_primitive.persistently_forall_2]
theorem persistently_forall_2 {A : Type v} (Ψ : A → UPred M) :
    Entails (UPred.all fun a => UPred.persistently (Ψ a))
      (UPred.persistently (UPred.all Ψ)) := by
  intro x Hx HΨ _ a
  exact HΨ a Hx

@[rocq_alias uPred_primitive.persistently_exist_1]
theorem persistently_exist_1 {A : Type v} (Ψ : A → UPred M) :
    Entails (UPred.persistently (UPred.ex Ψ))
      (UPred.ex fun a => UPred.persistently (Ψ a)) := by
  intro x Hx HΨ _
  rcases HΨ Hx (Discrete.CMRA.core_valid Hx) with ⟨a, HΨa⟩
  exact ⟨a, fun _ => HΨa⟩

@[rocq_alias uPred_primitive.persistently_and_sep_l_1]
theorem persistently_and_sep_l_1 (P Q : UPred M) :
    Entails (UPred.and (UPred.persistently P) Q) (UPred.sep P Q) := by
  intro x Hx HPQ _
  exact ⟨Discrete.CMRA.core x, x, (Discrete.CMRA.core_op x).symm, HPQ.1 Hx, HPQ.2⟩

/-! ### Plainly -/

@[rocq_alias uPred_primitive.plainly_mono]
theorem plainly_mono (P Q : UPred M) :
    Entails P Q → Entails (UPred.plainly P) (UPred.plainly Q) := by
  intro HP x Hx HP' _
  exact HP Discrete.CMRA.unit Discrete.CMRA.unit_valid (HP' Hx)

@[rocq_alias uPred_primitive.plainly_elim_persistently]
theorem plainly_elim_persistently (P : UPred M) :
    Entails (UPred.plainly P) (UPred.persistently P) := by
  intro x Hx HP _
  exact P.mono (HP Hx) (Discrete.CMRA.unit_least _)

@[rocq_alias uPred_primitive.plainly_idemp_2]
theorem plainly_idemp_2 (P : UPred M) :
    Entails (UPred.plainly P) (UPred.plainly (UPred.plainly P)) := by
  intro x Hx HP _ _
  exact HP Hx

@[rocq_alias uPred_primitive.plainly_forall_2]
theorem plainly_forall_2 {A : Type v} (Ψ : A → UPred M) :
    Entails (UPred.all fun a => UPred.plainly (Ψ a))
      (UPred.plainly (UPred.all Ψ)) := by
  intro x Hx HΨ _ a
  exact HΨ a Hx

@[rocq_alias uPred_primitive.plainly_exist_1]
theorem plainly_exist_1 {A : Type v} (Ψ : A → UPred M) :
    Entails (UPred.plainly (UPred.ex Ψ)) (UPred.ex fun a => UPred.plainly (Ψ a)) := by
  intro x Hx HΨ _
  rcases HΨ Hx Discrete.CMRA.unit_valid with ⟨a, HΨa⟩
  exact ⟨a, fun _ => HΨa⟩

@[rocq_alias cris.uPred_primitive.prop_ext_2]
theorem prop_ext_2 (P Q : UPred M) :
    Entails
      (UPred.plainly (UPred.and (UPred.wand P Q) (UPred.wand Q P)))
      (UPred.internalEq P Q) := by
  intro x Hx HPQ _
  rcases HPQ Hx with ⟨HPQ, HQP⟩
  apply entails_antisymm
  · intro y Hy HP
    have Huy : ✓ (Discrete.CMRA.unit • y) := by rw [Discrete.CMRA.unit_left_id]; exact Hy
    have HQ := HPQ y Huy HP
    rw [Discrete.CMRA.unit_left_id] at HQ
    exact HQ
  · intro y Hy HQ
    have Huy : ✓ (Discrete.CMRA.unit • y) := by rw [Discrete.CMRA.unit_left_id]; exact Hy
    have HP := HQP y Huy HQ
    rw [Discrete.CMRA.unit_left_id] at HP
    exact HP

@[rocq_alias uPred_primitive.persistently_impl_plainly]
theorem persistently_impl_plainly (P Q : UPred M) :
    Entails (UPred.imp (UPred.plainly P) (UPred.persistently Q))
      (UPred.persistently (UPred.imp (UPred.plainly P) Q)) := by
  intro x Hx HPQ _ x' Hcore Hx' HP
  have HQcore : Q (Discrete.CMRA.core x) :=
    HPQ x (inc_refl x) Hx (fun _ => HP Hx') Hx
  exact Q.mono HQcore Hcore

@[rocq_alias uPred_primitive.plainly_impl_plainly]
theorem plainly_impl_plainly (P Q : UPred M) :
    Entails (UPred.imp (UPred.plainly P) (UPred.plainly Q))
      (UPred.plainly (UPred.imp (UPred.plainly P) Q)) := by
  intro x Hx HPQ _ x' _ Hx' HP
  have HQunit : Q Discrete.CMRA.unit :=
    HPQ x (inc_refl x) Hx (fun _ => HP Hx') Hx
  exact Q.mono HQunit (Discrete.CMRA.unit_least x')

/-! ### Later -/

@[rocq_alias uPred_primitive.later_mono]
theorem later_mono (P Q : UPred M) :
    Entails P Q → Entails (UPred.later P) (UPred.later Q) :=
  fun HP => HP

@[rocq_alias uPred_primitive.later_intro]
theorem later_intro (P : UPred M) : Entails P (UPred.later P) :=
  entails_refl P

@[rocq_alias uPred_primitive.later_forall_2]
theorem later_forall_2 {A : Type v} (Φ : A → UPred M) :
    Entails (UPred.all fun a => UPred.later (Φ a)) (UPred.later (UPred.all Φ)) :=
  fun _ _ HΦ => HΦ

@[rocq_alias uPred_primitive.later_exist_false]
theorem later_exist_false {A : Type v} (Φ : A → UPred M) :
    Entails (UPred.later (UPred.ex Φ))
      (UPred.or (UPred.later (pure False)) (UPred.ex fun a => UPred.later (Φ a))) := by
  intro x Hx HΦ
  right
  intro _
  rcases HΦ Hx with ⟨a, HΦa⟩
  exact ⟨a, HΦa⟩

@[rocq_alias uPred_primitive.later_sep_1]
theorem later_sep_1 (P Q : UPred M) :
    Entails (UPred.later (UPred.sep P Q))
      (UPred.sep (UPred.later P) (UPred.later Q)) :=
  entails_refl _

@[rocq_alias uPred_primitive.later_sep_2]
theorem later_sep_2 (P Q : UPred M) :
    Entails (UPred.sep (UPred.later P) (UPred.later Q))
      (UPred.later (UPred.sep P Q)) :=
  entails_refl _

@[rocq_alias uPred_primitive.later_false_em]
theorem later_false_em (P : UPred M) :
    Entails (UPred.later P)
      (UPred.or (UPred.later (pure False)) (UPred.imp (UPred.later (pure False)) P)) := by
  intro x _ HP
  right
  intro x' Hxx' _ _
  exact P.mono HP Hxx'

@[rocq_alias uPred_primitive.later_persistently_1]
theorem later_persistently_1 (P : UPred M) :
    Entails (UPred.later (UPred.persistently P))
      (UPred.persistently (UPred.later P)) :=
  entails_refl _

@[rocq_alias uPred_primitive.later_persistently_2]
theorem later_persistently_2 (P : UPred M) :
    Entails (UPred.persistently (UPred.later P))
      (UPred.later (UPred.persistently P)) :=
  entails_refl _

@[rocq_alias uPred_primitive.later_plainly_1]
theorem later_plainly_1 (P : UPred M) :
    Entails (UPred.later (UPred.plainly P)) (UPred.plainly (UPred.later P)) :=
  entails_refl _

@[rocq_alias uPred_primitive.later_plainly_2]
theorem later_plainly_2 (P : UPred M) :
    Entails (UPred.plainly (UPred.later P)) (UPred.later (UPred.plainly P)) :=
  entails_refl _

/-! ### Internal equality -/

@[rocq_alias uPred_primitive.internal_eq_refl]
theorem internal_eq_refl {A : Type v} (P : UPred M) (a : A) :
    Entails P (UPred.internalEq a a) :=
  fun _ _ _ _ => rfl

@[rocq_alias uPred_primitive.internal_eq_rewrite]
theorem internal_eq_rewrite {A : Type v} (a b : A) (Ψ : A → UPred M) :
    (∀ {x y}, x = y → Ψ x = Ψ y) →
      Entails (UPred.internalEq a b) (UPred.imp (Ψ a) (Ψ b)) := by
  intro HΨ x Hx EQ x' _ _ Ha
  have HΨab : Ψ a = Ψ b := HΨ (EQ Hx)
  rw [← HΨab]
  exact Ha

@[rocq_alias uPred_primitive.fun_ext]
theorem fun_ext {A : Type v} {B : A → Type w} (g1 g2 : (i : A) → B i) :
    Entails (UPred.all fun i => UPred.internalEq (g1 i) (g2 i))
      (UPred.internalEq g1 g2 : UPred M) := by
  intro x Hx Hg _
  apply funext
  intro i
  exact Hg i Hx

@[rocq_alias uPred_primitive.sig_eq]
theorem sig_eq {A : Type v} (P : A → Prop) (x y : Subtype P) :
    Entails (UPred.internalEq x.val y.val) (UPred.internalEq x y : UPred M) := by
  intro z Hz Hxy _
  exact Subtype.ext (Hxy Hz)

@[rocq_alias uPred_primitive.later_eq_1]
theorem later_eq_1 {A : Type v} (x y : A) :
    Entails (UPred.internalEq x y : UPred M)
      (UPred.later (UPred.internalEq x y)) :=
  entails_refl _

@[rocq_alias uPred_primitive.later_eq_2]
theorem later_eq_2 {A : Type v} (x y : A) :
    Entails (UPred.later (UPred.internalEq x y))
      (UPred.internalEq x y : UPred M) :=
  entails_refl _

@[rocq_alias uPred_primitive.discrete_eq_1]
theorem discrete_eq_1 {A : Type v} (a b : A) :
    Entails (UPred.internalEq a b) (pure (a = b) : UPred M) :=
  fun _ Hx Hab _ => Hab Hx

@[rocq_alias uPred_primitive.internal_eq_entails]
theorem internal_eq_entails {A : Type v} {B : Type w} (a1 a2 : A) (b1 b2 : B) :
    Entails (UPred.internalEq a1 a2) (UPred.internalEq b1 b2 : UPred M) ↔
      (a1 = a2 → b1 = b2) := by
  constructor
  · intro Hsi Haa
    exact Hsi Discrete.CMRA.unit Discrete.CMRA.unit_valid (fun _ => Haa) Discrete.CMRA.unit_valid
  · intro Hsi x Hx Haa _
    exact Hsi (Haa Hx)

/-! ### ownM -/

@[rocq_alias cris.uPred_primitive.ownM_op]
theorem ownM_op_primitive (a1 a2 : M) :
    ownM (a1 • a2) = UPred.sep (ownM a1) (ownM a2) := by
  apply (equiv_iff_eq _ _).mp
  intro x Hvalid
  constructor
  · intro HL Hvalid'
    rcases HL Hvalid' with ⟨z, hz⟩
    refine ⟨a1, a2 • z, ?_, ?_, ?_⟩
    · rw [hz, Discrete.CMRA.assoc]
    · intro _; exact inc_refl a1
    · intro _; exact ⟨z, rfl⟩
  · intro HR Hvalid'
    rcases HR Hvalid' with ⟨y1, y2, hx, Hy1, Hy2⟩
    rw [hx] at Hvalid'
    have Hy1valid : ✓ y1 := valid_op_left Hvalid'
    have Hy2valid : ✓ y2 := valid_op_right Hvalid'
    rcases Hy1 Hy1valid with ⟨z1, hz1⟩
    rcases Hy2 Hy2valid with ⟨z2, hz2⟩
    refine ⟨z1 • z2, ?_⟩
    rw [hx, hz1, hz2]
    rw [show (a1 • z1) • (a2 • z2) = a1 • (z1 • (a2 • z2)) from Discrete.CMRA.assoc.symm]
    rw [show z1 • (a2 • z2) = a2 • (z1 • z2) from by
      rw [Discrete.CMRA.assoc, Discrete.CMRA.comm (x := z1) (y := a2), ← Discrete.CMRA.assoc]]
    rw [Discrete.CMRA.assoc]

@[rocq_alias cris.uPred_primitive.persistently_ownM_core]
theorem persistently_ownM_core_primitive (a : M) :
    Entails (ownM a) (UPred.persistently (ownM (Discrete.CMRA.core a))) := by
  intro x Hv Hown _ _
  exact Discrete.CMRA.core_mono (Hown Hv)

@[rocq_alias cris.uPred_primitive.ownM_unit]
theorem ownM_unit_primitive (P : UPred M) : Entails P (ownM (Discrete.CMRA.unit : M)) := by
  intro x _ _ _
  exact ⟨x, by rw [Discrete.CMRA.unit_left_id]⟩

@[rocq_alias cris.uPred_primitive.later_ownM]
theorem later_ownM (a : M) :
    Entails (UPred.later (ownM a))
      (UPred.ex fun b => UPred.and (ownM b) (UPred.later (UPred.internalEq a b))) := by
  intro x Hx Hax _
  exact ⟨a, Hax, fun _ => rfl⟩

@[rocq_alias cris.uPred_primitive.ownM_valid]
theorem ownM_valid_primitive (a : M) : Entails (ownM a) (pure (✓ a)) := by
  intro x Hv Hown _
  rcases Hown Hv with ⟨a', heq⟩
  rw [heq] at Hv
  exact valid_op_left Hv

/-! ### bupd -/

@[rocq_alias uPred_primitive.bupd_intro]
theorem bupd_intro (P : UPred M) : Entails P (UPred.bupd P) := by
  intro x _ HP
  exact ⟨x, fun yf Hyf => ⟨Hyf, HP⟩⟩

@[rocq_alias uPred_primitive.bupd_mono]
theorem bupd_mono {P Q : UPred M} :
    Entails P Q → Entails (UPred.bupd P) (UPred.bupd Q) := by
  intro HPQ x _ ⟨x', Hx'⟩
  refine ⟨x', fun yf Hyf => ?_⟩
  rcases Hx' yf Hyf with ⟨Hvalid', HP⟩
  refine ⟨Hvalid', ?_⟩
  exact HPQ x' (valid_op_left Hvalid') HP

@[rocq_alias uPred_primitive.bupd_trans]
theorem bupd_trans (P : UPred M) : Entails (UPred.bupd (UPred.bupd P)) (UPred.bupd P) := by
  intro x Hv ⟨x', Hx'⟩
  have hxu : ✓ (x • Discrete.CMRA.unit) := by rw [Discrete.CMRA.unit_right_id]; exact Hv
  rcases Hx' Discrete.CMRA.unit hxu with ⟨_, ⟨x'', Hx''⟩⟩
  refine ⟨x'', fun yf Hyf => ?_⟩
  rcases Hx' yf Hyf with ⟨Hxyf', _⟩
  exact Hx'' yf Hxyf'

@[rocq_alias uPred_primitive.bupd_frame_r]
theorem bupd_frame_r (P R : UPred M) :
    Entails (UPred.sep (UPred.bupd P) R) (UPred.bupd (UPred.sep P R)) := by
  intro x Hx HPR
  rcases HPR Hx with ⟨x1, x2, rfl, HP, HR⟩
  rcases HP with ⟨x1', Hx1'⟩
  refine ⟨x1' • x2, fun yf Hyf => ?_⟩
  have Hframe : ✓ (x1 • (x2 • yf)) := by
    rw [Discrete.CMRA.assoc]
    exact Hyf
  rcases Hx1' (x2 • yf) Hframe with ⟨Hvalid, HP⟩
  constructor
  · rw [← Discrete.CMRA.assoc]
    exact Hvalid
  · intro _
    exact ⟨x1', x2, rfl, HP, HR⟩

@[rocq_alias uPred_primitive.bupd_plainly]
theorem bupd_plainly (P : UPred M) : Entails (UPred.bupd (UPred.plainly P)) P := by
  intro x Hv ⟨_, Hng⟩
  have hru : ✓ (x • Discrete.CMRA.unit) := by rw [Discrete.CMRA.unit_right_id]; exact Hv
  rcases Hng Discrete.CMRA.unit hru with ⟨Hvxu, Hp⟩
  rw [Discrete.CMRA.unit_right_id] at Hvxu
  exact P.mono (Hp Hvxu) (Discrete.CMRA.unit_least _)

@[rocq_alias uPred_primitive.bupd_ownM_update]
theorem bupd_ownM_update_primitive {x y : M} (Hup : x ~~>₀ y) :
    Entails (ownM x) (UPred.bupd (ownM y)) := by
  intro x' Hv Hown
  rcases Hown Hv with ⟨z, hz⟩
  refine ⟨y • z, fun yf Hyf => ⟨?_, ?_⟩⟩
  · rw [hz] at Hyf
    have hzyf : ✓ (x • (z • yf)) := by rw [← Discrete.CMRA.assoc] at Hyf; exact Hyf
    have hres : ✓ (y • (z • yf)) := Hup (some (z • yf)) hzyf
    show ✓ ((y • z) • yf)
    rw [← Discrete.CMRA.assoc (x := y) (y := z) (z := yf)]
    exact hres
  · intro _; exact ⟨z, rfl⟩

@[rocq_alias uPred_primitive.ownM_pure_soundness]
theorem ownM_pure_soundness_primitive {x : M} {φ : Prop} (Hvx : ✓ x)
    (Hderiv : Entails (ownM x) (pure φ)) : φ :=
  Hderiv x Hvx (fun _ => inc_refl x) Hvx

@[rocq_alias uPred_primitive.ownM_general_soundness]
theorem ownM_general_soundness_primitive {x : M} {P : UPred M} (Hvx : ✓ x)
    (Hderiv : Entails (ownM x) P) : P x :=
  Hderiv x Hvx (fun _ => inc_refl x)

/-- From `ownM x ⊢ |==> ownM y` and `✓ x`, conclude `✓ y`.

Coq baseline: `theories/iris_system/base_logic/upred.v: bupd_ownM_update_2`. -/
@[rocq_alias uPred_primitive.bupd_ownM_update_2]
theorem bupd_ownM_update_2_primitive {x y : M}
    (UPD : Entails (ownM x) (UPred.bupd (ownM y))) (VAL : ✓ x) : ✓ y := by
  have hown_x : (UPred.ownM x).holds x := fun _ => inc_refl x
  rcases UPD x VAL hown_x with ⟨x', H⟩
  have hu : ✓ (x • Discrete.CMRA.unit) := by rw [Discrete.CMRA.unit_right_id]; exact VAL
  rcases H Discrete.CMRA.unit hu with ⟨Hv', Hown_y⟩
  rw [Discrete.CMRA.unit_right_id] at Hv'
  exact valid_of_included (Hown_y Hv') Hv'

/-- From `ownM x ⊢ |==> P ∗ Q` and `✓ x`, decompose into `ownM y` and `ownM z`
that update `x` and dominate `P`, `Q` respectively.

Coq baseline: `theories/iris_system/base_logic/upred.v: bupd_ownM_update_3`. -/
@[rocq_alias uPred_primitive.bupd_ownM_update_3]
theorem bupd_ownM_update_3_primitive {x : M} {P Q : UPred M}
    (UPD : Entails (ownM x) (UPred.bupd (UPred.sep P Q))) (VALID : ✓ x) :
    ∃ y z : M,
      Entails (ownM x) (UPred.bupd (UPred.sep (ownM y) (ownM z))) ∧
      Entails (ownM y) P ∧ Entails (ownM z) Q := by
  have hown_x : (UPred.ownM x).holds x := fun _ => inc_refl x
  rcases UPD x VALID hown_x with ⟨x', H⟩
  have hu : ✓ (x • Discrete.CMRA.unit) := by rw [Discrete.CMRA.unit_right_id]; exact VALID
  rcases H Discrete.CMRA.unit hu with ⟨Hv', HSep⟩
  rw [Discrete.CMRA.unit_right_id] at Hv'
  rcases HSep Hv' with ⟨x1, x2, hxeq, HP, HQ⟩
  refine ⟨x1, x2, ?_, ?_, ?_⟩
  · -- Entails (ownM x) (bupd (ownM x1 ∗ ownM x2))
    intro y0 Hvy0 Hown
    rcases Hown Hvy0 with ⟨w, hw⟩
    refine ⟨x' • w, fun fr Hfr => ⟨?_, ?_⟩⟩
    · -- ✓ ((x' • w) • fr): use H at yf = w • fr
      rw [hw] at Hfr
      have hxwfr : ✓ (x • (w • fr)) := by rw [← Discrete.CMRA.assoc] at Hfr; exact Hfr
      have Hres := (H (w • fr) hxwfr).1
      rw [Discrete.CMRA.assoc] at Hres
      exact Hres
    · -- (sep (ownM x1) (ownM x2)).holds (x' • w)
      intro _
      refine ⟨x1, x2 • w, ?_, ?_, ?_⟩
      · rw [hxeq]; exact Discrete.CMRA.assoc.symm
      · intro _; exact inc_refl x1
      · intro _; exact ⟨w, rfl⟩
  · -- Entails (ownM x1) P
    intro y0 Hvy0 Hown
    rcases Hown Hvy0 with ⟨w, hw⟩
    rw [hw]
    exact P.mono HP ⟨w, rfl⟩
  · -- Entails (ownM x2) Q
    intro y0 Hvy0 Hown
    rcases Hown Hvy0 with ⟨w, hw⟩
    rw [hw]
    exact Q.mono HQ ⟨w, rfl⟩

@[rocq_alias uPred_primitive.pure_soundness]
theorem pure_soundness_primitive {φ : Prop} (h : Entails (emp : UPred M) (pure φ)) : φ :=
  h Discrete.CMRA.unit Discrete.CMRA.unit_valid (fun _ => trivial) Discrete.CMRA.unit_valid

@[rocq_alias uPred_primitive.internal_eq_soundness]
theorem internal_eq_soundness {A : Type v} (x y : A) :
    Entails (emp : UPred M) (UPred.internalEq x y) → x = y :=
  fun H => H Discrete.CMRA.unit Discrete.CMRA.unit_valid (fun _ => trivial) Discrete.CMRA.unit_valid

@[rocq_alias uPred_primitive.later_soundness]
theorem later_soundness_primitive (P : UPred M) :
    Entails (emp : UPred M) (UPred.later P) → Entails (emp : UPred M) P :=
  fun HP => HP

@[rocq_alias uPred_primitive.later_eq]
theorem later_eq_primitive (P : UPred M) : UPred.later P = P := rfl

end primitives

/-! ## Top-level `_apply` lemmas for opaque connectives

These mirror Coq's `uPred_X_unseal : @uPred_X = @uPred_X_def` family of
lemmas. Instead of fully unfolding (which would recursively unfold nested
occurrences), each `_apply` lemma exposes the body of a connective at the
*top level*, leaving any nested connective in folded form.  This lets
downstream files manipulate sealed connectives without breaking through
their abstraction barriers.

Used by the BI instance proofs in `BaseLogic/Bi.lean`. -/
section sealing_lemmas
variable [UCMRA M]

@[rocq_alias uPred_pure_unseal]
theorem pure_apply (φ : Prop) (x : M) :
    (pure φ : UPred M).holds x = (✓ x → φ) := by unfold pure; rfl

@[rocq_alias uPred_and_unseal]
theorem and_apply (P Q : UPred M) (x : M) :
    (UPred.and P Q).holds x = (P.holds x ∧ Q.holds x) := by
  unfold UPred.and; rfl

@[rocq_alias uPred_or_unseal]
theorem or_apply (P Q : UPred M) (x : M) :
    (UPred.or P Q).holds x = (P.holds x ∨ Q.holds x) := by
  unfold UPred.or; rfl

@[rocq_alias uPred_impl_unseal]
theorem imp_apply (P Q : UPred M) (x : M) :
    (imp P Q).holds x = (∀ x', x ≼ x' → ✓ x' → P.holds x' → Q.holds x') := by
  unfold imp; rfl

@[rocq_alias uPred_forall_unseal]
theorem all_apply {A : Type v} (Ψ : A → UPred M) (x : M) :
    (UPred.all Ψ).holds x = (∀ a, (Ψ a).holds x) := by
  unfold UPred.all; rfl

@[rocq_alias uPred_exist_unseal]
theorem ex_apply {A : Type v} (Ψ : A → UPred M) (x : M) :
    (ex Ψ).holds x = (✓ x → ∃ a, (Ψ a).holds x) := by
  unfold ex; rfl

@[rocq_alias uPred_internal_eq_unseal]
theorem internalEq_apply {A : Type v} (a b : A) (x : M) :
    (internalEq a b : UPred M).holds x = (✓ x → a = b) := by
  unfold internalEq; rfl

@[rocq_alias uPred_sep_unseal]
theorem sep_apply (P Q : UPred M) (x : M) :
    (sep P Q).holds x =
      (✓ x → ∃ x1 : M, ∃ x2 : M, x = x1 • x2 ∧ P.holds x1 ∧ Q.holds x2) := by
  unfold sep; rfl

@[rocq_alias uPred_wand_unseal]
theorem wand_apply (P Q : UPred M) (x : M) :
    (wand P Q).holds x = (∀ x', ✓ (x • x') → P.holds x' → Q.holds (x • x')) := by
  unfold wand; rfl

@[rocq_alias uPred_plainly_unseal]
theorem plainly_apply (P : UPred M) (x : M) :
    (plainly P).holds x = (✓ x → P.holds Discrete.CMRA.unit) := by
  unfold plainly; rfl

@[rocq_alias uPred_persistently_unseal]
theorem persistently_apply (P : UPred M) (x : M) :
    (persistently P).holds x = (✓ x → P.holds (Discrete.CMRA.core x)) := by
  unfold persistently; rfl

@[rocq_alias uPred_later_unseal]
theorem later_apply' (P : UPred M) (x : M) : (later P).holds x = P.holds x := rfl

@[rocq_alias uPred_ownM_unseal]
theorem ownM_apply (a x : M) : (ownM a).holds x = (✓ x → a ≼ x) := by
  unfold ownM; rfl

@[rocq_alias uPred_bupd_unseal]
theorem bupd_apply (P : UPred M) (x : M) :
    (UPred.bupd P).holds x =
      (∃ x', ∀ yf, ✓ (x • yf) → ✓ (x' • yf) ∧ P.holds x') := by
  unfold UPred.bupd; rfl

end sealing_lemmas

/-! ## Sealing the UPred connectives

These `attribute [irreducible]` declarations mirror the `seal`-based opaque
wrappers used in Coq's `theories/iris_system/base_logic/upred.v`.  Each
connective (`pure`, `and`, `or`, …) is sealed in Coq via the `seal/unseal`
pattern, which prevents typeclass resolution, `simpl`, and unification from
unfolding the definition.  In Lean we use `@[irreducible]` for the same
effect.

The primitive lemmas above were elaborated BEFORE these `irreducible`
attributes were applied, so they remain valid.  Downstream files that need
to look through a connective should `unfold UPred.X` (matching Coq's
`rewrite uPred_X_unseal`).

Note: `UPred.cmraValid` is kept transparent because the corresponding
Coq seal (`uPred_cmra_valid_aux`) is commented out in the CRIS upstream
upred.v (cf. lines 313–318).  All other connectives sealed in Coq are
sealed here. -/

attribute [irreducible]
  UPred.pure UPred.and UPred.or UPred.imp UPred.all UPred.ex
  UPred.internalEq UPred.sep UPred.wand UPred.plainly UPred.persistently
  UPred.later UPred.ownM UPred.bupd

end UPred
end CRIS
