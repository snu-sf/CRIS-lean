/-
Copyright (c) 2025 Markus de Medeiros. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus de Medeiros, Puming Liu
-/
module

public import CRIS.IrisCompat.Algebra.CMRA
public import CRIS.IrisCompat.Algebra.Frac
public import CRIS.IrisCompat.Algebra.DFrac
public import CRIS.IrisCompat.Algebra.Agree
public import CRIS.IrisCompat.Algebra.Updates
public import CRIS.IrisCompat.Algebra.LocalUpdates
public import CRIS.IrisCompat.Algebra.ProofModeClasses
meta import Iris.Std.RocqPorting

@[expose] public section

namespace Iris.Discrete

open Iris.Discrete.CMRA

/-!
# View camera, setoid-free

This is the non-step-indexed view camera from the CRIS Coq fork.  The view
relation is an ordinary relation `A → B → Prop`. The camera uses Iris's
discrete distance and validity.
-/

@[rocq_alias cris.view_rel]
abbrev ViewRel (A B : Type _) := A → B → Prop

@[rocq_alias cris.ViewRel]
class IsViewRel [UCMRA B] (R : ViewRel A B) : Prop where
  mono : R a1 b1 → a1 = a2 → b2 ≼ b1 → R a2 b2
  rel_valid : R a b → ✓ b
  rel_unit : ∃ a, R a (CMRA.unit : B)

/--
Elements of the view camera.  Clients should normally construct these with
`●V{dq} a` and `◯V b`.
-/
@[ext, rocq_alias cris.view]
structure View (F : Type _) {A B : Type _} (R : ViewRel A B) where
  auth : Option (DFrac F × Agree A)
  frag : B

namespace View

noncomputable section

variable {F A B : Type _} {R : ViewRel A B}

@[rocq_alias cris.view_auth]
def Auth [UFraction F] [UCMRA B] (dq : DFrac F) (a : A) : View F R :=
  ⟨some (dq, Agree.toAgree a), CMRA.unit⟩

@[rocq_alias cris.view_frag]
def Frag (b : B) : View F R :=
  ⟨none, b⟩

notation "●V{" dq "} " a => View.Auth dq a
notation "●V□ " a => View.Auth DFrac.discard a
notation "●V " a => View.Auth (DFrac.own One.one) a
notation "◯V " b => View.Frag b

section CMRA

variable [UFraction F] [UCMRA B] {R : ViewRel A B} [IsViewRel R]

@[simp, rocq_alias cris.view_valid_instance]
def valid (v : View F R) : Prop :=
  match v.auth with
  | some (dq, ag) => ✓ dq ∧ ∃ a, ag = Agree.toAgree a ∧ R a v.frag
  | none => ∃ a, R a v.frag

@[simp, rocq_alias cris.view_pcore_instance]
def pcore (v : View F R) : Option (View F R) :=
  some ⟨CMRA.core v.auth, CMRA.core v.frag⟩

@[simp, rocq_alias cris.view_op_instance]
def op (v1 v2 : View F R) : View F R :=
  ⟨v1.auth • v2.auth, v1.frag • v2.frag⟩

private theorem agree_left_eq_of_op_eq_toAgree {ag1 ag2 : Agree A} {a : A}
    (h : ag1 • ag2 = Agree.toAgree a) : ag1 = Agree.toAgree a := by
  apply Iris.Agree.valid_included
  · exact Iris.Agree.toAgree_valid
  · exact ⟨ag2, h.symm⟩

private theorem valid_op_left_auth_some_some {dq1 dq2 : DFrac F} {ag1 ag2 : Agree A}
    {b1 b2 : B} :
    valid (R := R) (op ⟨some (dq1, ag1), b1⟩ ⟨some (dq2, ag2), b2⟩) →
      valid (R := R) (⟨some (dq1, ag1), b1⟩ : View F R) := by
  intro h
  change ✓ (dq1 • dq2) ∧
    ∃ a, ag1 • ag2 = Agree.toAgree a ∧ R a (b1 • b2) at h
  rcases h with ⟨hdq, a, hag, hrel⟩
  refine ⟨CMRA.valid_op_left hdq, a, ?_, ?_⟩
  · exact agree_left_eq_of_op_eq_toAgree hag
  · exact IsViewRel.mono hrel rfl (CMRA.inc_op_left b1 b2)

private theorem valid_op_left_auth_some_none {dq : DFrac F} {ag : Agree A}
    {b1 b2 : B} :
    valid (R := R) (op ⟨some (dq, ag), b1⟩ ⟨none, b2⟩) →
      valid (R := R) (⟨some (dq, ag), b1⟩ : View F R) := by
  intro h
  change ✓ dq ∧ ∃ a, ag = Agree.toAgree a ∧ R a (b1 • b2) at h
  rcases h with ⟨hdq, a, hag, hrel⟩
  refine ⟨hdq, a, hag, ?_⟩
  exact IsViewRel.mono hrel rfl (CMRA.inc_op_left b1 b2)

private theorem valid_op_left_auth_none {o : Option (DFrac F × Agree A)}
    {b1 b2 : B} :
    valid (R := R) (op ⟨none, b1⟩ ⟨o, b2⟩) →
      valid (R := R) (⟨none, b1⟩ : View F R) := by
  intro h
  cases o with
  | none =>
      change ∃ a, R a (b1 • b2) at h
      rcases h with ⟨a, hrel⟩
      exact ⟨a, IsViewRel.mono hrel rfl (CMRA.inc_op_left b1 b2)⟩
  | some p =>
      rcases p with ⟨dq, ag⟩
      change ✓ dq ∧ ∃ a, ag = Agree.toAgree a ∧ R a (b1 • b2) at h
      rcases h with ⟨_, a, _, hrel⟩
      exact ⟨a, IsViewRel.mono hrel rfl (CMRA.inc_op_left b1 b2)⟩

@[rocq_alias cris.view_cmra_mixin]
instance instCMRA : CMRA (View F R) := Iris.Discrete.ofLaws {
  pcore := pcore
  op := op
  Valid := valid
  assoc {x y z} := by
    ext <;> simp [op, CMRA.assoc]
  comm {x y} := by
    ext <;> simp [op, CMRA.comm]
  pcore_op_left {x cx} h := by
    cases h
    ext <;> simp [op, CMRA.core_op]
  pcore_idem {x cx} h := by
    cases h
    ext; simp [pcore, CMRA.core_idem]
  pcore_op_mono {x cx} h y := by
    cases h
    obtain ⟨cag, hcag⟩ := CMRA.pcore_op_mono (CMRA.pcore_eq_core x.auth) y.auth
    obtain ⟨cb, hcb⟩ := CMRA.pcore_op_mono (CMRA.pcore_eq_core x.frag) y.frag
    refine ⟨⟨cag, cb⟩, ?_⟩
    have hag :
        CMRA.core (x.auth • y.auth) = CMRA.core x.auth • cag := by
      exact Option.some.inj ((CMRA.pcore_eq_core (x.auth • y.auth)).symm.trans hcag)
    have hb :
        CMRA.core (x.frag • y.frag) = CMRA.core x.frag • cb := by
      exact Option.some.inj ((CMRA.pcore_eq_core (x.frag • y.frag)).symm.trans hcb)
    ext; simp [pcore, op, hag, hb]
  valid_op_left {x y} := by
    cases x with
    | mk ox bx =>
      cases ox with
      | none =>
        change valid (R := R) (op ⟨none, bx⟩ y) →
          valid (R := R) (⟨none, bx⟩ : View F R)
        cases y with
        | mk oy b_y =>
          exact valid_op_left_auth_none (o := oy) (b1 := bx) (b2 := b_y)
      | some px =>
        rcases px with ⟨dq, ag⟩
        cases y with
        | mk oy b_y =>
          cases oy with
          | none =>
            change valid (R := R) (op ⟨some (dq, ag), bx⟩ ⟨none, b_y⟩) →
              valid (R := R) (⟨some (dq, ag), bx⟩ : View F R)
            exact valid_op_left_auth_some_none (dq := dq) (ag := ag) (b1 := bx) (b2 := b_y)
          | some py =>
            rcases py with ⟨dq', ag'⟩
            change valid (R := R) (op ⟨some (dq, ag), bx⟩ ⟨some (dq', ag'), b_y⟩) →
              valid (R := R) (⟨some (dq, ag), bx⟩ : View F R)
            exact valid_op_left_auth_some_some (dq1 := dq) (dq2 := dq') (ag1 := ag)
              (ag2 := ag') (b1 := bx) (b2 := b_y) }

@[rocq_alias cris.viewR]
abbrev ViewR (F : Type _) {A B : Type _} [UFraction F] [UCMRA B]
    (rel : ViewRel A B) [IsViewRel rel] : Type _ :=
  View F rel

@[rocq_alias cris.view_empty_instance]
instance instUCMRA : UCMRA (View F R) := Iris.UORA.ofUCMRAData {
  unit := ⟨CMRA.unit, CMRA.unit⟩
  unit_valid := by
    exact IsViewRel.rel_unit (R := R)
  unit_left_id {x} := by
    cases x with
    | mk ox bx =>
      apply View.ext
      · show (CMRA.unit : Option (DFrac F × Agree A)) • ox = ox
        exact CMRA.unit_left_id
      · show (CMRA.unit : B) • bx = bx
        exact CMRA.unit_left_id
  pcore_unit := by
    show pcore (R := R) (⟨CMRA.unit, CMRA.unit⟩ : View F R) =
      some (⟨CMRA.unit, CMRA.unit⟩ : View F R)
    apply congrArg some
    apply View.ext
    · exact CMRA.core_eq_self (CMRA.unit : Option (DFrac F × Agree A))
    · exact CMRA.core_eq_self (CMRA.unit : B) }

@[rocq_alias cris.viewUR]
abbrev ViewUR (F : Type _) {A B : Type _} [UFraction F] [UCMRA B]
    (rel : ViewRel A B) [IsViewRel rel] : Type _ :=
  View F rel

@[rocq_alias cris.view_valid_eq]
theorem valid_eq :
    (CMRA.Valid : View F R → Prop) = valid (R := R) := rfl

@[rocq_alias cris.view_pcore_eq]
theorem pcore_eq :
    (CMRA.pcore : View F R → Option (View F R)) = pcore (R := R) := rfl

@[rocq_alias cris.view_op_eq]
theorem view_op_eq :
    (CMRA.op : View F R → View F R → View F R) = op (R := R) := rfl

@[rocq_alias cris.view_included]
theorem included (x y : View F R) :
    x ≼ y ↔ x.auth ≼ y.auth ∧ x.frag ≼ y.frag := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨⟨z.auth, ?_⟩, ⟨z.frag, ?_⟩⟩
    · exact congrArg View.auth hz
    · exact congrArg View.frag hz
  · rintro ⟨⟨za, hza⟩, ⟨zb, hzb⟩⟩
    refine ⟨⟨za, zb⟩, ?_⟩
    apply View.ext
    · exact hza
    · exact hzb

@[rocq_alias cris.view_auth_dfrac_op]
theorem auth_dfrac_op (dq1 dq2 : DFrac F) (a : A) :
    (●V{dq1 • dq2} a : View F R) = (●V{dq1} a : View F R) • ●V{dq2} a := by
  apply View.ext
  · change some (dq1 • dq2, Agree.toAgree a) =
      some ((dq1, Agree.toAgree a) • (dq2, Agree.toAgree a))
    apply congrArg some
    apply Prod.ext
    · rfl
    · exact (Agree.agree_idemp (Agree.toAgree a)).symm
  · show (CMRA.unit : B) = (CMRA.unit : B) • (CMRA.unit : B)
    exact (CMRA.unit_left_id (x := (CMRA.unit : B))).symm

set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.view_auth_dfrac_is_op]
instance auth_dfrac_is_op {dq dq1 dq2 : DFrac F} {a : A}
    [hd : Iris.IsOp d dq dq1 dq2] :
    Iris.IsOp d (●V{dq} a : View F R) (●V{dq1} a) (●V{dq2} a) where
  is_op := by
    rw [hd.is_op, auth_dfrac_op]

@[rocq_alias cris.view_frag_op]
theorem frag_op (b1 b2 : B) :
    (◯V (b1 • b2) : View F R) = (◯V b1 : View F R) • ◯V b2 := by
  apply View.ext
  · rfl
  · rfl

@[rocq_alias cris.view_frag_mono]
theorem frag_mono {b1 b2 : B} (h : b1 ≼ b2) :
    (◯V b1 : View F R) ≼ ◯V b2 := by
  rcases h with ⟨c, hc⟩
  refine ⟨◯V c, ?_⟩
  rw [← frag_op, hc]

@[rocq_alias cris.view_frag_core]
theorem frag_core (b : B) :
    CMRA.core (◯V b : View F R) = ◯V (CMRA.core b) := by
  rfl

@[rocq_alias cris.view_frag_core_id]
instance frag_core_id (b : B) [CMRA.CoreId b] : CMRA.CoreId (◯V b : View F R) where
  core_id := by
    show pcore (R := R) (◯V b : View F R) = some (◯V b)
    apply congrArg some
    apply View.ext
    · exact CMRA.core_eq_self (none : Option (DFrac F × Agree A))
    · exact CMRA.core_eq_self b

@[rocq_alias cris.view_auth_core_id]
instance auth_core_id (a : A) : CMRA.CoreId (●V□ a : View F R) where
  core_id := by
    show pcore (R := R) (●V□ a : View F R) = some (●V□ a)
    apply congrArg some
    apply View.ext
    · exact CMRA.core_eq_self (some (DFrac.discard, Agree.toAgree a) :
        Option (DFrac F × Agree A))
    · exact CMRA.core_eq_self (CMRA.unit : B)

@[rocq_alias cris.view_both_core_id]
instance both_core_id (a : A) (b : B) [CMRA.CoreId b] :
    CMRA.CoreId ((●V□ a : View F R) • ◯V b) where
  core_id := by
    show pcore (R := R) ((●V□ a : View F R) • ◯V b) =
      some ((●V□ a : View F R) • ◯V b)
    apply congrArg some
    apply View.ext
    · change CMRA.core (some (DFrac.discard, Agree.toAgree a) •
        (none : Option (DFrac F × Agree A))) =
        (some (DFrac.discard, Agree.toAgree a) •
          (none : Option (DFrac F × Agree A)))
      change CMRA.core (some (DFrac.discard, Agree.toAgree a) :
        Option (DFrac F × Agree A)) =
        (some (DFrac.discard, Agree.toAgree a) : Option (DFrac F × Agree A))
      exact CMRA.core_eq_self _
    · change CMRA.core ((CMRA.unit : B) • b) = (CMRA.unit : B) • b
      rw [CMRA.unit_left_id]
      exact CMRA.core_eq_self b

@[rocq_alias cris.view_frag_is_op]
instance frag_is_op {b b1 b2 : B} [h : Iris.IsOp d b b1 b2] :
    Iris.IsOp d (◯V b : View F R) (◯V b1) (◯V b2) where
  is_op := by
    rw [h.is_op, frag_op]

@[rocq_alias cris.view_auth_dfrac_valid]
theorem auth_dfrac_valid (dq : DFrac F) (a : A) :
    ✓ (●V{dq} a : View F R) ↔ ✓ dq ∧ R a (CMRA.unit : B) := by
  constructor
  · intro h
    change ✓ dq ∧ ∃ a', Agree.toAgree a = Agree.toAgree a' ∧ R a' (CMRA.unit : B) at h
    rcases h with ⟨hdq, a', hag, hrel⟩
    exact ⟨hdq, Agree.toAgree_inj hag ▸ hrel⟩
  · rintro ⟨hdq, hrel⟩
    exact ⟨hdq, a, rfl, hrel⟩

@[rocq_alias cris.view_auth_valid]
theorem auth_valid (a : A) :
    ✓ (●V a : View F R) ↔ R a (CMRA.unit : B) := by
  rw [auth_dfrac_valid]
  exact ⟨fun h => h.2, fun h => ⟨DFrac.valid_own_one, h⟩⟩

@[rocq_alias cris.view_frag_valid]
theorem frag_valid (b : B) :
    ✓ (◯V b : View F R) ↔ ∃ a, R a b := by
  rfl

@[rocq_alias cris.view_both_dfrac_valid]
theorem both_dfrac_valid (dq : DFrac F) (a : A) (b : B) :
    ✓ ((●V{dq} a : View F R) • ◯V b) ↔ ✓ dq ∧ R a b := by
  constructor
  · intro h
    change ✓ dq ∧ ∃ a', Agree.toAgree a = Agree.toAgree a' ∧
      R a' ((CMRA.unit : B) • b) at h
    rcases h with ⟨hdq, a', hag, hrel⟩
    refine ⟨hdq, ?_⟩
    have ha : a = a' := Agree.toAgree_inj hag
    subst a'
    simpa [CMRA.unit_left_id] using hrel
  · rintro ⟨hdq, hrel⟩
    change ✓ dq ∧ ∃ a', Agree.toAgree a = Agree.toAgree a' ∧
      R a' ((CMRA.unit : B) • b)
    exact ⟨hdq, a, rfl, by simpa [CMRA.unit_left_id] using hrel⟩

@[rocq_alias cris.view_both_valid]
theorem both_valid (a : A) (b : B) :
    ✓ ((●V a : View F R) • ◯V b) ↔ R a b := by
  rw [both_dfrac_valid]
  exact ⟨fun h => h.2, fun h => ⟨DFrac.valid_own_one, h⟩⟩

theorem auth_op_frag_unit (dq : DFrac F) (a : A) :
    (●V{dq} a : View F R) • (◯V (CMRA.unit : B) : View F R) = ●V{dq} a := by
  apply View.ext
  · show (some (dq, Agree.toAgree a) : Option (DFrac F × Agree A)) •
      (CMRA.unit : Option (DFrac F × Agree A)) = some (dq, Agree.toAgree a)
    exact CMRA.unit_right_id _
  · show (CMRA.unit : B) • (CMRA.unit : B) = CMRA.unit
    exact CMRA.unit_left_id

@[rocq_alias cris.view_update]
theorem update {a a' : A} {b b' : B} :
    (∀ bf : B, R a (b • bf) → R a' (b' • bf)) →
    ((●V a : View F R) • ◯V b) ~~>₀ (●V a' : View F R) • ◯V b' := by
  intro hup mz hv
  cases mz with
  | none =>
      have hrel : R a b := (both_valid (R := R) a b).mp hv
      have hrel' : R a (b • (CMRA.unit : B)) := by
        simpa [CMRA.unit_right_id] using hrel
      have hout := hup CMRA.unit hrel'
      exact (both_valid (R := R) a' b').mpr (by
        simpa [CMRA.unit_right_id] using hout)
  | some z =>
      cases z with
      | mk oz bz =>
        cases oz with
        | none =>
            change ✓ (DFrac.own (1 : F)) ∧ ∃ a0, Agree.toAgree a = Agree.toAgree a0 ∧
              R a0 (((CMRA.unit : B) • b) • bz) at hv
            rcases hv with ⟨_, a0, hag, hrel0⟩
            have ha : a = a0 := Agree.toAgree_inj hag
            subst a0
            have hrel : R a (b • bz) := by
              simpa [CMRA.unit_left_id] using hrel0
            have hv' : ✓ ((●V a' : View F R) • ◯V (b' • bz)) :=
              (both_valid (F := F) (R := R) a' (b' • bz)).mpr (hup bz hrel)
            show ✓ (((●V a' : View F R) • ◯V b') • ◯V bz)
            simpa [frag_op, CMRA.assoc] using hv'
        | some p =>
            rcases p with ⟨dq, ag⟩
            exfalso
            change ✓ (DFrac.own (1 : F) • dq) ∧
              ∃ a0, (Agree.toAgree a • ag) = Agree.toAgree a0 ∧
                R a0 (((CMRA.unit : B) • b) • bz) at hv
            exact CMRA.exclusive_l (x := DFrac.own (1 : F)) dq hv.1

@[rocq_alias cris.view_update_alloc]
theorem update_alloc {a a' : A} {b' : B} :
    (∀ bf : B, R a bf → R a' (b' • bf)) →
    (●V a : View F R) ~~>₀ (●V a' : View F R) • ◯V b' := by
  intro hup
  intro mz hv
  have hunit : ((●V a : View F R) • (◯V (CMRA.unit : B) : View F R)) = (●V a : View F R) :=
    auth_op_frag_unit (F := F) (dq := DFrac.own (1 : F)) (a := a)
  exact update (R := R) (a := a) (b := CMRA.unit) (a' := a') (b' := b')
    (fun bf hrel => hup bf (by simpa [CMRA.unit_left_id] using hrel)) mz (by
      simpa [hunit] using hv)

@[rocq_alias cris.view_update_dealloc]
theorem update_dealloc {a a' : A} {b : B} :
    (∀ bf : B, R a (b • bf) → R a' bf) →
    ((●V a : View F R) • ◯V b) ~~>₀ ●V a' := by
  intro hup
  intro mz hv
  have h := update (R := R) (a := a) (b := b) (a' := a') (b' := CMRA.unit)
    (fun bf hrel => by simpa [CMRA.unit_left_id] using hup bf hrel) mz hv
  have hunit : ((●V a' : View F R) • (◯V (CMRA.unit : B) : View F R)) = (●V a' : View F R) :=
    auth_op_frag_unit (F := F) (dq := DFrac.own (1 : F)) (a := a')
  simpa [hunit] using h

@[rocq_alias cris.view_update_auth]
theorem update_auth {a a' : A} :
    (∀ bf : B, R a bf → R a' bf) →
    (●V a : View F R) ~~>₀ (●V a' : View F R) := by
  intro hup
  intro mz hv
  have h := update_alloc (R := R) (a := a) (a' := a') (b' := CMRA.unit)
    (fun bf hrel => by simpa [CMRA.unit_left_id] using hup bf hrel) mz hv
  have hunit : ((●V a' : View F R) • (◯V (CMRA.unit : B) : View F R)) = (●V a' : View F R) :=
    auth_op_frag_unit (F := F) (dq := DFrac.own (1 : F)) (a := a')
  simpa [hunit] using h

@[rocq_alias cris.view_update_frag]
theorem update_frag {b b' : B} :
    (∀ a bf, R a (b • bf) → R a (b' • bf)) →
    (◯V b : View F R) ~~>₀ ◯V b' := by
  intro hup mz hv
  cases mz with
  | none =>
      rcases hv with ⟨a, hrel⟩
      exact ⟨a, show R a b' by
        simpa [CMRA.unit_right_id] using hup a CMRA.unit (by
          simpa [CMRA.unit_right_id] using show R a b from hrel)⟩
  | some z =>
      cases z with
      | mk oz bz =>
        cases oz with
        | none =>
            rcases hv with ⟨a, hrel⟩
            exact ⟨a, hup a bz hrel⟩
        | some p =>
            rcases p with ⟨dq, ag⟩
            rcases hv with ⟨hdq, a, hag, hrel⟩
            exact ⟨hdq, a, hag, hup a bz hrel⟩

end CMRA

end

end View

end Iris.Discrete
