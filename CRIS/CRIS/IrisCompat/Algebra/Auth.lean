/-
Copyright (c) 2025 Alexander Bai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Bai, Iris-Lean contributors
-/
module

public import CRIS.IrisCompat.Algebra.View
public import CRIS.IrisCompat.Algebra.LocalUpdates
public import CRIS.IrisCompat.Algebra.BigOp
public import CRIS.IrisCompat.Algebra.GMap
meta import Iris.Std.RocqPorting

@[expose] public section

namespace Iris.Discrete

open Iris.Discrete.CMRA Iris.Discrete.Algebra
open scoped Iris.Algebra

/-!
# Authoritative camera, setoid-free

The authoritative camera is the view camera instantiated with the ordinary
relation `b ≼ a ∧ ✓ a`.
-/

@[rocq_alias cris.auth_view_rel_raw]
def AuthViewRel [UCMRA A] : ViewRel A A :=
  fun a b => b ≼ a ∧ ✓ a

namespace AuthViewRel

variable [UCMRA A]

@[rocq_alias cris.auth_view_rel]
instance instViewRel : IsViewRel (AuthViewRel (A := A)) where
  mono := by
    intro a1 b1 a2 b2 hrel ha hb
    rcases hrel with ⟨hinc, hval⟩
    subst a2
    exact ⟨hb.trans hinc, hval⟩
  rel_valid := by
    intro a b hrel
    exact CMRA.valid_of_included hrel.1 hrel.2
  rel_unit := ⟨CMRA.unit, CMRA.unit_least _, CMRA.unit_valid⟩

@[rocq_alias cris.auth_view_rel_unit]
theorem unit_iff (a : A) : AuthViewRel a (CMRA.unit : A) ↔ ✓ a := by
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨CMRA.unit_least a, h⟩

@[rocq_alias cris.auth_view_rel_exists]
theorem exists_iff (b : A) : (∃ a, AuthViewRel a b) ↔ ✓ b := by
  constructor
  · rintro ⟨a, h⟩
    exact CMRA.valid_of_included h.1 h.2
  · intro hb
    exact ⟨b, CMRA.inc_refl b, hb⟩

end AuthViewRel

@[rocq_alias cris.auth]
abbrev Auth (F : Type _) (A : Type _) [UFraction F] [UCMRA A] :=
  View F (AuthViewRel (A := A))

namespace Auth

variable [UFraction F] [UCMRA A]

@[rocq_alias cris.auth_auth]
abbrev auth (dq : DFrac F) (a : A) : Auth F A :=
  View.Auth dq a

abbrev authFull (a : A) : Auth F A :=
  auth (DFrac.own (1 : F)) a

@[rocq_alias cris.auth_frag]
abbrev frag (b : A) : Auth F A :=
  View.Frag b

notation "●{" dq "} " a => Auth.auth dq a
notation "● " a => Auth.authFull a
notation "◯ " b => Auth.frag b

/-! ## Operations -/

@[rocq_alias cris.auth_auth_dfrac_op]
theorem auth_dfrac_op {dq1 dq2 : DFrac F} {a : A} :
    (●{dq1 • dq2} a : Auth F A) = (●{dq1} a : Auth F A) • ●{dq2} a :=
  View.auth_dfrac_op dq1 dq2 a

@[rocq_alias cris.auth_frag_op]
theorem frag_op {b1 b2 : A} :
    (◯ (b1 • b2) : Auth F A) = (◯ b1 : Auth F A) • ◯ b2 :=
  View.frag_op b1 b2

@[rocq_alias cris.auth_frag_sep_homomorphism]
instance fragMonoidHomomorphism :
    Iris.Discrete.Algebra.MonoidHomomorphism
      (CMRA.op (α := A)) (CMRA.op (α := Auth F A))
      (CMRA.unit (α := A)) (CMRA.unit (α := Auth F A))
      (fun a : A => frag (F := F) a) where
  map_op := frag_op
  map_unit := rfl

@[rocq_alias cris.big_opM_auth_frag]
theorem bigOpM_frag {K : Type _} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] {B : Type _} (g : K → B → A)
    (m : Iris.Std.GMap K B) :
    (frag (F := F) ([^ CMRA.op map] k ↦ x ∈ m, g k x) : Auth F A) =
      [^ CMRA.op map] k ↦ x ∈ m, frag (F := F) (g k x) := by
  apply Iris.Discrete.Algebra.bigOpM_hom

@[rocq_alias cris.auth_frag_mono]
theorem frag_inc_of_inc {b1 b2 : A} (h : b1 ≼ b2) :
    (◯ b1 : Auth F A) ≼ ◯ b2 :=
  View.frag_mono h

@[rocq_alias cris.auth_frag_core]
theorem frag_core {b : A} :
    CMRA.core (◯ b : Auth F A) = ◯ (CMRA.core b) :=
  View.frag_core b

@[rocq_alias cris.auth_auth_core_id]
instance auth_core_id {a : A} : CMRA.CoreId (●{DFrac.discard} a : Auth F A) :=
  View.auth_core_id a

@[rocq_alias cris.auth_frag_core_id]
instance frag_core_id {b : A} [CMRA.CoreId b] : CMRA.CoreId (◯ b : Auth F A) :=
  View.frag_core_id b

@[rocq_alias cris.auth_both_core_id]
instance both_core_id {a b : A} [CMRA.CoreId b] :
    CMRA.CoreId ((●{DFrac.discard} a : Auth F A) • ◯ b) :=
  View.both_core_id a b

/-! ## Validity -/

@[rocq_alias cris.auth_auth_dfrac_valid]
theorem auth_dfrac_valid {dq : DFrac F} {a : A} :
    ✓ (●{dq} a : Auth F A) ↔ ✓ dq ∧ ✓ a := by
  rw [View.auth_dfrac_valid]
  exact and_congr_right fun _ => AuthViewRel.unit_iff a

@[rocq_alias cris.auth_auth_valid]
theorem auth_valid {a : A} :
    ✓ (● a : Auth F A) ↔ ✓ a := by
  rw [auth_dfrac_valid]
  exact ⟨fun h => h.2, fun h => ⟨DFrac.valid_own_one, h⟩⟩

@[rocq_alias cris.auth_frag_valid]
theorem frag_valid {b : A} :
    ✓ (◯ b : Auth F A) ↔ ✓ b := by
  rw [View.frag_valid]
  exact AuthViewRel.exists_iff b

@[rocq_alias cris.auth_frag_valid_1]
theorem frag_valid_1 {b : A} : ✓ (◯ b : Auth F A) → ✓ b :=
  frag_valid.mp

@[rocq_alias cris.auth_frag_valid_2]
theorem frag_valid_2 {b : A} : ✓ b → ✓ (◯ b : Auth F A) :=
  frag_valid.mpr

@[rocq_alias cris.auth_frag_op_valid]
theorem frag_op_valid {b1 b2 : A} :
    ✓ ((◯ b1 : Auth F A) • ◯ b2) ↔ ✓ (b1 • b2) := by
  rw [← frag_op]
  exact frag_valid

@[rocq_alias cris.auth_both_dfrac_valid]
theorem both_dfrac_valid {dq : DFrac F} {a b : A} :
    ✓ ((●{dq} a : Auth F A) • ◯ b) ↔ ✓ dq ∧ b ≼ a ∧ ✓ a := by
  rw [View.both_dfrac_valid]
  rfl

@[rocq_alias cris.auth_both_valid]
theorem both_valid {a b : A} :
    ✓ ((● a : Auth F A) • ◯ b) ↔ b ≼ a ∧ ✓ a := by
  rw [both_dfrac_valid]
  exact ⟨fun h => h.2, fun h => ⟨DFrac.valid_own_one, h⟩⟩

@[rocq_alias cris.auth_both_valid_2]
theorem both_valid_2 {a b : A} (ha : ✓ a) (hinc : b ≼ a) :
    ✓ ((● a : Auth F A) • ◯ b) :=
  both_valid.mpr ⟨hinc, ha⟩

@[rocq_alias cris.auth_both_dfrac_valid_2]
theorem both_dfrac_valid_2 {dq : DFrac F} {a b : A} (hdq : ✓ dq) (ha : ✓ a)
    (hinc : b ≼ a) :
    ✓ ((●{dq} a : Auth F A) • ◯ b) :=
  both_dfrac_valid.mpr ⟨hdq, hinc, ha⟩

@[rocq_alias cris.auth_both_dfrac_valid_discrete]
theorem both_dfrac_valid_discrete {dq : DFrac F} {a b : A} :
    ✓ ((●{dq} a : Auth F A) • ◯ b) ↔ ✓ dq ∧ b ≼ a ∧ ✓ a :=
  both_dfrac_valid

@[rocq_alias cris.auth_both_valid_discrete]
theorem both_valid_discrete {a b : A} :
    ✓ ((● a : Auth F A) • ◯ b) ↔ b ≼ a ∧ ✓ a :=
  both_valid

@[rocq_alias cris.auth_auth_dfrac_op_valid]
theorem auth_dfrac_op_valid {dq1 dq2 : DFrac F} {a1 a2 : A} :
    ✓ ((●{dq1} a1 : Auth F A) • ●{dq2} a2) ↔
      ✓ (dq1 • dq2) ∧ a1 = a2 ∧ ✓ a1 := by
  constructor
  · intro h
    change ✓ (dq1 • dq2) ∧ ∃ a, Agree.toAgree a1 • Agree.toAgree a2 =
      Agree.toAgree a ∧ AuthViewRel a ((CMRA.unit : A) • CMRA.unit) at h
    rcases h with ⟨hdq, a, hag, hrel⟩
    have hagv : ✓ ((Agree.toAgree a1 : Agree A) • Agree.toAgree a2) := by
      rw [hag]
      exact Iris.Agree.toAgree_valid
    have ha12 : a1 = a2 := Agree.toAgree_op_valid.mp hagv
    subst a2
    rw [Agree.toAgree_op_eq rfl] at hag
    have ha : a1 = a := Agree.toAgree_inj hag
    subst a
    exact ⟨hdq, rfl, hrel.2⟩
  · rintro ⟨hdq, rfl, ha⟩
    change ✓ (dq1 • dq2) ∧ ∃ a, Agree.toAgree a1 • Agree.toAgree a1 =
      Agree.toAgree a ∧ AuthViewRel a ((CMRA.unit : A) • CMRA.unit)
    refine ⟨hdq, a1, Agree.agree_idemp _, ?_⟩
    rw [CMRA.unit_left_id]
    exact ⟨CMRA.unit_least a1, ha⟩

@[rocq_alias cris.auth_auth_op_valid]
theorem auth_op_valid {a1 a2 : A} :
    ✓ ((● a1 : Auth F A) • ● a2) ↔ False := by
  constructor
  · intro h
    have hdq := (auth_dfrac_op_valid (F := F) (a1 := a1) (a2 := a2)).mp h |>.1
    exact CMRA.exclusive_l (x := DFrac.own (1 : F)) (DFrac.own (1 : F)) hdq
  · exact False.elim

/-! ## Updates -/

@[rocq_alias cris.auth_update]
theorem auth_update {a b a' b' : A} (hup : (a, b) ~l~>₀ (a', b')) :
    ((● a : Auth F A) • ◯ b) ~~>₀ (● a' : Auth F A) • ◯ b' := by
  apply View.update
  intro bf hrel
  rcases hrel with ⟨hinc, hval⟩
  rcases hinc with ⟨bf', heq⟩
  have heq' : a = b • (bf • bf') := by
    rw [heq, CMRA.assoc]
  obtain ⟨hval', heq''⟩ := hup (some (bf • bf')) hval heq'
  refine ⟨⟨bf', ?_⟩, hval'⟩
  change a' = b' • (bf • bf') at heq''
  rw [heq'', CMRA.assoc]

@[rocq_alias cris.auth_update_alloc]
theorem auth_update_alloc {a a' b' : A} (hup : (a, CMRA.unit) ~l~>₀ (a', b')) :
    (● a : Auth F A) ~~>₀ (● a' : Auth F A) • ◯ b' := by
  intro mz hv
  have hunit : ((● a : Auth F A) • (◯ (CMRA.unit : A) : Auth F A)) = (● a : Auth F A) :=
    View.auth_op_frag_unit (F := F) (dq := DFrac.own (1 : F)) (a := a)
  exact auth_update (F := F) hup mz (by simpa [hunit] using hv)

@[rocq_alias cris.auth_update_dealloc]
theorem auth_update_dealloc {a b a' : A} (hup : (a, b) ~l~>₀ (a', CMRA.unit)) :
    ((● a : Auth F A) • ◯ b) ~~>₀ (● a' : Auth F A) := by
  intro mz hv
  have h := auth_update (F := F) hup mz hv
  have hunit : ((● a' : Auth F A) • (◯ (CMRA.unit : A) : Auth F A)) = (● a' : Auth F A) :=
    View.auth_op_frag_unit (F := F) (dq := DFrac.own (1 : F)) (a := a')
  simpa [hunit] using h

@[rocq_alias cris.auth_update_auth]
theorem auth_update_auth {a a' b' : A} (hup : (a, CMRA.unit) ~l~>₀ (a', b')) :
    (● a : Auth F A) ~~>₀ (● a' : Auth F A) := by
  exact Update.trans (auth_update_alloc (F := F) hup)
    (Update.included (CMRA.inc_op_left (● a' : Auth F A) (◯ b')))

end Auth

end Iris.Discrete
