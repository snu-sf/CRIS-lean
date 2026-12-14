/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Events
public import ClightPlus.CompCert.Globalenvs
public import Paco.paco1
public import Paco.paco2
public import Paco.paco3
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Generic small-step semantics

Dependency slice of `CompCert-intptr/common/Smallstep.v` used by the
ClightPlus compiler correctness development.
-/

namespace ClightPlus.Smallstep

open Paco

@[rocq_alias nostep]
def nostep {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s : state) : Prop :=
  ∀ t s', ¬ step ge s t s'

@[rocq_alias star]
inductive star {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) : state → trace → state → Prop where
  | star_refl (s : state) : star step ge s E0 s
  | star_step (s1 : state) (t1 : trace) (s2 : state)
      (t2 : trace) (s3 : state) (t : trace)
      (STEP : step ge s1 t1 s2)
      (STAR : star step ge s2 t2 s3)
      (TRACE : t = t1 ** t2) :
      star step ge s1 t s3

export star (star_refl star_step)

@[rocq_alias star_one]
theorem star_one {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t : trace) (s2 : state)
    (STEP : step ge s1 t s2) : star step ge s1 t s2 := by
  exact star_step s1 t s2 E0 s2 t STEP (star_refl s2) (E0_right t).symm

@[rocq_alias star_two]
theorem star_two {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t1 : trace) (s2 : state)
    (t2 : trace) (s3 : state) (t : trace)
    (STEP1 : step ge s1 t1 s2) (STEP2 : step ge s2 t2 s3)
    (TRACE : t = t1 ** t2) :
    star step ge s1 t s3 := by
  apply star_step s1 t1 s2 t2 s3 t STEP1
  · exact star_one step ge s2 t2 s3 STEP2
  · exact TRACE

@[rocq_alias star_three]
theorem star_three {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t1 : trace) (s2 : state)
    (t2 : trace) (s3 : state) (t3 : trace) (s4 : state) (t : trace)
    (STEP1 : step ge s1 t1 s2) (STEP2 : step ge s2 t2 s3)
    (STEP3 : step ge s3 t3 s4) (TRACE : t = t1 ** t2 ** t3) :
    star step ge s1 t s4 := by
  apply star_step s1 t1 s2 (t2 ** t3) s4 t STEP1
  · exact star_two step ge s2 t2 s3 t3 s4 (t2 ** t3)
      STEP2 STEP3 rfl
  · exact TRACE

@[rocq_alias star_four]
theorem star_four {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t1 : trace) (s2 : state)
    (t2 : trace) (s3 : state) (t3 : trace) (s4 : state)
    (t4 : trace) (s5 : state) (t : trace)
    (STEP1 : step ge s1 t1 s2) (STEP2 : step ge s2 t2 s3)
    (STEP3 : step ge s3 t3 s4) (STEP4 : step ge s4 t4 s5)
    (TRACE : t = t1 ** t2 ** t3 ** t4) :
    star step ge s1 t s5 := by
  apply star_step s1 t1 s2 (t2 ** t3 ** t4) s5 t STEP1
  · exact star_three step ge s2 t2 s3 t3 s4 t4 s5
      (t2 ** t3 ** t4) STEP2 STEP3 STEP4 rfl
  · exact TRACE

@[rocq_alias star_trans]
theorem star_trans {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t1 : trace) (s2 : state)
    (STAR1 : star step ge s1 t1 s2)
    (t2 : trace) (s3 : state) (t : trace)
    (STAR2 : star step ge s2 t2 s3) (TRACE : t = t1 ** t2) :
    star step ge s1 t s3 := by
  induction STAR1 generalizing t2 s3 t with
  | star_refl s =>
      rw [E0_left] at TRACE
      subst t
      exact STAR2
  | star_step s1 ta s2 tb sMid t1 STEP STAR EQ IH =>
      subst t1
      apply star_step s1 ta s2 (tb ** t2) s3 t STEP
      · exact IH t2 s3 (tb ** t2) STAR2 rfl
      · exact TRACE.trans (Eapp_assoc ta tb t2)

@[rocq_alias star_left]
theorem star_left {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t1 : trace) (s2 : state)
    (t2 : trace) (s3 : state) (t : trace)
    (STEP : step ge s1 t1 s2) (STAR : star step ge s2 t2 s3)
    (TRACE : t = t1 ** t2) :
    star step ge s1 t s3 := by
  exact star_step s1 t1 s2 t2 s3 t STEP STAR TRACE

@[rocq_alias star_right]
theorem star_right {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t1 : trace) (s2 : state)
    (t2 : trace) (s3 : state) (t : trace)
    (STAR : star step ge s1 t1 s2) (STEP : step ge s2 t2 s3)
    (TRACE : t = t1 ** t2) :
    star step ge s1 t s3 := by
  apply star_trans step ge s1 t1 s2 STAR t2 s3 t
  · exact star_one step ge s2 t2 s3 STEP
  · exact TRACE

@[rocq_alias star_E0_ind]
theorem star_E0_ind {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (P : state → state → Prop)
    (BASE : ∀ s, P s s)
    (REC : ∀ s1 s2 s3, step ge s1 E0 s2 → P s2 s3 → P s1 s3)
    (s1 s2 : state) (STAR : star step ge s1 E0 s2) :
    P s1 s2 := by
  have AUX : ∀ s1 t s2, star step ge s1 t s2 → t = E0 → P s1 s2 := by
    intro s1 t s2 STAR
    induction STAR with
    | star_refl s =>
        intro _
        exact BASE s
    | star_step s1 t1 sMid t2 s2 t STEP STAR TRACE IH =>
        intro EMPTY
        have APP_EMPTY : t1 ** t2 = E0 := TRACE.symm.trans EMPTY
        rcases Eapp_E0_inv t1 t2 APP_EMPTY with ⟨T1, T2⟩
        subst t1
        subst t2
        exact REC s1 sMid s2 STEP (IH rfl)
  exact AUX s1 E0 s2 STAR rfl

@[rocq_alias plus]
inductive plus {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) : state → trace → state → Prop where
  | plus_left (s1 : state) (t1 : trace) (s2 : state)
      (t2 : trace) (s3 : state) (t : trace)
      (STEP : step ge s1 t1 s2)
      (STAR : star step ge s2 t2 s3)
      (TRACE : t = t1 ** t2) :
      plus step ge s1 t s3

export plus (plus_left)

@[rocq_alias plus_one]
theorem plus_one {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t : trace) (s2 : state)
    (STEP : step ge s1 t s2) : plus step ge s1 t s2 := by
  exact plus_left s1 t s2 E0 s2 t STEP (star_refl s2) (E0_right t).symm

@[rocq_alias plus_two]
theorem plus_two {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t1 : trace) (s2 : state)
    (t2 : trace) (s3 : state) (t : trace)
    (STEP1 : step ge s1 t1 s2) (STEP2 : step ge s2 t2 s3)
    (TRACE : t = t1 ** t2) :
    plus step ge s1 t s3 := by
  apply plus_left s1 t1 s2 t2 s3 t STEP1
  · exact star_one step ge s2 t2 s3 STEP2
  · exact TRACE

@[rocq_alias plus_three]
theorem plus_three {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t1 : trace) (s2 : state)
    (t2 : trace) (s3 : state) (t3 : trace) (s4 : state) (t : trace)
    (STEP1 : step ge s1 t1 s2) (STEP2 : step ge s2 t2 s3)
    (STEP3 : step ge s3 t3 s4) (TRACE : t = t1 ** t2 ** t3) :
    plus step ge s1 t s4 := by
  apply plus_left s1 t1 s2 (t2 ** t3) s4 t STEP1
  · exact star_two step ge s2 t2 s3 t3 s4 (t2 ** t3)
      STEP2 STEP3 rfl
  · exact TRACE

@[rocq_alias plus_four]
theorem plus_four {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t1 : trace) (s2 : state)
    (t2 : trace) (s3 : state) (t3 : trace) (s4 : state)
    (t4 : trace) (s5 : state) (t : trace)
    (STEP1 : step ge s1 t1 s2) (STEP2 : step ge s2 t2 s3)
    (STEP3 : step ge s3 t3 s4) (STEP4 : step ge s4 t4 s5)
    (TRACE : t = t1 ** t2 ** t3 ** t4) :
    plus step ge s1 t s5 := by
  apply plus_left s1 t1 s2 (t2 ** t3 ** t4) s5 t STEP1
  · exact star_three step ge s2 t2 s3 t3 s4 t4 s5
      (t2 ** t3 ** t4) STEP2 STEP3 STEP4 rfl
  · exact TRACE

@[rocq_alias plus_star]
theorem plus_star {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t : trace) (s2 : state)
    (PLUS : plus step ge s1 t s2) : star step ge s1 t s2 := by
  cases PLUS
  apply star_step <;> assumption

@[rocq_alias plus_right]
theorem plus_right {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t1 : trace) (s2 : state)
    (t2 : trace) (s3 : state) (t : trace)
    (STAR : star step ge s1 t1 s2)
    (STEP : step ge s2 t2 s3)
    (TRACE : t = t1 ** t2) :
    plus step ge s1 t s3 := by
  cases STAR with
  | star_refl s =>
      rw [E0_left] at TRACE
      subst t
      exact plus_one step ge s1 t2 s3 STEP
  | star_step s1 ta sMid tb s2 t1 STEP1 STAR1 EQ =>
      apply plus_left s1 ta sMid (tb ** t2) s3 t
      · exact STEP1
      · exact star_right step ge sMid tb s2 t2 s3
          (tb ** t2) STAR1 STEP rfl
      · calc
          t = t1 ** t2 := TRACE
          _ = (ta ** tb) ** t2 :=
            congrArg (fun tr => tr ** t2) EQ
          _ = ta ** (tb ** t2) := Eapp_assoc ta tb t2

@[rocq_alias plus_left']
theorem plus_left' {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t1 : trace) (s2 : state)
    (t2 : trace) (s3 : state) (t : trace)
    (STEP : step ge s1 t1 s2)
    (PLUS : plus step ge s2 t2 s3)
    (TRACE : t = t1 ** t2) :
    plus step ge s1 t s3 := by
  exact plus_left s1 t1 s2 t2 s3 t STEP
    (plus_star step ge s2 t2 s3 PLUS) TRACE

@[rocq_alias plus_right']
theorem plus_right' {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t1 : trace) (s2 : state)
    (t2 : trace) (s3 : state) (t : trace)
    (PLUS : plus step ge s1 t1 s2)
    (STEP : step ge s2 t2 s3)
    (TRACE : t = t1 ** t2) :
    plus step ge s1 t s3 := by
  exact plus_right step ge s1 t1 s2 t2 s3 t
    (plus_star step ge s1 t1 s2 PLUS) STEP TRACE

@[rocq_alias plus_star_trans]
theorem plus_star_trans {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t1 : trace) (s2 : state)
    (t2 : trace) (s3 : state) (t : trace)
    (PLUS : plus step ge s1 t1 s2)
    (STAR : star step ge s2 t2 s3)
    (TRACE : t = t1 ** t2) :
    plus step ge s1 t s3 := by
  cases PLUS
  rename_i t1a sMid tRest STEP1 EQ1 STAR1
  apply plus_left
  · exact STEP1
  · apply star_trans
    · exact STAR1
    · exact STAR
    · rfl
  · calc
      t = t1 ** t2 := TRACE
      _ = (t1a ** tRest) ** t2 :=
        congrArg (fun tr => tr ** t2) EQ1
      _ = t1a ** (tRest ** t2) := Eapp_assoc t1a tRest t2

@[rocq_alias star_plus_trans]
theorem star_plus_trans {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t1 : trace) (s2 : state)
    (t2 : trace) (s3 : state) (t : trace)
    (STAR : star step ge s1 t1 s2)
    (PLUS : plus step ge s2 t2 s3)
    (TRACE : t = t1 ** t2) :
    plus step ge s1 t s3 := by
  induction STAR generalizing t2 s3 t with
  | star_refl s =>
      rw [E0_left] at TRACE
      subst t
      exact PLUS
  | star_step s1 ta s2 tb sMid t1 STEP STAR EQ IH =>
      have PLUS' : plus step ge s2 (tb ** t2) s3 :=
        IH t2 s3 (tb ** t2) PLUS rfl
      apply plus_left s1 ta s2 (tb ** t2) s3 t
      · exact STEP
      · exact plus_star step ge s2 (tb ** t2) s3 PLUS'
      · calc
          t = t1 ** t2 := TRACE
          _ = (ta ** tb) ** t2 :=
            congrArg (fun tr => tr ** t2) EQ
          _ = ta ** (tb ** t2) := Eapp_assoc ta tb t2

@[rocq_alias plus_trans]
theorem plus_trans {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t1 : trace) (s2 : state)
    (t2 : trace) (s3 : state) (t : trace)
    (PLUS1 : plus step ge s1 t1 s2)
    (PLUS2 : plus step ge s2 t2 s3)
    (TRACE : t = t1 ** t2) :
    plus step ge s1 t s3 := by
  exact plus_star_trans step ge s1 t1 s2 t2 s3 t PLUS1
    (plus_star step ge s2 t2 s3 PLUS2) TRACE

@[rocq_alias plus_inv]
theorem plus_inv {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t : trace) (s2 : state)
  (PLUS : plus step ge s1 t s2) :
    step ge s1 t s2 ∨
      ∃ s' t1 t2, step ge s1 t1 s' ∧
        plus step ge s' t2 s2 ∧ t = t1 ** t2 := by
  cases PLUS
  rename_i t1 sMid t2 STEP TRACE STAR
  ·
      cases STAR with
      | star_refl s =>
          left
          rw [E0_right] at TRACE
          subst t
          exact STEP
      | star_step sMid ta sNext tb s2 t2 STEP' STAR' TRACE' =>
          right
          refine ⟨sMid, t1, ta ** tb, STEP, ?_, ?_⟩
          · exact plus_left sMid ta sNext tb s2 (ta ** tb)
              STEP' STAR' rfl
          · calc
              t = t1 ** t2 := TRACE
              _ = t1 ** (ta ** tb) :=
                congrArg (fun tr => t1 ** tr) TRACE'

@[rocq_alias star_inv]
theorem star_inv {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t : trace) (s2 : state)
    (STAR : star step ge s1 t s2) :
    (s2 = s1 ∧ t = E0) ∨ plus step ge s1 t s2 := by
  cases STAR with
  | star_refl s => exact Or.inl ⟨rfl, rfl⟩
  | star_step s1 t1 sMid t2 s2 t STEP STAR TRACE =>
      exact Or.inr (plus_left s1 t1 sMid t2 s2 t STEP STAR TRACE)

@[rocq_alias plus_ind2]
theorem plus_ind2 {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (P : state → trace → state → Prop)
    (BASE : ∀ s1 t s2, step ge s1 t s2 → P s1 t s2)
    (IND : ∀ s1 t1 s2 t2 s3 t,
      step ge s1 t1 s2 → plus step ge s2 t2 s3 →
      P s2 t2 s3 → t = t1 ** t2 → P s1 t s3)
    (s1 : state) (t : trace) (s2 : state)
    (PLUS : plus step ge s1 t s2) :
    P s1 t s2 := by
  have AUX : ∀ s1 t s2, star step ge s1 t s2 →
      ∀ s0 t0, step ge s0 t0 s1 → P s0 (t0 ** t) s2 := by
    intro s1 t s2 STAR
    induction STAR with
    | star_refl s =>
        intro s0 t0 STEP
        rw [E0_right]
        exact BASE s0 t0 s STEP
    | star_step s1 t1 sMid t2 s2 t STEP STAR TRACE IH =>
        intro s0 t0 STEP0
        have HP : P s1 (t1 ** t2) s2 := IH s1 t1 STEP
        have HPLUS : plus step ge s1 (t1 ** t2) s2 :=
          plus_left s1 t1 sMid t2 s2 (t1 ** t2) STEP STAR rfl
        rw [TRACE]
        exact IND s0 t0 s1 (t1 ** t2) s2
          (t0 ** (t1 ** t2)) STEP0 HPLUS HP rfl
  cases PLUS
  rename_i t1 sMid t2 STEP TRACE STAR
  ·
      rw [TRACE]
      exact AUX sMid t2 s2 STAR s1 t1 STEP

@[rocq_alias plus_E0_ind]
theorem plus_E0_ind {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (P : state → state → Prop)
    (BASE : ∀ s1 s2 s3,
      step ge s1 E0 s2 → star step ge s2 E0 s3 → P s1 s3)
    (s1 s2 : state) (PLUS : plus step ge s1 E0 s2) :
    P s1 s2 := by
  cases PLUS
  rename_i t1 sMid t2 STEP TRACE STAR
  ·
      have APP_EMPTY : t1 ** t2 = E0 := TRACE.symm
      rcases Eapp_E0_inv t1 t2 APP_EMPTY with ⟨T1, T2⟩
      subst t1
      subst t2
      exact BASE s1 sMid s2 STEP STAR

@[rocq_alias starN]
inductive starN {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) : Nat → state → trace → state → Prop where
  | starN_refl (s : state) : starN step ge 0 s E0 s
  | starN_step (n : Nat) (s : state) (t t1 : trace)
      (s' : state) (t2 : trace) (s'' : state)
      (STEP : step ge s t1 s')
      (STAR : starN step ge n s' t2 s'')
      (TRACE : t = t1 ** t2) :
      starN step ge (Nat.succ n) s t s''

export starN (starN_refl starN_step)

@[rocq_alias starN_star]
theorem starN_star {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (n : Nat) (s : state) (t : trace) (s' : state)
    (STAR : starN step ge n s t s') :
    star step ge s t s' := by
  induction STAR with
  | starN_refl s => exact star.star_refl s
  | starN_step n s t t1 s' t2 s'' STEP _STAR TRACE IH =>
      exact star.star_step s t1 s' t2 s'' t STEP IH TRACE

@[rocq_alias star_starN]
theorem star_starN {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s : state) (t : trace) (s' : state)
    (STAR : star step ge s t s') :
    ∃ n, starN step ge n s t s' := by
  induction STAR with
  | star_refl s => exact ⟨0, starN.starN_refl s⟩
  | star_step s1 t1 s2 t2 s3 t STEP _STAR TRACE IH =>
      rcases IH with ⟨n, STARN⟩
      exact ⟨Nat.succ n,
        starN.starN_step n s1 t t1 s2 t2 s3 STEP STARN TRACE⟩

inductive _forever {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (self : state → traceinf → Prop) :
    state → traceinf → Prop where
  | forever_intro (s1 : state) (t : trace) (s2 : state) (T : traceinf)
      (INTACT : trace_intact t) (STEP : step ge s1 t s2)
      (CONT : self s2 T) :
      _forever step ge self s1 (t *** T)

theorem forever_mon {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) : monotone2 (_forever step ge) := by
  intro s T r r' H LE
  cases H with
  | forever_intro t s2 T INTACT STEP CONT =>
      exact .forever_intro s t s2 T INTACT STEP (LE s2 T CONT)

@[rocq_alias forever]
def forever {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) : state → traceinf → Prop :=
  paco2 (_forever step ge) Bot2

@[rocq_alias forever_intro]
theorem forever_intro {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t : trace) (s2 : state) (T : traceinf)
    (INTACT : trace_intact t) (STEP : step ge s1 t s2)
    (CONT : forever step ge s2 T) :
    forever step ge s1 (t *** T) := by
  apply paco2_fold (_forever step ge) Bot2 s1 (t *** T)
  exact .forever_intro s1 t s2 T INTACT STEP (Or.inl CONT)

theorem forever_unfold {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s : state) (T : traceinf)
    (H : forever step ge s T) :
    _forever step ge (forever step ge) s T := by
  have HU := paco2_unfold (_forever step ge)
    (forever_mon step ge) Bot2 s T H
  cases HU with
  | forever_intro t s2 T' INTACT STEP CONT =>
      apply _forever.forever_intro s t s2 T' INTACT STEP
      rcases CONT with CONT | BOT
      · exact CONT
      · exact BOT.elim

@[rocq_alias star_forever]
theorem star_forever {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t : trace) (s2 : state)
    (INTACT : trace_intact t) (STAR : star step ge s1 t s2)
    (T : traceinf) (FOREVER : forever step ge s2 T) :
    forever step ge s1 (t *** T) := by
  induction STAR generalizing T with
  | star_refl s =>
      rw [E0_left_inf]
      exact FOREVER
  | star_step s1 t1 sMid t2 s2 t STEP STAR TRACE IH =>
      subst t
      rcases trace_intact_app_rev t1 t2 INTACT with
        ⟨INTACT1, INTACT2⟩
      rw [Eappinf_assoc]
      apply forever_intro step ge s1 t1 sMid (t2 *** T) INTACT1 STEP
      exact IH INTACT2 T FOREVER

inductive _forever_N {genv state A : Type}
    (step : genv → state → trace → state → Prop)
    (order : A → A → Prop) (ge : genv)
    (self : A → state → traceinf → Prop) :
    A → state → traceinf → Prop where
  | forever_N_star (s1 : state) (t : trace) (s2 : state)
      (a1 a2 : A) (T1 T2 : traceinf)
      (STAR : star step ge s1 t s2) (ORD : order a2 a1)
      (CONT : self a2 s2 T2) (TRACE : T1 = t *** T2)
      (INTACT : trace_intact t) :
      _forever_N step order ge self a1 s1 T1
  | forever_N_plus (s1 : state) (t : trace) (s2 : state)
      (a1 a2 : A) (T1 T2 : traceinf)
      (PLUS : plus step ge s1 t s2)
      (CONT : self a2 s2 T2) (TRACE : T1 = t *** T2)
      (INTACT : trace_intact t) :
      _forever_N step order ge self a1 s1 T1

theorem forever_N_mon {genv state A : Type}
    (step : genv → state → trace → state → Prop)
    (order : A → A → Prop) (ge : genv) :
    monotone3 (_forever_N step order ge) := by
  intro a s T r r' H LE
  cases H
  case forever_N_star =>
    rename_i t s2 a2 T2 CONT INTACT ORD STAR TRACE
    exact .forever_N_star s t s2 a a2 T T2 STAR ORD
      (LE a2 s2 T2 CONT) TRACE INTACT
  case forever_N_plus =>
    rename_i t s2 a2 T2 CONT INTACT PLUS TRACE
    exact .forever_N_plus s t s2 a a2 T T2 PLUS
      (LE a2 s2 T2 CONT) TRACE INTACT

@[rocq_alias forever_N]
def forever_N {genv state A : Type}
    (step : genv → state → trace → state → Prop)
    (order : A → A → Prop) (ge : genv) :
    A → state → traceinf → Prop :=
  paco3 (_forever_N step order ge) Bot3

@[rocq_alias forever_N_star]
theorem forever_N_star {genv state A : Type}
    (step : genv → state → trace → state → Prop)
    (order : A → A → Prop) (ge : genv)
    (s1 : state) (t : trace) (s2 : state)
    (a1 a2 : A) (T1 T2 : traceinf)
    (STAR : star step ge s1 t s2) (ORD : order a2 a1)
    (CONT : forever_N step order ge a2 s2 T2)
    (TRACE : T1 = t *** T2) (INTACT : trace_intact t) :
    forever_N step order ge a1 s1 T1 := by
  apply paco3_fold (_forever_N step order ge) Bot3 a1 s1 T1
  exact .forever_N_star s1 t s2 a1 a2 T1 T2 STAR ORD
    (Or.inl CONT) TRACE INTACT

@[rocq_alias forever_N_plus]
theorem forever_N_plus {genv state A : Type}
    (step : genv → state → trace → state → Prop)
    (order : A → A → Prop) (ge : genv)
    (s1 : state) (t : trace) (s2 : state)
    (a1 a2 : A) (T1 T2 : traceinf)
    (PLUS : plus step ge s1 t s2)
    (CONT : forever_N step order ge a2 s2 T2)
    (TRACE : T1 = t *** T2) (INTACT : trace_intact t) :
    forever_N step order ge a1 s1 T1 := by
  apply paco3_fold (_forever_N step order ge) Bot3 a1 s1 T1
  exact .forever_N_plus s1 t s2 a1 a2 T1 T2 PLUS
    (Or.inl CONT) TRACE INTACT

theorem forever_N_unfold {genv state A : Type}
    (step : genv → state → trace → state → Prop)
    (order : A → A → Prop) (ge : genv)
    (a : A) (s : state) (T : traceinf)
    (H : forever_N step order ge a s T) :
    _forever_N step order ge (forever_N step order ge) a s T := by
  have HU := paco3_unfold (_forever_N step order ge)
    (forever_N_mon step order ge) Bot3 a s T H
  cases HU
  case forever_N_star =>
    rename_i t s2 a2 T2 CONT INTACT ORD STAR TRACE
    apply _forever_N.forever_N_star s t s2 a a2 T T2 STAR ORD
    · rcases CONT with CONT | BOT
      · exact CONT
      · exact BOT.elim
    · exact TRACE
    · exact INTACT
  case forever_N_plus =>
    rename_i t s2 a2 T2 CONT INTACT PLUS TRACE
    apply _forever_N.forever_N_plus s t s2 a a2 T T2 PLUS
    · rcases CONT with CONT | BOT
      · exact CONT
      · exact BOT.elim
    · exact TRACE
    · exact INTACT

@[rocq_alias forever_N_inv]
theorem forever_N_inv {genv state A : Type}
    (step : genv → state → trace → state → Prop)
    (order : A → A → Prop) (order_wf : WellFounded order)
    (ge : genv) (a : A) (s : state) (T : traceinf)
    (H : forever_N step order ge a s T) :
    ∃ t s' a' T', step ge s t s' ∧
      forever_N step order ge a' s' T' ∧
      T = t *** T' ∧ trace_intact t := by
  induction a using order_wf.induction generalizing s T with
  | h a IH =>
      have HU := forever_N_unfold step order ge a s T H
      cases HU
      case forever_N_star =>
        rename_i t s2 a2 T2 CONT INTACT ORD STAR TRACE
        cases STAR
        case star_refl =>
          rw [E0_left_inf] at TRACE
          subst T
          exact IH a2 ORD s T2 CONT
        case star_step =>
          rename_i t1 sMid t2 STEP TRACE' STAR'
          rw [TRACE'] at INTACT TRACE
          rcases trace_intact_app_rev t1 t2 INTACT with
            ⟨INTACT1, INTACT2⟩
          refine ⟨t1, sMid, a, t2 *** T2, STEP, ?_, ?_, INTACT1⟩
          · exact forever_N_star step order ge
              sMid t2 s2 a a2 (t2 *** T2) T2
              STAR' ORD CONT rfl INTACT2
          · calc
              T = (t1 ** t2) *** T2 := TRACE
              _ = t1 *** (t2 *** T2) := Eappinf_assoc t1 t2 T2
      case forever_N_plus =>
        rename_i t s2 a2 T2 CONT INTACT PLUS TRACE
        cases PLUS
        rename_i t1 sMid t2 STEP TRACE' STAR
        rw [TRACE'] at INTACT TRACE
        rcases trace_intact_app_rev t1 t2 INTACT with
          ⟨INTACT1, INTACT2⟩
        refine ⟨t1, sMid, a2, t2 *** T2, STEP, ?_, ?_, INTACT1⟩
        · cases STAR
          case star_refl =>
            rw [E0_left_inf]
            exact CONT
          case star_step =>
            rename_i t1' sMid' t2' STEP' TRACE'' STAR'
            rw [TRACE''] at INTACT2 ⊢
            have PLUSREST : plus step ge sMid (t1' ** t2') s2 :=
              plus_left sMid t1' sMid' t2' s2 (t1' ** t2')
                STEP' STAR' rfl
            exact forever_N_plus step order ge
              sMid (t1' ** t2') s2 a2 a2
              ((t1' ** t2') *** T2) T2 PLUSREST CONT rfl INTACT2
        · calc
            T = (t1 ** t2) *** T2 := TRACE
            _ = t1 *** (t2 *** T2) := Eappinf_assoc t1 t2 T2

@[rocq_alias forever_N_forever]
theorem forever_N_forever {genv state A : Type}
    (step : genv → state → trace → state → Prop)
    (order : A → A → Prop) (order_wf : WellFounded order)
    (ge : genv) (a : A) (s : state) (T : traceinf)
    (H : forever_N step order ge a s T) :
    forever step ge s T := by
  let R : state → traceinf → Prop := fun s T =>
    ∃ a, forever_N step order ge a s T
  have HR : R <2= forever step ge := by
    apply paco2_acc (_forever step ge) R Bot2
    intro rr INC CIH s T HS
    rcases HS with ⟨a, FOREVER⟩
    rcases forever_N_inv step order order_wf ge a s T FOREVER with
      ⟨t, s', a', T', STEP, CONT, TRACE, INTACT⟩
    subst T
    apply paco2_fold
    apply _forever.forever_intro s t s' T' INTACT STEP
    right
    apply CIH
    exact ⟨a', CONT⟩
  apply HR
  exact ⟨a, H⟩

inductive _forever_plus {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (self : state → traceinf → Prop) :
    state → traceinf → Prop where
  | forever_plus_intro (s1 : state) (t : trace) (s2 : state)
      (T1 T2 : traceinf) (PLUS : plus step ge s1 t s2)
      (CONT : self s2 T2) (TRACE : T1 = t *** T2)
      (INTACT : trace_intact t) :
      _forever_plus step ge self s1 T1

theorem forever_plus_mon {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) : monotone2 (_forever_plus step ge) := by
  intro s T r r' H LE
  cases H
  case forever_plus_intro =>
    rename_i t s2 T2 PLUS CONT INTACT TRACE
    exact .forever_plus_intro s t s2 T T2 PLUS
      (LE s2 T2 CONT) TRACE INTACT

@[rocq_alias forever_plus]
def forever_plus {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) : state → traceinf → Prop :=
  paco2 (_forever_plus step ge) Bot2

@[rocq_alias forever_plus_intro]
theorem forever_plus_intro {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t : trace) (s2 : state)
    (T1 T2 : traceinf) (PLUS : plus step ge s1 t s2)
    (CONT : forever_plus step ge s2 T2)
    (TRACE : T1 = t *** T2) (INTACT : trace_intact t) :
    forever_plus step ge s1 T1 := by
  apply paco2_fold (_forever_plus step ge) Bot2 s1 T1
  exact .forever_plus_intro s1 t s2 T1 T2 PLUS
    (Or.inl CONT) TRACE INTACT

theorem forever_plus_unfold {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s : state) (T : traceinf)
    (H : forever_plus step ge s T) :
    _forever_plus step ge (forever_plus step ge) s T := by
  have HU := paco2_unfold (_forever_plus step ge)
    (forever_plus_mon step ge) Bot2 s T H
  cases HU
  case forever_plus_intro =>
    rename_i t s2 T2 PLUS CONT INTACT TRACE
    apply _forever_plus.forever_plus_intro s t s2 T T2 PLUS
    · rcases CONT with CONT | BOT
      · exact CONT
      · exact BOT.elim
    · exact TRACE
    · exact INTACT

@[rocq_alias forever_plus_inv]
theorem forever_plus_inv {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s : state) (T : traceinf)
    (H : forever_plus step ge s T) :
    ∃ s' t T', step ge s t s' ∧
      forever_plus step ge s' T' ∧
      T = t *** T' ∧ trace_intact t := by
  have HU := forever_plus_unfold step ge s T H
  cases HU
  case forever_plus_intro =>
    rename_i t s2 T2 PLUS CONT INTACT TRACE
    cases PLUS
    rename_i t1 sMid t2 STEP TRACE' STAR
    rw [TRACE'] at INTACT TRACE
    rcases trace_intact_app_rev t1 t2 INTACT with
      ⟨INTACT1, INTACT2⟩
    refine ⟨sMid, t1, t2 *** T2, STEP, ?_, ?_, INTACT1⟩
    · cases STAR
      case star_refl =>
        rw [E0_left_inf]
        exact CONT
      case star_step =>
        rename_i t1' sMid' t2' STEP' TRACE'' STAR'
        rw [TRACE''] at INTACT2 ⊢
        have PLUSREST : plus step ge sMid (t1' ** t2') s2 :=
          plus_left sMid t1' sMid' t2' s2 (t1' ** t2')
            STEP' STAR' rfl
        exact forever_plus_intro step ge
          sMid (t1' ** t2') s2 ((t1' ** t2') *** T2) T2
          PLUSREST CONT rfl INTACT2
    · calc
        T = (t1 ** t2) *** T2 := TRACE
        _ = t1 *** (t2 *** T2) := Eappinf_assoc t1 t2 T2

@[rocq_alias forever_plus_forever]
theorem forever_plus_forever {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s : state) (T : traceinf)
    (H : forever_plus step ge s T) :
    forever step ge s T := by
  have HR : forever_plus step ge <2= forever step ge := by
    apply paco2_acc (_forever step ge) (forever_plus step ge) Bot2
    intro rr INC CIH s T FOREVER
    rcases forever_plus_inv step ge s T FOREVER with
      ⟨s', t, T', STEP, CONT, TRACE, INTACT⟩
    subst T
    apply paco2_fold
    apply _forever.forever_intro s t s' T' INTACT STEP
    right
    exact CIH s' T' CONT
  exact HR s T H

inductive _forever_silent {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (self : state → Prop) : state → Prop where
  | forever_silent_intro (s1 s2 : state)
      (STEP : step ge s1 E0 s2) (CONT : self s2) :
      _forever_silent step ge self s1

theorem forever_silent_mon {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) : monotone1 (_forever_silent step ge) := by
  intro s r r' H LE
  cases H with
  | forever_silent_intro s2 STEP CONT =>
      exact .forever_silent_intro s s2 STEP (LE s2 CONT)

@[rocq_alias forever_silent]
def forever_silent {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) : state → Prop :=
  paco1 (_forever_silent step ge) Bot1

@[rocq_alias forever_silent_intro]
theorem forever_silent_intro {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 s2 : state) (STEP : step ge s1 E0 s2)
    (CONT : forever_silent step ge s2) : forever_silent step ge s1 := by
  apply paco1_fold (_forever_silent step ge) Bot1 s1
  exact .forever_silent_intro s1 s2 STEP (Or.inl CONT)

theorem forever_silent_unfold {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s : state) (H : forever_silent step ge s) :
    _forever_silent step ge (forever_silent step ge) s := by
  have HU := paco1_unfold (_forever_silent step ge)
    (forever_silent_mon step ge) Bot1 s H
  cases HU with
  | forever_silent_intro s2 STEP CONT =>
      apply _forever_silent.forever_silent_intro s s2 STEP
      rcases CONT with CONT | BOT
      · exact CONT
      · exact BOT.elim

inductive _forever_silent_N {genv state A : Type}
    (step : genv → state → trace → state → Prop)
    (order : A → A → Prop) (ge : genv)
    (self : A → state → Prop) : A → state → Prop where
  | forever_silent_N_star (s1 s2 : state) (a1 a2 : A)
      (STAR : star step ge s1 E0 s2) (ORD : order a2 a1)
      (SIL : self a2 s2) :
      _forever_silent_N step order ge self a1 s1
  | forever_silent_N_plus (s1 s2 : state) (a1 a2 : A)
      (PLUS : plus step ge s1 E0 s2) (SIL : self a2 s2) :
      _forever_silent_N step order ge self a1 s1

theorem forever_silent_N_mon {genv state A : Type}
    (step : genv → state → trace → state → Prop)
    (order : A → A → Prop) (ge : genv) :
    monotone2 (_forever_silent_N step order ge) := by
  intro a s r r' H LE
  cases H
  case forever_silent_N_star =>
    rename_i s2 a2 SIL ORD STAR
    exact .forever_silent_N_star s s2 a a2 STAR ORD
      (LE a2 s2 SIL)
  case forever_silent_N_plus =>
    rename_i s2 a2 SIL PLUS
    exact .forever_silent_N_plus s s2 a a2 PLUS
      (LE a2 s2 SIL)

@[rocq_alias forever_silent_N]
def forever_silent_N {genv state A : Type}
    (step : genv → state → trace → state → Prop)
    (order : A → A → Prop) (ge : genv) : A → state → Prop :=
  paco2 (_forever_silent_N step order ge) Bot2

@[rocq_alias forever_silent_N_star]
theorem forever_silent_N_star {genv state A : Type}
    (step : genv → state → trace → state → Prop)
    (order : A → A → Prop) (ge : genv)
    (s1 s2 : state) (a1 a2 : A)
    (STAR : star step ge s1 E0 s2) (ORD : order a2 a1)
    (SIL : forever_silent_N step order ge a2 s2) :
    forever_silent_N step order ge a1 s1 := by
  apply paco2_fold (_forever_silent_N step order ge) Bot2 a1 s1
  exact .forever_silent_N_star s1 s2 a1 a2 STAR ORD (Or.inl SIL)

@[rocq_alias forever_silent_N_plus]
theorem forever_silent_N_plus {genv state A : Type}
    (step : genv → state → trace → state → Prop)
    (order : A → A → Prop) (ge : genv)
    (s1 s2 : state) (a1 a2 : A)
    (PLUS : plus step ge s1 E0 s2)
    (SIL : forever_silent_N step order ge a2 s2) :
    forever_silent_N step order ge a1 s1 := by
  apply paco2_fold (_forever_silent_N step order ge) Bot2 a1 s1
  exact .forever_silent_N_plus s1 s2 a1 a2 PLUS (Or.inl SIL)

theorem forever_silent_N_unfold {genv state A : Type}
    (step : genv → state → trace → state → Prop)
    (order : A → A → Prop) (ge : genv)
    (a : A) (s : state) (H : forever_silent_N step order ge a s) :
    _forever_silent_N step order ge
      (forever_silent_N step order ge) a s := by
  have HU := paco2_unfold (_forever_silent_N step order ge)
    (forever_silent_N_mon step order ge) Bot2 a s H
  cases HU
  case forever_silent_N_star =>
    rename_i s2 a2 SIL ORD STAR
    apply _forever_silent_N.forever_silent_N_star
      s s2 a a2 STAR ORD
    rcases SIL with SIL | BOT
    · exact SIL
    · exact BOT.elim
  case forever_silent_N_plus =>
    rename_i s2 a2 SIL PLUS
    apply _forever_silent_N.forever_silent_N_plus
      s s2 a a2 PLUS
    rcases SIL with SIL | BOT
    · exact SIL
    · exact BOT.elim

@[rocq_alias forever_silent_N_inv]
theorem forever_silent_N_inv {genv state A : Type}
    (step : genv → state → trace → state → Prop)
    (order : A → A → Prop) (order_wf : WellFounded order)
    (ge : genv) (a : A) (s : state)
    (H : forever_silent_N step order ge a s) :
    ∃ s' a', step ge s E0 s' ∧
      forever_silent_N step order ge a' s' := by
  induction a using order_wf.induction generalizing s with
  | h a IH =>
      have HU := forever_silent_N_unfold step order ge a s H
      cases HU
      case forever_silent_N_star =>
        rename_i s2 a2 SIL ORD STAR
        cases STAR
        case star_refl => exact IH a2 ORD s SIL
        case star_step =>
          rename_i t1 smid t2 STEP TRACE REST
          rcases Eapp_E0_inv t1 t2 TRACE.symm with ⟨T1, T2⟩
          subst t1
          subst t2
          refine ⟨smid, a, STEP, ?_⟩
          exact forever_silent_N_star step order ge
            smid s2 a a2 REST ORD SIL
      case forever_silent_N_plus =>
        rename_i s2 a2 SIL PLUS
        cases PLUS
        rename_i t1 smid t2 STEP TRACE REST
        rcases Eapp_E0_inv t1 t2 TRACE.symm with ⟨T1, T2⟩
        subst t1
        subst t2
        refine ⟨smid, a2, STEP, ?_⟩
        cases REST
        case star_refl => exact SIL
        case star_step =>
          rename_i t1' smid' t2' STEP' TRACE' REST'
          have PLUSREST : plus step ge smid E0 s2 := by
            apply plus_left
            · exact STEP'
            · exact REST'
            · exact TRACE'
          exact forever_silent_N_plus step order ge
            smid s2 a2 a2 PLUSREST SIL

@[rocq_alias forever_silent_N_forever]
theorem forever_silent_N_forever {genv state A : Type}
    (step : genv → state → trace → state → Prop)
    (order : A → A → Prop) (order_wf : WellFounded order)
    (ge : genv) (a : A) (s : state)
    (H : forever_silent_N step order ge a s) :
    forever_silent step ge s := by
  let R : state → Prop := fun s =>
    ∃ a, forever_silent_N step order ge a s
  have HR : R <1= forever_silent step ge := by
    apply paco1_acc (_forever_silent step ge) R Bot1
    intro rr INC CIH s HS
    rcases HS with ⟨a, SILENT⟩
    rcases forever_silent_N_inv step order order_wf ge a s SILENT with
      ⟨s', a', STEP, SILENT'⟩
    apply paco1_fold
    apply _forever_silent.forever_silent_intro s s' STEP
    right
    apply CIH
    exact ⟨a', SILENT'⟩
  apply HR
  exact ⟨a, H⟩

inductive _forever_reactive {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (self : state → traceinf → Prop) :
    state → traceinf → Prop where
  | forever_reactive_intro (s1 s2 : state) (t : trace) (T : traceinf)
      (INTACT : trace_intact t) (STAR : star step ge s1 t s2)
      (NONEMPTY : t ≠ E0) (CONT : self s2 T) :
      _forever_reactive step ge self s1 (t *** T)

theorem forever_reactive_mon {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) : monotone2 (_forever_reactive step ge) := by
  intro s T r r' H LE
  cases H with
  | forever_reactive_intro s2 t T INTACT STAR NONEMPTY CONT =>
      exact .forever_reactive_intro s s2 t T INTACT STAR NONEMPTY
        (LE s2 T CONT)

@[rocq_alias forever_reactive]
def forever_reactive {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) : state → traceinf → Prop :=
  paco2 (_forever_reactive step ge) Bot2

@[rocq_alias forever_reactive_intro]
theorem forever_reactive_intro {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 s2 : state) (t : trace) (T : traceinf)
    (INTACT : trace_intact t) (STAR : star step ge s1 t s2)
    (NONEMPTY : t ≠ E0) (CONT : forever_reactive step ge s2 T) :
    forever_reactive step ge s1 (t *** T) := by
  apply paco2_fold (_forever_reactive step ge) Bot2 s1 (t *** T)
  exact .forever_reactive_intro s1 s2 t T INTACT STAR NONEMPTY (Or.inl CONT)

theorem forever_reactive_unfold {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s : state) (T : traceinf)
    (H : forever_reactive step ge s T) :
    _forever_reactive step ge (forever_reactive step ge) s T := by
  have HU := paco2_unfold (_forever_reactive step ge)
    (forever_reactive_mon step ge) Bot2 s T H
  cases HU with
  | forever_reactive_intro s2 t T' INTACT STAR NONEMPTY CONT =>
      apply _forever_reactive.forever_reactive_intro
        s s2 t T' INTACT STAR NONEMPTY
      rcases CONT with CONT | BOT
      · exact CONT
      · exact BOT.elim

@[rocq_alias star_forever_reactive]
theorem star_forever_reactive {genv state : Type}
    (step : genv → state → trace → state → Prop)
    (ge : genv) (s1 : state) (t : trace) (s2 : state) (T : traceinf)
    (INTACT : trace_intact t) (STAR : star step ge s1 t s2)
    (FOREVER : forever_reactive step ge s2 T) :
    forever_reactive step ge s1 (t *** T) := by
  have HU := forever_reactive_unfold step ge s2 T FOREVER
  cases HU with
  | forever_reactive_intro s3 t' T' INTACT' STAR' NONEMPTY CONT =>
      rw [← Eappinf_assoc]
      apply forever_reactive_intro step ge s1 s3 (t ** t') T'
      · exact trace_intact_app t t' INTACT INTACT'
      · exact star_trans step ge s1 t s2 STAR t' s3 (t ** t') STAR' rfl
      · intro EQ
        have PARTS := Eapp_E0_inv t t' EQ
        exact NONEMPTY PARTS.2
      · exact CONT

@[rocq_alias semantics]
structure semantics : Type 1 where
  state : Type
  genvtype : Type
  step : genvtype → state → trace → state → Prop
  initial_state : state → Prop
  initial_capture : state → state → Prop
  initial_pimap : state → ident → Option Int
  final_state : state → int → Prop
  is_external : genvtype → state → Prop
  globalenv : genvtype
  symbolenv : Senv.t

@[rocq_alias Semantics]
def Semantics {state funtype vartype : Type}
    (step : Genv.t funtype vartype → state → trace → state → Prop)
    (initial_state : state → Prop)
    (initial_capture : state → state → Prop)
    (initial_pimap : state → ident → Option Int)
    (final_state : state → int → Prop)
    (is_external : Genv.t funtype vartype → state → Prop)
    (globalenv : Genv.t funtype vartype) : semantics where
  state := state
  genvtype := Genv.t funtype vartype
  step := step
  initial_state := initial_state
  initial_capture := initial_capture
  initial_pimap := initial_pimap
  final_state := final_state
  is_external := is_external
  globalenv := globalenv
  symbolenv := Genv.to_senv globalenv

abbrev Step (L : semantics) : L.state → trace → L.state → Prop :=
  L.step L.globalenv

abbrev Star (L : semantics) : L.state → trace → L.state → Prop :=
  star L.step L.globalenv

abbrev StarN (L : semantics) : Nat → L.state → trace → L.state → Prop :=
  starN L.step L.globalenv

abbrev Plus (L : semantics) : L.state → trace → L.state → Prop :=
  plus L.step L.globalenv

abbrev Forever_silent (L : semantics) : L.state → Prop :=
  forever_silent L.step L.globalenv

abbrev Forever_reactive (L : semantics) : L.state → traceinf → Prop :=
  forever_reactive L.step L.globalenv

abbrev Nostep (L : semantics) : L.state → Prop :=
  nostep L.step L.globalenv

@[rocq_alias fsim_properties]
structure fsim_properties (L1 L2 : semantics) (index : Type)
    (order : index → index → Prop)
    (match_states : index → L1.state → L2.state → Prop) : Prop where
  fsim_order_wf : WellFounded order
  fsim_match_initial_states : ∀ s1, L1.initial_state s1 →
    ∃ i s2, L2.initial_state s2 ∧ match_states i s1 s2
  fsim_match_final_states : ∀ i s1 s2 r,
    match_states i s1 s2 → L1.final_state s1 r → L2.final_state s2 r
  fsim_simulation : ∀ s1 t s1', Step L1 s1 t s1' →
    ∀ i s2, match_states i s1 s2 →
    ∃ i' s2',
      (Plus L2 s2 t s2' ∨
        (Star L2 s2 t s2' ∧ order i' i)) ∧
      match_states i' s1' s2'
  fsim_public_preserved : ∀ id,
    L2.symbolenv.public_symbol id = L1.symbolenv.public_symbol id

@[rocq_alias forward_simulation]
inductive forward_simulation (L1 L2 : semantics) : Prop where
  | Forward_simulation (index : Type) (order : index → index → Prop)
      (match_states : index → L1.state → L2.state → Prop)
      (props : fsim_properties L1 L2 index order match_states) :
      forward_simulation L1 L2

export forward_simulation (Forward_simulation)

@[rocq_alias fsim_simulation']
theorem fsim_simulation' (L1 L2 : semantics) (index : Type)
    (order : index → index → Prop)
    (match_states : index → L1.state → L2.state → Prop)
    (S : fsim_properties L1 L2 index order match_states)
    (i : index) (s1 : L1.state) (t : trace) (s1' : L1.state)
    (STEP : Step L1 s1 t s1') (s2 : L2.state)
    (MATCH : match_states i s1 s2) :
    (∃ i' s2', Plus L2 s2 t s2' ∧ match_states i' s1' s2') ∨
      (∃ i', order i' i ∧ t = E0 ∧ match_states i' s1' s2) := by
  rcases S.fsim_simulation s1 t s1' STEP i s2 MATCH with
    ⟨i', s2', STEPS, MATCH'⟩
  rcases STEPS with PLUS | ⟨STAR, ORD⟩
  · exact Or.inl ⟨i', s2', PLUS, MATCH'⟩
  · cases STAR with
    | star_refl s =>
        exact Or.inr ⟨i', ORD, rfl, MATCH'⟩
    | star_step s2 t1 sMid t2 s2' t STEP' STAR TRACE =>
        exact Or.inl ⟨i', s2',
          plus_left s2 t1 sMid t2 s2' t STEP' STAR TRACE, MATCH'⟩

section FORWARD_SIMU_DIAGRAMS

variable (L1 L2 : semantics)

variable (public_preserved : ∀ id,
  L2.symbolenv.public_symbol id = L1.symbolenv.public_symbol id)

variable (match_states : L1.state → L2.state → Prop)

variable (match_initial_states : ∀ s1, L1.initial_state s1 →
  ∃ s2, L2.initial_state s2 ∧ match_states s1 s2)

variable (match_final_states : ∀ s1 s2 r,
  match_states s1 s2 → L1.final_state s1 r → L2.final_state s2 r)

include public_preserved match_initial_states match_final_states

@[rocq_alias forward_simulation_star_wf]
theorem forward_simulation_star_wf
    (order : L1.state → L1.state → Prop)
    (order_wf : WellFounded order)
    (simulation : ∀ s1 t s1', Step L1 s1 t s1' →
      ∀ s2, match_states s1 s2 →
      ∃ s2',
        (Plus L2 s2 t s2' ∨
          (Star L2 s2 t s2' ∧ order s1' s1)) ∧
        match_states s1' s2') :
    forward_simulation L1 L2 := by
  let indexed_match : L1.state → L1.state → L2.state → Prop :=
    fun idx s1 s2 => idx = s1 ∧ match_states s1 s2
  apply forward_simulation.Forward_simulation L1.state order indexed_match
  refine {
    fsim_order_wf := order_wf
    fsim_match_initial_states := ?_
    fsim_match_final_states := ?_
    fsim_simulation := ?_
    fsim_public_preserved := public_preserved
  }
  · intro s1 INIT
    rcases match_initial_states s1 INIT with ⟨s2, INIT2, MATCH⟩
    exact ⟨s1, s2, INIT2, rfl, MATCH⟩
  · intro i s1 s2 r MATCH FINAL
    rcases MATCH with ⟨EQ, MATCH⟩
    subst i
    exact match_final_states s1 s2 r MATCH FINAL
  · intro s1 t s1' STEP i s2 MATCH
    rcases MATCH with ⟨EQ, MATCH⟩
    subst i
    rcases simulation s1 t s1' STEP s2 MATCH with
      ⟨s2', STEPS, MATCH'⟩
    exact ⟨s1', s2', STEPS, rfl, MATCH'⟩

@[rocq_alias forward_simulation_star]
theorem forward_simulation_star
    (measure : L1.state → Nat)
    (simulation : ∀ s1 t s1', Step L1 s1 t s1' →
      ∀ s2, match_states s1 s2 →
      (∃ s2', Plus L2 s2 t s2' ∧ match_states s1' s2') ∨
        (measure s1' < measure s1 ∧ t = E0 ∧
          match_states s1' s2)) :
    forward_simulation L1 L2 := by
  apply forward_simulation_star_wf
    (L1 := L1) (L2 := L2)
    (public_preserved := public_preserved)
    (match_states := match_states)
    (match_initial_states := match_initial_states)
    (match_final_states := match_final_states)
    (order := fun s1' s1 => measure s1' < measure s1)
    (order_wf := (_root_.measure measure).wf)
  intro s1 t s1' STEP s2 MATCH
  rcases simulation s1 t s1' STEP s2 MATCH with
    ⟨s2', PLUS, MATCH'⟩ | ⟨MEASURE, TRACE, MATCH'⟩
  · exact ⟨s2', Or.inl PLUS, MATCH'⟩
  · refine ⟨s2, Or.inr ⟨?_, MEASURE⟩, MATCH'⟩
    subst t
    exact star_refl s2

@[rocq_alias forward_simulation_plus]
theorem forward_simulation_plus
    (simulation : ∀ s1 t s1', Step L1 s1 t s1' →
      ∀ s2, match_states s1 s2 →
      ∃ s2', Plus L2 s2 t s2' ∧ match_states s1' s2') :
    forward_simulation L1 L2 := by
  apply forward_simulation_star
    (L1 := L1) (L2 := L2)
    (public_preserved := public_preserved)
    (match_states := match_states)
    (match_initial_states := match_initial_states)
    (match_final_states := match_final_states)
    (measure := fun _ => 0)
  intro s1 t s1' STEP s2 MATCH
  left
  exact simulation s1 t s1' STEP s2 MATCH

@[rocq_alias forward_simulation_step]
theorem forward_simulation_step
    (simulation : ∀ s1 t s1', Step L1 s1 t s1' →
      ∀ s2, match_states s1 s2 →
      ∃ s2', Step L2 s2 t s2' ∧ match_states s1' s2') :
    forward_simulation L1 L2 := by
  apply forward_simulation_plus
    (L1 := L1) (L2 := L2)
    (public_preserved := public_preserved)
    (match_states := match_states)
    (match_initial_states := match_initial_states)
    (match_final_states := match_final_states)
  intro s1 t s1' STEP s2 MATCH
  rcases simulation s1 t s1' STEP s2 MATCH with
    ⟨s2', STEP', MATCH'⟩
  exact ⟨s2', plus_one L2.step L2.globalenv s2 t s2' STEP', MATCH'⟩

@[rocq_alias forward_simulation_opt]
theorem forward_simulation_opt
    (measure : L1.state → Nat)
    (simulation : ∀ s1 t s1', Step L1 s1 t s1' →
      ∀ s2, match_states s1 s2 →
      (∃ s2', Step L2 s2 t s2' ∧ match_states s1' s2') ∨
        (measure s1' < measure s1 ∧ t = E0 ∧
          match_states s1' s2)) :
    forward_simulation L1 L2 := by
  apply forward_simulation_star
    (L1 := L1) (L2 := L2)
    (public_preserved := public_preserved)
    (match_states := match_states)
    (match_initial_states := match_initial_states)
    (match_final_states := match_final_states)
    (measure := measure)
  intro s1 t s1' STEP s2 MATCH
  rcases simulation s1 t s1' STEP s2 MATCH with
    ⟨s2', STEP', MATCH'⟩ | STUTTER
  · left
    exact ⟨s2', plus_one L2.step L2.globalenv s2 t s2' STEP', MATCH'⟩
  · exact Or.inr STUTTER

end FORWARD_SIMU_DIAGRAMS

section SIMULATION_SEQUENCES

variable (L1 L2 : semantics) (index : Type)
variable (order : index → index → Prop)
variable (match_states : index → L1.state → L2.state → Prop)
variable (S : fsim_properties L1 L2 index order match_states)

include S

@[rocq_alias simulation_star]
theorem simulation_star (s1 : L1.state) (t : trace) (s1' : L1.state)
    (STAR : Star L1 s1 t s1') (i : index) (s2 : L2.state)
    (MATCH : match_states i s1 s2) :
    ∃ i' s2', Star L2 s2 t s2' ∧ match_states i' s1' s2' := by
  induction STAR generalizing i s2 with
  | star_refl s =>
      exact ⟨i, s2, star_refl s2, MATCH⟩
  | star_step s1 t1 sMid t2 s1' t STEP STAR TRACE IH =>
      rcases S.fsim_simulation s1 t1 sMid STEP i s2 MATCH with
        ⟨i', s2', STEPS, MATCH'⟩
      rcases IH i' s2' MATCH' with ⟨i'', s2'', STAR2, MATCH''⟩
      have STAR1 : Star L2 s2 t1 s2' := by
        rcases STEPS with PLUS | ⟨STAR, _ORD⟩
        · exact plus_star L2.step L2.globalenv s2 t1 s2' PLUS
        · exact STAR
      refine ⟨i'', s2'', ?_, MATCH''⟩
      exact star_trans L2.step L2.globalenv s2 t1 s2' STAR1
        t2 s2'' t STAR2 TRACE

@[rocq_alias simulation_plus]
theorem simulation_plus (s1 : L1.state) (t : trace) (s1' : L1.state)
    (PLUS : Plus L1 s1 t s1') (i : index) (s2 : L2.state)
    (MATCH : match_states i s1 s2) :
    (∃ i' s2', Plus L2 s2 t s2' ∧ match_states i' s1' s2') ∨
      (∃ i', Relation.TransGen order i' i ∧ t = E0 ∧
        match_states i' s1' s2) := by
  let P : L1.state → trace → L1.state → Prop :=
    fun s1 t s1' => ∀ i s2, match_states i s1 s2 →
      (∃ i' s2', Plus L2 s2 t s2' ∧ match_states i' s1' s2') ∨
        (∃ i', Relation.TransGen order i' i ∧ t = E0 ∧
          match_states i' s1' s2)
  have BASE : ∀ s1 t s1', Step L1 s1 t s1' → P s1 t s1' := by
    intro s1 t s1' STEP i s2 MATCH
    rcases fsim_simulation' L1 L2 index order match_states S
      i s1 t s1' STEP s2 MATCH with FORWARD | STUTTER
    · exact Or.inl FORWARD
    · rcases STUTTER with ⟨i', ORD, TRACE, MATCH'⟩
      exact Or.inr ⟨i', Relation.TransGen.single ORD, TRACE, MATCH'⟩
  have IND : ∀ s1 t1 sMid t2 s1' t,
      Step L1 s1 t1 sMid → Plus L1 sMid t2 s1' →
      P sMid t2 s1' → t = t1 ** t2 → P s1 t s1' := by
    intro s1 t1 sMid t2 s1' t STEP PLUS IH TRACE i s2 MATCH
    rcases fsim_simulation' L1 L2 index order match_states S
      i s1 t1 sMid STEP s2 MATCH with FORWARD | STUTTER
    · rcases FORWARD with ⟨i', s2', PLUS1, MATCH'⟩
      rcases simulation_star L1 L2 index order match_states S
        sMid t2 s1' (plus_star L1.step L1.globalenv sMid t2 s1' PLUS)
        i' s2' MATCH' with ⟨i'', s2'', STAR2, MATCH''⟩
      left
      refine ⟨i'', s2'', ?_, MATCH''⟩
      exact plus_star_trans L2.step L2.globalenv s2 t1 s2'
        t2 s2'' t PLUS1 STAR2 TRACE
    · rcases STUTTER with ⟨i', ORD, TRACE1, MATCH'⟩
      rcases IH i' s2 MATCH' with FORWARD | STUTTER
      · rcases FORWARD with ⟨i'', s2'', PLUS2, MATCH''⟩
        subst t1
        rw [E0_left] at TRACE
        subst t
        exact Or.inl ⟨i'', s2'', PLUS2, MATCH''⟩
      · rcases STUTTER with ⟨i'', ORDS, TRACE2, MATCH''⟩
        subst t1
        subst t2
        rw [E0_left] at TRACE
        exact Or.inr ⟨i'', Relation.TransGen.tail ORDS ORD,
          TRACE, MATCH''⟩
  have RESULT : P s1 t s1' :=
    plus_ind2 L1.step L1.globalenv P BASE IND s1 t s1' PLUS
  exact RESULT i s2 MATCH

@[rocq_alias simulation_forever_silent]
theorem simulation_forever_silent (i : index) (s1 : L1.state)
    (s2 : L2.state) (FOREVER : Forever_silent L1 s1)
    (MATCH : match_states i s1 s2) :
    Forever_silent L2 s2 := by
  let R : index → L2.state → Prop := fun i s2 =>
    ∃ s1, Forever_silent L1 s1 ∧ match_states i s1 s2
  have HR : R <2= forever_silent_N L2.step order L2.globalenv := by
    apply paco2_acc (_forever_silent_N L2.step order L2.globalenv) R Bot2
    intro rr INC CIH i s2 HS
    rcases HS with ⟨s1, FOREVER, MATCH⟩
    have HU := forever_silent_unfold L1.step L1.globalenv s1 FOREVER
    cases HU with
    | forever_silent_intro s1' STEP CONT =>
        rcases S.fsim_simulation s1 E0 s1' STEP i s2 MATCH with
          ⟨i', s2', STEPS, MATCH'⟩
        apply paco2_fold
        rcases STEPS with PLUS | ⟨STAR, ORD⟩
        · apply _forever_silent_N.forever_silent_N_plus
            s2 s2' i i' PLUS
          right
          apply CIH
          exact ⟨s1', CONT, MATCH'⟩
        · apply _forever_silent_N.forever_silent_N_star
            s2 s2' i i' STAR ORD
          right
          apply CIH
          exact ⟨s1', CONT, MATCH'⟩
  have TARGET_N : forever_silent_N L2.step order L2.globalenv i s2 :=
    HR i s2 ⟨s1, FOREVER, MATCH⟩
  exact forever_silent_N_forever L2.step order S.fsim_order_wf
    L2.globalenv i s2 TARGET_N

@[rocq_alias simulation_forever_reactive]
theorem simulation_forever_reactive (i : index) (s1 : L1.state)
    (s2 : L2.state) (T : traceinf)
    (FOREVER : Forever_reactive L1 s1 T)
    (MATCH : match_states i s1 s2) :
    Forever_reactive L2 s2 T := by
  let R : L2.state → traceinf → Prop := fun s2 T =>
    ∃ i s1, Forever_reactive L1 s1 T ∧ match_states i s1 s2
  have HR : R <2= forever_reactive L2.step L2.globalenv := by
    apply paco2_acc (_forever_reactive L2.step L2.globalenv) R Bot2
    intro rr INC CIH s2 T HS
    rcases HS with ⟨i, s1, FOREVER, MATCH⟩
    have HU := forever_reactive_unfold L1.step L1.globalenv s1 T FOREVER
    cases HU with
    | forever_reactive_intro s1' t T' INTACT STAR NONEMPTY CONT =>
        rcases simulation_star L1 L2 index order match_states S
          s1 t s1' STAR i s2 MATCH with
          ⟨i', s2', STAR', MATCH'⟩
        apply paco2_fold
        apply _forever_reactive.forever_reactive_intro
          s2 s2' t T' INTACT STAR' NONEMPTY
        right
        apply CIH
        exact ⟨i', s1', CONT, MATCH'⟩
  exact HR s2 T ⟨i, s1, FOREVER, MATCH⟩

end SIMULATION_SEQUENCES

@[rocq_alias compose_forward_simulations]
theorem compose_forward_simulations (L1 L2 L3 : semantics)
    (S12 : forward_simulation L1 L2)
    (S23 : forward_simulation L2 L3) :
    forward_simulation L1 L3 := by
  cases S12 with
  | Forward_simulation index order match_states props =>
    cases S23 with
    | Forward_simulation index' order' match_states' props' =>
      let ff_index := index' × index
      let ff_order : ff_index → ff_index → Prop :=
        Coqlib.lex_ord (Relation.TransGen order') order
      let ff_match_states : ff_index → L1.state → L3.state → Prop :=
        fun i s1 s3 => ∃ s2,
          match_states i.2 s1 s2 ∧ match_states' i.1 s2 s3
      apply forward_simulation.Forward_simulation
        ff_index ff_order ff_match_states
      refine {
        fsim_order_wf := ?_
        fsim_match_initial_states := ?_
        fsim_match_final_states := ?_
        fsim_simulation := ?_
        fsim_public_preserved := ?_
      }
      · exact Coqlib.wf_lex_ord (Relation.TransGen order') order
          props'.fsim_order_wf.transGen props.fsim_order_wf
      · intro s1 INIT1
        rcases props.fsim_match_initial_states s1 INIT1 with
          ⟨i, s2, INIT2, MATCH12⟩
        rcases props'.fsim_match_initial_states s2 INIT2 with
          ⟨i', s3, INIT3, MATCH23⟩
        exact ⟨(i', i), s3, INIT3, s2, MATCH12, MATCH23⟩
      · intro i s1 s3 r MATCH13 FINAL1
        rcases MATCH13 with ⟨s2, MATCH12, MATCH23⟩
        have FINAL2 : L2.final_state s2 r :=
          props.fsim_match_final_states i.2 s1 s2 r MATCH12 FINAL1
        exact props'.fsim_match_final_states i.1 s2 s3 r MATCH23 FINAL2
      · intro s1 t s1' STEP1 i s3 MATCH13
        rcases i with ⟨i2, i1⟩
        rcases MATCH13 with ⟨s2, MATCH12, MATCH23⟩
        rcases fsim_simulation' L1 L2 index order match_states props
          i1 s1 t s1' STEP1 s2 MATCH12 with FORWARD12 | STUTTER12
        · rcases FORWARD12 with ⟨i1', s2', PLUS2, MATCH12'⟩
          rcases simulation_plus L2 L3 index' order' match_states' props'
            s2 t s2' PLUS2 i2 s3 MATCH23 with FORWARD23 | STUTTER23
          · rcases FORWARD23 with ⟨i2', s3', PLUS3, MATCH23'⟩
            exact ⟨(i2', i1'), s3', Or.inl PLUS3,
              s2', MATCH12', MATCH23'⟩
          · rcases STUTTER23 with ⟨i2', ORD, TRACE, MATCH23'⟩
            subst t
            refine ⟨(i2', i1'), s3, Or.inr ⟨star_refl s3, ?_⟩,
              s2', MATCH12', MATCH23'⟩
            exact Coqlib.lex_ord.lex_ord_left i2' i1' i2 i1 ORD
        · rcases STUTTER12 with ⟨i1', ORD, TRACE, MATCH12'⟩
          subst t
          refine ⟨(i2, i1'), s3, Or.inr ⟨star_refl s3, ?_⟩,
            s2, MATCH12', MATCH23⟩
          exact Coqlib.lex_ord.lex_ord_right i2 i1' i1 ORD
      · intro id
        exact Eq.trans (props'.fsim_public_preserved id)
          (props.fsim_public_preserved id)

@[rocq_alias single_events]
def single_events (L : semantics) : Prop :=
  ∀ s t s', Step L s t s' → t.length ≤ 1

@[rocq_alias receptive]
structure receptive (L : semantics) : Prop where
  sr_receptive : ∀ s t1 s1 t2,
    Step L s t1 s1 → match_traces L.symbolenv t1 t2 →
    ∃ s2, Step L s t2 s2
  sr_traces : single_events L

@[rocq_alias determinate]
structure determinate (L : semantics) : Prop where
  sd_determ : ∀ s t1 s1 t2 s2,
    Step L s t1 s1 → Step L s t2 s2 →
    match_traces L.symbolenv t1 t2 ∧ (t1 = t2 → s1 = s2)
  sd_traces : single_events L
  sd_initial_determ : ∀ s1 s2,
    L.initial_state s1 → L.initial_state s2 → s1 = s2
  sd_final_nostep : ∀ s r, L.final_state s r → Nostep L s
  sd_final_determ : ∀ s r1 r2,
    L.final_state s r1 → L.final_state s r2 → r1 = r2

@[rocq_alias sd_determ_1]
theorem sd_determ_1 (L : semantics) (DET : determinate L)
    (s : L.state) (t1 : trace) (s1 : L.state)
    (t2 : trace) (s2 : L.state)
    (STEP1 : Step L s t1 s1) (STEP2 : Step L s t2 s2) :
    match_traces L.symbolenv t1 t2 := by
  exact (DET.sd_determ s t1 s1 t2 s2 STEP1 STEP2).1

@[rocq_alias sd_determ_2]
theorem sd_determ_2 (L : semantics) (DET : determinate L)
    (s : L.state) (t : trace) (s1 s2 : L.state)
    (STEP1 : Step L s t s1) (STEP2 : Step L s t s2) :
    s1 = s2 := by
  exact (DET.sd_determ s t s1 t s2 STEP1 STEP2).2 rfl

@[rocq_alias sd_determ_3]
theorem sd_determ_3 (L : semantics) (DET : determinate L)
    (s : L.state) (t : trace) (s1 s2 : L.state)
    (STEP1 : Step L s t s1) (STEP2 : Step L s E0 s2) :
    t = E0 ∧ s1 = s2 := by
  rcases DET.sd_determ s t s1 E0 s2 STEP1 STEP2 with
    ⟨MATCH, SAME⟩
  cases MATCH with
  | match_traces_E0 => exact ⟨rfl, SAME rfl⟩

@[rocq_alias star_determinacy]
theorem star_determinacy (L : semantics) (DET : determinate L)
    (s : L.state) (t : trace) (s' : L.state)
    (STAR1 : Star L s t s') (s'' : L.state)
    (STAR2 : Star L s t s'') :
    Star L s' E0 s'' ∨ Star L s'' E0 s' := by
  have MATCH_APPEND : ∀ t1 u1,
      match_traces L.symbolenv t1 u1 →
      ∀ t2 u2, t1 ** t2 = u1 ** u2 → t1 = u1 ∧ t2 = u2 := by
    intro t1 u1 MATCH t2 u2 APP
    cases MATCH with
    | match_traces_E0 =>
        refine ⟨rfl, ?_⟩
        simpa only [Eapp, E0, List.nil_append] using APP
    | match_traces_syscall id args res1 res2 VALID1 VALID2 TYPE =>
        unfold Eapp at APP
        change Event_syscall id args res1 :: t2 =
          Event_syscall id args res2 :: u2 at APP
        have PARTS := List.cons.inj APP
        exact ⟨congrArg (fun ev => [ev]) PARTS.1, PARTS.2⟩
    | match_traces_vload chunk id ofs res1 res2 VALID1 VALID2 TYPE =>
        unfold Eapp at APP
        change Event_vload chunk id ofs res1 :: t2 =
          Event_vload chunk id ofs res2 :: u2 at APP
        have PARTS := List.cons.inj APP
        exact ⟨congrArg (fun ev => [ev]) PARTS.1, PARTS.2⟩
    | match_traces_vstore chunk id ofs arg =>
        unfold Eapp at APP
        exact ⟨rfl, List.cons.inj APP |>.2⟩
    | match_traces_annot id args =>
        unfold Eapp at APP
        exact ⟨rfl, List.cons.inj APP |>.2⟩
  induction STAR1 generalizing s'' with
  | star_refl s =>
      exact Or.inl STAR2
  | star_step s t1 sMid t2 s' t STEP1 STAR1 TRACE1 IH =>
      cases STAR2 with
      | star_refl s =>
          exact Or.inr
            (star_step s t1 sMid t2 s' E0 STEP1 STAR1 TRACE1)
      | star_step s u1 uMid u2 s'' t STEP2 STAR2 TRACE2 =>
          have MATCH := sd_determ_1 L DET s t1 sMid u1 uMid STEP1 STEP2
          have APP : t1 ** t2 = u1 ** u2 := TRACE1.symm.trans TRACE2
          rcases MATCH_APPEND t1 u1 MATCH t2 u2 APP with
            ⟨TRACE_HEAD, TRACE_TAIL⟩
          subst u1
          subst u2
          have STATE : sMid = uMid :=
            sd_determ_2 L DET s t1 sMid uMid STEP1 STEP2
          subst uMid
          exact IH s'' STAR2

@[rocq_alias match_states_later]
inductive match_states_later (L1 L2 : semantics) (index : Type)
    (match_states : index → L1.state → L2.state → Prop) :
    index × Nat → L1.state → L2.state → Prop where
  | msl_now (i : index) (s1 : L1.state) (s2 : L2.state)
      (MATCH : match_states i s1 s2) :
      match_states_later L1 L2 index match_states (i, 0) s1 s2
  | msl_later (i : index) (n : Nat) (s1 s1' : L1.state)
      (s2 : L2.state) (STEP : Step L1 s1 E0 s1')
      (MATCH : match_states_later L1 L2 index match_states (i, n) s1' s2) :
      match_states_later L1 L2 index match_states (i, Nat.succ n) s1 s2

export match_states_later (msl_now msl_later)

@[rocq_alias star_match_states_later]
theorem star_match_states_later (L1 L2 : semantics) (index : Type)
    (match_states : index → L1.state → L2.state → Prop)
    (s1 s1' : L1.state) (STAR : Star L1 s1 E0 s1')
    (i : index) (s2 : L2.state) (MATCH : match_states i s1' s2) :
    ∃ n, match_states_later L1 L2 index match_states (i, n) s1 s2 := by
  let P : L1.state → L1.state → Prop := fun s1 s1' =>
    ∀ i s2, match_states i s1' s2 →
      ∃ n, match_states_later L1 L2 index match_states (i, n) s1 s2
  have BASE : ∀ s, P s s := by
    intro s i s2 MATCH
    exact ⟨0, match_states_later.msl_now i s s2 MATCH⟩
  have REC : ∀ s1 sMid s1',
      Step L1 s1 E0 sMid → P sMid s1' → P s1 s1' := by
    intro s1 sMid s1' STEP IH i s2 MATCH
    rcases IH i s2 MATCH with ⟨n, MATCH'⟩
    exact ⟨Nat.succ n,
      match_states_later.msl_later i n s1 sMid s2 STEP MATCH'⟩
  have RESULT : P s1 s1' :=
    star_E0_ind L1.step L1.globalenv P BASE REC s1 s1' STAR
  exact RESULT i s2 MATCH

@[rocq_alias forward_simulation_determ]
theorem forward_simulation_determ
    (L1 L2 : semantics) (L1det : determinate L1)
    (index : Type) (order : index → index → Prop)
    (wf_order : WellFounded order)
    (match_states : index → L1.state → L2.state → Prop)
    (match_initial_states : ∀ s1, L1.initial_state s1 →
      ∃ i s2, L2.initial_state s2 ∧ match_states i s1 s2)
    (match_final_states : ∀ i s1 s2 r,
      match_states i s1 s2 → L1.final_state s1 r →
      L2.final_state s2 r)
    (simulation : ∀ s1 t s1', Step L1 s1 t s1' →
      ∀ i s2, match_states i s1 s2 →
      ∃ s1'' i' s2',
        Star L1 s1' E0 s1'' ∧
        (Plus L2 s2 t s2' ∨
          (Star L2 s2 t s2' ∧ order i' i)) ∧
        match_states i' s1'' s2')
    (public_preserved : ∀ id,
      L2.symbolenv.public_symbol id = L1.symbolenv.public_symbol id) :
    forward_simulation L1 L2 := by
  let later_order : index × Nat → index × Nat → Prop :=
    Coqlib.lex_ord order (fun n1 n2 => n1 < n2)
  let later_match := match_states_later L1 L2 index match_states
  apply forward_simulation.Forward_simulation
    (index × Nat) later_order later_match
  refine {
    fsim_order_wf := ?_
    fsim_match_initial_states := ?_
    fsim_match_final_states := ?_
    fsim_simulation := ?_
    fsim_public_preserved := public_preserved
  }
  · exact Coqlib.wf_lex_ord order (fun n1 n2 : Nat => n1 < n2)
      wf_order Nat.lt_wfRel.wf
  · intro s1 INIT1
    rcases match_initial_states s1 INIT1 with ⟨i, s2, INIT2, MATCH⟩
    exact ⟨(i, 0), s2, INIT2,
      match_states_later.msl_now i s1 s2 MATCH⟩
  · intro j s1 s2 r MATCH FINAL
    cases MATCH with
    | msl_now i s1 s2 MATCH =>
        exact match_final_states i s1 s2 r MATCH FINAL
    | msl_later i n s1 s1' s2 STEP MATCH =>
        exact (L1det.sd_final_nostep s1 r FINAL E0 s1' STEP).elim
  · intro s1 t s1' STEP j s2 MATCH
    cases MATCH with
    | msl_now i s1 s2 MATCH =>
        rcases simulation s1 t s1' STEP i s2 MATCH with
          ⟨s1'', i', s2', STAR1, STEPS, MATCH'⟩
        rcases star_match_states_later L1 L2 index match_states
          s1' s1'' STAR1 i' s2' MATCH' with ⟨n, LATER⟩
        refine ⟨(i', n), s2', ?_, LATER⟩
        rcases STEPS with PLUS | ⟨STAR2, ORD⟩
        · exact Or.inl PLUS
        · exact Or.inr ⟨STAR2,
            Coqlib.lex_ord.lex_ord_left i' n i 0 ORD⟩
    | msl_later i n s1 sLater s2 STEP0 MATCH =>
        rcases sd_determ_3 L1 L1det s1 t s1' sLater STEP STEP0 with
          ⟨TRACE, STATE⟩
        subst t
        subst sLater
        refine ⟨(i, n), s2, Or.inr ⟨star_refl s2, ?_⟩, MATCH⟩
        exact Coqlib.lex_ord.lex_ord_right i n (Nat.succ n)
          (Nat.lt_succ_self n)

section FORWARD_SIMU_DETERM_DIAGRAMS

variable (L1 L2 : semantics)
variable (L1det : determinate L1)
variable (match_states : L1.state → L2.state → Prop)
variable (public_preserved : ∀ id,
  L2.symbolenv.public_symbol id = L1.symbolenv.public_symbol id)
variable (match_initial_states : ∀ s1, L1.initial_state s1 →
  ∃ s2, L2.initial_state s2 ∧ match_states s1 s2)
variable (match_final_states : ∀ s1 s2 r,
  match_states s1 s2 → L1.final_state s1 r → L2.final_state s2 r)

include L1det public_preserved match_initial_states match_final_states

@[rocq_alias forward_simulation_determ_star]
theorem forward_simulation_determ_star
    (measure : L1.state → Nat)
    (simulation : ∀ s1 t s1', Step L1 s1 t s1' →
      ∀ s2, match_states s1 s2 →
      ∃ s1'' s2',
        Star L1 s1' E0 s1'' ∧
        (Plus L2 s2 t s2' ∨
          (Star L2 s2 t s2' ∧ measure s1'' < measure s1)) ∧
        match_states s1'' s2') :
    forward_simulation L1 L2 := by
  apply forward_simulation_determ
    (L1 := L1) (L2 := L2) (L1det := L1det)
    (index := L1.state)
    (order := fun s1' s1 => measure s1' < measure s1)
    (wf_order := (_root_.measure measure).wf)
    (match_states := fun i s1 s2 => i = s1 ∧ match_states s1 s2)
  · intro s1 INIT1
    rcases match_initial_states s1 INIT1 with ⟨s2, INIT2, MATCH⟩
    exact ⟨s1, s2, INIT2, rfl, MATCH⟩
  · intro i s1 s2 r MATCH FINAL
    rcases MATCH with ⟨EQ, MATCH⟩
    subst i
    exact match_final_states s1 s2 r MATCH FINAL
  · intro s1 t s1' STEP i s2 MATCH
    rcases MATCH with ⟨EQ, MATCH⟩
    subst i
    rcases simulation s1 t s1' STEP s2 MATCH with
      ⟨s1'', s2', STAR, STEPS, MATCH'⟩
    exact ⟨s1'', s1'', s2', STAR, STEPS, rfl, MATCH'⟩
  · exact public_preserved

@[rocq_alias forward_simulation_determ_plus]
theorem forward_simulation_determ_plus
    (simulation : ∀ s1 t s1', Step L1 s1 t s1' →
      ∀ s2, match_states s1 s2 →
      ∃ s1'' s2', Star L1 s1' E0 s1'' ∧
        Plus L2 s2 t s2' ∧ match_states s1'' s2') :
    forward_simulation L1 L2 := by
  apply forward_simulation_determ_star
    (L1 := L1) (L2 := L2) (L1det := L1det)
    (match_states := match_states)
    (public_preserved := public_preserved)
    (match_initial_states := match_initial_states)
    (match_final_states := match_final_states)
    (measure := fun _ => 0)
  intro s1 t s1' STEP s2 MATCH
  rcases simulation s1 t s1' STEP s2 MATCH with
    ⟨s1'', s2', STAR, PLUS, MATCH'⟩
  exact ⟨s1'', s2', STAR, Or.inl PLUS, MATCH'⟩

@[rocq_alias forward_simulation_determ_one]
theorem forward_simulation_determ_one
    (simulation : ∀ s1 t s1', Step L1 s1 t s1' →
      ∀ s2, match_states s1 s2 →
      ∃ s1'' s2', Star L1 s1' E0 s1'' ∧
        Step L2 s2 t s2' ∧ match_states s1'' s2') :
    forward_simulation L1 L2 := by
  apply forward_simulation_determ_plus
    (L1 := L1) (L2 := L2) (L1det := L1det)
    (match_states := match_states)
    (public_preserved := public_preserved)
    (match_initial_states := match_initial_states)
    (match_final_states := match_final_states)
  intro s1 t s1' STEP s2 MATCH
  rcases simulation s1 t s1' STEP s2 MATCH with
    ⟨s1'', s2', STAR, STEP', MATCH'⟩
  exact ⟨s1'', s2', STAR,
    plus_one L2.step L2.globalenv s2 t s2' STEP', MATCH'⟩

end FORWARD_SIMU_DETERM_DIAGRAMS

@[rocq_alias safe]
def safe (L : semantics) (s : L.state) : Prop :=
  ∀ s', Star L s E0 s' →
    (∃ r, L.final_state s' r) ∨
    (∃ t s'', Step L s' t s'')

@[rocq_alias star_safe]
theorem star_safe (L : semantics) (s s' : L.state)
    (STAR : Star L s E0 s') (SAFE : safe L s) :
    safe L s' := by
  intro s'' STAR'
  apply SAFE s''
  exact star_trans L.step L.globalenv s E0 s' STAR E0 s'' E0 STAR'
    (E0_left E0).symm

@[rocq_alias bsim_properties]
structure bsim_properties (L1 L2 : semantics) (index : Type)
    (order : index → index → Prop)
    (match_states : index → L1.state → L2.state → Prop) : Prop where
  bsim_order_wf : WellFounded order
  bsim_initial_states_exist : ∀ s1, L1.initial_state s1 →
    ∃ s2, L2.initial_state s2
  bsim_match_initial_states : ∀ s1 s2,
    L1.initial_state s1 → L2.initial_state s2 →
    ∃ i s1', L1.initial_state s1' ∧ match_states i s1' s2
  bsim_match_final_states : ∀ i s1 s2 r,
    match_states i s1 s2 → safe L1 s1 → L2.final_state s2 r →
    ∃ s1', Star L1 s1 E0 s1' ∧ L1.final_state s1' r
  bsim_progress : ∀ i s1 s2,
    match_states i s1 s2 → safe L1 s1 →
    (∃ r, L2.final_state s2 r) ∨
      (∃ t s2', Step L2 s2 t s2')
  bsim_simulation : ∀ s2 t s2', Step L2 s2 t s2' →
    ∀ i s1, match_states i s1 s2 → safe L1 s1 →
    ∃ i' s1',
      (Plus L1 s1 t s1' ∨
        (Star L1 s1 t s1' ∧ order i' i)) ∧
      match_states i' s1' s2'
  bsim_public_preserved : ∀ id,
    L2.symbolenv.public_symbol id = L1.symbolenv.public_symbol id

@[rocq_alias backward_simulation]
inductive backward_simulation (L1 L2 : semantics) : Prop where
  | Backward_simulation (index : Type) (order : index → index → Prop)
      (match_states : index → L1.state → L2.state → Prop)
      (props : bsim_properties L1 L2 index order match_states) :
      backward_simulation L1 L2

export backward_simulation (Backward_simulation)

@[rocq_alias bsim_simulation']
theorem bsim_simulation' (L1 L2 : semantics) (index : Type)
    (order : index → index → Prop)
    (match_states : index → L1.state → L2.state → Prop)
    (S : bsim_properties L1 L2 index order match_states)
    (i : index) (s2 : L2.state) (t : trace) (s2' : L2.state)
    (STEP : Step L2 s2 t s2') (s1 : L1.state)
    (MATCH : match_states i s1 s2) (SAFE : safe L1 s1) :
    (∃ i' s1', Plus L1 s1 t s1' ∧ match_states i' s1' s2') ∨
      (∃ i', order i' i ∧ t = E0 ∧ match_states i' s1 s2') := by
  rcases S.bsim_simulation s2 t s2' STEP i s1 MATCH SAFE with
    ⟨i', s1', STEPS, MATCH'⟩
  rcases STEPS with PLUS | ⟨STAR, ORD⟩
  · exact Or.inl ⟨i', s1', PLUS, MATCH'⟩
  · cases STAR with
    | star_refl s => exact Or.inr ⟨i', ORD, rfl, MATCH'⟩
    | star_step s1 t1 sMid t2 s1' t STEP' STAR TRACE =>
        exact Or.inl ⟨i', s1',
          plus_left s1 t1 sMid t2 s1' t STEP' STAR TRACE, MATCH'⟩

section BACKWARD_SIMU_DIAGRAMS

variable (L1 L2 : semantics)
variable (public_preserved : ∀ id,
  L2.symbolenv.public_symbol id = L1.symbolenv.public_symbol id)
variable (match_states : L1.state → L2.state → Prop)
variable (initial_states_exist : ∀ s1, L1.initial_state s1 →
  ∃ s2, L2.initial_state s2)
variable (match_initial_states : ∀ s1 s2,
  L1.initial_state s1 → L2.initial_state s2 →
  ∃ s1', L1.initial_state s1' ∧ match_states s1' s2)
variable (match_final_states : ∀ s1 s2 r,
  match_states s1 s2 → L2.final_state s2 r → L1.final_state s1 r)
variable (progress : ∀ s1 s2,
  match_states s1 s2 → safe L1 s1 →
  (∃ r, L2.final_state s2 r) ∨ (∃ t s2', Step L2 s2 t s2'))

include public_preserved initial_states_exist match_initial_states
  match_final_states progress

@[rocq_alias Smallstep.backward_simulation_plus]
theorem backward_simulation_plus
    (simulation : ∀ s2 t s2', Step L2 s2 t s2' →
      ∀ s1, match_states s1 s2 → safe L1 s1 →
      ∃ s1', Plus L1 s1 t s1' ∧ match_states s1' s2') :
    backward_simulation L1 L2 := by
  let no_order : Unit → Unit → Prop := fun _ _ => False
  let indexed_match : Unit → L1.state → L2.state → Prop :=
    fun _ s1 s2 => match_states s1 s2
  apply backward_simulation.Backward_simulation Unit no_order indexed_match
  refine {
    bsim_order_wf := ?_
    bsim_initial_states_exist := initial_states_exist
    bsim_match_initial_states := ?_
    bsim_match_final_states := ?_
    bsim_progress := ?_
    bsim_simulation := ?_
    bsim_public_preserved := public_preserved
  }
  · refine ⟨?_⟩
    intro i
    apply Acc.intro
    intro i' ORD
    exact ORD.elim
  · intro s1 s2 INIT1 INIT2
    rcases match_initial_states s1 s2 INIT1 INIT2 with
      ⟨s1', INIT1', MATCH⟩
    exact ⟨(), s1', INIT1', MATCH⟩
  · intro i s1 s2 r MATCH SAFE FINAL
    exact ⟨s1, star_refl s1, match_final_states s1 s2 r MATCH FINAL⟩
  · intro i s1 s2 MATCH SAFE
    exact progress s1 s2 MATCH SAFE
  · intro s2 t s2' STEP i s1 MATCH SAFE
    rcases simulation s2 t s2' STEP s1 MATCH SAFE with
      ⟨s1', PLUS, MATCH'⟩
    exact ⟨(), s1', Or.inl PLUS, MATCH'⟩

end BACKWARD_SIMU_DIAGRAMS

section BACKWARD_SIMULATION_SEQUENCES

variable (L1 L2 : semantics) (index : Type)
variable (order : index → index → Prop)
variable (match_states : index → L1.state → L2.state → Prop)
variable (S : bsim_properties L1 L2 index order match_states)

include S

@[rocq_alias bsim_E0_star]
theorem bsim_E0_star (s2 s2' : L2.state)
    (STAR : Star L2 s2 E0 s2') (i : index) (s1 : L1.state)
    (MATCH : match_states i s1 s2) (SAFE : safe L1 s1) :
    ∃ i' s1', Star L1 s1 E0 s1' ∧ match_states i' s1' s2' := by
  let P : L2.state → L2.state → Prop := fun s2 s2' =>
    ∀ i s1, match_states i s1 s2 → safe L1 s1 →
      ∃ i' s1', Star L1 s1 E0 s1' ∧ match_states i' s1' s2'
  have BASE : ∀ s2, P s2 s2 := by
    intro s2 i s1 MATCH SAFE
    exact ⟨i, s1, star_refl s1, MATCH⟩
  have REC : ∀ s2 sMid s2',
      Step L2 s2 E0 sMid → P sMid s2' → P s2 s2' := by
    intro s2 sMid s2' STEP IH i s1 MATCH SAFE
    rcases S.bsim_simulation s2 E0 sMid STEP i s1 MATCH SAFE with
      ⟨i', s1', STEPS, MATCH'⟩
    have STAR1 : Star L1 s1 E0 s1' := by
      rcases STEPS with PLUS | ⟨STAR, _ORD⟩
      · exact plus_star L1.step L1.globalenv s1 E0 s1' PLUS
      · exact STAR
    rcases IH i' s1' MATCH' (star_safe L1 s1 s1' STAR1 SAFE) with
      ⟨i'', s1'', STAR2, MATCH''⟩
    refine ⟨i'', s1'', ?_, MATCH''⟩
    exact star_trans L1.step L1.globalenv s1 E0 s1' STAR1
      E0 s1'' E0 STAR2 (E0_left E0).symm
  have RESULT : P s2 s2' :=
    star_E0_ind L2.step L2.globalenv P BASE REC s2 s2' STAR
  exact RESULT i s1 MATCH SAFE

@[rocq_alias bsim_safe]
theorem bsim_safe (i : index) (s1 : L1.state) (s2 : L2.state)
    (MATCH : match_states i s1 s2) (SAFE : safe L1 s1) :
    safe L2 s2 := by
  intro s2' STAR
  rcases bsim_E0_star L1 L2 index order match_states S
    s2 s2' STAR i s1 MATCH SAFE with ⟨i', s1', STAR1, MATCH'⟩
  exact S.bsim_progress i' s1' s2' MATCH'
    (star_safe L1 s1 s1' STAR1 SAFE)

@[rocq_alias bsim_E0_plus]
theorem bsim_E0_plus (s2 : L2.state) (t : trace) (s2' : L2.state)
    (PLUS : Plus L2 s2 t s2') (TRACE : t = E0)
    (i : index) (s1 : L1.state) (MATCH : match_states i s1 s2)
    (SAFE : safe L1 s1) :
    (∃ i' s1', Plus L1 s1 E0 s1' ∧ match_states i' s1' s2') ∨
      (∃ i', Relation.TransGen order i' i ∧ match_states i' s1 s2') := by
  let P : L2.state → trace → L2.state → Prop := fun s2 t s2' =>
    t = E0 → ∀ i s1, match_states i s1 s2 → safe L1 s1 →
      (∃ i' s1', Plus L1 s1 E0 s1' ∧ match_states i' s1' s2') ∨
        (∃ i', Relation.TransGen order i' i ∧ match_states i' s1 s2')
  have BASE : ∀ s2 t s2', Step L2 s2 t s2' → P s2 t s2' := by
    intro s2 t s2' STEP TRACE i s1 MATCH SAFE
    subst t
    rcases bsim_simulation' L1 L2 index order match_states S
      i s2 E0 s2' STEP s1 MATCH SAFE with FORWARD | STUTTER
    · exact Or.inl FORWARD
    · rcases STUTTER with ⟨i', ORD, _TRACE, MATCH'⟩
      exact Or.inr ⟨i', Relation.TransGen.single ORD, MATCH'⟩
  have IND : ∀ s2 t1 sMid t2 s2' t,
      Step L2 s2 t1 sMid → Plus L2 sMid t2 s2' →
      P sMid t2 s2' → t = t1 ** t2 → P s2 t s2' := by
    intro s2 t1 sMid t2 s2' t STEP PLUS IH TRACE TRACE0
      i s1 MATCH SAFE
    have APP_EMPTY : t1 ** t2 = E0 := TRACE.symm.trans TRACE0
    rcases Eapp_E0_inv t1 t2 APP_EMPTY with ⟨TRACE1, TRACE2⟩
    subst t1
    subst t2
    rcases bsim_simulation' L1 L2 index order match_states S
      i s2 E0 sMid STEP s1 MATCH SAFE with FORWARD | STUTTER
    · rcases FORWARD with ⟨i', s1', PLUS1, MATCH'⟩
      have SAFE' : safe L1 s1' :=
        star_safe L1 s1 s1'
          (plus_star L1.step L1.globalenv s1 E0 s1' PLUS1) SAFE
      rcases bsim_E0_star L1 L2 index order match_states S
        sMid s2' (plus_star L2.step L2.globalenv sMid E0 s2' PLUS)
        i' s1' MATCH' SAFE' with ⟨i'', s1'', STAR2, MATCH''⟩
      left
      refine ⟨i'', s1'', ?_, MATCH''⟩
      exact plus_star_trans L1.step L1.globalenv s1 E0 s1'
        E0 s1'' E0 PLUS1 STAR2 (E0_left E0).symm
    · rcases STUTTER with ⟨i', ORD, _TRACE, MATCH'⟩
      rcases IH rfl i' s1 MATCH' SAFE with FORWARD | STUTTER
      · exact Or.inl FORWARD
      · rcases STUTTER with ⟨i'', ORDS, MATCH''⟩
        exact Or.inr ⟨i'', Relation.TransGen.tail ORDS ORD, MATCH''⟩
  have RESULT : P s2 t s2' :=
    plus_ind2 L2.step L2.globalenv P BASE IND s2 t s2' PLUS
  exact RESULT TRACE i s1 MATCH SAFE

omit S in
@[rocq_alias star_non_E0_split]
theorem star_non_E0_split (s2 : L2.state) (t : trace) (s2' : L2.state)
    (STAR : Star L2 s2 t s2') (LENGTH : t.length = 1) :
    ∃ s2x s2y, Star L2 s2 E0 s2x ∧ Step L2 s2x t s2y ∧
      Star L2 s2y E0 s2' := by
  induction STAR with
  | star_refl s =>
      unfold E0 at LENGTH
      simp only [List.length_nil] at LENGTH
      omega
  | star_step s2 t1 sMid t2 s2' t STEP STAR TRACE IH =>
      have LENGTH_APP : (t1 ** t2).length ≤ 1 := by
        rw [← TRACE, LENGTH]
      have EITHER : t1 = E0 ∨ t2 = E0 := by
        cases t1 with
        | nil => exact Or.inl rfl
        | cons ev1 tail1 =>
            cases t2 with
            | nil => exact Or.inr rfl
            | cons ev2 tail2 =>
                unfold Eapp at LENGTH_APP
                simp only [List.length_append, List.length_cons] at LENGTH_APP
                omega
      rcases EITHER with TRACE1 | TRACE2
      · subst t1
        rw [E0_left] at TRACE
        subst t
        rcases IH LENGTH with ⟨s2x, s2y, STAR1, STEP2, STAR2⟩
        refine ⟨s2x, s2y, ?_, STEP2, STAR2⟩
        exact star_left L2.step L2.globalenv s2 E0 sMid E0 s2x E0
          STEP STAR1 (E0_left E0).symm
      · subst t2
        rw [E0_right] at TRACE
        subst t
        exact ⟨s2, sMid, star_refl s2, STEP, STAR⟩

end BACKWARD_SIMULATION_SEQUENCES

@[rocq_alias bb_order]
def bb_order {index index' : Type}
    (order : index → index → Prop)
    (order' : index' → index' → Prop) :
    index × index' → index × index' → Prop :=
  Coqlib.lex_ord (Relation.TransGen order) order'

@[rocq_alias bb_match_states]
inductive bb_match_states (L1 L2 L3 : semantics)
    {index index' : Type}
    (match_states : index → L1.state → L2.state → Prop)
    (match_states' : index' → L2.state → L3.state → Prop) :
    index × index' → L1.state → L3.state → Prop where
  | bb_match_later (i1 : index) (i2 : index')
      (s1 : L1.state) (s3 : L3.state) (s2x s2y : L2.state)
      (MATCH12 : match_states i1 s1 s2x)
      (STAR : Star L2 s2x E0 s2y)
      (MATCH23 : match_states' i2 s2y s3) :
      bb_match_states L1 L2 L3 match_states match_states'
        (i1, i2) s1 s3

export bb_match_states (bb_match_later)

@[rocq_alias bb_match_at]
theorem bb_match_at (L1 L2 L3 : semantics)
    {index index' : Type}
    (match_states : index → L1.state → L2.state → Prop)
    (match_states' : index' → L2.state → L3.state → Prop)
    (i1 : index) (i2 : index') (s1 : L1.state) (s3 : L3.state)
    (s2 : L2.state) (MATCH12 : match_states i1 s1 s2)
    (MATCH23 : match_states' i2 s2 s3) :
    bb_match_states L1 L2 L3 match_states match_states'
      (i1, i2) s1 s3 := by
  exact bb_match_states.bb_match_later i1 i2 s1 s3 s2 s2
    MATCH12 (star_refl s2) MATCH23

@[rocq_alias bb_simulation_base]
theorem bb_simulation_base
    (L1 L2 L3 : semantics) (L3_single_events : single_events L3)
    (index : Type) (order : index → index → Prop)
    (match_states : index → L1.state → L2.state → Prop)
    (S12 : bsim_properties L1 L2 index order match_states)
    (index' : Type) (order' : index' → index' → Prop)
    (match_states' : index' → L2.state → L3.state → Prop)
    (S23 : bsim_properties L2 L3 index' order' match_states')
    (s3 : L3.state) (t : trace) (s3' : L3.state)
    (STEP3 : Step L3 s3 t s3')
    (i1 : index) (s1 : L1.state) (i2 : index') (s2 : L2.state)
    (MATCH12 : match_states i1 s1 s2)
    (MATCH23 : match_states' i2 s2 s3) (SAFE : safe L1 s1) :
    ∃ i' s1',
      (Plus L1 s1 t s1' ∨
        (Star L1 s1 t s1' ∧ bb_order order order' i' (i1, i2))) ∧
      bb_match_states L1 L2 L3 match_states match_states' i' s1' s3' := by
  have SAFE2 : safe L2 s2 :=
    bsim_safe L1 L2 index order match_states S12 i1 s1 s2 MATCH12 SAFE
  rcases bsim_simulation' L2 L3 index' order' match_states' S23
    i2 s3 t s3' STEP3 s2 MATCH23 SAFE2 with FORWARD23 | STUTTER23
  · rcases FORWARD23 with ⟨i2', s2', PLUS2, MATCH23'⟩
    have TRACE_CASE : t = E0 ∨ t.length = 1 := by
      have LENGTH := L3_single_events s3 t s3' STEP3
      cases t with
      | nil => exact Or.inl rfl
      | cons ev tail =>
          right
          cases tail with
          | nil => rfl
          | cons ev' tail =>
              simp only [List.length_cons] at LENGTH
              omega
    rcases TRACE_CASE with TRACE | LENGTH
    · subst t
      rcases bsim_E0_plus L1 L2 index order match_states S12
        s2 E0 s2' PLUS2 rfl i1 s1 MATCH12 SAFE with FORWARD12 | STUTTER12
      · rcases FORWARD12 with ⟨i1', s1', PLUS1, MATCH12'⟩
        exact ⟨(i1', i2'), s1', Or.inl PLUS1,
          bb_match_at L1 L2 L3 match_states match_states'
            i1' i2' s1' s3' s2' MATCH12' MATCH23'⟩
      · rcases STUTTER12 with ⟨i1', ORD1, MATCH12'⟩
        refine ⟨(i1', i2'), s1,
          Or.inr ⟨star_refl s1, ?_⟩, ?_⟩
        · exact Coqlib.lex_ord.lex_ord_left i1' i2' i1 i2 ORD1
        · exact bb_match_at L1 L2 L3 match_states match_states'
            i1' i2' s1 s3' s2' MATCH12' MATCH23'
    · rcases star_non_E0_split L2 s2 t s2'
        (plus_star L2.step L2.globalenv s2 t s2' PLUS2)
        LENGTH with ⟨s2x, s2y, STARX, STEP2, STARY⟩
      rcases bsim_E0_star L1 L2 index order match_states S12
        s2 s2x STARX i1 s1 MATCH12 SAFE with
        ⟨i1', s1x, STAR1, MATCH12X⟩
      have SAFE1X : safe L1 s1x := star_safe L1 s1 s1x STAR1 SAFE
      rcases bsim_simulation' L1 L2 index order match_states S12
        i1' s2x t s2y STEP2 s1x MATCH12X SAFE1X with
        FORWARD12 | STUTTER12
      · rcases FORWARD12 with ⟨i1'', s1y, PLUS1, MATCH12Y⟩
        refine ⟨(i1'', i2'), s1y, Or.inl ?_, ?_⟩
        · exact star_plus_trans L1.step L1.globalenv s1 E0 s1x
            t s1y t STAR1 PLUS1 (E0_left t).symm
        · exact bb_match_states.bb_match_later i1'' i2'
            s1y s3' s2y s2' MATCH12Y STARY MATCH23'
      · rcases STUTTER12 with ⟨i1'', ORD1, TRACE, MATCH12Y⟩
        subst t
        unfold E0 at LENGTH
        simp only [List.length_nil] at LENGTH
        omega
  · rcases STUTTER23 with ⟨i2', ORD2, TRACE, MATCH23'⟩
    subst t
    refine ⟨(i1, i2'), s1, Or.inr ⟨star_refl s1, ?_⟩, ?_⟩
    · exact Coqlib.lex_ord.lex_ord_right i1 i2' i2 ORD2
    · exact bb_match_at L1 L2 L3 match_states match_states'
        i1 i2' s1 s3' s2 MATCH12 MATCH23'

@[rocq_alias bb_simulation]
theorem bb_simulation
    (L1 L2 L3 : semantics) (L3_single_events : single_events L3)
    (index : Type) (order : index → index → Prop)
    (match_states : index → L1.state → L2.state → Prop)
    (S12 : bsim_properties L1 L2 index order match_states)
    (index' : Type) (order' : index' → index' → Prop)
    (match_states' : index' → L2.state → L3.state → Prop)
    (S23 : bsim_properties L2 L3 index' order' match_states')
    (s3 : L3.state) (t : trace) (s3' : L3.state)
    (STEP3 : Step L3 s3 t s3') (i : index × index')
    (s1 : L1.state)
    (MATCH : bb_match_states L1 L2 L3 match_states match_states' i s1 s3)
    (SAFE : safe L1 s1) :
    ∃ i' s1',
      (Plus L1 s1 t s1' ∨
        (Star L1 s1 t s1' ∧ bb_order order order' i' i)) ∧
      bb_match_states L1 L2 L3 match_states match_states' i' s1' s3' := by
  cases MATCH with
  | bb_match_later i1 i2 _ _ s2x s2y MATCH12 STAR2 MATCH23 =>
      rcases star_inv L2.step L2.globalenv s2x E0 s2y STAR2 with
        ⟨STATE, _TRACE⟩ | PLUS2
      · subst s2y
        exact bb_simulation_base L1 L2 L3 L3_single_events
          index order match_states S12 index' order' match_states' S23
          s3 t s3' STEP3 i1 s1 i2 s2x MATCH12 MATCH23 SAFE
      · rcases bsim_E0_plus L1 L2 index order match_states S12
          s2x E0 s2y PLUS2 rfl i1 s1 MATCH12 SAFE with
          FORWARD12 | STUTTER12
        · rcases FORWARD12 with ⟨i1', s1', PLUS1, MATCH12'⟩
          have SAFE' : safe L1 s1' :=
            star_safe L1 s1 s1'
              (plus_star L1.step L1.globalenv s1 E0 s1' PLUS1) SAFE
          rcases bb_simulation_base L1 L2 L3 L3_single_events
            index order match_states S12 index' order' match_states' S23
            s3 t s3' STEP3 i1' s1' i2 s2y MATCH12' MATCH23 SAFE' with
            ⟨i'', s1'', STEPS, MATCH'⟩
          refine ⟨i'', s1'', Or.inl ?_, MATCH'⟩
          have STAR_AFTER : Star L1 s1' t s1'' := by
            rcases STEPS with PLUS | ⟨STAR, _ORD⟩
            · exact plus_star L1.step L1.globalenv s1' t s1'' PLUS
            · exact STAR
          exact plus_star_trans L1.step L1.globalenv s1 E0 s1'
            t s1'' t PLUS1 STAR_AFTER (E0_left t).symm
        · rcases STUTTER12 with ⟨i1', ORD1, MATCH12'⟩
          rcases bb_simulation_base L1 L2 L3 L3_single_events
            index order match_states S12 index' order' match_states' S23
            s3 t s3' STEP3 i1' s1 i2 s2y MATCH12' MATCH23 SAFE with
            ⟨i'', s1'', STEPS, MATCH'⟩
          refine ⟨i'', s1'', ?_, MATCH'⟩
          rcases STEPS with PLUS | ⟨STAR, ORD2⟩
          · exact Or.inl PLUS
          · right
            refine ⟨STAR, ?_⟩
            cases ORD2 with
            | lex_ord_left j1 j2 _ _ ORD2 =>
                exact Coqlib.lex_ord.lex_ord_left j1 j2 i1 i2
                  (Relation.TransGen.trans ORD2 ORD1)
            | lex_ord_right _ j2 _ ORD2 =>
                exact Coqlib.lex_ord.lex_ord_left i1' j2 i1 i2 ORD1

@[rocq_alias compose_backward_simulation]
theorem compose_backward_simulation (L1 L2 L3 : semantics)
    (L3_single_events : single_events L3)
    (S12 : backward_simulation L1 L2)
    (S23 : backward_simulation L2 L3) :
    backward_simulation L1 L3 := by
  cases S12 with
  | Backward_simulation index order match_states props =>
    cases S23 with
    | Backward_simulation index' order' match_states' props' =>
      apply backward_simulation.Backward_simulation
        (index × index') (bb_order order order')
        (bb_match_states L1 L2 L3 match_states match_states')
      refine {
        bsim_order_wf := ?_
        bsim_initial_states_exist := ?_
        bsim_match_initial_states := ?_
        bsim_match_final_states := ?_
        bsim_progress := ?_
        bsim_simulation := ?_
        bsim_public_preserved := ?_
      }
      · exact Coqlib.wf_lex_ord (Relation.TransGen order) order'
          props.bsim_order_wf.transGen props'.bsim_order_wf
      · intro s1 INIT1
        rcases props.bsim_initial_states_exist s1 INIT1 with ⟨s2, INIT2⟩
        exact props'.bsim_initial_states_exist s2 INIT2
      · intro s1 s3 INIT1 INIT3
        rcases props.bsim_initial_states_exist s1 INIT1 with ⟨s2, INIT2⟩
        rcases props'.bsim_match_initial_states s2 s3 INIT2 INIT3 with
          ⟨i2, s2', INIT2', MATCH23⟩
        rcases props.bsim_match_initial_states s1 s2' INIT1 INIT2' with
          ⟨i1, s1', INIT1', MATCH12⟩
        exact ⟨(i1, i2), s1', INIT1',
          bb_match_at L1 L2 L3 match_states match_states'
            i1 i2 s1' s3 s2' MATCH12 MATCH23⟩
      · intro i s1 s3 r MATCH SAFE FINAL3
        cases MATCH with
        | bb_match_later i1 i2 _ _ s2x s2y MATCH12 STAR2 MATCH23 =>
            have SAFE2X : safe L2 s2x :=
              bsim_safe L1 L2 index order match_states props
                i1 s1 s2x MATCH12 SAFE
            have SAFE2Y : safe L2 s2y :=
              star_safe L2 s2x s2y STAR2 SAFE2X
            rcases props'.bsim_match_final_states
              i2 s2y s3 r MATCH23 SAFE2Y FINAL3 with
              ⟨s2', STAR2', FINAL2⟩
            have STAR2ALL : Star L2 s2x E0 s2' :=
              star_trans L2.step L2.globalenv s2x E0 s2y STAR2
                E0 s2' E0 STAR2' (E0_left E0).symm
            rcases bsim_E0_star L1 L2 index order match_states props
              s2x s2' STAR2ALL i1 s1 MATCH12 SAFE with
              ⟨i1', s1', STAR1, MATCH12'⟩
            have SAFE1' : safe L1 s1' := star_safe L1 s1 s1' STAR1 SAFE
            rcases props.bsim_match_final_states
              i1' s1' s2' r MATCH12' SAFE1' FINAL2 with
              ⟨s1'', STAR1', FINAL1⟩
            refine ⟨s1'', ?_, FINAL1⟩
            exact star_trans L1.step L1.globalenv s1 E0 s1' STAR1
              E0 s1'' E0 STAR1' (E0_left E0).symm
      · intro i s1 s3 MATCH SAFE
        cases MATCH with
        | bb_match_later i1 i2 _ _ s2x s2y MATCH12 STAR2 MATCH23 =>
            have SAFE2X : safe L2 s2x :=
              bsim_safe L1 L2 index order match_states props
                i1 s1 s2x MATCH12 SAFE
            exact props'.bsim_progress i2 s2y s3 MATCH23
              (star_safe L2 s2x s2y STAR2 SAFE2X)
      · intro s3 t s3' STEP3 i s1 MATCH SAFE
        exact bb_simulation L1 L2 L3 L3_single_events
          index order match_states props index' order' match_states' props'
          s3 t s3' STEP3 i s1 MATCH SAFE
      · intro id
        exact Eq.trans (props'.bsim_public_preserved id)
          (props.bsim_public_preserved id)

@[rocq_alias silent_or_not_silent]
theorem silent_or_not_silent (t : trace) : t = E0 ∨ t ≠ E0 := by
  cases t with
  | nil => exact Or.inl rfl
  | cons ev t => exact Or.inr (List.cons_ne_nil ev t)

@[rocq_alias not_silent_length]
theorem not_silent_length (t1 t2 : trace)
    (LENGTH : (t1 ** t2).length ≤ 1) :
    t1 = E0 ∨ t2 = E0 := by
  cases t1 with
  | nil => exact Or.inl rfl
  | cons ev1 t1 =>
      cases t2 with
      | nil => exact Or.inr rfl
      | cons ev2 t2 =>
          unfold Eapp at LENGTH
          simp only [List.length_append, List.length_cons] at LENGTH
          omega

@[rocq_alias f2b_transitions]
inductive f2b_transitions (L1 L2 : semantics) {index : Type}
    (match_states : index → L1.state → L2.state → Prop) :
    L1.state → L2.state → Prop where
  | f2b_trans_final (s1 : L1.state) (s2 : L2.state)
      (s1' : L1.state) (r : int)
      (STAR : Star L1 s1 E0 s1') (FINAL1 : L1.final_state s1' r)
      (FINAL2 : L2.final_state s2 r) :
      f2b_transitions L1 L2 match_states s1 s2
  | f2b_trans_step (s1 : L1.state) (s2 : L2.state)
      (s1' : L1.state) (t : trace) (s1'' : L1.state)
      (s2' : L2.state) (i' i'' : index)
      (STAR : Star L1 s1 E0 s1') (STEP : Step L1 s1' t s1'')
      (PLUS : Plus L2 s2 t s2')
      (MATCH1 : match_states i' s1' s2)
      (MATCH2 : match_states i'' s1'' s2') :
      f2b_transitions L1 L2 match_states s1 s2

export f2b_transitions (f2b_trans_final f2b_trans_step)

@[rocq_alias f2b_progress]
theorem f2b_progress (L1 L2 : semantics) (index : Type)
    (order : index → index → Prop)
    (match_states : index → L1.state → L2.state → Prop)
    (FS : fsim_properties L1 L2 index order match_states)
    (i : index) (s1 : L1.state) (s2 : L2.state)
    (MATCH : match_states i s1 s2) (SAFE : safe L1 s1) :
    f2b_transitions L1 L2 match_states s1 s2 := by
  induction i using FS.fsim_order_wf.induction generalizing s1 s2 with
  | h i REC =>
      rcases SAFE s1 (star_refl s1) with FINAL | NEXT
      · rcases FINAL with ⟨r, FINAL1⟩
        exact f2b_transitions.f2b_trans_final s1 s2 s1 r
          (star_refl s1) FINAL1
          (FS.fsim_match_final_states i s1 s2 r MATCH FINAL1)
      · rcases NEXT with ⟨t, s1', STEP1⟩
        rcases FS.fsim_simulation s1 t s1' STEP1 i s2 MATCH with
          ⟨i', s2', STEPS, MATCH'⟩
        rcases STEPS with PLUS2 | ⟨STAR2, ORD⟩
        · exact f2b_transitions.f2b_trans_step
            s1 s2 s1 t s1' s2' i i'
            (star_refl s1) STEP1 PLUS2 MATCH MATCH'
        · rcases star_inv L2.step L2.globalenv s2 t s2' STAR2 with
            ⟨STATE, TRACE⟩ | PLUS2
          · subst s2'
            subst t
            have SAFE' : safe L1 s1' :=
              star_safe L1 s1 s1'
                (star_one L1.step L1.globalenv s1 E0 s1' STEP1) SAFE
            have TRANS := REC i' ORD s1' s2 MATCH' SAFE'
            cases TRANS with
            | f2b_trans_final s1'' r STAR FINAL1 FINAL2 =>
                exact f2b_transitions.f2b_trans_final s1 s2 s1'' r
                  (star_left L1.step L1.globalenv s1 E0 s1'
                    E0 s1'' E0 STEP1 STAR (E0_left E0).symm)
                  FINAL1 FINAL2
            | f2b_trans_step s1a t s1b s2'
                j1 j2 STAR STEP PLUS MATCH1 MATCH2 =>
                exact f2b_transitions.f2b_trans_step
                  s1 s2 s1a t s1b s2' j1 j2
                  (star_left L1.step L1.globalenv s1 E0 s1'
                    E0 s1a E0 STEP1 STAR (E0_left E0).symm)
                  STEP PLUS MATCH1 MATCH2
          · exact f2b_transitions.f2b_trans_step
              s1 s2 s1 t s1' s2' i i'
              (star_refl s1) STEP1 PLUS2 MATCH MATCH'

@[rocq_alias fsim_simulation_not_E0]
theorem fsim_simulation_not_E0
    (L1 L2 : semantics) (index : Type)
    (order : index → index → Prop)
    (match_states : index → L1.state → L2.state → Prop)
    (FS : fsim_properties L1 L2 index order match_states)
    (s1 : L1.state) (t : trace) (s1' : L1.state)
    (STEP : Step L1 s1 t s1') (NONEMPTY : t ≠ E0)
    (i : index) (s2 : L2.state) (MATCH : match_states i s1 s2) :
    ∃ i' s2', Plus L2 s2 t s2' ∧ match_states i' s1' s2' := by
  rcases FS.fsim_simulation s1 t s1' STEP i s2 MATCH with
    ⟨i', s2', STEPS, MATCH'⟩
  refine ⟨i', s2', ?_, MATCH'⟩
  rcases STEPS with PLUS | ⟨STAR, _ORD⟩
  · exact PLUS
  · rcases star_inv L2.step L2.globalenv s2 t s2' STAR with
      ⟨_STATE, TRACE⟩ | PLUS
    · exact (NONEMPTY TRACE).elim
    · exact PLUS

@[rocq_alias f2b_determinacy_inv]
theorem f2b_determinacy_inv
    (L1 L2 : semantics) (index : Type)
    (order : index → index → Prop)
    (match_states : index → L1.state → L2.state → Prop)
    (FS : fsim_properties L1 L2 index order match_states)
    (L2_determinate : determinate L2)
    (s2 : L2.state) (t' : trace) (s2' : L2.state)
    (t'' : trace) (s2'' : L2.state)
    (STEP1 : Step L2 s2 t' s2') (STEP2 : Step L2 s2 t'' s2'') :
    (t' = E0 ∧ t'' = E0 ∧ s2' = s2'') ∨
      (t' ≠ E0 ∧ t'' ≠ E0 ∧ match_traces L1.symbolenv t' t'') := by
  have MATCH := sd_determ_1 L2 L2_determinate
    s2 t' s2' t'' s2'' STEP1 STEP2
  rcases silent_or_not_silent t' with TRACE1 | NONEMPTY1
  · subst t'
    cases MATCH with
    | match_traces_E0 =>
        left
        exact ⟨rfl, rfl,
          sd_determ_2 L2 L2_determinate s2 E0 s2' s2'' STEP1 STEP2⟩
  · rcases silent_or_not_silent t'' with TRACE2 | NONEMPTY2
    · subst t''
      cases MATCH with
      | match_traces_E0 => exact (NONEMPTY1 rfl).elim
    · right
      refine ⟨NONEMPTY1, NONEMPTY2, ?_⟩
      exact match_traces_preserved L2.symbolenv L1.symbolenv
        (fun id => (FS.fsim_public_preserved id).symm) t' t'' MATCH

@[rocq_alias f2b_determinacy_star]
theorem f2b_determinacy_star
    (L1 L2 : semantics) (index : Type)
    (order : index → index → Prop)
    (match_states : index → L1.state → L2.state → Prop)
    (FS : fsim_properties L1 L2 index order match_states)
    (L2_determinate : determinate L2)
    (s s1 : L2.state) (SILENT : Star L2 s E0 s1)
    (t : trace) (s2 s3 : L2.state)
    (STEP : Step L2 s1 t s2) (NONEMPTY : t ≠ E0)
    (STAR : Star L2 s t s3) :
    Star L2 s1 t s3 := by
  let P : L2.state → L2.state → Prop := fun s s1 =>
    ∀ t s2 s3, Step L2 s1 t s2 → t ≠ E0 →
      Star L2 s t s3 → Star L2 s1 t s3
  have BASE : ∀ s, P s s := by
    intro s t s2 s3 STEP NONEMPTY STAR
    exact STAR
  have REC : ∀ s sMid s1,
      Step L2 s E0 sMid → P sMid s1 → P s s1 := by
    intro s sMid s1 STEP0 IH t s2 s3 STEP NONEMPTY STAR
    cases STAR with
    | star_refl s => exact (NONEMPTY rfl).elim
    | star_step s t1 sNext t2 s3 t STEP1 STAR TRACE =>
        rcases f2b_determinacy_inv L1 L2 index order match_states FS
          L2_determinate s E0 sMid t1 sNext STEP0 STEP1 with
          SILENT | NONSILENT
        · rcases SILENT with ⟨_TRACE0, TRACE1, STATE⟩
          subst t1
          subst sNext
          rw [E0_left] at TRACE
          subst t
          exact IH t2 s2 s3 STEP NONEMPTY STAR
        · exact (NONSILENT.1 rfl).elim
  have RESULT : P s s1 :=
    star_E0_ind L2.step L2.globalenv P BASE REC s s1 SILENT
  exact RESULT t s2 s3 STEP NONEMPTY STAR

@[rocq_alias f2b_index]
inductive f2b_index : Type where
  | F2BI_before (n : Nat)
  | F2BI_after (n : Nat)

export f2b_index (F2BI_before F2BI_after)

@[rocq_alias f2b_order]
inductive f2b_order : f2b_index → f2b_index → Prop where
  | f2b_order_before (n n' : Nat) (LT : n' < n) :
      f2b_order (F2BI_before n') (F2BI_before n)
  | f2b_order_after (n n' : Nat) (LT : n' < n) :
      f2b_order (F2BI_after n') (F2BI_after n)
  | f2b_order_switch (n n' : Nat) :
      f2b_order (F2BI_before n') (F2BI_after n)

export f2b_order
  (f2b_order_before f2b_order_after f2b_order_switch)

@[rocq_alias wf_f2b_order]
theorem wf_f2b_order : WellFounded f2b_order := by
  have ACC_BEFORE : ∀ n, Acc f2b_order (F2BI_before n) := by
    intro n
    induction n using Nat.lt_wfRel.wf.induction with
    | h n IH =>
        apply Acc.intro
        intro i ORD
        cases ORD with
        | f2b_order_before _ n' LT => exact IH n' LT
  have ACC_AFTER : ∀ n, Acc f2b_order (F2BI_after n) := by
    intro n
    induction n using Nat.lt_wfRel.wf.induction with
    | h n IH =>
        apply Acc.intro
        intro i ORD
        cases ORD with
        | f2b_order_after _ n' LT => exact IH n' LT
        | f2b_order_switch _ n' => exact ACC_BEFORE n'
  refine ⟨?_⟩
  intro i
  cases i with
  | F2BI_before n => exact ACC_BEFORE n
  | F2BI_after n => exact ACC_AFTER n

@[rocq_alias f2b_match_states]
inductive f2b_match_states (L1 L2 : semantics) {index : Type}
    (match_states : index → L1.state → L2.state → Prop) :
    f2b_index → L1.state → L2.state → Prop where
  | f2b_match_at (i : index) (s1 : L1.state) (s2 : L2.state)
      (MATCH : match_states i s1 s2) :
      f2b_match_states L1 L2 match_states (F2BI_after 0) s1 s2
  | f2b_match_before (s1 : L1.state) (t : trace) (s1' : L1.state)
      (s2b s2 : L2.state) (n : Nat) (s2a : L2.state) (i : index)
      (STEP : Step L1 s1 t s1') (NONEMPTY : t ≠ E0)
      (STAR : Star L2 s2b E0 s2)
      (STARN : starN L2.step L2.globalenv n s2 t s2a)
      (MATCH : match_states i s1 s2b) :
      f2b_match_states L1 L2 match_states (F2BI_before n) s1 s2
  | f2b_match_after (n : Nat) (s2 s2a : L2.state)
      (s1 : L1.state) (i : index)
      (STARN : starN L2.step L2.globalenv (Nat.succ n) s2 E0 s2a)
      (MATCH : match_states i s1 s2a) :
      f2b_match_states L1 L2 match_states
        (F2BI_after (Nat.succ n)) s1 s2

export f2b_match_states
  (f2b_match_at f2b_match_before f2b_match_after)

@[rocq_alias f2b_match_after']
theorem f2b_match_after' (L1 L2 : semantics) {index : Type}
    (match_states : index → L1.state → L2.state → Prop)
    (n : Nat) (s2 s2a : L2.state) (s1 : L1.state) (i : index)
    (STARN : starN L2.step L2.globalenv n s2 E0 s2a)
    (MATCH : match_states i s1 s2a) :
    f2b_match_states L1 L2 match_states (F2BI_after n) s1 s2 := by
  cases n with
  | zero =>
      cases STARN with
      | starN_refl s2 =>
          exact f2b_match_states.f2b_match_at i s1 s2 MATCH
  | succ n =>
      exact f2b_match_states.f2b_match_after n s2 s2a s1 i STARN MATCH

@[rocq_alias f2b_simulation_step]
theorem f2b_simulation_step
    (L1 L2 : semantics) (index : Type)
    (order : index → index → Prop)
    (match_states : index → L1.state → L2.state → Prop)
    (FS : fsim_properties L1 L2 index order match_states)
    (L1_receptive : receptive L1) (L2_determinate : determinate L2)
    (s2 : L2.state) (t : trace) (s2' : L2.state)
    (STEP2 : Step L2 s2 t s2') (i : f2b_index) (s1 : L1.state)
    (MATCH : f2b_match_states L1 L2 match_states i s1 s2)
    (SAFE : safe L1 s1) :
    ∃ i' s1',
      (Plus L1 s1 t s1' ∨
        (Star L1 s1 t s1' ∧ f2b_order i' i)) ∧
      f2b_match_states L1 L2 match_states i' s1' s2' := by
  cases MATCH
  case f2b_match_at =>
    rename_i i MATCH
    have TRANS := f2b_progress L1 L2 index order match_states FS
      i s1 s2 MATCH SAFE
    cases TRANS
    case f2b_trans_final =>
      rename_i s1' r STAR FINAL1 FINAL2
      exact (L2_determinate.sd_final_nostep s2 r FINAL2 t s2' STEP2).elim
    case f2b_trans_step =>
      rename_i s1pre tp s1post s2a ipre ipost
        STAR1 STEP1 PLUS2 MATCHPRE MATCHPOST
      cases PLUS2
      rename_i thead s2mid ttail STEPHEAD TRACEAPP STARTAIL
      rcases f2b_determinacy_inv L1 L2 index order match_states FS
        L2_determinate s2 thead s2mid t s2' STEPHEAD STEP2 with
        SILENT | NONSILENT
      · rcases SILENT with ⟨HEAD_EMPTY, TRACE_EMPTY, STATE⟩
        subst thead
        subst t
        subst s2mid
        rw [E0_left] at TRACEAPP
        subst ttail
        rcases silent_or_not_silent tp with TP_EMPTY | TP_NONEMPTY
        · subst tp
          rcases star_starN L2.step L2.globalenv s2' E0 s2a STARTAIL with
            ⟨n, STARN⟩
          refine ⟨F2BI_after n, s1post, Or.inl ?_, ?_⟩
          · exact plus_right L1.step L1.globalenv s1 E0 s1pre
              E0 s1post E0 STAR1 STEP1 (E0_left E0).symm
          · exact f2b_match_after' L1 L2 match_states
              n s2' s2a s1post ipost STARN MATCHPOST
        · rcases star_starN L2.step L2.globalenv s2' tp s2a STARTAIL with
            ⟨n, STARN⟩
          refine ⟨F2BI_before n, s1pre, Or.inr ⟨STAR1, ?_⟩, ?_⟩
          · exact f2b_order.f2b_order_switch 0 n
          · exact f2b_match_states.f2b_match_before
              s1pre tp s1post s2 s2' n s2a ipre
              STEP1 TP_NONEMPTY
              (star_one L2.step L2.globalenv s2 E0 s2' STEP2)
              STARN MATCHPRE
      · rcases NONSILENT with ⟨HEAD_NONEMPTY, TRACE_NONEMPTY, TRACES⟩
        have LENGTH : tp.length ≤ 1 :=
          L1_receptive.sr_traces s1pre tp s1post STEP1
        have LENGTH_APP : (thead ** ttail).length ≤ 1 := by
          rw [← TRACEAPP]
          exact LENGTH
        rcases not_silent_length thead ttail LENGTH_APP with
          HEAD_EMPTY | TAIL_EMPTY
        · exact (HEAD_NONEMPTY HEAD_EMPTY).elim
        · subst ttail
          rw [E0_right] at TRACEAPP
          subst tp
          rcases L1_receptive.sr_receptive
            s1pre thead s1post t STEP1 TRACES with ⟨s1new, STEP1NEW⟩
          rcases fsim_simulation_not_E0 L1 L2 index order match_states FS
            s1pre t s1new STEP1NEW TRACE_NONEMPTY ipre s2 MATCHPRE with
            ⟨inew, s2new, PLUSNEW, MATCHNEW⟩
          cases PLUSNEW
          rename_i t0 s2first trest STEP0 TRACE0 STAR0
          have LENGTH_NEW : t.length ≤ 1 :=
            L1_receptive.sr_traces s1pre t s1new STEP1NEW
          have LENGTH_NEW_APP : (t0 ** trest).length ≤ 1 := by
            rw [← TRACE0]
            exact LENGTH_NEW
          rcases not_silent_length t0 trest LENGTH_NEW_APP with
            FIRST_EMPTY | REST_EMPTY
          · subst t0
            rcases f2b_determinacy_inv L1 L2 index order match_states FS
              L2_determinate s2 E0 s2first t s2' STEP0 STEP2 with
              BOTH_SILENT | BOTH_NONSILENT
            · exact (TRACE_NONEMPTY BOTH_SILENT.2.1).elim
            · exact (BOTH_NONSILENT.1 rfl).elim
          · subst trest
            rw [E0_right] at TRACE0
            subst t0
            have STATE : s2first = s2' :=
              sd_determ_2 L2 L2_determinate s2 t s2first s2'
                STEP0 STEP2
            subst s2first
            rcases star_starN L2.step L2.globalenv s2' E0 s2new STAR0 with
              ⟨n, STARN⟩
            refine ⟨F2BI_after n, s1new, Or.inl ?_, ?_⟩
            · exact plus_right L1.step L1.globalenv s1 E0 s1pre
                t s1new t STAR1 STEP1NEW (E0_left t).symm
            · exact f2b_match_after' L1 L2 match_states
                n s2' s2new s1new inew STARN MATCHNEW
  case f2b_match_before =>
    rename_i tp s1post s2b n s2a im NONEMPTY STEP1 MATCHBASE STARPREFIX STARN
    cases STARN
    case starN_refl => exact (NONEMPTY rfl).elim
    case starN_step =>
      rename_i n0 thead s2mid ttail STEPHEAD TRACEAPP STARNREST
      rcases f2b_determinacy_inv L1 L2 index order match_states FS
        L2_determinate s2 thead s2mid t s2' STEPHEAD STEP2 with
        SILENT | NONSILENT
      · rcases SILENT with ⟨HEAD_EMPTY, TRACE_EMPTY, STATE⟩
        subst thead
        subst t
        subst s2mid
        rw [E0_left] at TRACEAPP
        subst ttail
        refine ⟨F2BI_before n0, s1, Or.inr ⟨star_refl s1, ?_⟩, ?_⟩
        · exact f2b_order.f2b_order_before (Nat.succ n0) n0
            (Nat.lt_succ_self n0)
        · exact f2b_match_states.f2b_match_before
            s1 tp s1post s2b s2' n0 s2a im STEP1 NONEMPTY
            (star_right L2.step L2.globalenv s2b E0 s2 E0 s2' E0
              STARPREFIX STEP2 (E0_left E0).symm)
            STARNREST MATCHBASE
      · rcases NONSILENT with ⟨HEAD_NONEMPTY, TRACE_NONEMPTY, TRACES⟩
        have LENGTH : tp.length ≤ 1 :=
          L1_receptive.sr_traces s1 tp s1post STEP1
        have LENGTH_APP : (thead ** ttail).length ≤ 1 := by
          rw [← TRACEAPP]
          exact LENGTH
        rcases not_silent_length thead ttail LENGTH_APP with
          HEAD_EMPTY | TAIL_EMPTY
        · exact (HEAD_NONEMPTY HEAD_EMPTY).elim
        · subst ttail
          rw [E0_right] at TRACEAPP
          subst tp
          rcases L1_receptive.sr_receptive
            s1 thead s1post t STEP1 TRACES with ⟨s1new, STEP1NEW⟩
          rcases fsim_simulation_not_E0 L1 L2 index order match_states FS
            s1 t s1new STEP1NEW TRACE_NONEMPTY im s2b MATCHBASE with
            ⟨inew, s2new, PLUSNEW, MATCHNEW⟩
          have STAR_CURRENT : Star L2 s2 t s2new :=
            f2b_determinacy_star L1 L2 index order match_states FS
              L2_determinate s2b s2 STARPREFIX t s2' s2new
              STEP2 TRACE_NONEMPTY
              (plus_star L2.step L2.globalenv s2b t s2new PLUSNEW)
          cases STAR_CURRENT with
          | star_refl s2 => exact (TRACE_NONEMPTY rfl).elim
          | star_step s2 t0 s2first trest s2new t STEP0 STAR0 TRACE0 =>
              have LENGTH_NEW : t.length ≤ 1 :=
                L1_receptive.sr_traces s1 t s1new STEP1NEW
              have LENGTH_NEW_APP : (t0 ** trest).length ≤ 1 := by
                rw [← TRACE0]
                exact LENGTH_NEW
              rcases not_silent_length t0 trest LENGTH_NEW_APP with
                FIRST_EMPTY | REST_EMPTY
              · subst t0
                rcases f2b_determinacy_inv L1 L2 index order match_states FS
                  L2_determinate s2 E0 s2first t s2' STEP0 STEP2 with
                  BOTH_SILENT | BOTH_NONSILENT
                · exact (TRACE_NONEMPTY BOTH_SILENT.2.1).elim
                · exact (BOTH_NONSILENT.1 rfl).elim
              · subst trest
                rw [E0_right] at TRACE0
                subst t0
                have STATE : s2first = s2' :=
                  sd_determ_2 L2 L2_determinate s2 t s2first s2'
                    STEP0 STEP2
                subst s2first
                rcases star_starN L2.step L2.globalenv
                  s2' E0 s2new STAR0 with ⟨n, STARN⟩
                refine ⟨F2BI_after n, s1new, Or.inl ?_, ?_⟩
                · exact plus_one L1.step L1.globalenv s1 t s1new STEP1NEW
                · exact f2b_match_after' L1 L2 match_states
                    n s2' s2new s1new inew STARN MATCHNEW
  case f2b_match_after =>
    rename_i n s2a im MATCHBASE STARN
    cases STARN
    case starN_step =>
      rename_i t1 s2mid t2 STEPHEAD TRACEAPP STARNREST
      rcases Eapp_E0_inv t1 t2 TRACEAPP.symm with ⟨TRACE1, TRACE2⟩
      subst t1
      subst t2
      rcases f2b_determinacy_inv L1 L2 index order match_states FS
        L2_determinate s2 E0 s2mid t s2' STEPHEAD STEP2 with
        SILENT | NONSILENT
      · rcases SILENT with ⟨_HEAD_EMPTY, TRACE_EMPTY, STATE⟩
        subst t
        subst s2mid
        refine ⟨F2BI_after n, s1,
          Or.inr ⟨star_refl s1, ?_⟩, ?_⟩
        · exact f2b_order.f2b_order_after (Nat.succ n) n
            (Nat.lt_succ_self n)
        · exact f2b_match_after' L1 L2 match_states
            n s2' s2a s1 im STARNREST MATCHBASE
      · exact (NONSILENT.1 rfl).elim

@[rocq_alias forward_to_backward_simulation]
theorem forward_to_backward_simulation (L1 L2 : semantics)
    (FSIM : forward_simulation L1 L2)
    (L1_receptive : receptive L1) (L2_determinate : determinate L2) :
    backward_simulation L1 L2 := by
  cases FSIM with
  | Forward_simulation index order match_states FS =>
      apply backward_simulation.Backward_simulation
        f2b_index f2b_order (f2b_match_states L1 L2 match_states)
      refine {
        bsim_order_wf := wf_f2b_order
        bsim_initial_states_exist := ?_
        bsim_match_initial_states := ?_
        bsim_match_final_states := ?_
        bsim_progress := ?_
        bsim_simulation := ?_
        bsim_public_preserved := FS.fsim_public_preserved
      }
      · intro s1 INIT1
        rcases FS.fsim_match_initial_states s1 INIT1 with
          ⟨i, s2, INIT2, MATCH⟩
        exact ⟨s2, INIT2⟩
      · intro s1 s2 INIT1 INIT2
        rcases FS.fsim_match_initial_states s1 INIT1 with
          ⟨i, s2', INIT2', MATCH⟩
        have STATE : s2 = s2' :=
          L2_determinate.sd_initial_determ s2 s2' INIT2 INIT2'
        subst s2'
        exact ⟨F2BI_after 0, s1, INIT1,
          f2b_match_states.f2b_match_at i s1 s2 MATCH⟩
      · intro i s1 s2 r MATCH SAFE FINAL
        cases MATCH
        case f2b_match_at =>
          rename_i i MATCH
          have TRANS := f2b_progress L1 L2 index order match_states FS
            i s1 s2 MATCH SAFE
          cases TRANS
          case f2b_trans_final =>
            rename_i s1' r' STAR FINAL1 FINAL2
            have RET : r' = r :=
              L2_determinate.sd_final_determ s2 r' r FINAL2 FINAL
            subst r'
            exact ⟨s1', STAR, FINAL1⟩
          case f2b_trans_step =>
            rename_i s1pre tp s1post s2a ipre ipost
              STAR STEP1 PLUS MATCHPRE MATCHPOST
            cases PLUS
            rename_i thead s2mid ttail STEPHEAD TRACE STARTAIL
            exact (L2_determinate.sd_final_nostep
              s2 r FINAL thead s2mid STEPHEAD).elim
        case f2b_match_before =>
          rename_i tp s1post s2b n s2a im
            NONEMPTY STEP1 MATCHBASE STARPREFIX STARN
          cases STARN
          case starN_refl => exact (NONEMPTY rfl).elim
          case starN_step =>
            rename_i n thead s2mid ttail STEPHEAD TRACE STARNREST
            exact (L2_determinate.sd_final_nostep
              s2 r FINAL thead s2mid STEPHEAD).elim
        case f2b_match_after =>
          rename_i n s2a im MATCHBASE STARN
          cases STARN
          case starN_step =>
            rename_i thead s2mid ttail STEPHEAD TRACE STARNREST
            exact (L2_determinate.sd_final_nostep
              s2 r FINAL thead s2mid STEPHEAD).elim
      · intro i s1 s2 MATCH SAFE
        cases MATCH
        case f2b_match_at =>
          rename_i i MATCH
          have TRANS := f2b_progress L1 L2 index order match_states FS
            i s1 s2 MATCH SAFE
          cases TRANS
          case f2b_trans_final =>
            rename_i s1' r STAR FINAL1 FINAL2
            exact Or.inl ⟨r, FINAL2⟩
          case f2b_trans_step =>
            rename_i s1pre tp s1post s2a ipre ipost
              STAR STEP1 PLUS MATCHPRE MATCHPOST
            cases PLUS
            rename_i thead s2mid ttail STEPHEAD TRACE STARTAIL
            exact Or.inr ⟨thead, s2mid, STEPHEAD⟩
        case f2b_match_before =>
          rename_i tp s1post s2b n s2a im
            NONEMPTY STEP1 MATCHBASE STARPREFIX STARN
          cases STARN
          case starN_refl => exact (NONEMPTY rfl).elim
          case starN_step =>
            rename_i n thead s2mid ttail STEPHEAD TRACE STARNREST
            exact Or.inr ⟨thead, s2mid, STEPHEAD⟩
        case f2b_match_after =>
          rename_i n s2a im MATCHBASE STARN
          cases STARN
          case starN_step =>
            rename_i thead s2mid ttail STEPHEAD TRACE STARNREST
            exact Or.inr ⟨thead, s2mid, STEPHEAD⟩
      · intro s2 t s2' STEP2 i s1 MATCH SAFE
        exact f2b_simulation_step L1 L2 index order match_states FS
          L1_receptive L2_determinate s2 t s2' STEP2 i s1 MATCH SAFE

@[rocq_alias well_behaved_traces]
def well_behaved_traces (L : semantics) : Prop :=
  ∀ s t s', Step L s t s' →
    match t with
    | [] => True
    | _ev :: t' => output_trace t'

@[rocq_alias atomic_step]
inductive atomic_step (L : semantics) (ge : L.genvtype) :
    trace × L.state → trace → trace × L.state → Prop where
  | atomic_step_silent (s s' : L.state)
      (STEP : Step L s E0 s') :
      atomic_step L ge (E0, s) E0 (E0, s')
  | atomic_step_start (s : L.state) (ev : event) (t : trace)
      (s' : L.state) (STEP : Step L s (ev :: t) s') :
      atomic_step L ge (E0, s) [ev] (t, s')
  | atomic_step_continue (ev : event) (t : trace) (s : L.state)
      (OUTPUT : output_trace (ev :: t)) :
      atomic_step L ge (ev :: t, s) [ev] (t, s)

export atomic_step
  (atomic_step_silent atomic_step_start atomic_step_continue)

@[rocq_alias atomic_init_capture]
inductive atomic_init_capture (L : semantics) :
    trace × L.state → trace × L.state → Prop where
  | atomic_init_capture_intro (s s' : L.state)
      (CAP : L.initial_capture s s') :
      atomic_init_capture L (E0, s) (E0, s')

export atomic_init_capture (atomic_init_capture_intro)

@[rocq_alias atomic]
def atomic (L : semantics) : semantics where
  state := trace × L.state
  genvtype := L.genvtype
  step := atomic_step L
  initial_state := fun s => L.initial_state s.2 ∧ s.1 = E0
  initial_capture := atomic_init_capture L
  initial_pimap := fun s => L.initial_pimap s.2
  final_state := fun s r => L.final_state s.2 r ∧ s.1 = E0
  is_external := fun ge s => L.is_external ge s.2
  globalenv := L.globalenv
  symbolenv := L.symbolenv

@[rocq_alias ffs_match]
inductive ffs_match (L1 L2 : semantics) {index : Type}
    (match_states : index → L1.state → L2.state → Prop) :
    index → trace × L1.state → L2.state → Prop where
  | ffs_match_at (i : index) (s1 : L1.state) (s2 : L2.state)
      (MATCH : match_states i s1 s2) :
      ffs_match L1 L2 match_states i (E0, s1) s2
  | ffs_match_buffer (i : index) (ev : event) (t : trace)
      (s1 : L1.state) (s2 s2' : L2.state)
      (STAR : Star L2 s2 (ev :: t) s2')
      (MATCH : match_states i s1 s2') :
      ffs_match L1 L2 match_states i (ev :: t, s1) s2

export ffs_match (ffs_match_at ffs_match_buffer)

@[rocq_alias star_non_E0_split']
theorem star_non_E0_split' (L2 : semantics) (L2single : single_events L2)
    (s2 : L2.state) (t : trace) (s2' : L2.state)
    (STAR : Star L2 s2 t s2') :
    match t with
    | [] => True
    | ev :: t' => ∃ s2x, Plus L2 s2 [ev] s2x ∧ Star L2 s2x t' s2' := by
  induction STAR with
  | star_refl s => exact True.intro
  | star_step s2 t1 sMid t2 s2' t STEP STAR TRACE IH =>
      have LENGTH := L2single s2 t1 sMid STEP
      cases t1 with
      | nil =>
          unfold Eapp at TRACE
          simp only [List.nil_append] at TRACE
          subst t
          cases t2 with
          | nil => exact True.intro
          | cons ev t2 =>
              rcases IH with ⟨s2x, PLUS, STAR⟩
              change Step L2 s2 E0 sMid at STEP
              exact ⟨s2x,
                plus_left' L2.step L2.globalenv s2 E0 sMid
                  [ev] s2x [ev] STEP PLUS (E0_left [ev]).symm,
                STAR⟩
      | cons ev tail =>
          cases tail with
          | nil =>
              unfold Eapp at TRACE
              change t = ev :: t2 at TRACE
              subst t
              exact ⟨sMid,
                plus_one L2.step L2.globalenv s2 [ev] sMid STEP, STAR⟩
          | cons ev' tail =>
              simp only [List.length_cons] at LENGTH
              omega

@[rocq_alias ffs_simulation]
theorem ffs_simulation
    (L1 L2 : semantics) (index : Type)
    (order : index → index → Prop)
    (match_states : index → L1.state → L2.state → Prop)
    (sim : fsim_properties L1 L2 index order match_states)
    (L2single : single_events L2)
    (s1 : (atomic L1).state) (t : trace) (s1' : (atomic L1).state)
    (STEP : Step (atomic L1) s1 t s1')
    (i : index) (s2 : L2.state)
    (MATCH : ffs_match L1 L2 match_states i s1 s2) :
    ∃ i' s2',
      (Plus L2 s2 t s2' ∨
        (Star L2 s2 t s2' ∧ order i' i)) ∧
      ffs_match L1 L2 match_states i' s1' s2' := by
  cases STEP
  case atomic_step_silent =>
    rename_i s s' STEP
    cases MATCH
    case ffs_match_at =>
      rename_i MATCH
      rcases sim.fsim_simulation s E0 s' STEP i s2 MATCH with
        ⟨i', s2', STEPS, MATCH'⟩
      exact ⟨i', s2', STEPS,
        ffs_match.ffs_match_at i' s' s2' MATCH'⟩
  case atomic_step_start =>
    rename_i s ev tail s' STEP
    cases MATCH
    case ffs_match_at =>
      rename_i MATCH
      rcases sim.fsim_simulation s (ev :: tail) s' STEP i s2 MATCH with
        ⟨i', s2', STEPS, MATCH'⟩
      cases tail with
      | nil =>
          exact ⟨i', s2', STEPS,
            ffs_match.ffs_match_at i' s' s2' MATCH'⟩
      | cons ev' tail =>
          have STARFULL : Star L2 s2 (ev :: ev' :: tail) s2' := by
            rcases STEPS with PLUS | ⟨STAR, _ORD⟩
            · exact plus_star L2.step L2.globalenv
                s2 (ev :: ev' :: tail) s2' PLUS
            · exact STAR
          rcases star_non_E0_split' L2 L2single
            s2 (ev :: ev' :: tail) s2' STARFULL with
            ⟨s2x, PLUS, STAR⟩
          exact ⟨i', s2x, Or.inl PLUS,
            ffs_match.ffs_match_buffer i' ev' tail s' s2x s2'
              STAR MATCH'⟩
  case atomic_step_continue =>
    rename_i ev tail s OUTPUT
    cases MATCH
    case ffs_match_buffer =>
      rename_i s2final MATCH STARFULL
      rcases star_non_E0_split' L2 L2single
        s2 (ev :: tail) s2final STARFULL with ⟨s2x, PLUS, STAR⟩
      cases tail with
      | nil =>
          refine ⟨i, s2final, Or.inl ?_, ?_⟩
          · exact plus_star_trans L2.step L2.globalenv
              s2 [ev] s2x E0 s2final [ev]
              PLUS STAR (E0_right [ev]).symm
          · exact ffs_match.ffs_match_at i s s2final MATCH
      | cons ev' tail =>
          exact ⟨i, s2x, Or.inl PLUS,
            ffs_match.ffs_match_buffer i ev' tail s s2x s2final
              STAR MATCH⟩

@[rocq_alias factor_forward_simulation]
theorem factor_forward_simulation (L1 L2 : semantics)
    (FSIM : forward_simulation L1 L2) (L2single : single_events L2) :
    forward_simulation (atomic L1) L2 := by
  cases FSIM with
  | Forward_simulation index order match_states sim =>
      apply forward_simulation.Forward_simulation index order
        (ffs_match L1 L2 match_states)
      refine {
        fsim_order_wf := sim.fsim_order_wf
        fsim_match_initial_states := ?_
        fsim_match_final_states := ?_
        fsim_simulation := ?_
        fsim_public_preserved := sim.fsim_public_preserved
      }
      · intro sAtomic INIT
        rcases sAtomic with ⟨buf, s1⟩
        rcases INIT with ⟨INIT1, BUFFER⟩
        change L1.initial_state s1 at INIT1
        change buf = E0 at BUFFER
        subst buf
        rcases sim.fsim_match_initial_states s1 INIT1 with
          ⟨i, s2, INIT2, MATCH⟩
        exact ⟨i, s2, INIT2,
          ffs_match.ffs_match_at i s1 s2 MATCH⟩
      · intro i sAtomic s2 r MATCH FINAL
        rcases sAtomic with ⟨buf, s1⟩
        rcases FINAL with ⟨FINAL1, BUFFER⟩
        change L1.final_state s1 r at FINAL1
        change buf = E0 at BUFFER
        subst buf
        cases MATCH
        case ffs_match_at =>
          rename_i MATCH
          exact sim.fsim_match_final_states i s1 s2 r MATCH FINAL1
      · intro s1 t s1' STEP i s2 MATCH
        exact ffs_simulation L1 L2 index order match_states sim L2single
          s1 t s1' STEP i s2 MATCH

@[rocq_alias fbs_match]
inductive fbs_match (L1 L2 : semantics) {index : Type}
    (match_states : index → L1.state → L2.state → Prop) :
    index → L1.state → trace × L2.state → Prop where
  | fbs_match_intro (i : index) (s1 : L1.state) (t : trace)
      (s2 : L2.state) (s1' : L1.state)
      (STAR : Star L1 s1 t s1') (MATCH : match_states i s1' s2)
      (OUTPUT : t = E0 ∨ output_trace t) :
      fbs_match L1 L2 match_states i s1 (t, s2)

export fbs_match (fbs_match_intro)

@[rocq_alias fbs_simulation]
theorem fbs_simulation
    (L1 L2 : semantics) (index : Type)
    (order : index → index → Prop)
    (match_states : index → L1.state → L2.state → Prop)
    (sim : bsim_properties L1 L2 index order match_states)
    (L1single : single_events L1) (L2wb : well_behaved_traces L2)
    (s2 : (atomic L2).state) (t : trace) (s2' : (atomic L2).state)
    (STEP : Step (atomic L2) s2 t s2') (i : index) (s1 : L1.state)
    (MATCH : fbs_match L1 L2 match_states i s1 s2)
    (SAFE : safe L1 s1) :
    ∃ i' s1',
      (Plus L1 s1 t s1' ∨
        (Star L1 s1 t s1' ∧ order i' i)) ∧
      fbs_match L1 L2 match_states i' s1' s2' := by
  cases STEP
  case atomic_step_silent =>
    rename_i s2 s2' STEP2
    cases MATCH
    case fbs_match_intro =>
      rename_i s1matched STAR OUTPUTCOND MATCHBASE
      have SAFE' : safe L1 s1matched :=
        star_safe L1 s1 s1matched STAR SAFE
      rcases sim.bsim_simulation s2 E0 s2' STEP2
        i s1matched MATCHBASE SAFE' with
        ⟨i', s1new, STEPS, MATCH'⟩
      refine ⟨i', s1new, ?_,
        fbs_match.fbs_match_intro i' s1new E0 s2' s1new
          (star_refl s1new) MATCH' (Or.inl rfl)⟩
      rcases STEPS with PLUS | ⟨STAR2, ORD⟩
      · left
        exact star_plus_trans L1.step L1.globalenv s1 E0 s1matched
          E0 s1new E0 STAR PLUS (E0_left E0).symm
      · right
        refine ⟨?_, ORD⟩
        exact star_trans L1.step L1.globalenv s1 E0 s1matched STAR
          E0 s1new E0 STAR2 (E0_left E0).symm
  case atomic_step_start =>
    rename_i s2 ev tail s2' STEP2
    cases MATCH
    case fbs_match_intro =>
      rename_i s1matched STAR OUTPUTCOND MATCHBASE
      have SAFE' : safe L1 s1matched :=
        star_safe L1 s1 s1matched STAR SAFE
      rcases sim.bsim_simulation s2 (ev :: tail) s2' STEP2
        i s1matched MATCHBASE SAFE' with
        ⟨i', s1new, STEPS, MATCH'⟩
      have STAR2 : Star L1 s1matched (ev :: tail) s1new := by
        rcases STEPS with PLUS | ⟨STAR2, _ORD⟩
        · exact plus_star L1.step L1.globalenv
            s1matched (ev :: tail) s1new PLUS
        · exact STAR2
      have STARFULL : Star L1 s1 (ev :: tail) s1new :=
        star_trans L1.step L1.globalenv s1 E0 s1matched STAR
          (ev :: tail) s1new (ev :: tail) STAR2
          (E0_left (ev :: tail)).symm
      rcases star_non_E0_split' L1 L1single
        s1 (ev :: tail) s1new STARFULL with ⟨s1x, PLUS, STARREST⟩
      have OUTPUT_TAIL : output_trace tail := by
        have WB := L2wb s2 (ev :: tail) s2' STEP2
        exact WB
      exact ⟨i', s1x, Or.inl PLUS,
        fbs_match.fbs_match_intro i' s1x tail s2' s1new
          STARREST MATCH' (Or.inr OUTPUT_TAIL)⟩
  case atomic_step_continue =>
    rename_i ev tail s2 OUTPUT
    cases MATCH
    case fbs_match_intro =>
      rename_i s1matched STAR OUTPUTCOND MATCHBASE
      rcases star_non_E0_split' L1 L1single
        s1 (ev :: tail) s1matched STAR with ⟨s1x, PLUS, STARREST⟩
      have OUTPUT_TAIL : output_trace tail := OUTPUT.2
      exact ⟨i, s1x, Or.inl PLUS,
        fbs_match.fbs_match_intro i s1x tail s2 s1matched
          STARREST MATCHBASE (Or.inr OUTPUT_TAIL)⟩

@[rocq_alias fbs_progress]
theorem fbs_progress
    (L1 L2 : semantics) (index : Type)
    (order : index → index → Prop)
    (match_states : index → L1.state → L2.state → Prop)
    (sim : bsim_properties L1 L2 index order match_states)
    (i : index) (s1 : L1.state) (s2 : (atomic L2).state)
    (MATCH : fbs_match L1 L2 match_states i s1 s2)
    (SAFE : safe L1 s1) :
    (∃ r, (atomic L2).final_state s2 r) ∨
      (∃ t s2', Step (atomic L2) s2 t s2') := by
  cases MATCH
  case fbs_match_intro =>
    rename_i buf sbase s1matched STAR MATCHBASE OUTPUT
    cases buf with
    | nil =>
        change Star L1 s1 E0 s1matched at STAR
        have SAFE' : safe L1 s1matched :=
          star_safe L1 s1 s1matched STAR SAFE
        rcases sim.bsim_progress i s1matched sbase MATCHBASE SAFE' with
          FINAL | NEXT
        · rcases FINAL with ⟨r, FINAL⟩
          left
          exact ⟨r, FINAL, rfl⟩
        · rcases NEXT with ⟨tr, sbase', STEP⟩
          cases tr with
          | nil =>
              change Step L2 sbase E0 sbase' at STEP
              right
              exact ⟨E0, (E0, sbase'),
                atomic_step.atomic_step_silent sbase sbase' STEP⟩
          | cons ev tail =>
              right
              exact ⟨[ev], (tail, sbase'),
                atomic_step.atomic_step_start sbase ev tail sbase' STEP⟩
    | cons ev tail =>
        rcases OUTPUT with EMPTY | OUTPUT
        · exact (List.cons_ne_nil ev tail EMPTY).elim
        · right
          exact ⟨[ev], (tail, sbase),
            atomic_step.atomic_step_continue ev tail sbase OUTPUT⟩

@[rocq_alias factor_backward_simulation]
theorem factor_backward_simulation (L1 L2 : semantics)
    (BSIM : backward_simulation L1 L2) (L1single : single_events L1)
    (L2wb : well_behaved_traces L2) :
    backward_simulation L1 (atomic L2) := by
  cases BSIM with
  | Backward_simulation index order match_states sim =>
      apply backward_simulation.Backward_simulation index order
        (fbs_match L1 L2 match_states)
      refine {
        bsim_order_wf := sim.bsim_order_wf
        bsim_initial_states_exist := ?_
        bsim_match_initial_states := ?_
        bsim_match_final_states := ?_
        bsim_progress := ?_
        bsim_simulation := ?_
        bsim_public_preserved := sim.bsim_public_preserved
      }
      · intro s1 INIT1
        rcases sim.bsim_initial_states_exist s1 INIT1 with ⟨s2, INIT2⟩
        exact ⟨(E0, s2), INIT2, rfl⟩
      · intro s1 sAtomic INIT1 INIT2
        rcases sAtomic with ⟨buf, s2⟩
        rcases INIT2 with ⟨INIT2, BUFFER⟩
        change L2.initial_state s2 at INIT2
        change buf = E0 at BUFFER
        subst buf
        rcases sim.bsim_match_initial_states s1 s2 INIT1 INIT2 with
          ⟨i, s1', INIT1', MATCH⟩
        exact ⟨i, s1', INIT1',
          fbs_match.fbs_match_intro i s1' E0 s2 s1'
            (star_refl s1') MATCH (Or.inl rfl)⟩
      · intro i s1 sAtomic r MATCH SAFE FINAL
        rcases sAtomic with ⟨buf, s2⟩
        rcases FINAL with ⟨FINAL2, BUFFER⟩
        change L2.final_state s2 r at FINAL2
        change buf = E0 at BUFFER
        subst buf
        cases MATCH
        case fbs_match_intro =>
          rename_i s1matched STAR OUTPUT MATCHBASE
          have SAFE' : safe L1 s1matched :=
            star_safe L1 s1 s1matched STAR SAFE
          rcases sim.bsim_match_final_states
            i s1matched s2 r MATCHBASE SAFE' FINAL2 with
            ⟨s1'', STAR', FINAL1⟩
          refine ⟨s1'', ?_, FINAL1⟩
          exact star_trans L1.step L1.globalenv s1 E0 s1matched STAR
            E0 s1'' E0 STAR' (E0_left E0).symm
      · intro i s1 s2 MATCH SAFE
        exact fbs_progress L1 L2 index order match_states sim
          i s1 s2 MATCH SAFE
      · intro s2 t s2' STEP i s1 MATCH SAFE
        exact fbs_simulation L1 L2 index order match_states sim
          L1single L2wb s2 t s2' STEP i s1 MATCH SAFE

@[rocq_alias strongly_receptive]
structure strongly_receptive (L : semantics) : Prop where
  ssr_receptive : ∀ s ev1 t1 s1 ev2,
    Step L s (ev1 :: t1) s1 →
    match_traces L.symbolenv [ev1] [ev2] →
    ∃ s2 t2, Step L s (ev2 :: t2) s2
  ssr_well_behaved : well_behaved_traces L

@[rocq_alias atomic_receptive]
theorem atomic_receptive (L : semantics) (STRONG : strongly_receptive L) :
    receptive (atomic L) := by
  refine {
    sr_receptive := ?_
    sr_traces := ?_
  }
  · intro sAtomic t1 sAtomic1 t2 STEP MATCH
    cases STEP
    case atomic_step_silent =>
      rename_i s s' STEP
      cases MATCH with
      | match_traces_E0 =>
          exact ⟨(E0, s'), atomic_step.atomic_step_silent s s' STEP⟩
    case atomic_step_start =>
      rename_i s ev tail s' STEP
      have SINGLE : ∃ ev2, t2 = [ev2] ∧
          match_traces L.symbolenv [ev] [ev2] := by
        cases MATCH with
        | match_traces_syscall id args res1 res2 VALID1 VALID2 TYPE =>
            exact ⟨Event_syscall id args res2, rfl,
              match_traces.match_traces_syscall id args res1 res2
                VALID1 VALID2 TYPE⟩
        | match_traces_vload chunk id ofs res1 res2 VALID1 VALID2 TYPE =>
            exact ⟨Event_vload chunk id ofs res2, rfl,
              match_traces.match_traces_vload chunk id ofs res1 res2
                VALID1 VALID2 TYPE⟩
        | match_traces_vstore chunk id ofs arg =>
            exact ⟨Event_vstore chunk id ofs arg, rfl,
              match_traces.match_traces_vstore chunk id ofs arg⟩
        | match_traces_annot id args =>
            exact ⟨Event_annot id args, rfl,
              match_traces.match_traces_annot id args⟩
      rcases SINGLE with ⟨ev2, TRACE, MATCH⟩
      subst t2
      rcases STRONG.ssr_receptive s ev tail s' ev2 STEP MATCH with
        ⟨s2, tail2, STEP2⟩
      have OUTPUT : output_trace tail2 := by
        have WB := STRONG.ssr_well_behaved s (ev2 :: tail2) s2 STEP2
        exact WB
      exact ⟨(tail2, s2),
        atomic_step.atomic_step_start s ev2 tail2 s2 STEP2⟩
    case atomic_step_continue =>
      rename_i ev tail s OUTPUT
      have TRACE : t2 = [ev] := by
        cases MATCH with
        | match_traces_syscall id args res1 res2 VALID1 VALID2 TYPE =>
            exact OUTPUT.1.elim
        | match_traces_vload chunk id ofs res1 res2 VALID1 VALID2 TYPE =>
            exact OUTPUT.1.elim
        | match_traces_vstore chunk id ofs arg => exact rfl
        | match_traces_annot id args => exact rfl
      subst t2
      exact ⟨(tail, s),
        atomic_step.atomic_step_continue ev tail s OUTPUT⟩
  · intro s t s' STEP
    cases STEP with
    | atomic_step_silent =>
        unfold E0
        simp only [List.length_nil]
        omega
    | atomic_step_start =>
        simp only [List.length_cons, List.length_nil]
        omega
    | atomic_step_continue =>
        simp only [List.length_cons, List.length_nil]
        omega

@[rocq_alias bigstep_semantics]
structure bigstep_semantics : Type where
  bigstep_terminates : trace → int → Prop
  bigstep_diverges : traceinf → Prop

@[rocq_alias bigstep_sound]
structure bigstep_sound (B : bigstep_semantics) (L : semantics) : Prop where
  bigstep_terminates_sound : ∀ t r,
    B.bigstep_terminates t r →
    ∃ s1 s2, L.initial_state s1 ∧ Star L s1 t s2 ∧ L.final_state s2 r
  bigstep_diverges_sound : ∀ T,
    B.bigstep_diverges T →
    ∃ s1, L.initial_state s1 ∧ forever L.step L.globalenv s1 T

end ClightPlus.Smallstep

namespace ClightPlus

export Smallstep
  (nostep star star_refl star_step star_one star_two star_three star_four
    star_trans star_left star_right star_E0_ind
    plus plus_left plus_one plus_two plus_three plus_four plus_star
    plus_right plus_left' plus_right' plus_star_trans star_plus_trans
    plus_trans plus_inv star_inv plus_ind2 plus_E0_ind
    starN starN_refl starN_step starN_star star_starN
    forever forever_intro star_forever
    forever_N forever_N_star forever_N_plus forever_N_inv forever_N_forever
    forever_plus forever_plus_intro forever_plus_inv forever_plus_forever
    forever_silent forever_silent_intro forever_silent_N
    forever_silent_N_star forever_silent_N_plus forever_silent_N_inv
    forever_silent_N_forever forever_reactive forever_reactive_intro
    star_forever_reactive
    semantics Semantics Step Star StarN Plus Forever_silent Forever_reactive Nostep
    fsim_properties forward_simulation Forward_simulation fsim_simulation'
    forward_simulation_star_wf forward_simulation_star
    forward_simulation_plus forward_simulation_step forward_simulation_opt
    simulation_star simulation_plus simulation_forever_silent
    simulation_forever_reactive compose_forward_simulations
    single_events receptive determinate sd_determ_1 sd_determ_2 sd_determ_3
    star_determinacy match_states_later msl_now msl_later
    star_match_states_later forward_simulation_determ
    forward_simulation_determ_star forward_simulation_determ_plus
    forward_simulation_determ_one
    safe star_safe bsim_properties backward_simulation Backward_simulation
    bsim_simulation' backward_simulation_plus bsim_E0_star bsim_safe
    bsim_E0_plus star_non_E0_split bb_order bb_match_states bb_match_later
    bb_match_at bb_simulation_base bb_simulation compose_backward_simulation
    f2b_transitions f2b_trans_final f2b_trans_step f2b_progress
    fsim_simulation_not_E0 silent_or_not_silent not_silent_length
    f2b_determinacy_inv f2b_determinacy_star
    f2b_index F2BI_before F2BI_after f2b_order f2b_order_before
    f2b_order_after f2b_order_switch wf_f2b_order
    f2b_match_states f2b_match_at f2b_match_before f2b_match_after
    f2b_match_after' f2b_simulation_step forward_to_backward_simulation
    well_behaved_traces atomic_step atomic_step_silent atomic_step_start
    atomic_step_continue atomic_init_capture atomic_init_capture_intro atomic
    ffs_match ffs_match_at ffs_match_buffer star_non_E0_split'
    ffs_simulation factor_forward_simulation
    fbs_match fbs_match_intro fbs_simulation fbs_progress
    factor_backward_simulation strongly_receptive atomic_receptive
    bigstep_semantics bigstep_sound)

end ClightPlus
