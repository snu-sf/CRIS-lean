/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Simulation
public import ClightPlus.CompCert.Smallstep
public import Paco.paco2
public import Paco.gpaco2
public meta import Iris.Std.RocqPorting

@[expose] public section
-- The Paco translation uses constructors of the local coinductive predicates.
set_option linter.internalConstructors false

/-! # Whole-program behaviors

Dependency slice of `CompCert-intptr/common/Behaviors.v` used by
`STS2SmallStep.v`.
-/

namespace ClightPlus.Behaviors

open Paco
open Smallstep

section FOREVERCOIND

variable (L1 : semantics)

@[rocq_alias _forever_reactive2]
def _forever_reactive2
    (forever_reactive2 : L1.state → traceinf → Prop)
    (s1 : L1.state) (T1 : traceinf) : Prop :=
  ∃ s2 t T2, trace_intact t ∧ Star L1 s1 t s2 ∧
    t ≠ E0 ∧ forever_reactive2 s2 T2 ∧ T1 = t *** T2

@[rocq_alias forever_reactive_mon]
theorem forever_reactive_mon : monotone2 (_forever_reactive2 L1) := by
  intro s1 T1 r r' H LE
  rcases H with ⟨s2, t, T2, INTACT, STAR, NONEMPTY, CONT, TRACE⟩
  exact ⟨s2, t, T2, INTACT, STAR, NONEMPTY,
    LE s2 T2 CONT, TRACE⟩

@[rocq_alias forever_reactive2]
def forever_reactive2 : L1.state → traceinf → Prop :=
  paco2 (_forever_reactive2 L1) Bot2

@[rocq_alias forever_reactive2_forever_reactive]
theorem forever_reactive2_forever_reactive :
    forever_reactive2 L1 <2= Forever_reactive L1 := by
  apply paco2_acc (Smallstep._forever_reactive L1.step L1.globalenv)
    (forever_reactive2 L1) Bot2
  intro rr INC CIH s1 T1 REACTS
  have UNFOLD := paco2_unfold (_forever_reactive2 L1)
    (forever_reactive_mon L1) Bot2 s1 T1 REACTS
  rcases UNFOLD with
    ⟨s2, t, T2, INTACT, STAR, NONEMPTY, CONT, TRACE⟩
  subst T1
  apply paco2_fold
  apply Smallstep._forever_reactive.forever_reactive_intro
    s1 s2 t T2 INTACT STAR NONEMPTY
  rcases CONT with CONT | BOT
  · right
    exact CIH s2 T2 CONT
  · exact BOT.elim

@[rocq_alias forever_reactive_forever_reactive2]
theorem forever_reactive_forever_reactive2 :
    Forever_reactive L1 <2= forever_reactive2 L1 := by
  apply paco2_acc (_forever_reactive2 L1)
    (Forever_reactive L1) Bot2
  intro rr INC CIH s1 T1 REACTS
  have UNFOLD := Smallstep.forever_reactive_unfold
    L1.step L1.globalenv s1 T1 REACTS
  cases UNFOLD with
  | forever_reactive_intro s2 t T2 INTACT STAR NONEMPTY CONT =>
      apply paco2_fold
      refine ⟨s2, t, T2, INTACT, STAR, NONEMPTY, ?_, rfl⟩
      right
      exact CIH s2 T2 CONT

@[rocq_alias star_clo]
inductive star_clo (r : L1.state → traceinf → Prop) :
    L1.state → traceinf → Prop where
  | silent_star_clo_intro (s1 : L1.state) (T : traceinf)
      (s1' : L1.state) (t : trace) (T' : traceinf)
      (STAR : Star L1 s1 t s1') (REL : r s1' T')
      (TRACE : T = t *** T') (INTACT : trace_intact t) :
      star_clo r s1 T

@[rocq_alias star_clo_compatible]
theorem star_clo_compatible :
    compatible2 (_forever_reactive2 L1) (star_clo L1) := by
  constructor
  · intro s1 T r r' H LE
    cases H
    case silent_star_clo_intro =>
      rename_i s1' t T' STAR REL TRACE INTACT
      exact .silent_star_clo_intro s1 T s1' t T'
        STAR (LE s1' T' REL) TRACE INTACT
  · intro r s1 T H
    cases H
    case silent_star_clo_intro =>
      rename_i s1' t T' STAR REL TRACE INTACT
      rcases REL with
        ⟨s2, t0, T2, INTACT0, STAR0, NONEMPTY, CONT, TRACE0⟩
      refine ⟨s2, t ** t0, T2,
        trace_intact_app t t0 INTACT INTACT0, ?_, ?_, ?_, ?_⟩
      · exact star_trans L1.step L1.globalenv s1 t s1' STAR
          t0 s2 (t ** t0) STAR0 rfl
      · intro EMPTY
        exact NONEMPTY (Eapp_E0_inv t t0 EMPTY).2
      · apply star_clo.silent_star_clo_intro
          s2 T2 s2 E0 T2
        · exact star_refl s2
        · exact CONT
        · exact (E0_left_inf T2).symm
        · exact trace_intact_E0
      · calc
          T = t *** T' := TRACE
          _ = t *** (t0 *** T2) := congrArg (Eappinf t) TRACE0
          _ = (t ** t0) *** T2 :=
            (Eappinf_assoc t t0 T2).symm

@[rocq_alias _forever_silent2]
def _forever_silent2 (forever_silent2 : L1.state → Prop)
    (s1 : L1.state) : Prop :=
  ∃ s2, Step L1 s1 E0 s2 ∧ forever_silent2 s2

@[rocq_alias forever_silent_mon]
theorem forever_silent_mon : monotone1 (_forever_silent2 L1) := by
  intro s1 r r' H LE
  rcases H with ⟨s2, STEP, CONT⟩
  exact ⟨s2, STEP, LE s2 CONT⟩

@[rocq_alias forever_silent2]
def forever_silent2 : L1.state → Prop :=
  paco1 (_forever_silent2 L1) Bot1

@[rocq_alias forever_silent2_forever_silent]
theorem forever_silent2_forever_silent :
    forever_silent2 L1 <1= Forever_silent L1 := by
  apply paco1_acc (Smallstep._forever_silent L1.step L1.globalenv)
    (forever_silent2 L1) Bot1
  intro rr INC CIH s1 SILENT
  have UNFOLD := paco1_unfold (_forever_silent2 L1)
    (forever_silent_mon L1) Bot1 s1 SILENT
  rcases UNFOLD with ⟨s2, STEP, CONT⟩
  apply paco1_fold
  apply Smallstep._forever_silent.forever_silent_intro s1 s2 STEP
  rcases CONT with CONT | BOT
  · right
    exact CIH s2 CONT
  · exact BOT.elim

@[rocq_alias forever_silent_forever_silent2]
theorem forever_silent_forever_silent2 :
    Forever_silent L1 <1= forever_silent2 L1 := by
  apply paco1_acc (_forever_silent2 L1)
    (Forever_silent L1) Bot1
  intro rr INC CIH s1 SILENT
  have UNFOLD := Smallstep.forever_silent_unfold
    L1.step L1.globalenv s1 SILENT
  cases UNFOLD
  case forever_silent_intro =>
    rename_i s2 STEP CONT
    apply paco1_fold
    refine ⟨s2, STEP, ?_⟩
    right
    exact CIH s2 CONT

variable (index : Type) (order : index → index → Prop)

@[rocq_alias _forever_silent_N2]
inductive _forever_silent_N2
    (forever_silent_N2 : index → L1.state → Prop) :
    index → L1.state → Prop where
  | _forever_silent_N2_star (s1 s2 : L1.state) (i1 i2 : index)
      (STAR : Star L1 s1 E0 s2) (ORD : order i2 i1)
      (SIL : forever_silent_N2 i2 s2) :
      _forever_silent_N2 forever_silent_N2 i1 s1
  | _forever_silent_N2_plus (s1 s2 : L1.state) (i1 i2 : index)
      (STAR : Plus L1 s1 E0 s2)
      (SIL : forever_silent_N2 i2 s2) :
      _forever_silent_N2 forever_silent_N2 i1 s1

@[rocq_alias forever_silent_N2]
def forever_silent_N2 : index → L1.state → Prop :=
  paco2 (_forever_silent_N2 L1 index order) Bot2

@[rocq_alias forever_silent_N_mon]
theorem forever_silent_N_mon :
    monotone2 (_forever_silent_N2 L1 index order) := by
  intro i1 s1 r r' H LE
  cases H
  case _forever_silent_N2_star =>
    rename_i s2 i2 SIL ORD STAR
    exact ._forever_silent_N2_star s1 s2 i1 i2 STAR ORD
      (LE i2 s2 SIL)
  case _forever_silent_N2_plus =>
    rename_i s2 i2 SIL STAR
    exact ._forever_silent_N2_plus s1 s2 i1 i2 STAR
      (LE i2 s2 SIL)

@[rocq_alias forever_silent_N2_forever_silent_N]
theorem forever_silent_N2_forever_silent_N :
    forever_silent_N2 L1 index order <2=
      Smallstep.forever_silent_N L1.step order L1.globalenv := by
  apply paco2_acc
    (Smallstep._forever_silent_N L1.step order L1.globalenv)
    (forever_silent_N2 L1 index order) Bot2
  intro rr INC CIH i1 s1 SILENT
  have UNFOLD := paco2_unfold (_forever_silent_N2 L1 index order)
    (forever_silent_N_mon L1 index order) Bot2 i1 s1 SILENT
  cases UNFOLD
  case _forever_silent_N2_star =>
    rename_i s2 i2 CONT ORD STAR
    apply paco2_fold
    apply Smallstep._forever_silent_N.forever_silent_N_star
      s1 s2 i1 i2 STAR ORD
    rcases CONT with CONT | BOT
    · right
      exact CIH i2 s2 CONT
    · exact BOT.elim
  case _forever_silent_N2_plus =>
    rename_i s2 i2 CONT PLUS
    apply paco2_fold
    apply Smallstep._forever_silent_N.forever_silent_N_plus
      s1 s2 i1 i2 PLUS
    rcases CONT with CONT | BOT
    · right
      exact CIH i2 s2 CONT
    · exact BOT.elim

@[rocq_alias forever_silent_N_forever_silent_N2]
theorem forever_silent_N_forever_silent_N2 :
    Smallstep.forever_silent_N L1.step order L1.globalenv <2=
      forever_silent_N2 L1 index order := by
  apply paco2_acc (_forever_silent_N2 L1 index order)
    (Smallstep.forever_silent_N L1.step order L1.globalenv) Bot2
  intro rr INC CIH i1 s1 SILENT
  have UNFOLD := Smallstep.forever_silent_N_unfold
    L1.step order L1.globalenv i1 s1 SILENT
  cases UNFOLD
  case forever_silent_N_star =>
    rename_i s2 i2 CONT ORD STAR
    apply paco2_fold
    apply _forever_silent_N2._forever_silent_N2_star
      s1 s2 i1 i2 STAR ORD
    right
    exact CIH i2 s2 CONT
  case forever_silent_N_plus =>
    rename_i s2 i2 CONT PLUS
    apply paco2_fold
    apply _forever_silent_N2._forever_silent_N2_plus
      s1 s2 i1 i2 PLUS
    right
    exact CIH i2 s2 CONT

end FOREVERCOIND

@[rocq_alias program_behavior]
inductive program_behavior : Type where
  | Terminates (t : trace) (r : int)
  | Partial_terminates (t : trace)
  | Diverges (t : trace)
  | Reacts (T : traceinf)
  | Goes_wrong (t : trace)

export program_behavior
  (Terminates Partial_terminates Diverges Reacts Goes_wrong)

@[rocq_alias not_wrong]
def not_wrong : program_behavior → Prop
  | Terminates _ _ | Partial_terminates _ | Diverges _ | Reacts _ => True
  | Goes_wrong _ => False

@[rocq_alias intact]
def intact : program_behavior → Prop
  | Terminates _ _ | Diverges _ | Reacts _ | Goes_wrong _ => True
  | Partial_terminates _ => False

@[rocq_alias behavior_app]
def behavior_app (t : trace) : program_behavior → program_behavior
  | Terminates t1 r => Terminates (t ** t1) r
  | Partial_terminates t1 => Partial_terminates (t ** t1)
  | Diverges t1 => Diverges (t ** t1)
  | Reacts T => Reacts (t *** T)
  | Goes_wrong t1 => Goes_wrong (t ** t1)

@[rocq_alias behavior_app_assoc]
theorem behavior_app_assoc (t1 t2 : trace) (beh : program_behavior) :
    behavior_app (t1 ** t2) beh = behavior_app t1 (behavior_app t2 beh) := by
  cases beh with
  | Terminates t r =>
      change Terminates ((t1 ** t2) ** t) r = Terminates (t1 ** (t2 ** t)) r
      rw [Eapp_assoc]
  | Partial_terminates t =>
      change Partial_terminates ((t1 ** t2) ** t) =
        Partial_terminates (t1 ** (t2 ** t))
      rw [Eapp_assoc]
  | Diverges t =>
      change Diverges ((t1 ** t2) ** t) = Diverges (t1 ** (t2 ** t))
      rw [Eapp_assoc]
  | Reacts T =>
      change Reacts ((t1 ** t2) *** T) = Reacts (t1 *** (t2 *** T))
      rw [Eappinf_assoc]
  | Goes_wrong t =>
      change Goes_wrong ((t1 ** t2) ** t) = Goes_wrong (t1 ** (t2 ** t))
      rw [Eapp_assoc]

@[rocq_alias behavior_app_E0]
theorem behavior_app_E0 (beh : program_behavior) : behavior_app E0 beh = beh := by
  cases beh with
  | Terminates t r => rw [behavior_app, E0_left]
  | Partial_terminates t => rw [behavior_app, E0_left]
  | Diverges t => rw [behavior_app, E0_left]
  | Reacts T => rw [behavior_app, E0_left_inf]
  | Goes_wrong t => rw [behavior_app, E0_left]

@[rocq_alias behavior_prefix]
def behavior_prefix (t : trace) (beh : program_behavior) : Prop :=
  ∃ beh', beh = behavior_app t beh'

@[rocq_alias _trinf_rel]
inductive _trinf_rel (evr : event → event → Prop)
    (self : traceinf → traceinf → Prop) :
    traceinf → traceinf → Prop where
  | trinf_rel_intro (es et : event) (trs trt : traceinf)
      (EVR : evr es et) (TIR : self trs trt) :
      _trinf_rel evr self (Econsinf es trs) (Econsinf et trt)

@[rocq_alias trinf_rel_mon]
theorem trinf_rel_mon (ev_rel : event → event → Prop) :
    monotone2 (_trinf_rel ev_rel) := by
  intro T1 T2 r r' H LE
  cases H with
  | trinf_rel_intro es et trs trt EVR TIR =>
      exact .trinf_rel_intro es et trs trt EVR (LE trs trt TIR)

@[rocq_alias trinf_rel]
def trinf_rel (evr : event → event → Prop) :
    traceinf → traceinf → Prop :=
  paco2 (_trinf_rel evr) Bot2

theorem trinf_rel_inv (evr : event → event → Prop)
    (T1 T2 : traceinf) (H : trinf_rel evr T1 T2) :
    ∃ es et trs trt,
      T1 = Econsinf es trs ∧ T2 = Econsinf et trt ∧
      evr es et ∧ trinf_rel evr trs trt := by
  have HU := paco2_unfold (_trinf_rel evr) (trinf_rel_mon evr) Bot2 T1 T2 H
  cases HU with
  | trinf_rel_intro es et trs trt EVR TIR =>
      refine ⟨es, et, trs, trt, rfl, rfl, EVR, ?_⟩
      rcases TIR with TIR | BOT
      · exact TIR
      · exact BOT.elim

@[rocq_alias trinf_rel_refl]
theorem trinf_rel_refl (pm : ident → Option Int) (T : traceinf) :
    trinf_rel (ev_rel pm) T T := by
  let R : traceinf → traceinf → Prop := fun T1 T2 => T1 = T2
  have HR : R <2= trinf_rel (ev_rel pm) := by
    apply paco2_acc (_trinf_rel (ev_rel pm)) R Bot2
    intro rr INC CIH T1 T2 EQ
    subst T2
    rw [traceinf.eta T1]
    apply paco2_fold
    apply _trinf_rel.trinf_rel_intro
    · exact ClightPlus.ev_rel_refl pm _
    · right
      exact CIH _ _ rfl
  exact HR T T rfl

@[rocq_alias trinf_rel_app]
theorem trinf_rel_app (evr : event → event → Prop)
    (tr1 tr1' : trace) (tr2 tr2' : traceinf)
    (TR1 : tr_rel evr tr1 tr1') (TR2 : trinf_rel evr tr2 tr2') :
    trinf_rel evr (tr1 *** tr2) (tr1' *** tr2') := by
  induction TR1 with
  | nil => exact TR2
  | cons EVR _ IH =>
      apply paco2_fold
      exact _trinf_rel.trinf_rel_intro _ _ _ _ EVR (Or.inl IH)

@[rocq_alias trinf_rel_div_l]
theorem trinf_rel_div_l (evr : event → event → Prop)
    (t : traceinf) (t1 : trace) (t2 : traceinf)
    (TRREL : trinf_rel evr (t1 *** t2) t) :
    ∃ t1' t2', t = t1' *** t2' ∧
      tr_rel evr t1 t1' ∧ trinf_rel evr t2 t2' := by
  induction t1 generalizing t with
  | nil => exact ⟨E0, t, (E0_left_inf t).symm, .nil, TRREL⟩
  | cons hd tl IH =>
      rcases trinf_rel_inv evr _ _ TRREL with
        ⟨es, et, trs, trt, HS, HT, HEV, HTAIL⟩
      change Econsinf hd (tl *** t2) = Econsinf es trs at HS
      rcases Econsinf_injective HS with ⟨HES, HTRS⟩
      subst es
      subst trs
      rcases IH trt HTAIL with ⟨t1', t2', EQ, REL1, REL2⟩
      refine ⟨et :: t1', t2', ?_, .cons HEV REL1, REL2⟩
      calc
        t = Econsinf et trt := HT
        _ = Econsinf et (t1' *** t2') := congrArg (Econsinf et) EQ
        _ = (et :: t1') *** t2' := rfl

@[rocq_alias trinf_rel_div_r]
theorem trinf_rel_div_r (evr : event → event → Prop)
    (t : traceinf) (t1' : trace) (t2' : traceinf)
    (TRREL : trinf_rel evr t (t1' *** t2')) :
    ∃ t1 t2, t = t1 *** t2 ∧
      tr_rel evr t1 t1' ∧ trinf_rel evr t2 t2' := by
  induction t1' generalizing t with
  | nil => exact ⟨E0, t, (E0_left_inf t).symm, .nil, TRREL⟩
  | cons hd tl IH =>
      rcases trinf_rel_inv evr _ _ TRREL with
        ⟨es, et, trs, trt, HS, HT, HEV, HTAIL⟩
      change Econsinf hd (tl *** t2') = Econsinf et trt at HT
      rcases Econsinf_injective HT with ⟨HET, HTRT⟩
      subst et
      subst trt
      rcases IH trs HTAIL with ⟨t1, t2, EQ, REL1, REL2⟩
      refine ⟨es :: t1, t2, ?_, .cons HEV REL1, REL2⟩
      calc
        t = Econsinf es trs := HS
        _ = Econsinf es (t1 *** t2) := congrArg (Econsinf es) EQ
        _ = (es :: t1) *** t2 := rfl

@[rocq_alias pimap]
abbrev pimap := ident → Option Int

@[rocq_alias pimap']
abbrev pimap' := Option pimap

@[rocq_alias behav_rel]
def behav_rel (pm : pimap) : program_behavior → program_behavior → Prop
  | Terminates t1 i1, Terminates t2 i2 => tr_rel (ev_rel pm) t1 t2 ∧ i1 = i2
  | Partial_terminates t1, Partial_terminates t2 => tr_rel (ev_rel pm) t1 t2
  | Diverges t1, Diverges t2 => tr_rel (ev_rel pm) t1 t2
  | Reacts t1, Reacts t2 => trinf_rel (ev_rel pm) t1 t2
  | Goes_wrong t1, Goes_wrong t2 => tr_rel (ev_rel pm) t1 t2
  | _, _ => False

@[rocq_alias behav_rel_refl]
theorem behav_rel_refl (pm : pimap) (beh : program_behavior) :
    behav_rel pm beh beh := by
  cases beh with
  | Terminates t r =>
      exact ⟨ClightPlus.tr_rel_refl _ (ClightPlus.ev_rel_refl pm) t, rfl⟩
  | Partial_terminates t | Diverges t | Goes_wrong t =>
      exact ClightPlus.tr_rel_refl _ (ClightPlus.ev_rel_refl pm) t
  | Reacts T => exact trinf_rel_refl pm T

@[rocq_alias program_observation]
abbrev program_observation := pimap' × program_behavior

@[rocq_alias behavior_improves]
def behavior_improves (pm : pimap) (beh1 beh2 : program_behavior) : Prop :=
  behav_rel pm beh1 beh2 ∨
  (∃ t t', beh1 = Goes_wrong t ∧ tr_rel (ev_rel pm) t t' ∧
    behavior_prefix t' beh2) ∨
  (∃ t' t, beh2 = Partial_terminates t' ∧ tr_rel (ev_rel pm) t t' ∧
    behavior_prefix t beh1)

@[rocq_alias gm_improves']
def gm_improves' : pimap' → pimap' → Prop
  | some pim1, some pim2 => Simulation.gm_improves pim1 pim2
  | _, none => True
  | none, some _ => False

@[rocq_alias observation_improves]
def observation_improves (obs1 obs2 : program_observation) : Prop :=
  (match obs2.1 with
   | some pim2 => behavior_improves pim2 obs1.2 obs2.2
   | none => True) ∧ gm_improves' obs1.1 obs2.1

@[rocq_alias observation_improves_refl]
theorem observation_improves_refl (obs : program_observation) :
    observation_improves obs obs := by
  rcases obs with ⟨pm, beh⟩
  cases pm with
  | none =>
      exact ⟨True.intro, True.intro⟩
  | some pm =>
      constructor
      · exact Or.inl (behav_rel_refl pm beh)
      · intro id z H
        exact H

@[rocq_alias prefix_tr_rel]
theorem prefix_tr_rel (pim : pimap) (beh1 beh2 : program_behavior)
    (t : trace) (BREL : behav_rel pim beh1 beh2)
    (PREF : behavior_prefix t beh1) :
    ∃ t', tr_rel (ev_rel pim) t t' ∧ behavior_prefix t' beh2 := by
  rcases PREF with ⟨tail, EQ⟩
  subst beh1
  cases tail with
  | Terminates t2 r =>
      cases beh2 with
      | Terminates t3 r3 =>
          change tr_rel (ev_rel pim) (t ** t2) t3 ∧ r = r3 at BREL
          rcases BREL with ⟨REL, RET⟩
          rcases Simulation.tr_rel_div_l (ev_rel pim) t3 t t2 REL with
            ⟨t1', t2', EQ, REL1, REL2⟩
          subst t3
          exact ⟨t1', REL1, ⟨Terminates t2' r3, rfl⟩⟩
      | Partial_terminates _ => exact BREL.elim
      | Diverges _ => exact BREL.elim
      | Reacts _ => exact BREL.elim
      | Goes_wrong _ => exact BREL.elim
  | Partial_terminates t2 =>
      cases beh2 with
      | Terminates _ _ => exact BREL.elim
      | Partial_terminates t3 =>
          change tr_rel (ev_rel pim) (t ** t2) t3 at BREL
          rcases Simulation.tr_rel_div_l (ev_rel pim) t3 t t2 BREL with
            ⟨t1', t2', EQ, REL1, REL2⟩
          subst t3
          exact ⟨t1', REL1, ⟨Partial_terminates t2', rfl⟩⟩
      | Diverges _ => exact BREL.elim
      | Reacts _ => exact BREL.elim
      | Goes_wrong _ => exact BREL.elim
  | Diverges t2 =>
      cases beh2 with
      | Terminates _ _ => exact BREL.elim
      | Partial_terminates _ => exact BREL.elim
      | Diverges t3 =>
          change tr_rel (ev_rel pim) (t ** t2) t3 at BREL
          rcases Simulation.tr_rel_div_l (ev_rel pim) t3 t t2 BREL with
            ⟨t1', t2', EQ, REL1, REL2⟩
          subst t3
          exact ⟨t1', REL1, ⟨Diverges t2', rfl⟩⟩
      | Reacts _ => exact BREL.elim
      | Goes_wrong _ => exact BREL.elim
  | Reacts T2 =>
      cases beh2 with
      | Terminates _ _ => exact BREL.elim
      | Partial_terminates _ => exact BREL.elim
      | Diverges _ => exact BREL.elim
      | Reacts T3 =>
          change trinf_rel (ev_rel pim) (t *** T2) T3 at BREL
          rcases trinf_rel_div_l (ev_rel pim) T3 t T2 BREL with
            ⟨t1', T2', EQ, REL1, REL2⟩
          subst T3
          exact ⟨t1', REL1, ⟨Reacts T2', rfl⟩⟩
      | Goes_wrong _ => exact BREL.elim
  | Goes_wrong t2 =>
      cases beh2 with
      | Terminates _ _ => exact BREL.elim
      | Partial_terminates _ => exact BREL.elim
      | Diverges _ => exact BREL.elim
      | Reacts _ => exact BREL.elim
      | Goes_wrong t3 =>
          change tr_rel (ev_rel pim) (t ** t2) t3 at BREL
          rcases Simulation.tr_rel_div_l (ev_rel pim) t3 t t2 BREL with
            ⟨t1', t2', EQ, REL1, REL2⟩
          subst t3
          exact ⟨t1', REL1, ⟨Goes_wrong t2', rfl⟩⟩

@[rocq_alias prefix_tr_rel_r]
theorem prefix_tr_rel_r (pim : pimap) (beh1 beh2 : program_behavior)
    (t' : trace) (BREL : behav_rel pim beh1 beh2)
    (PREF : behavior_prefix t' beh2) :
    ∃ t, tr_rel (ev_rel pim) t t' ∧ behavior_prefix t beh1 := by
  rcases PREF with ⟨tail, EQ⟩
  subst beh2
  cases tail with
  | Terminates t2 r =>
      cases beh1 with
      | Terminates t3 r3 =>
          change tr_rel (ev_rel pim) t3 (t' ** t2) ∧ r3 = r at BREL
          rcases BREL with ⟨REL, RET⟩
          rcases Simulation.tr_rel_div_r (ev_rel pim) t3 t' t2 REL with
            ⟨t1, t2', EQ, REL1, REL2⟩
          subst t3
          exact ⟨t1, REL1, ⟨Terminates t2' r3, rfl⟩⟩
      | Partial_terminates _ => exact BREL.elim
      | Diverges _ => exact BREL.elim
      | Reacts _ => exact BREL.elim
      | Goes_wrong _ => exact BREL.elim
  | Partial_terminates t2 =>
      cases beh1 with
      | Terminates _ _ => exact BREL.elim
      | Partial_terminates t3 =>
          change tr_rel (ev_rel pim) t3 (t' ** t2) at BREL
          rcases Simulation.tr_rel_div_r (ev_rel pim) t3 t' t2 BREL with
            ⟨t1, t2', EQ, REL1, REL2⟩
          subst t3
          exact ⟨t1, REL1, ⟨Partial_terminates t2', rfl⟩⟩
      | Diverges _ => exact BREL.elim
      | Reacts _ => exact BREL.elim
      | Goes_wrong _ => exact BREL.elim
  | Diverges t2 =>
      cases beh1 with
      | Terminates _ _ => exact BREL.elim
      | Partial_terminates _ => exact BREL.elim
      | Diverges t3 =>
          change tr_rel (ev_rel pim) t3 (t' ** t2) at BREL
          rcases Simulation.tr_rel_div_r (ev_rel pim) t3 t' t2 BREL with
            ⟨t1, t2', EQ, REL1, REL2⟩
          subst t3
          exact ⟨t1, REL1, ⟨Diverges t2', rfl⟩⟩
      | Reacts _ => exact BREL.elim
      | Goes_wrong _ => exact BREL.elim
  | Reacts T2 =>
      cases beh1 with
      | Terminates _ _ => exact BREL.elim
      | Partial_terminates _ => exact BREL.elim
      | Diverges _ => exact BREL.elim
      | Reacts T3 =>
          change trinf_rel (ev_rel pim) T3 (t' *** T2) at BREL
          rcases trinf_rel_div_r (ev_rel pim) T3 t' T2 BREL with
            ⟨t1, T2', EQ, REL1, REL2⟩
          subst T3
          exact ⟨t1, REL1, ⟨Reacts T2', rfl⟩⟩
      | Goes_wrong _ => exact BREL.elim
  | Goes_wrong t2 =>
      cases beh1 with
      | Terminates _ _ => exact BREL.elim
      | Partial_terminates _ => exact BREL.elim
      | Diverges _ => exact BREL.elim
      | Reacts _ => exact BREL.elim
      | Goes_wrong t3 =>
          change tr_rel (ev_rel pim) t3 (t' ** t2) at BREL
          rcases Simulation.tr_rel_div_r (ev_rel pim) t3 t' t2 BREL with
            ⟨t1, t2', EQ, REL1, REL2⟩
          subst t3
          exact ⟨t1, REL1, ⟨Goes_wrong t2', rfl⟩⟩

@[rocq_alias evval_rel_trans]
theorem evval_rel_trans
    (pm1 pm2 : pimap) (ev1 ev2 ev3 : eventval)
    (IMP : Simulation.gm_improves pm1 pm2)
    (EV1 : evval_rel pm1 ev1 ev2) (EV2 : evval_rel pm2 ev2 ev3) :
    evval_rel pm2 ev1 ev3 := by
  cases ev1 with
  | EVint i =>
      change EVint i = ev2 at EV1
      subst ev2
      exact EV2
  | EVlong i =>
      change EVlong i = ev2 at EV1
      subst ev2
      exact EV2
  | EVfloat f =>
      change EVfloat f = ev2 at EV1
      subst ev2
      exact EV2
  | EVsingle f =>
      change EVsingle f = ev2 at EV1
      subst ev2
      exact EV2
  | EVptr_global id ofs =>
      cases ev2 with
      | EVfloat f =>
          change EVptr_global id ofs = EVfloat f at EV1
          contradiction
      | EVsingle f =>
          change EVptr_global id ofs = EVsingle f at EV1
          contradiction
      | EVptr_global id' ofs' =>
          change EVptr_global id ofs = EVptr_global id' ofs' at EV1
          injection EV1 with HID HOFS
          subst id'
          subst ofs'
          exact EV2
      | EVint i =>
          change Archi.ptr64 = false ∧
            to_int_ev id ofs pm1 = some (Vint i) at EV1
          rcases EV1 with ⟨SF, TOINT⟩
          cases ev3 with
          | EVint i' =>
              change EVint i = EVint i' at EV2
              injection EV2 with HI
              subst i'
              change Archi.ptr64 = false ∧
                to_int_ev id ofs pm2 = some (Vint i)
              refine ⟨SF, ?_⟩
              unfold to_int_ev at TOINT ⊢
              cases HMAP : pm1 id with
              | none =>
                  rw [HMAP] at TOINT
                  contradiction
              | some z =>
                  have HMAP2 : pm2 id = some z := IMP id z HMAP
                  rw [HMAP] at TOINT
                  rw [HMAP2]
                  exact TOINT
          | EVlong i' =>
              change EVint i = EVlong i' at EV2
              contradiction
          | EVfloat f =>
              change EVint i = EVfloat f at EV2
              contradiction
          | EVsingle f =>
              change EVint i = EVsingle f at EV2
              contradiction
          | EVptr_global id' ofs' =>
              change EVint i = EVptr_global id' ofs' at EV2
              contradiction
      | EVlong i =>
          change Archi.ptr64 = true ∧
            to_int_ev id ofs pm1 = some (Vlong i) at EV1
          rcases EV1 with ⟨SF, TOINT⟩
          cases ev3 with
          | EVlong i' =>
              change EVlong i = EVlong i' at EV2
              injection EV2 with HI
              subst i'
              change Archi.ptr64 = true ∧
                to_int_ev id ofs pm2 = some (Vlong i)
              refine ⟨SF, ?_⟩
              unfold to_int_ev at TOINT ⊢
              cases HMAP : pm1 id with
              | none =>
                  rw [HMAP] at TOINT
                  contradiction
              | some z =>
                  have HMAP2 : pm2 id = some z := IMP id z HMAP
                  rw [HMAP] at TOINT
                  rw [HMAP2]
                  exact TOINT
          | EVint i' =>
              change EVlong i = EVint i' at EV2
              contradiction
          | EVfloat f =>
              change EVlong i = EVfloat f at EV2
              contradiction
          | EVsingle f =>
              change EVlong i = EVsingle f at EV2
              contradiction
          | EVptr_global id' ofs' =>
              change EVlong i = EVptr_global id' ofs' at EV2
              contradiction

@[rocq_alias evval_rel_list_trans]
theorem evval_rel_list_trans
    (pm1 pm2 : pimap) (ev1 ev2 ev3 : List eventval)
    (IMP : Simulation.gm_improves pm1 pm2)
    (EV1 : List.Forall₂ (evval_rel pm1) ev1 ev2)
    (EV2 : List.Forall₂ (evval_rel pm2) ev2 ev3) :
    List.Forall₂ (evval_rel pm2) ev1 ev3 := by
  induction EV1 generalizing ev3 with
  | nil =>
      cases EV2
      exact .nil
  | cons HEAD TAIL IH =>
      cases EV2 with
      | cons HEAD2 TAIL2 =>
          exact .cons (evval_rel_trans pm1 pm2 _ _ _ IMP HEAD HEAD2)
            (IH _ TAIL2)

@[rocq_alias ev_rel_trans]
theorem ev_rel_trans
    (pm1 pm2 : pimap) (ev1 ev2 ev3 : event)
    (IMP : Simulation.gm_improves pm1 pm2)
    (EV1 : ev_rel pm1 ev1 ev2) (EV2 : ev_rel pm2 ev2 ev3) :
    ev_rel pm2 ev1 ev3 := by
  cases ev1 with
  | Event_pterm =>
      change Event_pterm = ev2 at EV1
      subst ev2
      exact EV2
  | Event_syscall name1 args1 res1 =>
      cases ev2 with
      | Event_pterm =>
          change Event_syscall name1 args1 res1 = Event_pterm at EV1
          contradiction
      | Event_vload chunk2 id2 ofs2 res2 =>
          change Event_syscall name1 args1 res1 =
            Event_vload chunk2 id2 ofs2 res2 at EV1
          contradiction
      | Event_vstore chunk2 id2 ofs2 arg2 =>
          change Event_syscall name1 args1 res1 =
            Event_vstore chunk2 id2 ofs2 arg2 at EV1
          contradiction
      | Event_annot text2 args2 =>
          change Event_syscall name1 args1 res1 = Event_annot text2 args2 at EV1
          contradiction
      | Event_syscall name2 args2 res2 =>
          change name1 = name2 ∧
            List.Forall₂ (evval_rel pm1) args1 args2 ∧
            evval_rel pm1 res1 res2 at EV1
          rcases EV1 with ⟨rfl, ARGS1, RES1⟩
          cases ev3 with
          | Event_pterm =>
              change Event_syscall name1 args2 res2 = Event_pterm at EV2
              contradiction
          | Event_vload chunk3 id3 ofs3 res3 =>
              change Event_syscall name1 args2 res2 =
                Event_vload chunk3 id3 ofs3 res3 at EV2
              contradiction
          | Event_vstore chunk3 id3 ofs3 arg3 =>
              change Event_syscall name1 args2 res2 =
                Event_vstore chunk3 id3 ofs3 arg3 at EV2
              contradiction
          | Event_annot text3 args3 =>
              change Event_syscall name1 args2 res2 = Event_annot text3 args3 at EV2
              contradiction
          | Event_syscall name3 args3 res3 =>
              change name1 = name3 ∧
                List.Forall₂ (evval_rel pm2) args2 args3 ∧
                evval_rel pm2 res2 res3 at EV2
              rcases EV2 with ⟨rfl, ARGS2, RES2⟩
              change name1 = name1 ∧
                List.Forall₂ (evval_rel pm2) args1 args3 ∧
                evval_rel pm2 res1 res3
              exact ⟨rfl,
                evval_rel_list_trans pm1 pm2 _ _ _ IMP ARGS1 ARGS2,
                evval_rel_trans pm1 pm2 _ _ _ IMP RES1 RES2⟩
  | Event_vload chunk1 id1 ofs1 res1 =>
      cases ev2 with
      | Event_pterm =>
          change Event_vload chunk1 id1 ofs1 res1 = Event_pterm at EV1
          contradiction
      | Event_syscall name2 args2 res2 =>
          change Event_vload chunk1 id1 ofs1 res1 =
            Event_syscall name2 args2 res2 at EV1
          contradiction
      | Event_vstore chunk2 id2 ofs2 arg2 =>
          change Event_vload chunk1 id1 ofs1 res1 =
            Event_vstore chunk2 id2 ofs2 arg2 at EV1
          contradiction
      | Event_annot text2 args2 =>
          change Event_vload chunk1 id1 ofs1 res1 = Event_annot text2 args2 at EV1
          contradiction
      | Event_vload chunk2 id2 ofs2 res2 =>
          change chunk1 = chunk2 ∧ id1 = id2 ∧ ofs1 = ofs2 ∧
            evval_rel pm1 res1 res2 at EV1
          rcases EV1 with ⟨rfl, rfl, rfl, RES1⟩
          cases ev3 with
          | Event_pterm =>
              change Event_vload chunk1 id1 ofs1 res2 = Event_pterm at EV2
              contradiction
          | Event_syscall name3 args3 res3 =>
              change Event_vload chunk1 id1 ofs1 res2 =
                Event_syscall name3 args3 res3 at EV2
              contradiction
          | Event_vstore chunk3 id3 ofs3 arg3 =>
              change Event_vload chunk1 id1 ofs1 res2 =
                Event_vstore chunk3 id3 ofs3 arg3 at EV2
              contradiction
          | Event_annot text3 args3 =>
              change Event_vload chunk1 id1 ofs1 res2 = Event_annot text3 args3 at EV2
              contradiction
          | Event_vload chunk3 id3 ofs3 res3 =>
              change chunk1 = chunk3 ∧ id1 = id3 ∧ ofs1 = ofs3 ∧
                evval_rel pm2 res2 res3 at EV2
              rcases EV2 with ⟨rfl, rfl, rfl, RES2⟩
              change chunk1 = chunk1 ∧ id1 = id1 ∧ ofs1 = ofs1 ∧
                evval_rel pm2 res1 res3
              exact ⟨rfl, rfl, rfl,
                evval_rel_trans pm1 pm2 _ _ _ IMP RES1 RES2⟩
  | Event_vstore chunk1 id1 ofs1 arg1 =>
      cases ev2 with
      | Event_pterm =>
          change Event_vstore chunk1 id1 ofs1 arg1 = Event_pterm at EV1
          contradiction
      | Event_syscall name2 args2 res2 =>
          change Event_vstore chunk1 id1 ofs1 arg1 =
            Event_syscall name2 args2 res2 at EV1
          contradiction
      | Event_vload chunk2 id2 ofs2 res2 =>
          change Event_vstore chunk1 id1 ofs1 arg1 =
            Event_vload chunk2 id2 ofs2 res2 at EV1
          contradiction
      | Event_annot text2 args2 =>
          change Event_vstore chunk1 id1 ofs1 arg1 = Event_annot text2 args2 at EV1
          contradiction
      | Event_vstore chunk2 id2 ofs2 arg2 =>
          change chunk1 = chunk2 ∧ id1 = id2 ∧ ofs1 = ofs2 ∧
            evval_rel pm1 arg1 arg2 at EV1
          rcases EV1 with ⟨rfl, rfl, rfl, ARG1⟩
          cases ev3 with
          | Event_pterm =>
              change Event_vstore chunk1 id1 ofs1 arg2 = Event_pterm at EV2
              contradiction
          | Event_syscall name3 args3 res3 =>
              change Event_vstore chunk1 id1 ofs1 arg2 =
                Event_syscall name3 args3 res3 at EV2
              contradiction
          | Event_vload chunk3 id3 ofs3 res3 =>
              change Event_vstore chunk1 id1 ofs1 arg2 =
                Event_vload chunk3 id3 ofs3 res3 at EV2
              contradiction
          | Event_annot text3 args3 =>
              change Event_vstore chunk1 id1 ofs1 arg2 = Event_annot text3 args3 at EV2
              contradiction
          | Event_vstore chunk3 id3 ofs3 arg3 =>
              change chunk1 = chunk3 ∧ id1 = id3 ∧ ofs1 = ofs3 ∧
                evval_rel pm2 arg2 arg3 at EV2
              rcases EV2 with ⟨rfl, rfl, rfl, ARG2⟩
              change chunk1 = chunk1 ∧ id1 = id1 ∧ ofs1 = ofs1 ∧
                evval_rel pm2 arg1 arg3
              exact ⟨rfl, rfl, rfl,
                evval_rel_trans pm1 pm2 _ _ _ IMP ARG1 ARG2⟩
  | Event_annot text1 args1 =>
      cases ev2 with
      | Event_pterm =>
          change Event_annot text1 args1 = Event_pterm at EV1
          contradiction
      | Event_syscall name2 args2 res2 =>
          change Event_annot text1 args1 = Event_syscall name2 args2 res2 at EV1
          contradiction
      | Event_vload chunk2 id2 ofs2 res2 =>
          change Event_annot text1 args1 = Event_vload chunk2 id2 ofs2 res2 at EV1
          contradiction
      | Event_vstore chunk2 id2 ofs2 arg2 =>
          change Event_annot text1 args1 = Event_vstore chunk2 id2 ofs2 arg2 at EV1
          contradiction
      | Event_annot text2 args2 =>
          change text1 = text2 ∧ List.Forall₂ (evval_rel pm1) args1 args2 at EV1
          rcases EV1 with ⟨rfl, ARGS1⟩
          cases ev3 with
          | Event_pterm =>
              change Event_annot text1 args2 = Event_pterm at EV2
              contradiction
          | Event_syscall name3 args3 res3 =>
              change Event_annot text1 args2 = Event_syscall name3 args3 res3 at EV2
              contradiction
          | Event_vload chunk3 id3 ofs3 res3 =>
              change Event_annot text1 args2 = Event_vload chunk3 id3 ofs3 res3 at EV2
              contradiction
          | Event_vstore chunk3 id3 ofs3 arg3 =>
              change Event_annot text1 args2 = Event_vstore chunk3 id3 ofs3 arg3 at EV2
              contradiction
          | Event_annot text3 args3 =>
              change text1 = text3 ∧
                List.Forall₂ (evval_rel pm2) args2 args3 at EV2
              rcases EV2 with ⟨rfl, ARGS2⟩
              change text1 = text1 ∧ List.Forall₂ (evval_rel pm2) args1 args3
              exact ⟨rfl, evval_rel_list_trans pm1 pm2 _ _ _ IMP ARGS1 ARGS2⟩

@[rocq_alias tr_rel_trans]
theorem tr_rel_trans
    (pm1 pm2 : pimap) (ev1 ev2 ev3 : trace)
    (IMP : Simulation.gm_improves pm1 pm2)
    (TR1 : tr_rel (ev_rel pm1) ev1 ev2)
    (TR2 : tr_rel (ev_rel pm2) ev2 ev3) :
    tr_rel (ev_rel pm2) ev1 ev3 := by
  induction TR1 generalizing ev3 with
  | nil =>
      cases TR2
      exact .nil
  | cons HEAD TAIL IH =>
      cases TR2 with
      | cons HEAD2 TAIL2 =>
          exact .cons (ev_rel_trans pm1 pm2 _ _ _ IMP HEAD HEAD2)
            (IH _ TAIL2)

@[rocq_alias tr_rel_trans']
theorem tr_rel_trans' (pm : pimap) (ev1 ev2 ev3 : trace)
    (TR1 : tr_rel (ev_rel pm) ev1 ev2)
    (TR2 : tr_rel (ev_rel pm) ev2 ev3) :
    tr_rel (ev_rel pm) ev1 ev3 := by
  apply tr_rel_trans pm pm ev1 ev2 ev3
  · intro id z H
    exact H
  · exact TR1
  · exact TR2

@[rocq_alias trinf_rel_trans]
theorem trinf_rel_trans
    (pm1 pm2 : pimap) (ev1 ev2 ev3 : traceinf)
    (IMP : Simulation.gm_improves pm1 pm2)
    (TR1 : trinf_rel (ev_rel pm1) ev1 ev2)
    (TR2 : trinf_rel (ev_rel pm2) ev2 ev3) :
    trinf_rel (ev_rel pm2) ev1 ev3 := by
  let R : traceinf → traceinf → Prop := fun T1 T3 =>
    ∃ T2, trinf_rel (ev_rel pm1) T1 T2 ∧
      trinf_rel (ev_rel pm2) T2 T3
  have HR : R <2= trinf_rel (ev_rel pm2) := by
    apply paco2_acc (_trinf_rel (ev_rel pm2)) R Bot2
    intro rr INC CIH T1 T3 HREL
    rcases HREL with ⟨T2, H12, H23⟩
    rcases trinf_rel_inv (ev_rel pm1) T1 T2 H12 with
      ⟨e1, e2, tl1, tl2, HT1, HT2, HE12, HT12⟩
    rcases trinf_rel_inv (ev_rel pm2) T2 T3 H23 with
      ⟨e2', e3, tl2', tl3, HT2', HT3, HE23, HT23⟩
    have HMID : e2 = e2' ∧ tl2 = tl2' :=
      Econsinf_injective (HT2.symm.trans HT2')
    rcases HMID with ⟨HEQ, HTEQ⟩
    subst e2'
    subst tl2'
    subst T1
    subst T3
    apply paco2_fold
    apply _trinf_rel.trinf_rel_intro
    · exact ev_rel_trans pm1 pm2 e1 e2 e3 IMP HE12 HE23
    · right
      exact CIH tl1 tl3 ⟨tl2, HT12, HT23⟩
  exact HR ev1 ev3 ⟨ev2, TR1, TR2⟩

@[rocq_alias observation_improves_trans]
theorem observation_improves_trans
    (obs1 obs2 obs3 : program_observation)
    (H12 : observation_improves obs1 obs2)
    (H23 : observation_improves obs2 obs3) :
    observation_improves obs1 obs3 := by
  rcases obs1 with ⟨pm1, beh1⟩
  rcases obs2 with ⟨pm2, beh2⟩
  rcases obs3 with ⟨pm3, beh3⟩
  rcases H12 with ⟨B12, G12⟩
  rcases H23 with ⟨B23, G23⟩
  constructor
  · cases pm3 with
    | none =>
        exact True.intro
    | some pm3 =>
        cases pm2 with
        | none => exact G23.elim
        | some pm2 =>
            cases pm1 with
            | none => exact G12.elim
            | some pm1 =>
                change behavior_improves pm2 beh1 beh2 at B12
                change behavior_improves pm3 beh2 beh3 at B23
                change Simulation.gm_improves pm1 pm2 at G12
                change Simulation.gm_improves pm2 pm3 at G23
                have DIRECT : ∀ beh1 beh2 beh3,
                    behav_rel pm2 beh1 beh2 →
                    behav_rel pm3 beh2 beh3 →
                    behav_rel pm3 beh1 beh3 := by
                  intro b1 b2 b3 R12 R23
                  cases b1 with
                  | Terminates t1 r1 =>
                      cases b2 with
                      | Terminates t2 r2 =>
                          cases b3 with
                          | Terminates t3 r3 =>
                              change tr_rel (ev_rel pm2) t1 t2 ∧ r1 = r2 at R12
                              change tr_rel (ev_rel pm3) t2 t3 ∧ r2 = r3 at R23
                              exact ⟨tr_rel_trans pm2 pm3 t1 t2 t3 G23
                                R12.1 R23.1, R12.2.trans R23.2⟩
                          | Partial_terminates _ => exact R23.elim
                          | Diverges _ => exact R23.elim
                          | Reacts _ => exact R23.elim
                          | Goes_wrong _ => exact R23.elim
                      | Partial_terminates _ => exact R12.elim
                      | Diverges _ => exact R12.elim
                      | Reacts _ => exact R12.elim
                      | Goes_wrong _ => exact R12.elim
                  | Partial_terminates t1 =>
                      cases b2 with
                      | Terminates _ _ => exact R12.elim
                      | Partial_terminates t2 =>
                          cases b3 with
                          | Terminates _ _ => exact R23.elim
                          | Partial_terminates t3 =>
                              exact tr_rel_trans pm2 pm3 t1 t2 t3 G23 R12 R23
                          | Diverges _ => exact R23.elim
                          | Reacts _ => exact R23.elim
                          | Goes_wrong _ => exact R23.elim
                      | Diverges _ => exact R12.elim
                      | Reacts _ => exact R12.elim
                      | Goes_wrong _ => exact R12.elim
                  | Diverges t1 =>
                      cases b2 with
                      | Terminates _ _ => exact R12.elim
                      | Partial_terminates _ => exact R12.elim
                      | Diverges t2 =>
                          cases b3 with
                          | Terminates _ _ => exact R23.elim
                          | Partial_terminates _ => exact R23.elim
                          | Diverges t3 =>
                              exact tr_rel_trans pm2 pm3 t1 t2 t3 G23 R12 R23
                          | Reacts _ => exact R23.elim
                          | Goes_wrong _ => exact R23.elim
                      | Reacts _ => exact R12.elim
                      | Goes_wrong _ => exact R12.elim
                  | Reacts T1 =>
                      cases b2 with
                      | Terminates _ _ => exact R12.elim
                      | Partial_terminates _ => exact R12.elim
                      | Diverges _ => exact R12.elim
                      | Reacts T2 =>
                          cases b3 with
                          | Terminates _ _ => exact R23.elim
                          | Partial_terminates _ => exact R23.elim
                          | Diverges _ => exact R23.elim
                          | Reacts T3 =>
                              exact trinf_rel_trans pm2 pm3 T1 T2 T3 G23 R12 R23
                          | Goes_wrong _ => exact R23.elim
                      | Goes_wrong _ => exact R12.elim
                  | Goes_wrong t1 =>
                      cases b2 with
                      | Terminates _ _ => exact R12.elim
                      | Partial_terminates _ => exact R12.elim
                      | Diverges _ => exact R12.elim
                      | Reacts _ => exact R12.elim
                      | Goes_wrong t2 =>
                          cases b3 with
                          | Terminates _ _ => exact R23.elim
                          | Partial_terminates _ => exact R23.elim
                          | Diverges _ => exact R23.elim
                          | Reacts _ => exact R23.elim
                          | Goes_wrong t3 =>
                              exact tr_rel_trans pm2 pm3 t1 t2 t3 G23 R12 R23
                have FINITE_PREFIX : ∀ (t1 t2 t1' t2' : trace),
                    t1 ** t1' = t2 ** t2' →
                    trace_prefix t1 t2 ∨ trace_prefix t2 t1 := by
                  intro t1 t2 t1' t2' EQ
                  have P1 : t1 <+: t1 ** t1' := by
                    simpa only [Eapp] using List.prefix_append t1 t1'
                  have P2 : t2 <+: t1 ** t1' := ⟨t2', by
                    simpa only [Eapp] using EQ.symm⟩
                  rcases List.prefix_or_prefix_of_prefix P1 P2 with P12 | P21
                  · rcases P12 with ⟨tl, HTL⟩
                    exact Or.inl ⟨tl, by simpa only [Eapp] using HTL.symm⟩
                  · rcases P21 with ⟨tl, HTL⟩
                    exact Or.inr ⟨tl, by simpa only [Eapp] using HTL.symm⟩
                have INFINITE_PREFIX : ∀ (t1 t2 : trace)
                    (T1 T2 : traceinf),
                    t1 *** T1 = t2 *** T2 →
                    trace_prefix t1 t2 ∨ trace_prefix t2 t1 := by
                  intro t1
                  induction t1 with
                  | nil =>
                      intro t2 T1 T2 EQ
                      exact Or.inl ⟨t2, by simp only [Eapp, List.nil_append]⟩
                  | cons e1 t1 IH =>
                      intro t2 T1 T2 EQ
                      cases t2 with
                      | nil =>
                          exact Or.inr ⟨e1 :: t1, by
                            simp only [Eapp, List.nil_append]⟩
                      | cons e2 t2 =>
                          change Econsinf e1 (t1 *** T1) =
                            Econsinf e2 (t2 *** T2) at EQ
                          rcases Econsinf_injective EQ with ⟨HE, HT⟩
                          subst e2
                          rcases IH t2 T1 T2 HT with P12 | P21
                          · rcases P12 with ⟨tl, HTL⟩
                            subst t2
                            exact Or.inl ⟨tl, by
                              simp only [Eapp, List.cons_append]⟩
                          · rcases P21 with ⟨tl, HTL⟩
                            subst t1
                            exact Or.inr ⟨tl, by
                              simp only [Eapp, List.cons_append]⟩
                have PREFIX_COMPARE : ∀ (t1 t2 : trace)
                    (beh : program_behavior),
                    behavior_prefix t1 beh → behavior_prefix t2 beh →
                    trace_prefix t1 t2 ∨ trace_prefix t2 t1 := by
                  intro t1 t2 beh P1 P2
                  rcases P1 with ⟨tail1, EQ1⟩
                  rcases P2 with ⟨tail2, EQ2⟩
                  have EQ := EQ1.symm.trans EQ2
                  cases tail1 with
                  | Terminates tr1 r1 =>
                      cases tail2 with
                      | Terminates tr2 r2 =>
                          change Terminates (t1 ** tr1) r1 =
                            Terminates (t2 ** tr2) r2 at EQ
                          injection EQ with HTR HRET
                          exact FINITE_PREFIX t1 t2 tr1 tr2 HTR
                      | Partial_terminates _ => cases EQ
                      | Diverges _ => cases EQ
                      | Reacts _ => cases EQ
                      | Goes_wrong _ => cases EQ
                  | Partial_terminates tr1 =>
                      cases tail2 with
                      | Terminates _ _ => cases EQ
                      | Partial_terminates tr2 =>
                          change Partial_terminates (t1 ** tr1) =
                            Partial_terminates (t2 ** tr2) at EQ
                          injection EQ with HTR
                          exact FINITE_PREFIX t1 t2 tr1 tr2 HTR
                      | Diverges _ => cases EQ
                      | Reacts _ => cases EQ
                      | Goes_wrong _ => cases EQ
                  | Diverges tr1 =>
                      cases tail2 with
                      | Terminates _ _ => cases EQ
                      | Partial_terminates _ => cases EQ
                      | Diverges tr2 =>
                          change Diverges (t1 ** tr1) = Diverges (t2 ** tr2) at EQ
                          injection EQ with HTR
                          exact FINITE_PREFIX t1 t2 tr1 tr2 HTR
                      | Reacts _ => cases EQ
                      | Goes_wrong _ => cases EQ
                  | Reacts T1 =>
                      cases tail2 with
                      | Terminates _ _ => cases EQ
                      | Partial_terminates _ => cases EQ
                      | Diverges _ => cases EQ
                      | Reacts T2 =>
                          change Reacts (t1 *** T1) = Reacts (t2 *** T2) at EQ
                          injection EQ with HTR
                          exact INFINITE_PREFIX t1 t2 T1 T2 HTR
                      | Goes_wrong _ => cases EQ
                  | Goes_wrong tr1 =>
                      cases tail2 with
                      | Terminates _ _ => cases EQ
                      | Partial_terminates _ => cases EQ
                      | Diverges _ => cases EQ
                      | Reacts _ => cases EQ
                      | Goes_wrong tr2 =>
                          change Goes_wrong (t1 ** tr1) = Goes_wrong (t2 ** tr2) at EQ
                          injection EQ with HTR
                          exact FINITE_PREFIX t1 t2 tr1 tr2 HTR
                rcases B12 with D12 | W12 | P12
                · rcases B23 with D23 | W23 | P23
                  · exact Or.inl (DIRECT beh1 beh2 beh3 D12 D23)
                  · rcases W23 with ⟨t2, t3, HBEH2, REL23, PREF3⟩
                    subst beh2
                    cases beh1 with
                    | Terminates _ _ => exact D12.elim
                    | Partial_terminates _ => exact D12.elim
                    | Diverges _ => exact D12.elim
                    | Reacts _ => exact D12.elim
                    | Goes_wrong t1 =>
                        change tr_rel (ev_rel pm2) t1 t2 at D12
                        exact Or.inr (Or.inl ⟨t1, t3, rfl,
                          tr_rel_trans pm2 pm3 t1 t2 t3 G23 D12 REL23,
                          PREF3⟩)
                  · rcases P23 with ⟨t3, t2, HBEH3, REL23, PREF2⟩
                    rcases prefix_tr_rel_r pm2 beh1 beh2 t2 D12 PREF2 with
                      ⟨t1, REL12, PREF1⟩
                    exact Or.inr (Or.inr ⟨t3, t1, HBEH3,
                      tr_rel_trans pm2 pm3 t1 t2 t3 G23 REL12 REL23,
                      PREF1⟩)
                · rcases B23 with D23 | W23 | P23
                  · rcases W12 with ⟨t1, t2, HBEH1, REL12, PREF2⟩
                    rcases prefix_tr_rel pm3 beh2 beh3 t2 D23 PREF2 with
                      ⟨t3, REL23, PREF3⟩
                    exact Or.inr (Or.inl ⟨t1, t3, HBEH1,
                      tr_rel_trans pm2 pm3 t1 t2 t3 G23 REL12 REL23,
                      PREF3⟩)
                  · rcases W12 with
                      ⟨src, midPrefix, HBEH1, REL12, PREF2⟩
                    rcases W23 with
                      ⟨midWhole, tgtPrefix, HBEH2, REL23, PREF3⟩
                    subst beh1
                    subst beh2
                    rcases PREF2 with ⟨midTailBeh, HPREF2⟩
                    cases midTailBeh with
                    | Terminates _ _ => cases HPREF2
                    | Partial_terminates _ => cases HPREF2
                    | Diverges _ => cases HPREF2
                    | Reacts _ => cases HPREF2
                    | Goes_wrong midTail =>
                        change Goes_wrong midWhole =
                          Goes_wrong (midPrefix ** midTail) at HPREF2
                        injection HPREF2 with HMID
                        subst midWhole
                        rcases Simulation.tr_rel_div_l (ev_rel pm3)
                            tgtPrefix midPrefix midTail REL23 with
                          ⟨tgtHead, tgtTail, HTGT, RELHEAD, RELTAIL⟩
                        subst tgtPrefix
                        apply Or.inr
                        apply Or.inl
                        refine ⟨src, tgtHead, rfl,
                          tr_rel_trans pm2 pm3 src midPrefix tgtHead
                            G23 REL12 RELHEAD, ?_⟩
                        rcases PREF3 with ⟨tgtTailBeh, HPREF3⟩
                        refine ⟨behavior_app tgtTail tgtTailBeh, ?_⟩
                        rw [HPREF3]
                        exact behavior_app_assoc tgtHead tgtTail tgtTailBeh
                  · rcases W12 with
                      ⟨src, midWrong, HBEH1, REL12, PREFWRONG⟩
                    rcases P23 with
                      ⟨tgt, midPartial, HBEH3, REL23, PREFPARTIAL⟩
                    rcases PREFIX_COMPARE midWrong midPartial beh2
                        PREFWRONG PREFPARTIAL with PREFIX | PREFIX
                    · rcases PREFIX with ⟨midTail, HMID⟩
                      subst midPartial
                      rcases Simulation.tr_rel_div_l (ev_rel pm3)
                          tgt midWrong midTail REL23 with
                        ⟨tgtHead, tgtTail, HTGT, RELHEAD, RELTAIL⟩
                      subst tgt
                      apply Or.inr
                      apply Or.inl
                      refine ⟨src, tgtHead, HBEH1,
                        tr_rel_trans pm2 pm3 src midWrong tgtHead
                          G23 REL12 RELHEAD, ?_⟩
                      rw [HBEH3]
                      exact ⟨Partial_terminates tgtTail, rfl⟩
                    · rcases PREFIX with ⟨midTail, HMID⟩
                      subst midWrong
                      rcases Simulation.tr_rel_div_r (ev_rel pm2)
                          src midPartial midTail REL12 with
                        ⟨srcHead, srcTail, HSRC, RELHEAD, RELTAIL⟩
                      subst src
                      apply Or.inr
                      apply Or.inr
                      refine ⟨tgt, srcHead, HBEH3,
                        tr_rel_trans pm2 pm3 srcHead midPartial tgt
                          G23 RELHEAD REL23, ?_⟩
                      rw [HBEH1]
                      exact ⟨Goes_wrong srcTail, rfl⟩
                · rcases B23 with D23 | W23 | P23
                  · rcases P12 with ⟨t2, t1, HBEH2, REL12, PREF1⟩
                    subst beh2
                    cases beh3 with
                    | Terminates _ _ => exact D23.elim
                    | Partial_terminates t3 =>
                        change tr_rel (ev_rel pm3) t2 t3 at D23
                        exact Or.inr (Or.inr ⟨t3, t1, rfl,
                          tr_rel_trans pm2 pm3 t1 t2 t3 G23 REL12 D23,
                          PREF1⟩)
                    | Diverges _ => exact D23.elim
                    | Reacts _ => exact D23.elim
                    | Goes_wrong _ => exact D23.elim
                  · rcases P12 with ⟨t2, t1, HBEH2, REL12, PREF1⟩
                    rcases W23 with ⟨t2', t3, HBEH2', REL23, PREF3⟩
                    rw [HBEH2] at HBEH2'
                    cases HBEH2'
                  · rcases P12 with
                      ⟨midWhole, srcPrefix, HBEH2, REL12, PREF1⟩
                    rcases P23 with
                      ⟨tgt, midPrefix, HBEH3, REL23, PREF2⟩
                    rw [HBEH2] at PREF2
                    rcases PREF2 with ⟨midTailBeh, HPREF2⟩
                    cases midTailBeh with
                    | Terminates _ _ => cases HPREF2
                    | Partial_terminates midTail =>
                        change Partial_terminates midWhole =
                          Partial_terminates (midPrefix ** midTail) at HPREF2
                        injection HPREF2 with HMID
                        subst midWhole
                        rcases Simulation.tr_rel_div_r (ev_rel pm2)
                            srcPrefix midPrefix midTail REL12 with
                          ⟨srcHead, srcTail, HSRC, RELHEAD, RELTAIL⟩
                        subst srcPrefix
                        apply Or.inr
                        apply Or.inr
                        refine ⟨tgt, srcHead, HBEH3,
                          tr_rel_trans pm2 pm3 srcHead midPrefix tgt
                            G23 RELHEAD REL23, ?_⟩
                        rcases PREF1 with ⟨srcTailBeh, HPREF1⟩
                        refine ⟨behavior_app srcTail srcTailBeh, ?_⟩
                        calc
                          beh1 = behavior_app (srcHead ** srcTail) srcTailBeh :=
                            HPREF1
                          _ = behavior_app srcHead
                              (behavior_app srcTail srcTailBeh) :=
                            behavior_app_assoc srcHead srcTail srcTailBeh
                    | Diverges _ => cases HPREF2
                    | Reacts _ => cases HPREF2
                    | Goes_wrong _ => cases HPREF2
  · cases pm3 with
    | none =>
        cases pm1 <;> exact True.intro
    | some pm3 =>
        cases pm2 with
        | none => exact G23.elim
        | some pm2 =>
            cases pm1 with
            | none => exact G12.elim
            | some pm1 =>
                intro id z H
                exact G23 id z (G12 id z H)

@[rocq_alias observation_improves_bot]
theorem observation_improves_bot (pm1 pm2 : pimap')
    (beh : program_behavior) (IMP : gm_improves' pm1 pm2) :
    observation_improves (pm1, Goes_wrong E0) (pm2, beh) := by
  constructor
  · cases pm2 with
    | none => exact True.intro
    | some pm2 =>
        apply Or.inr
        apply Or.inl
        refine ⟨E0, E0, rfl, List.Forall₂.nil, ?_⟩
        exact ⟨beh, (behavior_app_E0 beh).symm⟩
  · exact IMP

@[rocq_alias observation_improves_app]
theorem observation_improves_app
    (pm1 pm2 : pimap) (beh1 beh2 : program_behavior)
    (t1 t2 : trace)
    (OIMP : observation_improves (some pm1, beh1) (some pm2, beh2))
    (TRREL : tr_rel (ev_rel pm2) t1 t2) :
    observation_improves
      (some pm1, behavior_app t1 beh1)
      (some pm2, behavior_app t2 beh2) := by
  change behavior_improves pm2 beh1 beh2 ∧
    Simulation.gm_improves pm1 pm2 at OIMP
  change behavior_improves pm2 (behavior_app t1 beh1)
      (behavior_app t2 beh2) ∧
    Simulation.gm_improves pm1 pm2
  rcases OIMP with ⟨OIMP, IMP⟩
  constructor
  · rcases OIMP with DIRECT | WRONG | PARTIAL
    · apply Or.inl
      cases beh1 with
      | Terminates tr1 r1 =>
          cases beh2 with
          | Terminates tr2 r2 =>
              change tr_rel (ev_rel pm2) tr1 tr2 ∧ r1 = r2 at DIRECT
              change tr_rel (ev_rel pm2) (t1 ** tr1) (t2 ** tr2) ∧ r1 = r2
              exact ⟨ClightPlus.tr_rel_app (ev_rel pm2)
                t1 t2 tr1 tr2 TRREL DIRECT.1, DIRECT.2⟩
          | Partial_terminates _ => exact DIRECT.elim
          | Diverges _ => exact DIRECT.elim
          | Reacts _ => exact DIRECT.elim
          | Goes_wrong _ => exact DIRECT.elim
      | Partial_terminates tr1 =>
          cases beh2 with
          | Terminates _ _ => exact DIRECT.elim
          | Partial_terminates tr2 =>
              change tr_rel (ev_rel pm2) tr1 tr2 at DIRECT
              exact ClightPlus.tr_rel_app (ev_rel pm2)
                t1 t2 tr1 tr2 TRREL DIRECT
          | Diverges _ => exact DIRECT.elim
          | Reacts _ => exact DIRECT.elim
          | Goes_wrong _ => exact DIRECT.elim
      | Diverges tr1 =>
          cases beh2 with
          | Terminates _ _ => exact DIRECT.elim
          | Partial_terminates _ => exact DIRECT.elim
          | Diverges tr2 =>
              change tr_rel (ev_rel pm2) tr1 tr2 at DIRECT
              exact ClightPlus.tr_rel_app (ev_rel pm2)
                t1 t2 tr1 tr2 TRREL DIRECT
          | Reacts _ => exact DIRECT.elim
          | Goes_wrong _ => exact DIRECT.elim
      | Reacts T1 =>
          cases beh2 with
          | Terminates _ _ => exact DIRECT.elim
          | Partial_terminates _ => exact DIRECT.elim
          | Diverges _ => exact DIRECT.elim
          | Reacts T2 =>
              change trinf_rel (ev_rel pm2) T1 T2 at DIRECT
              exact trinf_rel_app (ev_rel pm2) t1 t2 T1 T2 TRREL DIRECT
          | Goes_wrong _ => exact DIRECT.elim
      | Goes_wrong tr1 =>
          cases beh2 with
          | Terminates _ _ => exact DIRECT.elim
          | Partial_terminates _ => exact DIRECT.elim
          | Diverges _ => exact DIRECT.elim
          | Reacts _ => exact DIRECT.elim
          | Goes_wrong tr2 =>
              change tr_rel (ev_rel pm2) tr1 tr2 at DIRECT
              exact ClightPlus.tr_rel_app (ev_rel pm2)
                t1 t2 tr1 tr2 TRREL DIRECT
    · rcases WRONG with ⟨tr1, tr2, HBEH1, REL, PREF⟩
      subst beh1
      apply Or.inr
      apply Or.inl
      refine ⟨t1 ** tr1, t2 ** tr2, rfl,
        ClightPlus.tr_rel_app (ev_rel pm2)
          t1 t2 tr1 tr2 TRREL REL, ?_⟩
      rcases PREF with ⟨tail, HPREF⟩
      refine ⟨tail, ?_⟩
      calc
        behavior_app t2 beh2 = behavior_app t2 (behavior_app tr2 tail) :=
          congrArg (behavior_app t2) HPREF
        _ = behavior_app (t2 ** tr2) tail :=
          (behavior_app_assoc t2 tr2 tail).symm
    · rcases PARTIAL with ⟨tr2, tr1, HBEH2, REL, PREF⟩
      subst beh2
      apply Or.inr
      apply Or.inr
      refine ⟨t2 ** tr2, t1 ** tr1, rfl,
        ClightPlus.tr_rel_app (ev_rel pm2)
          t1 t2 tr1 tr2 TRREL REL, ?_⟩
      rcases PREF with ⟨tail, HPREF⟩
      refine ⟨tail, ?_⟩
      calc
        behavior_app t1 beh1 = behavior_app t1 (behavior_app tr1 tail) :=
          congrArg (behavior_app t1) HPREF
        _ = behavior_app (t1 ** tr1) tail :=
          (behavior_app_assoc t1 tr1 tail).symm
  · exact IMP

@[rocq_alias state_behaves]
inductive state_behaves (L : semantics) (s : L.state) : program_behavior → Prop where
  | state_terminates (t : trace) (s' : L.state) (r : int)
      (INTACT : trace_intact t) (STAR : Star L s t s')
      (FINAL : L.final_state s' r) : state_behaves L s (Terminates t r)
  | state_partial_terminates (t : trace) (s' : L.state)
      (STAR : Star L s t s') (PTERM : ¬ trace_intact t) :
      state_behaves L s (Partial_terminates (trace_cut_pterm t))
  | state_diverges (t : trace) (s' : L.state)
      (INTACT : trace_intact t) (STAR : Star L s t s')
      (SILENT : Forever_silent L s') : state_behaves L s (Diverges t)
  | state_reacts (T : traceinf) (REACTS : Forever_reactive L s T) :
      state_behaves L s (Reacts T)
  | state_goes_wrong (t : trace) (s' : L.state)
      (INTACT : trace_intact t) (STAR : Star L s t s')
      (STUCK : Nostep L s') (
        NOFINAL : ∀ r, ¬ L.final_state s' r) :
      state_behaves L s (Goes_wrong t)

@[rocq_alias program_observes]
inductive program_observes (L : semantics) : program_observation → Prop where
  | program_runs (s s' : L.state) (mp : pimap) (beh : program_behavior)
      (INIT : L.initial_state s) (CAPTURE : L.initial_capture s s')
      (PIMAP : L.initial_pimap s' = mp) (BEHAVES : state_behaves L s' beh) :
      program_observes L (some mp, beh)
  | program_goes_initially_wrong
      (NOINIT : ∀ s, ¬ L.initial_state s) :
      program_observes L (some (fun _ => none), Goes_wrong E0)
  | program_goes_initially_capture_wrong (s : L.state)
      (INIT : L.initial_state s)
      (NOCAPTURE : ∀ s', ¬ L.initial_capture s s') :
      program_observes L (none, Partial_terminates E0)

@[rocq_alias state_behaves_app]
theorem state_behaves_app (L : semantics) (s1 : L.state)
    (t : trace) (s2 : L.state) (beh : program_behavior)
    (INTACT : trace_intact t) (STAR : Star L s1 t s2)
    (BEH : state_behaves L s2 beh) :
    state_behaves L s1 (behavior_app t beh) := by
  cases BEH with
  | state_terminates t0 s' r INTACT0 STAR0 FINAL =>
      apply state_behaves.state_terminates (t ** t0) s' r
      · exact trace_intact_app t t0 INTACT INTACT0
      · exact star_trans L.step L.globalenv s1 t s2 STAR
          t0 s' (t ** t0) STAR0 rfl
      · exact FINAL
  | state_partial_terminates t0 s' STAR0 PTERM =>
      change state_behaves L s1
        (Partial_terminates (t ** trace_cut_pterm t0))
      rw [← trace_cut_pterm_intact_app t t0 INTACT]
      apply state_behaves.state_partial_terminates (t ** t0) s'
      · exact star_trans L.step L.globalenv s1 t s2 STAR
          t0 s' (t ** t0) STAR0 rfl
      · intro INTACT'
        exact PTERM (trace_intact_app_rev t t0 INTACT').2
  | state_diverges t0 s' INTACT0 STAR0 SILENT =>
      apply state_behaves.state_diverges (t ** t0) s'
      · exact trace_intact_app t t0 INTACT INTACT0
      · exact star_trans L.step L.globalenv s1 t s2 STAR
          t0 s' (t ** t0) STAR0 rfl
      · exact SILENT
  | state_reacts T REACTS =>
      apply state_behaves.state_reacts (t *** T)
      exact star_forever_reactive L.step L.globalenv s1 t s2 T
        INTACT STAR REACTS
  | state_goes_wrong t0 s' INTACT0 STAR0 STUCK NOFINAL =>
      apply state_behaves.state_goes_wrong (t ** t0) s'
      · exact trace_intact_app t t0 INTACT INTACT0
      · exact star_trans L.step L.globalenv s1 t s2 STAR
          t0 s' (t ** t0) STAR0 rfl
      · exact STUCK
      · exact NOFINAL

section TRACEINF_REACTS

variable (L : semantics) (s0 : L.state)

variable (reacts : ∀ s1 t1, trace_intact t1 →
  Star L s0 t1 s1 →
  ∃ s2 t2, trace_intact t2 ∧ Star L s1 t2 s2 ∧ t2 ≠ E0)

include reacts

@[rocq_alias reacts']
noncomputable opaque reacts' (s1 : L.state) (t1 : trace)
    (INTACT : trace_intact t1) (ST : Star L s0 t1 s1) :
    Σ s2 : L.state,
      {t2 : trace // trace_intact t2 ∧ Star L s1 t2 s2 ∧ t2 ≠ E0} := by
  classical
  choose s2 t2 H using reacts s1 t1 INTACT ST
  exact ⟨s2, ⟨t2, H⟩⟩

structure ReactsBuildState where
  s1 : L.state
  t1 : trace
  intact : trace_intact t1
  star : Star L s0 t1 s1

structure ReactsBuildStep (st : ReactsBuildState L s0) where
  s2 : L.state
  t2 : trace
  intact : trace_intact t2
  star : Star L st.s1 t2 s2
  nonempty : t2 ≠ E0

noncomputable def chooseReactsBuildStep
    (st : ReactsBuildState L s0) : ReactsBuildStep L s0 st :=
  let chosen := reacts' L s0 reacts st.s1 st.t1 st.intact st.star
  ⟨chosen.1, chosen.2.1, chosen.2.2.1,
    chosen.2.2.2.1, chosen.2.2.2.2⟩

def advanceReactsBuildState (st : ReactsBuildState L s0)
    (step : ReactsBuildStep L s0 st) : ReactsBuildState L s0 where
  s1 := step.s2
  t1 := st.t1 ** step.t2
  intact := trace_intact_app st.t1 step.t2 st.intact step.intact
  star := star_trans L.step L.globalenv s0 st.t1 st.s1 st.star
    step.t2 step.s2 (st.t1 ** step.t2) step.star rfl

noncomputable def reactsBuildCoalgebra (st : ReactsBuildState L s0) :
    traceinf'.P (ReactsBuildState L s0) :=
  let step := chooseReactsBuildStep L s0 reacts st
  ⟨⟨step.t2, step.nonempty⟩,
    fun _ => advanceReactsBuildState L s0 st step⟩

noncomputable def build_traceinf_from
    (st : ReactsBuildState L s0) : traceinf' :=
  PFunctor.M.corec (reactsBuildCoalgebra L s0 reacts) st

theorem build_traceinf_from_unfold (st : ReactsBuildState L s0) :
    let step := chooseReactsBuildStep L s0 reacts st
    build_traceinf_from L s0 reacts st =
      Econsinf' step.t2
        (build_traceinf_from L s0 reacts
          (advanceReactsBuildState L s0 st step))
        step.nonempty := by
  rw [← PFunctor.M.mk_dest (build_traceinf_from L s0 reacts st)]
  unfold build_traceinf_from Econsinf' reactsBuildCoalgebra
  apply congrArg PFunctor.M.mk
  rw [PFunctor.M.dest_corec]
  rfl

@[rocq_alias build_traceinf']
noncomputable def build_traceinf' (s1 : L.state) (t1 : trace)
    (INTACT : trace_intact t1) (ST : Star L s0 t1 s1) : traceinf' :=
  build_traceinf_from L s0 reacts ⟨s1, t1, INTACT, ST⟩

@[rocq_alias reacts_forever_reactive_rec]
theorem reacts_forever_reactive_rec (s1 : L.state) (t1 : trace)
    (INTACT : trace_intact t1) (ST : Star L s0 t1 s1) :
    Forever_reactive L s1
      (traceinf_of_traceinf' (build_traceinf' L s0 reacts s1 t1 INTACT ST)) := by
  let R : L.state → traceinf → Prop := fun s T =>
    ∃ st : ReactsBuildState L s0,
      s = st.s1 ∧
      T = traceinf_of_traceinf' (build_traceinf_from L s0 reacts st)
  have HR : R <2= Forever_reactive L := by
    apply paco2_acc (Smallstep._forever_reactive L.step L.globalenv) R Bot2
    intro rr INC CIH s T H
    rcases H with ⟨st, rfl, rfl⟩
    let step := chooseReactsBuildStep L s0 reacts st
    let nextState := advanceReactsBuildState L s0 st step
    have HBUILD := build_traceinf_from_unfold L s0 reacts st
    change build_traceinf_from L s0 reacts st =
      Econsinf' step.t2 (build_traceinf_from L s0 reacts nextState)
        step.nonempty at HBUILD
    rw [HBUILD, traceinf_traceinf'_app]
    apply paco2_fold
    apply Smallstep._forever_reactive.forever_reactive_intro
    · exact step.intact
    · exact step.star
    · exact step.nonempty
    · right
      apply CIH
      exact ⟨nextState, rfl, rfl⟩
  apply HR
  exact ⟨⟨s1, t1, INTACT, ST⟩, rfl, rfl⟩

@[rocq_alias reacts_forever_reactive]
theorem reacts_forever_reactive :
    ∃ T, Forever_reactive L s0 T := by
  let ST : Star L s0 E0 s0 := star_refl s0
  exact ⟨traceinf_of_traceinf'
      (build_traceinf' L s0 reacts s0 E0 trace_intact_E0 ST),
    reacts_forever_reactive_rec L s0 reacts s0 E0 trace_intact_E0 ST⟩

end TRACEINF_REACTS

@[rocq_alias diverges_forever_silent]
theorem diverges_forever_silent (L : semantics) (s0 : L.state)
    (H : ∀ s1 t1, trace_intact t1 → Star L s0 t1 s1 →
      ∃ s2, Step L s1 E0 s2) :
    Forever_silent L s0 := by
  let R : L.state → Prop := fun s =>
    ∃ t, trace_intact t ∧ Star L s0 t s
  have HR : R <1= Forever_silent L := by
    apply paco1_acc (Smallstep._forever_silent L.step L.globalenv) R Bot1
    intro rr INC CIH s HS
    rcases HS with ⟨t, INTACT, STAR⟩
    rcases H s t INTACT STAR with ⟨s', STEP⟩
    apply paco1_fold
    apply Smallstep._forever_silent.forever_silent_intro s s'
    · exact STEP
    · right
      apply CIH
      refine ⟨t, INTACT, ?_⟩
      exact star_right L.step L.globalenv s0 t s E0 s' t
        STAR STEP (E0_right t).symm
  apply HR
  exact ⟨E0, trace_intact_E0, star_refl s0⟩

@[rocq_alias state_behaves_exists]
theorem state_behaves_exists (L : semantics) (s0 : L.state) :
    ∃ beh, state_behaves L s0 beh := by
  classical
  by_cases PROGRESS :
      ∀ s1 t1, trace_intact t1 → Star L s0 t1 s1 →
        ∃ s2 t2, trace_intact t2 ∧ Step L s1 t2 s2
  · by_cases SILENT :
        ∃ s1 t1, trace_intact t1 ∧ Star L s0 t1 s1 ∧
          (∀ s2 t2, trace_intact t2 → Star L s1 t2 s2 →
            ∃ s3, Step L s2 E0 s3)
    · rcases SILENT with ⟨s1, t1, INTACT, STAR, DIVERGES⟩
      refine ⟨Diverges t1, ?_⟩
      apply state_behaves.state_diverges t1 s1
      · exact INTACT
      · exact STAR
      · exact diverges_forever_silent L s1 DIVERGES
    · have reacts :
          ∀ s1 t1, trace_intact t1 → Star L s0 t1 s1 →
            ∃ s2 t2, trace_intact t2 ∧
              Star L s1 t2 s2 ∧ t2 ≠ E0 := by
        intro s1 t1 INTACT STAR
        have NOTTAIL :
            ¬ ∀ s2 t2, trace_intact t2 → Star L s1 t2 s2 →
              ∃ s3, Step L s2 E0 s3 := by
          intro TAIL
          exact SILENT ⟨s1, t1, INTACT, STAR, TAIL⟩
        rcases Classical.not_forall.mp NOTTAIL with ⟨s2, HS2⟩
        rcases Classical.not_forall.mp HS2 with ⟨t2, HT2⟩
        rcases Classical.not_imp.mp HT2 with ⟨INTACT2, HT2⟩
        rcases Classical.not_imp.mp HT2 with ⟨STAR2, NOSTEP⟩
        have INTACT12 : trace_intact (t1 ** t2) :=
          trace_intact_app t1 t2 INTACT INTACT2
        have STAR12 : Star L s0 (t1 ** t2) s2 :=
          star_trans L.step L.globalenv s0 t1 s1 STAR
            t2 s2 (t1 ** t2) STAR2 rfl
        rcases PROGRESS s2 (t1 ** t2) INTACT12 STAR12 with
          ⟨s3, t3, INTACT3, STEP3⟩
        refine ⟨s3, t2 ** t3,
          trace_intact_app t2 t3 INTACT2 INTACT3, ?_, ?_⟩
        · exact star_right L.step L.globalenv s1 t2 s2 t3 s3
            (t2 ** t3) STAR2 STEP3 rfl
        · intro EMPTY
          rcases Eapp_E0_inv t2 t3 EMPTY with ⟨_, HT3⟩
          apply NOSTEP
          refine ⟨s3, ?_⟩
          rw [HT3] at STEP3
          exact STEP3
      rcases reacts_forever_reactive L s0 reacts with ⟨T, REACTS⟩
      exact ⟨Reacts T, state_behaves.state_reacts T REACTS⟩
  · rcases Classical.not_forall.mp PROGRESS with ⟨s1, HS1⟩
    rcases Classical.not_forall.mp HS1 with ⟨t1, HT1⟩
    rcases Classical.not_imp.mp HT1 with ⟨INTACT, HT1⟩
    rcases Classical.not_imp.mp HT1 with ⟨STAR, NOPROGRESS⟩
    by_cases FINAL : ∃ r, L.final_state s1 r
    · rcases FINAL with ⟨r, FINAL⟩
      refine ⟨Terminates t1 r, ?_⟩
      exact state_behaves.state_terminates t1 s1 r INTACT STAR FINAL
    · by_cases STEP : ∃ s2 t2, Step L s1 t2 s2
      · rcases STEP with ⟨s2, t2, STEP⟩
        by_cases INTACT2 : trace_intact t2
        · exact (NOPROGRESS ⟨s2, t2, INTACT2, STEP⟩).elim
        · refine ⟨Partial_terminates (t1 ** trace_cut_pterm t2), ?_⟩
          rw [← trace_cut_pterm_intact_app t1 t2 INTACT]
          apply state_behaves.state_partial_terminates (t1 ** t2) s2
          · exact star_right L.step L.globalenv s0 t1 s1 t2 s2
              (t1 ** t2) STAR STEP rfl
          · intro INTACT12
            exact INTACT2 (trace_intact_app_rev t1 t2 INTACT12).2
      · refine ⟨Goes_wrong t1, ?_⟩
        apply state_behaves.state_goes_wrong t1 s1
        · exact INTACT
        · exact STAR
        · intro t s2 STEP'
          exact STEP ⟨s2, t, STEP'⟩
        · intro r FINAL'
          exact FINAL ⟨r, FINAL'⟩

@[rocq_alias program_observes_exists]
theorem program_observes_exists (L : semantics) :
    ∃ obs, program_observes L obs := by
  classical
  by_cases INIT : ∃ s, L.initial_state s
  · rcases INIT with ⟨s0, INIT⟩
    by_cases CAPTURE : ∃ s', L.initial_capture s0 s'
    · rcases CAPTURE with ⟨s0', CAPTURE⟩
      rcases state_behaves_exists L s0' with ⟨beh, BEHAVES⟩
      refine ⟨(some (L.initial_pimap s0'), beh), ?_⟩
      exact program_observes.program_runs s0 s0'
        (L.initial_pimap s0') beh INIT CAPTURE rfl BEHAVES
    · refine ⟨(none, Partial_terminates E0), ?_⟩
      apply program_observes.program_goes_initially_capture_wrong s0 INIT
      intro s' CAPTURE'
      exact CAPTURE ⟨s', CAPTURE'⟩
  · refine ⟨(some (fun _ => none), Goes_wrong E0), ?_⟩
    apply program_observes.program_goes_initially_wrong
    intro s INIT'
    exact INIT ⟨s, INIT'⟩

section BACKWARD_SIMULATIONS

variable (L1 L2 : semantics)
variable (index : Type) (order : index → index → Prop)
variable (S : NOSTUTTER.bsim_properties L1 L2 index order)
variable (pim : ident → Option Int)

@[rocq_alias match_states_final]
theorem match_states_final (s1 : L1.state) (s2 : L2.state)
    (i : index) (retv : int)
    (FINAL : L2.final_state s2 retv)
    (MATCH : NOSTUTTER.bsim L1 L2 pim index order i s1 s2)
    (SAFE : safe L1 s1) :
    ∃ s1', Star L1 s1 E0 s1' ∧ L1.final_state s1' retv := by
  have UNFOLD := paco3_unfold
    (NOSTUTTER._bsim L1 L2 pim index order)
    (NOSTUTTER.bsim_mon L1 L2 pim index order)
    Bot3 i s1 s2 MATCH
  cases UNFOLD with
  | bsim_intro STEP =>
      cases STEP SAFE with
      | bsim_step_step _ FINAL' _ =>
          exact FINAL' retv FINAL

@[rocq_alias match_states_simulation]
theorem match_states_simulation
    (s1 : L1.state) (s2 s2' : L2.state) (i : index) (t' : trace)
    (STEP : Step L2 s2 t' s2')
    (MATCH : NOSTUTTER.bsim L1 L2 pim index order i s1 s2)
    (SAFE : safe L1 s1) :
    (∃ s1' t i',
      tr_rel (ev_rel pim) t t' ∧
      (Plus L1 s1 t s1' ∨ (Star L1 s1 t s1' ∧ order i' i)) ∧
      NOSTUTTER.bsim L1 L2 pim index order i' s1' s2') ∨
    (∃ s1' t,
      ¬ trace_intact t' ∧
      Star L1 s1 t s1' ∧
      ∃ tl, tr_rel (ev_rel pim) t (trace_cut_pterm t' ** tl)) := by
  have UNFOLD := paco3_unfold
    (NOSTUTTER._bsim L1 L2 pim index order)
    (NOSTUTTER.bsim_mon L1 L2 pim index order)
    Bot3 i s1 s2 MATCH
  cases UNFOLD with
  | bsim_intro SIM =>
      cases SIM SAFE with
      | bsim_step_step SIMSTEP _ _ =>
          rcases SIMSTEP t' s2' STEP with MATCH' | PTERM
          · left
            rcases MATCH' with
              ⟨s1', t, i', TREL, STEPS, MATCH'⟩
            rcases MATCH' with MATCH' | BOT
            · exact ⟨s1', t, i', TREL, STEPS, MATCH'⟩
            · exact BOT.elim
          · exact Or.inr PTERM

@[rocq_alias match_states_progress]
theorem match_states_progress (s1 : L1.state) (s2 : L2.state)
    (i : index)
    (SAFE : safe L1 s1)
    (MATCH : NOSTUTTER.bsim L1 L2 pim index order i s1 s2) :
    (∃ retv, L2.final_state s2 retv) ∨
    (∃ t s2', Step L2 s2 t s2') := by
  have UNFOLD := paco3_unfold
    (NOSTUTTER._bsim L1 L2 pim index order)
    (NOSTUTTER.bsim_mon L1 L2 pim index order)
    Bot3 i s1 s2 MATCH
  cases UNFOLD with
  | bsim_intro SIM =>
      cases SIM SAFE with
      | bsim_step_step _ _ PROGRESS => exact PROGRESS

@[rocq_alias safe_along_behavior]
def safe_along_behavior (L : semantics)
    (s : L.state) (b : program_behavior) : Prop :=
  ∀ t1 s' b2, trace_intact t1 →
    Star L s t1 s' → b = behavior_app t1 b2 →
    (∃ r, L.final_state s' r) ∨
    (∃ t2 s'', Step L s' t2 s'')

@[rocq_alias safe_along_safe]
theorem safe_along_safe (L : semantics) (s : L.state)
    (b : program_behavior) (H : safe_along_behavior L s b) :
    safe L s := by
  intro s' STAR
  apply H E0 s' b trace_intact_E0 STAR
  exact (behavior_app_E0 b).symm

@[rocq_alias star_safe_along]
theorem star_safe_along (L : semantics) (s : L.state)
    (b : program_behavior) (t1 : trace) (s' : L.state)
    (b2 : program_behavior) (INTACT : trace_intact t1)
    (SAFE : safe_along_behavior L s b)
    (STAR : Star L s t1 s')
    (BEHAVIOR : b = behavior_app t1 b2) :
    safe_along_behavior L s' b2 := by
  intro t2 s'' b3 INTACT2 STAR2 BEHAVIOR2
  apply SAFE (t1 ** t2) s'' b3
  · exact trace_intact_app t1 t2 INTACT INTACT2
  · exact star_trans L.step L.globalenv s t1 s' STAR
      t2 s'' (t1 ** t2) STAR2 rfl
  · calc
      b = behavior_app t1 b2 := BEHAVIOR
      _ = behavior_app t1 (behavior_app t2 b3) :=
        congrArg (behavior_app t1) BEHAVIOR2
      _ = behavior_app (t1 ** t2) b3 :=
        (behavior_app_assoc t1 t2 b3).symm

@[rocq_alias not_safe_along_behavior]
theorem not_safe_along_behavior (L : semantics) (s : L.state)
    (b : program_behavior) (H : ¬ safe_along_behavior L s b) :
    ∃ t s', trace_intact t ∧ behavior_prefix t b ∧
      Star L s t s' ∧ Nostep L s' ∧
      ∀ r, ¬ L.final_state s' r := by
  classical
  rcases Classical.not_forall.mp H with ⟨t, HT⟩
  rcases Classical.not_forall.mp HT with ⟨s', HS'⟩
  rcases Classical.not_forall.mp HS' with ⟨b2, HB2⟩
  rcases Classical.not_imp.mp HB2 with ⟨INTACT, HB2⟩
  rcases Classical.not_imp.mp HB2 with ⟨STAR, HB2⟩
  rcases Classical.not_imp.mp HB2 with ⟨BEHAVIOR, STUCK⟩
  refine ⟨t, s', INTACT, ⟨b2, BEHAVIOR⟩, STAR, ?_, ?_⟩
  · intro t2 s'' STEP
    exact STUCK (Or.inr ⟨t2, s'', STEP⟩)
  · intro r FINAL
    exact STUCK (Or.inl ⟨r, FINAL⟩)

@[rocq_alias backward_simulation_star]
theorem backward_simulation_star
    (s2 : L2.state) (t' : trace) (s2' : L2.state)
    (INTACT : trace_intact t') (STAR2 : Star L2 s2 t' s2')
    (i : index) (s1 : L1.state) (b : program_behavior)
    (MATCH : NOSTUTTER.bsim L1 L2 pim index order i s1 s2)
    (SAFE : ∀ t, tr_rel (ev_rel pim) t t' →
      safe_along_behavior L1 s1 (behavior_app t b)) :
    ∃ s1' t i', tr_rel (ev_rel pim) t t' ∧
      Star L1 s1 t s1' ∧
      NOSTUTTER.bsim L1 L2 pim index order i' s1' s2' := by
  have EPTM : ∀ ev1 ev2, ev_rel pim ev1 ev2 →
      (ev1 = Event_pterm ↔ ev2 = Event_pterm) := by
    intro ev1 ev2 ER
    constructor
    · intro EQ
      subst ev1
      cases ev2 <;> exact ER.symm
    · intro EQ
      subst ev2
      cases ev1 <;> exact ER
  induction STAR2 generalizing i s1 b with
  | star_refl s2 =>
      exact ⟨s1, E0, i, List.Forall₂.nil, star_refl s1, MATCH⟩
  | star_step s2 t2a s2m t2b s2' t2 STEP2 STAR2 TRACE IH =>
      subst t2
      rcases trace_intact_app_rev t2a t2b INTACT with
        ⟨INTACT2A, INTACT2B⟩
      have SAFE1 : safe L1 s1 := by
        apply safe_along_safe L1 s1 (behavior_app (t2a ** t2b) b)
        apply SAFE (t2a ** t2b)
        exact ClightPlus.tr_rel_refl (ev_rel pim)
          (ClightPlus.ev_rel_refl pim) (t2a ** t2b)
      rcases match_states_simulation L1 L2 index order pim
          s1 s2 s2m i t2a STEP2 MATCH SAFE1 with MATCHSTEP | PTERM
      · rcases MATCHSTEP with
          ⟨s1m, t1a, i1, TREL1, SOURCESTEP, MATCH1⟩
        have INTACT1A : trace_intact t1a :=
          (Simulation.tr_rel_intact (ev_rel pim) t1a t2a EPTM TREL1).mp
            INTACT2A
        rcases SOURCESTEP with PLUS1 | STAR1
        · have SAFETAIL : ∀ t1b, tr_rel (ev_rel pim) t1b t2b →
              safe_along_behavior L1 s1m (behavior_app t1b b) := by
            intro t1b TREL2
            have SAFE12 : safe_along_behavior L1 s1
                (behavior_app (t1a ** t1b) b) := by
              apply SAFE (t1a ** t1b)
              exact ClightPlus.tr_rel_app (ev_rel pim)
                t1a t2a t1b t2b TREL1 TREL2
            apply star_safe_along L1 s1
              (behavior_app (t1a ** t1b) b) t1a s1m
              (behavior_app t1b b) INTACT1A SAFE12
            · exact plus_star L1.step L1.globalenv s1 t1a s1m PLUS1
            · exact behavior_app_assoc t1a t1b b
          rcases IH INTACT2B i1 s1m b MATCH1 SAFETAIL with
            ⟨s1', t1b, i', TREL2, STAR1B, MATCH'⟩
          refine ⟨s1', t1a ** t1b, i', ?_, ?_, MATCH'⟩
          · exact ClightPlus.tr_rel_app (ev_rel pim)
              t1a t2a t1b t2b TREL1 TREL2
          · apply plus_star L1.step L1.globalenv s1
              (t1a ** t1b) s1'
            exact plus_star_trans L1.step L1.globalenv
              s1 t1a s1m t1b s1' (t1a ** t1b)
              PLUS1 STAR1B rfl
        · rcases STAR1 with ⟨STAR1, _ORD⟩
          have SAFETAIL : ∀ t1b, tr_rel (ev_rel pim) t1b t2b →
              safe_along_behavior L1 s1m (behavior_app t1b b) := by
            intro t1b TREL2
            have SAFE12 : safe_along_behavior L1 s1
                (behavior_app (t1a ** t1b) b) := by
              apply SAFE (t1a ** t1b)
              exact ClightPlus.tr_rel_app (ev_rel pim)
                t1a t2a t1b t2b TREL1 TREL2
            apply star_safe_along L1 s1
              (behavior_app (t1a ** t1b) b) t1a s1m
              (behavior_app t1b b) INTACT1A SAFE12 STAR1
            exact behavior_app_assoc t1a t1b b
          rcases IH INTACT2B i1 s1m b MATCH1 SAFETAIL with
            ⟨s1', t1b, i', TREL2, STAR1B, MATCH'⟩
          refine ⟨s1', t1a ** t1b, i', ?_, ?_, MATCH'⟩
          · exact ClightPlus.tr_rel_app (ev_rel pim)
              t1a t2a t1b t2b TREL1 TREL2
          · exact star_trans L1.step L1.globalenv s1 t1a s1m STAR1
              t1b s1' (t1a ** t1b) STAR1B rfl
      · rcases PTERM with ⟨_, _, NOTINTACT, _, _⟩
        exact (NOTINTACT INTACT2A).elim

@[rocq_alias backward_simulation_plus]
theorem backward_simulation_plus
    (s2 : L2.state) (t' : trace) (s2' : L2.state)
    (INTACT : trace_intact t') (PLUS2 : Plus L2 s2 t' s2')
    (i : index) (s1 : L1.state) (b : program_behavior)
    (MATCH : NOSTUTTER.bsim L1 L2 pim index order i s1 s2)
    (SAFE : ∀ t, tr_rel (ev_rel pim) t t' →
      safe_along_behavior L1 s1 (behavior_app t b)) :
    ∃ s1' t i', tr_rel (ev_rel pim) t t' ∧
      Star L1 s1 t s1' ∧
      NOSTUTTER.bsim L1 L2 pim index order i' s1' s2' := by
  have EPTM : ∀ ev1 ev2, ev_rel pim ev1 ev2 →
      (ev1 = Event_pterm ↔ ev2 = Event_pterm) := by
    intro ev1 ev2 ER
    constructor
    · intro EQ
      subst ev1
      cases ev2 <;> exact ER.symm
    · intro EQ
      subst ev2
      cases ev1 <;> exact ER
  have SAFE1 : safe L1 s1 := by
    apply safe_along_safe L1 s1 (behavior_app t' b)
    apply SAFE t'
    exact ClightPlus.tr_rel_refl (ev_rel pim)
      (ClightPlus.ev_rel_refl pim) t'
  cases PLUS2
  rename_i t2a s2m t2b STEP2 TRACE2 STAR2
  rcases trace_intact_app_rev t2a t2b
      (TRACE2 ▸ INTACT) with ⟨INTACT2A, INTACT2B⟩
  rcases match_states_simulation L1 L2 index order pim
      s1 s2 s2m i t2a STEP2 MATCH SAFE1 with MATCHSTEP | PTERM
  · rcases MATCHSTEP with
      ⟨s1m, t1a, i1, TREL1, SOURCESTEP, MATCH1⟩
    have INTACT1A : trace_intact t1a :=
      (Simulation.tr_rel_intact (ev_rel pim) t1a t2a EPTM TREL1).mp
        INTACT2A
    rcases SOURCESTEP with PLUS1 | STAR1
    · have SAFETAIL : ∀ t1b, tr_rel (ev_rel pim) t1b t2b →
          safe_along_behavior L1 s1m (behavior_app t1b b) := by
        intro t1b TREL2
        have SAFE12 : safe_along_behavior L1 s1
            (behavior_app (t1a ** t1b) b) := by
          apply SAFE (t1a ** t1b)
          rw [TRACE2]
          exact ClightPlus.tr_rel_app (ev_rel pim)
            t1a t2a t1b t2b TREL1 TREL2
        apply star_safe_along L1 s1
          (behavior_app (t1a ** t1b) b) t1a s1m
          (behavior_app t1b b) INTACT1A SAFE12
        · exact plus_star L1.step L1.globalenv s1 t1a s1m PLUS1
        · exact behavior_app_assoc t1a t1b b
      rcases backward_simulation_star L1 L2 index order pim
          s2m t2b s2' INTACT2B STAR2 i1 s1m b MATCH1 SAFETAIL with
        ⟨s1', t1b, i', TREL2, STAR1B, MATCH'⟩
      refine ⟨s1', t1a ** t1b, i', ?_, ?_, MATCH'⟩
      · rw [TRACE2]
        exact ClightPlus.tr_rel_app (ev_rel pim)
          t1a t2a t1b t2b TREL1 TREL2
      · apply plus_star L1.step L1.globalenv s1
          (t1a ** t1b) s1'
        exact plus_star_trans L1.step L1.globalenv
          s1 t1a s1m t1b s1' (t1a ** t1b)
          PLUS1 STAR1B rfl
    · rcases STAR1 with ⟨STAR1, _ORD⟩
      have SAFETAIL : ∀ t1b, tr_rel (ev_rel pim) t1b t2b →
          safe_along_behavior L1 s1m (behavior_app t1b b) := by
        intro t1b TREL2
        have SAFE12 : safe_along_behavior L1 s1
            (behavior_app (t1a ** t1b) b) := by
          apply SAFE (t1a ** t1b)
          rw [TRACE2]
          exact ClightPlus.tr_rel_app (ev_rel pim)
            t1a t2a t1b t2b TREL1 TREL2
        apply star_safe_along L1 s1
          (behavior_app (t1a ** t1b) b) t1a s1m
          (behavior_app t1b b) INTACT1A SAFE12 STAR1
        exact behavior_app_assoc t1a t1b b
      rcases backward_simulation_star L1 L2 index order pim
          s2m t2b s2' INTACT2B STAR2 i1 s1m b MATCH1 SAFETAIL with
        ⟨s1', t1b, i', TREL2, STAR1B, MATCH'⟩
      refine ⟨s1', t1a ** t1b, i', ?_, ?_, MATCH'⟩
      · rw [TRACE2]
        exact ClightPlus.tr_rel_app (ev_rel pim)
          t1a t2a t1b t2b TREL1 TREL2
      · exact star_trans L1.step L1.globalenv s1 t1a s1m STAR1
          t1b s1' (t1a ** t1b) STAR1B rfl
  · rcases PTERM with ⟨_, _, NOTINTACT, _, _⟩
    exact (NOTINTACT INTACT2A).elim

@[rocq_alias backward_simulation_star_pterm]
theorem backward_simulation_star_pterm
    (s2 : L2.state) (t' : trace) (s2' : L2.state)
    (PTERM : ¬ trace_intact t') (STAR2 : Star L2 s2 t' s2')
    (i : index) (s1 : L1.state) (b : program_behavior)
    (MATCH : NOSTUTTER.bsim L1 L2 pim index order i s1 s2)
    (SAFE : ∀ t, tr_rel (ev_rel pim) t t' →
      safe_along_behavior L1 s1
        (behavior_app (trace_cut_pterm t) b)) :
    ∃ s1' t, Star L1 s1 t s1' ∧
      ∃ tl, tr_rel (ev_rel pim) t (trace_cut_pterm t' ** tl) := by
  have EPTM : ∀ ev1 ev2, ev_rel pim ev1 ev2 →
      (ev1 = Event_pterm ↔ ev2 = Event_pterm) := by
    intro ev1 ev2 ER
    constructor
    · intro EQ
      subst ev1
      cases ev2 <;> exact ER.symm
    · intro EQ
      subst ev2
      cases ev1 <;> exact ER
  induction STAR2 generalizing i s1 b with
  | star_refl s2 => exact (PTERM trace_intact_E0).elim
  | star_step s2 t2a s2m t2b s2' t2 STEP2 STAR2 TRACE2 IH =>
      subst t2
      have SAFE1 : safe L1 s1 := by
        apply safe_along_safe L1 s1
          (behavior_app (trace_cut_pterm (t2a ** t2b)) b)
        apply SAFE (t2a ** t2b)
        exact ClightPlus.tr_rel_refl (ev_rel pim)
          (ClightPlus.ev_rel_refl pim) (t2a ** t2b)
      rcases match_states_simulation L1 L2 index order pim
          s1 s2 s2m i t2a STEP2 MATCH SAFE1 with MATCHSTEP | PTERMSTEP
      · rcases MATCHSTEP with
          ⟨s1m, t1a, i1, TREL1, SOURCESTEP, MATCH1⟩
        by_cases INTACT1A : trace_intact t1a
        · have INTACT2A : trace_intact t2a :=
            (Simulation.tr_rel_intact
              (ev_rel pim) t1a t2a EPTM TREL1).mpr INTACT1A
          have PTERM2B : ¬ trace_intact t2b := by
            intro INTACT2B
            exact PTERM
              (trace_intact_app t2a t2b INTACT2A INTACT2B)
          rcases SOURCESTEP with PLUS1 | STAR1
          · have SAFETAIL : ∀ t1b, tr_rel (ev_rel pim) t1b t2b →
                safe_along_behavior L1 s1m
                  (behavior_app (trace_cut_pterm t1b) b) := by
              intro t1b TREL2
              have SAFE12 := SAFE (t1a ** t1b)
                (ClightPlus.tr_rel_app (ev_rel pim)
                  t1a t2a t1b t2b TREL1 TREL2)
              rw [trace_cut_pterm_intact_app t1a t1b INTACT1A] at SAFE12
              apply star_safe_along L1 s1
                (behavior_app (t1a ** trace_cut_pterm t1b) b)
                t1a s1m (behavior_app (trace_cut_pterm t1b) b)
                INTACT1A SAFE12
              · exact plus_star L1.step L1.globalenv s1 t1a s1m PLUS1
              · exact behavior_app_assoc
                  t1a (trace_cut_pterm t1b) b
            rcases IH PTERM2B i1 s1m b MATCH1 SAFETAIL with
              ⟨s1', t1b, STAR1B, tl, TREL2⟩
            refine ⟨s1', t1a ** t1b, ?_, ⟨tl, ?_⟩⟩
            · apply plus_star L1.step L1.globalenv s1
                (t1a ** t1b) s1'
              exact plus_star_trans L1.step L1.globalenv
                s1 t1a s1m t1b s1' (t1a ** t1b)
                PLUS1 STAR1B rfl
            · rw [trace_cut_pterm_intact_app t2a t2b INTACT2A]
              rw [Eapp_assoc]
              exact ClightPlus.tr_rel_app (ev_rel pim)
                t1a t2a t1b (trace_cut_pterm t2b ** tl) TREL1 TREL2
          · rcases STAR1 with ⟨STAR1, _ORD⟩
            have SAFETAIL : ∀ t1b, tr_rel (ev_rel pim) t1b t2b →
                safe_along_behavior L1 s1m
                  (behavior_app (trace_cut_pterm t1b) b) := by
              intro t1b TREL2
              have SAFE12 := SAFE (t1a ** t1b)
                (ClightPlus.tr_rel_app (ev_rel pim)
                  t1a t2a t1b t2b TREL1 TREL2)
              rw [trace_cut_pterm_intact_app t1a t1b INTACT1A] at SAFE12
              apply star_safe_along L1 s1
                (behavior_app (t1a ** trace_cut_pterm t1b) b)
                t1a s1m (behavior_app (trace_cut_pterm t1b) b)
                INTACT1A SAFE12 STAR1
              exact behavior_app_assoc t1a (trace_cut_pterm t1b) b
            rcases IH PTERM2B i1 s1m b MATCH1 SAFETAIL with
              ⟨s1', t1b, STAR1B, tl, TREL2⟩
            refine ⟨s1', t1a ** t1b, ?_, ⟨tl, ?_⟩⟩
            · exact star_trans L1.step L1.globalenv
                s1 t1a s1m STAR1 t1b s1'
                (t1a ** t1b) STAR1B rfl
            · rw [trace_cut_pterm_intact_app t2a t2b INTACT2A]
              rw [Eapp_assoc]
              exact ClightPlus.tr_rel_app (ev_rel pim)
                t1a t2a t1b (trace_cut_pterm t2b ** tl) TREL1 TREL2
        · rcases trace_cut_pterm_split t1a with ⟨t3, SPLIT⟩
          have NOTINTACT2A : ¬ trace_intact t2a := by
            intro INTACT2A
            exact INTACT1A
              ((Simulation.tr_rel_intact
                (ev_rel pim) t1a t2a EPTM TREL1).mp INTACT2A)
          have STAR1 : Star L1 s1 t1a s1m := by
            rcases SOURCESTEP with PLUS1 | STAR1
            · exact plus_star L1.step L1.globalenv s1 t1a s1m PLUS1
            · exact STAR1.1
          refine ⟨s1m, t1a, STAR1, ⟨t3, ?_⟩⟩
          rw [trace_cut_pterm_pterm_app t2a t2b NOTINTACT2A]
          rw [SPLIT]
          exact ClightPlus.tr_rel_app (ev_rel pim)
            (trace_cut_pterm t1a) (trace_cut_pterm t2a)
            t3 t3
            (Simulation.tr_rel_cut_pterm
              (ev_rel pim) t1a t2a EPTM TREL1)
            (ClightPlus.tr_rel_refl (ev_rel pim)
              (ClightPlus.ev_rel_refl pim) t3)
      · rcases PTERMSTEP with
          ⟨s1m, t1a, NOTINTACT2A, STAR1, tl, TREL⟩
        refine ⟨s1m, t1a, STAR1, ⟨tl, ?_⟩⟩
        rw [trace_cut_pterm_pterm_app t2a t2b NOTINTACT2A]
        exact TREL

@[rocq_alias backward_simulation_forever_silent]
theorem backward_simulation_forever_silent
    (S : NOSTUTTER.bsim_properties L1 L2 index order)
    (i : index) (s1 : L1.state) (s2 : L2.state)
    (SILENT : Forever_silent L2 s2)
    (MATCH : NOSTUTTER.bsim L1 L2 pim index order i s1 s2)
    (SAFE : safe L1 s1) :
    Forever_silent L1 s1 := by
  let R : index → L1.state → Prop := fun i s1 =>
    ∃ s2, Forever_silent L2 s2 ∧
      NOSTUTTER.bsim L1 L2 pim index order i s1 s2 ∧
      safe L1 s1
  have HR : R <2= forever_silent_N2 L1 index order := by
    apply paco2_acc (_forever_silent_N2 L1 index order) R Bot2
    intro rr INC CIH i s1 HS
    rcases HS with ⟨s2, SILENT, MATCH, SAFE⟩
    have SILENT_UNFOLD := Smallstep.forever_silent_unfold
      L2.step L2.globalenv s2 SILENT
    cases SILENT_UNFOLD
    case forever_silent_intro =>
      rename_i s2' STEP2 SILENT'
      rcases match_states_simulation L1 L2 index order pim
          s1 s2 s2' i E0 STEP2 MATCH SAFE with MATCHSTEP | PTERM
      · rcases MATCHSTEP with
          ⟨s1', t, i', TREL, SOURCESTEP, MATCH'⟩
        cases TREL
        rcases SOURCESTEP with PLUS | STAR
        · apply paco2_fold
          apply _forever_silent_N2._forever_silent_N2_plus
            s1 s1' i i' PLUS
          right
          apply CIH
          refine ⟨s2', SILENT', MATCH', ?_⟩
          exact star_safe L1 s1 s1'
            (plus_star L1.step L1.globalenv s1 E0 s1' PLUS) SAFE
        · rcases STAR with ⟨STAR, ORD⟩
          apply paco2_fold
          apply _forever_silent_N2._forever_silent_N2_star
            s1 s1' i i' STAR ORD
          right
          apply CIH
          refine ⟨s2', SILENT', MATCH', ?_⟩
          exact star_safe L1 s1 s1' STAR SAFE
      · rcases PTERM with ⟨_, _, NOTINTACT, _, _⟩
        exact (NOTINTACT trace_intact_E0).elim
  have INDEXED2 : forever_silent_N2 L1 index order i s1 :=
    HR i s1 ⟨s2, SILENT, MATCH, SAFE⟩
  have INDEXED : Smallstep.forever_silent_N
      L1.step order L1.globalenv i s1 :=
    forever_silent_N2_forever_silent_N L1 index order i s1 INDEXED2
  exact Smallstep.forever_silent_N_forever
    L1.step order
      (NOSTUTTER.bsim_properties.bsim_order_wf S)
      L1.globalenv i s1 INDEXED

@[rocq_alias trinf_fix]
def trinf_fix {X : Type} (f : X → event × X) (x : X) : traceinf :=
  PFunctor.M.corec
    (fun x =>
      let next := f x
      ⟨traceinf.Shape.cons next.1, fun _ => next.2⟩)
    x

@[rocq_alias trinf_unfold]
theorem trinf_unfold (tr : traceinf) :
    tr = Econsinf (traceinf.observe tr).1 (traceinf.observe tr).2 := by
  exact traceinf.eta tr

@[rocq_alias trinf_fix_unfold]
theorem trinf_fix_unfold {X : Type} (f : X → event × X) (x : X) :
    trinf_fix f x =
      let next := f x
      Econsinf next.1 (trinf_fix f next.2) := by
  rw [trinf_unfold (trinf_fix f x)]
  unfold trinf_fix traceinf.observe
  rw [PFunctor.M.dest_corec]
  rfl

@[rocq_alias _trinf_fix_gen]
def _trinf_fix_gen {X : Type} (f : X → event × (trace × X)) :
    trace × X → event × (trace × X)
  | ([], x) => f x
  | (e :: tr, x) => (e, (tr, x))

@[rocq_alias trinf_fix_gen]
def trinf_fix_gen {X : Type}
    (f : X → event × (trace × X)) (x : X) : traceinf :=
  trinf_fix (_trinf_fix_gen f) ([], x)

@[rocq_alias trinf_fix_gen_unfold]
theorem trinf_fix_gen_unfold {X : Type}
    (f : X → event × (trace × X)) (x : X) :
    trinf_fix_gen f x =
      let next := f x
      (next.1 :: next.2.1) *** trinf_fix_gen f next.2.2 := by
  unfold trinf_fix_gen
  rcases EQ : f x with ⟨e, tr, x'⟩
  rw [trinf_fix_unfold]
  simp only [_trinf_fix_gen, EQ]
  clear EQ x
  congr 1
  induction tr with
  | nil => rfl
  | cons e' tr IH =>
      rw [trinf_fix_unfold]
      simp only [_trinf_fix_gen]
      rw [IH]
      rfl

@[rocq_alias _trinf_clos]
inductive _trinf_clos {X : Type} (R : X → trace → X → Prop)
    (trinf_clos : X → traceinf → Prop) : X → traceinf → Prop where
  | trinf_clos_intro (tr : trace) (inf : traceinf) (x x' : X)
      (REL : R x tr x') (INF : trinf_clos x' inf) :
      _trinf_clos R trinf_clos x (tr *** inf)

@[rocq_alias trinf_clos]
def trinf_clos {X : Type} (R : X → trace → X → Prop) :
    X → traceinf → Prop :=
  paco2 (_trinf_clos R) Bot2

@[rocq_alias trinf_clos_mon]
theorem trinf_clos_mon {X : Type} (R : X → trace → X → Prop) :
    monotone2 (_trinf_clos R) := by
  intro x inf r r' H LE
  cases H
  case trinf_clos_intro =>
    rename_i tr inf x' INF REL
    exact .trinf_clos_intro tr inf x x' REL (LE x' inf INF)

@[rocq_alias non_E0]
def non_E0 {X : Type} (R : X → trace → X → Prop) :
    X → trace → X → Prop :=
  fun x tr x' => tr ≠ E0 ∧ R x tr x'

noncomputable def choose_trinf_clos_step {X : Type}
    (R : X → trace → X → Prop)
    (STEP : ∀ x, ∃ tr x', non_E0 R x tr x') (x : X) :
    {p : event × (trace × X) //
      non_E0 R x (p.1 :: p.2.1) p.2.2} := by
  classical
  have CONS : ∃ e tr x', non_E0 R x (e :: tr) x' := by
    rcases STEP x with ⟨tr, x', REL⟩
    cases tr with
    | nil => exact (REL.1 rfl).elim
    | cons e tr => exact ⟨e, tr, x', REL⟩
  let e := Classical.choose CONS
  have CONS1 : ∃ tr x', non_E0 R x (e :: tr) x' :=
    Classical.choose_spec CONS
  let tr := Classical.choose CONS1
  have CONS2 : ∃ x', non_E0 R x (e :: tr) x' :=
    Classical.choose_spec CONS1
  let x' := Classical.choose CONS2
  have REL : non_E0 R x (e :: tr) x' :=
    Classical.choose_spec CONS2
  exact ⟨(e, (tr, x')), REL⟩

@[rocq_alias _trinf_clos_coind]
noncomputable def _trinf_clos_coind {X : Type}
    (R : X → trace → X → Prop)
    (STEP : ∀ x, ∃ tr x', non_E0 R x tr x')
    (x : X) : event × (trace × X) :=
  (choose_trinf_clos_step R STEP x).1

@[rocq_alias trinf_clos_coind]
theorem trinf_clos_coind {X : Type}
    (R : X → trace → X → Prop)
    (STEP : ∀ x, ∃ tr x', non_E0 R x tr x') (x : X) :
    ∃ inf, trinf_clos (non_E0 R) x inf := by
  classical
  let f := _trinf_clos_coind R STEP
  let l : X → traceinf → Prop := fun x inf =>
    inf = trinf_fix_gen f x
  have HL : l <2= trinf_clos (non_E0 R) := by
    apply paco2_acc (_trinf_clos (non_E0 R)) l Bot2
    intro rr INC CIH x inf EQ
    subst inf
    let chosen := choose_trinf_clos_step R STEP x
    have REL := chosen.2
    let e := chosen.1.1
    let tr := chosen.1.2.1
    let x' := chosen.1.2.2
    have FVAL : f x = (e, (tr, x')) := by
      unfold f _trinf_clos_coind e tr x' chosen
      rfl
    rw [trinf_fix_gen_unfold, FVAL]
    apply paco2_fold
    apply _trinf_clos.trinf_clos_intro
      (e :: tr) (trinf_fix_gen f x') x x'
    · exact REL
    · right
      apply CIH
      rfl
  exact ⟨trinf_fix_gen f x, HL x (trinf_fix_gen f x) rfl⟩

@[rocq_alias bsfr_state]
structure bsfr_state where
  i : index
  s1 : L1.state
  s2 : L2.state
  T2 : traceinf
  MATCH : NOSTUTTER.bsim L1 L2 pim index order i s1 s2
  REACT : Forever_reactive L2 s2 T2
  SAFE : ∀ T1, trinf_rel (ev_rel pim) T1 T2 →
    safe_along_behavior L1 s1 (Reacts T1)

@[rocq_alias bsfr]
def bsfr (x : bsfr_state L1 L2 index order pim) (tr1 : trace)
    (x' : bsfr_state L1 L2 index order pim) : Prop :=
  ∃ tr2, x.T2 = tr2 *** x'.T2 ∧
    tr_rel (ev_rel pim) tr1 tr2 ∧
    trace_intact tr1 ∧ Star L1 x.s1 tr1 x'.s1

@[rocq_alias backward_simulation_forever_reactive_step]
theorem backward_simulation_forever_reactive_step
    (x : bsfr_state L1 L2 index order pim) :
    ∃ tr1 x', non_E0 (bsfr L1 L2 index order pim) x tr1 x' := by
  have EPTM : ∀ ev1 ev2, ev_rel pim ev1 ev2 →
      (ev1 = Event_pterm ↔ ev2 = Event_pterm) := by
    intro ev1 ev2 ER
    constructor
    · intro EQ
      subst ev1
      cases ev2 <;> exact ER.symm
    · intro EQ
      subst ev2
      cases ev1 <;> exact ER
  cases x with
  | mk i s1 s2 T2 MATCH REACT SAFE =>
      have REACT_UNFOLD := Smallstep.forever_reactive_unfold
        L2.step L2.globalenv s2 T2 REACT
      cases REACT_UNFOLD with
      | forever_reactive_intro s2' t2 T2' INTACT2 STAR2 NONEMPTY2 REACT' =>
          have SAFESTAR : ∀ t1, tr_rel (ev_rel pim) t1 t2 →
              safe_along_behavior L1 s1
                (behavior_app t1 (Reacts T2')) := by
            intro t1 TREL
            apply SAFE (t1 *** T2')
            exact trinf_rel_app (ev_rel pim)
              t1 t2 T2' T2' TREL (trinf_rel_refl pim T2')
          rcases backward_simulation_star L1 L2 index order pim
              s2 t2 s2' INTACT2 STAR2 i s1 (Reacts T2')
              MATCH SAFESTAR with
            ⟨s1', t1, i', TREL, STAR1, MATCH'⟩
          have NONEMPTY1 : t1 ≠ E0 := by
            intro EMPTY
            subst t1
            cases TREL
            exact NONEMPTY2 rfl
          have INTACT1 : trace_intact t1 :=
            (Simulation.tr_rel_intact
              (ev_rel pim) t1 t2 EPTM TREL).mp INTACT2
          let x' : bsfr_state L1 L2 index order pim := {
            i := i'
            s1 := s1'
            s2 := s2'
            T2 := T2'
            MATCH := MATCH'
            REACT := REACT'
            SAFE := by
              intro T1 TINF
              have SAFEWHOLE : safe_along_behavior L1 s1
                  (Reacts (t1 *** T1)) := by
                apply SAFE (t1 *** T1)
                exact trinf_rel_app (ev_rel pim)
                  t1 t2 T1 T2' TREL TINF
              apply star_safe_along L1 s1
                (Reacts (t1 *** T1)) t1 s1' (Reacts T1)
                INTACT1 SAFEWHOLE STAR1
              rfl
          }
          refine ⟨t1, x', NONEMPTY1, ?_⟩
          refine ⟨t2, rfl, TREL, INTACT1, STAR1⟩

@[rocq_alias backward_simulation_forever_reactive]
theorem backward_simulation_forever_reactive
    (i : index) (s1 : L1.state) (s2 : L2.state) (T2 : traceinf)
    (MATCH : NOSTUTTER.bsim L1 L2 pim index order i s1 s2)
    (REACT : Forever_reactive L2 s2 T2)
    (SAFE : ∀ T1, trinf_rel (ev_rel pim) T1 T2 →
      safe_along_behavior L1 s1 (Reacts T1)) :
    ∃ T1, trinf_rel (ev_rel pim) T1 T2 ∧
      Forever_reactive L1 s1 T1 := by
  let x0 : bsfr_state L1 L2 index order pim := {
    i := i
    s1 := s1
    s2 := s2
    T2 := T2
    MATCH := MATCH
    REACT := REACT
    SAFE := SAFE
  }
  rcases trinf_clos_coind
      (bsfr L1 L2 index order pim)
      (backward_simulation_forever_reactive_step
        L1 L2 index order pim) x0 with ⟨inf, INF⟩
  refine ⟨inf, ?_, ?_⟩
  · let Q : traceinf → traceinf → Prop := fun T1 T2 =>
      ∃ x : bsfr_state L1 L2 index order pim,
        trinf_clos (non_E0 (bsfr L1 L2 index order pim)) x T1 ∧
        x.T2 = T2
    have HQ : Q <2= trinf_rel (ev_rel pim) := by
      apply paco2_acc (_trinf_rel (ev_rel pim)) Q Bot2
      intro rr INC CIH T1 T2 H
      rcases H with ⟨x, INF, rfl⟩
      have UNFOLD := paco2_unfold
        (_trinf_clos (non_E0 (bsfr L1 L2 index order pim)))
        (trinf_clos_mon (non_E0 (bsfr L1 L2 index order pim)))
        Bot2 x T1 INF
      cases UNFOLD
      case trinf_clos_intro =>
        rename_i tr1 inf' x' INF' REL
        have INFNEXT : trinf_clos
            (non_E0 (bsfr L1 L2 index order pim)) x' inf' := by
          rcases INF' with INF' | BOT
          · exact INF'
          · exact BOT.elim
        rcases REL with ⟨NONEMPTY1, REL⟩
        rcases REL with ⟨tr2, TRACE2, TREL, _INTACT, _STAR⟩
        rw [TRACE2]
        have SEGMENT : ∀ ta tb, tr_rel (ev_rel pim) ta tb →
            ta ≠ E0 →
            _trinf_rel (ev_rel pim)
              (upaco2 (_trinf_rel (ev_rel pim)) rr)
              (ta *** inf') (tb *** x'.T2) := by
          intro ta tb TREL
          induction TREL with
          | nil =>
              intro NONEMPTY
              exact (NONEMPTY rfl).elim
          | @cons e1 e2 ta tb EREL TREL IH =>
              intro _NONEMPTY
              apply _trinf_rel.trinf_rel_intro
              · exact EREL
              · by_cases EMPTY : ta = E0
                · subst ta
                  cases TREL
                  change upaco2 (_trinf_rel (ev_rel pim)) rr
                    inf' x'.T2
                  right
                  apply CIH
                  exact ⟨x', INFNEXT, rfl⟩
                · left
                  apply paco2_fold
                  exact IH EMPTY
        apply paco2_fold
        exact SEGMENT tr1 tr2 TREL NONEMPTY1
    apply HQ
    exact ⟨x0, INF, rfl⟩
  · let Q : L1.state → traceinf → Prop := fun s T =>
      ∃ x : bsfr_state L1 L2 index order pim,
        x.s1 = s ∧
        trinf_clos (non_E0 (bsfr L1 L2 index order pim)) x T
    have HQ : Q <2= forever_reactive2 L1 := by
      apply paco2_acc (_forever_reactive2 L1) Q Bot2
      intro rr INC CIH s T H
      rcases H with ⟨x, rfl, INF⟩
      have UNFOLD := paco2_unfold
        (_trinf_clos (non_E0 (bsfr L1 L2 index order pim)))
        (trinf_clos_mon (non_E0 (bsfr L1 L2 index order pim)))
        Bot2 x T INF
      cases UNFOLD
      case trinf_clos_intro =>
        rename_i tr inf' x' INF' REL
        have INFNEXT : trinf_clos
            (non_E0 (bsfr L1 L2 index order pim)) x' inf' := by
          rcases INF' with INF' | BOT
          · exact INF'
          · exact BOT.elim
        rcases REL with ⟨NONEMPTY, REL⟩
        rcases REL with ⟨_, _TRACE, _TREL, INTACT, STAR⟩
        apply paco2_fold
        refine ⟨x'.s1, tr, inf', INTACT, STAR, NONEMPTY, ?_, rfl⟩
        right
        apply CIH
        exact ⟨x', rfl, INFNEXT⟩
    apply forever_reactive2_forever_reactive L1
    apply HQ
    exact ⟨x0, rfl, INF⟩

@[rocq_alias backward_simulation_state_behaves]
theorem backward_simulation_state_behaves
    (S : NOSTUTTER.bsim_properties L1 L2 index order)
    (i : index) (s1 : L1.state) (s2 : L2.state)
    (beh2 : program_behavior)
    (MATCH : NOSTUTTER.bsim L1 L2 pim index order i s1 s2)
    (BEHAVES : state_behaves L2 s2 beh2) :
    ∃ pim1 beh1, state_behaves L1 s1 beh1 ∧
      observation_improves (some pim1, beh1) (some pim, beh2) := by
  classical
  have EPTM : ∀ ev1 ev2, ev_rel pim ev1 ev2 →
      (ev1 = Event_pterm ↔ ev2 = Event_pterm) := by
    intro ev1 ev2 ER
    constructor
    · intro EQ
      subst ev1
      cases ev2 <;> exact ER.symm
    · intro EQ
      subst ev2
      cases ev1 <;> exact ER
  have GMREFL : Simulation.gm_improves pim pim := by
    intro id z H
    exact H
  by_cases SAFEALONG : ∀ beh1, behav_rel pim beh1 beh2 →
      safe_along_behavior L1 s1 (behavior_app E0 beh1)
  · cases BEHAVES with
    | state_terminates t2 s2' r INTACT2 STAR2 FINAL2 =>
        have SAFESTAR : ∀ t1, tr_rel (ev_rel pim) t1 t2 →
            safe_along_behavior L1 s1
              (behavior_app t1 (Terminates E0 r)) := by
          intro t1 TREL
          have SAFEWHOLE := SAFEALONG (Terminates t1 r) (by
            change tr_rel (ev_rel pim) t1 t2 ∧ r = r
            exact ⟨TREL, rfl⟩)
          rw [behavior_app_E0] at SAFEWHOLE
          change safe_along_behavior L1 s1
            (Terminates (t1 ** E0) r)
          rw [E0_right]
          exact SAFEWHOLE
        rcases backward_simulation_star L1 L2 index order pim
            s2 t2 s2' INTACT2 STAR2 i s1 (Terminates E0 r)
            MATCH SAFESTAR with
          ⟨s1m, t1, i', TREL, STAR1, MATCH'⟩
        have INTACT1 : trace_intact t1 :=
          (Simulation.tr_rel_intact
            (ev_rel pim) t1 t2 EPTM TREL).mp INTACT2
        have SAFE_MATCH : safe L1 s1m := by
          apply safe_along_safe L1 s1m (Terminates E0 r)
          have SAFEWHOLE := SAFEALONG (Terminates t1 r) (by
            change tr_rel (ev_rel pim) t1 t2 ∧ r = r
            exact ⟨TREL, rfl⟩)
          rw [behavior_app_E0] at SAFEWHOLE
          apply star_safe_along L1 s1 (Terminates t1 r)
            t1 s1m (Terminates E0 r) INTACT1 SAFEWHOLE STAR1
          change Terminates t1 r = Terminates (t1 ** E0) r
          rw [E0_right]
        rcases match_states_final L1 L2 index order pim
            s1m s2' i' r FINAL2 MATCH' SAFE_MATCH with
          ⟨s1', STARFINAL, FINAL1⟩
        refine ⟨pim, Terminates t1 r, ?_, ?_⟩
        · apply state_behaves.state_terminates t1 s1' r
          · exact INTACT1
          · exact star_trans L1.step L1.globalenv
              s1 t1 s1m STAR1 E0 s1' t1 STARFINAL
              (E0_right t1).symm
          · exact FINAL1
        · change behavior_improves pim
              (Terminates t1 r) (Terminates t2 r) ∧
              Simulation.gm_improves pim pim
          constructor
          · left
            exact ⟨TREL, rfl⟩
          · exact GMREFL
    | state_partial_terminates t2 s2' STAR2 PTERM2 =>
        have SAFEPTERM : ∀ t1, tr_rel (ev_rel pim) t1 t2 →
            safe_along_behavior L1 s1
              (behavior_app (trace_cut_pterm t1)
                (Partial_terminates E0)) := by
          intro t1 TREL
          have SAFEWHOLE := SAFEALONG
            (Partial_terminates (trace_cut_pterm t1)) (by
              exact Simulation.tr_rel_cut_pterm
                (ev_rel pim) t1 t2 EPTM TREL)
          rw [behavior_app_E0] at SAFEWHOLE
          change safe_along_behavior L1 s1
            (Partial_terminates (trace_cut_pterm t1 ** E0))
          rw [E0_right]
          exact SAFEWHOLE
        rcases backward_simulation_star_pterm
            L1 L2 index order pim s2 t2 s2' PTERM2 STAR2
            i s1 (Partial_terminates E0) MATCH SAFEPTERM with
          ⟨s1m, t1, STAR1, tl, TREL⟩
        rcases state_behaves_exists L1 s1m with ⟨beh, BEHAVES1⟩
        by_cases INTACTTL : trace_intact tl
        · have INTACT1 : trace_intact t1 :=
            (Simulation.tr_rel_intact (ev_rel pim) t1
              (trace_cut_pterm t2 ** tl) EPTM TREL).mp
              (trace_intact_app (trace_cut_pterm t2) tl
                (trace_cut_pterm_intact t2) INTACTTL)
          refine ⟨pim, behavior_app t1 beh, ?_, ?_⟩
          · exact state_behaves_app L1 s1 t1 s1m beh
              INTACT1 STAR1 BEHAVES1
          · change behavior_improves pim (behavior_app t1 beh)
                (Partial_terminates (trace_cut_pterm t2)) ∧
                Simulation.gm_improves pim pim
            constructor
            · right
              right
              rcases Simulation.tr_rel_div_r (ev_rel pim) t1
                  (trace_cut_pterm t2) tl TREL with
                ⟨ta, tb, SPLIT, TRELA, _TRELB⟩
              refine ⟨trace_cut_pterm t2, ta, rfl, TRELA, ?_⟩
              refine ⟨behavior_app tb beh, ?_⟩
              calc
                behavior_app t1 beh = behavior_app (ta ** tb) beh :=
                  congrArg (fun tr => behavior_app tr beh) SPLIT
                _ = behavior_app ta (behavior_app tb beh) :=
                  behavior_app_assoc ta tb beh
            · exact GMREFL
        · have PTERM1 : ¬ trace_intact t1 := by
            intro INTACT1
            have INTACT_TARGET :
                trace_intact (trace_cut_pterm t2 ** tl) :=
              (Simulation.tr_rel_intact (ev_rel pim) t1
                (trace_cut_pterm t2 ** tl) EPTM TREL).mpr INTACT1
            exact INTACTTL
              (trace_intact_app_rev (trace_cut_pterm t2) tl
                INTACT_TARGET).2
          refine ⟨pim, Partial_terminates (trace_cut_pterm t1), ?_, ?_⟩
          · exact state_behaves.state_partial_terminates
              t1 s1m STAR1 PTERM1
          · change behavior_improves pim
                (Partial_terminates (trace_cut_pterm t1))
                (Partial_terminates (trace_cut_pterm t2)) ∧
                Simulation.gm_improves pim pim
            constructor
            · right
              right
              rcases Simulation.tr_rel_div_r (ev_rel pim) t1
                  (trace_cut_pterm t2) tl TREL with
                ⟨ta, tb, SPLIT, TRELA, _TRELB⟩
              have INTACTA : trace_intact ta :=
                (Simulation.tr_rel_intact (ev_rel pim) ta
                  (trace_cut_pterm t2) EPTM TRELA).mp
                  (trace_cut_pterm_intact t2)
              have CUT : trace_cut_pterm t1 =
                  ta ** trace_cut_pterm tb := by
                calc
                  trace_cut_pterm t1 =
                      trace_cut_pterm (ta ** tb) :=
                    congrArg trace_cut_pterm SPLIT
                  _ = ta ** trace_cut_pterm tb :=
                    trace_cut_pterm_intact_app ta tb INTACTA
              refine ⟨trace_cut_pterm t2, ta, rfl, TRELA, ?_⟩
              refine ⟨Partial_terminates (trace_cut_pterm tb), ?_⟩
              change Partial_terminates (trace_cut_pterm t1) =
                Partial_terminates (ta ** trace_cut_pterm tb)
              rw [CUT]
            · exact GMREFL
    | state_diverges t2 s2' INTACT2 STAR2 SILENT2 =>
        have SAFESTAR : ∀ t1, tr_rel (ev_rel pim) t1 t2 →
            safe_along_behavior L1 s1
              (behavior_app t1 (Diverges E0)) := by
          intro t1 TREL
          have SAFEWHOLE := SAFEALONG (Diverges t1) (by
            change tr_rel (ev_rel pim) t1 t2
            exact TREL)
          rw [behavior_app_E0] at SAFEWHOLE
          change safe_along_behavior L1 s1
            (Diverges (t1 ** E0))
          rw [E0_right]
          exact SAFEWHOLE
        rcases backward_simulation_star L1 L2 index order pim
            s2 t2 s2' INTACT2 STAR2 i s1 (Diverges E0)
            MATCH SAFESTAR with
          ⟨s1m, t1, i', TREL, STAR1, MATCH'⟩
        have INTACT1 : trace_intact t1 :=
          (Simulation.tr_rel_intact
            (ev_rel pim) t1 t2 EPTM TREL).mp INTACT2
        have SAFE_MATCH : safe L1 s1m := by
          apply safe_along_safe L1 s1m (Diverges E0)
          have SAFEWHOLE := SAFEALONG (Diverges t1) (by
            change tr_rel (ev_rel pim) t1 t2
            exact TREL)
          rw [behavior_app_E0] at SAFEWHOLE
          apply star_safe_along L1 s1 (Diverges t1)
            t1 s1m (Diverges E0) INTACT1 SAFEWHOLE STAR1
          change Diverges t1 = Diverges (t1 ** E0)
          rw [E0_right]
        have SILENT1 := backward_simulation_forever_silent
          L1 L2 index order pim S i' s1m s2'
          SILENT2 MATCH' SAFE_MATCH
        refine ⟨pim, Diverges t1, ?_, ?_⟩
        · exact state_behaves.state_diverges
            t1 s1m INTACT1 STAR1 SILENT1
        · change behavior_improves pim
              (Diverges t1) (Diverges t2) ∧
              Simulation.gm_improves pim pim
          constructor
          · left
            exact TREL
          · exact GMREFL
    | state_reacts T2 REACT2 =>
        have SAFEREACT : ∀ T1, trinf_rel (ev_rel pim) T1 T2 →
            safe_along_behavior L1 s1 (Reacts T1) := by
          intro T1 TREL
          have SAFEWHOLE := SAFEALONG (Reacts T1) (by
            change trinf_rel (ev_rel pim) T1 T2
            exact TREL)
          rw [behavior_app_E0] at SAFEWHOLE
          exact SAFEWHOLE
        rcases backward_simulation_forever_reactive
            L1 L2 index order pim i s1 s2 T2
            MATCH REACT2 SAFEREACT with ⟨T1, TREL, REACT1⟩
        refine ⟨pim, Reacts T1,
          state_behaves.state_reacts T1 REACT1, ?_⟩
        change behavior_improves pim (Reacts T1) (Reacts T2) ∧
          Simulation.gm_improves pim pim
        constructor
        · left
          exact TREL
        · exact GMREFL
    | state_goes_wrong t2 s2' INTACT2 STAR2 STUCK2 NOFINAL2 =>
        have SAFESTAR : ∀ t1, tr_rel (ev_rel pim) t1 t2 →
            safe_along_behavior L1 s1
              (behavior_app t1 (Goes_wrong E0)) := by
          intro t1 TREL
          have SAFEWHOLE := SAFEALONG (Goes_wrong t1) (by
            change tr_rel (ev_rel pim) t1 t2
            exact TREL)
          rw [behavior_app_E0] at SAFEWHOLE
          change safe_along_behavior L1 s1
            (Goes_wrong (t1 ** E0))
          rw [E0_right]
          exact SAFEWHOLE
        rcases backward_simulation_star L1 L2 index order pim
            s2 t2 s2' INTACT2 STAR2 i s1 (Goes_wrong E0)
            MATCH SAFESTAR with
          ⟨s1m, t1, i', TREL, STAR1, MATCH'⟩
        have INTACT1 : trace_intact t1 :=
          (Simulation.tr_rel_intact
            (ev_rel pim) t1 t2 EPTM TREL).mp INTACT2
        have SAFE_MATCH : safe L1 s1m := by
          apply safe_along_safe L1 s1m (Goes_wrong E0)
          have SAFEWHOLE := SAFEALONG (Goes_wrong t1) (by
            change tr_rel (ev_rel pim) t1 t2
            exact TREL)
          rw [behavior_app_E0] at SAFEWHOLE
          apply star_safe_along L1 s1 (Goes_wrong t1)
            t1 s1m (Goes_wrong E0) INTACT1 SAFEWHOLE STAR1
          change Goes_wrong t1 = Goes_wrong (t1 ** E0)
          rw [E0_right]
        rcases match_states_progress L1 L2 index order pim
            s1m s2' i' SAFE_MATCH MATCH' with FINAL | STEP
        · rcases FINAL with ⟨r, FINAL⟩
          exact (NOFINAL2 r FINAL).elim
        · rcases STEP with ⟨t, s2'', STEP⟩
          exact (STUCK2 t s2'' STEP).elim
  · rcases Classical.not_forall.mp SAFEALONG with ⟨beh1, HBEH⟩
    rcases Classical.not_imp.mp HBEH with ⟨BREL, NOTSAFE0⟩
    have NOTSAFE : ¬ safe_along_behavior L1 s1 beh1 := by
      intro SAFE
      apply NOTSAFE0
      rw [behavior_app_E0]
      exact SAFE
    rcases not_safe_along_behavior L1 s1 beh1 NOTSAFE with
      ⟨t, s1', INTACT, PREF, STAR, STUCK, NOFINAL⟩
    rcases prefix_tr_rel pim beh1 beh2 t BREL PREF with
      ⟨t', TREL, PREF'⟩
    refine ⟨pim, Goes_wrong t, ?_, ?_⟩
    · exact state_behaves.state_goes_wrong
        t s1' INTACT STAR STUCK NOFINAL
    · change behavior_improves pim (Goes_wrong t) beh2 ∧
          Simulation.gm_improves pim pim
      constructor
      · right
        left
        exact ⟨t, t', rfl, TREL, PREF'⟩
      · exact GMREFL

end BACKWARD_SIMULATIONS

@[rocq_alias backward_simulation_observation_improves]
theorem backward_simulation_observation_improves
    (L1 L2 : semantics) (S : NOSTUTTER.backward_simulation L1 L2)
    (obs2 : program_observation) (OBS2 : program_observes L2 obs2) :
    ∃ obs1, program_observes L1 obs1 ∧
      observation_improves obs1 obs2 := by
  classical
  cases S with
  | Backward_simulation index order props =>
      cases OBS2 with
      | program_runs s2 s2' pim beh2 INIT2 CAPTURE2 PIMAP2 BEHAVES2 =>
          by_cases INIT1 : ∃ s1, L1.initial_state s1
          · rcases INIT1 with ⟨s1_, INIT1_⟩
            rcases NOSTUTTER.bsim_properties.bsim_match_initial_states
                props s1_ INIT1_ s2 INIT2 s2' CAPTURE2 pim PIMAP2 with
              ⟨i, s1, s1', pim1, INIT1, CAPTURE1, PIMAP1,
                GMSUB, MATCH⟩
            rcases backward_simulation_state_behaves
                L1 L2 index order pim props i s1' s2' beh2
                MATCH BEHAVES2 with
              ⟨pim1', beh1, BEHAVES1, IMPROVES⟩
            refine ⟨(some pim1, beh1), ?_, ?_⟩
            · exact program_observes.program_runs
                s1 s1' pim1 beh1 INIT1 CAPTURE1 PIMAP1 BEHAVES1
            · change behavior_improves pim beh1 beh2 ∧
                  Simulation.gm_improves pim1 pim
              change behavior_improves pim beh1 beh2 ∧
                Simulation.gm_improves pim1' pim at IMPROVES
              exact ⟨IMPROVES.1, GMSUB⟩
          · refine ⟨(some (fun _ : ident => none), Goes_wrong E0), ?_, ?_⟩
            · apply program_observes.program_goes_initially_wrong
              intro s1 INIT1'
              exact INIT1 ⟨s1, INIT1'⟩
            · apply observation_improves_bot
              change Simulation.gm_improves (fun _ : ident => none) pim
              intro id z EQ
              cases EQ
      | program_goes_initially_wrong NOINIT2 =>
          refine ⟨(some (fun _ : ident => none), Goes_wrong E0), ?_, ?_⟩
          · apply program_observes.program_goes_initially_wrong
            intro s1 INIT1
            rcases NOSTUTTER.bsim_properties.bsim_initial_states_exist
                props s1 INIT1 with ⟨s2, INIT2⟩
            exact NOINIT2 s2 INIT2
          · exact observation_improves_refl
              (some (fun _ : ident => none), Goes_wrong E0)
      | program_goes_initially_capture_wrong s2 INIT2 NOCAPTURE2 =>
          rcases program_observes_exists L1 with ⟨obs1, OBS1⟩
          refine ⟨obs1, OBS1, ?_⟩
          rcases obs1 with ⟨pim1, beh1⟩
          cases pim1 <;> exact ⟨True.intro, True.intro⟩

end ClightPlus.Behaviors

namespace ClightPlus

export Behaviors
  (_forever_reactive2 forever_reactive_mon forever_reactive2
    forever_reactive2_forever_reactive forever_reactive_forever_reactive2
    star_clo star_clo_compatible _forever_silent2 forever_silent_mon
    forever_silent2 forever_silent2_forever_silent
    forever_silent_forever_silent2 _forever_silent_N2 forever_silent_N2
    forever_silent_N_mon forever_silent_N2_forever_silent_N
    forever_silent_N_forever_silent_N2
    program_behavior Terminates Partial_terminates Diverges Reacts Goes_wrong
    not_wrong intact behavior_app behavior_prefix trinf_rel pimap pimap'
    behav_rel program_observation behavior_improves gm_improves'
    observation_improves observation_improves_refl prefix_tr_rel
    prefix_tr_rel_r evval_rel_trans evval_rel_list_trans ev_rel_trans
    tr_rel_trans tr_rel_trans' trinf_rel_trans observation_improves_trans
    observation_improves_bot observation_improves_app state_behaves
    program_observes state_behaves_app reacts' build_traceinf'
    reacts_forever_reactive_rec reacts_forever_reactive
    diverges_forever_silent state_behaves_exists program_observes_exists
    match_states_final match_states_simulation match_states_progress
    safe_along_behavior safe_along_safe star_safe_along
    not_safe_along_behavior backward_simulation_star
    backward_simulation_plus backward_simulation_star_pterm
    backward_simulation_forever_silent trinf_fix trinf_unfold
    trinf_fix_unfold _trinf_fix_gen trinf_fix_gen trinf_fix_gen_unfold
    _trinf_clos trinf_clos trinf_clos_mon non_E0
    _trinf_clos_coind trinf_clos_coind bsfr_state bsfr
    backward_simulation_forever_reactive_step
    backward_simulation_forever_reactive
    backward_simulation_state_behaves
    backward_simulation_observation_improves)

end ClightPlus
