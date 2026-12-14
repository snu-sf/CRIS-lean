/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Smallstep
public import Paco.paco3
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # CompCert simulation support

Dependency slice of `CompCert-intptr/common/Simulation.v` used by
`Behaviors.v` and `STS2SmallStep.v`.
-/

namespace ClightPlus
namespace Simulation

@[rocq_alias Simulation.well_founded_clos_trans]
theorem well_founded_clos_trans
    {index : Type} (order : index → index → Prop)
    (WF : WellFounded order) :
    WellFounded (Relation.TransGen order) := by
  exact WF.transGen

@[rocq_alias Simulation.clos_t_rt]
theorem clos_t_rt
    {A : Type} (R : A → A → Prop) (x y z : A)
    (H : Relation.TransGen R x y)
    (H0 : Relation.ReflTransGen R y z) :
    Relation.TransGen R x z := by
  induction H0 with
  | refl => exact H
  | tail _ HYZ IH => exact Relation.TransGen.tail IH HYZ

@[rocq_alias Simulation.gm_improves]
def gm_improves (gm1 gm2 : ident → Option Int) : Prop :=
  ∀ id z, gm1 id = some z → gm2 id = some z

@[rocq_alias Simulation.tr_improves]
def tr_improves (ev_rel1 ev_rel2 : event → event → Prop) : Prop :=
  ∀ tr1 tr2, tr_rel ev_rel1 tr1 tr2 → tr_rel ev_rel2 tr1 tr2

@[rocq_alias Simulation.evval_rel_eq]
theorem evval_rel_eq (ev : eventval) :
    evval_rel (fun _ => none) ev ev := by
  exact ClightPlus.evval_rel_refl _ ev

@[rocq_alias Simulation.evval_list_rel_eq]
theorem evval_list_rel_eq (ev : List eventval) :
    List.Forall₂ (evval_rel (fun _ => none)) ev ev := by
  exact ClightPlus.evval_list_rel_refl _ ev

@[rocq_alias Simulation.ev_rel_eq]
theorem ev_rel_eq (ev : event) :
    ev_rel (fun _ => none) ev ev := by
  exact ClightPlus.ev_rel_refl _ ev

@[rocq_alias Simulation.tr_rel_eq]
theorem tr_rel_eq (tr : trace) :
    tr_rel (ev_rel (fun _ => none)) tr tr := by
  exact ClightPlus.tr_rel_refl _ ev_rel_eq tr

@[rocq_alias Simulation.evval_rel_refl]
theorem evval_rel_refl (pm : ident → Option Int) (ev : eventval) :
    evval_rel pm ev ev := by
  exact ClightPlus.evval_rel_refl pm ev

@[rocq_alias Simulation.evval_list_rel_refl]
theorem evval_list_rel_refl (pm : ident → Option Int)
    (ev : List eventval) :
    List.Forall₂ (evval_rel pm) ev ev := by
  exact ClightPlus.evval_list_rel_refl pm ev

@[rocq_alias Simulation.tr_rel_div_r]
theorem tr_rel_div_r (ev_rel : event → event → Prop)
    (t t1 t2 : trace) (TRREL : tr_rel ev_rel t (t1 ** t2)) :
    ∃ t1' t2', t = t1' ** t2' ∧
      tr_rel ev_rel t1' t1 ∧ tr_rel ev_rel t2' t2 := by
  induction t1 generalizing t with
  | nil =>
      change tr_rel ev_rel t (E0 ** t2) at TRREL
      rw [E0_left] at TRREL
      exact ⟨E0, t, (E0_left t).symm, .nil, TRREL⟩
  | cons hd tl IH =>
      rw [Eapp_cons] at TRREL
      change List.Forall₂ ev_rel t (hd :: (tl ** t2)) at TRREL
      cases TRREL with
      | cons HEAD TAIL =>
          rcases IH _ TAIL with ⟨t1', t2', EQ, REL1, REL2⟩
          subst EQ
          exact ⟨_ :: t1', t2', (Eapp_cons _ t1' t2').symm,
            .cons HEAD REL1, REL2⟩

@[rocq_alias Simulation.tr_rel_div_l]
theorem tr_rel_div_l (ev_rel : event → event → Prop)
    (t t1 t2 : trace) (TRREL : tr_rel ev_rel (t1 ** t2) t) :
    ∃ t1' t2', t = t1' ** t2' ∧
      tr_rel ev_rel t1 t1' ∧ tr_rel ev_rel t2 t2' := by
  induction t1 generalizing t with
  | nil =>
      change tr_rel ev_rel (E0 ** t2) t at TRREL
      rw [E0_left] at TRREL
      exact ⟨E0, t, (E0_left t).symm, .nil, TRREL⟩
  | cons hd tl IH =>
      rw [Eapp_cons] at TRREL
      change List.Forall₂ ev_rel (hd :: (tl ** t2)) t at TRREL
      cases TRREL with
      | cons HEAD TAIL =>
          rcases IH _ TAIL with ⟨t1', t2', EQ, REL1, REL2⟩
          subst EQ
          exact ⟨_ :: t1', t2', (Eapp_cons _ t1' t2').symm,
            .cons HEAD REL1, REL2⟩

@[rocq_alias Simulation.trace_cut_pterm_intact_eq]
theorem trace_cut_pterm_intact_eq (tr : trace)
    (INTACT : trace_intact tr) :
    trace_cut_pterm tr = tr := by
  have CUT := trace_cut_pterm_intact_app tr E0 INTACT
  have CUT_EMPTY : trace_cut_pterm E0 = E0 := rfl
  rw [CUT_EMPTY, E0_right] at CUT
  exact CUT

@[rocq_alias Simulation.not_intact_pterm]
theorem not_intact_pterm (tr : trace) :
    ¬ trace_intact tr ↔ Event_pterm ∈ tr := by
  unfold trace_intact
  constructor
  · intro NOTINTACT
    apply Classical.byContradiction
    intro NOTMEM
    exact NOTINTACT NOTMEM
  · intro MEM INTACT
    exact INTACT MEM

@[rocq_alias Simulation.tr_rel_pterm]
theorem tr_rel_pterm (evr : event → event → Prop)
    (tr tr' : trace)
    (EPTM : ∀ ev1 ev2, evr ev1 ev2 →
      (ev1 = Event_pterm ↔ ev2 = Event_pterm))
    (TREL : tr_rel evr tr tr') :
    ¬ trace_intact tr' ↔ ¬ trace_intact tr := by
  rw [not_intact_pterm tr', not_intact_pterm tr]
  induction TREL with
  | nil => exact Iff.rfl
  | cons ER _ IH =>
      constructor
      · intro MEM
        rcases List.mem_cons.mp MEM with HEAD | TAIL
        · apply List.mem_cons.mpr
          left
          have TARGET : _ = Event_pterm := HEAD.symm
          exact ((EPTM _ _ ER).mpr TARGET).symm
        · exact List.mem_cons.mpr (Or.inr (IH.mp TAIL))
      · intro MEM
        rcases List.mem_cons.mp MEM with HEAD | TAIL
        · apply List.mem_cons.mpr
          left
          have SOURCE : _ = Event_pterm := HEAD.symm
          exact ((EPTM _ _ ER).mp SOURCE).symm
        · exact List.mem_cons.mpr (Or.inr (IH.mpr TAIL))

@[rocq_alias Simulation.tr_rel_intact]
theorem tr_rel_intact (evr : event → event → Prop)
    (tr tr' : trace)
    (EPTM : ∀ ev1 ev2, evr ev1 ev2 →
      (ev1 = Event_pterm ↔ ev2 = Event_pterm))
    (TREL : tr_rel evr tr tr') :
    trace_intact tr' ↔ trace_intact tr := by
  constructor
  · intro INTACT' MEM
    have NOTINTACT : ¬ trace_intact tr := fun INTACT => INTACT MEM
    exact ((tr_rel_pterm evr tr tr' EPTM TREL).mpr NOTINTACT) INTACT'
  · intro INTACT MEM
    have NOTINTACT' : ¬ trace_intact tr' := fun INTACT' => INTACT' MEM
    exact ((tr_rel_pterm evr tr tr' EPTM TREL).mp NOTINTACT') INTACT

@[rocq_alias Simulation.tr_rel_cut_pterm]
theorem tr_rel_cut_pterm (evr : event → event → Prop)
    (tr tr' : trace)
    (EPTM : ∀ ev1 ev2, evr ev1 ev2 →
      (ev1 = Event_pterm ↔ ev2 = Event_pterm))
    (REL : tr_rel evr tr tr') :
    tr_rel evr (trace_cut_pterm tr) (trace_cut_pterm tr') := by
  induction REL with
  | nil => exact .nil
  | @cons x y xs ys ER REL IH =>
      by_cases XPTERM : x = Event_pterm
      · have YPTERM : y = Event_pterm := (EPTM x y ER).mp XPTERM
        subst x
        subst y
        exact .nil
      · have YPTERM : y ≠ Event_pterm := by
          intro EQ
          exact XPTERM ((EPTM x y ER).mpr EQ)
        have XINTACT : trace_intact (x :: E0) := by
          intro MEM
          rcases List.mem_cons.mp MEM with EQ | TAIL
          · exact XPTERM EQ.symm
          · exact trace_intact_E0 TAIL
        have YINTACT : trace_intact (y :: E0) := by
          intro MEM
          rcases List.mem_cons.mp MEM with EQ | TAIL
          · exact YPTERM EQ.symm
          · exact trace_intact_E0 TAIL
        have XEQ : x :: xs = (x :: E0) ** xs := by
          calc
            x :: xs = x :: (E0 ** xs) :=
              congrArg (List.cons x) (E0_left xs).symm
            _ = (x :: E0) ** xs := (Eapp_cons x E0 xs).symm
        have YEQ : y :: ys = (y :: E0) ** ys := by
          calc
            y :: ys = y :: (E0 ** ys) :=
              congrArg (List.cons y) (E0_left ys).symm
            _ = (y :: E0) ** ys := (Eapp_cons y E0 ys).symm
        rw [XEQ, YEQ]
        rw [trace_cut_pterm_intact_app (x :: E0) xs XINTACT]
        rw [trace_cut_pterm_intact_app (y :: E0) ys YINTACT]
        rw [Eapp_cons x E0, Eapp_cons y E0, E0_left, E0_left]
        exact .cons ER IH

end Simulation

namespace NOSTUTTER

open Paco
open Smallstep

section BACKWARD_SIM

variable (L1 L2 : semantics)
variable (gvmap : ident → Option Int)
variable (index : Type)
variable (order : index → index → Prop)

@[rocq_alias NOSTUTTER.bsim_step]
inductive bsim_step
    (bsim : index → L1.state → L2.state → Prop)
    (i0 : index) (st_src0 : L1.state) (st_tgt0 : L2.state) : Prop where
  | bsim_step_step
      (STEP : ∀ tr' st_tgt1, Step L2 st_tgt0 tr' st_tgt1 →
        (∃ st_src1 tr i1,
          tr_rel (ev_rel gvmap) tr tr' ∧
          (Plus L1 st_src0 tr st_src1 ∨
            (Star L1 st_src0 tr st_src1 ∧ order i1 i0)) ∧
          bsim i1 st_src1 st_tgt1) ∨
        (∃ st_src1 tr,
          ¬ trace_intact tr' ∧
          Star L1 st_src0 tr st_src1 ∧
          ∃ tl, tr_rel (ev_rel gvmap) tr (trace_cut_pterm tr' ** tl)))
      (FINAL : ∀ retv, L2.final_state st_tgt0 retv →
        ∃ st_src1,
          Star L1 st_src0 E0 st_src1 ∧
          L1.final_state st_src1 retv)
      (PROGRESS :
        (∃ retv, L2.final_state st_tgt0 retv) ∨
        (∃ tr st', Step L2 st_tgt0 tr st')) :
      bsim_step bsim i0 st_src0 st_tgt0

@[rocq_alias NOSTUTTER._bsim]
inductive _bsim
    (bsim : index → L1.state → L2.state → Prop) :
    index → L1.state → L2.state → Prop where
  | bsim_intro (i0 : index) (st_src0 : L1.state) (st_tgt0 : L2.state)
      (STEP : safe L1 st_src0 →
        bsim_step L1 L2 gvmap index order bsim i0 st_src0 st_tgt0) :
      _bsim bsim i0 st_src0 st_tgt0

@[rocq_alias NOSTUTTER.bsim]
def bsim : index → L1.state → L2.state → Prop :=
  paco3 (_bsim L1 L2 gvmap index order) Bot3

@[rocq_alias NOSTUTTER.bsim_mon]
theorem bsim_mon : monotone3 (_bsim L1 L2 gvmap index order) := by
  intro i0 st_src0 st_tgt0 r r' IN LE
  cases IN with
  | bsim_intro STEP =>
      apply _bsim.bsim_intro i0 st_src0 st_tgt0
      intro SAFESRC
      cases STEP SAFESRC with
      | bsim_step_step STEP FINAL PROGRESS =>
          apply bsim_step.bsim_step_step
          · intro tr' st_tgt1 STEPTGT
            rcases STEP tr' st_tgt1 STEPTGT with MATCH | PTERM
            · left
              rcases MATCH with
                ⟨st_src1, tr, i1, TREL, STEPS, BSIM⟩
              exact ⟨st_src1, tr, i1, TREL, STEPS,
                LE i1 st_src1 st_tgt1 BSIM⟩
            · exact Or.inr PTERM
          · exact FINAL
          · exact PROGRESS

end BACKWARD_SIM

@[rocq_alias NOSTUTTER.bsim_properties]
structure bsim_properties (L1 L2 : semantics)
    (index : Type) (order : index → index → Prop) : Prop where
  bsim_order_wf : WellFounded order
  bsim_initial_states_exist : ∀ st_init_src,
    L1.initial_state st_init_src →
    ∃ st_init_tgt, L2.initial_state st_init_tgt
  bsim_match_initial_states : ∀ st_init_src_,
    L1.initial_state st_init_src_ →
    ∀ st_init_tgt,
    L2.initial_state st_init_tgt →
    ∀ st_init_tgt1,
    L2.initial_capture st_init_tgt st_init_tgt1 →
    ∀ gmtgt,
    L2.initial_pimap st_init_tgt1 = gmtgt →
    ∃ i0 st_init_src st_init_src1 gmsrc,
      L1.initial_state st_init_src ∧
      L1.initial_capture st_init_src st_init_src1 ∧
      L1.initial_pimap st_init_src1 = gmsrc ∧
      Simulation.gm_improves gmsrc gmtgt ∧
      bsim L1 L2 gmtgt index order i0 st_init_src1 st_init_tgt1

@[rocq_alias NOSTUTTER.backward_simulation]
inductive backward_simulation (L1 L2 : semantics) : Prop where
  | Backward_simulation (index : Type) (order : index → index → Prop)
      (props : bsim_properties L1 L2 index order) :
      backward_simulation L1 L2

end NOSTUTTER

namespace Simulation

open Paco
open Smallstep

section BACKWARD_SIM

variable (L1 L2 : semantics)
variable (gvmap : ident → Option Int)
variable (index : Type)
variable (order : index → index → Prop)

@[rocq_alias Simulation.bsim_step]
inductive bsim_step
    (bsim : index → L1.state → L2.state → Prop)
    (i0 : index) (st_src0 : L1.state) (st_tgt0 : L2.state) : Prop where
  | bsim_step_step
      (STEP : ∀ tr' st_tgt1, Step L2 st_tgt0 tr' st_tgt1 →
        (∃ st_src1 tr i1,
          tr_rel (ev_rel gvmap) tr tr' ∧
          (Plus L1 st_src0 tr st_src1 ∨
            (Star L1 st_src0 tr st_src1 ∧ order i1 i0)) ∧
          bsim i1 st_src1 st_tgt1) ∨
        (∃ st_src1 tr,
          ¬ trace_intact tr' ∧
          Star L1 st_src0 tr st_src1 ∧
          ∃ tl, tr_rel (ev_rel gvmap) tr (trace_cut_pterm tr' ** tl)))
      (FINAL : ∀ retv, L2.final_state st_tgt0 retv →
        ∃ st_src1,
          Star L1 st_src0 E0 st_src1 ∧
          L1.final_state st_src1 retv)
      (PROGRESS :
        (∃ retv, L2.final_state st_tgt0 retv) ∨
        (∃ tr st', Step L2 st_tgt0 tr st')) :
      bsim_step bsim i0 st_src0 st_tgt0
  | bsim_step_stutter
      (i1 : index) (st_src1 : L1.state)
      (ORD : order i1 i0)
      (STAR : Star L1 st_src0 E0 st_src1)
      (BSIM : bsim i1 st_src1 st_tgt0) :
      bsim_step bsim i0 st_src0 st_tgt0

@[rocq_alias Simulation._bsim]
inductive _bsim
    (bsim : index → L1.state → L2.state → Prop) :
    index → L1.state → L2.state → Prop where
  | bsim_intro (i0 : index) (st_src0 : L1.state) (st_tgt0 : L2.state)
      (STEP : safe L1 st_src0 →
        bsim_step L1 L2 gvmap index order bsim i0 st_src0 st_tgt0) :
      _bsim bsim i0 st_src0 st_tgt0

@[rocq_alias Simulation.bsim]
def bsim : index → L1.state → L2.state → Prop :=
  paco3 (_bsim L1 L2 gvmap index order) Bot3

@[rocq_alias Simulation.bsim_mon]
theorem bsim_mon : monotone3 (_bsim L1 L2 gvmap index order) := by
  intro i0 st_src0 st_tgt0 r r' IN LE
  cases IN with
  | bsim_intro STEP =>
      apply _bsim.bsim_intro i0 st_src0 st_tgt0
      intro SAFESRC
      cases STEP SAFESRC with
      | bsim_step_step STEP FINAL PROGRESS =>
          apply bsim_step.bsim_step_step
          · intro tr' st_tgt1 STEPTGT
            rcases STEP tr' st_tgt1 STEPTGT with MATCH | PTERM
            · left
              rcases MATCH with
                ⟨st_src1, tr, i1, TREL, STEPS, BSIM⟩
              exact ⟨st_src1, tr, i1, TREL, STEPS,
                LE i1 st_src1 st_tgt1 BSIM⟩
            · exact Or.inr PTERM
          · exact FINAL
          · exact PROGRESS
      | bsim_step_stutter i1 st_src1 ORD STAR BSIM =>
          exact bsim_step.bsim_step_stutter i1 st_src1 ORD STAR
            (LE i1 st_src1 st_tgt0 BSIM)

end BACKWARD_SIM

@[rocq_alias Simulation.unboundedOrd]
def unboundedOrd (A : Type) (order : A → A → Prop) : Prop :=
  ∀ a, ∃ a', order a a'

@[rocq_alias Simulation.unbdd_lex_ord]
theorem unbdd_lex_ord
    (A B : Type) (ordA : A → A → Prop)
    (ordB : B → B → Prop)
    (UNBDDA : unboundedOrd A ordA)
    (UNBDDB : unboundedOrd B ordB) :
    unboundedOrd (A × B) (Coqlib.lex_ord ordA ordB) := by
  intro a
  rcases a with ⟨a, b⟩
  rcases UNBDDA a with ⟨a', HA⟩
  rcases UNBDDB b with ⟨b', _HB⟩
  exact ⟨(a', b'), Coqlib.lex_ord.lex_ord_left a b a' b' HA⟩

@[rocq_alias Simulation.bsim_properties]
structure bsim_properties (L1 L2 : semantics)
    (index : Type) (order : index → index → Prop) : Prop where
  bsim_order_wf : WellFounded order
  bsim_initial_states_exist : ∀ st_init_src,
    L1.initial_state st_init_src →
    ∃ st_init_tgt, L2.initial_state st_init_tgt
  bsim_match_initial_states : ∀ st_init_src_,
    L1.initial_state st_init_src_ →
    ∀ st_init_tgt,
    L2.initial_state st_init_tgt →
    ∀ st_init_tgt1,
    L2.initial_capture st_init_tgt st_init_tgt1 →
    ∀ gmtgt,
    L2.initial_pimap st_init_tgt1 = gmtgt →
    ∃ i0 st_init_src st_init_src1 gmsrc,
      L1.initial_state st_init_src ∧
      L1.initial_capture st_init_src st_init_src1 ∧
      L1.initial_pimap st_init_src1 = gmsrc ∧
      gm_improves gmsrc gmtgt ∧
      bsim L1 L2 gmtgt index order i0 st_init_src1 st_init_tgt1

@[rocq_alias Simulation.backward_simulation]
inductive backward_simulation (L1 L2 : semantics) : Prop where
  | Backward_simulation (index : Type) (order : index → index → Prop)
      (props : bsim_properties L1 L2 index order) :
      backward_simulation L1 L2

/-! ## Auxiliary lemmas for event relations -/

@[rocq_alias Simulation.evval_rel_mon]
theorem evval_rel_mon
    (gm gm' : ident → Option Int) (GIMP : gm_improves gm gm') :
    ∀ ev1 ev2, evval_rel gm ev1 ev2 → evval_rel gm' ev1 ev2 := by
  intro ev1 ev2 REL
  cases ev1 with
  | EVint _ => exact REL
  | EVlong _ => exact REL
  | EVfloat _ => exact REL
  | EVsingle _ => exact REL
  | EVptr_global id ofs =>
      have TOINT_MON : ∀ v, to_int_ev id ofs gm = some v →
          to_int_ev id ofs gm' = some v := by
        intro v TOINT
        unfold to_int_ev at TOINT ⊢
        cases HGM : gm id with
        | none => simp [HGM] at TOINT
        | some addr =>
            have HGM' : gm' id = some addr := GIMP id addr HGM
            rw [HGM] at TOINT
            rw [HGM']
            exact TOINT
      cases ev2 with
      | EVint i =>
          change Archi.ptr64 = false ∧
            to_int_ev id ofs gm = some (Vint i) at REL
          change Archi.ptr64 = false ∧
            to_int_ev id ofs gm' = some (Vint i)
          exact ⟨REL.1, TOINT_MON (Vint i) REL.2⟩
      | EVlong i =>
          change Archi.ptr64 = true ∧
            to_int_ev id ofs gm = some (Vlong i) at REL
          change Archi.ptr64 = true ∧
            to_int_ev id ofs gm' = some (Vlong i)
          exact ⟨REL.1, TOINT_MON (Vlong i) REL.2⟩
      | EVfloat _ => exact REL
      | EVsingle _ => exact REL
      | EVptr_global _ _ => exact REL

@[rocq_alias Simulation.evval_list_rel_mon]
theorem evval_list_rel_mon
    (gm gm' : ident → Option Int) (GIMP : gm_improves gm gm') :
    ∀ ev1 ev2, List.Forall₂ (evval_rel gm) ev1 ev2 →
      List.Forall₂ (evval_rel gm') ev1 ev2 := by
  intro ev1 ev2 REL
  induction REL with
  | nil => exact .nil
  | cons HEAD _TAIL IH =>
      exact .cons (evval_rel_mon gm gm' GIMP _ _ HEAD) IH

@[rocq_alias Simulation.ev_rel_mon]
theorem ev_rel_mon
    (gm gm' : ident → Option Int) (GIMP : gm_improves gm gm') :
    ∀ ev1 ev2, ev_rel gm ev1 ev2 → ev_rel gm' ev1 ev2 := by
  intro ev1 ev2 REL
  cases ev1 with
  | Event_pterm => exact REL
  | Event_syscall name1 args1 res1 =>
      cases ev2 with
      | Event_pterm => exact REL
      | Event_syscall name2 args2 res2 =>
          change name1 = name2 ∧
            List.Forall₂ (evval_rel gm) args1 args2 ∧
            evval_rel gm res1 res2 at REL
          change name1 = name2 ∧
            List.Forall₂ (evval_rel gm') args1 args2 ∧
            evval_rel gm' res1 res2
          exact ⟨REL.1,
            evval_list_rel_mon gm gm' GIMP _ _ REL.2.1,
            evval_rel_mon gm gm' GIMP _ _ REL.2.2⟩
      | Event_vload _ _ _ _ => exact REL
      | Event_vstore _ _ _ _ => exact REL
      | Event_annot _ _ => exact REL
  | Event_vload chunk1 id1 ofs1 res1 =>
      cases ev2 with
      | Event_vload chunk2 id2 ofs2 res2 =>
          change chunk1 = chunk2 ∧ id1 = id2 ∧ ofs1 = ofs2 ∧
            evval_rel gm res1 res2 at REL
          change chunk1 = chunk2 ∧ id1 = id2 ∧ ofs1 = ofs2 ∧
            evval_rel gm' res1 res2
          exact ⟨REL.1, REL.2.1, REL.2.2.1,
            evval_rel_mon gm gm' GIMP _ _ REL.2.2.2⟩
      | _ => exact REL
  | Event_vstore chunk1 id1 ofs1 arg1 =>
      cases ev2 with
      | Event_vstore chunk2 id2 ofs2 arg2 =>
          change chunk1 = chunk2 ∧ id1 = id2 ∧ ofs1 = ofs2 ∧
            evval_rel gm arg1 arg2 at REL
          change chunk1 = chunk2 ∧ id1 = id2 ∧ ofs1 = ofs2 ∧
            evval_rel gm' arg1 arg2
          exact ⟨REL.1, REL.2.1, REL.2.2.1,
            evval_rel_mon gm gm' GIMP _ _ REL.2.2.2⟩
      | _ => exact REL
  | Event_annot text1 args1 =>
      cases ev2 with
      | Event_annot text2 args2 =>
          change text1 = text2 ∧
            List.Forall₂ (evval_rel gm) args1 args2 at REL
          change text1 = text2 ∧
            List.Forall₂ (evval_rel gm') args1 args2
          exact ⟨REL.1,
            evval_list_rel_mon gm gm' GIMP _ _ REL.2⟩
      | _ => exact REL

@[rocq_alias Simulation.tr_rel_mon]
theorem tr_rel_mon
    (ev_rel1 ev_rel2 : event → event → Prop)
    (EIMP : ∀ ev1 ev2, ev_rel1 ev1 ev2 → ev_rel2 ev1 ev2) :
    ∀ tr1 tr2, tr_rel ev_rel1 tr1 tr2 →
      tr_rel ev_rel2 tr1 tr2 := by
  intro tr1 tr2 REL
  induction REL with
  | nil => exact .nil
  | cons HEAD _TAIL IH => exact .cons (EIMP _ _ HEAD) IH

@[rocq_alias Simulation.tr_improves_trans]
theorem tr_improves_trans
    (ev_rel1 ev_rel2 ev_rel3 : event → event → Prop)
    (TR1 : tr_improves ev_rel1 ev_rel2)
    (TR2 : tr_improves ev_rel2 ev_rel3) :
    tr_improves ev_rel1 ev_rel3 := by
  intro tr1 tr2 REL
  exact TR2 tr1 tr2 (TR1 tr1 tr2 REL)

/-! ## Monotonicity of backward simulations -/

@[rocq_alias Simulation.bsim_mon_rel]
theorem bsim_mon_rel
    (L1 L2 : semantics)
    (gm gm' : ident → Option Int)
    (index1 index2 : Type)
    (order1 : index1 → index1 → Prop)
    (order2 : index2 → index2 → Prop)
    (inj : index1 → index2)
    (TIMP : gm_improves gm gm')
    (DIMP : ∀ i1 i2, order1 i1 i2 → order2 (inj i1) (inj i2))
    (i : index1) :
    ∀ st_src st_tgt,
      bsim L1 L2 gm index1 order1 i st_src st_tgt →
      bsim L1 L2 gm' index2 order2 (inj i) st_src st_tgt := by
  let l : index2 → L1.state → L2.state → Prop :=
    fun j st_src st_tgt =>
      ∃ i, j = inj i ∧
        bsim L1 L2 gm index1 order1 i st_src st_tgt
  intro st_src0 st_tgt0 MATCH0
  apply paco3_acc (_bsim L1 L2 gm' index2 order2) l Bot3
  · intro rr _INC CIH j st_src st_tgt MATCH
    rcases MATCH with ⟨i, rfl, MATCH⟩
    apply paco3_fold (_bsim L1 L2 gm' index2 order2) rr
    have UNFOLD := paco3_unfold
      (_bsim L1 L2 gm index1 order1)
      (bsim_mon L1 L2 gm index1 order1)
      Bot3 i st_src st_tgt MATCH
    cases UNFOLD with
    | bsim_intro STEP =>
        apply _bsim.bsim_intro (inj i) st_src st_tgt
        intro SAFESRC
        cases STEP SAFESRC with
        | bsim_step_step STEP FINAL PROGRESS =>
            apply bsim_step.bsim_step_step
            · intro tr' st_tgt1 STEPTGT
              rcases STEP tr' st_tgt1 STEPTGT with MATCHSTEP | PTERM
              · left
                rcases MATCHSTEP with
                  ⟨st_src1, tr, i1, TREL, STEPS, MATCH1⟩
                rcases MATCH1 with MATCH1 | BOT
                · refine ⟨st_src1, tr, inj i1, ?_, ?_, ?_⟩
                  · exact tr_rel_mon
                      (ev_rel gm) (ev_rel gm')
                      (ev_rel_mon gm gm' TIMP) tr tr' TREL
                  · rcases STEPS with PLUS | ⟨STAR, ORD⟩
                    · exact Or.inl PLUS
                    · exact Or.inr ⟨STAR, DIMP i1 i ORD⟩
                  · exact Or.inr
                      (CIH (inj i1) st_src1 st_tgt1
                        ⟨i1, rfl, MATCH1⟩)
                · exact BOT.elim
              · right
                rcases PTERM with
                  ⟨st_src1, tr, NOTINTACT, STAR, tl, TREL⟩
                refine ⟨st_src1, tr, NOTINTACT, STAR, tl, ?_⟩
                exact tr_rel_mon
                  (ev_rel gm) (ev_rel gm')
                  (ev_rel_mon gm gm' TIMP)
                  tr (trace_cut_pterm tr' ** tl) TREL
            · exact FINAL
            · exact PROGRESS
        | bsim_step_stutter i1 st_src1 ORD STAR MATCH1 =>
            rcases MATCH1 with MATCH1 | BOT
            · exact bsim_step.bsim_step_stutter
                (inj i1) st_src1 (DIMP i1 i ORD) STAR
                (Or.inr (CIH (inj i1) st_src1 st_tgt
                  ⟨i1, rfl, MATCH1⟩))
            · exact BOT.elim
  · exact ⟨i, rfl, MATCH0⟩

@[rocq_alias Simulation.bsim_properties_mon_rel]
theorem bsim_properties_mon_rel
    (L1 L2 : semantics)
    (index1 index2 : Type)
    (order1 : index1 → index1 → Prop)
    (order2 : index2 → index2 → Prop)
    (inj : index1 → index2)
    (DIMP : ∀ i1 i2, order1 i1 i2 → order2 (inj i1) (inj i2))
    (WF : WellFounded order2) :
    bsim_properties L1 L2 index1 order1 →
      bsim_properties L1 L2 index2 order2 := by
  intro PROPS
  refine {
    bsim_order_wf := WF
    bsim_initial_states_exist := PROPS.bsim_initial_states_exist
    bsim_match_initial_states := ?_
  }
  intro st_init_src_ INITSRC st_init_tgt INITTGT
    st_init_tgt1 TGTCAP gmtgt GVMAPTGT
  rcases PROPS.bsim_match_initial_states
      st_init_src_ INITSRC st_init_tgt INITTGT
      st_init_tgt1 TGTCAP gmtgt GVMAPTGT with
    ⟨i0, st_init_src, st_init_src1, gmsrc,
      INITSRC', SRCCAP, GVMAPSRC, GMSUB, MATCH⟩
  refine ⟨inj i0, st_init_src, st_init_src1, gmsrc,
    INITSRC', SRCCAP, GVMAPSRC, GMSUB, ?_⟩
  apply bsim_mon_rel
    L1 L2 gmtgt gmtgt index1 index2 order1 order2 inj
  · intro id z H
    exact H
  · exact DIMP
  · exact MATCH

@[rocq_alias Simulation.tc_mon]
theorem tc_mon
    {idx : Type} (order order2 : idx → idx → Prop)
    (i i' : idx) (ORD : Relation.TransGen order i i')
    (ORDLE : ∀ x y, order x y → order2 x y) :
    Relation.TransGen order2 i i' := by
  induction ORD with
  | single H => exact Relation.TransGen.single (ORDLE _ _ H)
  | tail _ H IH => exact Relation.TransGen.tail IH (ORDLE _ _ H)

/-! ## Deterministic and internal transition fragments -/

@[rocq_alias Simulation.single_events_at]
def single_events_at (L : semantics) (s : L.state) : Prop :=
  ∀ t s', Step L s t s' → t.length ≤ 1

@[rocq_alias Simulation.Dfinal_state]
inductive Dfinal_state (L : semantics) (st : L.state) (retv : int) : Prop where
  | Dfinal_state_intro
      (FINAL : L.final_state st retv)
      (DTM : ∀ retv0 retv1,
        L.final_state st retv0 → L.final_state st retv1 →
          retv0 = retv1)
      (DTM' : ∀ retv0, L.final_state st retv0 → Nostep L st) :
      Dfinal_state L st retv

@[rocq_alias Simulation.Dinitial_state]
inductive Dinitial_state (L : semantics) (st : L.state) : Prop where
  | Dinitial_state_intro
      (INIT : L.initial_state st)
      (DTM : ∀ st0 st1,
        L.initial_state st0 → L.initial_state st1 → st0 = st1) :
      Dinitial_state L st

@[rocq_alias Simulation.receptive_at]
structure receptive_at (L : semantics) (s : L.state) : Prop where
  sr_receptive_at : ∀ t1 s1 t2,
    Step L s t1 s1 → match_traces L.symbolenv t1 t2 →
      ∃ s2, Step L s t2 s2
  sr_traces_at : single_events_at L s

@[rocq_alias Simulation.deterministic_at]
structure deterministic_at (L : semantics) (s : L.state) : Prop where
  sd_deterministic_at : ∀ t1 s1 t2 s2,
    Step L s t1 s1 → Step L s t2 s2 →
      t1 = t2 ∧ s1 = s2
  sd_deterministic_at_final : ∀ tr s' retv,
    L.final_state s retv → Step L s tr s' → False
  sd_deterministic_traces_at : single_events_at L s

@[rocq_alias Simulation.determinate_at]
structure determinate_at (L : semantics) (s : L.state) : Prop where
  sd_determ_at : ∀ t1 s1 t2 s2,
    Step L s t1 s1 → Step L s t2 s2 →
      match_traces L.symbolenv t1 t2 ∧ (t1 = t2 → s1 = s2)
  sd_determ_at_final : ∀ tr s' retv,
    L.final_state s retv → Step L s tr s' → False
  sd_traces_at : single_events_at L s

@[rocq_alias Simulation.DStep]
def DStep (L : semantics) : L.state → trace → L.state → Prop :=
  fun s1 t s2 => deterministic_at L s1 ∧ Step L s1 t s2

@[rocq_alias Simulation.DStar]
def DStar (L : semantics) : L.state → trace → L.state → Prop :=
  Smallstep.star (fun _ => DStep L) L.globalenv

@[rocq_alias Simulation.DStarN]
def DStarN (L : semantics) : Nat → L.state → trace → L.state → Prop :=
  Smallstep.starN (fun _ => DStep L) L.globalenv

@[rocq_alias Simulation.DPlus]
def DPlus (L : semantics) : L.state → trace → L.state → Prop :=
  Smallstep.plus (fun _ => DStep L) L.globalenv

@[rocq_alias Simulation.tr_improves_refl]
theorem tr_improves_refl (ev_rel : event → event → Prop) :
    tr_improves ev_rel ev_rel := by
  intro tr1 tr2 REL
  induction REL with
  | nil => exact .nil
  | cons HEAD _TAIL IH => exact .cons HEAD IH

@[rocq_alias Simulation.is_internal]
def is_internal (L : semantics) : L.genvtype → L.state → Prop :=
  fun ge s => ¬ L.is_external ge s

@[rocq_alias Simulation.IStep]
def IStep (L : semantics) : L.state → trace → L.state → Prop :=
  fun s1 t s2 => is_internal L L.globalenv s1 ∧ Step L s1 t s2

@[rocq_alias Simulation.IStar]
def IStar (L : semantics) : L.state → trace → L.state → Prop :=
  Smallstep.star (fun _ => IStep L) L.globalenv

@[rocq_alias Simulation.IStarN]
def IStarN (L : semantics) : Nat → L.state → trace → L.state → Prop :=
  Smallstep.starN (fun _ => IStep L) L.globalenv

@[rocq_alias Simulation.IPlus]
def IPlus (L : semantics) : L.state → trace → L.state → Prop :=
  Smallstep.plus (fun _ => IStep L) L.globalenv

/-! ## Mixed simulations -/

section MIXED_SIM

variable (L1 L2 : semantics)
variable (gvmap : ident → Option Int)
variable (index : Type)
variable (order : index → index → Prop)

@[rocq_alias Simulation.fsim_step]
inductive fsim_step
    (xsim : index → L1.state → L2.state → Prop)
    (i0 : index) (st_src0 : L1.state) (st_tgt0 : L2.state) : Prop where
  | fsim_step_step
      (STEP : ∀ st_src1 tr, Step L1 st_src0 tr st_src1 →
        ∃ i1 tr' st_tgt1,
          tr_rel (ev_rel gvmap) tr tr' ∧
          ((DPlus L2 st_tgt0 tr' st_tgt1 ∧
              receptive_at L1 st_src0) ∨
            (st_tgt0 = st_tgt1 ∧ tr' = E0 ∧ order i1 i0)) ∧
          xsim i1 st_src1 st_tgt1)
      (FINAL : ∀ retv, L1.final_state st_src0 retv →
        Dfinal_state L2 st_tgt0 retv) :
      fsim_step xsim i0 st_src0 st_tgt0
  | fsim_step_stutter
      (i1 : index) (st_tgt1 : L2.state)
      (PLUS : DPlus L2 st_tgt0 E0 st_tgt1 ∧ order i1 i0)
      (XSIM : xsim i1 st_src0 st_tgt1) :
      fsim_step xsim i0 st_src0 st_tgt0

@[rocq_alias Simulation._xsim_forward]
inductive _xsim_forward
    (xsim : index → L1.state → L2.state → Prop) :
    index → L1.state → L2.state → Prop where
  | _xsim_forward_intro
      (i0 : index) (st_src0 : L1.state) (st_tgt0 : L2.state)
      (STEP : fsim_step L1 L2 gvmap index order xsim
        i0 st_src0 st_tgt0) :
      _xsim_forward xsim i0 st_src0 st_tgt0

@[rocq_alias Simulation._xsim_backward]
inductive _xsim_backward
    (xsim : index → L1.state → L2.state → Prop) :
    index → L1.state → L2.state → Prop where
  | _xsim_backward_intro
      (i0 : index) (st_src0 : L1.state) (st_tgt0 : L2.state)
      (STEP : safe L1 st_src0 →
        bsim_step L1 L2 gvmap index order xsim i0 st_src0 st_tgt0) :
      _xsim_backward xsim i0 st_src0 st_tgt0

@[rocq_alias Simulation._xsim]
def _xsim
    (xsim : index → L1.state → L2.state → Prop) :
    index → L1.state → L2.state → Prop :=
  fun i st_src st_tgt =>
    _xsim_forward L1 L2 gvmap index order xsim i st_src st_tgt ∨
    _xsim_backward L1 L2 gvmap index order xsim i st_src st_tgt

@[rocq_alias Simulation.xsim]
def xsim : index → L1.state → L2.state → Prop :=
  paco3 (_xsim L1 L2 gvmap index order) Bot3

@[rocq_alias Simulation._xsim_forward_mon]
theorem _xsim_forward_mon :
    monotone3 (_xsim_forward L1 L2 gvmap index order) := by
  intro i0 st_src0 st_tgt0 r r' IN LE
  cases IN with
  | _xsim_forward_intro STEP =>
      apply _xsim_forward._xsim_forward_intro
      cases STEP with
      | fsim_step_step STEP FINAL =>
          apply fsim_step.fsim_step_step
          · intro st_src1 tr STEPSRC
            rcases STEP st_src1 tr STEPSRC with
              ⟨i1, tr', st_tgt1, TRREL, STEPS, XSIM⟩
            exact ⟨i1, tr', st_tgt1, TRREL, STEPS,
              LE i1 st_src1 st_tgt1 XSIM⟩
          · exact FINAL
      | fsim_step_stutter i1 st_tgt1 PLUS XSIM =>
          exact fsim_step.fsim_step_stutter i1 st_tgt1 PLUS
            (LE i1 st_src0 st_tgt1 XSIM)

@[rocq_alias Simulation._xsim_backward_mon]
theorem _xsim_backward_mon :
    monotone3 (_xsim_backward L1 L2 gvmap index order) := by
  intro i0 st_src0 st_tgt0 r r' IN LE
  cases IN with
  | _xsim_backward_intro STEP =>
      apply _xsim_backward._xsim_backward_intro
      intro SAFESRC
      cases STEP SAFESRC with
      | bsim_step_step STEP FINAL PROGRESS =>
          apply bsim_step.bsim_step_step
          · intro tr' st_tgt1 STEPTGT
            rcases STEP tr' st_tgt1 STEPTGT with MATCH | PTERM
            · left
              rcases MATCH with
                ⟨st_src1, tr, i1, TREL, STEPS, XSIM⟩
              exact ⟨st_src1, tr, i1, TREL, STEPS,
                LE i1 st_src1 st_tgt1 XSIM⟩
            · exact Or.inr PTERM
          · exact FINAL
          · exact PROGRESS
      | bsim_step_stutter i1 st_src1 ORD STAR XSIM =>
          exact bsim_step.bsim_step_stutter i1 st_src1 ORD STAR
            (LE i1 st_src1 st_tgt0 XSIM)

@[rocq_alias Simulation.xsim_mon]
theorem xsim_mon : monotone3 (_xsim L1 L2 gvmap index order) := by
  intro i0 st_src0 st_tgt0 r r' IN LE
  rcases IN with FORWARD | BACKWARD
  · exact Or.inl
      (_xsim_forward_mon L1 L2 gvmap index order
        i0 st_src0 st_tgt0 r r' FORWARD LE)
  · exact Or.inr
      (_xsim_backward_mon L1 L2 gvmap index order
        i0 st_src0 st_tgt0 r r' BACKWARD LE)

end MIXED_SIM

@[rocq_alias Simulation.xsim_init_sim]
inductive xsim_init_sim (L1 L2 : semantics)
    (index : Type) (order : index → index → Prop) : Prop where
  | xsim_init_forward
      (INITSIM : ∀ st_init_src, L1.initial_state st_init_src →
        ∃ st_init_tgt,
          Dinitial_state L2 st_init_tgt ∧
          ∀ st_init_tgt1,
            L2.initial_capture st_init_tgt st_init_tgt1 →
            ∀ gmtgt, L2.initial_pimap st_init_tgt1 = gmtgt →
              ∃ i1 st_init_src1 gmsrc,
                L1.initial_capture st_init_src st_init_src1 ∧
                L1.initial_pimap st_init_src1 = gmsrc ∧
                gm_improves gmsrc gmtgt ∧
                xsim L1 L2 gmtgt index order i1
                  st_init_src1 st_init_tgt1) :
      xsim_init_sim L1 L2 index order
  | xsim_init_backward
      (INITEXISTS : ∀ st_init_src, L1.initial_state st_init_src →
        ∃ st_init_tgt, L2.initial_state st_init_tgt)
      (INITSIM : ∀ st_init_src_, L1.initial_state st_init_src_ →
        ∀ st_init_tgt, L2.initial_state st_init_tgt →
        ∀ st_init_tgt1,
          L2.initial_capture st_init_tgt st_init_tgt1 →
          ∀ gmtgt, L2.initial_pimap st_init_tgt1 = gmtgt →
            ∃ i0 st_init_src st_init_src1 gmsrc,
              L1.initial_state st_init_src ∧
              L1.initial_capture st_init_src st_init_src1 ∧
              L1.initial_pimap st_init_src1 = gmsrc ∧
              gm_improves gmsrc gmtgt ∧
              xsim L1 L2 gmtgt index order i0
                st_init_src1 st_init_tgt1) :
      xsim_init_sim L1 L2 index order

@[rocq_alias Simulation.xsim_properties]
structure xsim_properties (L1 L2 : semantics)
    (index : Type) (order : index → index → Prop) : Prop where
  xsim_order_wf : WellFounded order
  xsim_order_unbounded : unboundedOrd index order
  xsim_initial_states_sim : xsim_init_sim L1 L2 index order
  xsim_public_preserved : ∀ id,
    L2.symbolenv.public_symbol id = L1.symbolenv.public_symbol id

@[rocq_alias Simulation.mixed_simulation]
inductive mixed_simulation (L1 L2 : semantics) : Prop where
  | Mixed_simulation (index : Type) (order : index → index → Prop)
      (props : xsim_properties L1 L2 index order) :
      mixed_simulation L1 L2

section MIXED_TO_BACKWARD

variable (L1 L2 : semantics)
variable (index : Type)
variable (order : index → index → Prop)
variable (XSIM : xsim_properties L1 L2 index order)
variable (st_init_tgt st_init_tgt1 : L2.state)
variable (TINIT1 : L2.initial_state st_init_tgt)
variable (ICAP1 : L2.initial_capture st_init_tgt st_init_tgt1)

@[rocq_alias Simulation.gmtgt]
def gmtgt : ident → Option Int :=
  L2.initial_pimap st_init_tgt1

@[rocq_alias Simulation.ev_rel2]
def ev_rel2 : event → event → Prop :=
  ev_rel (gmtgt L2 st_init_tgt1)

@[rocq_alias Simulation.x2b_index]
inductive x2b_index : Type where
  | X2BI_before (n : Nat)
  | X2BI_after (n : Nat) (i : index)

@[rocq_alias Simulation.x2b_order]
inductive x2b_order : x2b_index index → x2b_index index → Prop where
  | x2b_order_before (n n' : Nat) (LT : n' < n) :
      x2b_order (.X2BI_before n') (.X2BI_before n)
  | x2b_order_after (n n' : Nat) (i : index) (LT : n' < n) :
      x2b_order (.X2BI_after n' i) (.X2BI_after n i)
  | x2b_order_after' (n m : Nat) (i' i : index)
      (ORD : Relation.TransGen order i' i) :
      x2b_order (.X2BI_after m i') (.X2BI_after n i)
  | x2b_order_switch (n n' : Nat) (i : index) :
      x2b_order (.X2BI_before n') (.X2BI_after n i)

@[rocq_alias Simulation.wf_x2b_order]
theorem wf_x2b_order
    (XSIM : xsim_properties L1 L2 index order) :
    WellFounded (x2b_order index order) := by
  have ACC1 : ∀ n,
      Acc (x2b_order index order) (x2b_index.X2BI_before n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n IH =>
        apply Acc.intro
        intro y REL
        cases REL with
        | x2b_order_before _ n' LT => exact IH n' LT
  have ACC2 : ∀ i, Acc (Relation.TransGen order) i → ∀ n,
      Acc (x2b_order index order) (x2b_index.X2BI_after n i) := by
    intro i ACCI
    induction ACCI with
    | intro i _PRED IHI =>
        intro n
        induction n using Nat.strongRecOn with
        | ind n IHN =>
            apply Acc.intro
            intro y REL
            cases REL with
            | x2b_order_after _ n' _ LT => exact IHN n' LT
            | x2b_order_after' _ m i' _ ORD => exact IHI i' ORD m
            | x2b_order_switch _ n' _ => exact ACC1 n'
  refine ⟨?_⟩
  intro a
  cases a with
  | X2BI_before n => exact ACC1 n
  | X2BI_after n i =>
      exact ACC2 i
        (WellFounded.apply
          (WellFounded.transGen
            (xsim_properties.xsim_order_wf XSIM)) i) n

@[rocq_alias Simulation.unbdd_x2b_order]
theorem unbdd_x2b_order :
    unboundedOrd (x2b_index index) (x2b_order index order) := by
  intro a
  cases a with
  | X2BI_before n =>
      exact ⟨.X2BI_before (Nat.succ n),
        x2b_order.x2b_order_before (Nat.succ n) n
          (Nat.lt_succ_self n)⟩
  | X2BI_after n i =>
      exact ⟨.X2BI_after (Nat.succ n) i,
        x2b_order.x2b_order_after (Nat.succ n) n i
          (Nat.lt_succ_self n)⟩

end MIXED_TO_BACKWARD

section MIXED_TO_BACKWARD_MATCH

variable (L1 L2 : semantics)
variable (index : Type)
variable (order : index → index → Prop)
variable (st_init_tgt1 : L2.state)

@[rocq_alias Simulation.x2b_match_states]
inductive x2b_match_states :
    x2b_index index → L1.state → L2.state → Prop where
  | x2b_match_at (i : index) (s1 : L1.state) (s2 : L2.state)
      (MATCH : xsim L1 L2 (gmtgt L2 st_init_tgt1)
        index order i s1 s2) :
      x2b_match_states (.X2BI_after 0 i) s1 s2
  | x2b_match_before
      (s1 : L1.state) (t : trace) (s1' : L1.state)
      (t' : trace) (s2b s2 : L2.state) (n : Nat) (s2a : L2.state)
      (STEP : Step L1 s1 t s1') (NONEMPTY : t ≠ E0)
      (STAR : DStar L2 s2b E0 s2)
      (STARN : DStarN L2 n s2 t' s2a)
      (TRREL : tr_rel (ev_rel2 L2 st_init_tgt1) t t')
      (SIM : ∀ t s1', Step L1 s1 t s1' →
        ∃ i' t' s2',
          tr_rel (ev_rel2 L2 st_init_tgt1) t t' ∧
          ((DPlus L2 s2b t' s2' ∧ receptive_at L1 s1) ∨
            (s2b = s2' ∧ t' = E0)) ∧
          xsim L1 L2 (gmtgt L2 st_init_tgt1)
            index order i' s1' s2') :
      x2b_match_states (.X2BI_before n) s1 s2
  | x2b_match_after
      (n : Nat) (s2 s2a : L2.state) (s1 : L1.state) (i : index)
      (STARN : DStarN L2 (Nat.succ n) s2 E0 s2a)
      (MATCH : xsim L1 L2 (gmtgt L2 st_init_tgt1)
        index order i s1 s2a) :
      x2b_match_states (.X2BI_after (Nat.succ n) i) s1 s2

@[rocq_alias Simulation.x2b_match_after']
theorem x2b_match_after'
    (n : Nat) (s2 s2a : L2.state) (s1 : L1.state) (i : index)
    (STARN : DStarN L2 n s2 E0 s2a)
    (MATCH : xsim L1 L2 (gmtgt L2 st_init_tgt1)
      index order i s1 s2a) :
    x2b_match_states L1 L2 index order st_init_tgt1
      (.X2BI_after n i) s1 s2 := by
  change Smallstep.starN (fun _ => DStep L2) L2.globalenv
    n s2 E0 s2a at STARN
  cases STARN with
  | starN_refl =>
      exact x2b_match_states.x2b_match_at i s1 s2 MATCH
  | starN_step =>
      apply x2b_match_states.x2b_match_after
      · apply starN.starN_step <;> assumption
      · exact MATCH

@[rocq_alias Simulation.x2b_ostar]
def x2b_ostar
    (i0 i1 : x2b_index index) (st0 : L1.state)
    (tr : trace) (st1 : L1.state) : Prop :=
  Plus L1 st0 tr st1 ∨
    (Star L1 st0 tr st1 ∧ x2b_order index order i1 i0)

@[rocq_alias Simulation.x2b_ostar_left]
theorem x2b_ostar_left
    (i i' : x2b_index index) (s1 s1' s1'' : L1.state)
    (tr1 tr2 : trace) (STEP : Step L1 s1 tr1 s1')
    (OSTAR : x2b_ostar L1 index order i i' s1' tr2 s1'') :
    ∃ i1 i1', x2b_ostar L1 index order i1 i1'
      s1 (tr1 ** tr2) s1'' := by
  rcases OSTAR with PLUS | ⟨STAR, _ORD⟩
  · exact ⟨i, i', Or.inl
      (plus_left' L1.step L1.globalenv s1 tr1 s1'
        tr2 s1'' (tr1 ** tr2) STEP PLUS rfl)⟩
  · exact ⟨i, i', Or.inl
      (plus_left s1 tr1 s1' tr2 s1'' (tr1 ** tr2)
        STEP STAR rfl)⟩

@[rocq_alias Simulation.x2b_ostar_star_left]
theorem x2b_ostar_star_left
    (i i' : x2b_index index) (s1 s1' s1'' : L1.state)
    (tr1 tr2 : trace) (STAR : Star L1 s1 tr1 s1')
    (OSTAR : x2b_ostar L1 index order i i' s1' tr2 s1'') :
    ∃ i1 i1', x2b_ostar L1 index order i1 i1'
      s1 (tr1 ** tr2) s1'' := by
  rcases OSTAR with PLUS | ⟨STAR2, ORD⟩
  · exact ⟨i, i', Or.inl
      (star_plus_trans L1.step L1.globalenv s1 tr1 s1'
        tr2 s1'' (tr1 ** tr2) STAR PLUS rfl)⟩
  · exact ⟨i, i', Or.inr ⟨
      star_trans L1.step L1.globalenv s1 tr1 s1' STAR
        tr2 s1'' (tr1 ** tr2) STAR2 rfl,
      ORD⟩⟩

@[rocq_alias Simulation._xsim_backward_mon_x2b]
theorem _xsim_backward_mon_x2b
    (i0 : index) (st_src0 : L1.state) (st_tgt0 : L2.state)
    (BSIM : _xsim_backward L1 L2 (gmtgt L2 st_init_tgt1)
      index order
      (xsim L1 L2 (gmtgt L2 st_init_tgt1) index order)
      i0 st_src0 st_tgt0) :
    _xsim_backward L1 L2 (gmtgt L2 st_init_tgt1)
      (x2b_index index) (x2b_order index order)
      (x2b_match_states L1 L2 index order st_init_tgt1)
      (.X2BI_after 0 i0) st_src0 st_tgt0 := by
  cases BSIM with
  | _xsim_backward_intro STEP =>
      apply _xsim_backward._xsim_backward_intro
      intro SAFESRC
      cases STEP SAFESRC with
      | bsim_step_step STEP FINAL PROGRESS =>
          apply bsim_step.bsim_step_step
          · intro tr' st_tgt1' STEPTGT
            rcases STEP tr' st_tgt1' STEPTGT with MATCH | PTERM
            · left
              rcases MATCH with
                ⟨st_src1, tr, i1, TREL, STEPS, MATCH1⟩
              refine ⟨st_src1, tr, x2b_index.X2BI_after 0 i1,
                TREL, ?_, ?_⟩
              · rcases STEPS with PLUS | ⟨STAR, ORD⟩
                · exact Or.inl PLUS
                · exact Or.inr ⟨STAR,
                    x2b_order.x2b_order_after' 0 0 i1 i0
                      (Relation.TransGen.single ORD)⟩
              · exact x2b_match_states.x2b_match_at
                  i1 st_src1 st_tgt1' MATCH1
            · exact Or.inr PTERM
          · exact FINAL
          · exact PROGRESS
      | bsim_step_stutter i1 st_src1 ORD STAR MATCH1 =>
          exact bsim_step.bsim_step_stutter
            (x2b_index.X2BI_after 0 i1) st_src1
            (x2b_order.x2b_order_after' 0 0 i1 i0
              (Relation.TransGen.single ORD))
            STAR
            (x2b_match_states.x2b_match_at
              i1 st_src1 st_tgt0 MATCH1)

end MIXED_TO_BACKWARD_MATCH

section MIXED_TO_BACKWARD_TRANSITIONS

variable (L1 L2 : semantics)
variable (index : Type)
variable (order : index → index → Prop)
variable (st_init_tgt1 : L2.state)

@[rocq_alias Simulation.x2b_transitions]
inductive x2b_transitions : index → L1.state → L2.state → Prop where
  | x2b_trans_forward_final
      (i : index) (st_src0 st_src1 : L1.state)
      (st_tgt0 : L2.state) (r : int)
      (TAU : Star L1 st_src0 E0 st_src1)
      (FINALSRC : L1.final_state st_src1 r)
      (FINALTGT : Dfinal_state L2 st_tgt0 r) :
      x2b_transitions i st_src0 st_tgt0
  | x2b_trans_forward_step
      (i : index) (s1 s1' s1'' : L1.state)
      (s2 : L2.state) (t t' : trace) (s2' : L2.state)
      (i' i'' : index)
      (TAU : Star L1 s1 E0 s1')
      (STEPSRC : Step L1 s1' t s1'')
      (PLUS : DPlus L2 s2 t' s2')
      (TRREL : tr_rel (ev_rel2 L2 st_init_tgt1) t t')
      (STEP : ∀ st_src1 tr, Step L1 s1' tr st_src1 →
        ∃ i1 tr' st_tgt1,
          tr_rel (ev_rel2 L2 st_init_tgt1) tr tr' ∧
          ((DPlus L2 s2 tr' st_tgt1 ∧ receptive_at L1 s1') ∨
            (s2 = st_tgt1 ∧ tr' = E0 ∧ order i1 i')) ∧
          xsim L1 L2 (gmtgt L2 st_init_tgt1)
            index order i1 st_src1 st_tgt1)
      (MATCH : xsim L1 L2 (gmtgt L2 st_init_tgt1)
        index order i'' s1'' s2') :
      x2b_transitions i s1 s2
  | x2b_trans_forward_stutter
      (i : index) (s1 s1' : L1.state) (s2 s2' : L2.state)
      (i' i'' : index)
      (TAU : Star L1 s1 E0 s1')
      (TRIVIAL : True)
      (PLUS : DPlus L2 s2 E0 s2')
      (MATCH : xsim L1 L2 (gmtgt L2 st_init_tgt1)
        index order i'' s1' s2')
      (ORD0 : Relation.ReflTransGen order i' i)
      (ORD1 : order i'' i') :
      x2b_transitions i s1 s2
  | x2b_trans_backward
      (i0 : index) (st_src0 : L1.state) (st_tgt0 : L2.state)
      (BSIM : _xsim_backward L1 L2 (gmtgt L2 st_init_tgt1)
        (x2b_index index) (x2b_order index order)
        (x2b_match_states L1 L2 index order st_init_tgt1)
        (.X2BI_after 0 i0) st_src0 st_tgt0) :
      x2b_transitions i0 st_src0 st_tgt0

end MIXED_TO_BACKWARD_TRANSITIONS

section MIXED_TO_BACKWARD_TRANSITION_LEMMAS

variable (L1 L2 : semantics)
variable (index : Type)
variable (order : index → index → Prop)
variable (st_init_tgt1 : L2.state)

@[rocq_alias Simulation.x2b_transitions_src_tau_rev]
theorem x2b_transitions_src_tau_rev
    (s1 s1' : L1.state) (i i' : index) (s2 : L2.state)
    (STEPSRC : Star L1 s1 E0 s1') (ORDER : order i' i)
    (TRANS : x2b_transitions L1 L2 index order st_init_tgt1
      i' s1' s2) :
    x2b_transitions L1 L2 index order st_init_tgt1 i s1 s2 := by
  cases TRANS with
  | x2b_trans_forward_final st_src2 st_tgt r TAU FINALSRC FINALTGT =>
      apply x2b_transitions.x2b_trans_forward_final
      · exact star_trans
          L1.step L1.globalenv s1 E0 s1' STEPSRC
          E0 st_src2 E0 TAU (E0_left E0).symm
      · exact FINALSRC
      · exact FINALTGT
  | x2b_trans_forward_step s1mid s1next s2base t t' s2next i1 i2
      TAU STEP PLUS TRREL SIM MATCH =>
      apply x2b_transitions.x2b_trans_forward_step
      · exact star_trans
          L1.step L1.globalenv s1 E0 s1' STEPSRC
          E0 s1mid E0 TAU (E0_left E0).symm
      · exact STEP
      · exact PLUS
      · exact TRREL
      · exact SIM
      · exact MATCH
  | x2b_trans_forward_stutter s1mid s2base s2next i1 i2
      TAU TRIVIAL PLUS MATCH ORD0 ORD1 =>
      apply x2b_transitions.x2b_trans_forward_stutter
      · exact star_trans
          L1.step L1.globalenv s1 E0 s1' STEPSRC
          E0 s1mid E0 TAU (E0_left E0).symm
      · exact TRIVIAL
      · exact PLUS
      · exact MATCH
      · exact Relation.ReflTransGen.tail ORD0 ORDER
      · exact ORD1
  | x2b_trans_backward st_tgt BSIM =>
      apply x2b_transitions.x2b_trans_backward
      cases BSIM with
      | _xsim_backward_intro STEP =>
          apply _xsim_backward._xsim_backward_intro
          intro SAFESRC
          have SAFESRC' : safe L1 s1' :=
            star_safe L1 s1 s1' STEPSRC SAFESRC
          cases STEP SAFESRC' with
          | bsim_step_step STEP FINAL PROGRESS =>
              apply bsim_step.bsim_step_step
              · intro tr' st_tgt1 STEPTGT
                rcases STEP tr' st_tgt1 STEPTGT with MATCHSTEP | PTERM
                · left
                  rcases MATCHSTEP with
                    ⟨st_src1, tr, i1, TREL, STEPS, MATCH⟩
                  refine ⟨st_src1, tr, i1, TREL, ?_, MATCH⟩
                  rcases STEPS with PLUS | ⟨STAR, ORD⟩
                  · exact Or.inl
                      (star_plus_trans
                        L1.step L1.globalenv s1 E0 s1'
                        tr st_src1 tr STEPSRC PLUS (E0_left tr).symm)
                  · right
                    refine ⟨star_trans
                      L1.step L1.globalenv s1 E0 s1' STEPSRC
                      tr st_src1 tr STAR (E0_left tr).symm, ?_⟩
                    cases ORD with
                    | x2b_order_after n n' j LT =>
                        exact (Nat.not_lt_zero n' LT).elim
                    | x2b_order_after' n m j' j ORD' =>
                        exact x2b_order.x2b_order_after'
                          0 m j' i (Relation.TransGen.tail ORD' ORDER)
                    | x2b_order_switch n n' j =>
                        exact x2b_order.x2b_order_switch 0 n' i
                · right
                  rcases PTERM with
                    ⟨st_src1, tr, NOTINTACT, STAR, TREL⟩
                  refine ⟨st_src1, tr, NOTINTACT, ?_, TREL⟩
                  exact star_trans
                    L1.step L1.globalenv s1 E0 s1' STEPSRC
                    tr st_src1 tr STAR (E0_left tr).symm
              · intro retv FINALTGT
                rcases FINAL retv FINALTGT with
                  ⟨st_src1, STAR, FINALSRC⟩
                refine ⟨st_src1, ?_, FINALSRC⟩
                exact star_trans
                  L1.step L1.globalenv s1 E0 s1' STEPSRC
                  E0 st_src1 E0 STAR (E0_left E0).symm
              · exact PROGRESS
          | bsim_step_stutter i1 st_src1 ORD STAR MATCH =>
              apply bsim_step.bsim_step_stutter i1 st_src1
              · cases ORD with
                | x2b_order_after n n' j LT =>
                    exact (Nat.not_lt_zero n' LT).elim
                | x2b_order_after' n m j' j ORD' =>
                    exact x2b_order.x2b_order_after'
                      0 m j' i (Relation.TransGen.tail ORD' ORDER)
                | x2b_order_switch n n' j =>
                    exact x2b_order.x2b_order_switch 0 n' i
              · exact star_trans
                  L1.step L1.globalenv s1 E0 s1' STEPSRC
                  E0 st_src1 E0 STAR (E0_left E0).symm
              · exact MATCH

@[rocq_alias Simulation.x2b_progress]
theorem x2b_progress
    (XSIM : xsim_properties L1 L2 index order) :
    ∀ i s1 s2,
      xsim L1 L2 (gmtgt L2 st_init_tgt1) index order i s1 s2 →
      safe L1 s1 →
      x2b_transitions L1 L2 index order st_init_tgt1 i s1 s2 := by
  intro i
  induction i using (xsim_properties.xsim_order_wf XSIM).induction with
  | h i REC =>
      intro s1 s2 MATCH SAFE
      have UNFOLD := paco3_unfold
        (_xsim L1 L2 (gmtgt L2 st_init_tgt1) index order)
        (xsim_mon L1 L2 (gmtgt L2 st_init_tgt1) index order)
        Bot3 i s1 s2 MATCH
      rcases UNFOLD with FORWARD | BACKWARD
      · cases FORWARD with
        | _xsim_forward_intro STEP =>
            rcases SAFE s1 (star_refl s1) with
              ⟨r, FINAL1⟩ | ⟨t, s1', STEP1⟩
            · cases STEP with
              | fsim_step_step STEP FINAL =>
                  apply x2b_transitions.x2b_trans_forward_final
                  · exact star_refl s1
                  · exact FINAL1
                  · exact FINAL r FINAL1
              | fsim_step_stutter i1 s2' PLUS MATCH' =>
                  rcases PLUS with ⟨PLUS, ORDER⟩
                  rcases MATCH' with MATCH' | BOT
                  · apply x2b_transitions.x2b_trans_forward_stutter
                    · exact star_refl s1
                    · exact True.intro
                    · exact PLUS
                    · exact MATCH'
                    · exact Relation.ReflTransGen.refl
                    · exact ORDER
                  · exact BOT.elim
            · cases STEP with
              | fsim_step_step STEP FINAL =>
                  rcases STEP s1' t STEP1 with
                    ⟨i', t', s2', TRREL, STEPS, MATCH'⟩
                  rcases MATCH' with MATCH' | BOT
                  · rcases STEPS with
                      ⟨PLUS, RECEPTIVE⟩ |
                      ⟨EQ1, EQ2, ORDER⟩
                    · apply x2b_transitions.x2b_trans_forward_step
                        (i' := i) (i'' := i')
                      · exact star_refl s1
                      · exact STEP1
                      · exact PLUS
                      · exact TRREL
                      · intro st_src1 tr STEPSRC
                        rcases STEP st_src1 tr STEPSRC with
                          ⟨i1, tr', st_tgt1, TRREL1, STEPS1,
                            MATCH1⟩
                        rcases MATCH1 with MATCH1 | BOT
                        · exact ⟨i1, tr', st_tgt1, TRREL1,
                            STEPS1, MATCH1⟩
                        · exact BOT.elim
                      · exact MATCH'
                    · subst s2'
                      subst t'
                      cases TRREL
                      have STEPSTAR : Star L1 s1 E0 s1' :=
                        star_one L1.step L1.globalenv
                          s1 E0 s1' STEP1
                      have SAFE' : safe L1 s1' :=
                        star_safe L1 s1 s1' STEPSTAR SAFE
                      have TRANS :=
                        REC i' ORDER s1' s2 MATCH' SAFE'
                      exact x2b_transitions_src_tau_rev
                        L1 L2 index order st_init_tgt1
                        s1 s1' i i' s2 STEPSTAR ORDER TRANS
                  · exact BOT.elim
              | fsim_step_stutter i1 s2' PLUS MATCH' =>
                  rcases PLUS with ⟨PLUS, ORDER⟩
                  rcases MATCH' with MATCH' | BOT
                  · apply x2b_transitions.x2b_trans_forward_stutter
                    · exact star_refl s1
                    · exact True.intro
                    · exact PLUS
                    · exact MATCH'
                    · exact Relation.ReflTransGen.refl
                    · exact ORDER
                  · exact BOT.elim
      · apply x2b_transitions.x2b_trans_backward
        apply _xsim_backward_mon_x2b
          L1 L2 index order st_init_tgt1 i s1 s2
        apply _xsim_backward_mon
          L1 L2 (gmtgt L2 st_init_tgt1) index order
          i s1 s2
          (upaco3
            (_xsim L1 L2 (gmtgt L2 st_init_tgt1) index order) Bot3)
          (xsim L1 L2 (gmtgt L2 st_init_tgt1) index order)
        · exact BACKWARD
        · intro j st_src st_tgt CONT
          rcases CONT with CONT | BOT
          · exact CONT
          · exact BOT.elim

@[rocq_alias Simulation.xsim_simulation_not_E0]
theorem xsim_simulation_not_E0
    (s1 : L1.state) (t : trace) (s1' : L1.state)
    (STEP : Step L1 s1 t s1') (NONEMPTY : t ≠ E0)
    (s2 : L2.state)
    (RECEPTIVE : receptive_at L1 s1)
    (SIM : ∀ t s1', Step L1 s1 t s1' →
      ∃ i' t' s2',
        tr_rel (ev_rel2 L2 st_init_tgt1) t t' ∧
        (DPlus L2 s2 t' s2' ∨ (s2 = s2' ∧ t' = E0)) ∧
        xsim L1 L2 (gmtgt L2 st_init_tgt1)
          index order i' s1' s2') :
    ∃ i' t' s2',
      tr_rel (ev_rel2 L2 st_init_tgt1) t t' ∧
      DPlus L2 s2 t' s2' ∧
      xsim L1 L2 (gmtgt L2 st_init_tgt1)
        index order i' s1' s2' := by
  rcases SIM t s1' STEP with
    ⟨i', t', s2', TRREL, PLUS | STUTTER, MATCH⟩
  · exact ⟨i', t', s2', TRREL, PLUS, MATCH⟩
  · rcases STUTTER with ⟨EQ1, EQ2⟩
    subst s2'
    subst t'
    cases TRREL
    exact (NONEMPTY rfl).elim

@[rocq_alias Simulation.x2b_match_states_bsim]
theorem x2b_match_states_bsim
    (XSIM : xsim_properties L1 L2 index order)
    (i0_x2b : x2b_index index)
    (st_src0 : L1.state) (st_tgt0 : L2.state)
    (MATCH : x2b_match_states L1 L2 index order st_init_tgt1
      i0_x2b st_src0 st_tgt0) :
    bsim L1 L2 (gmtgt L2 st_init_tgt1)
      (x2b_index index) (x2b_order index order)
      i0_x2b st_src0 st_tgt0 := by
  let l := x2b_match_states L1 L2 index order st_init_tgt1
  apply paco3_acc
    (_bsim L1 L2 (gmtgt L2 st_init_tgt1)
      (x2b_index index) (x2b_order index order))
    l Bot3
  · intro rr _INC CIH i0 st_src st_tgt MATCH0
    change x2b_match_states L1 L2 index order st_init_tgt1
      i0 st_src st_tgt at MATCH0
    apply paco3_fold
      (_bsim L1 L2 (gmtgt L2 st_init_tgt1)
        (x2b_index index) (x2b_order index order)) rr
    apply _bsim.bsim_intro i0 st_src st_tgt
    intro SAFESRC
    have PROGRESS :
        (∃ retv, L2.final_state st_tgt retv) ∨
        (∃ tr st_tgt1, Step L2 st_tgt tr st_tgt1) := by
      induction i0 using
          (wf_x2b_order L1 L2 index order XSIM).induction
          generalizing st_src st_tgt with
      | h i IH =>
          cases MATCH0 with
          | x2b_match_at i st_src st_tgt MATCH =>
              have TRANS := x2b_progress
                L1 L2 index order st_init_tgt1 XSIM
                i st_src st_tgt MATCH SAFESRC
              cases TRANS with
              | x2b_trans_forward_final st_src1 st_tgt r
                  TAU FINALSRC FINALTGT =>
                  cases FINALTGT with
                  | Dfinal_state_intro FINAL DTM NOSTEP =>
                      exact Or.inl ⟨r, FINAL⟩
              | x2b_trans_forward_step st_src1 st_src2 st_tgt
                  t t' st_tgt1 i' i'' TAU STEPSRC PLUS TRREL
                  STEP MATCH =>
                  change Smallstep.plus (fun _ => DStep L2)
                    L2.globalenv st_tgt t' st_tgt1 at PLUS
                  cases PLUS
                  rename_i t1 st_tgt' t2 DSTEP TRACE STAR
                  exact Or.inr ⟨t1, st_tgt', DSTEP.2⟩
              | x2b_trans_forward_stutter st_src1 st_tgt st_tgt1
                  i' i'' TAU TRIVIAL PLUS MATCH ORD0 ORD1 =>
                  change Smallstep.plus (fun _ => DStep L2)
                    L2.globalenv st_tgt E0 st_tgt1 at PLUS
                  cases PLUS
                  rename_i t1 st_tgt' t2 DSTEP TRACE STAR
                  exact Or.inr ⟨t1, st_tgt', DSTEP.2⟩
              | x2b_trans_backward st_tgt BSIM =>
                  cases BSIM with
                  | _xsim_backward_intro STEP =>
                      cases STEP SAFESRC with
                      | bsim_step_step STEP FINAL PROGRESS =>
                          exact PROGRESS
                      | bsim_step_stutter i1 st_src1 ORD STAR MATCH =>
                          have SAFESRC1 : safe L1 st_src1 :=
                            star_safe L1 st_src st_src1 STAR SAFESRC
                          exact IH i1 ORD st_src1 st_tgt MATCH SAFESRC1
          | x2b_match_before st_src t st_src1 t' st_tgtb
              st_tgt n st_tgta STEP NONEMPTY STAR STARN
              TRREL SIM =>
              change Smallstep.starN (fun _ => DStep L2)
                L2.globalenv n st_tgt t' st_tgta at STARN
              cases STARN with
              | starN_refl =>
                  cases TRREL
                  exact (NONEMPTY rfl).elim
              | starN_step n st_tgt tr t1 st_tgt1 t2 st_tgta
                  DSTEP STARN TRACE =>
                  exact Or.inr ⟨t1, st_tgt1, DSTEP.2⟩
          | x2b_match_after n st_tgt st_tgta st_src i
              STARN MATCH =>
              change Smallstep.starN (fun _ => DStep L2)
                L2.globalenv (Nat.succ n) st_tgt E0 st_tgta at STARN
              cases STARN with
              | starN_step n st_tgt tr t1 st_tgt1 t2 st_tgta
                  DSTEP STARN TRACE =>
                  exact Or.inr ⟨t1, st_tgt1, DSTEP.2⟩
    have FINALLEMMA : ∀ retv,
        L2.final_state st_tgt retv →
        ∃ st_src1,
          Star L1 st_src E0 st_src1 ∧
          L1.final_state st_src1 retv := by
      intro retv FINALTGT
      clear PROGRESS
      induction i0 using
          (wf_x2b_order L1 L2 index order XSIM).induction
          generalizing st_src st_tgt with
      | h i IH =>
          cases MATCH0 with
          | x2b_match_at i st_src st_tgt MATCH =>
              have TRANS := x2b_progress
                L1 L2 index order st_init_tgt1 XSIM
                i st_src st_tgt MATCH SAFESRC
              cases TRANS with
              | x2b_trans_forward_final st_src1 st_tgt r
                  TAU FINALSRC FINALTGT0 =>
                  cases FINALTGT0 with
                  | Dfinal_state_intro FINAL0 DTM NOSTEP =>
                      have EQ : retv = r :=
                        DTM retv r FINALTGT FINAL0
                      subst retv
                      exact ⟨st_src1, TAU, FINALSRC⟩
              | x2b_trans_forward_step st_src1 st_src2 st_tgt
                  t t' st_tgt1 i' i'' TAU STEPSRC PLUS TRREL
                  STEP MATCH =>
                  change Smallstep.plus (fun _ => DStep L2)
                    L2.globalenv st_tgt t' st_tgt1 at PLUS
                  cases PLUS
                  rename_i t1 st_tgt' t2 DSTEP TRACE STAR
                  exact (DSTEP.1.sd_deterministic_at_final
                    t1 st_tgt' retv FINALTGT DSTEP.2).elim
              | x2b_trans_forward_stutter st_src1 st_tgt st_tgt1
                  i' i'' TAU TRIVIAL PLUS MATCH ORD0 ORD1 =>
                  change Smallstep.plus (fun _ => DStep L2)
                    L2.globalenv st_tgt E0 st_tgt1 at PLUS
                  cases PLUS
                  rename_i t1 st_tgt' t2 DSTEP TRACE STAR
                  exact (DSTEP.1.sd_deterministic_at_final
                    t1 st_tgt' retv FINALTGT DSTEP.2).elim
              | x2b_trans_backward st_tgt BSIM =>
                  cases BSIM with
                  | _xsim_backward_intro STEP =>
                      cases STEP SAFESRC with
                      | bsim_step_step STEP FINAL PROGRESS =>
                          exact FINAL retv FINALTGT
                      | bsim_step_stutter i1 st_src1 ORD STAR MATCH =>
                          have SAFESRC1 : safe L1 st_src1 :=
                            star_safe L1 st_src st_src1 STAR SAFESRC
                          rcases IH i1 ORD st_src1 st_tgt MATCH
                              SAFESRC1 FINALTGT with
                            ⟨st_src2, STAR1, FINALSRC⟩
                          refine ⟨st_src2, ?_, FINALSRC⟩
                          exact star_trans
                            L1.step L1.globalenv st_src E0 st_src1 STAR
                            E0 st_src2 E0 STAR1 (E0_left E0).symm
          | x2b_match_before st_src t st_src1 t' st_tgtb
              st_tgt n st_tgta STEP NONEMPTY STAR STARN
              TRREL SIM =>
              change Smallstep.starN (fun _ => DStep L2)
                L2.globalenv n st_tgt t' st_tgta at STARN
              cases STARN with
              | starN_refl =>
                  cases TRREL
                  exact (NONEMPTY rfl).elim
              | starN_step n st_tgt tr t1 st_tgt1 t2 st_tgta
                  DSTEP STARN TRACE =>
                  exact (DSTEP.1.sd_deterministic_at_final
                    t1 st_tgt1 retv FINALTGT DSTEP.2).elim
          | x2b_match_after n st_tgt st_tgta st_src i
              STARN MATCH =>
              change Smallstep.starN (fun _ => DStep L2)
                L2.globalenv (Nat.succ n) st_tgt E0 st_tgta at STARN
              cases STARN with
              | starN_step n st_tgt tr t1 st_tgt1 t2 st_tgta
                  DSTEP STARN TRACE =>
                  exact (DSTEP.1.sd_deterministic_at_final
                    t1 st_tgt1 retv FINALTGT DSTEP.2).elim
    cases MATCH0 with
    | x2b_match_at i st_src st_tgt MATCH =>
        have TRANS := x2b_progress
          L1 L2 index order st_init_tgt1 XSIM
          i st_src st_tgt MATCH SAFESRC
        cases TRANS with
        | x2b_trans_forward_final st_src1 st_tgt r
            TAU FINALSRC FINALTGT =>
            apply bsim_step.bsim_step_step
            · intro tr' st_tgt1 STEPTGT
              cases FINALTGT with
              | Dfinal_state_intro FINAL DTM NOSTEP =>
                  exact (NOSTEP r FINAL tr' st_tgt1 STEPTGT).elim
            · exact FINALLEMMA
            · exact PROGRESS
        | x2b_trans_forward_step st_src1 st_src2 st_tgt
            t t' st_tgt2 i' i'' TAU STEPSRC PLUS TRREL
            STEP MATCH =>
            change Smallstep.plus (fun _ => DStep L2)
              L2.globalenv st_tgt t' st_tgt2 at PLUS
            cases PLUS
            rename_i t1 st_tgt1 t2 DSTEP TRACE STAR
            apply bsim_step.bsim_step_step
            · intro tr' st_tgt' STEPTGT
              rcases DSTEP.1.sd_deterministic_at
                  t1 st_tgt1 tr' st_tgt'
                  DSTEP.2 STEPTGT with ⟨TRACEEQ, STATEEQ⟩
              subst tr'
              subst st_tgt'
              rcases silent_or_not_silent t1 with
                SILENTTGT | NONSILENTTGT
              · subst t1
                rw [E0_left] at TRACE
                subst t'
                rcases silent_or_not_silent t with
                  SILENTSRC | NONSILENTSRC
                · subst t
                  cases TRREL
                  rcases star_starN (fun _ => DStep L2) L2.globalenv
                      st_tgt1 E0 st_tgt2 STAR with ⟨n, STARN⟩
                  left
                  refine ⟨st_src2, E0,
                    x2b_index.X2BI_after n i'',
                    List.Forall₂.nil, ?_, ?_⟩
                  · left
                    exact plus_right
                      L1.step L1.globalenv
                      st_src E0 st_src1 E0 st_src2 E0
                      TAU STEPSRC (E0_left E0).symm
                  · right
                    apply CIH
                    exact x2b_match_after'
                      L1 L2 index order st_init_tgt1
                      n st_tgt1 st_tgt2 st_src2 i'' STARN MATCH
                · rcases star_starN (fun _ => DStep L2) L2.globalenv
                      st_tgt1 t2 st_tgt2 STAR with ⟨n, STARN⟩
                  have STARONE : DStar L2 st_tgt E0 st_tgt1 :=
                    star_one (fun _ => DStep L2) L2.globalenv
                      st_tgt E0 st_tgt1 DSTEP
                  have SIM' : ∀ tr st_src',
                      Step L1 st_src1 tr st_src' →
                      ∃ j tr' st_tgt',
                        tr_rel (ev_rel2 L2 st_init_tgt1) tr tr' ∧
                        ((DPlus L2 st_tgt tr' st_tgt' ∧
                            receptive_at L1 st_src1) ∨
                          (st_tgt = st_tgt' ∧ tr' = E0)) ∧
                        xsim L1 L2 (gmtgt L2 st_init_tgt1)
                          index order j st_src' st_tgt' := by
                    intro tr st_src' STEPSRC'
                    rcases STEP st_src' tr STEPSRC' with
                      ⟨j, tr', st_tgt', TRREL', STEPS', MATCH'⟩
                    refine ⟨j, tr', st_tgt', TRREL', ?_, MATCH'⟩
                    rcases STEPS' with PLUS' | STUTTER'
                    · exact Or.inl PLUS'
                    · exact Or.inr ⟨STUTTER'.1, STUTTER'.2.1⟩
                  left
                  refine ⟨st_src1, E0,
                    x2b_index.X2BI_before n,
                    List.Forall₂.nil, ?_, ?_⟩
                  · right
                    exact ⟨TAU,
                      x2b_order.x2b_order_switch 0 n i⟩
                  · right
                    apply CIH
                    exact x2b_match_states.x2b_match_before
                      st_src1 t st_src2 t2 st_tgt st_tgt1
                      n st_tgt2 STEPSRC NONSILENTSRC
                      STARONE STARN TRREL SIM'
              · rw [TRACE] at TRREL
                rcases STEP st_src2 t STEPSRC with
                  ⟨j, tsim, st_tgtsim, TRRELSIM,
                    SIMSTEP, MATCHSIM⟩
                rcases SIMSTEP with
                  ⟨PLUSSIM, RECEPTIVE⟩ |
                  ⟨STATEEQ, TRACEEMPTY, ORDER⟩
                · rcases tr_rel_div_r
                      (ev_rel2 L2 st_init_tgt1)
                      t t1 t2 TRREL with
                    ⟨t1', t2', TRACEDIV, TRREL1, TRREL2⟩
                  have LENGTH : (t1' ** t2').length ≤ 1 := by
                    rw [← TRACEDIV]
                    exact RECEPTIVE.sr_traces_at
                      t st_src2 STEPSRC
                  rcases not_silent_length t1' t2' LENGTH with
                    TRACEEMPTY | TRACEEMPTY
                  · subst t1'
                    cases TRREL1
                    exact (NONSILENTTGT rfl).elim
                  · subst t2'
                    cases TRREL2
                    rw [E0_right] at TRACEDIV
                    subst t
                    rcases star_starN (fun _ => DStep L2)
                        L2.globalenv st_tgt1 E0 st_tgt2 STAR with
                      ⟨n, STARN⟩
                    left
                    refine ⟨st_src2, t1',
                      x2b_index.X2BI_after n i'',
                      TRREL1, ?_, ?_⟩
                    · left
                      exact plus_right
                        L1.step L1.globalenv
                        st_src E0 st_src1 t1' st_src2 t1'
                        TAU STEPSRC (E0_left t1').symm
                    · right
                      apply CIH
                      exact x2b_match_after'
                        L1 L2 index order st_init_tgt1
                        n st_tgt1 st_tgt2 st_src2 i''
                        STARN MATCH
                · subst st_tgtsim
                  subst tsim
                  cases TRRELSIM
                  generalize EQAPP : t1 ** t2 = target at TRREL
                  cases TRREL
                  rcases Eapp_E0_inv t1 t2 EQAPP with
                    ⟨TRACE1, TRACE2⟩
                  exact (NONSILENTTGT TRACE1).elim
            · exact FINALLEMMA
            · exact PROGRESS
        | x2b_trans_forward_stutter st_src1 st_tgt st_tgt2
            i' i'' TAU TRIVIAL PLUS MATCH ORD0 ORD1 =>
            change Smallstep.plus (fun _ => DStep L2)
              L2.globalenv st_tgt E0 st_tgt2 at PLUS
            cases PLUS
            rename_i t1 st_tgt1 t2 DSTEP TRACE STAR
            rcases Eapp_E0_inv t1 t2 TRACE.symm with
              ⟨TRACE1, TRACE2⟩
            subst t1
            subst t2
            rcases star_starN (fun _ => DStep L2) L2.globalenv
                st_tgt1 E0 st_tgt2 STAR with ⟨n, STARN⟩
            have RTC_PREPEND : ∀ (a b c : index),
                order a b → Relation.ReflTransGen order b c →
                Relation.TransGen order a c := by
              intro a b c HEAD TAIL
              induction TAIL with
              | refl => exact Relation.TransGen.single HEAD
              | tail TAIL STEP IH =>
                  exact Relation.TransGen.tail IH STEP
            have ORD : Relation.TransGen order i'' i :=
              RTC_PREPEND i'' i' i ORD1 ORD0
            apply bsim_step.bsim_step_step
            · intro tr' st_tgt' STEPTGT
              rcases DSTEP.1.sd_deterministic_at
                  E0 st_tgt1 tr' st_tgt'
                  DSTEP.2 STEPTGT with ⟨TRACEEQ, STATEEQ⟩
              subst tr'
              subst st_tgt'
              left
              refine ⟨st_src1, E0,
                x2b_index.X2BI_after n i'',
                List.Forall₂.nil, ?_, ?_⟩
              · right
                exact ⟨TAU,
                  x2b_order.x2b_order_after'
                    0 n i'' i ORD⟩
              · right
                apply CIH
                exact x2b_match_after'
                  L1 L2 index order st_init_tgt1
                  n st_tgt1 st_tgt2 st_src1 i'' STARN MATCH
            · exact FINALLEMMA
            · exact PROGRESS
        | x2b_trans_backward st_tgt BSIM =>
            cases BSIM with
            | _xsim_backward_intro STEP =>
                cases STEP SAFESRC with
                | bsim_step_step STEP FINAL PROGRESS =>
                    apply bsim_step.bsim_step_step
                    · intro tr' st_tgt1 STEPTGT
                      rcases STEP tr' st_tgt1 STEPTGT with
                        MATCHSTEP | PTERM
                      · left
                        rcases MATCHSTEP with
                          ⟨st_src1, tr, i1, TREL, STEPS, MATCH1⟩
                        exact ⟨st_src1, tr, i1, TREL, STEPS,
                          Or.inr (CIH i1 st_src1 st_tgt1 MATCH1)⟩
                      · exact Or.inr PTERM
                    · exact FINAL
                    · exact PROGRESS
                | bsim_step_stutter i1 st_src1 ORD STAR MATCH1 =>
                    exact bsim_step.bsim_step_stutter
                      i1 st_src1 ORD STAR
                      (Or.inr (CIH i1 st_src1 st_tgt MATCH1))
    | x2b_match_before st_src t st_src1 t' st_tgtb
          st_tgt n st_tgta STEPSRC NONEMPTY STAR STARN
          TRREL SIM =>
        apply bsim_step.bsim_step_step
        · intro tr' st_tgt1 STEPTGT
          change Smallstep.starN (fun _ => DStep L2)
            L2.globalenv n st_tgt t' st_tgta at STARN
          cases STARN with
          | starN_refl =>
              cases TRREL
              exact (NONEMPTY rfl).elim
          | starN_step n st_tgt tr t1 st_tgt' t2 st_tgta
              DSTEP STARN TRACE =>
              rcases DSTEP.1.sd_deterministic_at
                  t1 st_tgt' tr' st_tgt1 DSTEP.2 STEPTGT with
                ⟨TRACEEQ, STATEEQ⟩
              subst tr'
              subst st_tgt1
              rcases silent_or_not_silent t1 with SILENT | NONSILENT
              · subst t1
                rw [E0_left] at TRACE
                subst t'
                have STAR' : DStar L2 st_tgtb E0 st_tgt' :=
                  star_right (fun _ => DStep L2) L2.globalenv
                    st_tgtb E0 st_tgt E0 st_tgt' E0
                    STAR DSTEP (E0_left E0).symm
                left
                refine ⟨st_src, E0,
                  x2b_index.X2BI_before n,
                  List.Forall₂.nil, ?_, ?_⟩
                · right
                  exact ⟨star_refl st_src,
                    x2b_order.x2b_order_before
                      (Nat.succ n) n (Nat.lt_succ_self n)⟩
                · right
                  apply CIH
                  exact x2b_match_states.x2b_match_before
                    st_src t st_src1 t2 st_tgtb st_tgt'
                    n st_tgta STEPSRC NONEMPTY STAR' STARN
                    TRREL SIM
              · rw [TRACE] at TRREL
                rcases tr_rel_div_r
                    (ev_rel2 L2 st_init_tgt1) t t1 t2 TRREL with
                  ⟨t1', t2', TRACEDIV, TRREL1, TRREL2⟩
                rcases SIM t st_src1 STEPSRC with
                  ⟨i', tsim, st_tgtsim, TRRELSIM,
                    SIMSTEP, MATCHSIM⟩
                rcases SIMSTEP with
                  ⟨PLUS, RECEPTIVE⟩ | ⟨STATEEQ, TRACEEMPTY⟩
                · have LENGTH : (t1' ** t2').length ≤ 1 := by
                    rw [← TRACEDIV]
                    exact RECEPTIVE.sr_traces_at
                      t st_src1 STEPSRC
                  rcases not_silent_length t1' t2' LENGTH with
                    TRACEEMPTY | TRACEEMPTY
                  · subst t1'
                    cases TRREL1
                    exact (NONSILENT rfl).elim
                  · subst t2'
                    cases TRREL2
                    rw [E0_right] at TRACEDIV
                    subst t
                    have NOTSIM : tsim ≠ E0 := by
                      intro TRACEEMPTY
                      subst tsim
                      cases TRRELSIM
                      exact NONEMPTY rfl
                    have PLUSSTAR : DStar L2 st_tgtb tsim st_tgtsim :=
                      plus_star (fun _ => DStep L2) L2.globalenv
                        st_tgtb tsim st_tgtsim PLUS
                    have DROP : ∀ (s0 : L2.state) (tr0 : trace)
                        (smid : L2.state),
                        Smallstep.star (fun _ => DStep L2)
                          L2.globalenv s0 tr0 smid →
                        tr0 = E0 →
                        ∀ (trsim : trace) (send : L2.state),
                          trsim ≠ E0 →
                          Smallstep.star (fun _ => DStep L2)
                            L2.globalenv s0 trsim send →
                          Smallstep.star (fun _ => DStep L2)
                            L2.globalenv smid trsim send := by
                      intro s0 tr0 smid SILENTSTAR
                      induction SILENTSTAR with
                      | star_refl s =>
                          intro TRACEZERO trsim send NOTEMPTY PATH
                          exact PATH
                      | star_step s0 ta s1 tb smid tr0
                          STEP0 STAR0 TRACE0 IH =>
                          intro TRACEZERO trsim send NOTEMPTY PATH
                          have APPZERO : ta ** tb = E0 :=
                            TRACE0.symm.trans TRACEZERO
                          rcases Eapp_E0_inv ta tb APPZERO with
                            ⟨TRACEA, TRACEB⟩
                          subst ta
                          subst tb
                          cases PATH with
                          | star_refl => exact (NOTEMPTY rfl).elim
                          | star_step s0 tc s1' td send trsim
                              STEP1 STAR1 TRACE1 =>
                              rcases STEP0.1.sd_deterministic_at
                                  E0 s1 tc s1' STEP0.2 STEP1.2 with
                                ⟨TRACEEQ, STATEEQ⟩
                              subst tc
                              subst s1'
                              rw [E0_left] at TRACE1
                              subst trsim
                              exact IH rfl td send NOTEMPTY STAR1
                    have DSTAR : DStar L2 st_tgt tsim st_tgtsim :=
                      DROP st_tgtb E0 st_tgt STAR rfl
                        tsim st_tgtsim NOTSIM PLUSSTAR
                    have LENGTHSIM : tsim.length ≤ 1 := by
                      have TR_REL_LENGTH : ∀ (tr1 tr2 : trace),
                          tr_rel (ev_rel2 L2 st_init_tgt1) tr1 tr2 →
                          tr1.length = tr2.length := by
                        intro tr1 tr2 REL
                        induction REL with
                        | nil => rfl
                        | cons HEAD TAIL IH =>
                            exact congrArg Nat.succ IH
                      have LENGTHEQ : t1'.length = tsim.length :=
                        TR_REL_LENGTH t1' tsim TRRELSIM
                      rw [← LENGTHEQ]
                      exact RECEPTIVE.sr_traces_at
                        t1' st_src1 STEPSRC
                    have SAME : tsim = t1 := by
                      change Smallstep.star (fun _ => DStep L2)
                        L2.globalenv st_tgt tsim st_tgtsim at DSTAR
                      cases DSTAR with
                      | star_refl => exact (NOTSIM rfl).elim
                      | star_step st_tgt ta st_tgt0 tb st_tgtsim
                          tsim STEP0 STAR0 TRACE0 =>
                          rcases DSTEP.1.sd_deterministic_at
                              t1 st_tgt' ta st_tgt0
                              DSTEP.2 STEP0.2 with
                            ⟨TRACEEQ, STATEEQ⟩
                          subst ta
                          have LENGTHAPP : (t1 ** tb).length ≤ 1 := by
                            rw [← TRACE0]
                            exact LENGTHSIM
                          rcases not_silent_length t1 tb LENGTHAPP with
                            TRACEEMPTY | TRACEEMPTY
                          · exact (NONSILENT TRACEEMPTY).elim
                          · subst tb
                            rw [E0_right] at TRACE0
                            exact TRACE0
                    subst tsim
                    have STARN' : ∃ n',
                        DStarN L2 n' st_tgt' E0 st_tgtsim := by
                      change Smallstep.star (fun _ => DStep L2)
                        L2.globalenv st_tgt t1 st_tgtsim at DSTAR
                      cases DSTAR with
                      | star_refl => exact (NONSILENT rfl).elim
                      | star_step st_tgt ta st_tgt0 tb st_tgtsim
                          t1 STEP0 STAR0 TRACE0 =>
                          rcases DSTEP.1.sd_deterministic_at
                              t1 st_tgt' ta st_tgt0
                              DSTEP.2 STEP0.2 with
                            ⟨TRACEEQ, STATEEQ⟩
                          subst ta
                          subst st_tgt0
                          unfold Eapp at TRACE0
                          have TRACEAPP : t1 ++ tb = t1 := TRACE0.symm
                          have TRACEEMPTY : tb = E0 :=
                            List.append_right_eq_self.mp TRACEAPP
                          subst tb
                          exact star_starN (fun _ => DStep L2)
                            L2.globalenv st_tgt' E0 st_tgtsim STAR0
                    rcases STARN' with ⟨n', STARN'⟩
                    left
                    refine ⟨st_src1, t1',
                      x2b_index.X2BI_after n' i',
                      TRREL1, ?_, ?_⟩
                    · left
                      exact plus_one L1.step L1.globalenv
                        st_src t1' st_src1 STEPSRC
                    · right
                      apply CIH
                      exact x2b_match_after'
                        L1 L2 index order st_init_tgt1
                        n' st_tgt' st_tgtsim st_src1 i'
                        STARN' MATCHSIM
                · subst st_tgtsim
                  subst tsim
                  cases TRRELSIM
                  exact (NONEMPTY rfl).elim
        · exact FINALLEMMA
        · exact PROGRESS
    | x2b_match_after n st_tgt st_tgta st_src i
        STARN MATCH =>
        apply bsim_step.bsim_step_step
        · intro tr' st_tgt1 STEPTGT
          change Smallstep.starN (fun _ => DStep L2)
            L2.globalenv (Nat.succ n) st_tgt E0 st_tgta at STARN
          cases STARN with
          | starN_step n st_tgt tr t1 st_tgt' t2 st_tgta
              DSTEP STARN TRACE =>
              rcases Eapp_E0_inv t1 t2 TRACE.symm with
                ⟨TRACE1, TRACE2⟩
              subst t1
              subst t2
              rcases DSTEP.1.sd_deterministic_at
                  E0 st_tgt' tr' st_tgt1 DSTEP.2 STEPTGT with
                ⟨TRACEEQ, STATEEQ⟩
              subst tr'
              subst st_tgt1
              left
              refine ⟨st_src, E0,
                x2b_index.X2BI_after n i,
                List.Forall₂.nil, ?_, ?_⟩
              · right
                exact ⟨star_refl st_src,
                  x2b_order.x2b_order_after
                    (Nat.succ n) n i (Nat.lt_succ_self n)⟩
              · right
                apply CIH
                exact x2b_match_after'
                  L1 L2 index order st_init_tgt1
                  n st_tgt' st_tgta st_src i STARN MATCH
        · exact FINALLEMMA
        · exact PROGRESS
  · exact MATCH

end MIXED_TO_BACKWARD_TRANSITION_LEMMAS

@[rocq_alias Simulation.mixed_to_backward_simulation]
theorem mixed_to_backward_simulation
    (L1 L2 : semantics) (XSIM : mixed_simulation L1 L2) :
    backward_simulation L1 L2 := by
  cases XSIM with
  | Mixed_simulation index order props =>
      apply backward_simulation.Backward_simulation
        (x2b_index index) (x2b_order index order)
      refine {
        bsim_order_wf := wf_x2b_order L1 L2 index order props
        bsim_initial_states_exist := ?_
        bsim_match_initial_states := ?_
      }
      · intro st_init_src INITSRC
        cases props.xsim_initial_states_sim with
        | xsim_init_forward INITSIM =>
            rcases INITSIM st_init_src INITSRC with
              ⟨st_init_tgt, INITTGT, CAP⟩
            cases INITTGT with
            | Dinitial_state_intro INIT DTM =>
                exact ⟨st_init_tgt, INIT⟩
        | xsim_init_backward INITEXISTS INITSIM =>
            exact INITEXISTS st_init_src INITSRC
      · intro st_init_src_ INITSRC st_init_tgt INITTGT
          st_init_tgt1 TGTCAP gmtgt GVMAPTGT
        cases props.xsim_initial_states_sim with
        | xsim_init_backward INITEXISTS INITSIM =>
            rcases INITSIM st_init_src_ INITSRC
                st_init_tgt INITTGT st_init_tgt1 TGTCAP
                gmtgt GVMAPTGT with
              ⟨i0, st_init_src, st_init_src1, gmsrc,
                INITSRC', SRCCAP, GVMAPSRC, GMSUB, MATCH⟩
            refine ⟨x2b_index.X2BI_after 0 i0,
              st_init_src, st_init_src1, gmsrc,
              INITSRC', SRCCAP, GVMAPSRC, GMSUB, ?_⟩
            apply bsim_mon_rel
              L1 L2 (Simulation.gmtgt L2 st_init_tgt1) gmtgt
              (x2b_index index) (x2b_index index)
              (x2b_order index order) (x2b_order index order)
              (fun x => x)
            · intro id z H
              change L2.initial_pimap st_init_tgt1 id = some z at H
              rw [GVMAPTGT] at H
              exact H
            · intro i1 i2 ORD
              exact ORD
            · apply x2b_match_states_bsim
                L1 L2 index order st_init_tgt1 props
              apply x2b_match_states.x2b_match_at
              change xsim L1 L2 (L2.initial_pimap st_init_tgt1)
                index order i0 st_init_src1 st_init_tgt1
              rw [GVMAPTGT]
              exact MATCH
        | xsim_init_forward INITSIM =>
            rcases INITSIM st_init_src_ INITSRC with
              ⟨st_init_tgt0, INITTGT0, CAP⟩
            cases INITTGT0 with
            | Dinitial_state_intro INIT0 DTM =>
                have EQ : st_init_tgt = st_init_tgt0 :=
                  DTM st_init_tgt st_init_tgt0 INITTGT INIT0
                subst st_init_tgt
                rcases CAP st_init_tgt1 TGTCAP gmtgt GVMAPTGT with
                  ⟨i1, st_init_src1, gmsrc,
                    SRCCAP, GVMAPSRC, GMSUB, MATCH⟩
                refine ⟨x2b_index.X2BI_after 0 i1,
                  st_init_src_, st_init_src1, gmsrc,
                  INITSRC, SRCCAP, GVMAPSRC, GMSUB, ?_⟩
                apply bsim_mon_rel
                  L1 L2 (Simulation.gmtgt L2 st_init_tgt1) gmtgt
                  (x2b_index index) (x2b_index index)
                  (x2b_order index order) (x2b_order index order)
                  (fun x => x)
                · intro id z H
                  change L2.initial_pimap st_init_tgt1 id = some z at H
                  rw [GVMAPTGT] at H
                  exact H
                · intro i1 i2 ORD
                  exact ORD
                · apply x2b_match_states_bsim
                    L1 L2 index order st_init_tgt1 props
                  apply x2b_match_states.x2b_match_at
                  change xsim L1 L2 (L2.initial_pimap st_init_tgt1)
                    index order i1 st_init_src1 st_init_tgt1
                  rw [GVMAPTGT]
                  exact MATCH

@[rocq_alias Simulation.xsim_mon_rel]
theorem xsim_mon_rel
    (L1 L2 : semantics)
    (gm gm' : ident → Option Int)
    (index1 index2 : Type)
    (order1 : index1 → index1 → Prop)
    (order2 : index2 → index2 → Prop)
    (inj : index1 → index2)
    (TIMP : gm_improves gm gm')
    (DIMP : ∀ i1 i2, order1 i1 i2 → order2 (inj i1) (inj i2))
    (i : index1) :
    ∀ st_src st_tgt,
      xsim L1 L2 gm index1 order1 i st_src st_tgt →
      xsim L1 L2 gm' index2 order2 (inj i) st_src st_tgt := by
  let l : index2 → L1.state → L2.state → Prop :=
    fun j st_src st_tgt =>
      ∃ i, j = inj i ∧
        xsim L1 L2 gm index1 order1 i st_src st_tgt
  intro st_src0 st_tgt0 MATCH0
  apply paco3_acc (_xsim L1 L2 gm' index2 order2) l Bot3
  · intro rr _INC CIH j st_src st_tgt MATCH
    rcases MATCH with ⟨i, rfl, MATCH⟩
    apply paco3_fold (_xsim L1 L2 gm' index2 order2) rr
    have UNFOLD := paco3_unfold
      (_xsim L1 L2 gm index1 order1)
      (xsim_mon L1 L2 gm index1 order1)
      Bot3 i st_src st_tgt MATCH
    rcases UNFOLD with FORWARD | BACKWARD
    · left
      cases FORWARD with
      | _xsim_forward_intro STEP =>
          apply _xsim_forward._xsim_forward_intro
          cases STEP with
          | fsim_step_step STEP FINAL =>
              apply fsim_step.fsim_step_step
              · intro st_src1 tr STEPSRC
                rcases STEP st_src1 tr STEPSRC with
                  ⟨i1, tr', st_tgt1, TREL, STEPS, MATCH1⟩
                rcases MATCH1 with MATCH1 | BOT
                · refine ⟨inj i1, tr', st_tgt1, ?_, ?_, ?_⟩
                  · exact tr_rel_mon
                      (ev_rel gm) (ev_rel gm')
                      (ev_rel_mon gm gm' TIMP) tr tr' TREL
                  · rcases STEPS with PLUS | STUTTER
                    · exact Or.inl PLUS
                    · exact Or.inr ⟨STUTTER.1, STUTTER.2.1,
                        DIMP i1 i STUTTER.2.2⟩
                  · exact Or.inr
                      (CIH (inj i1) st_src1 st_tgt1
                        ⟨i1, rfl, MATCH1⟩)
                · exact BOT.elim
              · exact FINAL
          | fsim_step_stutter i1 st_tgt1 PLUS MATCH1 =>
              rcases PLUS with ⟨PLUS, ORD⟩
              rcases MATCH1 with MATCH1 | BOT
              · exact fsim_step.fsim_step_stutter
                  (inj i1) st_tgt1 ⟨PLUS, DIMP i1 i ORD⟩
                  (Or.inr (CIH (inj i1) st_src st_tgt1
                    ⟨i1, rfl, MATCH1⟩))
              · exact BOT.elim
    · right
      cases BACKWARD with
      | _xsim_backward_intro STEP =>
          apply _xsim_backward._xsim_backward_intro
          intro SAFESRC
          cases STEP SAFESRC with
          | bsim_step_step STEP FINAL PROGRESS =>
              apply bsim_step.bsim_step_step
              · intro tr' st_tgt1 STEPTGT
                rcases STEP tr' st_tgt1 STEPTGT with
                  MATCHSTEP | PTERM
                · left
                  rcases MATCHSTEP with
                    ⟨st_src1, tr, i1, TREL, STEPS, MATCH1⟩
                  rcases MATCH1 with MATCH1 | BOT
                  · refine ⟨st_src1, tr, inj i1, ?_, ?_, ?_⟩
                    · exact tr_rel_mon
                        (ev_rel gm) (ev_rel gm')
                        (ev_rel_mon gm gm' TIMP) tr tr' TREL
                    · rcases STEPS with PLUS | STUTTER
                      · exact Or.inl PLUS
                      · exact Or.inr ⟨STUTTER.1,
                          DIMP i1 i STUTTER.2⟩
                    · exact Or.inr
                        (CIH (inj i1) st_src1 st_tgt1
                          ⟨i1, rfl, MATCH1⟩)
                  · exact BOT.elim
                · right
                  rcases PTERM with
                    ⟨st_src1, tr, NOTINTACT, STAR, tl, TREL⟩
                  refine ⟨st_src1, tr, NOTINTACT, STAR, tl, ?_⟩
                  exact tr_rel_mon
                    (ev_rel gm) (ev_rel gm')
                    (ev_rel_mon gm gm' TIMP)
                    tr (trace_cut_pterm tr' ** tl) TREL
              · exact FINAL
              · exact PROGRESS
          | bsim_step_stutter i1 st_src1 ORD STAR MATCH1 =>
              rcases MATCH1 with MATCH1 | BOT
              · exact bsim_step.bsim_step_stutter
                  (inj i1) st_src1 (DIMP i1 i ORD) STAR
                  (Or.inr (CIH (inj i1) st_src1 st_tgt
                    ⟨i1, rfl, MATCH1⟩))
              · exact BOT.elim
  · exact ⟨i, rfl, MATCH0⟩

@[rocq_alias Simulation.bsim_to_nostutter_bsim]
theorem bsim_to_nostutter_bsim
    (L1 L2 : semantics) (gm : ident → Option Int)
    (index : Type) (i0 : index)
    (st_src0 : L1.state) (st_tgt0 : L2.state)
    (ord : index → index → Prop)
    (WF : WellFounded ord)
    (BSIM : bsim L1 L2 gm index ord i0 st_src0 st_tgt0) :
    NOSTUTTER.bsim L1 L2 gm index (Relation.TransGen ord)
      i0 st_src0 st_tgt0 := by
  let l : index → L1.state → L2.state → Prop :=
    bsim L1 L2 gm index ord
  apply paco3_acc
    (NOSTUTTER._bsim L1 L2 gm index (Relation.TransGen ord))
    l Bot3
  · intro rr _INC CIH i st_src st_tgt MATCH
    apply paco3_fold
      (NOSTUTTER._bsim L1 L2 gm index (Relation.TransGen ord)) rr
    apply NOSTUTTER._bsim.bsim_intro i st_src st_tgt
    intro SAFESRC
    apply NOSTUTTER.bsim_step.bsim_step_step
    · change bsim L1 L2 gm index ord i st_src st_tgt at MATCH
      induction i using WF.induction generalizing st_src st_tgt with
      | h i IH =>
          have UNFOLD := paco3_unfold
            (_bsim L1 L2 gm index ord)
            (bsim_mon L1 L2 gm index ord)
            Bot3 i st_src st_tgt MATCH
          cases UNFOLD with
          | bsim_intro STEP =>
              cases STEP SAFESRC with
              | bsim_step_step STEP _FINAL _PROGRESS =>
                  intro tr' st_tgt1 STEPTGT
                  rcases STEP tr' st_tgt1 STEPTGT with MATCHSTEP | PTERM
                  · left
                    rcases MATCHSTEP with
                      ⟨st_src1, tr, i1, TREL, STEPS, MATCH1⟩
                    rcases MATCH1 with MATCH1 | BOT
                    · refine ⟨st_src1, tr, i1, TREL, ?_, ?_⟩
                      · rcases STEPS with PLUS | ⟨STAR, ORD⟩
                        · exact Or.inl PLUS
                        · exact Or.inr ⟨STAR, Relation.TransGen.single ORD⟩
                      · exact Or.inr (CIH i1 st_src1 st_tgt1 MATCH1)
                    · exact BOT.elim
                  · exact Or.inr PTERM
              | bsim_step_stutter i1 st_src1 ORD STAR MATCH1 =>
                  intro tr' st_tgt1 STEPTGT
                  rcases MATCH1 with MATCH1 | BOT
                  · have SAFESRC1 : safe L1 st_src1 :=
                      star_safe L1 st_src st_src1 STAR SAFESRC
                    have NEXT :=
                      IH i1 ORD st_src1 st_tgt SAFESRC1 MATCH1
                        tr' st_tgt1 STEPTGT
                    rcases NEXT with MATCHSTEP | PTERM
                    · left
                      rcases MATCHSTEP with
                        ⟨st_src2, tr, i2, TREL, STEPS, MATCH2⟩
                      refine ⟨st_src2, tr, i2, TREL, ?_, MATCH2⟩
                      rcases STEPS with PLUS | ⟨STAR1, ORD1⟩
                      · left
                        exact star_plus_trans
                          L1.step L1.globalenv st_src E0 st_src1
                          tr st_src2 tr STAR PLUS (E0_left tr).symm
                      · right
                        refine ⟨?_, Relation.TransGen.tail ORD1 ORD⟩
                        exact star_trans
                          L1.step L1.globalenv st_src E0 st_src1 STAR
                          tr st_src2 tr STAR1 (E0_left tr).symm
                    · right
                      rcases PTERM with
                        ⟨st_src2, tr, NOTINTACT, STAR1, TREL⟩
                      refine ⟨st_src2, tr, NOTINTACT, ?_, TREL⟩
                      exact star_trans
                        L1.step L1.globalenv st_src E0 st_src1 STAR
                        tr st_src2 tr STAR1 (E0_left tr).symm
                  · exact BOT.elim
    · change bsim L1 L2 gm index ord i st_src st_tgt at MATCH
      induction i using WF.induction generalizing st_src st_tgt with
      | h i IH =>
          have UNFOLD := paco3_unfold
            (_bsim L1 L2 gm index ord)
            (bsim_mon L1 L2 gm index ord)
            Bot3 i st_src st_tgt MATCH
          cases UNFOLD with
          | bsim_intro STEP =>
              cases STEP SAFESRC with
              | bsim_step_step _STEP FINAL _PROGRESS =>
                  exact FINAL
              | bsim_step_stutter i1 st_src1 ORD STAR MATCH1 =>
                  intro retv FINALTGT
                  rcases MATCH1 with MATCH1 | BOT
                  · have SAFESRC1 : safe L1 st_src1 :=
                      star_safe L1 st_src st_src1 STAR SAFESRC
                    rcases IH i1 ORD st_src1 st_tgt SAFESRC1 MATCH1
                        retv FINALTGT with ⟨st_src2, STAR1, FINALSRC⟩
                    refine ⟨st_src2, ?_, FINALSRC⟩
                    exact star_trans
                      L1.step L1.globalenv st_src E0 st_src1 STAR
                      E0 st_src2 E0 STAR1 (E0_left E0).symm
                  · exact BOT.elim
    · change bsim L1 L2 gm index ord i st_src st_tgt at MATCH
      induction i using WF.induction generalizing st_src st_tgt with
      | h i IH =>
          have UNFOLD := paco3_unfold
            (_bsim L1 L2 gm index ord)
            (bsim_mon L1 L2 gm index ord)
            Bot3 i st_src st_tgt MATCH
          cases UNFOLD with
          | bsim_intro STEP =>
              cases STEP SAFESRC with
              | bsim_step_step _STEP _FINAL PROGRESS =>
                  exact PROGRESS
              | bsim_step_stutter i1 st_src1 ORD STAR MATCH1 =>
                  rcases MATCH1 with MATCH1 | BOT
                  · have SAFESRC1 : safe L1 st_src1 :=
                      star_safe L1 st_src st_src1 STAR SAFESRC
                    exact IH i1 ORD st_src1 st_tgt SAFESRC1 MATCH1
                  · exact BOT.elim
  · exact BSIM

@[rocq_alias Simulation.backward_to_nostutter_backward_simulation]
theorem backward_to_nostutter_backward_simulation
    (L1 L2 : semantics) (BS : backward_simulation L1 L2) :
    NOSTUTTER.backward_simulation L1 L2 := by
  cases BS with
  | Backward_simulation index order props =>
      apply NOSTUTTER.backward_simulation.Backward_simulation
        index (Relation.TransGen order)
      refine {
        bsim_order_wf := well_founded_clos_trans order props.bsim_order_wf
        bsim_initial_states_exist := ?_
        bsim_match_initial_states := ?_
      }
      · intro st_init_src INITSRC
        exact props.bsim_initial_states_exist st_init_src INITSRC
      · intro st_init_src_ INITSRC st_init_tgt INITTGT
          st_init_tgt1 TGTCAP gmtgt GVMAPTGT
        rcases props.bsim_match_initial_states
            st_init_src_ INITSRC st_init_tgt INITTGT
            st_init_tgt1 TGTCAP gmtgt GVMAPTGT with
          ⟨i0, st_init_src, st_init_src1, gmsrc,
            INITSRC', SRCCAP, GVMAPSRC, GMSUB, MATCH⟩
        refine ⟨i0, st_init_src, st_init_src1, gmsrc,
          INITSRC', SRCCAP, GVMAPSRC, GMSUB, ?_⟩
        exact bsim_to_nostutter_bsim
          L1 L2 gmtgt index i0 st_init_src1 st_init_tgt1
          order props.bsim_order_wf MATCH

end Simulation
end ClightPlus
