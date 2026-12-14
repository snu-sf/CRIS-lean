/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Behavior
public import ClightPlus.CompCert.Behaviors
public import Paco.gpaco1
public import Paco.gpaco4
public meta import Iris.Std.RocqPorting

@[expose] public section
-- As in CRIS, the Paco simulation uses constructors of coinductive predicates.
set_option linter.internalConstructors false

/-! # STS-to-small-step simulation

Lean port of `compiler_proof/STS2SmallStep.v`.
-/

namespace ClightPlus

open CRIS itreeS Paco
open Behaviors Smallstep
open scoped itreeS.ITreeNotations

@[rocq_alias tr_app]
def tr_app (es : List outinE.{0}) (tr : Tr.t.{0}) : Tr.t.{0} :=
  match es with
  | hd :: tl => Tr.interact hd (tr_app tl tr)
  | [] => tr

@[rocq_alias tr_app_assoc]
theorem tr_app_assoc (tl1 tl2 : List outinE.{0}) (tr : Tr.t.{0}) :
    tr_app tl1 (tr_app tl2 tr) = tr_app (tl1 ++ tl2) tr := by
  induction tl1 with
  | nil => rfl
  | cons hd tl ih =>
      change Tr.interact hd (tr_app tl (tr_app tl2 tr)) =
        Tr.interact hd (tr_app (tl ++ tl2) tr)
      rw [ih]

section MATCHBEH

variable (gvmap : ident → Option Int)

@[rocq_alias match_envvent]
inductive match_envvent : outinE.{0} → event → Prop where
  | match_syscall
      (name : String) (args1 args2 : List eventval) (res1 res2 : eventval)
      (ARGS : List.Forall₂ (evval_rel gvmap) args1 args2)
      (RES : evval_rel gvmap res1 res2) :
      match_envvent
        (outinE.obs_io ("compcert::" ++ name)
          (ULift.{1,0} (List eventval × eventval)) EventUnit.{0}
          (ULift.up (args1, res1)) PUnit.unit)
        (Event_syscall name args2 res2)
  | match_vload
      (chunk : memory_chunk) (symb : ident) (ofs : ptrofs)
      (res1 res2 : eventval)
      (RES : evval_rel gvmap res1 res2) :
      match_envvent
        (outinE.obs_io "compcert::vload"
          (ULift.{1,0} (memory_chunk × ident × ptrofs × eventval)) EventUnit.{0}
          (ULift.up (chunk, symb, ofs, res1)) PUnit.unit)
        (Event_vload chunk symb ofs res2)
  | match_vstore
      (chunk : memory_chunk) (symb : ident) (ofs : ptrofs)
      (arg1 arg2 : eventval)
      (ARG : evval_rel gvmap arg1 arg2) :
      match_envvent
        (outinE.obs_io "compcert::vstore"
          (ULift.{1,0} (memory_chunk × ident × ptrofs × eventval)) EventUnit.{0}
          (ULift.up (chunk, symb, ofs, arg1)) PUnit.unit)
        (Event_vstore chunk symb ofs arg2)
  | match_annot
      (text : String) (args1 args2 : List eventval)
      (ARGS : List.Forall₂ (evval_rel gvmap) args1 args2) :
      match_envvent
        (outinE.obs_io "compcert::annot"
          (ULift.{1,0} (String × List eventval)) EventUnit.{0}
          (ULift.up (text, args1)) PUnit.unit)
        (Event_annot text args2)

@[rocq_alias _match_react]
inductive _match_react
    (coself : Tr.t.{0} → traceinf → Prop) :
    Tr.t.{0} → traceinf → Prop where
  | match_cons
      (mev : outinE.{0}) (ev : event)
      (mtrinf : Tr.t.{0}) (trinf : traceinf)
      (MATCH : match_envvent gvmap mev ev)
      (CONT : coself mtrinf trinf) :
      _match_react coself (Tr.interact mev mtrinf) (Econsinf ev trinf)

@[rocq_alias match_react]
def match_react : Tr.t.{0} → traceinf → Prop :=
  paco2 (_match_react gvmap) Bot2

@[rocq_alias match_react_mon]
theorem match_react_mon : monotone2 (_match_react gvmap) := by
  intro mtr trinf r r' H LE
  cases H with
  | match_cons mev ev mtrinf trinf MATCH CONT =>
      exact .match_cons mev ev mtrinf trinf MATCH (LE _ _ CONT)

private theorem match_react_inv (mtr : Tr.t.{0}) (trinf : traceinf)
    (MATCH : match_react gvmap mtr trinf) :
    ∃ mev ev mtr' trinf',
      mtr = Tr.interact mev mtr' ∧ trinf = Econsinf ev trinf' ∧
      match_envvent gvmap mev ev ∧ match_react gvmap mtr' trinf' := by
  have MUNFOLD := paco2_unfold (_match_react gvmap)
    (match_react_mon gvmap) Bot2 mtr trinf MATCH
  cases MUNFOLD with
  | match_cons mev ev mtr' trinf' HEAD CONT =>
      refine ⟨mev, ev, mtr', trinf', rfl, rfl, HEAD, ?_⟩
      cases CONT with
      | inl CONT => exact CONT
      | inr BOT => exact BOT.elim

@[rocq_alias src_behaves_like]
inductive src_behaves_like : Beh.L.{0} → program_behavior → Prop where
  | case_Terminates
      (tr : trace) (mtr : List outinE.{0}) (r : int) (st_src : Beh.L.{0})
      (MATCH : List.Forall₂ (match_envvent gvmap) mtr tr)
      (BEHAVES : Beh.of_itree st_src
        (tr_app mtr (Tr.done (((Vint r : val)↑) : Any.t.{0})))) :
      src_behaves_like st_src (Terminates tr r)
  | case_Diverges
      (tr : trace) (mtr : List outinE.{0}) (st_src : Beh.L.{0})
      (MATCH : List.Forall₂ (match_envvent gvmap) mtr tr)
      (BEHAVES : Beh.of_itree st_src (tr_app mtr Tr.spin)) :
      src_behaves_like st_src (Diverges tr)
  | case_Reacts
      (trinf : traceinf) (mtrinf : Tr.t.{0}) (st_src : Beh.L.{0})
      (MATCHINF : match_react gvmap mtrinf trinf)
      (BEHAVES : Beh.of_itree st_src mtrinf) :
      src_behaves_like st_src (Reacts trinf)
  | case_PTerm
      (tr : trace) (mtr : List outinE.{0}) (st_src : Beh.L.{0})
      (MATCH : List.Forall₂ (match_envvent gvmap) mtr tr)
      (BEHAVES : Beh.of_itree st_src (tr_app mtr Tr.abort)) :
      src_behaves_like st_src (Partial_terminates tr)
  | case_Goes_wrong
      (tr : trace) (mtr : List outinE.{0}) (st_src : Beh.L.{0})
      (MATCH : List.Forall₂ (match_envvent gvmap) mtr tr)
      (BEHAVES : ∀ tr', Beh.of_itree st_src (tr_app mtr tr')) :
      src_behaves_like st_src (Goes_wrong tr)

end MATCHBEH

section MATCHBEHMON

@[rocq_alias match_envvent_map_mon]
theorem match_envvent_map_mon
    (gm0 gm1 : ident → Option Int) (ev : outinE.{0}) (a : event)
    (LE : Simulation.gm_improves gm0 gm1)
    (M0 : match_envvent gm0 ev a) :
    match_envvent gm1 ev a := by
  have liftArgs : ∀ {args1 args2 : List eventval},
      List.Forall₂ (evval_rel gm0) args1 args2 →
        List.Forall₂ (evval_rel gm1) args1 args2 := by
    intro args1 args2 ARGS
    induction ARGS with
    | nil => exact .nil
    | cons REL _ IH =>
        apply List.Forall₂.cons
        · exact evval_rel_trans gm0 gm1 _ _ _ LE REL
            (Simulation.evval_rel_refl gm1 _)
        · exact IH
  cases M0 with
  | match_syscall name args1 args2 res1 res2 ARGS RES =>
      apply match_envvent.match_syscall
      · exact liftArgs ARGS
      · exact evval_rel_trans gm0 gm1 _ _ _ LE RES
          (Simulation.evval_rel_refl gm1 _)
  | match_vload chunk symb ofs res1 res2 RES =>
      apply match_envvent.match_vload
      exact evval_rel_trans gm0 gm1 _ _ _ LE RES
        (Simulation.evval_rel_refl gm1 _)
  | match_vstore chunk symb ofs arg1 arg2 ARG =>
      apply match_envvent.match_vstore
      exact evval_rel_trans gm0 gm1 _ _ _ LE ARG
        (Simulation.evval_rel_refl gm1 _)
  | match_annot text args1 args2 ARGS =>
      apply match_envvent.match_annot
      exact liftArgs ARGS

@[rocq_alias match_react_map_mon]
theorem match_react_map_mon
    (gm0 gm1 : ident → Option Int) (inftr_src : Tr.t.{0})
    (inftr_tgt : traceinf)
    (LE : Simulation.gm_improves gm0 gm1)
    (M0 : match_react gm0 inftr_src inftr_tgt) :
    match_react gm1 inftr_src inftr_tgt := by
  let R : Tr.t.{0} → traceinf → Prop := match_react gm0
  have HR : R <2= match_react gm1 := by
    apply paco2_acc (_match_react gm1) R Bot2
    intro rr INC CIH mtr trinf M
    have MUNFOLD := paco2_unfold (_match_react gm0)
      (match_react_mon gm0) Bot2 mtr trinf M
    cases MUNFOLD with
    | match_cons mev ev mtrinf trinf MATCH CONT =>
        apply paco2_fold
        apply _match_react.match_cons
        · exact match_envvent_map_mon gm0 gm1 mev ev LE MATCH
        · right
          apply CIH
          cases CONT with
          | inl CONT => exact CONT
          | inr BOT => exact BOT.elim
  exact HR inftr_src inftr_tgt M0

@[rocq_alias src_behaves_like_map_mon]
theorem src_behaves_like_map_mon
    (gm0 gm1 : ident → Option Int) (st_src : Beh.L.{0})
    (beh_tgt : program_behavior)
    (LE : Simulation.gm_improves gm0 gm1)
    (M0 : src_behaves_like gm0 st_src beh_tgt) :
    src_behaves_like gm1 st_src beh_tgt := by
  have liftEvents : ∀ {mtr : List outinE.{0}} {tr : trace},
      List.Forall₂ (match_envvent gm0) mtr tr →
        List.Forall₂ (match_envvent gm1) mtr tr := by
    intro mtr tr MATCH
    induction MATCH with
    | nil => exact .nil
    | cons HEAD _ IH =>
        exact .cons (match_envvent_map_mon gm0 gm1 _ _ LE HEAD) IH
  cases M0 with
  | case_Terminates tr mtr r st_src MATCH BEHAVES =>
      exact .case_Terminates tr mtr r st_src (liftEvents MATCH) BEHAVES
  | case_Diverges tr mtr st_src MATCH BEHAVES =>
      exact .case_Diverges tr mtr st_src (liftEvents MATCH) BEHAVES
  | case_Reacts trinf mtrinf st_src MATCHINF BEHAVES =>
      exact .case_Reacts trinf mtrinf st_src
        (match_react_map_mon gm0 gm1 mtrinf trinf LE MATCHINF) BEHAVES
  | case_PTerm tr mtr st_src MATCH BEHAVES =>
      exact .case_PTerm tr mtr st_src (liftEvents MATCH) BEHAVES
  | case_Goes_wrong tr mtr st_src MATCH BEHAVES =>
      exact .case_Goes_wrong tr mtr st_src (liftEvents MATCH) BEHAVES

@[rocq_alias src_behaves_like_cris_refinement_mon]
theorem src_behaves_like_cris_refinement_mon
    (gm : ident → Option Int) (st_src0 st_src1 : Beh.L.{0})
    (beh_tgt : program_behavior)
    (IMPROVE_CRIS : Beh.of_itree st_src0 <1= Beh.of_itree st_src1)
    (M0 : src_behaves_like gm st_src0 beh_tgt) :
    src_behaves_like gm st_src1 beh_tgt := by
  cases M0 with
  | case_Terminates tr mtr r st_src MATCH BEHAVES =>
      exact .case_Terminates tr mtr r st_src1 MATCH
        (IMPROVE_CRIS _ BEHAVES)
  | case_Diverges tr mtr st_src MATCH BEHAVES =>
      exact .case_Diverges tr mtr st_src1 MATCH
        (IMPROVE_CRIS _ BEHAVES)
  | case_Reacts trinf mtrinf st_src MATCHINF BEHAVES =>
      exact .case_Reacts trinf mtrinf st_src1 MATCHINF
        (IMPROVE_CRIS _ BEHAVES)
  | case_PTerm tr mtr st_src MATCH BEHAVES =>
      exact .case_PTerm tr mtr st_src1 MATCH
        (IMPROVE_CRIS _ BEHAVES)
  | case_Goes_wrong tr mtr st_src MATCH BEHAVES =>
      apply src_behaves_like.case_Goes_wrong tr mtr st_src1 MATCH
      intro tr'
      exact IMPROVE_CRIS _ (BEHAVES tr')

end MATCHBEHMON

section MATCHBEHTRANS

@[rocq_alias match_envvent_trans]
theorem match_envvent_trans
    (o o1 : ident → Option Int) (x : event) (y : outinE.{0}) (y0 : event)
    (R1 : match_envvent o1 y x)
    (R2 : ev_rel o x y0)
    (LE : Simulation.gm_improves o1 o) :
    match_envvent o y y0 := by
  cases R1 with
  | match_syscall name args1 args2 res1 res2 ARGS RES =>
      cases y0 with
      | Event_pterm =>
          change Event_syscall name args2 res2 = Event_pterm at R2
          cases R2
      | Event_syscall name' args3 res3 =>
          change name = name' ∧ List.Forall₂ (evval_rel o) args2 args3 ∧
            evval_rel o res2 res3 at R2
          rcases R2 with ⟨rfl, ARGS23, RES23⟩
          apply match_envvent.match_syscall
          · exact evval_rel_list_trans o1 o args1 args2 args3 LE ARGS ARGS23
          · exact evval_rel_trans o1 o res1 res2 res3 LE RES RES23
      | Event_vload chunk id ofs res =>
          change Event_syscall name args2 res2 = Event_vload chunk id ofs res at R2
          cases R2
      | Event_vstore chunk id ofs arg =>
          change Event_syscall name args2 res2 = Event_vstore chunk id ofs arg at R2
          cases R2
      | Event_annot text args =>
          change Event_syscall name args2 res2 = Event_annot text args at R2
          cases R2
  | match_vload chunk symb ofs res1 res2 RES =>
      cases y0 with
      | Event_pterm =>
          change Event_vload chunk symb ofs res2 = Event_pterm at R2
          cases R2
      | Event_syscall name args res =>
          change Event_vload chunk symb ofs res2 = Event_syscall name args res at R2
          cases R2
      | Event_vload chunk' symb' ofs' res3 =>
          change chunk = chunk' ∧ symb = symb' ∧ ofs = ofs' ∧
            evval_rel o res2 res3 at R2
          rcases R2 with ⟨rfl, rfl, rfl, RES23⟩
          apply match_envvent.match_vload
          exact evval_rel_trans o1 o res1 res2 res3 LE RES RES23
      | Event_vstore chunk' symb' ofs' arg =>
          change Event_vload chunk symb ofs res2 =
            Event_vstore chunk' symb' ofs' arg at R2
          cases R2
      | Event_annot text args =>
          change Event_vload chunk symb ofs res2 = Event_annot text args at R2
          cases R2
  | match_vstore chunk symb ofs arg1 arg2 ARG =>
      cases y0 with
      | Event_pterm =>
          change Event_vstore chunk symb ofs arg2 = Event_pterm at R2
          cases R2
      | Event_syscall name args res =>
          change Event_vstore chunk symb ofs arg2 = Event_syscall name args res at R2
          cases R2
      | Event_vload chunk' symb' ofs' res =>
          change Event_vstore chunk symb ofs arg2 =
            Event_vload chunk' symb' ofs' res at R2
          cases R2
      | Event_vstore chunk' symb' ofs' arg3 =>
          change chunk = chunk' ∧ symb = symb' ∧ ofs = ofs' ∧
            evval_rel o arg2 arg3 at R2
          rcases R2 with ⟨rfl, rfl, rfl, ARG23⟩
          apply match_envvent.match_vstore
          exact evval_rel_trans o1 o arg1 arg2 arg3 LE ARG ARG23
      | Event_annot text args =>
          change Event_vstore chunk symb ofs arg2 = Event_annot text args at R2
          cases R2
  | match_annot text args1 args2 ARGS =>
      cases y0 with
      | Event_pterm =>
          change Event_annot text args2 = Event_pterm at R2
          cases R2
      | Event_syscall name args res =>
          change Event_annot text args2 = Event_syscall name args res at R2
          cases R2
      | Event_vload chunk symb ofs res =>
          change Event_annot text args2 = Event_vload chunk symb ofs res at R2
          cases R2
      | Event_vstore chunk symb ofs arg =>
          change Event_annot text args2 = Event_vstore chunk symb ofs arg at R2
          cases R2
      | Event_annot text' args3 =>
          change text = text' ∧ List.Forall₂ (evval_rel o) args2 args3 at R2
          rcases R2 with ⟨rfl, ARGS23⟩
          apply match_envvent.match_annot
          exact evval_rel_list_trans o1 o args1 args2 args3 LE ARGS ARGS23

@[rocq_alias match_envvents_trans]
theorem match_envvents_trans
    (o o1 : ident → Option Int) (t t' : trace) (mtr : List outinE.{0})
    (R1 : List.Forall₂ (match_envvent o1) mtr t)
    (R2 : tr_rel (ev_rel o) t t')
    (LE : Simulation.gm_improves o1 o) :
    List.Forall₂ (match_envvent o) mtr t' := by
  induction R1 generalizing t' with
  | nil =>
      cases R2
      exact .nil
  | cons HEAD TAIL IH =>
      cases R2 with
      | cons HEAD2 TAIL2 =>
          exact .cons (match_envvent_trans o o1 _ _ _ HEAD HEAD2 LE)
            (IH _ TAIL2)

@[rocq_alias match_envvents_inf_trans]
theorem match_envvents_inf_trans
    (o o1 : ident → Option Int) (t t' : traceinf) (mtr : Tr.t.{0})
    (R1 : match_react o1 mtr t)
    (R2 : trinf_rel (ev_rel o) t t')
    (LE : Simulation.gm_improves o1 o) :
    match_react o mtr t' := by
  let R : Tr.t.{0} → traceinf → Prop := fun mtr t' =>
    ∃ t, match_react o1 mtr t ∧ trinf_rel (ev_rel o) t t'
  have HR : R <2= match_react o := by
    apply paco2_acc (_match_react o) R Bot2
    intro rr INC CIH mtr t' REL
    rcases REL with ⟨t, MATCH, TREL⟩
    rcases match_react_inv o1 mtr t MATCH with
      ⟨mev, ev, mtr0, tr0, HMTR, HT, HMEV, HMATCH⟩
    rcases Behaviors.trinf_rel_inv (ev_rel o) t t' TREL with
      ⟨ev', ev0, tr0', tr1, HT', HTGT, HEV, HTR⟩
    have HMID : ev = ev' ∧ tr0 = tr0' :=
      Econsinf_injective (HT.symm.trans HT')
    rcases HMID with ⟨rfl, rfl⟩
    subst mtr
    subst t'
    apply paco2_fold
    apply _match_react.match_cons
    · exact match_envvent_trans o o1 ev mev ev0 HMEV HEV LE
    · right
      exact CIH mtr0 tr1 ⟨tr0, HMATCH, HTR⟩
  exact HR mtr t' ⟨t, R1, R2⟩

end MATCHBEHTRANS

local notation "crisL" => Beh.L

section IMPROVES

@[rocq_alias improves2]
def improves2 {L : semantics} (gvmap : ident → Option Int)
    (st_src : Beh.L.{0}) (st_tgt : L.state) : Prop :=
  ∀ beh_tgt, state_behaves L st_tgt beh_tgt →
    src_behaves_like gvmap st_src beh_tgt

@[rocq_alias improves2_program]
def improves2_program (prog_src : crisL) (L : semantics) : Prop :=
  ∀ ogvmap beh_tgt, program_observes L (ogvmap, beh_tgt) →
    match ogvmap with
    | some gvmap => src_behaves_like gvmap prog_src beh_tgt
    | none => True

@[rocq_alias improves_combine]
theorem improves_combine
    (prog_src0 prog_src1 : crisL) (L : semantics)
    (IMPROVE_CRIS : Beh.of_itree prog_src0 <1= Beh.of_itree prog_src1)
    (IMPROVE : improves2_program prog_src0 L) :
    improves2_program prog_src1 L := by
  intro ogvmap beh_tgt BEH
  have H := IMPROVE ogvmap beh_tgt BEH
  cases ogvmap with
  | none => exact True.intro
  | some gvmap =>
      exact src_behaves_like_cris_refinement_mon gvmap prog_src0 prog_src1
        beh_tgt IMPROVE_CRIS H

@[rocq_alias improves2_map_mon]
theorem improves2_map_mon
    (L : semantics) (gm0 gm1 : ident → Option Int)
    (st_src : crisL) (st_tgt : L.state)
    (LE : Simulation.gm_improves gm0 gm1)
    (M0 : improves2 gm0 st_src st_tgt) :
    improves2 gm1 st_src st_tgt := by
  intro beh_tgt BEH
  exact src_behaves_like_map_mon gm0 gm1 st_src beh_tgt LE
    (M0 beh_tgt BEH)

end IMPROVES

private def tr_head? (tr : Tr.t.{0}) : Option outinE.{0} :=
  match PFunctor.M.dest tr with
  | ⟨Tr.Shape.interact hd, _⟩ => some hd
  | _ => none

private def tr_tail? (tr : Tr.t.{0}) : Option Tr.t.{0} :=
  match PFunctor.M.dest tr with
  | ⟨Tr.Shape.interact _, children⟩ => some (children PUnit.unit)
  | _ => none

@[simp] private theorem tr_head?_done (retv : Any.t.{0}) :
    tr_head? (Tr.done retv) = none := by
  rfl

@[simp] private theorem tr_head?_abort : tr_head? Tr.abort = none := by
  rfl

@[simp] private theorem tr_head?_spin : tr_head? Tr.spin = none := by
  rfl

@[simp] private theorem tr_head?_hang (e : hangE.{0}) :
    tr_head? (Tr.hang e) = none := by
  rfl

@[simp] private theorem tr_head?_interact (hd : outinE.{0}) (tl : Tr.t.{0}) :
    tr_head? (Tr.interact hd tl) = some hd := by
  rfl

@[simp] private theorem tr_tail?_interact (hd : outinE.{0}) (tl : Tr.t.{0}) :
    tr_tail? (Tr.interact hd tl) = some tl := by
  rfl

private theorem tr_interact_injective {hd hd' : outinE.{0}}
    {tl tl' : Tr.t.{0}} (EQ : Tr.interact hd tl = Tr.interact hd' tl') :
    hd = hd' ∧ tl = tl' := by
  constructor
  · have HEAD := congrArg tr_head? EQ
    simpa only [tr_head?_interact, Option.some.injEq] using HEAD
  · have TAIL := congrArg tr_tail? EQ
    simpa only [tr_tail?_interact, Option.some.injEq] using TAIL

section SRCPROP

@[rocq_alias itree_abort_anytime]
theorem itree_abort_anytime
    (st_src : Beh.L.{0}) (t1 : List outinE.{0}) (t2 : Tr.t.{0})
    (BEH : Beh.of_itree st_src (tr_app t1 t2)) :
    Beh.of_itree st_src (tr_app t1 Tr.abort) := by
  let R : Beh.L.{0} → Tr.t.{0} → Prop := fun st tr =>
    ∃ t1 t2, tr = tr_app t1 Tr.abort ∧
      Beh.of_itree st (tr_app t1 t2)
  have HR : R <2= Beh.of_itree := by
    apply paco2_acc Beh._of_itree R Bot2
    intro rr INC CIH st tr REL
    rcases REL with ⟨t1, t2, rfl, HBEH⟩
    let P : Beh.L.{0} → Tr.t.{0} → Prop := fun st tr =>
      ∀ t1 t2, tr = tr_app t1 t2 →
        paco2 Beh._of_itree rr st (tr_app t1 Tr.abort)
    have HP : Beh.of_itree <2= P := by
      apply Beh.of_itree_ind P
      intro st tr STEP t1 t2 EQ
      cases STEP with
      | sb_final retv =>
          cases t1 with
          | nil =>
              apply paco2_fold
              exact Beh._of_itree.sb_abort _
          | cons hd tl =>
              have HEAD := congrArg tr_head? EQ
              simp only [tr_head?_done, tr_app, tr_head?_interact] at HEAD
              cases HEAD
      | sb_abort st =>
          cases t1 with
          | nil =>
              apply paco2_fold
              exact Beh._of_itree.sb_abort _
          | cons hd tl =>
              have HEAD := congrArg tr_head? EQ
              simp only [tr_head?_abort, tr_app, tr_head?_interact] at HEAD
              cases HEAD
      | sb_spin st SPIN =>
          cases t1 with
          | nil =>
              apply paco2_fold
              exact Beh._of_itree.sb_abort _
          | cons hd tl =>
              have HEAD := congrArg tr_head? EQ
              simp only [tr_head?_spin, tr_app, tr_head?_interact] at HEAD
              cases HEAD
      | sb_tau st tr STEP =>
          have NEXT := STEP.2 t1 t2 EQ
          apply paco2_fold
          apply Beh._of_itree.sb_tau
          exact paco2_unfold Beh._of_itree Beh.of_itree_mon rr _ _ NEXT
      | sb_hang O I fn args k =>
          cases t1 with
          | nil =>
              apply paco2_fold
              exact Beh._of_itree.sb_abort _
          | cons hd tl =>
              have HEAD := congrArg tr_head? EQ
              simp only [tr_head?_hang, tr_app, tr_head?_interact] at HEAD
              cases HEAD
      | sb_interact O I fn args rv tr k TL =>
          cases t1 with
          | nil =>
              apply paco2_fold
              exact Beh._of_itree.sb_abort _
          | cons hd tl =>
              change Tr.interact (outinE.obs_io fn O I args rv) tr =
                Tr.interact hd (tr_app tl t2) at EQ
              rcases tr_interact_injective EQ with ⟨HEAD, TAIL⟩
              subst hd
              apply paco2_fold
              apply Beh._of_itree.sb_interact
              right
              apply CIH
              refine ⟨tl, t2, rfl, ?_⟩
              simpa only [TAIL] using TL
      | sb_choose X k tr x STEP =>
          have NEXT := STEP.2 t1 t2 EQ
          apply paco2_fold
          apply Beh._of_itree.sb_choose X k _ x
          exact paco2_unfold Beh._of_itree Beh.of_itree_mon rr _ _ NEXT
      | sb_take X k tr STEP =>
          apply paco2_fold
          apply Beh._of_itree.sb_take X k
          intro x
          have NEXT := (STEP x).2 t1 t2 EQ
          exact paco2_unfold Beh._of_itree Beh.of_itree_mon rr _ _ NEXT
    exact HP _ _ HBEH t1 t2 rfl
  exact HR _ _ ⟨t1, t2, rfl, BEH⟩

end SRCPROP

section TRANSL

@[rocq_alias transl_event]
def transl_event (e : event) : outinE.{0} :=
  match e with
  | Event_syscall name args res =>
      outinE.obs_io ("compcert::" ++ name)
        (ULift.{1,0} (List eventval × eventval)) EventUnit.{0}
        (ULift.up (args, res)) PUnit.unit
  | Event_vload chunk symb ofs res =>
      outinE.obs_io "compcert::vload"
        (ULift.{1,0} (memory_chunk × ident × ptrofs × eventval)) EventUnit.{0}
        (ULift.up (chunk, symb, ofs, res)) PUnit.unit
  | Event_vstore chunk symb ofs arg =>
      outinE.obs_io "compcert::vstore"
        (ULift.{1,0} (memory_chunk × ident × ptrofs × eventval)) EventUnit.{0}
        (ULift.up (chunk, symb, ofs, arg)) PUnit.unit
  | Event_annot text args =>
      outinE.obs_io "compcert::annot"
        (ULift.{1,0} (String × List eventval)) EventUnit.{0}
        (ULift.up (text, args)) PUnit.unit
  | Event_pterm =>
      outinE.obs_io "" EventUnit.{0} EventUnit.{0}
        PUnit.unit PUnit.unit

@[rocq_alias transl_event_correct]
theorem transl_event_correct (e : event) (gm : ident → Option Int)
    (INTACT : e ≠ Event_pterm) :
    match_envvent gm (transl_event e) e := by
  cases e with
  | Event_pterm => exact (INTACT rfl).elim
  | Event_syscall name args res =>
      apply match_envvent.match_syscall
      · exact Simulation.evval_list_rel_refl gm args
      · exact Simulation.evval_rel_refl gm res
  | Event_vload chunk symb ofs res =>
      apply match_envvent.match_vload
      exact Simulation.evval_rel_refl gm res
  | Event_vstore chunk symb ofs arg =>
      apply match_envvent.match_vstore
      exact Simulation.evval_rel_refl gm arg
  | Event_annot text args =>
      apply match_envvent.match_annot
      exact Simulation.evval_list_rel_refl gm args

@[rocq_alias transl_events_correct]
theorem transl_events_correct (es : trace) (gm : ident → Option Int)
    (INTACT : trace_intact es) :
    List.Forall₂ (match_envvent gm) (List.map transl_event es) es := by
  induction es with
  | nil => exact .nil
  | cons hd tl IH =>
      apply List.Forall₂.cons
      · apply transl_event_correct
        intro EQ
        apply INTACT
        subst hd
        exact List.mem_cons_self
      · apply IH
        intro MEM
        exact INTACT (List.mem_cons_of_mem _ MEM)

@[rocq_alias transl_traceinf]
def transl_traceinf (trinf : traceinf) : Tr.t.{0} :=
  PFunctor.M.corec (F := Tr.P.{0})
    (fun trinf : traceinf =>
      let observed := traceinf.observe trinf
      ⟨Tr.Shape.interact (transl_event observed.1),
        fun _ => observed.2⟩)
    trinf

@[simp] private theorem transl_traceinf_Econsinf (e : event) (trinf : traceinf) :
    transl_traceinf (Econsinf e trinf) =
      Tr.interact (transl_event e) (transl_traceinf trinf) := by
  unfold transl_traceinf
  rw [PFunctor.M.corec_def]
  rfl

@[rocq_alias _tr_unfold]
theorem _tr_unfold (tr : Tr.t.{0}) :
    tr =
      match PFunctor.M.dest tr with
      | ⟨Tr.Shape.done r, _⟩ => Tr.done r
      | ⟨Tr.Shape.abort, _⟩ => Tr.abort
      | ⟨Tr.Shape.spin, _⟩ => Tr.spin
      | ⟨Tr.Shape.hang e, _⟩ => Tr.hang e
      | ⟨Tr.Shape.interact e, children⟩ =>
          Tr.interact e (children PUnit.unit) := by
  calc
    tr = PFunctor.M.mk (PFunctor.M.dest tr) :=
      (PFunctor.M.mk_dest tr).symm
    _ =
        match PFunctor.M.dest tr with
        | ⟨Tr.Shape.done r, _⟩ => Tr.done r
        | ⟨Tr.Shape.abort, _⟩ => Tr.abort
        | ⟨Tr.Shape.spin, _⟩ => Tr.spin
        | ⟨Tr.Shape.hang e, _⟩ => Tr.hang e
        | ⟨Tr.Shape.interact e, children⟩ =>
            Tr.interact e (children PUnit.unit) := by
      rcases hdest : PFunctor.M.dest tr with ⟨shape, children⟩
      cases shape with
      | done r =>
          unfold Tr.done Tr.mk
          congr
          funext i
          exact nomatch i
      | abort =>
          unfold Tr.abort Tr.mk
          congr
          funext i
          exact nomatch i
      | spin =>
          unfold Tr.spin Tr.mk
          congr
          funext i
          exact nomatch i
      | hang e =>
          unfold Tr.hang Tr.mk
          congr
          funext i
          exact nomatch i
      | interact e =>
          unfold Tr.interact Tr.mk
          congr

@[rocq_alias transl_traceinf_app]
theorem transl_traceinf_app (tr : trace) (tr' : traceinf) :
    transl_traceinf (tr *** tr') =
      tr_app (List.map transl_event tr) (transl_traceinf tr') := by
  induction tr with
  | nil => rfl
  | cons hd tl IH =>
      change transl_traceinf (Econsinf hd (tl *** tr')) =
        Tr.interact (transl_event hd)
          (tr_app (List.map transl_event tl) (transl_traceinf tr'))
      rw [transl_traceinf_Econsinf]
      rw [IH]

@[rocq_alias _traceinf_intact]
inductive _traceinf_intact (r : traceinf → Prop) : traceinf → Prop where
  | case_cons (e : event) (trinf : traceinf)
      (NOPTERM : e ≠ Event_pterm) (CONT : r trinf) :
      _traceinf_intact r (Econsinf e trinf)

@[rocq_alias traceinf_intact]
def traceinf_intact : traceinf → Prop :=
  paco1 _traceinf_intact Bot1

@[rocq_alias traceinf_intact_mon]
theorem traceinf_intact_mon : monotone1 _traceinf_intact := by
  intro trinf r r' H LE
  cases H with
  | case_cons e trinf NOPTERM CONT =>
      exact .case_cons e trinf NOPTERM (LE _ CONT)

@[rocq_alias transl_traceinf_correct]
theorem transl_traceinf_correct (einf : traceinf)
    (gm : ident → Option Int) (INTACT : traceinf_intact einf) :
    match_react gm (transl_traceinf einf) einf := by
  let R : Tr.t.{0} → traceinf → Prop := fun mtr einf =>
    mtr = transl_traceinf einf ∧ traceinf_intact einf
  have HR : R <2= match_react gm := by
    apply paco2_acc (_match_react gm) R Bot2
    intro rr INC CIH mtr einf REL
    rcases REL with ⟨rfl, HINTACT⟩
    have HUNFOLD := paco1_unfold _traceinf_intact traceinf_intact_mon
      Bot1 einf HINTACT
    cases HUNFOLD with
    | case_cons e trinf NOPTERM CONT =>
        rw [transl_traceinf_Econsinf]
        apply paco2_fold
        apply _match_react.match_cons
        · exact transl_event_correct e gm NOPTERM
        · right
          apply CIH
          refine ⟨rfl, ?_⟩
          cases CONT with
          | inl CONT => exact CONT
          | inr BOT => exact BOT.elim
  exact HR _ _ ⟨rfl, INTACT⟩

end TRANSL

section IMPROVETRANS

@[rocq_alias prefixC]
inductive prefixC (r : traceinf → Prop) : traceinf → Prop where
  | prefixC_intro (trinf : traceinf) (trs : trace)
      (INPUT : r trinf) (MATCH : trace_intact trs) :
      prefixC r (trs *** trinf)

@[rocq_alias prefixC_mon]
theorem prefixC_mon : monotone1 prefixC := by
  intro trinf r1 r2 H LE
  cases H with
  | prefixC_intro trinf trs INPUT MATCH =>
      exact .prefixC_intro trinf trs (LE _ INPUT) MATCH

@[rocq_alias prefixC_wrespectful]
theorem prefixC_wrespectful :
    wrespectful1 _traceinf_intact prefixC := by
  constructor
  · exact prefixC_mon
  · intro l r LE STEP trinf PREFIX
    cases PREFIX with
    | prefixC_intro trinf trs INPUT MATCH =>
        cases trs with
        | nil =>
            exact traceinf_intact_mon trinf r (rclo1 prefixC r)
              (STEP trinf INPUT) (by
              intro trinf H
              exact rclo1.base H)
        | cons hd tl =>
            apply _traceinf_intact.case_cons
            · intro EQ
              apply MATCH
              subst hd
              exact List.mem_cons_self
            · apply rclo1.clo'
              · intro trinf H
                exact rclo1.base (LE trinf H)
              · apply prefixC.prefixC_intro trinf tl INPUT
                intro MEM
                exact MATCH (List.mem_cons_of_mem _ MEM)

@[rocq_alias prefixC_spec]
theorem prefixC_spec :
    prefixC <2= gupaco1 _traceinf_intact (cpn1 _traceinf_intact) := by
  intro r trinf H
  exact wrespect1_uclo _traceinf_intact prefixC traceinf_intact_mon
    prefixC_wrespectful r trinf H

@[rocq_alias forever_intact]
theorem forever_intact (einf : traceinf) (L : semantics) (s : L.state)
    (FOREVER : Forever_reactive L s einf) :
    traceinf_intact einf := by
  unfold traceinf_intact
  apply gpaco1_init _traceinf_intact (cpn1 _traceinf_intact)
    traceinf_intact_mon (cpn1_wcompat _traceinf_intact traceinf_intact_mon)
  let R : traceinf → Prop := fun einf =>
    ∃ s : L.state, Forever_reactive L s einf
  apply gpaco1_cofix _traceinf_intact (cpn1 _traceinf_intact)
    traceinf_intact_mon Bot1 Bot1 R
  intro rr INC CIH einf REL
  rcases REL with ⟨s, HFOREVER⟩
  have HUNFOLD := forever_reactive_unfold
    L.step L.globalenv s einf HFOREVER
  cases HUNFOLD with
  | forever_reactive_intro s2 t T INTACT STAR NONEMPTY CONT =>
      cases t with
      | nil => exact (NONEMPTY rfl).elim
      | cons hd tl =>
          apply gpaco1_step _traceinf_intact (cpn1 _traceinf_intact)
            traceinf_intact_mon Bot1 rr
          apply _traceinf_intact.case_cons
          · intro EQ
            apply INTACT
            subst hd
            exact List.mem_cons_self
          · apply prefixC_spec
            apply prefixC.prefixC_intro T tl
            · exact CIH T ⟨s2, CONT⟩
            · intro MEM
              exact INTACT (List.mem_cons_of_mem _ MEM)
  exact ⟨s, FOREVER⟩

@[rocq_alias match_react_app]
theorem match_react_app
    (gm : ident → Option Int) (mtr : List outinE.{0})
    (mtr' : Tr.t.{0}) (tr : trace) (tr' : traceinf)
    (MATCH1 : List.Forall₂ (match_envvent gm) mtr tr)
    (MATCH2 : match_react gm mtr' tr') :
    match_react gm (tr_app mtr mtr') (tr *** tr') := by
  induction MATCH1 with
  | nil => exact MATCH2
  | cons HEAD TAIL IH =>
      apply paco2_fold
      exact _match_react.match_cons _ _ _ _ HEAD (Or.inl IH)

@[rocq_alias match_react_app_inv_r]
theorem match_react_app_inv_r
    (gm : ident → Option Int) (mtrinf : Tr.t.{0})
    (t : trace) (t0 : traceinf)
    (MATCHINF : match_react gm mtrinf (t *** t0)) :
    ∃ mtr mtrinf', List.Forall₂ (match_envvent gm) mtr t ∧
      match_react gm mtrinf' t0 ∧ mtrinf = tr_app mtr mtrinf' := by
  induction t generalizing mtrinf with
  | nil =>
      exact ⟨[], mtrinf, .nil, MATCHINF, rfl⟩
  | cons hd tl IH =>
      rcases match_react_inv gm mtrinf (Econsinf hd (tl *** t0)) MATCHINF with
        ⟨mev, ev, mtrinf0, trinf0, HMTR, HTR, HEAD, CONT⟩
      rcases Econsinf_injective HTR with ⟨HEV, HTAIL⟩
      subst ev
      subst trinf0
      rcases IH mtrinf0 CONT with ⟨mtr, mtrinf', MATCH, REACT, EQ⟩
      refine ⟨mev :: mtr, mtrinf', .cons HEAD MATCH, REACT, ?_⟩
      calc
        mtrinf = Tr.interact mev mtrinf0 := HMTR
        _ = Tr.interact mev (tr_app mtr mtrinf') :=
          congrArg (Tr.interact mev) EQ
        _ = tr_app (mev :: mtr) mtrinf' := rfl

private theorem traceinf_intact_Econsinf_inv (e : event) (T : traceinf)
    (INTACT : traceinf_intact (Econsinf e T)) :
    e ≠ Event_pterm ∧ traceinf_intact T := by
  have HUNFOLD := paco1_unfold _traceinf_intact traceinf_intact_mon
    Bot1 (Econsinf e T) INTACT
  generalize HEQ : Econsinf e T = T0 at HUNFOLD
  cases HUNFOLD with
  | case_cons e' T' NOPTERM CONT =>
      have EQ : e = e' ∧ T = T' := Econsinf_injective HEQ
      rcases EQ with ⟨rfl, rfl⟩
      refine ⟨NOPTERM, ?_⟩
      cases CONT with
      | inl CONT => exact CONT
      | inr BOT => exact BOT.elim

private theorem traceinf_intact_app_inv (t : trace) (T : traceinf)
    (INTACT : traceinf_intact (t *** T)) :
    traceinf_intact T := by
  induction t with
  | nil => exact INTACT
  | cons hd tl IH =>
      exact IH (traceinf_intact_Econsinf_inv hd (tl *** T) INTACT).2

private def observed_behavior_intact : program_behavior → Prop
  | Terminates t _ => trace_intact t
  | Partial_terminates t => trace_intact t
  | Diverges t => trace_intact t
  | Reacts T => traceinf_intact T
  | Goes_wrong t => trace_intact t

private theorem program_observes_intact (L : semantics)
    (gm : ident → Option Int) (beh : program_behavior)
    (OBS : program_observes L (some gm, beh)) :
    observed_behavior_intact beh := by
  cases OBS with
  | program_runs s s' mp beh INIT CAPTURE PIMAP BEHAVES =>
      cases BEHAVES with
      | state_terminates t s' r INTACT STAR FINAL => exact INTACT
      | state_partial_terminates t s' STAR PTERM =>
          exact trace_cut_pterm_intact t
      | state_diverges t s' INTACT STAR SILENT => exact INTACT
      | state_reacts T REACTS => exact forever_intact T L s' REACTS
      | state_goes_wrong t s' INTACT STAR STUCK NOFINAL => exact INTACT
  | program_goes_initially_wrong NOINIT => exact trace_intact_E0

universe u v

private theorem forall₂_app_inv_r {A : Type u} {B : Type v}
    (R : A → B → Prop)
    (l : List A) (k1 k2 : List B)
    (REL : List.Forall₂ R l (k1 ++ k2)) :
    ∃ l1 l2, l = l1 ++ l2 ∧
      List.Forall₂ R l1 k1 ∧ List.Forall₂ R l2 k2 := by
  refine ⟨List.take k1.length l, List.drop k1.length l, ?_, ?_, ?_⟩
  · exact (List.take_append_drop k1.length l).symm
  · exact List.forall₂_take_append l k1 k2 REL
  · exact List.forall₂_drop_append l k1 k2 REL

private theorem src_behaves_like_rel
    (gm : ident → Option Int) (st_src : crisL)
    (beh1 beh2 : program_behavior)
    (SRC : src_behaves_like gm st_src beh1)
    (REL : behav_rel gm beh1 beh2) :
    src_behaves_like gm st_src beh2 := by
  have SELF : Simulation.gm_improves gm gm := by
    intro id z H
    exact H
  cases SRC with
  | case_Terminates tr mtr r st_src MATCH BEHAVES =>
      cases beh2 with
      | Terminates tr2 r2 =>
          change tr_rel (ev_rel gm) tr tr2 ∧ r = r2 at REL
          rcases REL with ⟨TREL, rfl⟩
          exact .case_Terminates tr2 mtr r st_src
            (match_envvents_trans gm gm tr tr2 mtr MATCH TREL SELF) BEHAVES
      | Partial_terminates tr2 =>
          change False at REL
          exact REL.elim
      | Diverges tr2 =>
          change False at REL
          exact REL.elim
      | Reacts T2 =>
          change False at REL
          exact REL.elim
      | Goes_wrong tr2 =>
          change False at REL
          exact REL.elim
  | case_Diverges tr mtr st_src MATCH BEHAVES =>
      cases beh2 with
      | Terminates tr2 r2 =>
          change False at REL
          exact REL.elim
      | Partial_terminates tr2 =>
          change False at REL
          exact REL.elim
      | Diverges tr2 =>
          change tr_rel (ev_rel gm) tr tr2 at REL
          exact .case_Diverges tr2 mtr st_src
            (match_envvents_trans gm gm tr tr2 mtr MATCH REL SELF) BEHAVES
      | Reacts T2 =>
          change False at REL
          exact REL.elim
      | Goes_wrong tr2 =>
          change False at REL
          exact REL.elim
  | case_Reacts T mtrinf st_src MATCHINF BEHAVES =>
      cases beh2 with
      | Terminates tr2 r2 =>
          change False at REL
          exact REL.elim
      | Partial_terminates tr2 =>
          change False at REL
          exact REL.elim
      | Diverges tr2 =>
          change False at REL
          exact REL.elim
      | Reacts T2 =>
          change trinf_rel (ev_rel gm) T T2 at REL
          exact .case_Reacts T2 mtrinf st_src
            (match_envvents_inf_trans gm gm T T2 mtrinf MATCHINF REL SELF)
            BEHAVES
      | Goes_wrong tr2 =>
          change False at REL
          exact REL.elim
  | case_PTerm tr mtr st_src MATCH BEHAVES =>
      cases beh2 with
      | Terminates tr2 r2 =>
          change False at REL
          exact REL.elim
      | Partial_terminates tr2 =>
          change tr_rel (ev_rel gm) tr tr2 at REL
          exact .case_PTerm tr2 mtr st_src
            (match_envvents_trans gm gm tr tr2 mtr MATCH REL SELF) BEHAVES
      | Diverges tr2 =>
          change False at REL
          exact REL.elim
      | Reacts T2 =>
          change False at REL
          exact REL.elim
      | Goes_wrong tr2 =>
          change False at REL
          exact REL.elim
  | case_Goes_wrong tr mtr st_src MATCH BEHAVES =>
      cases beh2 with
      | Terminates tr2 r2 =>
          change False at REL
          exact REL.elim
      | Partial_terminates tr2 =>
          change False at REL
          exact REL.elim
      | Diverges tr2 =>
          change False at REL
          exact REL.elim
      | Reacts T2 =>
          change False at REL
          exact REL.elim
      | Goes_wrong tr2 =>
          change tr_rel (ev_rel gm) tr tr2 at REL
          exact .case_Goes_wrong tr2 mtr st_src
            (match_envvents_trans gm gm tr tr2 mtr MATCH REL SELF) BEHAVES

private theorem src_behaves_like_wrong_prefix
    (gm : ident → Option Int) (st_src : crisL) (L : semantics)
    (t t' : trace) (beh_tgt : program_behavior)
    (SRC : src_behaves_like gm st_src (Goes_wrong t))
    (TREL : tr_rel (ev_rel gm) t t')
    (PREFIX : behavior_prefix t' beh_tgt)
    (OBS : program_observes L (some gm, beh_tgt)) :
    src_behaves_like gm st_src beh_tgt := by
  have SELF : Simulation.gm_improves gm gm := by
    intro id z H
    exact H
  have BINTACT := program_observes_intact L gm beh_tgt OBS
  rcases PREFIX with ⟨beh', EQ⟩
  subst beh_tgt
  cases SRC with
  | case_Goes_wrong tr mtr st_src MATCH BEHAVES =>
      have MATCH' := match_envvents_trans gm gm t t' mtr
        MATCH TREL SELF
      cases beh' with
      | Terminates tl r =>
          have TAILINTACT : trace_intact tl :=
            (trace_intact_app_rev t' tl BINTACT).2
          apply src_behaves_like.case_Terminates
            (t' ** tl) (mtr ++ List.map transl_event tl) r st_src
          · unfold Eapp
            exact List.rel_append MATCH'
              (transl_events_correct tl gm TAILINTACT)
          ·
            have HB := BEHAVES
                (tr_app (List.map transl_event tl)
                  (Tr.done (((Vint r : val)↑) : Any.t.{0})))
            rw [tr_app_assoc] at HB
            exact HB
      | Partial_terminates tl =>
          have TAILINTACT : trace_intact tl :=
            (trace_intact_app_rev t' tl BINTACT).2
          apply src_behaves_like.case_PTerm
            (t' ** tl) (mtr ++ List.map transl_event tl) st_src
          · unfold Eapp
            exact List.rel_append MATCH'
              (transl_events_correct tl gm TAILINTACT)
          ·
            have HB := BEHAVES
                (tr_app (List.map transl_event tl) Tr.abort)
            rw [tr_app_assoc] at HB
            exact HB
      | Diverges tl =>
          have TAILINTACT : trace_intact tl :=
            (trace_intact_app_rev t' tl BINTACT).2
          apply src_behaves_like.case_Diverges
            (t' ** tl) (mtr ++ List.map transl_event tl) st_src
          · unfold Eapp
            exact List.rel_append MATCH'
              (transl_events_correct tl gm TAILINTACT)
          ·
            have HB := BEHAVES
                (tr_app (List.map transl_event tl) Tr.spin)
            rw [tr_app_assoc] at HB
            exact HB
      | Reacts T =>
          have TAILINTACT : traceinf_intact T :=
            traceinf_intact_app_inv t' T BINTACT
          apply src_behaves_like.case_Reacts
            (t' *** T) (tr_app mtr (transl_traceinf T)) st_src
          · exact match_react_app gm mtr (transl_traceinf T) t' T
              MATCH' (transl_traceinf_correct T gm TAILINTACT)
          · exact BEHAVES (transl_traceinf T)
      | Goes_wrong tl =>
          have TAILINTACT : trace_intact tl :=
            (trace_intact_app_rev t' tl BINTACT).2
          apply src_behaves_like.case_Goes_wrong
            (t' ** tl) (mtr ++ List.map transl_event tl) st_src
          · unfold Eapp
            exact List.rel_append MATCH'
              (transl_events_correct tl gm TAILINTACT)
          · intro tr'
            have HB := BEHAVES (tr_app (List.map transl_event tl) tr')
            rw [tr_app_assoc] at HB
            exact HB

private theorem src_behaves_like_partial_prefix
    (gm : ident → Option Int) (st_src : crisL)
    (beh_src : program_behavior) (t t' : trace)
    (SRC : src_behaves_like gm st_src beh_src)
    (TREL : tr_rel (ev_rel gm) t t')
    (PREFIX : behavior_prefix t beh_src) :
    src_behaves_like gm st_src (Partial_terminates t') := by
  have SELF : Simulation.gm_improves gm gm := by
    intro id z H
    exact H
  rcases PREFIX with ⟨beh', EQ⟩
  subst beh_src
  cases beh' with
  | Terminates tl r =>
      cases SRC with
      | case_Terminates tr mtr ret st_src MATCH BEHAVES =>
          unfold Eapp at MATCH
          rcases forall₂_app_inv_r (match_envvent gm) mtr t tl MATCH with
            ⟨mtr0, mtr1, HMTR, MATCH0, MATCH1⟩
          subst mtr
          rw [← tr_app_assoc] at BEHAVES
          apply src_behaves_like.case_PTerm t' mtr0 st_src
          · exact match_envvents_trans gm gm t t' mtr0
              MATCH0 TREL SELF
          · exact itree_abort_anytime st_src mtr0
              (tr_app mtr1
                (Tr.done (((Vint r : val)↑) : Any.t.{0}))) BEHAVES
  | Partial_terminates tl =>
      cases SRC with
      | case_PTerm tr mtr st_src MATCH BEHAVES =>
          unfold Eapp at MATCH
          rcases forall₂_app_inv_r (match_envvent gm) mtr t tl MATCH with
            ⟨mtr0, mtr1, HMTR, MATCH0, MATCH1⟩
          subst mtr
          rw [← tr_app_assoc] at BEHAVES
          apply src_behaves_like.case_PTerm t' mtr0 st_src
          · exact match_envvents_trans gm gm t t' mtr0
              MATCH0 TREL SELF
          · exact itree_abort_anytime st_src mtr0
              (tr_app mtr1 Tr.abort) BEHAVES
  | Diverges tl =>
      cases SRC with
      | case_Diverges tr mtr st_src MATCH BEHAVES =>
          unfold Eapp at MATCH
          rcases forall₂_app_inv_r (match_envvent gm) mtr t tl MATCH with
            ⟨mtr0, mtr1, HMTR, MATCH0, MATCH1⟩
          subst mtr
          rw [← tr_app_assoc] at BEHAVES
          apply src_behaves_like.case_PTerm t' mtr0 st_src
          · exact match_envvents_trans gm gm t t' mtr0
              MATCH0 TREL SELF
          · exact itree_abort_anytime st_src mtr0
              (tr_app mtr1 Tr.spin) BEHAVES
  | Reacts T =>
      cases SRC with
      | case_Reacts T0 mtrinf st_src MATCHINF BEHAVES =>
          rcases match_react_app_inv_r gm mtrinf t T MATCHINF with
            ⟨mtr, mtrinf', MATCH, MATCHINF', HMTR⟩
          rw [HMTR] at BEHAVES
          apply src_behaves_like.case_PTerm t' mtr st_src
          · exact match_envvents_trans gm gm t t' mtr
              MATCH TREL SELF
          · exact itree_abort_anytime st_src mtr mtrinf' BEHAVES
  | Goes_wrong tl =>
      cases SRC with
      | case_Goes_wrong tr mtr st_src MATCH BEHAVES =>
          unfold Eapp at MATCH
          rcases forall₂_app_inv_r (match_envvent gm) mtr t tl MATCH with
            ⟨mtr0, mtr1, HMTR, MATCH0, MATCH1⟩
          subst mtr
          have HB := BEHAVES Tr.spin
          rw [← tr_app_assoc] at HB
          apply src_behaves_like.case_PTerm t' mtr0 st_src
          · exact match_envvents_trans gm gm t t' mtr0
              MATCH0 TREL SELF
          · exact itree_abort_anytime st_src mtr0
              (tr_app mtr1 Tr.spin) HB

@[rocq_alias improves2_program_observe_trans]
theorem improves2_program_observe_trans
    (prog_src : crisL) (L1 L2 : semantics)
    (LAYER1 : improves2_program prog_src L1)
    (LAYER2 : ∀ obs1, program_observes L2 obs1 →
      ∃ obs0, program_observes L1 obs0 ∧
        observation_improves obs0 obs1) :
    improves2_program prog_src L2 := by
  intro ogvmap beh_tgt OBS1
  cases ogvmap with
  | none => exact True.intro
  | some gm =>
      rcases LAYER2 (some gm, beh_tgt) OBS1 with
        ⟨⟨ogm0, beh0⟩, OBS0, IMPROVES⟩
      change behavior_improves gm beh0 beh_tgt ∧
        gm_improves' ogm0 (some gm) at IMPROVES
      rcases IMPROVES with ⟨BIMP, GMIMP⟩
      cases ogm0 with
      | none =>
          change False at GMIMP
          exact GMIMP.elim
      | some gm0 =>
          change Simulation.gm_improves gm0 gm at GMIMP
          have SRC0 : src_behaves_like gm0 prog_src beh0 :=
            LAYER1 (some gm0) beh0 OBS0
          have SRC : src_behaves_like gm prog_src beh0 :=
            src_behaves_like_map_mon gm0 gm prog_src beh0 GMIMP SRC0
          rcases BIMP with DIRECT | REST
          · exact src_behaves_like_rel gm prog_src beh0 beh_tgt SRC DIRECT
          · rcases REST with WRONG | PARTIAL
            · rcases WRONG with ⟨t, t', HBEH, TREL, PREFIX⟩
              subst beh0
              exact src_behaves_like_wrong_prefix gm prog_src L2 t t'
                beh_tgt SRC TREL PREFIX OBS1
            · rcases PARTIAL with ⟨t', t, HBEH, TREL, PREFIX⟩
              subst beh_tgt
              exact src_behaves_like_partial_prefix gm prog_src beh0 t t'
                SRC TREL PREFIX

end IMPROVETRANS

@[rocq_alias null_map]
def null_map : ident → Option Int := fun _ => none

section SIM

@[rocq_alias stepsF]
inductive stepsF
    (self : Bool → crisL → List outinE.{0} → crisL → Prop) :
    Bool → crisL → List outinE.{0} → crisL → Prop where
  | case_nil (itr : crisL) :
      stepsF self true itr [] itr
  | case_tau (tr : List outinE.{0}) (itr0 itr1 : crisL) (b : Bool)
      (NEXT : self true itr0 tr itr1) :
      stepsF self b (Tau itr0) tr itr1
  | case_assume (P : Prop) (tr : List outinE.{0})
      (ktr : P → crisL) (itr1 : crisL) (b : Bool)
      (NEXT : ∀ p : P, self true (ktr p) tr itr1) :
      stepsF self b
        (hp <- strigger (coreE.Take (EventProp.{0} P)) ;;
          ktr hp.down.down)
        tr itr1
  | case_choose (X : Type 1) (tr : List outinE.{0})
      (ktr : X → crisL) (itr1 : crisL) (b : Bool)
      (NEXT : ∃ x, self true (ktr x) tr itr1) :
      stepsF self b
        (x <- strigger (coreE.Choose X) ;; ktr x)
        tr itr1
  | case_io (O : Type 1) (fn : String) (args : O)
      (tr : List outinE.{0}) (ktr : EventUnit.{0} → crisL)
      (itr1 : crisL) (b : Bool)
      (NEXT : self true (ktr PUnit.unit) tr itr1) :
      stepsF self b
        (x <- strigger
          (coreE.IO (O := O) (I := EventUnit.{0}) fn args) ;;
          ktr x)
        (outinE.obs_io fn O EventUnit.{0} args PUnit.unit :: tr) itr1

/- Lean's kernel rejects the nested `Inductive steps := stepsF steps` shape.
`stepsCore` is the direct strictly-positive presentation used to implement the
unchanged public `steps` relation and `stepsF_rec` rule below. -/
inductive stepsCore :
    Bool → crisL → List outinE.{0} → crisL → Prop where
  | case_nil (itr : crisL) :
      stepsCore true itr [] itr
  | case_tau (tr : List outinE.{0}) (itr0 itr1 : crisL) (b : Bool)
      (NEXT : stepsCore true itr0 tr itr1) :
      stepsCore b (Tau itr0) tr itr1
  | case_assume (P : Prop) (tr : List outinE.{0})
      (ktr : P → crisL) (itr1 : crisL) (b : Bool)
      (NEXT : ∀ p : P, stepsCore true (ktr p) tr itr1) :
      stepsCore b
        (hp <- strigger (coreE.Take (EventProp.{0} P)) ;;
          ktr hp.down.down)
        tr itr1
  | case_choose (X : Type 1) (tr : List outinE.{0})
      (ktr : X → crisL) (itr1 : crisL) (b : Bool) (x : X)
      (NEXT : stepsCore true (ktr x) tr itr1) :
      stepsCore b
        (y <- strigger (coreE.Choose X) ;; ktr y)
        tr itr1
  | case_io (O : Type 1) (fn : String) (args : O)
      (tr : List outinE.{0}) (ktr : EventUnit.{0} → crisL)
      (itr1 : crisL) (b : Bool)
      (NEXT : stepsCore true (ktr PUnit.unit) tr itr1) :
      stepsCore b
        (x <- strigger
          (coreE.IO (O := O) (I := EventUnit.{0}) fn args) ;;
          ktr x)
        (outinE.obs_io fn O EventUnit.{0} args PUnit.unit :: tr) itr1

@[rocq_alias steps]
abbrev steps : Bool → crisL → List outinE.{0} → crisL → Prop :=
  stepsCore

namespace steps

@[rocq_alias stepsF_rec]
theorem stepsF_rec (b : Bool) (itr0 : crisL) (tr : List outinE.{0})
    (itr1 : crisL) (STEP : stepsF steps b itr0 tr itr1) :
    steps b itr0 tr itr1 := by
  cases STEP with
  | case_nil itr => exact stepsCore.case_nil itr0
  | case_tau tr itr0 itr1 b NEXT =>
      exact stepsCore.case_tau tr itr0 itr1 b NEXT
  | case_assume P tr ktr itr1 b NEXT =>
      exact stepsCore.case_assume P tr ktr itr1 b NEXT
  | case_choose X tr ktr itr1 b NEXT =>
      rcases NEXT with ⟨x, NEXT⟩
      exact stepsCore.case_choose X tr ktr itr1 b x NEXT
  | case_io O fn args tr ktr itr1 b NEXT =>
      exact stepsCore.case_io O fn args tr ktr itr1 b NEXT

end steps

@[rocq_alias steps_ind']
theorem steps_ind'
    (P : Bool → crisL → List outinE.{0} → crisL → Prop)
    (IND : stepsF
      (fun b st tr st' => P b st tr st' ∧ steps b st tr st') <4= P) :
    steps <4= P := by
  intro b st tr st' STEP
  induction STEP with
  | case_nil itr =>
      exact IND true itr [] itr (stepsF.case_nil itr)
  | case_tau tr itr0 itr1 b NEXT IH =>
      exact IND b (Tau itr0) tr itr1
        (stepsF.case_tau tr itr0 itr1 b ⟨IH, NEXT⟩)
  | case_assume Q tr ktr itr1 b NEXT IH =>
      exact IND b
        (hp <- strigger (coreE.Take (EventProp.{0} Q)) ;;
          ktr hp.down.down)
        tr itr1
        (stepsF.case_assume Q tr ktr itr1 b
          (fun p => ⟨IH p, NEXT p⟩))
  | case_choose X tr ktr itr1 b x NEXT IH =>
      exact IND b
        (y <- strigger (coreE.Choose X) ;; ktr y)
        tr itr1
        (stepsF.case_choose X tr ktr itr1 b ⟨x, ⟨IH, NEXT⟩⟩)
  | case_io O fn args tr ktr itr1 b NEXT IH =>
      exact IND b
        (x <- strigger
          (coreE.IO (O := O) (I := EventUnit.{0}) fn args) ;;
          ktr x)
        (outinE.obs_io fn O EventUnit.{0} args PUnit.unit :: tr) itr1
        (stepsF.case_io O fn args tr ktr itr1 b ⟨IH, NEXT⟩)

@[rocq_alias steps_flag]
theorem steps_flag (b : Bool) (st_src : crisL)
    (evs_src : List outinE.{0}) (st_src' : crisL)
    (STEP : steps b st_src evs_src st_src') :
    steps true st_src evs_src st_src' := by
  cases STEP with
  | case_nil itr => exact stepsCore.case_nil st_src
  | case_tau tr itr0 itr1 b NEXT =>
      exact stepsCore.case_tau evs_src itr0 st_src' true NEXT
  | case_assume P tr ktr itr1 b NEXT =>
      exact stepsCore.case_assume P evs_src ktr st_src' true NEXT
  | case_choose X tr ktr itr1 b x NEXT =>
      exact stepsCore.case_choose X evs_src ktr st_src' true x NEXT
  | case_io O fn args tr ktr itr1 b NEXT =>
      exact stepsCore.case_io O fn args tr ktr st_src' true NEXT

private theorem outin_list_last (evs : List outinE.{0}) (NNIL : evs ≠ []) :
    ∃ (O I : Type 1) (fn : String) (args : O) (o : I)
      (evs' : List outinE.{0}),
      evs = evs' ++ [outinE.obs_io fn O I args o] := by
  cases evs with
  | nil => exact (NNIL rfl).elim
  | cons hd tl =>
      cases tl with
      | nil =>
          cases hd with
          | obs_io fn O I args o =>
              exact ⟨O, I, fn, args, o, [], rfl⟩
      | cons hd' tl' =>
          have TAIL : hd' :: tl' ≠ [] := by
            intro EQ
            cases EQ
          rcases outin_list_last (hd' :: tl') TAIL with
            ⟨O, I, fn, args, o, evs', EQ⟩
          refine ⟨O, I, fn, args, o, hd :: evs', ?_⟩
          rw [EQ]
          rfl

@[rocq_alias steps_destruct]
theorem steps_destruct (b : Bool) (st_src : crisL)
    (evs_src : List outinE.{0}) (st_src' : crisL)
    (NNIL : evs_src ≠ [])
    (STEP : steps b st_src evs_src st_src') :
    ∃ (O I : Type 1) (fn : String) (args : O) (o : I)
      (evs_src' : List outinE.{0}) (st_src_mid : I → crisL)
      (b' b'' : Bool),
      evs_src = evs_src' ++ [outinE.obs_io fn O I args o] ∧
      steps b' st_src evs_src'
        (x <- strigger (coreE.IO (O := O) (I := I) fn args) ;;
          st_src_mid x) ∧
      steps b'' (st_src_mid o) [] st_src' := by
  revert NNIL
  induction STEP with
  | case_nil itr =>
      intro NNIL
      exact (NNIL rfl).elim
  | case_tau tr itr0 itr1 b NEXT IH =>
      intro NNIL
      rcases IH NNIL with
        ⟨O, I, fn, args, o, evs', st_mid, b', b'', EQ, PREFIX, SUFFIX⟩
      refine ⟨O, I, fn, args, o, evs', st_mid, b', b'', EQ, ?_, SUFFIX⟩
      exact stepsCore.case_tau evs' itr0
        (x <- strigger (coreE.IO (O := O) (I := I) fn args) ;;
          st_mid x)
        b' (steps_flag _ _ _ _ PREFIX)
  | case_assume P tr ktr itr1 b NEXT IH =>
      intro NNIL
      by_cases HP : P
      · rcases IH HP NNIL with
          ⟨O, I, fn, args, o, evs', st_mid, b', b'', EQ, PREFIX, SUFFIX⟩
        refine ⟨O, I, fn, args, o, evs', st_mid, b', b'', EQ, ?_, SUFFIX⟩
        apply stepsCore.case_assume P evs' ktr
          (x <- strigger (coreE.IO (O := O) (I := I) fn args) ;;
            st_mid x)
          b'
        intro p
        have PEQ : p = HP := Subsingleton.elim _ _
        subst p
        exact steps_flag _ _ _ _ PREFIX
      · rcases outin_list_last tr NNIL with
          ⟨O, I, fn, args, o, evs', EQ⟩
        let st_mid : I → crisL := fun _ => itr1
        refine ⟨O, I, fn, args, o, evs', st_mid, true, true,
          EQ, ?_, ?_⟩
        · apply stepsCore.case_assume P evs' ktr
            (x <- strigger (coreE.IO (O := O) (I := I) fn args) ;;
              st_mid x)
            true
          intro p
          exact (HP p).elim
        · exact stepsCore.case_nil itr1
  | case_choose X tr ktr itr1 b x NEXT IH =>
      intro NNIL
      rcases IH NNIL with
        ⟨O, I, fn, args, o, evs', st_mid, b', b'', EQ, PREFIX, SUFFIX⟩
      refine ⟨O, I, fn, args, o, evs', st_mid, b', b'', EQ, ?_, SUFFIX⟩
      exact stepsCore.case_choose X evs' ktr
        (y <- strigger (coreE.IO (O := O) (I := I) fn args) ;;
          st_mid y)
        b' x (steps_flag _ _ _ _ PREFIX)
  | case_io O fn args tr ktr itr1 b NEXT IH =>
      intro NNIL
      cases tr with
      | nil =>
          refine ⟨O, EventUnit.{0}, fn, args, PUnit.unit, [], ktr,
            true, true, rfl, ?_, NEXT⟩
          exact stepsCore.case_nil
            (x <- strigger
              (coreE.IO (O := O) (I := EventUnit.{0}) fn args) ;;
              ktr x)
      | cons hd tl =>
          have TAIL : hd :: tl ≠ [] := by
            intro EQ
            cases EQ
          rcases IH TAIL with
            ⟨O', I', fn', args', o', evs', st_mid,
              b', b'', EQ, PREFIX, SUFFIX⟩
          refine ⟨O', I', fn', args', o',
            outinE.obs_io fn O EventUnit.{0} args PUnit.unit :: evs',
            st_mid, b', b'', ?_, ?_, SUFFIX⟩
          · rw [EQ]
            rfl
          · exact stepsCore.case_io O fn args evs' ktr
              (x <- strigger
                (coreE.IO (O := O') (I := I') fn' args') ;;
                st_mid x)
              b' (steps_flag _ _ _ _ PREFIX)

private theorem steps_app_inv_general (b : Bool) (st_src : crisL)
    (evs : List outinE.{0}) (st_src' : crisL)
    (STEP : steps b st_src evs st_src') :
    ∀ evs_src evs_src', evs = evs_src ++ evs_src' →
      ∃ st_src_mid b' b'',
        steps b' st_src evs_src st_src_mid ∧
        steps b'' st_src_mid evs_src' st_src' := by
  induction STEP with
  | case_nil itr =>
      intro evs_src evs_src' EQ
      have PARTS : evs_src = [] ∧ evs_src' = [] :=
        List.append_eq_nil_iff.mp EQ.symm
      rcases PARTS with ⟨rfl, rfl⟩
      exact ⟨itr, true, true, stepsCore.case_nil itr,
        stepsCore.case_nil itr⟩
  | case_tau tr itr0 itr1 b NEXT IH =>
      intro evs_src evs_src' EQ
      rcases IH evs_src evs_src' EQ with
        ⟨st_mid, b', b'', PREFIX, SUFFIX⟩
      refine ⟨st_mid, b', b'', ?_, SUFFIX⟩
      exact stepsCore.case_tau evs_src itr0 st_mid b'
        (steps_flag _ _ _ _ PREFIX)
  | case_assume P tr ktr itr1 b NEXT IH =>
      intro evs_src evs_src' EQ
      by_cases HP : P
      · rcases IH HP evs_src evs_src' EQ with
          ⟨st_mid, b', b'', PREFIX, SUFFIX⟩
        refine ⟨st_mid, b', b'', ?_, SUFFIX⟩
        apply stepsCore.case_assume P evs_src ktr st_mid b'
        intro p
        have PEQ : p = HP := Subsingleton.elim _ _
        subst p
        exact steps_flag _ _ _ _ PREFIX
      · let assumeTree : crisL :=
          (hp <- strigger (coreE.Take (EventProp.{0} P)) ;;
            ktr hp.down.down)
        refine ⟨assumeTree, true, true, ?_, ?_⟩
        · apply stepsCore.case_assume P evs_src ktr assumeTree true
          intro p
          exact (HP p).elim
        · apply stepsCore.case_assume P evs_src' ktr itr1 true
          intro p
          exact (HP p).elim
  | case_choose X tr ktr itr1 b x NEXT IH =>
      intro evs_src evs_src' EQ
      rcases IH evs_src evs_src' EQ with
        ⟨st_mid, b', b'', PREFIX, SUFFIX⟩
      refine ⟨st_mid, b', b'', ?_, SUFFIX⟩
      exact stepsCore.case_choose X evs_src ktr st_mid b' x
        (steps_flag _ _ _ _ PREFIX)
  | case_io O fn args tr ktr itr1 b NEXT IH =>
      intro evs_src evs_src' EQ
      cases evs_src with
      | nil =>
          change outinE.obs_io fn O EventUnit.{0} args PUnit.unit :: tr =
            evs_src' at EQ
          subst evs_src'
          refine ⟨
            (x <- strigger
              (coreE.IO (O := O) (I := EventUnit.{0}) fn args) ;;
              ktr x),
            true, b, ?_, ?_⟩
          · exact stepsCore.case_nil _
          · exact stepsCore.case_io O fn args tr ktr itr1 b NEXT
      | cons ev evs_src =>
          change outinE.obs_io fn O EventUnit.{0} args PUnit.unit :: tr =
            ev :: (evs_src ++ evs_src') at EQ
          have HEAD : outinE.obs_io fn O EventUnit.{0} args PUnit.unit = ev :=
            List.cons.inj EQ |>.1
          have TAIL : tr = evs_src ++ evs_src' := List.cons.inj EQ |>.2
          subst ev
          rcases IH evs_src evs_src' TAIL with
            ⟨st_mid, b', b'', PREFIX, SUFFIX⟩
          refine ⟨st_mid, b', b'', ?_, SUFFIX⟩
          exact stepsCore.case_io O fn args evs_src ktr st_mid b'
            (steps_flag _ _ _ _ PREFIX)

@[rocq_alias steps_app_inv]
theorem steps_app_inv (b : Bool) (st_src : crisL)
    (evs_src evs_src' : List outinE.{0}) (st_src' : crisL)
    (STEP : steps b st_src (evs_src ++ evs_src') st_src') :
    ∃ st_src_mid b' b'',
      steps b' st_src evs_src st_src_mid ∧
      steps b'' st_src_mid evs_src' st_src' := by
  exact steps_app_inv_general b st_src (evs_src ++ evs_src') st_src'
    STEP evs_src evs_src' rfl

@[rocq_alias steps_beh_itree_app]
theorem steps_beh_itree_app
    (r : Beh.L.{0} → Tr.t.{0} → Prop) (b : Bool)
    (st_src : crisL) (evs_src : List outinE.{0})
    (st_src' : crisL) (evs_src' : Tr.t.{0})
    (SRCSTEP : steps b st_src evs_src st_src')
    (BEH : paco2 Beh._of_itree r st_src' evs_src') :
    paco2 Beh._of_itree r st_src (tr_app evs_src evs_src') := by
  induction SRCSTEP generalizing evs_src' with
  | case_nil itr => exact BEH
  | case_tau tr itr0 itr1 b NEXT IH =>
      have TAIL := IH evs_src' BEH
      apply paco2_fold
      apply Beh._of_itree.sb_tau
      exact paco2_unfold Beh._of_itree Beh.of_itree_mon r _ _ TAIL
  | case_assume P tr ktr itr1 b NEXT IH =>
      apply paco2_fold
      apply Beh._of_itree.sb_take (EventProp.{0} P)
        (fun hp => ktr hp.down.down)
      intro hp
      have TAIL := IH hp.down.down evs_src' BEH
      exact paco2_unfold Beh._of_itree Beh.of_itree_mon r _ _ TAIL
  | case_choose X tr ktr itr1 b x NEXT IH =>
      have TAIL := IH evs_src' BEH
      apply paco2_fold
      apply Beh._of_itree.sb_choose X ktr _ x
      exact paco2_unfold Beh._of_itree Beh.of_itree_mon r _ _ TAIL
  | case_io O fn args tr ktr itr1 b NEXT IH =>
      apply paco2_fold
      apply Beh._of_itree.sb_interact O EventUnit.{0} fn args
        PUnit.unit (tr_app tr evs_src') ktr
      left
      exact IH evs_src' BEH

variable (L : semantics)

@[rocq_alias sim_def]
inductive sim_def
    (self coself : Bool → Bool → crisL → L.state → Prop) :
    Bool → Bool → crisL → L.state → Prop where
  | sim_fin (f_src f_tgt : Bool) (st_tgt : L.state) (retv : int)
      (FIN : L.final_state st_tgt retv) :
      sim_def self coself f_src f_tgt
        (Ret (((Vint retv : val)↑) : Any.t.{0})) st_tgt
  | sim_vis (f_src f_tgt : Bool) (st_tgt : L.state) (st_src : crisL)
      (NOSTUCK : ∃ tr_tgt st_tgt', Step L st_tgt tr_tgt st_tgt')
      (NEXT : ∀ tr_tgt st_tgt', Step L st_tgt tr_tgt st_tgt' →
        (∃ evs_src st_src',
          steps false st_src evs_src st_src' ∧
          List.Forall₂ (match_envvent null_map) evs_src tr_tgt ∧
          coself true true st_src' st_tgt') ∨
        (∃ evs_src st_src',
          ¬ trace_intact tr_tgt ∧
          steps true st_src evs_src st_src' ∧
          ∃ tl, List.Forall₂ (match_envvent null_map) evs_src
            ((trace_cut_pterm tr_tgt) ** tl))) :
      sim_def self coself f_src f_tgt st_src st_tgt
  | sim_noevent_tgt (f_src f_tgt : Bool) (st_src : crisL)
      (st_tgt : L.state)
      (NOEVENT : ∀ tr st_tgt', Step L st_tgt tr st_tgt' → tr = E0)
      (NOSTUCK : ∃ tr_tgt st_tgt', Step L st_tgt tr_tgt st_tgt')
      (NEXT : ∀ st_tgt', Step L st_tgt E0 st_tgt' →
        self f_src true st_src st_tgt') :
      sim_def self coself f_src f_tgt st_src st_tgt
  | sim_tau_src (f_src f_tgt : Bool) (st_src : crisL) (st_tgt : L.state)
      (NEXT : self true f_tgt st_src st_tgt) :
      sim_def self coself f_src f_tgt (Tau st_src) st_tgt
  | sim_choose_src (X : Type 1) (f_src f_tgt : Bool)
      (st_src : X → crisL) (st_tgt : L.state)
      (NEXT : ∃ x : X, self true f_tgt (st_src x) st_tgt) :
      sim_def self coself f_src f_tgt
        (x <- strigger (coreE.Choose X) ;; st_src x) st_tgt
  | sim_take_src (X : Type 1) (f_src f_tgt : Bool)
      (st_src : X → crisL) (st_tgt : L.state)
      (NEXT : ∀ x : X, self true f_tgt (st_src x) st_tgt) :
      sim_def self coself f_src f_tgt
        (x <- strigger (coreE.Take X) ;; st_src x) st_tgt
  | sim_progress (st_src : crisL) (st_tgt : L.state)
      (NEXT : coself false false st_src st_tgt) :
      sim_def self coself true true st_src st_tgt

/- Direct strictly-positive presentation of Coq's
`Inductive _sim coself := _sim_intro : sim_def (_sim coself) coself ...`. -/
inductive simCore
    (coself : Bool → Bool → crisL → L.state → Prop) :
    Bool → Bool → crisL → L.state → Prop where
  | sim_fin (f_src f_tgt : Bool) (st_tgt : L.state) (retv : int)
      (FIN : L.final_state st_tgt retv) :
      simCore coself f_src f_tgt
        (Ret (((Vint retv : val)↑) : Any.t.{0})) st_tgt
  | sim_vis (f_src f_tgt : Bool) (st_tgt : L.state) (st_src : crisL)
      (NOSTUCK : ∃ tr_tgt st_tgt', Step L st_tgt tr_tgt st_tgt')
      (NEXT : ∀ tr_tgt st_tgt', Step L st_tgt tr_tgt st_tgt' →
        (∃ evs_src st_src',
          steps false st_src evs_src st_src' ∧
          List.Forall₂ (match_envvent null_map) evs_src tr_tgt ∧
          coself true true st_src' st_tgt') ∨
        (∃ evs_src st_src',
          ¬ trace_intact tr_tgt ∧
          steps true st_src evs_src st_src' ∧
          ∃ tl, List.Forall₂ (match_envvent null_map) evs_src
            ((trace_cut_pterm tr_tgt) ** tl))) :
      simCore coself f_src f_tgt st_src st_tgt
  | sim_noevent_tgt (f_src f_tgt : Bool) (st_src : crisL)
      (st_tgt : L.state)
      (NOEVENT : ∀ tr st_tgt', Step L st_tgt tr st_tgt' → tr = E0)
      (NOSTUCK : ∃ tr_tgt st_tgt', Step L st_tgt tr_tgt st_tgt')
      (NEXT : ∀ st_tgt', Step L st_tgt E0 st_tgt' →
        simCore coself f_src true st_src st_tgt') :
      simCore coself f_src f_tgt st_src st_tgt
  | sim_tau_src (f_src f_tgt : Bool) (st_src : crisL) (st_tgt : L.state)
      (NEXT : simCore coself true f_tgt st_src st_tgt) :
      simCore coself f_src f_tgt (Tau st_src) st_tgt
  | sim_choose_src (X : Type 1) (f_src f_tgt : Bool)
      (st_src : X → crisL) (st_tgt : L.state) (x : X)
      (NEXT : simCore coself true f_tgt (st_src x) st_tgt) :
      simCore coself f_src f_tgt
        (y <- strigger (coreE.Choose X) ;; st_src y) st_tgt
  | sim_take_src (X : Type 1) (f_src f_tgt : Bool)
      (st_src : X → crisL) (st_tgt : L.state)
      (NEXT : ∀ x : X, simCore coself true f_tgt (st_src x) st_tgt) :
      simCore coself f_src f_tgt
        (x <- strigger (coreE.Take X) ;; st_src x) st_tgt
  | sim_progress (st_src : crisL) (st_tgt : L.state)
      (NEXT : coself false false st_src st_tgt) :
      simCore coself true true st_src st_tgt

@[rocq_alias _sim]
abbrev _sim
    (coself : Bool → Bool → crisL → L.state → Prop) :
    Bool → Bool → crisL → L.state → Prop :=
  simCore L coself

namespace _sim

@[rocq_alias _sim_intro]
theorem _sim_intro
    (coself : Bool → Bool → crisL → L.state → Prop)
    (f_src f_tgt : Bool) (st_src : crisL) (st_tgt : L.state)
    (STEP : sim_def L (_sim L coself) coself f_src f_tgt st_src st_tgt) :
    _sim L coself f_src f_tgt st_src st_tgt := by
  cases STEP with
  | sim_fin f_src f_tgt st_tgt retv FIN =>
      exact simCore.sim_fin f_src f_tgt st_tgt retv FIN
  | sim_vis f_src f_tgt st_tgt st_src NOSTUCK NEXT =>
      exact simCore.sim_vis f_src f_tgt st_tgt st_src NOSTUCK NEXT
  | sim_noevent_tgt f_src f_tgt st_src st_tgt NOEVENT NOSTUCK NEXT =>
      exact simCore.sim_noevent_tgt f_src f_tgt st_src st_tgt
        NOEVENT NOSTUCK NEXT
  | sim_tau_src f_src f_tgt st_src st_tgt NEXT =>
      exact simCore.sim_tau_src f_src f_tgt st_src st_tgt NEXT
  | sim_choose_src X f_src f_tgt st_src st_tgt NEXT =>
      rcases NEXT with ⟨x, NEXT⟩
      exact simCore.sim_choose_src X f_src f_tgt st_src st_tgt x NEXT
  | sim_take_src X f_src f_tgt st_src st_tgt NEXT =>
      exact simCore.sim_take_src X f_src f_tgt st_src st_tgt NEXT
  | sim_progress st_src st_tgt NEXT =>
      exact simCore.sim_progress st_src st_tgt NEXT

end _sim

@[rocq_alias sim]
def sim : Bool → Bool → crisL → L.state → Prop :=
  paco4 (_sim L) Bot4

@[rocq_alias sim_def_mon]
theorem sim_def_mon
    (self coself self' coself' :
      Bool → Bool → crisL → L.state → Prop)
    (MON1 : self <4= self') (MON2 : coself <4= coself') :
    sim_def L self coself <4= sim_def L self' coself' := by
  intro f_src f_tgt st_src st_tgt STEP
  cases STEP with
  | sim_fin f_src f_tgt st_tgt retv FIN =>
      exact .sim_fin f_src f_tgt st_tgt retv FIN
  | sim_vis f_src f_tgt st_tgt st_src NOSTUCK NEXT =>
      apply sim_def.sim_vis f_src f_tgt st_tgt st_src NOSTUCK
      intro tr_tgt st_tgt' TGTSTEP
      rcases NEXT tr_tgt st_tgt' TGTSTEP with GOOD | PTERM
      · rcases GOOD with ⟨evs_src, st_src', SRCSTEP, MATCH, SIM⟩
        left
        exact ⟨evs_src, st_src', SRCSTEP, MATCH,
          MON2 true true st_src' st_tgt' SIM⟩
      · exact Or.inr PTERM
  | sim_noevent_tgt f_src f_tgt st_src st_tgt NOEVENT NOSTUCK NEXT =>
      apply sim_def.sim_noevent_tgt f_src f_tgt st_src st_tgt
        NOEVENT NOSTUCK
      intro st_tgt' STEP
      exact MON1 f_src true st_src st_tgt' (NEXT st_tgt' STEP)
  | sim_tau_src f_src f_tgt st_src st_tgt NEXT =>
      exact .sim_tau_src f_src f_tgt st_src st_tgt
        (MON1 true f_tgt st_src st_tgt NEXT)
  | sim_choose_src X f_src f_tgt st_src st_tgt NEXT =>
      rcases NEXT with ⟨x, NEXT⟩
      exact .sim_choose_src X f_src f_tgt st_src st_tgt
        ⟨x, MON1 true f_tgt (st_src x) st_tgt NEXT⟩
  | sim_take_src X f_src f_tgt st_src st_tgt NEXT =>
      exact .sim_take_src X f_src f_tgt st_src st_tgt
        (fun x => MON1 true f_tgt (st_src x) st_tgt (NEXT x))
  | sim_progress st_src st_tgt NEXT =>
      exact .sim_progress st_src st_tgt
        (MON2 false false st_src st_tgt NEXT)

@[rocq_alias _sim_tarski]
theorem _sim_tarski
    (coself P : Bool → Bool → crisL → L.state → Prop)
    (IND : sim_def L
      (fun f_src f_tgt st_src st_tgt =>
        P f_src f_tgt st_src st_tgt ∧
          _sim L coself f_src f_tgt st_src st_tgt)
      coself <4= P) :
    _sim L coself <4= P := by
  intro f_src f_tgt st_src st_tgt STEP
  induction STEP with
  | sim_fin f_src f_tgt st_tgt retv FIN =>
      exact IND f_src f_tgt
        (Ret (((Vint retv : val)↑) : Any.t.{0})) st_tgt
        (.sim_fin f_src f_tgt st_tgt retv FIN)
  | sim_vis f_src f_tgt st_tgt st_src NOSTUCK NEXT =>
      exact IND f_src f_tgt st_src st_tgt
        (.sim_vis f_src f_tgt st_tgt st_src NOSTUCK NEXT)
  | sim_noevent_tgt f_src f_tgt st_src st_tgt NOEVENT NOSTUCK NEXT IH =>
      apply IND f_src f_tgt st_src st_tgt
      apply sim_def.sim_noevent_tgt f_src f_tgt st_src st_tgt
        NOEVENT NOSTUCK
      intro st_tgt' TGTSTEP
      exact ⟨IH st_tgt' TGTSTEP, NEXT st_tgt' TGTSTEP⟩
  | sim_tau_src f_src f_tgt st_src st_tgt NEXT IH =>
      exact IND f_src f_tgt (Tau st_src) st_tgt
        (.sim_tau_src f_src f_tgt st_src st_tgt ⟨IH, NEXT⟩)
  | sim_choose_src X f_src f_tgt st_src st_tgt x NEXT IH =>
      exact IND f_src f_tgt
        (y <- strigger (coreE.Choose X) ;; st_src y) st_tgt
        (.sim_choose_src X f_src f_tgt st_src st_tgt
          ⟨x, ⟨IH, NEXT⟩⟩)
  | sim_take_src X f_src f_tgt st_src st_tgt NEXT IH =>
      exact IND f_src f_tgt
        (x <- strigger (coreE.Take X) ;; st_src x) st_tgt
        (.sim_take_src X f_src f_tgt st_src st_tgt
          (fun x => ⟨IH x, NEXT x⟩))
  | sim_progress st_src st_tgt NEXT =>
      exact IND true true st_src st_tgt
        (.sim_progress st_src st_tgt NEXT)

@[rocq_alias sim_mon]
theorem sim_mon : monotone4 (_sim L) := by
  intro f_src f_tgt st_src st_tgt coself coself' STEP LE
  induction STEP with
  | sim_fin f_src f_tgt st_tgt retv FIN =>
      exact .sim_fin f_src f_tgt st_tgt retv FIN
  | sim_vis f_src f_tgt st_tgt st_src NOSTUCK NEXT =>
      apply simCore.sim_vis f_src f_tgt st_tgt st_src NOSTUCK
      intro tr_tgt st_tgt' TGTSTEP
      rcases NEXT tr_tgt st_tgt' TGTSTEP with GOOD | PTERM
      · rcases GOOD with ⟨evs_src, st_src', SRCSTEP, MATCH, SIM⟩
        left
        exact ⟨evs_src, st_src', SRCSTEP, MATCH,
          LE true true st_src' st_tgt' SIM⟩
      · exact Or.inr PTERM
  | sim_noevent_tgt f_src f_tgt st_src st_tgt NOEVENT NOSTUCK NEXT IH =>
      exact .sim_noevent_tgt f_src f_tgt st_src st_tgt
        NOEVENT NOSTUCK IH
  | sim_tau_src f_src f_tgt st_src st_tgt NEXT IH =>
      exact .sim_tau_src f_src f_tgt st_src st_tgt IH
  | sim_choose_src X f_src f_tgt st_src st_tgt x NEXT IH =>
      exact .sim_choose_src X f_src f_tgt st_src st_tgt x IH
  | sim_take_src X f_src f_tgt st_src st_tgt NEXT IH =>
      exact .sim_take_src X f_src f_tgt st_src st_tgt IH
  | sim_progress st_src st_tgt NEXT =>
      exact .sim_progress st_src st_tgt
        (LE false false st_src st_tgt NEXT)

@[rocq_alias sim_slient_steps]
theorem sim_slient_steps (b : Bool) (st_src st_src' : crisL)
    (st_tgt : L.state)
    (STEP : steps b st_src [] st_src')
    (SIM : sim L true true st_src' st_tgt) :
    sim L true true st_src st_tgt := by
  let P : Bool → crisL → List outinE.{0} → crisL → Prop :=
    fun _ st tr st' => tr = [] → ∀ st_tgt,
      sim L true true st' st_tgt → sim L true true st st_tgt
  have HP : steps <4= P := by
    apply steps_ind' P
    intro b st tr st' STEP0
    cases STEP0 with
    | case_nil itr =>
        intro EQ st_tgt SIM
        exact SIM
    | case_tau tr itr0 itr1 b NEXT =>
        intro EQ st_tgt SIM
        have TAIL := NEXT.1 EQ st_tgt SIM
        apply paco4_fold
        apply _sim._sim_intro
        apply sim_def.sim_tau_src
        exact paco4_unfold (_sim L) (sim_mon L) Bot4
          true true itr0 st_tgt TAIL
    | case_assume Q tr ktr itr1 b NEXT =>
        intro EQ st_tgt SIM
        apply paco4_fold
        apply _sim._sim_intro
        apply sim_def.sim_take_src (EventProp.{0} Q)
          true true (fun hp => ktr hp.down.down) st_tgt
        intro hp
        have TAIL := (NEXT hp.down.down).1 EQ st_tgt SIM
        exact paco4_unfold (_sim L) (sim_mon L) Bot4
          true true (ktr hp.down.down) st_tgt TAIL
    | case_choose X tr ktr itr1 b NEXT =>
        intro EQ st_tgt SIM
        rcases NEXT with ⟨x, NEXT⟩
        have TAIL := NEXT.1 EQ st_tgt SIM
        apply paco4_fold
        apply _sim._sim_intro
        apply sim_def.sim_choose_src X true true ktr st_tgt
        exact ⟨x, paco4_unfold (_sim L) (sim_mon L) Bot4
          true true (ktr x) st_tgt TAIL⟩
    | case_io O fn args tr ktr itr1 b NEXT =>
        intro EQ
        cases EQ
  exact HP b st_src [] st_src' STEP rfl st_tgt SIM

@[rocq_alias sim_tarski]
theorem sim_tarski
    (P : Bool → Bool → crisL → L.state → Prop)
    (IND : sim_def L
      (fun f_src f_tgt st_src st_tgt =>
        P f_src f_tgt st_src st_tgt ∧
          sim L f_src f_tgt st_src st_tgt)
      (sim L) <4= P) :
    sim L <4= P := by
  intro f_src f_tgt st_src st_tgt SIM
  have UNFOLD := paco4_unfold (_sim L) (sim_mon L) Bot4
    f_src f_tgt st_src st_tgt SIM
  apply _sim_tarski L (upaco4 (_sim L) Bot4) P
  · intro f_src f_tgt st_src st_tgt STEP
    apply IND f_src f_tgt st_src st_tgt
    apply sim_def_mon L
      (fun f_src f_tgt st_src st_tgt =>
        P f_src f_tgt st_src st_tgt ∧
          _sim L (upaco4 (_sim L) Bot4) f_src f_tgt st_src st_tgt)
      (upaco4 (_sim L) Bot4)
      (fun f_src f_tgt st_src st_tgt =>
        P f_src f_tgt st_src st_tgt ∧
          sim L f_src f_tgt st_src st_tgt)
      (sim L)
    · intro f_src f_tgt st_src st_tgt REL
      exact ⟨REL.1, paco4_fold (_sim L) Bot4
        f_src f_tgt st_src st_tgt REL.2⟩
    · intro f_src f_tgt st_src st_tgt REL
      cases REL with
      | inl REL => exact REL
      | inr BOT => exact BOT.elim
    · exact STEP
  · exact UNFOLD

@[rocq_alias sim_indC]
def sim_indC
    (simrel : Bool → Bool → crisL → L.state → Prop) :
    Bool → Bool → crisL → L.state → Prop :=
  sim_def L Bot4 simrel

@[rocq_alias sim_indC_mon]
theorem sim_indC_mon : monotone4 (sim_indC L) := by
  intro f_src f_tgt st_src st_tgt r1 r2 STEP LE
  apply sim_def_mon L Bot4 r1 Bot4 r2
  · intro f_src f_tgt st_src st_tgt BOT
    exact BOT.elim
  · exact LE
  · exact STEP

@[rocq_alias sim_indC_spec]
theorem sim_indC_spec :
    sim_indC L <5= gupaco4 (_sim L) (cpn4 (_sim L)) := by
  have WRES : wrespectful4 (_sim L) (sim_indC L) := by
    constructor
    · exact sim_indC_mon L
    · intro l r LE STEP f_src f_tgt st_src st_tgt IND
      cases IND with
      | sim_fin f_src f_tgt st_tgt retv FIN =>
          apply _sim._sim_intro
          exact .sim_fin f_src f_tgt st_tgt retv FIN
      | sim_vis f_src f_tgt st_tgt st_src NOSTUCK NEXT =>
          apply _sim._sim_intro
          apply sim_def.sim_vis f_src f_tgt st_tgt st_src NOSTUCK
          intro tr_tgt st_tgt' TGTSTEP
          rcases NEXT tr_tgt st_tgt' TGTSTEP with GOOD | PTERM
          · rcases GOOD with ⟨evs_src, st_src', SRCSTEP, MATCH, SIM⟩
            left
            exact ⟨evs_src, st_src', SRCSTEP, MATCH,
              rclo4.base (LE true true st_src' st_tgt' SIM)⟩
          · exact Or.inr PTERM
      | sim_noevent_tgt f_src f_tgt st_src st_tgt NOEVENT NOSTUCK NEXT =>
          rcases NOSTUCK with ⟨tr_tgt, st_tgt', TGTSTEP⟩
          have EQ := NOEVENT tr_tgt st_tgt' TGTSTEP
          subst tr_tgt
          exact (NEXT st_tgt' TGTSTEP).elim
      | sim_tau_src f_src f_tgt st_src st_tgt NEXT =>
          exact NEXT.elim
      | sim_choose_src X f_src f_tgt st_src st_tgt NEXT =>
          rcases NEXT with ⟨x, NEXT⟩
          exact NEXT.elim
      | sim_take_src X f_src f_tgt st_src st_tgt NEXT =>
          apply _sim._sim_intro
          apply sim_def.sim_take_src X f_src f_tgt st_src st_tgt
          intro x
          exact (NEXT x).elim
      | sim_progress st_src st_tgt NEXT =>
          apply _sim._sim_intro
          exact .sim_progress st_src st_tgt
            (rclo4.base (LE false false st_src st_tgt NEXT))
  intro r f_src f_tgt st_src st_tgt STEP
  exact wrespect4_uclo (_sim L) (sim_indC L) (sim_mon L) WRES
    r f_src f_tgt st_src st_tgt STEP

@[rocq_alias STS2SmallStep.flagC]
inductive flagC
    (r : Bool → Bool → crisL → L.state → Prop) :
    Bool → Bool → crisL → L.state → Prop where
  | flagC_intro (st_src : crisL) (st_tgt : L.state)
      (f_src1 f_tgt1 f_src0 f_tgt0 : Bool)
      (SRC : f_src0 = true → f_src1 = true)
      (TGT : f_tgt0 = true → f_tgt1 = true)
      (SIM : r f_src0 f_tgt0 st_src st_tgt) :
      flagC r f_src1 f_tgt1 st_src st_tgt

@[rocq_alias sim_flagC_mon]
theorem sim_flagC_mon : monotone4 (flagC L) := by
  intro f_src f_tgt st_src st_tgt r1 r2 FLAG LE
  cases FLAG with
  | flagC_intro st_src st_tgt f_src1 f_tgt1 f_src0 f_tgt0 SRC TGT SIM =>
      exact .flagC_intro st_src st_tgt f_src f_tgt f_src0 f_tgt0
        SRC TGT (LE f_src0 f_tgt0 st_src st_tgt SIM)

@[rocq_alias STS2SmallStep.flagC_wrespectful]
theorem flagC_wrespectful : wrespectful4 (_sim L) (flagC L) := by
  constructor
  · exact sim_flagC_mon L
  · intro l r LE GF f_src1 f_tgt1 st_src st_tgt FLAG
    cases FLAG with
    | flagC_intro st_src st_tgt f_src1 f_tgt1 f_src0 f_tgt0 SRC TGT SIM =>
        have BASE : _sim L r f_src0 f_tgt0 st_src st_tgt :=
          GF f_src0 f_tgt0 st_src st_tgt SIM
        let P : Bool → Bool → crisL → L.state → Prop :=
          fun f_src0 f_tgt0 st_src st_tgt =>
            ∀ f_src1 f_tgt1,
              (f_src0 = true → f_src1 = true) →
              (f_tgt0 = true → f_tgt1 = true) →
              _sim L (rclo4 (flagC L) r) f_src1 f_tgt1 st_src st_tgt
        have HP : _sim L r <4= P := by
          apply _sim_tarski L r P
          intro f_src0 f_tgt0 st_src st_tgt STEP f_src1 f_tgt1 SRC TGT
          cases STEP with
          | sim_fin f_src f_tgt st_tgt retv FIN =>
              apply _sim._sim_intro
              exact .sim_fin f_src1 f_tgt1 st_tgt retv FIN
          | sim_vis f_src f_tgt st_tgt st_src NOSTUCK NEXT =>
              apply _sim._sim_intro
              apply sim_def.sim_vis f_src1 f_tgt1 st_tgt st_src NOSTUCK
              intro tr_tgt st_tgt' TGTSTEP
              rcases NEXT tr_tgt st_tgt' TGTSTEP with GOOD | PTERM
              · rcases GOOD with ⟨evs_src, st_src', SRCSTEP, MATCH, SIM⟩
                left
                exact ⟨evs_src, st_src', SRCSTEP, MATCH,
                  rclo4.base SIM⟩
              · exact Or.inr PTERM
          | sim_noevent_tgt f_src f_tgt st_src st_tgt NOEVENT NOSTUCK NEXT =>
              apply _sim._sim_intro
              apply sim_def.sim_noevent_tgt f_src1 f_tgt1 st_src st_tgt
                NOEVENT NOSTUCK
              intro st_tgt' TGTSTEP
              exact (NEXT st_tgt' TGTSTEP).1 f_src1 true SRC
                (fun _ => rfl)
          | sim_tau_src f_src f_tgt st_src st_tgt NEXT =>
              apply _sim._sim_intro
              apply sim_def.sim_tau_src f_src1 f_tgt1 st_src st_tgt
              exact NEXT.1 true f_tgt1 (fun _ => rfl) TGT
          | sim_choose_src X f_src f_tgt st_src st_tgt NEXT =>
              rcases NEXT with ⟨x, NEXT⟩
              apply _sim._sim_intro
              apply sim_def.sim_choose_src X f_src1 f_tgt1 st_src st_tgt
              exact ⟨x, NEXT.1 true f_tgt1 (fun _ => rfl) TGT⟩
          | sim_take_src X f_src f_tgt st_src st_tgt NEXT =>
              apply _sim._sim_intro
              apply sim_def.sim_take_src X f_src1 f_tgt1 st_src st_tgt
              intro x
              exact (NEXT x).1 true f_tgt1 (fun _ => rfl) TGT
          | sim_progress st_src st_tgt NEXT =>
              have HSRC : f_src1 = true := SRC rfl
              have HTGT : f_tgt1 = true := TGT rfl
              subst f_src1
              subst f_tgt1
              apply _sim._sim_intro
              exact .sim_progress st_src st_tgt (rclo4.base NEXT)
        exact HP f_src0 f_tgt0 st_src st_tgt BASE
          f_src1 f_tgt1 SRC TGT

@[rocq_alias STS2SmallStep.flagC_spec]
theorem flagC_spec :
    flagC L <5= gupaco4 (_sim L) (cpn4 (_sim L)) := by
  intro r f_src f_tgt st_src st_tgt FLAG
  exact wrespect4_uclo (_sim L) (flagC L) (sim_mon L)
    (flagC_wrespectful L) r f_src f_tgt st_src st_tgt FLAG

@[rocq_alias sim_bot_flag]
theorem sim_bot_flag (b0 b1 : Bool) (st_src : crisL) (st_tgt : L.state)
    (f_src f_tgt : Bool)
    (SIM : sim L b0 b1 st_src st_tgt) :
    sim L f_src f_tgt st_src st_tgt := by
  let P : Bool → Bool → crisL → L.state → Prop :=
    fun _ _ st_src st_tgt => ∀ f_src f_tgt,
      gpaco4 (_sim L) (cpn4 (_sim L)) Bot4 Bot4
        f_src f_tgt st_src st_tgt
  have GPACO_UNFOLD :
      gpaco4 (_sim L) (cpn4 (_sim L)) Bot4 Bot4 <4=
        _sim L (gpaco4 (_sim L) (cpn4 (_sim L)) Bot4 Bot4) :=
    gpaco4_unfold_bot (_sim L) (cpn4 (_sim L))
      (sim_mon L) (cpn4_wcompat (_sim L) (sim_mon L))
  have HP : sim L <4= P := by
    apply sim_tarski L P
    intro b0 b1 st_src st_tgt STEP f_src f_tgt
    cases STEP with
    | sim_fin b0 b1 st_tgt retv FIN =>
        apply gpaco4_uclo (_sim L) (sim_indC L) (cpn4 (_sim L))
          (sim_mon L) Bot4 Bot4 (sim_indC_spec L)
        exact .sim_fin f_src f_tgt st_tgt retv FIN
    | sim_vis b0 b1 st_tgt st_src NOSTUCK NEXT =>
        apply gpaco4_uclo (_sim L) (sim_indC L) (cpn4 (_sim L))
          (sim_mon L) Bot4 Bot4 (sim_indC_spec L)
        apply sim_def.sim_vis f_src f_tgt st_tgt st_src NOSTUCK
        intro tr_tgt st_tgt' TGTSTEP
        rcases NEXT tr_tgt st_tgt' TGTSTEP with GOOD | PTERM
        · rcases GOOD with ⟨evs_src, st_src', SRCSTEP, MATCH, SIM⟩
          left
          refine ⟨evs_src, st_src', SRCSTEP, MATCH, ?_⟩
          apply gpaco4_final (_sim L) (cpn4 (_sim L))
            (sim_mon L) Bot4 Bot4
          exact Or.inr SIM
        · exact Or.inr PTERM
    | sim_noevent_tgt b0 b1 st_src st_tgt NOEVENT NOSTUCK NEXT =>
        apply gpaco4_step (_sim L) (cpn4 (_sim L))
          (sim_mon L) Bot4 Bot4
        apply simCore.sim_noevent_tgt f_src f_tgt st_src st_tgt
          NOEVENT NOSTUCK
        intro st_tgt' TGTSTEP
        exact GPACO_UNFOLD f_src true st_src st_tgt'
          ((NEXT st_tgt' TGTSTEP).1 f_src true)
    | sim_tau_src b0 b1 st_src st_tgt NEXT =>
        apply gpaco4_step (_sim L) (cpn4 (_sim L))
          (sim_mon L) Bot4 Bot4
        apply simCore.sim_tau_src f_src f_tgt st_src st_tgt
        exact GPACO_UNFOLD true f_tgt st_src st_tgt
          (NEXT.1 true f_tgt)
    | sim_choose_src X b0 b1 st_src st_tgt NEXT =>
        rcases NEXT with ⟨x, NEXT⟩
        apply gpaco4_step (_sim L) (cpn4 (_sim L))
          (sim_mon L) Bot4 Bot4
        apply simCore.sim_choose_src X f_src f_tgt st_src st_tgt x
        exact GPACO_UNFOLD true f_tgt (st_src x) st_tgt
          (NEXT.1 true f_tgt)
    | sim_take_src X b0 b1 st_src st_tgt NEXT =>
        apply gpaco4_step (_sim L) (cpn4 (_sim L))
          (sim_mon L) Bot4 Bot4
        apply simCore.sim_take_src X f_src f_tgt st_src st_tgt
        intro x
        exact GPACO_UNFOLD true f_tgt (st_src x) st_tgt
          ((NEXT x).1 true f_tgt)
    | sim_progress st_src st_tgt NEXT =>
        apply gpaco4_uclo (_sim L) (flagC L) (cpn4 (_sim L))
          (sim_mon L) Bot4 Bot4 (flagC_spec L)
        apply flagC.flagC_intro st_src st_tgt f_src f_tgt false false
        · intro FALSE
          cases FALSE
        · intro FALSE
          cases FALSE
        · apply gpaco4_final (_sim L) (cpn4 (_sim L))
            (sim_mon L) Bot4 Bot4
          exact Or.inr NEXT
  apply gpaco4_init (_sim L) (cpn4 (_sim L))
    (sim_mon L) (cpn4_wcompat (_sim L) (sim_mon L))
  exact HP b0 b1 st_src st_tgt SIM f_src f_tgt

end SIM

@[rocq_alias wf_at]
structure wf_at (L : Smallstep.semantics) (s : L.state) : Prop where
  Wf_at ::
  wf_at_final : ∀ tr s' retv,
    L.final_state s retv → Step L s tr s' → False
  wf_at_final_determ : ∀ retv0 retv1,
    L.final_state s retv0 → L.final_state s retv1 → retv0 = retv1

@[rocq_alias wf_semantics]
def wf_semantics (L : Smallstep.semantics) : Prop :=
  ∀ st, wf_at L st

@[rocq_alias evval_rel_null_eq]
theorem evval_rel_null_eq (x1 x2 : eventval)
    (EV : evval_rel null_map x1 x2) : x1 = x2 := by
  cases x1 <;> cases x2 <;>
    simp [evval_rel, eventval_bind, null_map, to_int_ev] at EV ⊢ <;>
    assumption

@[rocq_alias evval_rels_null_eq]
theorem evval_rels_null_eq (xs1 xs2 : List eventval)
    (EV : List.Forall₂ (evval_rel null_map) xs1 xs2) : xs1 = xs2 := by
  induction EV with
  | nil => rfl
  | cons HEAD TAIL IH =>
      have EQ := evval_rel_null_eq _ _ HEAD
      cases EQ
      rw [IH]

@[rocq_alias match_envvent_transl_eq]
theorem match_envvent_transl_eq (I O : Type 1) (en : String)
    (i : I) (o : O) (y : event)
    (MATCH : match_envvent null_map (outinE.obs_io en I O i o) y) :
    transl_event y = outinE.obs_io en I O i o := by
  cases MATCH with
  | match_syscall name args1 args2 res1 res2 ARGS RES =>
      have ARGS_EQ := evval_rels_null_eq args1 args2 ARGS
      have RES_EQ := evval_rel_null_eq res1 res2 RES
      subst args2
      subst res2
      rfl
  | match_vload chunk symb ofs res1 res2 RES =>
      have RES_EQ := evval_rel_null_eq res1 res2 RES
      subst res2
      rfl
  | match_vstore chunk symb ofs arg1 arg2 ARG =>
      have ARG_EQ := evval_rel_null_eq arg1 arg2 ARG
      subst arg2
      rfl
  | match_annot text args1 args2 ARGS =>
      have ARGS_EQ := evval_rels_null_eq args1 args2 ARGS
      subst args2
      rfl

@[rocq_alias match_envvent_list_transl_eq]
theorem match_envvent_list_transl_eq (evs_src : List outinE.{0})
    (tr_tgt : trace)
    (MATCH : List.Forall₂ (match_envvent null_map) evs_src tr_tgt) :
    evs_src = List.map transl_event tr_tgt := by
  induction MATCH with
  | nil => rfl
  | @cons ev_src ev_tgt evs_src tr_tgt HEAD TAIL IH =>
      cases ev_src with
      | obs_io en I O i o =>
          have HEAD_EQ := match_envvent_transl_eq I O en i o ev_tgt HEAD
          exact congrArg₂ List.cons HEAD_EQ.symm IH

section ADEQUACY

variable (L : semantics)
variable (WFSEM : wf_semantics L)

include WFSEM in
@[rocq_alias adequacy_terminate]
theorem adequacy_terminate (bs bt : Bool) (st_src0 : crisL)
    (st_tgt0 : L.state) (t : trace) (s' : L.state) (r : int)
    (SIM : sim L bs bt st_src0 st_tgt0)
    (INTACT : trace_intact t)
    (STAR : Star L st_tgt0 t s')
    (FINAL : L.final_state s' r) :
    Beh.of_itree st_src0
      (tr_app (List.map transl_event t)
        (Tr.done (((Vint r : val)↑) : Any.t.{0}))) := by
  induction STAR generalizing bs bt st_src0 r with
  | star_refl st_tgt0 =>
      have SIM0 := sim_bot_flag L bs bt st_src0 st_tgt0 bs false SIM
      let P : Bool → Bool → crisL → L.state → Prop :=
        fun _ f_tgt st_src st_tgt => f_tgt = false → ∀ r,
          L.final_state st_tgt r →
            Beh.of_itree st_src
              (Tr.done (((Vint r : val)↑) : Any.t.{0}))
      have HP : sim L <4= P := by
        apply sim_tarski L P
        intro f_src f_tgt st_src st_tgt SIMDEF FLAG r FINAL
        cases SIMDEF with
        | sim_fin f_src f_tgt st_tgt retv FIN =>
            have EQ := (WFSEM st_tgt).wf_at_final_determ retv r FIN FINAL
            subst r
            apply paco2_fold
            exact Beh._of_itree.sb_final
              (((Vint retv : val)↑) : Any.t.{0})
        | sim_vis f_src f_tgt st_tgt st_src NOSTUCK NEXT =>
            rcases NOSTUCK with ⟨tr, st_tgt', TGTSTEP⟩
            exact ((WFSEM st_tgt).wf_at_final tr st_tgt' r
              FINAL TGTSTEP).elim
        | sim_noevent_tgt f_src f_tgt st_src st_tgt NOEVENT NOSTUCK NEXT =>
            rcases NOSTUCK with ⟨tr, st_tgt', TGTSTEP⟩
            exact ((WFSEM st_tgt).wf_at_final tr st_tgt' r
              FINAL TGTSTEP).elim
        | sim_tau_src f_src f_tgt st_src st_tgt NEXT =>
            have TAIL := NEXT.1 FLAG r FINAL
            apply paco2_fold
            apply Beh._of_itree.sb_tau
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              st_src (Tr.done (((Vint r : val)↑) : Any.t.{0})) TAIL
        | sim_choose_src X f_src f_tgt st_src st_tgt NEXT =>
            rcases NEXT with ⟨x, NEXT⟩
            have TAIL := NEXT.1 FLAG r FINAL
            apply paco2_fold
            apply Beh._of_itree.sb_choose X st_src
              (Tr.done (((Vint r : val)↑) : Any.t.{0})) x
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              (st_src x) (Tr.done (((Vint r : val)↑) : Any.t.{0})) TAIL
        | sim_take_src X f_src f_tgt st_src st_tgt NEXT =>
            apply paco2_fold
            apply Beh._of_itree.sb_take X st_src
              (Tr.done (((Vint r : val)↑) : Any.t.{0}))
            intro x
            have TAIL := (NEXT x).1 FLAG r FINAL
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              (st_src x) (Tr.done (((Vint r : val)↑) : Any.t.{0})) TAIL
        | sim_progress st_src st_tgt NEXT =>
            cases FLAG
      exact HP bs false st_src0 st_tgt0 SIM0 rfl r FINAL
  | star_step st_tgt0 t1 st_tgt1 t2 st_tgt2 t STEP STAR TRACE IH =>
      subst t
      have INTACT_PARTS := trace_intact_app_rev t1 t2 INTACT
      have INTACT1 := INTACT_PARTS.1
      have INTACT2 := INTACT_PARTS.2
      have SIM0 := sim_bot_flag L bs bt st_src0 st_tgt0 bs false SIM
      let P : Bool → Bool → crisL → L.state → Prop :=
        fun _ f_tgt st_src st_tgt => f_tgt = false →
          Step L st_tgt t1 st_tgt1 →
            Beh.of_itree st_src
              (tr_app (List.map transl_event (t1 ** t2))
                (Tr.done (((Vint r : val)↑) : Any.t.{0})))
      have HP : sim L <4= P := by
        apply sim_tarski L P
        intro f_src f_tgt st_src st_tgt SIMDEF FLAG TGTSTEP
        cases SIMDEF with
        | sim_fin f_src f_tgt st_tgt retv FIN =>
            exact ((WFSEM st_tgt).wf_at_final t1 st_tgt1 retv
              FIN TGTSTEP).elim
        | sim_vis f_src f_tgt st_tgt st_src NOSTUCK NEXT =>
            rcases NEXT t1 st_tgt1 TGTSTEP with GOOD | PTERM
            · rcases GOOD with ⟨evs_src, st_src', SRCSTEP, MATCH, SIM1⟩
              have TAIL := IH true true st_src' r SIM1 INTACT2 FINAL
              have SRC_EQ := match_envvent_list_transl_eq evs_src t1 MATCH
              rw [Eapp, List.map_append, ← tr_app_assoc, ← SRC_EQ]
              exact steps_beh_itree_app (r := Bot2) (b := false)
                (st_src := st_src) (evs_src := evs_src)
                (st_src' := st_src')
                (evs_src' := tr_app (List.map transl_event t2)
                  (Tr.done (((Vint r : val)↑) : Any.t.{0})))
                SRCSTEP TAIL
            · rcases PTERM with ⟨evs_src, st_src', NOT_INTACT,
                SRCSTEP, MATCH⟩
              exact (NOT_INTACT INTACT1).elim
        | sim_noevent_tgt f_src f_tgt st_src st_tgt NOEVENT NOSTUCK NEXT =>
            have TRACE_EQ := NOEVENT t1 st_tgt1 TGTSTEP
            subst t1
            have SIM1 := (NEXT st_tgt1 TGTSTEP).2
            rw [Eapp, E0, List.nil_append]
            exact IH f_src true st_src r SIM1 INTACT2 FINAL
        | sim_tau_src f_src f_tgt st_src st_tgt NEXT =>
            have TAIL := NEXT.1 FLAG TGTSTEP
            apply paco2_fold
            apply Beh._of_itree.sb_tau
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              st_src
              (tr_app (List.map transl_event (t1 ** t2))
                (Tr.done (((Vint r : val)↑) : Any.t.{0}))) TAIL
        | sim_choose_src X f_src f_tgt st_src st_tgt NEXT =>
            rcases NEXT with ⟨x, NEXT⟩
            have TAIL := NEXT.1 FLAG TGTSTEP
            apply paco2_fold
            apply Beh._of_itree.sb_choose X st_src
              (tr_app (List.map transl_event (t1 ** t2))
                (Tr.done (((Vint r : val)↑) : Any.t.{0}))) x
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              (st_src x)
              (tr_app (List.map transl_event (t1 ** t2))
                (Tr.done (((Vint r : val)↑) : Any.t.{0}))) TAIL
        | sim_take_src X f_src f_tgt st_src st_tgt NEXT =>
            apply paco2_fold
            apply Beh._of_itree.sb_take X st_src
              (tr_app (List.map transl_event (t1 ** t2))
                (Tr.done (((Vint r : val)↑) : Any.t.{0})))
            intro x
            have TAIL := (NEXT x).1 FLAG TGTSTEP
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              (st_src x)
              (tr_app (List.map transl_event (t1 ** t2))
                (Tr.done (((Vint r : val)↑) : Any.t.{0}))) TAIL
        | sim_progress st_src st_tgt NEXT =>
            cases FLAG
      exact HP bs false st_src0 st_tgt0 SIM0 rfl STEP

@[rocq_alias steps_spin]
theorem steps_spin (r : crisL → Prop) (b : Bool)
    (st_src st_src' : crisL)
    (STEP : steps b st_src [] st_src') (FIN : r st_src') :
    upaco1 Beh._state_spin r st_src := by
  let P : Bool → crisL → List outinE.{0} → crisL → Prop :=
    fun _ st_src tr st_src' => tr = [] → r st_src' →
      upaco1 Beh._state_spin r st_src
  have HP : steps <4= P := by
    apply steps_ind' P
    intro b st_src tr st_src' STEP0
    cases STEP0 with
    | case_nil itr =>
        intro EQ FIN
        exact Or.inr FIN
    | case_tau tr itr0 itr1 b NEXT =>
        intro EQ FIN
        have TAIL := NEXT.1 EQ FIN
        left
        apply paco1_fold
        exact Beh._state_spin.state_spin_tau itr0 TAIL
    | case_assume Q tr ktr itr1 b NEXT =>
        intro EQ FIN
        left
        apply paco1_fold
        apply Beh._state_spin.state_spin_take (EventProp.{0} Q)
          (fun hp => ktr hp.down.down)
        intro hp
        exact (NEXT hp.down.down).1 EQ FIN
    | case_choose X tr ktr itr1 b NEXT =>
        intro EQ FIN
        rcases NEXT with ⟨x, NEXT⟩
        left
        apply paco1_fold
        apply Beh._state_spin.state_spin_choose X ktr
        exact ⟨x, NEXT.1 EQ FIN⟩
    | case_io O fn args tr ktr itr1 b NEXT =>
        intro EQ
        cases EQ
  exact HP b st_src [] st_src' STEP rfl FIN

private theorem steps_spin_false (r : crisL → Prop)
    (st_src st_src' : crisL)
    (STEP : steps false st_src [] st_src') (FIN : r st_src') :
    paco1 Beh._state_spin r st_src := by
  cases STEP with
  | case_tau tr itr0 itr1 b NEXT =>
      apply paco1_fold
      exact Beh._state_spin.state_spin_tau itr0
        (steps_spin r true itr0 st_src' NEXT FIN)
  | case_assume P tr ktr itr1 b NEXT =>
      apply paco1_fold
      apply Beh._state_spin.state_spin_take (EventProp.{0} P)
        (fun hp => ktr hp.down.down)
      intro hp
      exact steps_spin r true (ktr hp.down.down) st_src'
        (NEXT hp.down.down) FIN
  | case_choose X tr ktr itr1 b x NEXT =>
      apply paco1_fold
      apply Beh._state_spin.state_spin_choose X ktr
      exact ⟨x, steps_spin r true (ktr x) st_src' NEXT FIN⟩

include WFSEM in
private theorem sim_forever_silent_spin (bs bt : Bool)
    (st_src : crisL) (st_tgt : L.state)
    (SIM : sim L bs bt st_src st_tgt)
    (SILENT : Forever_silent L st_tgt) :
    Beh.state_spin st_src := by
  let R : crisL → Prop := fun st_src =>
    ∃ bs bt st_tgt,
      sim L bs bt st_src st_tgt ∧ Forever_silent L st_tgt
  have HR : R <1= Beh.state_spin := by
    apply paco1_acc Beh._state_spin R Bot1
    intro rr BOT CIH st_src REL
    rcases REL with ⟨bs, bt, st_tgt, SIM, SILENT⟩
    have SIM0 := sim_bot_flag L bs bt st_src st_tgt false bt SIM
    let P : Bool → Bool → crisL → L.state → Prop :=
      fun f_src _ st_src st_tgt => f_src = false →
        Forever_silent L st_tgt → paco1 Beh._state_spin rr st_src
    have HP : sim L <4= P := by
      apply sim_tarski L P
      intro f_src f_tgt st_src st_tgt SIMDEF FLAG SILENT
      cases SIMDEF with
      | sim_fin f_src f_tgt st_tgt retv FIN =>
          have SUNF := Smallstep.forever_silent_unfold
            L.step L.globalenv st_tgt SILENT
          cases SUNF with
          | forever_silent_intro st_tgt' TGTSTEP CONT =>
              exact ((WFSEM st_tgt).wf_at_final E0 st_tgt' retv
                FIN TGTSTEP).elim
      | sim_vis f_src f_tgt st_tgt st_src NOSTUCK NEXT =>
          have SUNF := Smallstep.forever_silent_unfold
            L.step L.globalenv st_tgt SILENT
          cases SUNF with
          | forever_silent_intro st_tgt' TGTSTEP CONT =>
              rcases NEXT E0 st_tgt' TGTSTEP with GOOD | PTERM
              · rcases GOOD with ⟨evs_src, st_src', SRCSTEP, MATCH, SIM1⟩
                cases MATCH with
                | nil =>
                    have CO : rr st_src' := CIH st_src'
                      ⟨true, true, st_tgt', SIM1, CONT⟩
                    exact steps_spin_false rr st_src st_src' SRCSTEP CO
              · rcases PTERM with ⟨evs_src, st_src', NOT_INTACT,
                  SRCSTEP, MATCH⟩
                exact (NOT_INTACT trace_intact_E0).elim
      | sim_noevent_tgt f_src f_tgt st_src st_tgt NOEVENT NOSTUCK NEXT =>
          have SUNF := Smallstep.forever_silent_unfold
            L.step L.globalenv st_tgt SILENT
          cases SUNF with
          | forever_silent_intro st_tgt' TGTSTEP CONT =>
              exact (NEXT st_tgt' TGTSTEP).1 FLAG CONT
      | sim_tau_src f_src f_tgt st_src st_tgt NEXT =>
          apply paco1_fold
          apply Beh._state_spin.state_spin_tau st_src
          right
          exact CIH st_src ⟨true, f_tgt, st_tgt, NEXT.2, SILENT⟩
      | sim_choose_src X f_src f_tgt st_src st_tgt NEXT =>
          rcases NEXT with ⟨x, NEXT⟩
          apply paco1_fold
          apply Beh._state_spin.state_spin_choose X st_src
          refine ⟨x, Or.inr ?_⟩
          exact CIH (st_src x)
            ⟨true, f_tgt, st_tgt, NEXT.2, SILENT⟩
      | sim_take_src X f_src f_tgt st_src st_tgt NEXT =>
          apply paco1_fold
          apply Beh._state_spin.state_spin_take X st_src
          intro x
          right
          exact CIH (st_src x)
            ⟨true, f_tgt, st_tgt, (NEXT x).2, SILENT⟩
      | sim_progress st_src st_tgt NEXT =>
          cases FLAG
    exact HP false bt st_src st_tgt SIM0 rfl SILENT
  exact HR st_src ⟨bs, bt, st_tgt, SIM, SILENT⟩

include WFSEM in
@[rocq_alias adequacy_diverge]
theorem adequacy_diverge (bs bt : Bool) (st_src0 : crisL)
    (st_tgt0 : L.state) (t : trace) (s' : L.state)
    (SIM : sim L bs bt st_src0 st_tgt0)
    (INTACT : trace_intact t)
    (STAR : Star L st_tgt0 t s')
    (SILENT : Forever_silent L s') :
    Beh.of_itree st_src0
      (tr_app (List.map transl_event t) Tr.spin) := by
  induction STAR generalizing bs bt st_src0 with
  | star_refl st_tgt0 =>
      change Beh.of_itree st_src0 Tr.spin
      apply paco2_fold
      exact Beh._of_itree.sb_spin st_src0
        (sim_forever_silent_spin L WFSEM bs bt st_src0 st_tgt0
          SIM SILENT)
  | star_step st_tgt0 t1 st_tgt1 t2 st_tgt2 t STEP STAR TRACE IH =>
      subst t
      have INTACT_PARTS := trace_intact_app_rev t1 t2 INTACT
      have INTACT1 := INTACT_PARTS.1
      have INTACT2 := INTACT_PARTS.2
      have SIM0 := sim_bot_flag L bs bt st_src0 st_tgt0 bs false SIM
      let P : Bool → Bool → crisL → L.state → Prop :=
        fun _ f_tgt st_src st_tgt => f_tgt = false →
          Step L st_tgt t1 st_tgt1 →
            Beh.of_itree st_src
              (tr_app (List.map transl_event (t1 ** t2)) Tr.spin)
      have HP : sim L <4= P := by
        apply sim_tarski L P
        intro f_src f_tgt st_src st_tgt SIMDEF FLAG TGTSTEP
        cases SIMDEF with
        | sim_fin f_src f_tgt st_tgt retv FIN =>
            exact ((WFSEM st_tgt).wf_at_final t1 st_tgt1 retv
              FIN TGTSTEP).elim
        | sim_vis f_src f_tgt st_tgt st_src NOSTUCK NEXT =>
            rcases NEXT t1 st_tgt1 TGTSTEP with GOOD | PTERM
            · rcases GOOD with ⟨evs_src, st_src', SRCSTEP, MATCH, SIM1⟩
              have TAIL := IH true true st_src' SIM1 INTACT2 SILENT
              have SRC_EQ := match_envvent_list_transl_eq evs_src t1 MATCH
              rw [Eapp, List.map_append, ← tr_app_assoc, ← SRC_EQ]
              exact steps_beh_itree_app (r := Bot2) (b := false)
                (st_src := st_src) (evs_src := evs_src)
                (st_src' := st_src')
                (evs_src' := tr_app (List.map transl_event t2) Tr.spin)
                SRCSTEP TAIL
            · rcases PTERM with ⟨evs_src, st_src', NOT_INTACT,
                SRCSTEP, MATCH⟩
              exact (NOT_INTACT INTACT1).elim
        | sim_noevent_tgt f_src f_tgt st_src st_tgt NOEVENT NOSTUCK NEXT =>
            have TRACE_EQ := NOEVENT t1 st_tgt1 TGTSTEP
            subst t1
            have SIM1 := (NEXT st_tgt1 TGTSTEP).2
            rw [Eapp, E0, List.nil_append]
            exact IH f_src true st_src SIM1 INTACT2 SILENT
        | sim_tau_src f_src f_tgt st_src st_tgt NEXT =>
            have TAIL := NEXT.1 FLAG TGTSTEP
            apply paco2_fold
            apply Beh._of_itree.sb_tau
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              st_src
              (tr_app (List.map transl_event (t1 ** t2)) Tr.spin) TAIL
        | sim_choose_src X f_src f_tgt st_src st_tgt NEXT =>
            rcases NEXT with ⟨x, NEXT⟩
            have TAIL := NEXT.1 FLAG TGTSTEP
            apply paco2_fold
            apply Beh._of_itree.sb_choose X st_src
              (tr_app (List.map transl_event (t1 ** t2)) Tr.spin) x
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              (st_src x)
              (tr_app (List.map transl_event (t1 ** t2)) Tr.spin) TAIL
        | sim_take_src X f_src f_tgt st_src st_tgt NEXT =>
            apply paco2_fold
            apply Beh._of_itree.sb_take X st_src
              (tr_app (List.map transl_event (t1 ** t2)) Tr.spin)
            intro x
            have TAIL := (NEXT x).1 FLAG TGTSTEP
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              (st_src x)
              (tr_app (List.map transl_event (t1 ** t2)) Tr.spin) TAIL
        | sim_progress st_src st_tgt NEXT =>
            cases FLAG
      exact HP bs false st_src0 st_tgt0 SIM0 rfl STEP

include WFSEM in
@[rocq_alias adequacy_reactive]
theorem adequacy_reactive (bs bt : Bool) (st_src0 : crisL)
    (st_tgt0 : L.state) (T : traceinf)
    (SIM : sim L bs bt st_src0 st_tgt0)
    (REACT : Forever_reactive L st_tgt0 T) :
    Beh.of_itree st_src0 (transl_traceinf T) := by
  let R : crisL → Tr.t.{0} → Prop := fun st_src mtrinf =>
    ∃ bs bt st_tgt T,
      mtrinf = transl_traceinf T ∧
      sim L bs bt st_src st_tgt ∧
      Forever_reactive L st_tgt T
  have HR : R <2= Beh.of_itree := by
    apply paco2_acc Beh._of_itree R Bot2
    intro rr BOT CIH st_src mtrinf REL
    rcases REL with ⟨bs, bt, st_tgt, T, rfl, SIM, REACT⟩
    have RUN := Smallstep.forever_reactive_unfold
      L.step L.globalenv st_tgt T REACT
    cases RUN with
    | forever_reactive_intro st_tgt1 t T' INTACT STAR NONEMPTY CONT =>
        induction STAR generalizing bs bt st_src with
        | star_refl st_tgt =>
            exact (NONEMPTY rfl).elim
        | star_step st_tgt0 t1 st_tgt1 t2 st_tgt2 t
            STEP STAR TRACE IH =>
            subst t
            have INTACT_PARTS := trace_intact_app_rev t1 t2 INTACT
            have INTACT1 := INTACT_PARTS.1
            have INTACT2 := INTACT_PARTS.2
            have REACT_TAIL : Forever_reactive L st_tgt1 (t2 *** T') :=
              star_forever_reactive L.step L.globalenv st_tgt1 t2
                st_tgt2 T' INTACT2 STAR CONT
            rw [transl_traceinf_app, Eapp, List.map_append,
              ← tr_app_assoc, ← transl_traceinf_app]
            have SIM0 := sim_bot_flag L bs bt st_src st_tgt0 bs false SIM
            let P : Bool → Bool → crisL → L.state → Prop :=
              fun _ f_tgt st_src st_tgt => f_tgt = false →
                Step L st_tgt t1 st_tgt1 →
                  paco2 Beh._of_itree rr st_src
                    (tr_app (List.map transl_event t1)
                      (transl_traceinf (t2 *** T')))
            have HP : sim L <4= P := by
              apply sim_tarski L P
              intro f_src f_tgt st_src st_tgt SIMDEF FLAG TGTSTEP
              cases SIMDEF with
              | sim_fin f_src f_tgt st_tgt retv FIN =>
                  exact ((WFSEM st_tgt).wf_at_final t1 st_tgt1 retv
                    FIN TGTSTEP).elim
              | sim_vis f_src f_tgt st_tgt st_src NOSTUCK NEXT =>
                  rcases NEXT t1 st_tgt1 TGTSTEP with GOOD | PTERM
                  · rcases GOOD with
                      ⟨evs_src, st_src', SRCSTEP, MATCH, SIM1⟩
                    by_cases EMPTY : t1 = E0
                    · subst t1
                      cases MATCH with
                      | nil =>
                          have NONEMPTY2 : t2 ≠ E0 := by
                            intro EMPTY2
                            subst t2
                            exact NONEMPTY (E0_left E0)
                          have TAIL := IH st_src' true true SIM1
                            INTACT2 NONEMPTY2 CONT REACT_TAIL
                          rw [E0]
                          exact steps_beh_itree_app (r := rr) (b := false)
                            (st_src := st_src) (evs_src := [])
                            (st_src' := st_src')
                            (evs_src' := transl_traceinf (t2 *** T'))
                            SRCSTEP TAIL
                    · have EVS_NNIL : evs_src ≠ [] := by
                        intro EVS_EMPTY
                        subst evs_src
                        cases MATCH with
                        | nil =>
                            apply EMPTY
                            unfold E0
                            rfl
                      have SRC_EQ :=
                        match_envvent_list_transl_eq evs_src t1 MATCH
                      rw [← SRC_EQ]
                      rcases steps_destruct false st_src evs_src st_src'
                          EVS_NNIL SRCSTEP with
                        ⟨O, I, fn, args, o, evs_prefix, st_src_mid,
                          b', b'', EVS_EQ, PREFIX, SUFFIX⟩
                      rw [EVS_EQ, ← tr_app_assoc]
                      apply steps_beh_itree_app (r := rr) (b := b')
                        (st_src := st_src) (evs_src := evs_prefix)
                        (st_src' :=
                          (x <- strigger
                            (coreE.IO (O := O) (I := I) fn args) ;;
                            st_src_mid x))
                        (evs_src' :=
                          tr_app [outinE.obs_io fn O I args o]
                            (transl_traceinf (t2 *** T')))
                        PREFIX
                      apply paco2_fold
                      apply Beh._of_itree.sb_interact O I fn args o
                        (transl_traceinf (t2 *** T')) st_src_mid
                      right
                      apply CIH
                      refine ⟨true, true, st_tgt1, t2 *** T', rfl, ?_,
                        REACT_TAIL⟩
                      exact sim_slient_steps L b'' (st_src_mid o) st_src'
                        st_tgt1 SUFFIX SIM1
                  · rcases PTERM with ⟨evs_src, st_src', NOT_INTACT,
                      SRCSTEP, MATCH⟩
                    exact (NOT_INTACT INTACT1).elim
              | sim_noevent_tgt f_src f_tgt st_src st_tgt
                  NOEVENT NOSTUCK NEXT =>
                  have TRACE_EQ := NOEVENT t1 st_tgt1 TGTSTEP
                  subst t1
                  have SIM1 := (NEXT st_tgt1 TGTSTEP).2
                  have NONEMPTY2 : t2 ≠ E0 := by
                    intro EMPTY2
                    subst t2
                    exact NONEMPTY (E0_left E0)
                  rw [E0]
                  exact IH st_src f_src true SIM1 INTACT2 NONEMPTY2
                    CONT REACT_TAIL
              | sim_tau_src f_src f_tgt st_src st_tgt NEXT =>
                  have TAIL := NEXT.1 FLAG TGTSTEP
                  apply paco2_fold
                  apply Beh._of_itree.sb_tau
                  exact paco2_unfold Beh._of_itree Beh.of_itree_mon rr
                    st_src
                    (tr_app (List.map transl_event t1)
                      (transl_traceinf (t2 *** T'))) TAIL
              | sim_choose_src X f_src f_tgt st_src st_tgt NEXT =>
                  rcases NEXT with ⟨x, NEXT⟩
                  have TAIL := NEXT.1 FLAG TGTSTEP
                  apply paco2_fold
                  apply Beh._of_itree.sb_choose X st_src
                    (tr_app (List.map transl_event t1)
                      (transl_traceinf (t2 *** T'))) x
                  exact paco2_unfold Beh._of_itree Beh.of_itree_mon rr
                    (st_src x)
                    (tr_app (List.map transl_event t1)
                      (transl_traceinf (t2 *** T'))) TAIL
              | sim_take_src X f_src f_tgt st_src st_tgt NEXT =>
                  apply paco2_fold
                  apply Beh._of_itree.sb_take X st_src
                    (tr_app (List.map transl_event t1)
                      (transl_traceinf (t2 *** T')))
                  intro x
                  have TAIL := (NEXT x).1 FLAG TGTSTEP
                  exact paco2_unfold Beh._of_itree Beh.of_itree_mon rr
                    (st_src x)
                    (tr_app (List.map transl_event t1)
                      (transl_traceinf (t2 *** T'))) TAIL
              | sim_progress st_src st_tgt NEXT =>
                  cases FLAG
            exact HP bs false st_src st_tgt0 SIM0 rfl STEP
  exact HR st_src0 (transl_traceinf T)
    ⟨bs, bt, st_tgt0, T, rfl, SIM, REACT⟩

private theorem match_envvents_intact_right
    (evs_src : List outinE.{0}) (tr_tgt : trace)
    (MATCH : List.Forall₂ (match_envvent null_map) evs_src tr_tgt) :
    trace_intact tr_tgt := by
  induction MATCH with
  | nil => exact trace_intact_E0
  | cons HEAD TAIL IH =>
      intro PTERM
      rcases List.mem_cons.mp PTERM with HEAD_EQ | TAIL_MEM
      · cases HEAD <;> cases HEAD_EQ
      · exact IH TAIL_MEM

include WFSEM in
@[rocq_alias adequacy_partial_termination]
theorem adequacy_partial_termination (bs bt : Bool) (st_src0 : crisL)
    (st_tgt0 st_tgt1 : L.state) (t : trace)
    (SIM : sim L bs bt st_src0 st_tgt0)
    (INTACT : ¬ trace_intact t)
    (STAR : Star L st_tgt0 t st_tgt1) :
    Beh.of_itree st_src0
      (tr_app (List.map transl_event (trace_cut_pterm t)) Tr.abort) := by
  induction STAR generalizing bs bt st_src0 with
  | star_refl st_tgt0 =>
      exact (INTACT trace_intact_E0).elim
  | star_step st_tgt0 t1 st_tgt1 t2 st_tgt2 t STEP STAR TRACE IH =>
      subst t
      have SIM0 := sim_bot_flag L bs bt st_src0 st_tgt0 bs false SIM
      let P : Bool → Bool → crisL → L.state → Prop :=
        fun _ f_tgt st_src st_tgt => f_tgt = false →
          Step L st_tgt t1 st_tgt1 →
            Beh.of_itree st_src
              (tr_app
                (List.map transl_event (trace_cut_pterm (t1 ** t2)))
                Tr.abort)
      have HP : sim L <4= P := by
        apply sim_tarski L P
        intro f_src f_tgt st_src st_tgt SIMDEF FLAG TGTSTEP
        cases SIMDEF with
        | sim_fin f_src f_tgt st_tgt retv FIN =>
            exact ((WFSEM st_tgt).wf_at_final t1 st_tgt1 retv
              FIN TGTSTEP).elim
        | sim_vis f_src f_tgt st_tgt st_src NOSTUCK NEXT =>
            rcases NEXT t1 st_tgt1 TGTSTEP with GOOD | PTERM
            · rcases GOOD with ⟨evs_src, st_src', SRCSTEP, MATCH, SIM1⟩
              have INTACT1 := match_envvents_intact_right evs_src t1 MATCH
              have NOT_INTACT2 : ¬ trace_intact t2 := by
                intro INTACT2
                exact INTACT (trace_intact_app t1 t2 INTACT1 INTACT2)
              rw [trace_cut_pterm_intact_app t1 t2 INTACT1,
                Eapp, List.map_append, ← tr_app_assoc]
              have SRC_EQ := match_envvent_list_transl_eq evs_src t1 MATCH
              rw [← SRC_EQ]
              have TAIL := IH true true st_src' SIM1 NOT_INTACT2
              exact steps_beh_itree_app (r := Bot2) (b := false)
                (st_src := st_src) (evs_src := evs_src)
                (st_src' := st_src')
                (evs_src' :=
                  tr_app
                    (List.map transl_event (trace_cut_pterm t2)) Tr.abort)
                SRCSTEP TAIL
            · rcases PTERM with ⟨evs_src, st_src', NOT_INTACT1,
                SRCSTEP, tl, MATCH⟩
              rw [trace_cut_pterm_pterm_app t1 t2 NOT_INTACT1]
              rw [Eapp] at MATCH
              rcases forall₂_app_inv_r (match_envvent null_map) evs_src
                  (trace_cut_pterm t1) tl MATCH with
                ⟨evs_prefix, evs_suffix, EVS_EQ, MATCH1, MATCH2⟩
              subst evs_src
              have SRC_EQ := match_envvent_list_transl_eq evs_prefix
                (trace_cut_pterm t1) MATCH1
              rw [← SRC_EQ]
              rcases steps_app_inv true st_src evs_prefix evs_suffix
                  st_src' SRCSTEP with
                ⟨st_src_mid, b', b'', PREFIX, SUFFIX⟩
              apply steps_beh_itree_app (r := Bot2) (b := b')
                (st_src := st_src) (evs_src := evs_prefix)
                (st_src' := st_src_mid) (evs_src' := Tr.abort) PREFIX
              apply paco2_fold
              exact Beh._of_itree.sb_abort st_src_mid
        | sim_noevent_tgt f_src f_tgt st_src st_tgt NOEVENT NOSTUCK NEXT =>
            have TRACE_EQ := NOEVENT t1 st_tgt1 TGTSTEP
            subst t1
            have SIM1 := (NEXT st_tgt1 TGTSTEP).2
            have NOT_INTACT2 : ¬ trace_intact t2 := by
              intro INTACT2
              exact INTACT
                (trace_intact_app E0 t2 trace_intact_E0 INTACT2)
            rw [E0_left]
            exact IH f_src true st_src SIM1 NOT_INTACT2
        | sim_tau_src f_src f_tgt st_src st_tgt NEXT =>
            have TAIL := NEXT.1 FLAG TGTSTEP
            apply paco2_fold
            apply Beh._of_itree.sb_tau
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              st_src
              (tr_app
                (List.map transl_event (trace_cut_pterm (t1 ** t2)))
                Tr.abort) TAIL
        | sim_choose_src X f_src f_tgt st_src st_tgt NEXT =>
            rcases NEXT with ⟨x, NEXT⟩
            have TAIL := NEXT.1 FLAG TGTSTEP
            apply paco2_fold
            apply Beh._of_itree.sb_choose X st_src
              (tr_app
                (List.map transl_event (trace_cut_pterm (t1 ** t2)))
                Tr.abort) x
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              (st_src x)
              (tr_app
                (List.map transl_event (trace_cut_pterm (t1 ** t2)))
                Tr.abort) TAIL
        | sim_take_src X f_src f_tgt st_src st_tgt NEXT =>
            apply paco2_fold
            apply Beh._of_itree.sb_take X st_src
              (tr_app
                (List.map transl_event (trace_cut_pterm (t1 ** t2)))
                Tr.abort)
            intro x
            have TAIL := (NEXT x).1 FLAG TGTSTEP
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              (st_src x)
              (tr_app
                (List.map transl_event (trace_cut_pterm (t1 ** t2)))
                Tr.abort) TAIL
        | sim_progress st_src st_tgt NEXT =>
            cases FLAG
      exact HP bs false st_src0 st_tgt0 SIM0 rfl STEP

include WFSEM in
@[rocq_alias adequacy_goes_wrong]
theorem adequacy_goes_wrong (bs bt : Bool) (st_src0 : crisL)
    (st_tgt0 st_tgt1 : L.state) (t : trace)
    (SIM : sim L bs bt st_src0 st_tgt0)
    (STAR : Star L st_tgt0 t st_tgt1)
    (INTACT : trace_intact t)
    (STUCK : Nostep L st_tgt1)
    (NOFINAL : ∀ r : int, ¬ L.final_state st_tgt1 r) :
    ∀ tr' : Tr.t.{0},
      Beh.of_itree st_src0 (tr_app (List.map transl_event t) tr') := by
  induction STAR generalizing bs bt st_src0 with
  | star_refl st_tgt0 =>
      have SIM0 := sim_bot_flag L bs bt st_src0 st_tgt0 bs false SIM
      let P : Bool → Bool → crisL → L.state → Prop :=
        fun _ f_tgt st_src st_tgt => f_tgt = false →
          Nostep L st_tgt →
          (∀ r : int, ¬ L.final_state st_tgt r) →
          ∀ tr' : Tr.t.{0}, Beh.of_itree st_src tr'
      have HP : sim L <4= P := by
        apply sim_tarski L P
        intro f_src f_tgt st_src st_tgt SIMDEF FLAG STUCK NOFINAL tr'
        cases SIMDEF with
        | sim_fin f_src f_tgt st_tgt retv FIN =>
            exact (NOFINAL retv FIN).elim
        | sim_vis f_src f_tgt st_tgt st_src NOSTUCK NEXT =>
            rcases NOSTUCK with ⟨tr, st_tgt', TGTSTEP⟩
            exact (STUCK tr st_tgt' TGTSTEP).elim
        | sim_noevent_tgt f_src f_tgt st_src st_tgt NOEVENT NOSTUCK NEXT =>
            rcases NOSTUCK with ⟨tr, st_tgt', TGTSTEP⟩
            exact (STUCK tr st_tgt' TGTSTEP).elim
        | sim_tau_src f_src f_tgt st_src st_tgt NEXT =>
            have TAIL := NEXT.1 FLAG STUCK NOFINAL tr'
            apply paco2_fold
            apply Beh._of_itree.sb_tau
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              st_src tr' TAIL
        | sim_choose_src X f_src f_tgt st_src st_tgt NEXT =>
            rcases NEXT with ⟨x, NEXT⟩
            have TAIL := NEXT.1 FLAG STUCK NOFINAL tr'
            apply paco2_fold
            apply Beh._of_itree.sb_choose X st_src tr' x
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              (st_src x) tr' TAIL
        | sim_take_src X f_src f_tgt st_src st_tgt NEXT =>
            apply paco2_fold
            apply Beh._of_itree.sb_take X st_src tr'
            intro x
            have TAIL := (NEXT x).1 FLAG STUCK NOFINAL tr'
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              (st_src x) tr' TAIL
        | sim_progress st_src st_tgt NEXT =>
            cases FLAG
      intro tr'
      change Beh.of_itree st_src0 tr'
      exact HP bs false st_src0 st_tgt0 SIM0 rfl STUCK NOFINAL tr'
  | star_step st_tgt0 t1 st_tgt1 t2 st_tgt2 t STEP STAR TRACE IH =>
      subst t
      have INTACT_PARTS := trace_intact_app_rev t1 t2 INTACT
      have INTACT1 := INTACT_PARTS.1
      have INTACT2 := INTACT_PARTS.2
      have SIM0 := sim_bot_flag L bs bt st_src0 st_tgt0 bs false SIM
      let P : Bool → Bool → crisL → L.state → Prop :=
        fun _ f_tgt st_src st_tgt => f_tgt = false →
          Step L st_tgt t1 st_tgt1 → ∀ tr' : Tr.t.{0},
            Beh.of_itree st_src
              (tr_app (List.map transl_event (t1 ** t2)) tr')
      have HP : sim L <4= P := by
        apply sim_tarski L P
        intro f_src f_tgt st_src st_tgt SIMDEF FLAG TGTSTEP tr'
        cases SIMDEF with
        | sim_fin f_src f_tgt st_tgt retv FIN =>
            exact ((WFSEM st_tgt).wf_at_final t1 st_tgt1 retv
              FIN TGTSTEP).elim
        | sim_vis f_src f_tgt st_tgt st_src NOSTUCK NEXT =>
            rcases NEXT t1 st_tgt1 TGTSTEP with GOOD | PTERM
            · rcases GOOD with ⟨evs_src, st_src', SRCSTEP, MATCH, SIM1⟩
              have TAIL := IH true true st_src' SIM1 INTACT2
                STUCK NOFINAL tr'
              have SRC_EQ := match_envvent_list_transl_eq evs_src t1 MATCH
              rw [Eapp, List.map_append, ← tr_app_assoc, ← SRC_EQ]
              exact steps_beh_itree_app (r := Bot2) (b := false)
                (st_src := st_src) (evs_src := evs_src)
                (st_src' := st_src')
                (evs_src' := tr_app (List.map transl_event t2) tr')
                SRCSTEP TAIL
            · rcases PTERM with ⟨evs_src, st_src', NOT_INTACT,
                SRCSTEP, MATCH⟩
              exact (NOT_INTACT INTACT1).elim
        | sim_noevent_tgt f_src f_tgt st_src st_tgt NOEVENT NOSTUCK NEXT =>
            have TRACE_EQ := NOEVENT t1 st_tgt1 TGTSTEP
            subst t1
            have SIM1 := (NEXT st_tgt1 TGTSTEP).2
            rw [Eapp, E0, List.nil_append]
            exact IH f_src true st_src SIM1 INTACT2 STUCK NOFINAL tr'
        | sim_tau_src f_src f_tgt st_src st_tgt NEXT =>
            have TAIL := NEXT.1 FLAG TGTSTEP tr'
            apply paco2_fold
            apply Beh._of_itree.sb_tau
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              st_src
              (tr_app (List.map transl_event (t1 ** t2)) tr') TAIL
        | sim_choose_src X f_src f_tgt st_src st_tgt NEXT =>
            rcases NEXT with ⟨x, NEXT⟩
            have TAIL := NEXT.1 FLAG TGTSTEP tr'
            apply paco2_fold
            apply Beh._of_itree.sb_choose X st_src
              (tr_app (List.map transl_event (t1 ** t2)) tr') x
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              (st_src x)
              (tr_app (List.map transl_event (t1 ** t2)) tr') TAIL
        | sim_take_src X f_src f_tgt st_src st_tgt NEXT =>
            apply paco2_fold
            apply Beh._of_itree.sb_take X st_src
              (tr_app (List.map transl_event (t1 ** t2)) tr')
            intro x
            have TAIL := (NEXT x).1 FLAG TGTSTEP tr'
            exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2
              (st_src x)
              (tr_app (List.map transl_event (t1 ** t2)) tr') TAIL
        | sim_progress st_src st_tgt NEXT =>
            cases FLAG
      exact HP bs false st_src0 st_tgt0 SIM0 rfl STEP

include WFSEM in
@[rocq_alias adequacy]
theorem adequacy (gvmap : ident → Option Int)
    (bs bt : Bool) (st_src0 : crisL) (st_tgt0 : L.state)
    (SIM : sim L bs bt st_src0 st_tgt0) :
    improves2 gvmap st_src0 st_tgt0 := by
  intro beh_tgt BEH
  cases BEH with
  | state_terminates t s' r INTACT STAR FINAL =>
      apply src_behaves_like.case_Terminates t
        (List.map transl_event t) r st_src0
      · exact transl_events_correct t gvmap INTACT
      · exact adequacy_terminate L WFSEM bs bt st_src0 st_tgt0
          t s' r SIM INTACT STAR FINAL
  | state_partial_terminates t s' STAR PTERM =>
      apply src_behaves_like.case_PTerm (trace_cut_pterm t)
        (List.map transl_event (trace_cut_pterm t)) st_src0
      · exact transl_events_correct (trace_cut_pterm t) gvmap
          (trace_cut_pterm_intact t)
      · exact adequacy_partial_termination L WFSEM bs bt st_src0
          st_tgt0 s' t SIM PTERM STAR
  | state_diverges t s' INTACT STAR SILENT =>
      apply src_behaves_like.case_Diverges t
        (List.map transl_event t) st_src0
      · exact transl_events_correct t gvmap INTACT
      · exact adequacy_diverge L WFSEM bs bt st_src0 st_tgt0
          t s' SIM INTACT STAR SILENT
  | state_reacts T REACTS =>
      apply src_behaves_like.case_Reacts T (transl_traceinf T) st_src0
      · exact transl_traceinf_correct T gvmap
          (forever_intact T L st_tgt0 REACTS)
      · exact adequacy_reactive L WFSEM bs bt st_src0 st_tgt0
          T SIM REACTS
  | state_goes_wrong t s' INTACT STAR STUCK NOFINAL =>
      apply src_behaves_like.case_Goes_wrong t
        (List.map transl_event t) st_src0
      · exact transl_events_correct t gvmap INTACT
      · exact adequacy_goes_wrong L WFSEM bs bt st_src0 st_tgt0
          s' t SIM STAR INTACT STUCK NOFINAL

end ADEQUACY

end ClightPlus
