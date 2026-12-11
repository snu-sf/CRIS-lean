/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.LSim.LSimCore

@[expose] public section

/-! # Local simulation metatheory

Lean port of the Paco metatheory from `theories/simulations/lsim/LSim.v`.
-/

namespace CRIS

open itreeS
open Iris.Std
open Paco
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

section LSIM

universe g w r_src r_tgt

variable {«Σ» : Type (g+1)}
variable (fl_src : GMap fname (Any.t.{g} -> Citree.{g} (lmodE.{g} «Σ») Any.t.{g}))
variable (fl_tgt : GMap fname (Any.t.{g} -> Citree.{g} (lmodE.{g} «Σ») Any.t.{g}))
variable (lw : LWorld.{g,w} «Σ»)
variable (my_tid : Nat)

local notation "world" => lw.world
local notation "winit" => lw.winit
local notation "wf" => lw.wf

@[rocq_alias le_others_refl_lsim]
private theorem le_others_refl_lsim :
    (∀ x, le_others lw my_tid x x) :=
  le_others_refl lw my_tid

@[rocq_alias le_others_trans_lsim]
private theorem le_others_trans_lsim :
    (∀ ⦃x y z⦄, le_others lw my_tid x y → le_others lw my_tid y z → le_others lw my_tid x z) :=
  le_others_trans lw my_tid

@[rocq_alias le_others_inc_lsim]
private theorem le_others_inc_lsim (w1 w2 : List world) (x : world) :
    le_others lw my_tid w1 w2 ->
      le_others lw my_tid (w1 ++ [x]) (w2 ++ [x]) :=
  le_others_inc lw my_tid w1 w2 x

@[rocq_alias lsim_def_mon]
def lsim_def_mon
    (lsim lsim' : lsim_rel.{g,w,r_src,r_tgt} «Σ» world)
    {R_src : Type r_src} {R_tgt : Type r_tgt}
    (RR : List world -> lstateT.{g} «Σ» -> lstateT.{g} «Σ» -> R_src -> R_tgt -> Prop)
    (P P' : lsim_rel5.{g} «Σ» world R_src R_tgt)
    (LESIM : lsim <8= lsim')
    (LE : P <5= P') :
    lsim_def (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) lsim RR P <5=
    lsim_def (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) lsim' RR P' := by
  intro ps pt w src tgt h
  cases h <;> try solve_by_elim [lsim_def, LE, LESIM]
  · apply lsim_def.lsim_call <;> try assumption
    intro w1 vret st_src0 st_tgt0 hmine hwf
    apply LE
    solve_by_elim
  · apply lsim_def.lsim_yield <;> try assumption
    intro w1 st_src0 st_tgt0 hmine hwf
    apply LE
    solve_by_elim
  · apply lsim_def.lsim_call_none
    assumption

@[rocq_alias lsim_tarski]
theorem lsim_tarski
    (lsim : lsim_rel.{g,w,r_src,r_tgt} «Σ» world)
    {R_src : Type r_src} {R_tgt : Type r_tgt}
    (RR : List world -> lstateT.{g} «Σ» -> lstateT.{g} «Σ» -> R_src -> R_tgt -> Prop)
    (P : lsim_rel5.{g} «Σ» world R_src R_tgt)
    (SIM : lsim_def (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) lsim RR P <5= P) :
    _lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) lsim RR <5= P := by
  intro ps pt w src tgt h
  refine _lsim.rec
    (motive_1 := fun ps pt w src tgt _ => P ps pt w src tgt)
    (motive_2 := fun ps pt w src tgt _ =>
      lsim_def (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) lsim RR P ps pt w src tgt)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;>
    intros <;> try solve_by_elim [lsim_def, SIM]
  · apply lsim_def.lsim_call_none
    assumption

@[rocq_alias lsim_mon, paco]
theorem lsim_mon :
    Monotone8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)) := by
  intro R_src R_tgt RR ps pt w src tgt r r' h le
  exact lsim_tarski (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) r RR
    (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) r' RR) (by
      intro ps pt w src tgt hdef
      apply _lsim._lsim_intro
      exact lsim_def_mon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) r r' RR
        (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) r' RR)
        (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) r' RR)
        le (fun _ _ _ _ _ h => h) ps pt w src tgt hdef)
    ps pt w src tgt h

@[rocq_alias lsim_wmon]
theorem lsim_wmon
    (self : lsim_rel.{g,w,r_src,r_tgt} «Σ» world)
    {R_src : Type r_src} {R_tgt : Type r_tgt}
    (RR : List world -> lstateT.{g} «Σ» -> lstateT.{g} «Σ» -> R_src -> R_tgt -> Prop)
    (w1 w2 : List world) (ps pt : Bool)
    (src : lsim_state.{g} «Σ» R_src) (tgt : lsim_state.{g} «Σ» R_tgt)
    (SIM : _lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) self RR ps pt w2 src tgt)
    (WLE : le_others lw my_tid w1 w2) :
    _lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) self RR ps pt w1 src tgt := by
  have H := lsim_tarski (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) self RR
    (fun ps pt w src tgt => forall w1, le_others lw my_tid w1 w ->
      _lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) self RR ps pt w1 src tgt) (by
      intro ps pt w src tgt hdef w1 WLE
      apply _lsim._lsim_intro
      cases hdef with
      | lsim_ret ps pt w w0 st_src st_tgt v_src v_tgt WLE0 «RET» =>
          apply lsim_def.lsim_ret (w0 := w0)
          · exact le_others_trans_lsim (lw := lw) (my_tid := my_tid) WLE WLE0
          · exact «RET»
      | lsim_call ps pt w w0 st_src st_tgt fn varg k_src k_tgt WLE0 WF K =>
          apply lsim_def.lsim_call (w0 := w0)
          · exact le_others_trans_lsim (lw := lw) (my_tid := my_tid) WLE WLE0
          · exact WF
          · intro w2 vret st_src0 st_tgt0 hmine hwf
            exact K w2 vret st_src0 st_tgt0 hmine hwf w2
              (le_others_refl_lsim (lw := lw) (my_tid := my_tid) w2)
      | lsim_yield ps pt w w0 st_src st_tgt tid k_src k_tgt WLE0 WF K =>
          apply lsim_def.lsim_yield (w0 := w0)
          · exact le_others_trans_lsim (lw := lw) (my_tid := my_tid) WLE WLE0
          · exact WF
          · intro w2 st_src0 st_tgt0 hmine hwf
            exact K w2 st_src0 st_tgt0 hmine hwf w2
              (le_others_refl_lsim (lw := lw) (my_tid := my_tid) w2)
      | lsim_call_none ps pt w st_src st_tgt fn varg k_src i_tgt FUN =>
          apply lsim_def.lsim_call_none
          exact FUN
      | lsim_progress w w0 st_src st_tgt i_src i_tgt WLE0 SIM0 =>
          apply lsim_def.lsim_progress (w0 := w0)
          · exact le_others_trans_lsim (lw := lw) (my_tid := my_tid) WLE WLE0
          · exact SIM0
      | _ =>
          solve_by_elim [lsim_def, le_others_refl_lsim,
            le_others_trans_lsim, le_others_inc_lsim])
  exact H ps pt w2 src tgt SIM w1 WLE

@[rocq_alias lsim_ind]
theorem lsim_ind
    {R_src : Type r_src} {R_tgt : Type r_tgt}
    (RR : List world -> lstateT.{g} «Σ» -> lstateT.{g} «Σ» -> R_src -> R_tgt -> Prop)
    (P : lsim_rel5.{g} «Σ» world R_src R_tgt)
    (SIM : lsim_def (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)
      (paco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)) Bot8) RR
      ((paco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)) Bot8 R_src R_tgt RR) ∩₅ P) <5=
      P) :
    paco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)) Bot8 R_src R_tgt RR <5= P := by
  intro ps pt w src tgt h
  let gf : lsim_rel.{g,w,r_src,r_tgt} «Σ» world ->
      lsim_rel.{g,w,r_src,r_tgt} «Σ» world :=
    _lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)
  let base : lsim_rel.{g,w,r_src,r_tgt} «Σ» world := paco8 gf Bot8
  let Q : lsim_rel5.{g} «Σ» world R_src R_tgt :=
    (paco8 gf Bot8 R_src R_tgt RR) ∩₅ P
  have h_unfold : gf (upaco8 gf Bot8) R_src R_tgt RR ps pt w src tgt :=
    paco8_unfold gf
      (lsim_mon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid))
      Bot8 R_src R_tgt RR ps pt w src tgt h
  have h_base : gf base R_src R_tgt RR ps pt w src tgt :=
    lsim_mon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)
      R_src R_tgt RR ps pt w src tgt (upaco8 gf Bot8) base h_unfold (by
        intro R_src R_tgt RR ps pt w src tgt hrel
        cases hrel with
        | inl hp => exact hp
        | inr hbot => exact False.elim hbot)
  have post : gf base R_src R_tgt RR <5= Q := by
    refine lsim_tarski (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) base RR Q ?_
    intro ps pt w src tgt hdef
    constructor
    · apply paco8_fold
      apply _lsim._lsim_intro
      exact lsim_def_mon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)
        base (upaco8 gf Bot8) RR Q (gf (upaco8 gf Bot8) R_src R_tgt RR)
        (fun R_src R_tgt RR ps pt w src tgt hbase => Or.inl hbase)
        (fun ps pt w src tgt hq =>
          paco8_unfold gf
            (lsim_mon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid))
            Bot8 R_src R_tgt RR ps pt w src tgt hq.1)
        ps pt w src tgt hdef
    · exact SIM ps pt w src tgt hdef
  exact (post ps pt w src tgt h_base).2

@[rocq_alias lsim_mon_rr]
theorem lsim_mon_rr
    {RR RR' : List world -> lstateT.{g} «Σ» × lstateT.{g} «Σ» -> Prop}
    (LER : RR <2= RR') :
    ∀ (w0 : List world) (ps pt : Bool) (wcur : List world)
      (src : lsim_state.{g} «Σ» (Any.t.{g}))
      (tgt : lsim_state.{g} «Σ» (Any.t.{g})),
      lsim.{g,w} (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) RR w0 ps pt wcur src tgt ->
      lsim.{g,w} (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) RR' w0 ps pt wcur src tgt := by
  intro w0 ps pt wcur src tgt h
  unfold lsim at h ⊢
  let gf : lsim_rel.{g,w,g+1,g+1} «Σ» world ->
      lsim_rel.{g,w,g+1,g+1} «Σ» world :=
    _lsim.{g,w,g+1,g+1}
      (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)
  let l : lsim_rel.{g,w,g+1,g+1} «Σ» world :=
    fun R_src R_tgt RR0 ps pt w src tgt =>
      ∃ hsrc : R_src = Any.t.{g},
        ∃ htgt : R_tgt = Any.t.{g}, ∃ wbase,
        HEq RR0 (final_rel.{g,w} (lw := lw) (my_tid := my_tid) RR' wbase) ∧
          paco8 gf Bot8 (Any.t.{g}) (Any.t.{g})
            (final_rel.{g,w} (lw := lw) (my_tid := my_tid) RR wbase)
            ps pt w
            (cast (congrArg (lsim_state.{g} «Σ») hsrc) src)
            (cast (congrArg (lsim_state.{g} «Σ») htgt) tgt)
  refine paco8_acc gf l Bot8 ?_ (Any.t.{g}) (Any.t.{g})
    (final_rel.{g,w} (lw := lw) (my_tid := my_tid) RR' w0) ps pt wcur src tgt ?_
  · intro rr _ CIH R_src R_tgt RR0 ps pt w src tgt hl
    rcases hl with ⟨hsrc, htgt, wbase, hRR0, hpaco⟩
    cases hsrc
    cases htgt
    cases hRR0
    have step_mon :
        gf (upaco8 gf Bot8) (Any.t.{g}) (Any.t.{g})
          (final_rel.{g,w} (lw := lw) (my_tid := my_tid) RR wbase) <5=
        gf (upaco8 gf rr) (Any.t.{g}) (Any.t.{g})
          (final_rel.{g,w} (lw := lw) (my_tid := my_tid) RR' wbase) := by
      intro ps pt w src tgt hstep
      refine lsim_tarski (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) (upaco8 gf Bot8)
        (final_rel.{g,w} (lw := lw) (my_tid := my_tid) RR wbase)
        (gf (upaco8 gf rr) (Any.t.{g}) (Any.t.{g})
          (final_rel.{g,w} (lw := lw) (my_tid := my_tid) RR' wbase)) ?_
        ps pt w src tgt hstep
      intro ps pt w src tgt hdef
      apply _lsim._lsim_intro
      cases hdef with
      | lsim_ret ps pt w w1 st_src st_tgt v_src v_tgt WLE «RET» =>
          apply lsim_def.lsim_ret (w0 := w1)
          · exact WLE
          · rcases «RET» with ⟨Hmine, HRR, Hret⟩
            exact ⟨Hmine, LER w1 (st_src, st_tgt) HRR, Hret⟩
      | lsim_progress w w1 st_src st_tgt i_src i_tgt WLE SIM =>
          apply lsim_def.lsim_progress (w0 := w1)
          · exact WLE
          · cases SIM with
            | inl hp =>
                exact Or.inr (CIH (Any.t.{g}) (Any.t.{g})
                  (final_rel.{g,w} (lw := lw) (my_tid := my_tid) RR' wbase)
                  false false w1 (st_src, i_src) (st_tgt, i_tgt)
                  ⟨rfl, rfl, wbase, HEq.rfl, hp⟩)
            | inr hbot => exact False.elim hbot
      | lsim_call ps pt w w1 st_src st_tgt fn varg k_src k_tgt WLE WF K =>
          apply lsim_def.lsim_call (w0 := w1)
          · exact WLE
          · exact WF
          · intro w2 vret st_src0 st_tgt0 hmine hwf
            exact K w2 vret st_src0 st_tgt0 hmine hwf
      | lsim_io ps pt w st_src st_tgt O I fn varg k_src k_tgt K =>
          apply lsim_def.lsim_io
          intro vret
          exact K vret
      | lsim_inline_src ps pt w st_src st_tgt f fn varg k_src i_tgt FUN K =>
          apply lsim_def.lsim_inline_src (f := f)
          · exact FUN
          · exact K
      | lsim_inline_tgt ps pt w st_src st_tgt f fn varg i_src k_tgt FUN K =>
          apply lsim_def.lsim_inline_tgt (f := f)
          · exact FUN
          · exact K
      | lsim_tau_src ps pt w st_src st_tgt i_src i_tgt K =>
          apply lsim_def.lsim_tau_src
          exact K
      | lsim_tau_tgt ps pt w st_src st_tgt i_src i_tgt K =>
          apply lsim_def.lsim_tau_tgt
          exact K
      | lsim_choose_src ps pt w st_src st_tgt X x k_src i_tgt K =>
          apply lsim_def.lsim_choose_src (x := x)
          exact K
      | lsim_choose_tgt ps pt w st_src st_tgt X i_src k_tgt K =>
          apply lsim_def.lsim_choose_tgt
          intro x
          exact K x
      | lsim_take_src ps pt w st_src st_tgt X k_src i_tgt K =>
          apply lsim_def.lsim_take_src
          intro x
          exact K x
      | lsim_take_tgt ps pt w st_src st_tgt X x i_src k_tgt K =>
          apply lsim_def.lsim_take_tgt (x := x)
          exact K
      | lsim_supdate_src ps pt w st_src st_tgt X k_src i_tgt run K =>
          apply lsim_def.lsim_supdate_src
          exact K
      | lsim_supdate_tgt ps pt w st_src st_tgt X i_src k_tgt run K =>
          apply lsim_def.lsim_supdate_tgt
          exact K
      | lsim_spawn ps pt w st_src st_tgt fn varg k_src k_tgt K =>
          apply lsim_def.lsim_spawn
          intro tid
          exact K tid
      | lsim_yield ps pt w w1 st_src st_tgt tid k_src k_tgt WLE WF K =>
          apply lsim_def.lsim_yield (w0 := w1)
          · exact WLE
          · exact WF
          · intro w2 st_src0 st_tgt0 hmine hwf
            exact K w2 st_src0 st_tgt0 hmine hwf
      | lsim_gettid ps pt w st_src st_tgt k_src k_tgt K =>
          apply lsim_def.lsim_gettid
          intro tid
          exact K tid
      | lsim_call_none ps pt w st_src st_tgt fn varg k_src i_tgt FUN =>
          apply lsim_def.lsim_call_none
          exact FUN
      | lsim_spawn_none ps pt w st_src st_tgt fn varg k_src i_tgt FUN =>
          apply lsim_def.lsim_spawn_none
          exact FUN
    pstep
    exact step_mon ps pt w src tgt (by
      punfold hpaco
      exact hpaco)
  · exact ⟨rfl, rfl, w0, HEq.rfl, h⟩

@[rocq_alias lsim_indC]
def lsim_indC
    (lsim : lsim_rel.{g,w,r_src,r_tgt} «Σ» world)
    {R_src : Type r_src} {R_tgt : Type r_tgt}
    (RR : List world -> lstateT.{g} «Σ» -> lstateT.{g} «Σ» -> R_src -> R_tgt -> Prop) :
    lsim_rel5.{g} «Σ» world R_src R_tgt :=
  lsim_def (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)
    Bot8 RR (lsim R_src R_tgt RR)

@[rocq_alias lsim_indC_mon]
theorem lsim_indC_mon :
    Monotone8 (lsim_indC (fl_src := fl_src) (fl_tgt := fl_tgt)
      (lw := lw) (my_tid := my_tid)) := by
  intro R_src R_tgt RR ps pt w src tgt r r' h le
  exact lsim_def_mon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) Bot8 Bot8 RR
    (r R_src R_tgt RR) (r' R_src R_tgt RR)
    (fun _ _ _ _ _ _ _ _ hbot => False.elim hbot)
    (fun ps pt w src tgt hr => le R_src R_tgt RR ps pt w src tgt hr)
    ps pt w src tgt h

@[rocq_alias lsim_indC_spec]
theorem lsim_indC_spec :
    (lsim_indC (fl_src := fl_src) (fl_tgt := fl_tgt)
      (lw := lw) (my_tid := my_tid)) <9=
    gupaco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      (cpn8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))) := by
  apply wrespect8_uclo
  · exact lsim_mon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)
  · refine ⟨lsim_indC_mon (fl_src := fl_src) (fl_tgt := fl_tgt)
      (lw := lw) (my_tid := my_tid), ?_⟩
    intro l r LER GF R_src R_tgt RR ps pt w src tgt h
    let clo :=
      lsim_indC (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid)
    have base_le : r <8= rclo8 clo r := by
      intro R_src R_tgt RR ps pt w src tgt hr
      exact rclo8.base hr
    have lift : l <8= (fun R_src R_tgt RR ps pt w src tgt =>
        _lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid)
          (rclo8 clo r) RR ps pt w src tgt) := by
      intro R_src R_tgt RR ps pt w src tgt hl
      exact lsim_mon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)
        R_src R_tgt RR ps pt w src tgt r (rclo8 clo r)
        (GF R_src R_tgt RR ps pt w src tgt hl) base_le
    unfold lsim_indC at h
    apply _lsim._lsim_intro
    cases h with
    | lsim_ret ps pt w w0 st_src st_tgt v_src v_tgt WLE «RET» =>
        apply lsim_def.lsim_ret (w0 := w0)
        · exact WLE
        · exact «RET»
    | lsim_call ps pt w w0 st_src st_tgt fn varg k_src k_tgt WLE WF K =>
        apply lsim_def.lsim_call (w0 := w0)
        · exact WLE
        · exact WF
        · intro w1 vret st_src0 st_tgt0 hmine hwf
          exact lift _ _ _ _ _ _ _ _ (K w1 vret st_src0 st_tgt0 hmine hwf)
    | lsim_io ps pt w st_src st_tgt O I fn varg k_src k_tgt K =>
        apply lsim_def.lsim_io
        intro vret
        exact lift _ _ _ _ _ _ _ _ (K vret)
    | lsim_inline_src ps pt w st_src st_tgt f fn varg k_src i_tgt FUN K =>
        apply lsim_def.lsim_inline_src (f := f)
        · exact FUN
        · exact lift _ _ _ _ _ _ _ _ K
    | lsim_inline_tgt ps pt w st_src st_tgt f fn varg i_src k_tgt FUN K =>
        apply lsim_def.lsim_inline_tgt (f := f)
        · exact FUN
        · exact lift _ _ _ _ _ _ _ _ K
    | lsim_tau_src ps pt w st_src st_tgt i_src i_tgt K =>
        apply lsim_def.lsim_tau_src
        exact lift _ _ _ _ _ _ _ _ K
    | lsim_tau_tgt ps pt w st_src st_tgt i_src i_tgt K =>
        apply lsim_def.lsim_tau_tgt
        exact lift _ _ _ _ _ _ _ _ K
    | lsim_choose_src ps pt w st_src st_tgt X x k_src i_tgt K =>
        apply lsim_def.lsim_choose_src (x := x)
        exact lift _ _ _ _ _ _ _ _ K
    | lsim_choose_tgt ps pt w st_src st_tgt X i_src k_tgt K =>
        apply lsim_def.lsim_choose_tgt
        intro x
        exact lift _ _ _ _ _ _ _ _ (K x)
    | lsim_take_src ps pt w st_src st_tgt X k_src i_tgt K =>
        apply lsim_def.lsim_take_src
        intro x
        exact lift _ _ _ _ _ _ _ _ (K x)
    | lsim_take_tgt ps pt w st_src st_tgt X x i_src k_tgt K =>
        apply lsim_def.lsim_take_tgt (x := x)
        exact lift _ _ _ _ _ _ _ _ K
    | lsim_supdate_src ps pt w st_src st_tgt X k_src i_tgt run K =>
        apply lsim_def.lsim_supdate_src
        exact lift _ _ _ _ _ _ _ _ K
    | lsim_supdate_tgt ps pt w st_src st_tgt X i_src k_tgt run K =>
        apply lsim_def.lsim_supdate_tgt
        exact lift _ _ _ _ _ _ _ _ K
    | lsim_spawn ps pt w st_src st_tgt fn varg k_src k_tgt K =>
        apply lsim_def.lsim_spawn
        intro tid
        exact lift _ _ _ _ _ _ _ _ (K tid)
    | lsim_yield ps pt w w0 st_src st_tgt tid k_src k_tgt WLE WF K =>
        apply lsim_def.lsim_yield (w0 := w0)
        · exact WLE
        · exact WF
        · intro w1 st_src0 st_tgt0 hmine hwf
          exact lift _ _ _ _ _ _ _ _ (K w1 st_src0 st_tgt0 hmine hwf)
    | lsim_gettid ps pt w st_src st_tgt k_src k_tgt K =>
        apply lsim_def.lsim_gettid
        intro tid
        exact lift _ _ _ _ _ _ _ _ (K tid)
    | lsim_call_none ps pt w st_src st_tgt fn varg k_src i_tgt FUN =>
        apply lsim_def.lsim_call_none
        exact FUN
    | lsim_spawn_none ps pt w st_src st_tgt fn varg k_src i_tgt FUN =>
        apply lsim_def.lsim_spawn_none
        exact FUN
    | lsim_progress w w0 st_src st_tgt i_src i_tgt WLE SIM =>
        cases SIM

@[rocq_alias lsimC]
def lsimC
    (r grel : lsim_rel.{g,w,r_src,r_tgt} «Σ» world)
    {R_src : Type r_src} {R_tgt : Type r_tgt}
    (RR : List world -> lstateT.{g} «Σ» -> lstateT.{g} «Σ» -> R_src -> R_tgt -> Prop) :
    lsim_rel5.{g} «Σ» world R_src R_tgt :=
  lsim_def (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)
    Bot8 RR (r R_src R_tgt RR)

@[rocq_alias lsimC_spec_aux]
theorem lsimC_spec_aux :
    (lsimC (fl_src := fl_src) (fl_tgt := fl_tgt)
      (lw := lw) (my_tid := my_tid)) <10=
    gpaco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      (cpn8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))) := by
  intro r grel R_src R_tgt RR ps pt w src tgt h
  unfold lsimC at h
  cases h with
  | lsim_ret ps pt w w0 st_src st_tgt v_src v_tgt WLE «RET» =>
      gstep
  | lsim_call ps pt w w0 st_src st_tgt fn varg k_src k_tgt WLE WF K =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_call (w0 := w0)
      · exact WLE
      · exact WF
      · intro w1 vret st_src0 st_tgt0 hmine hwf
        gbase
        exact K w1 vret st_src0 st_tgt0 hmine hwf
  | lsim_io ps pt w st_src st_tgt O I fn varg k_src k_tgt K =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_io
      intro vret
      gbase
      exact K vret
  | lsim_inline_src ps pt w st_src st_tgt f fn varg k_src i_tgt FUN K =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_inline_src (f := f)
      · exact FUN
      · gbase
        exact K
  | lsim_inline_tgt ps pt w st_src st_tgt f fn varg i_src k_tgt FUN K =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_inline_tgt (f := f)
      · exact FUN
      · gbase
        exact K
  | lsim_tau_src ps pt w st_src st_tgt i_src i_tgt K =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_tau_src
      gbase
      exact K
  | lsim_tau_tgt ps pt w st_src st_tgt i_src i_tgt K =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_tau_tgt
      gbase
      exact K
  | lsim_choose_src ps pt w st_src st_tgt X x k_src i_tgt K =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_choose_src (x := x)
      gbase
      exact K
  | lsim_choose_tgt ps pt w st_src st_tgt X i_src k_tgt K =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_choose_tgt
      intro x
      gbase
      exact K x
  | lsim_take_src ps pt w st_src st_tgt X k_src i_tgt K =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_take_src
      intro x
      gbase
      exact K x
  | lsim_take_tgt ps pt w st_src st_tgt X x i_src k_tgt K =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_take_tgt (x := x)
      gbase
      exact K
  | lsim_supdate_src ps pt w st_src st_tgt X k_src i_tgt run K =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_supdate_src
      gbase
      exact K
  | lsim_supdate_tgt ps pt w st_src st_tgt X i_src k_tgt run K =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_supdate_tgt
      gbase
      exact K
  | lsim_spawn ps pt w st_src st_tgt fn varg k_src k_tgt K =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_spawn
      intro tid
      gbase
      exact K tid
  | lsim_yield ps pt w w0 st_src st_tgt tid k_src k_tgt WLE WF K =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_yield (w0 := w0)
      · exact WLE
      · exact WF
      · intro w1 st_src0 st_tgt0 hmine hwf
        gbase
        exact K w1 st_src0 st_tgt0 hmine hwf
  | lsim_gettid ps pt w st_src st_tgt k_src k_tgt K =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_gettid
      intro tid
      gbase
      exact K tid
  | lsim_call_none ps pt w st_src st_tgt fn varg k_src i_tgt FUN =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_call_none
      exact FUN
  | lsim_spawn_none ps pt w st_src st_tgt fn varg k_src i_tgt FUN =>
      guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      apply lsim_def.lsim_spawn_none
      exact FUN
  | lsim_progress w w0 st_src st_tgt i_src i_tgt WLE SIM =>
      cases SIM

@[rocq_alias lsimC_spec]
theorem lsimC_spec (r grel : lsim_rel.{g,w,r_src,r_tgt} «Σ» world) :
    (fun R_src R_tgt RR ps pt w src tgt =>
      lsimC (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid)
        (gpaco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
            (lw := lw) (my_tid := my_tid))
          (cpn8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
            (lw := lw) (my_tid := my_tid))) r grel)
        (gpaco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
            (lw := lw) (my_tid := my_tid))
          (cpn8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
            (lw := lw) (my_tid := my_tid))) grel grel)
        RR ps pt w src tgt) <8=
    gpaco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      (cpn8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))) r grel := by
  intro R_src R_tgt RR ps pt w src tgt h
  let gf : lsim_rel.{g,w,r_src,r_tgt} «Σ» world ->
      lsim_rel.{g,w,r_src,r_tgt} «Σ» world :=
    _lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
      (lw := lw) (my_tid := my_tid)
  let clo : lsim_rel.{g,w,r_src,r_tgt} «Σ» world ->
      lsim_rel.{g,w,r_src,r_tgt} «Σ» world :=
    cpn8 gf
  apply gpaco8_gpaco (gf := gf) (clo := clo) (r := r) (rg := grel)
  · exact lsim_mon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)
  · have haux :
        gpaco8 gf clo (gpaco8 gf clo r grel) (gpaco8 gf clo grel grel)
          R_src R_tgt RR ps pt w src tgt := by
      exact lsimC_spec_aux (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid)
        (gpaco8 gf clo r grel) (gpaco8 gf clo grel grel)
        R_src R_tgt RR ps pt w src tgt h
    exact gpaco8_mon (gf := gf) (clo := clo)
      (r := gpaco8 gf clo r grel) (r' := gpaco8 gf clo r grel)
      (rg := gpaco8 gf clo grel grel) (rg' := gupaco8 gf clo (grel ∪₈ r))
      haux (fun R_src R_tgt RR ps pt w src tgt hp => hp) (by
        intro R_src R_tgt RR ps pt w src tgt hg
        exact gupaco8_mon (gf := gf) (clo := clo) hg
          (fun R_src R_tgt RR ps pt w src tgt hr => Or.inl hr))

@[rocq_alias lsim_progress_flag]
theorem lsim_progress_flag
    {R0 : Type r_src} {R1 : Type r_tgt}
    (RR : List world -> lstateT.{g} «Σ» -> lstateT.{g} «Σ» -> R0 -> R1 -> Prop)
    (w : List world) (r grel : lsim_rel.{g,w,r_src,r_tgt} «Σ» world)
    (st_src : lsim_state.{g} «Σ» R0)
    (st_tgt : lsim_state.{g} «Σ» R1)
    (SIM : gpaco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid))
      (cpn8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)))
      grel grel R0 R1 RR false false w st_src st_tgt) :
    gpaco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid))
      (cpn8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)))
      r grel R0 R1 RR true true w st_src st_tgt := by
  gstep
  apply _lsim._lsim_intro
  rcases st_src with ⟨st_src, i_src⟩
  rcases st_tgt with ⟨st_tgt, i_tgt⟩
  apply lsim_def.lsim_progress (w0 := w)
  · exact le_others_refl_lsim (lw := lw) (my_tid := my_tid) w
  · exact SIM

@[rocq_alias lsim_flag_mon]
theorem lsim_flag_mon
    (lsim : lsim_rel.{g,w,r_src,r_tgt} «Σ» world)
    {R_src : Type r_src} {R_tgt : Type r_tgt}
    (RR : List world -> lstateT.{g} «Σ» -> lstateT.{g} «Σ» -> R_src -> R_tgt -> Prop)
    (ps0 pt0 ps1 pt1 : Bool) (w : List world)
    (st_src : lsim_state.{g} «Σ» R_src)
    (st_tgt : lsim_state.{g} «Σ» R_tgt)
    (SIM : _lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) lsim RR ps0 pt0 w st_src st_tgt)
    (SRC : ps0 = true -> ps1 = true)
    (TGT : pt0 = true -> pt1 = true) :
    _lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) lsim RR ps1 pt1 w st_src st_tgt := by
  have H := lsim_tarski (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) lsim RR
    (fun ps pt w src tgt => forall ps1 pt1,
      (ps = true -> ps1 = true) -> (pt = true -> pt1 = true) ->
      _lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) lsim RR ps1 pt1 w src tgt) (by
      intro ps pt w src tgt hdef ps1 pt1 SRC TGT
      apply _lsim._lsim_intro
      cases hdef with
      | lsim_ret ps pt w w0 st_src st_tgt v_src v_tgt WLE «RET» =>
          apply lsim_def.lsim_ret (w0 := w0)
          · exact WLE
          · exact «RET»
      | lsim_call ps pt w w0 st_src st_tgt fn varg k_src k_tgt WLE WF K =>
          apply lsim_def.lsim_call (w0 := w0)
          · exact WLE
          · exact WF
          · intro w1 vret st_src0 st_tgt0 hmine hwf
            exact K w1 vret st_src0 st_tgt0 hmine hwf true true
              (fun _ => rfl) (fun _ => rfl)
      | lsim_io ps pt w st_src st_tgt O I fn varg k_src k_tgt K =>
          apply lsim_def.lsim_io
          intro vret
          exact K vret true true (fun _ => rfl) (fun _ => rfl)
      | lsim_inline_src ps pt w st_src st_tgt f fn varg k_src i_tgt FUN K =>
          apply lsim_def.lsim_inline_src (f := f)
          · exact FUN
          · exact K true pt1 (fun _ => rfl) TGT
      | lsim_inline_tgt ps pt w st_src st_tgt f fn varg i_src k_tgt FUN K =>
          apply lsim_def.lsim_inline_tgt (f := f)
          · exact FUN
          · exact K ps1 true SRC (fun _ => rfl)
      | lsim_tau_src ps pt w st_src st_tgt i_src i_tgt K =>
          apply lsim_def.lsim_tau_src
          exact K true pt1 (fun _ => rfl) TGT
      | lsim_tau_tgt ps pt w st_src st_tgt i_src i_tgt K =>
          apply lsim_def.lsim_tau_tgt
          exact K ps1 true SRC (fun _ => rfl)
      | lsim_choose_src ps pt w st_src st_tgt X x k_src i_tgt K =>
          apply lsim_def.lsim_choose_src (x := x)
          exact K true pt1 (fun _ => rfl) TGT
      | lsim_choose_tgt ps pt w st_src st_tgt X i_src k_tgt K =>
          apply lsim_def.lsim_choose_tgt
          intro x
          exact K x ps1 true SRC (fun _ => rfl)
      | lsim_take_src ps pt w st_src st_tgt X k_src i_tgt K =>
          apply lsim_def.lsim_take_src
          intro x
          exact K x true pt1 (fun _ => rfl) TGT
      | lsim_take_tgt ps pt w st_src st_tgt X x i_src k_tgt K =>
          apply lsim_def.lsim_take_tgt (x := x)
          exact K ps1 true SRC (fun _ => rfl)
      | lsim_supdate_src ps pt w st_src st_tgt X k_src i_tgt run K =>
          apply lsim_def.lsim_supdate_src
          exact K true pt1 (fun _ => rfl) TGT
      | lsim_supdate_tgt ps pt w st_src st_tgt X i_src k_tgt run K =>
          apply lsim_def.lsim_supdate_tgt
          exact K ps1 true SRC (fun _ => rfl)
      | lsim_spawn ps pt w st_src st_tgt fn varg k_src k_tgt K =>
          apply lsim_def.lsim_spawn
          intro tid
          exact K tid true true (fun _ => rfl) (fun _ => rfl)
      | lsim_yield ps pt w w0 st_src st_tgt tid k_src k_tgt WLE WF K =>
          apply lsim_def.lsim_yield (w0 := w0)
          · exact WLE
          · exact WF
          · intro w1 st_src0 st_tgt0 hmine hwf
            exact K w1 st_src0 st_tgt0 hmine hwf true true
              (fun _ => rfl) (fun _ => rfl)
      | lsim_gettid ps pt w st_src st_tgt k_src k_tgt K =>
          apply lsim_def.lsim_gettid
          intro tid
          exact K tid true true (fun _ => rfl) (fun _ => rfl)
      | lsim_call_none ps pt w st_src st_tgt fn varg k_src i_tgt FUN =>
          apply lsim_def.lsim_call_none
          exact FUN
      | lsim_spawn_none ps pt w st_src st_tgt fn varg k_src i_tgt FUN =>
          apply lsim_def.lsim_spawn_none
          exact FUN
      | lsim_progress w w0 st_src st_tgt i_src i_tgt WLE SIM0 =>
          have hsrc : ps1 = true := SRC rfl
          have htgt : pt1 = true := TGT rfl
          subst ps1
          subst pt1
          apply lsim_def.lsim_progress (w0 := w0)
          · exact WLE
          · exact SIM0)
  exact H ps0 pt0 w st_src st_tgt SIM ps1 pt1 SRC TGT

@[rocq_alias lflagC]
inductive lflagC
    (r : lsim_rel.{g,w,r_src,r_tgt} «Σ» world)
    {R_src : Type r_src} {R_tgt : Type r_tgt}
    (RR : List world -> lstateT.{g} «Σ» -> lstateT.{g} «Σ» -> R_src -> R_tgt -> Prop) :
    lsim_rel5.{g} «Σ» world R_src R_tgt where
  | lflagC_intro
      (ps0 ps1 pt0 pt1 : Bool) (w0 w1 : List world)
      (st_src : lsim_state.{g} «Σ» R_src)
      (st_tgt : lsim_state.{g} «Σ» R_tgt)
      (SIM : r R_src R_tgt RR ps0 pt0 w0 st_src st_tgt)
      (WLE : le_others lw my_tid w1 w0)
      (SRC : ps0 = true -> ps1 = true)
      (TGT : pt0 = true -> pt1 = true) :
      lflagC r RR ps1 pt1 w1 st_src st_tgt

@[rocq_alias lflagC_mon]
theorem lflagC_mon
    (r1 r2 : lsim_rel.{g,w,r_src,r_tgt} «Σ» world)
    (LE : r1 <8= r2) :
    (fun R_src R_tgt RR => lflagC (lw := lw) (my_tid := my_tid) r1 (R_src := R_src)
      (R_tgt := R_tgt) RR) <8=
    (fun R_src R_tgt RR => lflagC (lw := lw) (my_tid := my_tid) r2 (R_src := R_src)
      (R_tgt := R_tgt) RR) := by
  intro R_src R_tgt RR ps pt w st_src st_tgt h
  cases h with
  | lflagC_intro ps0 ps1 pt0 pt1 w0 w1 st_src st_tgt SIM WLE SRC TGT =>
      exact lflagC.lflagC_intro ps0 ps pt0 pt w0 w st_src st_tgt
        (LE R_src R_tgt RR ps0 pt0 w0 st_src st_tgt SIM) WLE SRC TGT

@[rocq_alias lflagC_spec]
theorem lflagC_spec :
    (fun r R_src R_tgt RR ps pt w st_src st_tgt =>
      lflagC (lw := lw) (my_tid := my_tid) r (R_src := R_src) (R_tgt := R_tgt)
        RR ps pt w st_src st_tgt) <9=
    gupaco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      (cpn8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))) := by
  apply wrespect8_uclo
  · exact lsim_mon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)
  · refine ⟨?_, ?_⟩
    · intro R_src R_tgt RR ps pt w st_src st_tgt r1 r2 h LE
      exact lflagC_mon (lw := lw) (my_tid := my_tid) r1 r2 LE
        R_src R_tgt RR ps pt w st_src st_tgt h
    · intro l r LER GF R_src R_tgt RR ps pt w st_src st_tgt h
      let clo := fun r R_src R_tgt RR ps pt w st_src st_tgt =>
        lflagC («Σ» := «Σ») (lw := lw) (my_tid := my_tid) r
          (R_src := R_src) (R_tgt := R_tgt)
          RR ps pt w st_src st_tgt
      have base_le : r <8= rclo8 clo r := by
        intro R_src R_tgt RR ps pt w st_src st_tgt hr
        exact rclo8.base hr
      cases h with
      | lflagC_intro ps0 ps1 pt0 pt1 w0 w1 st_src st_tgt SIM WLE SRC TGT =>
          have sim_gf :
              _lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) r RR
                ps0 pt0 w0 st_src st_tgt :=
            GF R_src R_tgt RR ps0 pt0 w0 st_src st_tgt SIM
          have sim_clo :
              _lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) (rclo8 clo r) RR
                ps0 pt0 w0 st_src st_tgt :=
            lsim_mon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)
              R_src R_tgt RR ps0 pt0 w0 st_src st_tgt r (rclo8 clo r)
              sim_gf base_le
          have sim_w :
              _lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) (rclo8 clo r) RR
                ps0 pt0 w st_src st_tgt :=
            lsim_wmon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) (self := rclo8 clo r)
              RR w w0 ps0 pt0 st_src st_tgt sim_clo WLE
          exact lsim_flag_mon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) (lsim := rclo8 clo r)
            RR ps0 pt0 ps pt w st_src st_tgt sim_w SRC TGT

@[rocq_alias lsim_flag_down]
theorem lsim_flag_down
    {R0 : Type r_src} {R1 : Type r_tgt}
    (RR : List world -> lstateT.{g} «Σ» -> lstateT.{g} «Σ» -> R0 -> R1 -> Prop)
    (r grel : lsim_rel.{g,w,r_src,r_tgt} «Σ» world)
    (w : List world)
    (st_src : lsim_state.{g} «Σ» R0)
    (st_tgt : lsim_state.{g} «Σ» R1)
    (ps pt : Bool)
    (SIM : gpaco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      (cpn8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid)))
      r grel R0 R1 RR false false w st_src st_tgt) :
    gpaco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      (cpn8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid)))
      r grel R0 R1 RR ps pt w st_src st_tgt := by
  guclo (lflagC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
    (lw := lw) (my_tid := my_tid))
  exact lflagC.lflagC_intro false ps false pt w w st_src st_tgt SIM
    (le_others_refl_lsim (lw := lw) (my_tid := my_tid) w)
    (by intro h; cases h)
    (by intro h; cases h)

@[rocq_alias lsim_bot_flag_up]
theorem lsim_bot_flag_up
    (w0 w : List world)
    (st_src : lsim_state.{g} «Σ» (Any.t.{g}))
    (st_tgt : lsim_state.{g} «Σ» (Any.t.{g}))
    (ps pt : Bool)
    (SIM : paco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      Bot8 (Any.t.{g}) (Any.t.{g})
      (final_rel (lw := lw) (my_tid := my_tid) wf w0)
      true true w st_src st_tgt) :
    paco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      Bot8 (Any.t.{g}) (Any.t.{g})
      (final_rel (lw := lw) (my_tid := my_tid) wf w0)
      ps pt w st_src st_tgt := by
  let gf : lsim_rel.{g,w,g+1,g+1} «Σ» world ->
      lsim_rel.{g,w,g+1,g+1} «Σ» world :=
    _lsim.{g,w,g+1,g+1}
      (fl_src := fl_src) (fl_tgt := fl_tgt)
      (lw := lw) (my_tid := my_tid)
  let RR := final_rel (lw := lw) (my_tid := my_tid) wf w0
  let P : lsim_rel5.{g} «Σ» world
      (Any.t.{g}) (Any.t.{g}) :=
    fun _ _ w st_src st_tgt =>
      ∀ ps pt, gpaco8 gf (cpn8 gf) Bot8 Bot8
        (Any.t.{g}) (Any.t.{g})
        RR ps pt w st_src st_tgt
  have H : paco8 gf Bot8 (Any.t.{g}) (Any.t.{g})
      RR <5= P := by
    refine lsim_ind (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) RR P ?_
    intro ps0 pt0 w st_src st_tgt hdef ps pt
    cases hdef with
    | lsim_ret ps0 pt0 w w1 st_src0 st_tgt0 v_src v_tgt WLE «RET» =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_ret (w0 := w1)
        · exact WLE
        · exact «RET»
    | lsim_call ps0 pt0 w w1 st_src0 st_tgt0 fn varg k_src k_tgt WLE WF K =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_call (w0 := w1)
        · exact WLE
        · exact WF
        · intro w2 vret st_src1 st_tgt1 hmine hwf
          exact (K w2 vret st_src1 st_tgt1 hmine hwf).2 true true
    | lsim_io ps0 pt0 w st_src0 st_tgt0 O I fn varg k_src k_tgt K =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_io
        intro vret
        exact (K vret).2 true true
    | lsim_inline_src ps0 pt0 w st_src0 st_tgt0 f fn varg k_src i_tgt FUN K =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_inline_src (f := f)
        · exact FUN
        · exact K.2 true pt
    | lsim_inline_tgt ps0 pt0 w st_src0 st_tgt0 f fn varg i_src k_tgt FUN K =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_inline_tgt (f := f)
        · exact FUN
        · exact K.2 ps true
    | lsim_tau_src ps0 pt0 w st_src0 st_tgt0 i_src i_tgt K =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_tau_src
        exact K.2 true pt
    | lsim_tau_tgt ps0 pt0 w st_src0 st_tgt0 i_src i_tgt K =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_tau_tgt
        exact K.2 ps true
    | lsim_choose_src ps0 pt0 w st_src0 st_tgt0 X x k_src i_tgt K =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_choose_src (x := x)
        exact K.2 true pt
    | lsim_choose_tgt ps0 pt0 w st_src0 st_tgt0 X i_src k_tgt K =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_choose_tgt
        intro x
        exact (K x).2 ps true
    | lsim_take_src ps0 pt0 w st_src0 st_tgt0 X k_src i_tgt K =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_take_src
        intro x
        exact (K x).2 true pt
    | lsim_take_tgt ps0 pt0 w st_src0 st_tgt0 X x i_src k_tgt K =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_take_tgt (x := x)
        exact K.2 ps true
    | lsim_supdate_src ps0 pt0 w st_src0 st_tgt0 X k_src i_tgt run K =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_supdate_src
        exact K.2 true pt
    | lsim_supdate_tgt ps0 pt0 w st_src0 st_tgt0 X i_src k_tgt run K =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_supdate_tgt
        exact K.2 ps true
    | lsim_spawn ps0 pt0 w st_src0 st_tgt0 fn varg k_src k_tgt K =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_spawn
        intro tid
        exact (K tid).2 true true
    | lsim_yield ps0 pt0 w w1 st_src0 st_tgt0 tid k_src k_tgt WLE WF K =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_yield (w0 := w1)
        · exact WLE
        · exact WF
        · intro w2 st_src1 st_tgt1 hmine hwf
          exact (K w2 st_src1 st_tgt1 hmine hwf).2 true true
    | lsim_gettid ps0 pt0 w st_src0 st_tgt0 k_src k_tgt K =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_gettid
        intro tid
        exact (K tid).2 true true
    | lsim_call_none ps0 pt0 w st_src0 st_tgt0 fn varg k_src i_tgt FUN =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_call_none
        exact FUN
    | lsim_spawn_none ps0 pt0 w st_src0 st_tgt0 fn varg k_src i_tgt FUN =>
        guclo (lsim_indC_spec (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        apply lsim_def.lsim_spawn_none
        exact FUN
    | lsim_progress w w1 st_src0 st_tgt0 i_src i_tgt WLE SIM0 =>
        apply lsim_flag_down (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) RR Bot8 Bot8 w
          (st_src0, i_src) (st_tgt0, i_tgt) ps pt
        gfinal
        right
        have hstep0 : gf (upaco8 gf Bot8)
            (Any.t.{g}) (Any.t.{g}) RR false false w1
            (st_src0, i_src) (st_tgt0, i_tgt) :=
          paco8_unfold gf
            (lsim_mon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid))
            Bot8 (Any.t.{g}) (Any.t.{g}) RR false false w1
            (st_src0, i_src) (st_tgt0, i_tgt) SIM0
        have hstepw : gf (upaco8 gf Bot8)
            (Any.t.{g}) (Any.t.{g}) RR false false w
            (st_src0, i_src) (st_tgt0, i_tgt) :=
          lsim_wmon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) (self := upaco8 gf Bot8)
            RR w w1 false false (st_src0, i_src) (st_tgt0, i_tgt) hstep0 WLE
        exact paco8_fold gf Bot8
          (Any.t.{g}) (Any.t.{g}) RR false false w
          (st_src0, i_src) (st_tgt0, i_tgt) hstepw
  ginit

@[rocq_alias lbindR]
inductive lbindR
    (r s : lsim_rel.{g,w,r_src,r_tgt} «Σ» world) :
    lsim_rel.{g,w,r_src,r_tgt} «Σ» world where
  | lbindR_intro
      (ps pt : Bool) (w : List world)
      {R_src : Type r_src} {R_tgt : Type r_tgt}
      (RR : List world -> lstateT.{g} «Σ» -> lstateT.{g} «Σ» -> R_src -> R_tgt -> Prop)
      (st_src : lstateT.{g} «Σ») (st_tgt : lstateT.{g} «Σ»)
      (i_src : itree (lmodE.{g} «Σ») R_src)
      (i_tgt : itree (lmodE.{g} «Σ») R_tgt)
      {S_src : Type r_src} {S_tgt : Type r_tgt}
      (SS : List world -> lstateT.{g} «Σ» -> lstateT.{g} «Σ» -> S_src -> S_tgt -> Prop)
      (k_src : R_src -> itree (lmodE.{g} «Σ») S_src)
      (k_tgt : R_tgt -> itree (lmodE.{g} «Σ») S_tgt)
      (SIM : r R_src R_tgt RR ps pt w (st_src, i_src) (st_tgt, i_tgt))
      (SIMK : forall w0 st_src0 st_tgt0 vret_src vret_tgt,
        RR w0 st_src0 st_tgt0 vret_src vret_tgt ->
          s S_src S_tgt SS false false w0
            (st_src0, k_src vret_src) (st_tgt0, k_tgt vret_tgt)) :
      lbindR r s S_src S_tgt SS ps pt w
        (st_src, ITree.bind i_src k_src) (st_tgt, ITree.bind i_tgt k_tgt)

@[rocq_alias lbindR_mon]
theorem lbindR_mon
    (r1 r2 s1 s2 : lsim_rel.{g,w,r_src,r_tgt} «Σ» world)
    (LEr : r1 <8= r2) (LEs : s1 <8= s2) :
    lbindR (lw := lw) r1 s1 <8= lbindR (lw := lw) r2 s2 := by
  intro S_src S_tgt SS ps pt w st_src st_tgt h
  cases h with
  | lbindR_intro ps pt w RR st_src st_tgt i_src i_tgt SS k_src k_tgt SIM SIMK =>
      apply lbindR.lbindR_intro (RR := RR)
      · exact LEr _ _ _ _ _ _ _ _ SIM
      · intro w0 st_src0 st_tgt0 vret_src vret_tgt Hret
        exact LEs _ _ _ _ _ _ _ _ (SIMK w0 st_src0 st_tgt0 vret_src vret_tgt Hret)

@[rocq_alias lbindC]
def lbindC (r : lsim_rel.{g,w,r_src,r_tgt} «Σ» world) :
    lsim_rel.{g,w,r_src,r_tgt} «Σ» world :=
  lbindR (lw := lw) r r

@[rocq_alias lbindC_wrespectful]
theorem lbindC_wrespectful :
    wrespectful8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
      (lw := lw) (my_tid := my_tid))
      (lbindC («Σ» := «Σ») (lw := lw)) := by
  let gf :=
    _lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
      (lw := lw) (my_tid := my_tid)
  let clo := lbindC («Σ» := «Σ») (lw := lw)
  refine ⟨?_, ?_⟩
  · intro R_src R_tgt RR ps pt w src tgt r1 r2 h LE
    exact lbindR_mon (lw := lw) r1 r2 r1 r2 LE LE
      R_src R_tgt RR ps pt w src tgt h
  · intro l r LER GF S_src S_tgt SS ps pt w src tgt h
    cases h with
    | lbindR_intro ps pt w RR st_src st_tgt i_src i_tgt SS k_src k_tgt SIM SIMK =>
        have base_le : r <8= rclo8 clo r := by
          intro R_src R_tgt RR ps pt w src tgt hr
          exact rclo8.base hr
        have lift_l : l <8= (fun R_src R_tgt RR ps pt w src tgt =>
            gf (rclo8 clo r) RR ps pt w src tgt) := by
          intro R_src R_tgt RR ps pt w src tgt hl
          exact lsim_mon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)
            R_src R_tgt RR ps pt w src tgt r (rclo8 clo r)
            (GF R_src R_tgt RR ps pt w src tgt hl) base_le
        let P : lsim_rel5.{g} «Σ» world _ _ :=
          fun ps pt w src tgt =>
            gf (rclo8 clo r) SS ps pt w
              (src.1, ITree.bind src.2 k_src) (tgt.1, ITree.bind tgt.2 k_tgt)
        have sim_gf : gf r RR ps pt w (st_src, i_src) (st_tgt, i_tgt) :=
          GF _ _ RR ps pt w (st_src, i_src) (st_tgt, i_tgt) SIM
        refine lsim_tarski (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid) r RR P ?_
          ps pt w (st_src, i_src) (st_tgt, i_tgt) sim_gf
        intro ps0 pt0 w0 src0 tgt0 hdef
        cases hdef with
        | lsim_ret ps0 pt0 w0 w1 st_src0 st_tgt0 v_src v_tgt WLE «RET» =>
            dsimp [P]
            rw [bind_ret_l, bind_ret_l]
            have simk := SIMK w1 st_src0 st_tgt0 v_src v_tgt «RET»
            have simk_clo := lift_l S_src S_tgt SS false false w1
              (st_src0, k_src v_src) (st_tgt0, k_tgt v_tgt) simk
            have simk_w := lsim_wmon (fl_src := fl_src) (fl_tgt := fl_tgt)
              (lw := lw) (my_tid := my_tid)
              (self := rclo8 clo r) SS w0 w1 false false
              (st_src0, k_src v_src) (st_tgt0, k_tgt v_tgt) simk_clo WLE
            exact lsim_flag_mon (fl_src := fl_src) (fl_tgt := fl_tgt)
              (lw := lw) (my_tid := my_tid)
              (lsim := rclo8 clo r) SS false false ps0 pt0 w0
              (st_src0, k_src v_src) (st_tgt0, k_tgt v_tgt) simk_w
              (by intro h; cases h) (by intro h; cases h)
        | lsim_call ps0 pt0 w0 w1 st_src0 st_tgt0 fn varg k_src0 k_tgt0 WLE WF K =>
            dsimp [P]
            simp only [lsim_call_src, lsim_call_tgt, bind_bind]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_call (w0 := w1)
              (k_src := fun vret => ITree.bind (k_src0 vret) k_src)
              (k_tgt := fun vret => ITree.bind (k_tgt0 vret) k_tgt)
            · exact WLE
            · exact WF
            · intro w2 vret st_src1 st_tgt1 hmine hwf
              exact K w2 vret st_src1 st_tgt1 hmine hwf
        | lsim_io ps0 pt0 w0 st_src0 st_tgt0 O I fn varg k_src0 k_tgt0 K =>
            dsimp [P]
            simp only [lsim_io_src, lsim_io_tgt, bind_bind]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_io
              (k_src := fun vret => ITree.bind (k_src0 vret) k_src)
              (k_tgt := fun vret => ITree.bind (k_tgt0 vret) k_tgt)
            intro vret
            exact K vret
        | lsim_inline_src ps0 pt0 w0 st_src0 st_tgt0 f fn varg k_src0 i_tgt FUN K =>
            dsimp [P]
            simp only [lsim_call_src, bind_bind]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_inline_src (f := f)
              (k_src := fun vret => ITree.bind (k_src0 vret) k_src)
              (i_tgt := ITree.bind i_tgt k_tgt)
            · exact FUN
            · dsimp [P] at K
              simpa only [bind_bind, bind_tau] using K
        | lsim_inline_tgt ps0 pt0 w0 st_src0 st_tgt0 f fn varg i_src k_tgt0 FUN K =>
            dsimp [P]
            simp only [lsim_call_tgt, bind_bind]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_inline_tgt (f := f)
              (i_src := ITree.bind i_src k_src)
              (k_tgt := fun vret => ITree.bind (k_tgt0 vret) k_tgt)
            · exact FUN
            · dsimp [P] at K
              simpa only [bind_bind, bind_tau] using K
        | lsim_tau_src ps0 pt0 w0 st_src0 st_tgt0 i_src0 i_tgt0 K =>
            dsimp [P]
            rw [bind_tau]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_tau_src
            exact K
        | lsim_tau_tgt ps0 pt0 w0 st_src0 st_tgt0 i_src0 i_tgt0 K =>
            dsimp [P]
            rw [bind_tau]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_tau_tgt
            exact K
        | lsim_choose_src ps0 pt0 w0 st_src0 st_tgt0 X x k_src0 i_tgt0 K =>
            dsimp [P]
            simp only [lsim_choose_src, bind_bind]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_choose_src (x := x)
              (k_src := fun x => ITree.bind (k_src0 x) k_src)
              (i_tgt := ITree.bind i_tgt0 k_tgt)
            exact K
        | lsim_choose_tgt ps0 pt0 w0 st_src0 st_tgt0 X i_src0 k_tgt0 K =>
            dsimp [P]
            simp only [lsim_choose_tgt, bind_bind]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_choose_tgt
              (i_src := ITree.bind i_src0 k_src)
              (k_tgt := fun x => ITree.bind (k_tgt0 x) k_tgt)
            intro x
            exact K x
        | lsim_take_src ps0 pt0 w0 st_src0 st_tgt0 X k_src0 i_tgt0 K =>
            dsimp [P]
            simp only [lsim_take_src, bind_bind]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_take_src
              (k_src := fun x => ITree.bind (k_src0 x) k_src)
              (i_tgt := ITree.bind i_tgt0 k_tgt)
            intro x
            exact K x
        | lsim_take_tgt ps0 pt0 w0 st_src0 st_tgt0 X x i_src0 k_tgt0 K =>
            dsimp [P]
            simp only [lsim_take_tgt, bind_bind]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_take_tgt (x := x)
              (i_src := ITree.bind i_src0 k_src)
              (k_tgt := fun x => ITree.bind (k_tgt0 x) k_tgt)
            exact K
        | lsim_supdate_src ps0 pt0 w0 st_src0 st_tgt0 X k_src0 i_tgt0 run K =>
            dsimp [P]
            simp only [lsim_supdate_src, bind_bind]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_supdate_src
              (k_src := fun x => ITree.bind (k_src0 x) k_src)
              (i_tgt := ITree.bind i_tgt0 k_tgt)
              (run := run)
            exact K
        | lsim_supdate_tgt ps0 pt0 w0 st_src0 st_tgt0 X i_src0 k_tgt0 run K =>
            dsimp [P]
            simp only [lsim_supdate_tgt, bind_bind]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_supdate_tgt
              (i_src := ITree.bind i_src0 k_src)
              (k_tgt := fun x => ITree.bind (k_tgt0 x) k_tgt)
              (run := run)
            exact K
        | lsim_spawn ps0 pt0 w0 st_src0 st_tgt0 fn varg k_src0 k_tgt0 K =>
            dsimp [P]
            simp only [lsim_spawn_src, lsim_spawn_tgt, bind_bind]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_spawn
              (k_src := fun tid => ITree.bind (k_src0 tid) k_src)
              (k_tgt := fun tid => ITree.bind (k_tgt0 tid) k_tgt)
            intro tid
            exact K tid
        | lsim_yield ps0 pt0 w0 w1 st_src0 st_tgt0 tid k_src0 k_tgt0 WLE WF K =>
            dsimp [P]
            simp only [lsim_yield_src, lsim_yield_tgt, bind_bind]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_yield (w0 := w1)
              (k_src := fun u => ITree.bind (k_src0 u) k_src)
              (k_tgt := fun u => ITree.bind (k_tgt0 u) k_tgt)
            · exact WLE
            · exact WF
            · intro w2 st_src1 st_tgt1 hmine hwf
              exact K w2 st_src1 st_tgt1 hmine hwf
        | lsim_gettid ps0 pt0 w0 st_src0 st_tgt0 k_src0 k_tgt0 K =>
            dsimp [P]
            simp only [lsim_gettid_src, lsim_gettid_tgt, bind_bind]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_gettid
              (k_src := fun tid => ITree.bind (k_src0 tid) k_src)
              (k_tgt := fun tid => ITree.bind (k_tgt0 tid) k_tgt)
            intro tid
            exact K tid
        | lsim_call_none ps0 pt0 w0 st_src0 st_tgt0 fn varg k_src0 i_tgt0 FUN =>
            dsimp [P]
            simp only [lsim_call_src, bind_bind]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_call_none
              (k_src := fun vret => ITree.bind (k_src0 vret) k_src)
              (i_tgt := ITree.bind i_tgt0 k_tgt)
            exact FUN
        | lsim_spawn_none ps0 pt0 w0 st_src0 st_tgt0 fn varg k_src0 i_tgt0 FUN =>
            dsimp [P]
            simp only [lsim_spawn_src, bind_bind]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_spawn_none
              (k_src := fun tid => ITree.bind (k_src0 tid) k_src)
              (i_tgt := ITree.bind i_tgt0 k_tgt)
            exact FUN
        | lsim_progress w0 w1 st_src0 st_tgt0 i_src0 i_tgt0 WLE SIM0 =>
            dsimp [P]
            apply _lsim._lsim_intro
            apply lsim_def.lsim_progress (w0 := w1)
            · exact WLE
            · exact rclo8_clo_base clo r S_src S_tgt SS false false w1
                (st_src0, ITree.bind i_src0 k_src) (st_tgt0, ITree.bind i_tgt0 k_tgt)
                (by
                  apply lbindR.lbindR_intro (RR := RR)
                  · exact SIM0
                  · intro w2 st_src1 st_tgt1 vret_src vret_tgt hret
                    exact LER S_src S_tgt SS false false w2
                      (st_src1, k_src vret_src) (st_tgt1, k_tgt vret_tgt)
                      (SIMK w2 st_src1 st_tgt1 vret_src vret_tgt hret))

@[rocq_alias lbindC_spec]
theorem lbindC_spec :
    (lbindC («Σ» := «Σ») (lw := lw)) <9=
    gupaco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      (cpn8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))) := by
  apply wrespect8_uclo
  · exact lsim_mon (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw) (my_tid := my_tid)
  · exact lbindC_wrespectful (fl_src := fl_src) (fl_tgt := fl_tgt)
      (lw := lw) (my_tid := my_tid)

end LSIM

section LSim

universe g w

variable {«Σ» : Type (g+1)}
variable (ms_src : LMod.t.{g} «Σ»)
variable (ms_tgt : LMod.t.{g} «Σ»)

@[rocq_alias fl_src]
abbrev fl_src : GMap fname (Any.t.{g} -> Citree.{g} (lmodE.{g} «Σ») Any.t.{g}) :=
  LMod.fnsems ms_src

@[rocq_alias fl_tgt]
abbrev fl_tgt : GMap fname (Any.t.{g} -> Citree.{g} (lmodE.{g} «Σ») Any.t.{g}) :=
  LMod.fnsems ms_tgt

@[rocq_alias st_src]
abbrev st_src : lstateT.{g} «Σ» :=
  LMod.initial_st ms_src

@[rocq_alias st_tgt]
abbrev st_tgt : lstateT.{g} «Σ» :=
  LMod.initial_st ms_tgt

@[rocq_alias lsim_lmod]
structure lsim_lmod (lworld : LWorld.{g,w} «Σ») : Prop where
  wf_nil :
    lworld.wf [] (st_src ms_src, st_tgt ms_tgt)
  wf_winit :
    forall w st_src st_tgt,
      lworld.wf w (st_src, st_tgt) ->
        lworld.wf (w ++ [lworld.winit]) (st_src, st_tgt)
  sim_fnsems :
    forall fn fs, PartialMap.get? (fl_src ms_src) fn = some fs ->
      exists ft, PartialMap.get? (fl_tgt ms_tgt) fn = some ft /\
        forall my_tid, sim_fsem (fl_src := fl_src ms_src)
          (fl_tgt := fl_tgt ms_tgt) (lw := lworld) (my_tid := my_tid) fs ft

@[rocq_alias wf_sim_miss]
theorem wf_sim_miss (lworld : LWorld.{g,w} «Σ») :
    lsim_lmod ms_src ms_tgt lworld ->
    forall fn, PartialMap.get? (fl_tgt ms_tgt) fn = none ->
      PartialMap.get? (fl_src ms_src) fn = none := by
  intro Hsim fn Htgt
  cases EQ : PartialMap.get? (fl_src ms_src) fn with
  | none => rfl
  | some fs =>
      rcases Hsim.sim_fnsems fn fs EQ with ⟨ft, Hft, _⟩
      rw [Hft] at Htgt
      contradiction

end LSim

end CRIS
