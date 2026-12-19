/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Prophecy.ProphecyHeader
public import CRIS.Modules.LMod
public import CRIS.Common.Behavior
public import CRIS.Simulations.GSim.GSimAdequacy
public import CRIS.Lib.Exco
public import CRIS.Lib.ExcoStream
public import Paco.gpaco2
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Extended behavior for prophecy insertion

Lean port of `library/prophecy/ExtendedBehavior.v`.
-/

namespace CRIS

open itreeS
open Paco
open Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.style.nameCheck false
set_option linter.unusedVariables false

noncomputable section

@[rocq_alias prefix_io]
def prefix_io : String := "normal_"

@[rocq_alias prefix_proph]
def prefix_proph : String := "prophecy_"

def prophUnit.{g} : Type (g+1) := ULift.{g+1,0} Unit

def prophUnitVal.{g} : prophUnit.{g} := ULift.up ()

def is_prophecy_fn (mn fn : String) : Prop :=
  fn = fn_name (Prophecy.«new».{0} mn) ∨
  fn = fn_name (Prophecy.resolve.{0} mn) ∨
  fn = fn_name (Prophecy.close.{0} mn)

instance (mn fn : String) : Decidable (is_prophecy_fn mn fn) :=
  Classical.propDecidable _

@[rocq_alias ths_state]
abbrev ths_state.{g} («Σ» : Type (g+1)) : Type (g+2) :=
  Nat × List (Bool × Citree.{g} (lmodE.{g} «Σ») Any.t.{g})

def proph_call_marker.{g} {«Σ» : Type (g+1)} (fn : String) (arg : Any.t.{g}) :
    Citree.{g} (lmodE.{g} «Σ») prophUnit.{g} :=
  trigger (E := coreE.{g}) (F := lmodE.{g} «Σ») prophUnit.{g}
    (coreE.IO (O := Any.t.{g}) (I := prophUnit.{g}) fn arg)

@[rocq_alias proph_handle_callE]
def proph_handle_callE {«Σ» : Type (g+1)} (mn : String)
    (prog : String → Option (Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g})) :
    ths_state.{g} «Σ» → itreeV (lstateE.{g} «Σ» +' coreE.{g})
      (ths_state.{g} «Σ» ⊕ Any.t.{g}) :=
  fun st =>
    let tid : Nat := st.1
    let ths : List (Bool × Citree.{g} (lmodE.{g} «Σ») Any.t.{g}) := st.2
    match ths[tid]? with
    | none => itreeV_nvis (triggerUB (E := lstateE.{g} «Σ» +' coreE.{g}))
    | some (b, itr) =>
        match observe itr with
        | itreeF.RetF rv =>
            itreeV_nvis
              (if tid = 0 then
                Ret (Sum.inr rv)
              else
                triggerUB (E := lstateE.{g} «Σ» +' coreE.{g}))
        | itreeF.TauF itr' =>
            itreeV_nvis (Ret (Sum.inl (tid, ths.set tid (b, itr'))))
        | itreeF.VisF (sum1.inr1 (sum1.inr1 (coreE.IO (O := O) (I := I) fn args))) k =>
            let fn' := if b then prefix_proph ++ fn else prefix_io ++ fn
            itreeV_vis
              (sum1.inr1 (coreE.IO (O := O) (I := I) fn' args))
              (fun v : I => Ret (Sum.inl (tid, ths.set tid (false, k v))))
        | itreeF.VisF (sum1.inr1 e) k =>
            itreeV_vis e
              (fun v => Ret (Sum.inl (tid, ths.set tid (b, k v))))
        | itreeF.VisF (sum1.inl1 e) k =>
            itreeV_nvis
              (match e with
              | callE.Call fn arg =>
                  bd <- unwrapU (E := lstateE.{g} «Σ» +' coreE.{g}) (prog fn) ;;
                  let bi :=
                    if is_prophecy_fn mn fn then
                      (true,
                        proph_call_marker fn arg ;;;
                        x <- bd arg ;;
                        Tau (k x))
                    else
                      (false,
                        x <- bd arg ;;
                        Tau (k x))
                  Ret (Sum.inl (tid, ths.set tid bi))
              | callE.Spawn fn arg =>
                  bd <- unwrapU (E := lstateE.{g} «Σ» +' coreE.{g}) (prog fn) ;;
                  let bi :=
                    if is_prophecy_fn mn fn then
                      (true, proph_call_marker fn arg ;;; bd arg)
                    else
                      (false, bd arg)
                  Ret (Sum.inl
                    (tid, (ths.set tid (b, k (ULift.up ths.length))) ++ [bi]))
              | callE.Yield tid' =>
                  Ret (Sum.inl (tid', ths.set tid (b, k PUnit.unit)))
              | callE.GetTid =>
                  Ret (Sum.inl (tid, ths.set tid (b, k (ULift.up tid)))))

@[rocq_alias proph_interp_callE]
def proph_interp_callE {«Σ» : Type (g+1)} (mn : String)
    (prog : String → Option (Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g}))
    (itr0 : Citree.{g} (lmodE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (lstateE.{g} «Σ» +' coreE.{g}) Any.t.{g} :=
  iterV (proph_handle_callE mn prog) ((0, [(false, itr0)]) : ths_state.{g} «Σ»)

@[rocq_alias proph_trans]
def proph_trans {«Σ» : Type (g+1)} (mn : String)
    (prog : String → Option (Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g}))
    (itr0 : Citree.{g} (lmodE.{g} «Σ») Any.t.{g}) (st0 : lstateT.{g} «Σ») :
    Citree.{g} coreE.{g} (lstateT.{g} «Σ» × Any.t.{g}) :=
  LModTr.interp_stateE (E := coreE.{g}) Any.t.{g}
    (proph_interp_callE mn prog itr0) st0

@[rocq_alias proph_compile]
def proph_compile {«Σ» : Type (g+1)} (ms : LMod.t.{g} «Σ») (mn : String)
    (arg : Any.t.{g}) :
    Citree.{g} coreE.{g} Any.t.{g} :=
  bd <- unwrapU (E := coreE.{g}) (PartialMap.get? (LMod.fnsems ms) fname.entry) ;;
  out <- proph_trans mn (LMod.prog ms) (bd arg) (LMod.initial_st ms) ;;
  Ret out.2

namespace ExTr

@[rocq_alias ExTr._op]
inductive _op.{g} : Type (g+2) where
  | _done (retv : Any.t.{g})
  | _abort
  | _error
  | _hang (e : hangE.{g})
  | _interact (hd : outinE.{g})
  | _tau
  | _choose (X : Type (g+1)) (x : X)
  | _take (P : Type (g+1))

@[rocq_alias ExTr._deg]
def _deg : _op.{g} → Type (g+2)
  | _op._done _ => PEmpty.{g+3}
  | _op._abort => PEmpty.{g+3}
  | _op._error => PEmpty.{g+3}
  | _op._hang _ => PEmpty.{g+3}
  | _op._interact _ => PUnit.{g+3}
  | _op._tau => PUnit.{g+3}
  | _op._choose _ _ => PUnit.{g+3}
  | _op._take _ => PUnit.{g+3}

@[rocq_alias ExTr._t]
def _t : SPFU.t.{g+2, g+2} where
  shp := _op.{g}
  deg := _deg

@[rocq_alias ExTr.t]
abbrev t.{g} :=
  ExCoU.co _t.{g}

@[rocq_alias ExTr.void_recT]
def void_recT {T : Type u} : PEmpty.{v} → T :=
  fun x => nomatch x

@[rocq_alias ExTr.done]
def done (retv : Any.t.{g}) : t.{g} :=
  ExCoU.cfold _t (ExCoU._co.ccons (_op._done retv) void_recT)

@[rocq_alias ExTr.abort]
def abort : t.{g} :=
  ExCoU.cfold _t (ExCoU._co.ccons _op._abort void_recT)

@[rocq_alias ExTr.error]
def error : t.{g} :=
  ExCoU.cfold _t (ExCoU._co.ccons _op._error void_recT)

@[rocq_alias ExTr.hang]
def hang (hange : hangE.{g}) : t.{g} :=
  ExCoU.cfold _t (ExCoU._co.ccons (_op._hang hange) void_recT)

@[rocq_alias ExTr.interact]
def interact (hange : outinE.{g}) (tl : t.{g}) : t.{g} :=
  ExCoU.cfold _t (ExCoU._co.ccons (_op._interact hange) (fun _ => tl))

@[rocq_alias ExTr.tau]
def tau (tl : t.{g}) : t.{g} :=
  ExCoU.cfold _t (ExCoU._co.ccons _op._tau (fun _ => tl))

@[rocq_alias ExTr.choose]
def choose (X : Type (g+1)) (x : X) (tl : t.{g}) : t.{g} :=
  ExCoU.cfold _t (ExCoU._co.ccons (_op._choose X x) (fun _ => tl))

@[rocq_alias ExTr.take]
def take (P : Type (g+1)) (tl : t.{g}) : t.{g} :=
  ExCoU.cfold _t (ExCoU._co.ccons (_op._take P) (fun _ => tl))

@[rocq_alias ExTr.unfold_extr]
theorem unfold_extr (extr : t.{g}) :
    extr =
      match ExCoU.fromObj _t (PFunctor.M.dest extr) with
      | ExCoU._co.ccons (_op._done retv) _ => done retv
      | ExCoU._co.ccons _op._abort _ => abort
      | ExCoU._co.ccons _op._error _ => error
      | ExCoU._co.ccons (_op._hang e) _ => hang e
      | ExCoU._co.ccons (_op._interact hd) args => interact hd (args PUnit.unit)
      | ExCoU._co.ccons _op._tau args => tau (args PUnit.unit)
      | ExCoU._co.ccons (_op._choose X x) args => choose X x (args PUnit.unit)
      | ExCoU._co.ccons (_op._take P) args => take P (args PUnit.unit) := by
  rw [ExCoU.cunfold _t extr]
  rcases PFunctor.M.dest extr with ⟨op, args⟩
  cases op with
  | _done retv =>
      unfold done ExCoU.cfold ExCoU.fromObj ExCoU.toObj
      apply congrArg PFunctor.M.mk
      have hargs : args = void_recT := by
        funext idx
        cases idx
      rw [hargs]
  | _abort =>
      unfold abort ExCoU.cfold ExCoU.fromObj ExCoU.toObj
      apply congrArg PFunctor.M.mk
      have hargs : args = void_recT := by
        funext idx
        cases idx
      rw [hargs]
  | _error =>
      unfold error ExCoU.cfold ExCoU.fromObj ExCoU.toObj
      apply congrArg PFunctor.M.mk
      have hargs : args = void_recT := by
        funext idx
        cases idx
      rw [hargs]
  | _hang e =>
      unfold hang ExCoU.cfold ExCoU.fromObj ExCoU.toObj
      apply congrArg PFunctor.M.mk
      have hargs : args = void_recT := by
        funext idx
        cases idx
      rw [hargs]
  | _interact hd =>
      rfl
  | _tau =>
      rfl
  | _choose X x =>
      rfl
  | _take P =>
      rfl

theorem done_ne_error {retv : Any.t.{g}} : done retv ≠ error := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold done error ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

theorem abort_ne_error : abort.{g} ≠ error := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold abort error ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

theorem hang_ne_error {e : hangE.{g}} : hang e ≠ error := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold hang error ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

theorem interact_ne_error {hd : outinE.{g}} {tl : t.{g}} : interact hd tl ≠ error := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold interact error ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

theorem tau_ne_error {tl : t.{g}} : tau tl ≠ error := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold tau error ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

theorem choose_ne_error {X : Type (g+1)} {x : X} {tl : t.{g}} : choose X x tl ≠ error := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold choose error ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

theorem take_ne_error {P : Type (g+1)} {tl : t.{g}} : take P tl ≠ error := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold take error ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

end ExTr

namespace ExBeh

export ExTr (_op _deg)

abbrev L.{g} := Citree.{g} coreE.{g} Any.t.{g}

@[rocq_alias ExBeh._of_itreeF]
inductive _of_itreeF.{g} (coself : L.{g} → ExTr.t.{g} → Prop) :
    L.{g} → ExTr.t.{g} → Prop where
  | sb_final (retv : Any.t.{g}) :
      _of_itreeF coself
        (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)
        (ExTr.done retv)
  | sb_abort (t : L.{g}) :
      _of_itreeF coself t ExTr.abort
  | sb_tau (t : L.{g}) (evs : ExTr.t.{g})
      (STEP : coself t evs) :
      _of_itreeF coself (Tau t) (ExTr.tau evs)
  | sb_hang (O I : Type (g+1)) (fn : String) (args : O)
      (k : I → L.{g}) :
      _of_itreeF coself
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) (prefix_io ++ fn) args)) k)
        (ExTr.hang (hangE.obs_hang (prefix_io ++ fn) O args))
  | sb_interact (O I : Type (g+1)) (fn : String) (args : O)
      (r : I) (evs : ExTr.t.{g}) (k : I → L.{g})
      (TL : coself (k r) evs) :
      _of_itreeF coself
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) fn args)) k)
        (ExTr.interact (outinE.obs_io fn O I args r) evs)
  | sb_choose (X : Type (g+1)) (x : X)
      (k : X → L.{g}) (evs : ExTr.t.{g})
      (STEP : coself (k x) evs) :
      _of_itreeF coself
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) k)
        (ExTr.choose X x evs)
  | sb_take (P : Type (g+1))
      (k : P → L.{g}) (evs : ExTr.t.{g})
      (STEP : ∀ p : P, coself (k p) evs) :
      _of_itreeF coself
        (ITree.bind (ITree.trigger (E := coreE.{g}) P (coreE.Take P)) k)
        (ExTr.take P evs)

@[rocq_alias ExBeh.of_itree]
def of_itree : L.{g} → ExTr.t.{g} → Prop :=
  paco2 _of_itreeF Bot2

@[rocq_alias ExBeh.of_itree_mon]
theorem of_itree_mon : monotone2 (β := fun _ : L.{g} => ExTr.t.{g}) _of_itreeF := by
  intro t evs r r' h le
  cases h with
  | sb_final retv =>
      exact _of_itreeF.sb_final retv
  | sb_abort t =>
      exact _of_itreeF.sb_abort t
  | sb_tau t evs STEP =>
      exact _of_itreeF.sb_tau t evs (le t evs STEP)
  | sb_hang O I fn args k =>
      exact _of_itreeF.sb_hang O I fn args k
  | sb_interact O I fn args rv evs k TL =>
      exact _of_itreeF.sb_interact O I fn args rv evs k (le (k rv) evs TL)
  | sb_choose X x k evs STEP =>
      exact _of_itreeF.sb_choose X x k evs (le (k x) evs STEP)
  | sb_take P k evs STEP =>
      exact _of_itreeF.sb_take P k evs (fun p => le (k p) evs (STEP p))

private theorem upaco_of_itree_to_of_itree {t : L.{g}} {evs : ExTr.t.{g}} :
    upaco2 _of_itreeF Bot2 t evs → of_itree t evs := by
  intro h
  cases h with
  | inl hp => exact hp
  | inr hb => exact False.elim hb

private theorem of_itree_lift {r : L.{g} → ExTr.t.{g} → Prop}
    {t : L.{g}} {evs : ExTr.t.{g}} (H : of_itree t evs) :
    paco2 _of_itreeF r t evs :=
  paco2_mon _of_itreeF t evs Bot2 r H (fun _ _ hbot => False.elim hbot)

private theorem of_itree_step_current {r : L.{g} → ExTr.t.{g} → Prop}
    {t : L.{g}} {evs : ExTr.t.{g}}
    (H : paco2 _of_itreeF r t evs) :
    _of_itreeF (upaco2 _of_itreeF r) t evs :=
  paco2_unfold _of_itreeF of_itree_mon r t evs H

@[rocq_alias ExBeh.of_itree_ind]
theorem of_itree_ind (P : L.{g} → ExTr.t.{g} → Prop)
    (SIM : _of_itreeF of_itree <2= P) :
    of_itree <2= P := by
  intro t evs h
  have hstep := paco2_unfold _of_itreeF of_itree_mon Bot2 t evs h
  apply SIM
  cases hstep with
  | sb_final retv =>
      exact _of_itreeF.sb_final retv
  | sb_abort t =>
      exact _of_itreeF.sb_abort t
  | sb_tau t evs STEP =>
      exact _of_itreeF.sb_tau t evs (upaco_of_itree_to_of_itree STEP)
  | sb_hang O I fn args k =>
      exact _of_itreeF.sb_hang O I fn args k
  | sb_interact O I fn args rv evs k TL =>
      exact _of_itreeF.sb_interact O I fn args rv evs k
        (upaco_of_itree_to_of_itree TL)
  | sb_choose X x k evs STEP =>
      exact _of_itreeF.sb_choose X x k evs (upaco_of_itree_to_of_itree STEP)
  | sb_take P k evs STEP =>
      exact _of_itreeF.sb_take P k evs (fun p => upaco_of_itree_to_of_itree (STEP p))

end ExBeh

section ETO

variable (mn : String)

def proph_new_name := fn_name (Prophecy.«new».{0} mn)
def proph_resolve_name := fn_name (Prophecy.resolve.{0} mn)
def proph_close_name := fn_name (Prophecy.close.{0} mn)

@[rocq_alias _extrace_obs_stream_relation]
inductive _extrace_obs_stream_relation (mn : String)
    (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g})
    (coself : ExTr.t.{g+1} → stream Pr.Obs → Prop) :
    ExTr.t.{g+1} → stream Pr.Obs → Prop where
  | eto_done (retv : Any.t.{g+1}) (obs : stream Pr.Obs) :
      _extrace_obs_stream_relation mn id Pr coself (ExTr.done retv) obs
  | eto_abort (obs : stream Pr.Obs) :
      _extrace_obs_stream_relation mn id Pr coself ExTr.abort obs
  | eto_error (obs : stream Pr.Obs) :
      _extrace_obs_stream_relation mn id Pr coself ExTr.error obs
  | eto_hang (fn : String) (I : Type (g+2)) (args : I)
      (obs : stream Pr.Obs) :
      _extrace_obs_stream_relation mn id Pr coself
        (ExTr.hang (hangE.obs_hang fn I args)) obs
  | eto_tau (evs : ExTr.t.{g+1}) (obs : stream Pr.Obs)
      (STEP : coself evs obs) :
      _extrace_obs_stream_relation mn id Pr coself (ExTr.tau evs) obs
  | eto_choose (X : Type (g+2)) (x : X) (evs : ExTr.t.{g+1})
      (obs : stream Pr.Obs) (STEP : coself evs obs) :
      _extrace_obs_stream_relation mn id Pr coself (ExTr.choose X x evs) obs
  | eto_take (P : Type (g+2)) (evs : ExTr.t.{g+1})
      (obs : stream Pr.Obs) (STEP : coself evs obs) :
      _extrace_obs_stream_relation mn id Pr coself (ExTr.take P evs) obs
  | eto_interact_new_close_other (fn : String) (O : Type (g+2))
      (id' : Prophecy.ID.{g}) (r : O) (evs : ExTr.t.{g+1})
      (obs : stream Pr.Obs)
      (FNAME : fn = proph_new_name mn ∨ fn = proph_close_name mn)
      (NE : id' ≠ id) (STEP : coself evs obs) :
      _extrace_obs_stream_relation mn id Pr coself
        (ExTr.interact
          (outinE.obs_io (prefix_proph ++ fn) Any.t.{g+1} O
            ((id'↑) : Any.t.{g+1}) r) evs) obs
  | eto_interact_resolve (O : Type (g+2)) (o : Pr.Obs) (r : O)
      (evs : ExTr.t.{g+1}) (obs : stream Pr.Obs)
      (STEP : coself evs obs) :
      _extrace_obs_stream_relation mn id Pr coself
        (ExTr.interact
          (outinE.obs_io (prefix_proph ++ proph_resolve_name mn) Any.t.{g+1} O
            ((((id, (o↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑) : Any.t.{g+1}) r)
          evs)
        (scons o obs)
  | eto_interact_resolve_other (O : Type (g+2)) (id' : Prophecy.ID.{g})
      (o : SAny.t.{g}) (r : O) (evs : ExTr.t.{g+1}) (obs : stream Pr.Obs)
      (NE : id' ≠ id) (STEP : coself evs obs) :
      _extrace_obs_stream_relation mn id Pr coself
        (ExTr.interact
          (outinE.obs_io (prefix_proph ++ proph_resolve_name mn) Any.t.{g+1} O
            ((((id', o) : Prophecy.ID.{g} × SAny.t.{g})↑) : Any.t.{g+1}) r) evs) obs
  | eto_interact_proph_dummy (fn : String) (O : Type (g+2))
      (arg : Any.t.{g+1}) (r : O) (evs : ExTr.t.{g+1}) (obs : stream Pr.Obs)
      (NE : ¬ (((fn = proph_new_name mn ∨ fn = proph_close_name mn) ∧
            ∃ id' : Prophecy.ID.{g},
              arg = ((id'↑) : Any.t.{g+1}) ∧ id' ≠ id) ∨
          (fn = proph_resolve_name mn ∧
            ∃ (id' : Prophecy.ID.{g}) (o : SAny.t.{g}),
              arg = ((((id', o) : Prophecy.ID.{g} × SAny.t.{g})↑) :
                Any.t.{g+1}) ∧
              (id' ≠ id ∨ ∃ o' : Pr.Obs, o = (o'↑↑))))) :
      _extrace_obs_stream_relation mn id Pr coself
        (ExTr.interact
          (outinE.obs_io (prefix_proph ++ fn) Any.t.{g+1} O arg r) evs) obs
  | eto_interact_proph_wrong_type (fn : String) (I O : Type (g+2))
      (arg : I) (r : O) (evs : ExTr.t.{g+1}) (obs : stream Pr.Obs)
      (NE : I ≠ Any.t.{g+1}) :
      _extrace_obs_stream_relation mn id Pr coself
        (ExTr.interact (outinE.obs_io (prefix_proph ++ fn) I O arg r) evs) obs
  | eto_interact_else (fn : String) (I O : Type (g+2)) (arg : I) (r : O)
      (evs : ExTr.t.{g+1}) (obs : stream Pr.Obs)
      (NE : ¬ ∃ fn', fn = prefix_proph ++ fn') (STEP : coself evs obs) :
      _extrace_obs_stream_relation mn id Pr coself
        (ExTr.interact (outinE.obs_io fn I O arg r) evs) obs

@[rocq_alias extrace_obs_stream_relation]
def extrace_obs_stream_relation (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g}) :
    ExTr.t.{g+1} → stream Pr.Obs → Prop :=
  paco2 (_extrace_obs_stream_relation mn id Pr) Bot2

@[rocq_alias extrace_obs_stream_relation_mon]
theorem extrace_obs_stream_relation_mon (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g}) :
    monotone2 (_extrace_obs_stream_relation mn id Pr) := by
  intro extr obs r r' h le
  cases h with
  | eto_done retv obs =>
      exact _extrace_obs_stream_relation.eto_done retv obs
  | eto_abort obs =>
      exact _extrace_obs_stream_relation.eto_abort obs
  | eto_error obs =>
      exact _extrace_obs_stream_relation.eto_error obs
  | eto_hang fn I args obs =>
      exact _extrace_obs_stream_relation.eto_hang fn I args obs
  | eto_tau evs obs STEP =>
      exact _extrace_obs_stream_relation.eto_tau evs obs (le evs obs STEP)
  | eto_choose X x evs obs STEP =>
      exact _extrace_obs_stream_relation.eto_choose X x evs obs (le evs obs STEP)
  | eto_take P evs obs STEP =>
      exact _extrace_obs_stream_relation.eto_take P evs obs (le evs obs STEP)
  | eto_interact_new_close_other fn O id' r evs obs FNAME NE STEP =>
      exact _extrace_obs_stream_relation.eto_interact_new_close_other fn O id' r evs obs
        FNAME NE (le evs obs STEP)
  | eto_interact_resolve O o r evs obs STEP =>
      exact _extrace_obs_stream_relation.eto_interact_resolve O o r evs obs
        (le evs obs STEP)
  | eto_interact_resolve_other O id' o r evs obs NE STEP =>
      exact _extrace_obs_stream_relation.eto_interact_resolve_other O id' o r evs obs
        NE (le evs obs STEP)
  | eto_interact_proph_dummy fn O arg r evs obs NE =>
      exact _extrace_obs_stream_relation.eto_interact_proph_dummy fn O arg r evs obs NE
  | eto_interact_proph_wrong_type fn I O arg r evs obs NE =>
      exact _extrace_obs_stream_relation.eto_interact_proph_wrong_type fn I O arg r evs obs NE
  | eto_interact_else fn I O arg r evs obs NE STEP =>
      exact _extrace_obs_stream_relation.eto_interact_else fn I O arg r evs obs
        NE (le evs obs STEP)

@[rocq_alias _eto_adeq_rel]
inductive _eto_adeq_rel (mn : String) (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g})
    (coself : ExTr.t.{g+1} → _stream Pr.Obs ExTr.t.{g+1} → Prop) :
    ExTr.t.{g+1} → _stream Pr.Obs ExTr.t.{g+1} → Prop where
  | eto_adeq_done (retv : Any.t.{g+1}) (obs : _stream Pr.Obs ExTr.t.{g+1}) :
      _eto_adeq_rel mn id Pr coself (ExTr.done retv) obs
  | eto_adeq_abort (obs : _stream Pr.Obs ExTr.t.{g+1}) :
      _eto_adeq_rel mn id Pr coself ExTr.abort obs
  | eto_adeq_error (obs : _stream Pr.Obs ExTr.t.{g+1}) :
      _eto_adeq_rel mn id Pr coself ExTr.error obs
  | eto_adeq_hang (fn : String) (I : Type (g+2)) (args : I)
      (obs : _stream Pr.Obs ExTr.t.{g+1}) :
      _eto_adeq_rel mn id Pr coself
        (ExTr.hang (hangE.obs_hang fn I args)) obs
  | eto_adeq_tau (evs : ExTr.t.{g+1}) (obs : _stream Pr.Obs ExTr.t.{g+1})
      (STEP : coself evs obs) :
      _eto_adeq_rel mn id Pr coself (ExTr.tau evs) obs
  | eto_adeq_choose (X : Type (g+2)) (x : X) (evs : ExTr.t.{g+1})
      (obs : _stream Pr.Obs ExTr.t.{g+1}) (STEP : coself evs obs) :
      _eto_adeq_rel mn id Pr coself (ExTr.choose X x evs) obs
  | eto_adeq_take (P : Type (g+2)) (evs : ExTr.t.{g+1})
      (obs : _stream Pr.Obs ExTr.t.{g+1}) (STEP : coself evs obs) :
      _eto_adeq_rel mn id Pr coself (ExTr.take P evs) obs
  | eto_adeq_interact_other_type (fn : String) (I O : Type (g+2))
      (arg : I) (r : O) (evs : ExTr.t.{g+1})
      (obs : _stream Pr.Obs ExTr.t.{g+1})
      (NE : I ≠ Any.t.{g+1}) (STEP : coself evs obs) :
      _eto_adeq_rel mn id Pr coself
        (ExTr.interact (outinE.obs_io fn I O arg r) evs) obs
  | eto_adeq_resolve (O : Type (g+2)) (o : Pr.Obs) (r : O)
      (evs : ExTr.t.{g+1}) :
      _eto_adeq_rel mn id Pr coself
        (ExTr.interact
          (outinE.obs_io (prefix_proph ++ proph_resolve_name mn) Any.t.{g+1} O
            ((((id, (o↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑) : Any.t.{g+1}) r)
          evs)
        (_stream.scons o evs)
  | eto_adeq_interact_else (fn : String) (O : Type (g+2))
      (arg : Any.t.{g+1}) (r : O) (evs : ExTr.t.{g+1})
      (obs : _stream Pr.Obs ExTr.t.{g+1})
      (NE : ¬ (fn = prefix_proph ++ proph_resolve_name mn ∧
          ∃ o : Pr.Obs,
            arg = ((((id, (o↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑) :
              Any.t.{g+1})))
      (STEP : coself evs obs) :
      _eto_adeq_rel mn id Pr coself
        (ExTr.interact (outinE.obs_io fn Any.t.{g+1} O arg r) evs) obs

@[rocq_alias eto_adeq_rel]
def eto_adeq_rel (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g}) :
    ExTr.t.{g+1} → _stream Pr.Obs ExTr.t.{g+1} → Prop :=
  paco2 (_eto_adeq_rel mn id Pr) Bot2

@[rocq_alias eto_adeq_rel_mon]
theorem eto_adeq_rel_mon (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g}) :
    monotone2 (_eto_adeq_rel mn id Pr) := by
  intro extr obs r r' h le
  cases h with
  | eto_adeq_done retv obs =>
      exact _eto_adeq_rel.eto_adeq_done retv obs
  | eto_adeq_abort obs =>
      exact _eto_adeq_rel.eto_adeq_abort obs
  | eto_adeq_error obs =>
      exact _eto_adeq_rel.eto_adeq_error obs
  | eto_adeq_hang fn I args obs =>
      exact _eto_adeq_rel.eto_adeq_hang fn I args obs
  | eto_adeq_tau evs obs STEP =>
      exact _eto_adeq_rel.eto_adeq_tau evs obs (le evs obs STEP)
  | eto_adeq_choose X x evs obs STEP =>
      exact _eto_adeq_rel.eto_adeq_choose X x evs obs (le evs obs STEP)
  | eto_adeq_take P evs obs STEP =>
      exact _eto_adeq_rel.eto_adeq_take P evs obs (le evs obs STEP)
  | eto_adeq_interact_other_type fn I O arg rv evs obs NE STEP =>
      exact _eto_adeq_rel.eto_adeq_interact_other_type fn I O arg rv evs obs
        NE (le evs obs STEP)
  | eto_adeq_resolve O o rv evs =>
      exact _eto_adeq_rel.eto_adeq_resolve O o rv evs
  | eto_adeq_interact_else fn O arg rv evs obs NE STEP =>
      exact _eto_adeq_rel.eto_adeq_interact_else fn O arg rv evs obs
        NE (le evs obs STEP)

@[rocq_alias _et_spin]
inductive _et_spin (mn : String) (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g})
    (coself : ExTr.t.{g+1} → Prop) : ExTr.t.{g+1} → Prop where
  | et_spin_tau (evs : ExTr.t.{g+1}) (SELF : coself evs) :
      _et_spin mn id Pr coself (ExTr.tau evs)
  | et_spin_choose (X : Type (g+2)) (x : X) (evs : ExTr.t.{g+1})
      (SELF : coself evs) :
      _et_spin mn id Pr coself (ExTr.choose X x evs)
  | et_spin_take (P : Type (g+2)) (evs : ExTr.t.{g+1}) (SELF : coself evs) :
      _et_spin mn id Pr coself (ExTr.take P evs)
  | et_spin_interact_other_type (fn : String) (I O : Type (g+2))
      (arg : I) (r : O) (evs : ExTr.t.{g+1})
      (NE : I ≠ Any.t.{g+1}) (SELF : coself evs) :
      _et_spin mn id Pr coself (ExTr.interact (outinE.obs_io fn I O arg r) evs)
  | et_spin_interact_else (fn : String) (O : Type (g+2))
      (arg : Any.t.{g+1}) (r : O) (evs : ExTr.t.{g+1})
      (NE : ¬ (fn = prefix_proph ++ proph_resolve_name mn ∧
          ∃ o : Pr.Obs,
            arg = ((((id, (o↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑) :
              Any.t.{g+1})))
      (SELF : coself evs) :
      _et_spin mn id Pr coself
        (ExTr.interact (outinE.obs_io fn Any.t.{g+1} O arg r) evs)

@[rocq_alias et_spin]
def et_spin (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g}) : ExTr.t.{g+1} → Prop :=
  paco1 (_et_spin mn id Pr) Bot1

@[rocq_alias et_spin_mon]
theorem et_spin_mon (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g}) :
    monotone1 (_et_spin mn id Pr) := by
  intro extr r r' h le
  cases h with
  | et_spin_tau evs SELF =>
      exact _et_spin.et_spin_tau evs (le evs SELF)
  | et_spin_choose X x evs SELF =>
      exact _et_spin.et_spin_choose X x evs (le evs SELF)
  | et_spin_take P evs SELF =>
      exact _et_spin.et_spin_take P evs (le evs SELF)
  | et_spin_interact_other_type fn I O arg rv evs NE SELF =>
      exact _et_spin.et_spin_interact_other_type fn I O arg rv evs NE (le evs SELF)
  | et_spin_interact_else fn O arg rv evs NE SELF =>
      exact _et_spin.et_spin_interact_else fn O arg rv evs NE (le evs SELF)

@[rocq_alias et_step]
inductive et_step (mn : String) (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g}) :
    ExTr.t.{g+1} → Prop where
  | et_step_done (retv : Any.t.{g+1}) :
      et_step mn id Pr (ExTr.done retv)
  | et_step_abort :
      et_step mn id Pr ExTr.abort
  | et_step_error :
      et_step mn id Pr ExTr.error
  | et_step_hang (fn : String) (I : Type (g+2)) (args : I) :
      et_step mn id Pr (ExTr.hang (hangE.obs_hang fn I args))
  | et_step_tesolve_this (O : Type (g+2)) (o : Pr.Obs) (r : O)
      (evs : ExTr.t.{g+1}) :
      et_step mn id Pr
        (ExTr.interact
          (outinE.obs_io (prefix_proph ++ proph_resolve_name mn) Any.t.{g+1} O
            ((((id, (o↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑) : Any.t.{g+1}) r)
          evs)
  | et_step_tau (evs : ExTr.t.{g+1}) (STEP : et_step mn id Pr evs) :
      et_step mn id Pr (ExTr.tau evs)
  | et_step_choose (X : Type (g+2)) (x : X) (evs : ExTr.t.{g+1})
      (STEP : et_step mn id Pr evs) :
      et_step mn id Pr (ExTr.choose X x evs)
  | et_step_take (P : Type (g+2)) (evs : ExTr.t.{g+1})
      (STEP : et_step mn id Pr evs) :
      et_step mn id Pr (ExTr.take P evs)
  | et_step_interact_other_type (fn : String) (I O : Type (g+2))
      (arg : I) (r : O) (evs : ExTr.t.{g+1})
      (NE : I ≠ Any.t.{g+1}) (STEP : et_step mn id Pr evs) :
      et_step mn id Pr (ExTr.interact (outinE.obs_io fn I O arg r) evs)
  | et_step_interact_else (fn : String) (O : Type (g+2))
      (arg : Any.t.{g+1}) (r : O) (evs : ExTr.t.{g+1})
      (NE : ¬ (fn = prefix_proph ++ proph_resolve_name mn ∧
          ∃ o : Pr.Obs,
            arg = ((((id, (o↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑) :
              Any.t.{g+1})))
      (STEP : et_step mn id Pr evs) :
      et_step mn id Pr
        (ExTr.interact (outinE.obs_io fn Any.t.{g+1} O arg r) evs)

@[rocq_alias et_step_or_spin]
theorem et_step_or_spin (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g}) :
    ∀ et : ExTr.t.{g+1}, et_step mn id Pr et ∨ et_spin mn id Pr et := by
  intro et
  by_cases Hstep : et_step mn id Pr et
  · exact Or.inl Hstep
  · right
    let blocked : ExTr.t.{g+1} → Prop := fun et => ¬ et_step mn id Pr et
    have hblocked : blocked et := Hstep
    have hacc : blocked <1= et_spin mn id Pr := by
      apply paco1_acc (_et_spin mn id Pr)
      intro rr _hbot hcih et hnot
      apply paco1_fold
      rw [ExTr.unfold_extr et] at hnot ⊢
      rcases hdest : PFunctor.M.dest et with ⟨op, args⟩
      cases op with
      | _done retv =>
          simp [ExCoU.fromObj, hdest] at hnot ⊢
          exfalso
          exact hnot (et_step.et_step_done retv)
      | _abort =>
          simp [ExCoU.fromObj, hdest] at hnot ⊢
          exfalso
          exact hnot et_step.et_step_abort
      | _error =>
          simp [ExCoU.fromObj, hdest] at hnot ⊢
          exfalso
          exact hnot et_step.et_step_error
      | _hang e =>
          simp [ExCoU.fromObj, hdest] at hnot ⊢
          cases e with
          | obs_hang fn I arg =>
              exfalso
              exact hnot (et_step.et_step_hang fn I arg)
      | _interact hd =>
          simp [ExCoU.fromObj, hdest] at hnot ⊢
          cases hd with
          | obs_io fn O I arg rv =>
              by_cases HO : O = Any.t.{g+1}
              · subst HO
                by_cases Hresolve :
                    fn = prefix_proph ++ proph_resolve_name mn ∧
                      ∃ o : Pr.Obs,
                        arg = ((((id, (o↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑) :
                          Any.t.{g+1})
                · rcases Hresolve with ⟨Hfn, o, Harg⟩
                  exfalso
                  subst Hfn
                  rw [Harg] at hnot
                  exact hnot (et_step.et_step_tesolve_this I o rv (args PUnit.unit))
                · apply _et_spin.et_spin_interact_else
                  · exact Hresolve
                  · apply Or.inr
                    apply hcih
                    intro STEP
                    exact hnot (et_step.et_step_interact_else fn I arg rv
                      (args PUnit.unit) Hresolve STEP)
              · apply _et_spin.et_spin_interact_other_type
                · exact HO
                · apply Or.inr
                  apply hcih
                  intro STEP
                  exact hnot (et_step.et_step_interact_other_type fn O I arg rv
                    (args PUnit.unit) HO STEP)
      | _tau =>
          simp [ExCoU.fromObj, hdest] at hnot ⊢
          apply _et_spin.et_spin_tau
          apply Or.inr
          apply hcih
          intro STEP
          exact hnot (et_step.et_step_tau (args PUnit.unit) STEP)
      | _choose X x =>
          simp [ExCoU.fromObj, hdest] at hnot ⊢
          apply _et_spin.et_spin_choose
          apply Or.inr
          apply hcih
          intro STEP
          exact hnot (et_step.et_step_choose X x (args PUnit.unit) STEP)
      | _take P =>
          simp [ExCoU.fromObj, hdest] at hnot ⊢
          apply _et_spin.et_spin_take
          apply Or.inr
          apply hcih
          intro STEP
          exact hnot (et_step.et_step_take P (args PUnit.unit) STEP)
    exact hacc et hblocked

theorem upaco_et_spin_to_et_spin (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g})
    {evs : ExTr.t.{g+1}} :
    upaco1 (_et_spin mn id Pr) Bot1 evs → et_spin mn id Pr evs := by
  intro h
  cases h with
  | inl hp => exact hp
  | inr hb => exact False.elim hb

theorem et_spin_to_eto_adeq (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g})
    (obsD : _stream Pr.Obs ExTr.t.{g+1}) :
    ∀ extr : ExTr.t.{g+1}, et_spin mn id Pr extr →
      eto_adeq_rel mn id Pr extr obsD := by
  intro extr hspin
  let l : ExTr.t.{g+1} → _stream Pr.Obs ExTr.t.{g+1} → Prop :=
    fun extr obs => obs = obsD ∧ et_spin mn id Pr extr
  have hacc : l <2= eto_adeq_rel mn id Pr := by
    apply paco2_acc (_eto_adeq_rel mn id Pr)
    intro rr _hbot hcih extr obs h
    rcases h with ⟨rfl, hspin⟩
    apply paco2_fold
    have hstep := paco1_unfold (_et_spin mn id Pr) (et_spin_mon mn id Pr)
      Bot1 extr hspin
    cases hstep with
    | et_spin_tau evs SELF =>
        exact _eto_adeq_rel.eto_adeq_tau evs obs
          (Or.inr (hcih evs obs
            ⟨rfl, upaco_et_spin_to_et_spin mn id Pr SELF⟩))
    | et_spin_choose X x evs SELF =>
        exact _eto_adeq_rel.eto_adeq_choose X x evs obs
          (Or.inr (hcih evs obs
            ⟨rfl, upaco_et_spin_to_et_spin mn id Pr SELF⟩))
    | et_spin_take P evs SELF =>
        exact _eto_adeq_rel.eto_adeq_take P evs obs
          (Or.inr (hcih evs obs
            ⟨rfl, upaco_et_spin_to_et_spin mn id Pr SELF⟩))
    | et_spin_interact_other_type fn I O arg rv evs NE SELF =>
        exact _eto_adeq_rel.eto_adeq_interact_other_type fn I O arg rv evs obs
          NE (Or.inr (hcih evs obs
            ⟨rfl, upaco_et_spin_to_et_spin mn id Pr SELF⟩))
    | et_spin_interact_else fn O arg rv evs NE SELF =>
        exact _eto_adeq_rel.eto_adeq_interact_else fn O arg rv evs obs
          NE (Or.inr (hcih evs obs
            ⟨rfl, upaco_et_spin_to_et_spin mn id Pr SELF⟩))
  exact hacc extr obsD ⟨rfl, hspin⟩

theorem eto_adeq_step_exists (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g}) :
    ∀ extr : ExTr.t.{g+1},
      ∃ obs : _stream Pr.Obs ExTr.t.{g+1}, eto_adeq_rel mn id Pr extr obs := by
  intro extr
  let obs_dummy : _stream Pr.Obs ExTr.t.{g+1} :=
    _stream.scons Pr.obs_default ExTr.abort
  by_cases Hstep : et_step mn id Pr extr
  ·
      induction Hstep with
      | et_step_done retv =>
          refine ⟨obs_dummy, ?_⟩
          apply paco2_fold
          exact _eto_adeq_rel.eto_adeq_done retv obs_dummy
      | et_step_abort =>
          refine ⟨obs_dummy, ?_⟩
          apply paco2_fold
          exact _eto_adeq_rel.eto_adeq_abort obs_dummy
      | et_step_error =>
          refine ⟨obs_dummy, ?_⟩
          apply paco2_fold
          exact _eto_adeq_rel.eto_adeq_error obs_dummy
      | et_step_hang fn I arg =>
          refine ⟨obs_dummy, ?_⟩
          apply paco2_fold
          exact _eto_adeq_rel.eto_adeq_hang fn I arg obs_dummy
      | et_step_tesolve_this O o rv evs =>
          refine ⟨_stream.scons o evs, ?_⟩
          apply paco2_fold
          exact _eto_adeq_rel.eto_adeq_resolve O o rv evs
      | et_step_tau evs STEP IH =>
          rcases IH with ⟨obs, Hobs⟩
          refine ⟨obs, ?_⟩
          apply paco2_fold
          exact _eto_adeq_rel.eto_adeq_tau evs obs (Or.inl Hobs)
      | et_step_choose X x evs STEP IH =>
          rcases IH with ⟨obs, Hobs⟩
          refine ⟨obs, ?_⟩
          apply paco2_fold
          exact _eto_adeq_rel.eto_adeq_choose X x evs obs (Or.inl Hobs)
      | et_step_take P evs STEP IH =>
          rcases IH with ⟨obs, Hobs⟩
          refine ⟨obs, ?_⟩
          apply paco2_fold
          exact _eto_adeq_rel.eto_adeq_take P evs obs (Or.inl Hobs)
      | et_step_interact_other_type fn I O arg rv evs NE STEP IH =>
          rcases IH with ⟨obs, Hobs⟩
          refine ⟨obs, ?_⟩
          apply paco2_fold
          exact _eto_adeq_rel.eto_adeq_interact_other_type fn I O arg rv evs obs
            NE (Or.inl Hobs)
      | et_step_interact_else fn O arg rv evs NE STEP IH =>
          rcases IH with ⟨obs, Hobs⟩
          refine ⟨obs, ?_⟩
          apply paco2_fold
          exact _eto_adeq_rel.eto_adeq_interact_else fn O arg rv evs obs
            NE (Or.inl Hobs)
  ·
      have Hspin : et_spin mn id Pr extr :=
        Or.resolve_left (et_step_or_spin mn id Pr extr) Hstep
      exact ⟨obs_dummy, et_spin_to_eto_adeq mn id Pr obs_dummy extr Hspin⟩

@[rocq_alias eto_adeq_step]
noncomputable def eto_adeq_step (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g}) :
    ∀ extr : ExTr.t.{g+1},
      { obs : _stream Pr.Obs ExTr.t.{g+1} // eto_adeq_rel mn id Pr extr obs } := by
  intro extr
  exact ⟨Classical.choose (eto_adeq_step_exists mn id Pr extr),
    Classical.choose_spec (eto_adeq_step_exists mn id Pr extr)⟩

private theorem upaco_eto_adeq_to_eto_adeq (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g})
    {extr : ExTr.t.{g+1}} {obs : _stream Pr.Obs ExTr.t.{g+1}} :
    upaco2 (_eto_adeq_rel mn id Pr) Bot2 extr obs → eto_adeq_rel mn id Pr extr obs := by
  intro h
  cases h with
  | inl hp => exact hp
  | inr hb => exact False.elim hb

private theorem upaco_sclos_to_sclos {T : Type u} {X : Type v}
    {R : X → _stream T X → Prop} {x : X} {s : stream T} :
    upaco2 (_sclos R) Bot2 x s → sclos R x s := by
  intro h
  cases h with
  | inl hp => exact hp
  | inr hb => exact False.elim hb

private theorem eto_adeq_sclos_step (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g})
    {evs : ExTr.t.{g+1}} {obsD : _stream Pr.Obs ExTr.t.{g+1}}
    {t : Pr.Obs} {x' : ExTr.t.{g+1}} {s : stream Pr.Obs}
    (STEP : upaco2 (_eto_adeq_rel mn id Pr) Bot2 evs obsD)
    (Hobs : obsD = _stream.scons t x')
    (INF : upaco2 (_sclos (eto_adeq_rel mn id Pr)) Bot2 x' s) :
    sclos (eto_adeq_rel mn id Pr) evs (scons t s) := by
  subst Hobs
  apply paco2_fold
  exact _sclos.sclos_intro evs t x' s
    (upaco_eto_adeq_to_eto_adeq mn id Pr STEP) INF

@[rocq_alias adeq_rel_sound]
theorem adeq_rel_sound (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g}) :
    ∀ extr obs,
      sclos (eto_adeq_rel mn id Pr) extr obs →
      extrace_obs_stream_relation mn id Pr extr obs := by
  let L : ExTr.t.{g+1} → stream Pr.Obs → Prop :=
    fun extr obs => sclos (eto_adeq_rel mn id Pr) extr obs
  have hacc : L <2= extrace_obs_stream_relation mn id Pr := by
    apply paco2_acc (_extrace_obs_stream_relation mn id Pr)
    intro rr _hbot hcih extr obs HC
    apply paco2_fold
    have HCstep :=
      paco2_unfold (_sclos (eto_adeq_rel mn id Pr))
        (sclos_mon (eto_adeq_rel mn id Pr)) Bot2 extr obs HC
    cases HCstep with
    | sclos_intro t x' s REL INF =>
        have RELstep :=
          paco2_unfold (_eto_adeq_rel mn id Pr) (eto_adeq_rel_mon mn id Pr)
            Bot2 extr (_stream.scons t x') REL
        cases RELstep with
        | eto_adeq_done retv obsD =>
            exact _extrace_obs_stream_relation.eto_done retv (scons t s)
        | eto_adeq_abort obsD =>
            exact _extrace_obs_stream_relation.eto_abort (scons t s)
        | eto_adeq_error obsD =>
            exact _extrace_obs_stream_relation.eto_error (scons t s)
        | eto_adeq_hang fn I args obsD =>
            exact _extrace_obs_stream_relation.eto_hang fn I args (scons t s)
        | eto_adeq_tau evs obsD STEP =>
            exact _extrace_obs_stream_relation.eto_tau evs (scons t s)
              (Or.inr (hcih evs (scons t s)
                (eto_adeq_sclos_step mn id Pr STEP rfl INF)))
        | eto_adeq_choose X x evs obsD STEP =>
            exact _extrace_obs_stream_relation.eto_choose X x evs (scons t s)
              (Or.inr (hcih evs (scons t s)
                (eto_adeq_sclos_step mn id Pr STEP rfl INF)))
        | eto_adeq_take P evs obsD STEP =>
            exact _extrace_obs_stream_relation.eto_take P evs (scons t s)
              (Or.inr (hcih evs (scons t s)
                (eto_adeq_sclos_step mn id Pr STEP rfl INF)))
        | eto_adeq_interact_other_type fn I O arg rv evs obsD NE STEP =>
            by_cases Hprefix : ∃ fn', fn = prefix_proph ++ fn'
            · rcases Hprefix with ⟨fn', rfl⟩
              exact _extrace_obs_stream_relation.eto_interact_proph_wrong_type
                fn' I O arg rv evs (scons t s) NE
            · exact _extrace_obs_stream_relation.eto_interact_else fn I O arg rv evs
                (scons t s) Hprefix
                (Or.inr (hcih evs (scons t s)
                  (eto_adeq_sclos_step mn id Pr STEP rfl INF)))
        | eto_adeq_resolve O =>
            rename_i r
            exact _extrace_obs_stream_relation.eto_interact_resolve O t r x' s
              (Or.inr (hcih x' s (upaco_sclos_to_sclos INF)))
        | eto_adeq_interact_else fn O arg rv evs obsD NE STEP =>
            by_cases Hprefix : ∃ fn', fn = prefix_proph ++ fn'
            · rcases Hprefix with ⟨fn', rfl⟩
              by_cases Hresolve : fn' = proph_resolve_name mn
              · subst Hresolve
                by_cases Hother :
                    ∃ (id' : Prophecy.ID.{g}) (o : SAny.t.{g}),
                      id' ≠ id ∧
                        arg = ((((id', o) : Prophecy.ID.{g} × SAny.t.{g})↑) :
                          Any.t.{g+1})
                · rcases Hother with ⟨id', o, Hne, Harg⟩
                  subst Harg
                  exact _extrace_obs_stream_relation.eto_interact_resolve_other
                    O id' o rv evs (scons t s) Hne
                    (Or.inr (hcih evs (scons t s)
                      (eto_adeq_sclos_step mn id Pr STEP rfl INF)))
                · apply _extrace_obs_stream_relation.eto_interact_proph_dummy
                  intro Hbad
                  rcases Hbad with Hbad | Hbad
                  · rcases Hbad with ⟨Hfn, id', Harg, Hne⟩
                    rcases Hfn with Hnew | Hclose
                    · exact False.elim (by
                        simp [proph_resolve_name, proph_new_name, Prophecy.resolve,
                          Prophecy.«new», fn_name, fnsig] at Hnew)
                    · exact False.elim (by
                        simp [proph_resolve_name, proph_close_name, Prophecy.resolve,
                          Prophecy.close, fn_name, fnsig] at Hclose)
                  · rcases Hbad with ⟨_, id', o, Harg, Hid⟩
                    rcases Hid with Hne | Hthis
                    · exact Hother ⟨id', o, Hne, Harg⟩
                    · rcases Hthis with ⟨o', Ho⟩
                      by_cases Hid : id' = id
                      · subst Hid
                        apply NE
                        constructor
                        · rfl
                        · exact ⟨o', by simp [Harg, Ho]⟩
                      · exact Hother ⟨id', o, Hid, Harg⟩
              · by_cases Hnewclose :
                  (fn' = proph_new_name mn ∨ fn' = proph_close_name mn) ∧
                    ∃ id' : Prophecy.ID.{g},
                      arg = ((id'↑) : Any.t.{g+1}) ∧ id' ≠ id
                · rcases Hnewclose with ⟨Hfn, id', Harg, Hne⟩
                  subst Harg
                  exact _extrace_obs_stream_relation.eto_interact_new_close_other
                    fn' O id' rv evs (scons t s) Hfn Hne
                    (Or.inr (hcih evs (scons t s)
                      (eto_adeq_sclos_step mn id Pr STEP rfl INF)))
                · apply _extrace_obs_stream_relation.eto_interact_proph_dummy
                  intro Hbad
                  rcases Hbad with Hbad | Hbad
                  · exact Hnewclose Hbad
                  · rcases Hbad with ⟨Hfn, _⟩
                    exact Hresolve Hfn
            · exact _extrace_obs_stream_relation.eto_interact_else
                fn Any.t.{g+1} O arg rv evs (scons t s) Hprefix
                (Or.inr (hcih evs (scons t s)
                  (eto_adeq_sclos_step mn id Pr STEP rfl INF)))
  intro extr obs HC
  exact hacc extr obs HC

@[rocq_alias extrace_has_obs_stream]
theorem extrace_has_obs_stream :
    ∀ (extr : ExTr.t.{g+1}) (id : Prophecy.ID.{g}) (Pr : Prophecy.t.{g}),
      ∃ obs_str, extrace_obs_stream_relation mn id Pr extr obs_str := by
  intro extr id Pr
  rcases sclos_coind (eto_adeq_step mn id Pr) extr with ⟨obs, Hobs⟩
  exact ⟨obs, adeq_rel_sound mn id Pr extr obs Hobs⟩

end ETO

section TREXTRREL

@[rocq_alias _extr_spin]
inductive _extr_spin (extr_spin : ExTr.t.{g} → Prop) : ExTr.t.{g} → Prop where
  | extr_spin_tau (t : ExTr.t.{g}) (SPIN : extr_spin t) :
      _extr_spin extr_spin (ExTr.tau t)
  | extr_spin_choose (T : Type (g+1)) (x : T) (t : ExTr.t.{g})
      (SPIN : extr_spin t) :
      _extr_spin extr_spin (ExTr.choose T x t)
  | extr_spin_take (P : Type (g+1)) (t : ExTr.t.{g}) (SPIN : extr_spin t) :
      _extr_spin extr_spin (ExTr.take P t)
  | extr_spin_prophecy (fn : String) (arg : Any.t.{g}) (extrtl : ExTr.t.{g})
      (STEP : extr_spin extrtl) :
      _extr_spin extr_spin
        (ExTr.interact
          (outinE.obs_io (prefix_proph ++ fn) Any.t.{g} prophUnit.{g}
            arg prophUnitVal) extrtl)

@[rocq_alias extr_spin]
def extr_spin : ExTr.t.{g} → Prop :=
  paco1 _extr_spin Bot1

@[rocq_alias extr_spin_mon]
theorem extr_spin_mon : monotone1 (@_extr_spin.{g}) := by
  intro extr r r' h le
  cases h with
  | extr_spin_tau t SPIN =>
      exact _extr_spin.extr_spin_tau t (le t SPIN)
  | extr_spin_choose T x t SPIN =>
      exact _extr_spin.extr_spin_choose T x t (le t SPIN)
  | extr_spin_take P t SPIN =>
      exact _extr_spin.extr_spin_take P t (le t SPIN)
  | extr_spin_prophecy fn arg extrtl STEP =>
      exact _extr_spin.extr_spin_prophecy fn arg extrtl (le extrtl STEP)

@[rocq_alias not_spin]
def not_spin (tr : Tr.t.{g}) : Prop :=
  tr ≠ Tr.spin

@[rocq_alias _tr_extr_relationF]
inductive _tr_extr_relationF.{g}
    (coself self : Tr.t.{g} → ExTr.t.{g} → Prop) :
    Tr.t.{g} → ExTr.t.{g} → Prop where
  | extr_done (retv : Any.t.{g}) :
      _tr_extr_relationF coself self (Tr.done retv) (ExTr.done retv)
  | extr_abort :
      _tr_extr_relationF coself self Tr.abort ExTr.abort
  | extr_error :
      _tr_extr_relationF coself self Tr.error ExTr.error
  | extr_hang (fn : String) (I : Type (g+1)) (args : I) :
      _tr_extr_relationF coself self
        (Tr.hang (hangE.obs_hang fn I args))
        (ExTr.hang (hangE.obs_hang (prefix_io ++ fn) I args))
  | extr_interact (fn : String) (O I : Type (g+1)) (arg : O) (rv : I)
      (trtl : Tr.t.{g}) (extrtl : ExTr.t.{g})
      (TL : coself trtl extrtl) :
      _tr_extr_relationF coself self
        (Tr.interact (outinE.obs_io fn O I arg rv) trtl)
        (ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg rv) extrtl)
  | extr_case_spin (extr : ExTr.t.{g}) (SPIN : extr_spin extr) :
      _tr_extr_relationF coself self Tr.spin extr
  | extr_prophecy_ind (fn : String) (arg : Any.t.{g}) (extrtl : ExTr.t.{g})
      (tr : Tr.t.{g}) (STEP : self tr extrtl) :
      _tr_extr_relationF coself self tr
        (ExTr.interact
          (outinE.obs_io (prefix_proph ++ fn) Any.t.{g} prophUnit.{g}
            arg prophUnitVal) extrtl)
  | extr_tau_ind (extrtl : ExTr.t.{g}) (tr : Tr.t.{g})
      (STEP : self tr extrtl) :
      _tr_extr_relationF coself self tr (ExTr.tau extrtl)
  | extr_choose_ind (T : Type (g+1)) (x : T) (extrtl : ExTr.t.{g})
      (tr : Tr.t.{g}) (STEP : self tr extrtl) :
      _tr_extr_relationF coself self tr (ExTr.choose T x extrtl)
  | extr_take_ind (P : Type (g+1)) (extrtl : ExTr.t.{g})
      (tr : Tr.t.{g}) (STEP : self tr extrtl) :
      _tr_extr_relationF coself self tr (ExTr.take P extrtl)

@[rocq_alias _tr_extr_relationF_mon]
theorem _tr_extr_relationF_mon
    {coself coself' self self' : Tr.t.{g} → ExTr.t.{g} → Prop}
    (COI : coself <2= coself') (LE : self <2= self') :
    _tr_extr_relationF coself self <2= _tr_extr_relationF coself' self' := by
  intro tr extr h
  cases h with
  | extr_done retv =>
      exact _tr_extr_relationF.extr_done retv
  | extr_abort =>
      exact _tr_extr_relationF.extr_abort
  | extr_error =>
      exact _tr_extr_relationF.extr_error
  | extr_hang fn I args =>
      exact _tr_extr_relationF.extr_hang fn I args
  | extr_interact fn O I arg rv trtl extrtl TL =>
      exact _tr_extr_relationF.extr_interact fn O I arg rv trtl extrtl
        (COI trtl extrtl TL)
  | extr_case_spin extr SPIN =>
      exact _tr_extr_relationF.extr_case_spin extr SPIN
  | extr_prophecy_ind fn arg extrtl tr STEP =>
      exact _tr_extr_relationF.extr_prophecy_ind fn arg extrtl tr (LE tr extrtl STEP)
  | extr_tau_ind extrtl tr STEP =>
      exact _tr_extr_relationF.extr_tau_ind extrtl tr (LE tr extrtl STEP)
  | extr_choose_ind T x extrtl tr STEP =>
      exact _tr_extr_relationF.extr_choose_ind T x extrtl tr (LE tr extrtl STEP)
  | extr_take_ind P extrtl tr STEP =>
      exact _tr_extr_relationF.extr_take_ind P extrtl tr (LE tr extrtl STEP)

@[rocq_alias _tr_extr_relation]
inductive _tr_extr_relation.{g} (coself : Tr.t.{g} → ExTr.t.{g} → Prop) :
    Tr.t.{g} → ExTr.t.{g} → Prop where
  | extr_done (retv : Any.t.{g}) :
      _tr_extr_relation coself (Tr.done retv) (ExTr.done retv)
  | extr_abort :
      _tr_extr_relation coself Tr.abort ExTr.abort
  | extr_error :
      _tr_extr_relation coself Tr.error ExTr.error
  | extr_hang (fn : String) (I : Type (g+1)) (args : I) :
      _tr_extr_relation coself
        (Tr.hang (hangE.obs_hang fn I args))
        (ExTr.hang (hangE.obs_hang (prefix_io ++ fn) I args))
  | extr_interact (fn : String) (O I : Type (g+1)) (arg : O) (rv : I)
      (trtl : Tr.t.{g}) (extrtl : ExTr.t.{g})
      (TL : coself trtl extrtl) :
      _tr_extr_relation coself
        (Tr.interact (outinE.obs_io fn O I arg rv) trtl)
        (ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg rv) extrtl)
  | extr_case_spin (extr : ExTr.t.{g}) (SPIN : extr_spin extr) :
      _tr_extr_relation coself Tr.spin extr
  | extr_prophecy_ind (fn : String) (arg : Any.t.{g}) (extrtl : ExTr.t.{g})
      (tr : Tr.t.{g}) (STEP : _tr_extr_relation coself tr extrtl) :
      _tr_extr_relation coself tr
        (ExTr.interact
          (outinE.obs_io (prefix_proph ++ fn) Any.t.{g} prophUnit.{g}
            arg prophUnitVal) extrtl)
  | extr_tau_ind (extrtl : ExTr.t.{g}) (tr : Tr.t.{g})
      (STEP : _tr_extr_relation coself tr extrtl) :
      _tr_extr_relation coself tr (ExTr.tau extrtl)
  | extr_choose_ind (T : Type (g+1)) (x : T) (extrtl : ExTr.t.{g})
      (tr : Tr.t.{g}) (STEP : _tr_extr_relation coself tr extrtl) :
      _tr_extr_relation coself tr (ExTr.choose T x extrtl)
  | extr_take_ind (P : Type (g+1)) (extrtl : ExTr.t.{g})
      (tr : Tr.t.{g}) (STEP : _tr_extr_relation coself tr extrtl) :
      _tr_extr_relation coself tr (ExTr.take P extrtl)

@[rocq_alias _tr_extr_intro]
theorem _tr_extr_intro {coself : Tr.t.{g} → ExTr.t.{g} → Prop}
    {tr : Tr.t.{g}} {extr : ExTr.t.{g}}
    (REL : _tr_extr_relationF coself (_tr_extr_relation coself) tr extr) :
    _tr_extr_relation coself tr extr := by
  cases REL with
  | extr_done retv =>
      exact _tr_extr_relation.extr_done retv
  | extr_abort =>
      exact _tr_extr_relation.extr_abort
  | extr_error =>
      exact _tr_extr_relation.extr_error
  | extr_hang fn I args =>
      exact _tr_extr_relation.extr_hang fn I args
  | extr_interact fn O I arg rv trtl extrtl TL =>
      exact _tr_extr_relation.extr_interact fn O I arg rv trtl extrtl TL
  | extr_case_spin extr SPIN =>
      exact _tr_extr_relation.extr_case_spin extr SPIN
  | extr_prophecy_ind fn arg extrtl tr STEP =>
      exact _tr_extr_relation.extr_prophecy_ind fn arg extrtl tr STEP
  | extr_tau_ind extrtl tr STEP =>
      exact _tr_extr_relation.extr_tau_ind extrtl tr STEP
  | extr_choose_ind T x extrtl tr STEP =>
      exact _tr_extr_relation.extr_choose_ind T x extrtl tr STEP
  | extr_take_ind P extrtl tr STEP =>
      exact _tr_extr_relation.extr_take_ind P extrtl tr STEP

@[rocq_alias _tr_extr_relation_tarski]
theorem _tr_extr_relation_tarski (coself : Tr.t.{g} → ExTr.t.{g} → Prop)
    (P : Tr.t.{g} → ExTr.t.{g} → Prop)
    (SIM : _tr_extr_relationF coself P <2= P) :
    _tr_extr_relation coself <2= P := by
  intro tr extr h
  induction h with
  | extr_done retv =>
      exact SIM _ _ (_tr_extr_relationF.extr_done retv)
  | extr_abort =>
      exact SIM _ _ _tr_extr_relationF.extr_abort
  | extr_error =>
      exact SIM _ _ _tr_extr_relationF.extr_error
  | extr_hang fn I args =>
      exact SIM _ _ (_tr_extr_relationF.extr_hang fn I args)
  | extr_interact fn O I arg rv trtl extrtl TL =>
      exact SIM _ _ (_tr_extr_relationF.extr_interact fn O I arg rv trtl extrtl TL)
  | extr_case_spin extr SPIN =>
      exact SIM _ _ (_tr_extr_relationF.extr_case_spin extr SPIN)
  | extr_prophecy_ind fn arg extrtl tr STEP IH =>
      exact SIM _ _ (_tr_extr_relationF.extr_prophecy_ind fn arg extrtl tr IH)
  | extr_tau_ind extrtl tr STEP IH =>
      exact SIM _ _ (_tr_extr_relationF.extr_tau_ind extrtl tr IH)
  | extr_choose_ind T x extrtl tr STEP IH =>
      exact SIM _ _ (_tr_extr_relationF.extr_choose_ind T x extrtl tr IH)
  | extr_take_ind P' extrtl tr STEP IH =>
      exact SIM _ _ (_tr_extr_relationF.extr_take_ind P' extrtl tr IH)

@[rocq_alias tr_extr_relation]
def tr_extr_relation : Tr.t.{g} → ExTr.t.{g} → Prop :=
  paco2 _tr_extr_relation Bot2

@[rocq_alias _tr_extr_relation_mon]
theorem _tr_extr_relation_mon : monotone2 (@_tr_extr_relation.{g}) := by
  intro tr extr r r' h le
  exact _tr_extr_relation_tarski r (_tr_extr_relation r') (by
    intro tr extr REL
    exact _tr_extr_intro
      (_tr_extr_relationF_mon le (fun _ _ h => h) tr extr REL)) tr extr h

private theorem upaco_tr_extr_to_tr_extr {tr : Tr.t.{g}} {extr : ExTr.t.{g}} :
    upaco2 (@_tr_extr_relation.{g}) Bot2 tr extr → tr_extr_relation tr extr := by
  intro h
  cases h with
  | inl hp => exact hp
  | inr hb => exact False.elim hb

private theorem tr_extr_relation_step {tr : Tr.t.{g}} {extr : ExTr.t.{g}}
    (H : tr_extr_relation tr extr) :
    _tr_extr_relation (upaco2 (@_tr_extr_relation.{g}) Bot2) tr extr :=
  paco2_unfold (@_tr_extr_relation.{g}) _tr_extr_relation_mon Bot2 tr extr H

private theorem tr_extr_relation_lift {r : Tr.t.{g} → ExTr.t.{g} → Prop}
    {tr : Tr.t.{g}} {extr : ExTr.t.{g}} (H : tr_extr_relation tr extr) :
    paco2 (@_tr_extr_relation.{g}) r tr extr :=
  paco2_mon (@_tr_extr_relation.{g}) tr extr Bot2 r H
    (fun _ _ hbot => False.elim hbot)

private theorem tr_extr_relation_step_current
    {r : Tr.t.{g} → ExTr.t.{g} → Prop}
    {tr : Tr.t.{g}} {extr : ExTr.t.{g}}
    (H : paco2 (@_tr_extr_relation.{g}) r tr extr) :
    _tr_extr_relation (upaco2 (@_tr_extr_relation.{g}) r) tr extr :=
  paco2_unfold (@_tr_extr_relation.{g}) _tr_extr_relation_mon r tr extr H

@[rocq_alias tr_extr_relation_ind]
theorem tr_extr_relation_ind (P : Tr.t.{g} → ExTr.t.{g} → Prop)
    (SIM : _tr_extr_relationF tr_extr_relation
      (fun tr extr => tr_extr_relation tr extr ∧ P tr extr) <2= P) :
    tr_extr_relation <2= P := by
  intro tr extr PR
  have hunfold :
      _tr_extr_relation (upaco2 (@_tr_extr_relation.{g}) Bot2) tr extr :=
    paco2_unfold (@_tr_extr_relation.{g}) _tr_extr_relation_mon Bot2 tr extr PR
  let Q : Tr.t.{g} → ExTr.t.{g} → Prop :=
    fun tr extr => tr_extr_relation tr extr ∧ P tr extr
  have hQ : Q tr extr := by
    apply _tr_extr_relation_tarski (upaco2 (@_tr_extr_relation.{g}) Bot2) Q
    · intro tr extr REL
      constructor
      · apply paco2_fold
        exact _tr_extr_intro
          (_tr_extr_relationF_mon (fun _ _ h => h)
            (fun tr extr h =>
              paco2_unfold (@_tr_extr_relation.{g}) _tr_extr_relation_mon
                Bot2 tr extr h.1) tr extr REL)
      · apply SIM
        exact _tr_extr_relationF_mon
          (fun _ _ h => upaco_tr_extr_to_tr_extr h)
          (fun _ _ h => h) tr extr REL
    · exact hunfold
  exact hQ.2

@[rocq_alias tr_extr_relation_indC]
def tr_extr_relation_indC (rel : Tr.t.{g} → ExTr.t.{g} → Prop) :
    Tr.t.{g} → ExTr.t.{g} → Prop :=
  gupaco2 (@_tr_extr_relation.{g}) (cpn2 (@_tr_extr_relation.{g})) rel

@[rocq_alias tr_extr_relation_indC_mon]
theorem tr_extr_relation_indC_mon : monotone2 (@tr_extr_relation_indC.{g}) := by
  intro tr extr r r' h le
  unfold tr_extr_relation_indC at h ⊢
  exact gupaco2_mon h le

@[rocq_alias tr_extr_relation_indC_spec]
theorem tr_extr_relation_indC_spec :
    (@tr_extr_relation_indC.{g}) <3=
      gupaco2 (@_tr_extr_relation.{g}) (cpn2 (@_tr_extr_relation.{g})) := by
  intro rel tr extr h
  exact h

def proph_call_core.{g} (fn : String) (arg : Any.t.{g}) :
    Citree.{g} coreE.{g} prophUnit.{g} :=
  ITree.trigger (E := coreE.{g}) prophUnit.{g}
    (coreE.IO (O := Any.t.{g}) (I := prophUnit.{g}) (prefix_proph ++ fn) arg)

@[rocq_alias _comp_sim]
inductive _comp_sim (coself : Beh.L.{g} → Beh.L.{g} → Prop) :
    Beh.L.{g} → Beh.L.{g} → Prop where
  | comp_ret (retv : Any.t.{g}) :
      _comp_sim coself
        (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)
        (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)
  | comp_tau (itr_src itr_tgt : Beh.L.{g}) (NEXT : coself itr_src itr_tgt) :
      _comp_sim coself (Tau itr_src) (Tau itr_tgt)
  | comp_choose (X : Type (g+1)) (ktr_src ktr_tgt : X → Beh.L.{g})
      (NEXT : ∀ x, coself (ktr_src x) (ktr_tgt x)) :
      _comp_sim coself
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) ktr_src)
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) ktr_tgt)
  | comp_take (P : Prop)
      (ktr_src ktr_tgt : EventProp.{g} P → Beh.L.{g})
      (NEXT : ∀ x, coself (ktr_src x) (ktr_tgt x)) :
      _comp_sim coself
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) (EventProp.{g} P)
            (coreE.Take (EventProp.{g} P))) ktr_src)
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) (EventProp.{g} P)
            (coreE.Take (EventProp.{g} P))) ktr_tgt)
  | comp_io (O I : Type (g+1)) (fn : String) (arg : O)
      (ktr_src ktr_tgt : I → Beh.L.{g})
      (NEXT : ∀ x, coself (ktr_src x) (ktr_tgt x)) :
      _comp_sim coself
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) fn arg)) ktr_src)
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) (prefix_io ++ fn) arg)) ktr_tgt)
  | comp_prophecy (fn : String) (arg : Any.t.{g})
      (itr_src itr_tgt : Beh.L.{g}) (NEXT : coself itr_src itr_tgt) :
      _comp_sim coself (Tau itr_src)
        (proph_call_core fn arg ;;; Tau (Tau itr_tgt))

@[rocq_alias comp_sim]
def comp_sim : Beh.L.{g} → Beh.L.{g} → Prop :=
  paco2 _comp_sim Bot2

@[rocq_alias comp_sim_mon]
theorem comp_sim_mon : monotone2 (@_comp_sim.{g}) := by
  intro src tgt r r' h le
  cases h with
  | comp_ret retv =>
      exact _comp_sim.comp_ret retv
  | comp_tau itr_src itr_tgt NEXT =>
      exact _comp_sim.comp_tau itr_src itr_tgt (le itr_src itr_tgt NEXT)
  | comp_choose X ktr_src ktr_tgt NEXT =>
      exact _comp_sim.comp_choose X ktr_src ktr_tgt
        (fun x => le (ktr_src x) (ktr_tgt x) (NEXT x))
  | comp_take P ktr_src ktr_tgt NEXT =>
      exact _comp_sim.comp_take P ktr_src ktr_tgt
        (fun x => le (ktr_src x) (ktr_tgt x) (NEXT x))
  | comp_io O I fn arg ktr_src ktr_tgt NEXT =>
      exact _comp_sim.comp_io O I fn arg ktr_src ktr_tgt
        (fun x => le (ktr_src x) (ktr_tgt x) (NEXT x))
  | comp_prophecy fn arg itr_src itr_tgt NEXT =>
      exact _comp_sim.comp_prophecy fn arg itr_src itr_tgt (le itr_src itr_tgt NEXT)

@[rocq_alias beh_adeq_state_normal]
abbrev beh_adeq_state_normal.{g} : Type (g+2) :=
  { st : Beh.L.{g} × Beh.L.{g} × Tr.t.{g} //
    comp_sim st.1 st.2.1 ∧ Beh.of_itree st.1 st.2.2 }

@[rocq_alias beh_adeq_cont]
abbrev beh_adeq_cont.{g} : Type (g+2) :=
  List (ExTr._op.{g} ⊕ Prop)

@[rocq_alias beh_adeq_state]
abbrev beh_adeq_state.{g} : Type (g+2) :=
  beh_adeq_cont.{g} × (beh_adeq_state_normal.{g} ⊕ Tr.t.{g})

abbrev ioTreeEx.{g} {O I : Type (g+1)} (fn : String) (args : O)
    (k : I → Beh.L.{g}) : Beh.L.{g} :=
  ITree.bind
    (ITree.trigger (E := coreE.{g}) I (coreE.IO (O := O) (I := I) fn args)) k

abbrev chooseTreeEx.{g} (X : Type (g+1))
    (k : X → Beh.L.{g}) : Beh.L.{g} :=
  ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) k

abbrev takeTreeEx.{g} (X : Type (g+1))
    (k : X → Beh.L.{g}) : Beh.L.{g} :=
  ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Take X)) k

abbrev takePropTreeEx.{g} (P : Prop)
    (k : EventProp.{g} P → Beh.L.{g}) : Beh.L.{g} :=
  takeTreeEx (EventProp.{g} P) k

def eventPropVal.{g} {P : Prop} (p : P) : EventProp.{g} P :=
  ULift.up (PLift.up p)

private theorem eventProp_false_elim {P : Prop} (contra : P → False) :
    EventProp.{g} P → False := by
  intro p
  exact contra p.down.down

@[rocq_alias steps_silent]
inductive steps_silent (tr : Tr.t.{g}) (itrs_final : Beh.L.{g} × Beh.L.{g}) :
    Beh.L.{g} × Beh.L.{g} → beh_adeq_cont.{g} → Prop where
  | steps_silent_ret (retv : Any.t.{g})
      (RET_OP : tr = Tr.done retv)
      (RET_FINAL :
        itrs_final =
          (Ret (E := coreE.{g}) (R := Any.t.{g}) retv,
           Ret (E := coreE.{g}) (R := Any.t.{g}) retv)) :
      steps_silent tr itrs_final itrs_final [Sum.inl (ExTr._op._done retv)]
  | steps_silent_abort
      (ABORT_OP : tr = Tr.abort) :
      steps_silent tr itrs_final itrs_final [Sum.inl ExTr._op._abort]
  | steps_silent_hang (O I : Type (g+1)) (fn : String) (args : O)
      (ktr1 ktr2 : I → Beh.L.{g})
      (HANG_OP : tr = Tr.hang (hangE.obs_hang fn O args))
      (HANG_FINAL :
        itrs_final =
          (ioTreeEx fn args ktr1, ioTreeEx (prefix_io ++ fn) args ktr2)) :
      steps_silent tr itrs_final itrs_final
        [Sum.inl (ExTr._op._hang (hangE.obs_hang (prefix_io ++ fn) O args))]
  | steps_silent_interact (O I : Type (g+1)) (fn : String) (args : O)
      (retv : I) (ktr1 ktr2 : I → Beh.L.{g}) (trtl : Tr.t.{g})
      (INTERACT_OP : tr = Tr.interact (outinE.obs_io fn O I args retv) trtl)
      (INTERACT_FINAL :
        itrs_final =
          (ioTreeEx fn args ktr1, ioTreeEx (prefix_io ++ fn) args ktr2)) :
      steps_silent tr itrs_final itrs_final
        [Sum.inl (ExTr._op._interact
          (outinE.obs_io (prefix_io ++ fn) O I args retv))]
  | steps_silent_choose (X : Type (g+1)) (x : X)
      (l : beh_adeq_cont.{g}) (ktr1 ktr2 : X → Beh.L.{g})
      (SELF : steps_silent tr itrs_final (ktr1 x, ktr2 x) l) :
      steps_silent tr itrs_final
        (chooseTreeEx X ktr1, chooseTreeEx X ktr2)
        (Sum.inl (ExTr._op._choose X x) :: l)
  | steps_silent_tau (l : beh_adeq_cont.{g}) (itr1 itr2 : Beh.L.{g})
      (SELF : steps_silent tr itrs_final (itr1, itr2) l) :
      steps_silent tr itrs_final (Tau itr1, Tau itr2)
        (Sum.inl ExTr._op._tau :: l)
  | steps_silent_take_success (P : Prop) (p : P)
      (l : beh_adeq_cont.{g})
      (ktr1 ktr2 : EventProp.{g} P → Beh.L.{g})
      (SELF : steps_silent tr itrs_final
        (ktr1 (eventPropVal.{g} p), ktr2 (eventPropVal.{g} p)) l) :
      steps_silent tr itrs_final
        (takePropTreeEx P ktr1, takePropTreeEx P ktr2)
        (Sum.inl (ExTr._op._take (EventProp.{g} P)) :: l)
  | steps_silent_take_ub (P : Prop) (contra : P → False)
      (ktr1 ktr2 : EventProp.{g} P → Beh.L.{g})
      (UB_FINAL : itrs_final = (takePropTreeEx P ktr1, takePropTreeEx P ktr2)) :
      steps_silent tr itrs_final itrs_final [Sum.inr P]
  | steps_silent_proph (fn : String) (args : Any.t.{g})
      (l : beh_adeq_cont.{g}) (itr1 itr2 : Beh.L.{g})
      (SELF : steps_silent tr itrs_final (Tau (Tau itr1), Tau (Tau itr2)) l) :
      steps_silent tr itrs_final
        (Tau itr1, proph_call_core fn args ;;; Tau (Tau itr2))
        (Sum.inl
          (ExTr._op._interact
            (outinE.obs_io (prefix_proph ++ fn) Any.t.{g} prophUnit.{g}
              args prophUnitVal)) :: l)

@[rocq_alias transition]
def transition (hd : ExTr._op.{g} ⊕ Prop) (cont : beh_adeq_state.{g}) :
    ExCoU._co ExTr._t.{g} beh_adeq_state.{g} :=
  match hd with
  | Sum.inl (ExTr._op._done retv) =>
      ExCoU._co.ccons (ExTr._op._done retv) ExTr.void_recT
  | Sum.inl ExTr._op._abort =>
      ExCoU._co.ccons ExTr._op._abort ExTr.void_recT
  | Sum.inl ExTr._op._error =>
      ExCoU._co.ccons ExTr._op._error ExTr.void_recT
  | Sum.inl (ExTr._op._hang hange) =>
      ExCoU._co.ccons (ExTr._op._hang hange) ExTr.void_recT
  | Sum.inl (ExTr._op._interact outine) =>
      ExCoU._co.ccons (ExTr._op._interact outine) (fun _ => cont)
  | Sum.inl ExTr._op._tau =>
      ExCoU._co.ccons ExTr._op._tau (fun _ => cont)
  | Sum.inl (ExTr._op._choose X x) =>
      ExCoU._co.ccons (ExTr._op._choose X x) (fun _ => cont)
  | Sum.inl (ExTr._op._take P) =>
      ExCoU._co.ccons (ExTr._op._take P) (fun _ => cont)
  | Sum.inr P =>
      ExCoU._co.ccons (ExTr._op._take (EventProp.{g} P)) (fun _ => cont)

def unitAny.{g} : Any.t.{g} :=
  Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())

@[rocq_alias dummy_cont]
def dummy_cont : beh_adeq_state_normal.{g} :=
  ⟨(Ret (E := coreE.{g}) (R := Any.t.{g}) unitAny,
    Ret (E := coreE.{g}) (R := Any.t.{g}) unitAny,
    Tr.done unitAny), by
      constructor
      · apply paco2_fold
        exact _comp_sim.comp_ret unitAny
      · apply paco2_fold
        exact Beh._of_itree.sb_final unitAny⟩

@[rocq_alias beh_adeq_rel]
inductive beh_adeq_rel :
    beh_adeq_state.{g} → ExCoU._co ExTr._t.{g} beh_adeq_state.{g} → Prop where
  | beh_adeq_interact (O I : Type (g+1)) (fn : String) (args : O) (retv : I)
      (ktr1 ktr2 : I → Beh.L.{g}) (itr1 itr2 : Beh.L.{g})
      (hd : ExTr._op.{g} ⊕ Prop) (l : beh_adeq_cont.{g})
      (evs : Tr.t.{g}) (PF_before PF_after)
      (STEP : steps_silent (Tr.interact (outinE.obs_io fn O I args retv) evs)
        (ioTreeEx fn args ktr1, ioTreeEx (prefix_io ++ fn) args ktr2)
        (itr1, itr2) (hd :: l)) :
      beh_adeq_rel
        ([], Sum.inl
          (⟨(itr1, itr2, Tr.interact (outinE.obs_io fn O I args retv) evs),
            PF_before⟩ : beh_adeq_state_normal.{g}))
        (transition hd
          (l, Sum.inl
            (⟨(ktr1 retv, ktr2 retv, evs), PF_after⟩ :
              beh_adeq_state_normal.{g})))
  | beh_adeq_hang (O I : Type (g+1)) (fn : String) (args : O)
      (ktr1 ktr2 : I → Beh.L.{g}) (itr1 itr2 : Beh.L.{g})
      (hd : ExTr._op.{g} ⊕ Prop) (l : beh_adeq_cont.{g}) (PF_before)
      (STEP : steps_silent (Tr.hang (hangE.obs_hang fn O args))
        (ioTreeEx fn args ktr1, ioTreeEx (prefix_io ++ fn) args ktr2)
        (itr1, itr2) (hd :: l)) :
      beh_adeq_rel
        ([], Sum.inl
          (⟨(itr1, itr2, Tr.hang (hangE.obs_hang fn O args)), PF_before⟩ :
            beh_adeq_state_normal.{g}))
        (transition hd (l, Sum.inl dummy_cont))
  | beh_adeq_done (r : Any.t.{g}) (itr1 itr2 : Beh.L.{g})
      (hd : ExTr._op.{g} ⊕ Prop) (l : beh_adeq_cont.{g}) (PF_before)
      (STEP : steps_silent (Tr.done r)
        (Ret (E := coreE.{g}) (R := Any.t.{g}) r,
         Ret (E := coreE.{g}) (R := Any.t.{g}) r)
        (itr1, itr2) (hd :: l)) :
      beh_adeq_rel
        ([], Sum.inl
          (⟨(itr1, itr2, Tr.done r), PF_before⟩ : beh_adeq_state_normal.{g}))
        (transition hd (l, Sum.inl dummy_cont))
  | beh_adeq_abort (itr1 itr2 : Beh.L.{g}) (PF_before) :
      beh_adeq_rel
        ([], Sum.inl
          (⟨(itr1, itr2, Tr.abort), PF_before⟩ : beh_adeq_state_normal.{g}))
        (ExCoU._co.ccons ExTr._op._abort ExTr.void_recT)
  | beh_adeq_take_ub (tr : Tr.t.{g}) (P : Prop) (FLS : P → False)
      (ktr_final1 ktr_final2 : EventProp.{g} P → Beh.L.{g})
      (itr1 itr2 : Beh.L.{g})
      (hd : ExTr._op.{g} ⊕ Prop) (l : beh_adeq_cont.{g}) (PF_before)
      (STEP : steps_silent tr
        (takePropTreeEx P ktr_final1, takePropTreeEx P ktr_final2)
        (itr1, itr2) (hd :: l)) :
      beh_adeq_rel
        ([], Sum.inl (⟨(itr1, itr2, tr), PF_before⟩ :
          beh_adeq_state_normal.{g}))
        (transition hd (l, Sum.inr tr))
  | beh_adeq_ind (hd : ExTr._op.{g} ⊕ Prop)
      (tl : beh_adeq_cont.{g}) (state : beh_adeq_state_normal.{g} ⊕ Tr.t.{g}) :
      beh_adeq_rel (hd :: tl, state) (transition hd (tl, state))
  | beh_adeq_proph_spin (fn : String) (args : Any.t.{g})
      (itr itr_p : Beh.L.{g}) (PF PF2) :
      beh_adeq_rel
        ([], Sum.inl
          (⟨(Tau itr, proph_call_core fn args ;;; Tau (Tau itr_p), Tr.spin), PF⟩ :
            beh_adeq_state_normal.{g}))
        (ExCoU._co.ccons
          (ExTr._op._interact
            (outinE.obs_io (prefix_proph ++ fn) Any.t.{g} prophUnit.{g}
              args prophUnitVal))
          (fun _ =>
            ([], Sum.inl
              (⟨(Tau (Tau itr), Tau (Tau itr_p), Tr.spin), PF2⟩ :
                beh_adeq_state_normal.{g}))))
  | beh_adeq_tau_spin (itr itr_p : Beh.L.{g}) (PF PF2) :
      beh_adeq_rel
        ([], Sum.inl
          (⟨(Tau itr, Tau itr_p, Tr.spin), PF⟩ : beh_adeq_state_normal.{g}))
        (ExCoU._co.ccons ExTr._op._tau
          (fun _ =>
            ([], Sum.inl
              (⟨(itr, itr_p, Tr.spin), PF2⟩ : beh_adeq_state_normal.{g}))))
  | beh_adeq_choose_spin (X : Type (g+1)) (x : X)
      (ktr ktr_p : X → Beh.L.{g}) (PF PF2)
      (STEP : Beh.of_itree (ktr x) Tr.spin) :
      beh_adeq_rel
        ([], Sum.inl
          (⟨(chooseTreeEx X ktr, chooseTreeEx X ktr_p, Tr.spin), PF⟩ :
            beh_adeq_state_normal.{g}))
        (ExCoU._co.ccons (ExTr._op._choose X x)
          (fun _ =>
            ([], Sum.inl
              (⟨(ktr x, ktr_p x, Tr.spin), PF2⟩ :
                beh_adeq_state_normal.{g}))))
  | beh_adeq_take_spin (P : Prop) (x : P)
      (ktr ktr_p : EventProp.{g} P → Beh.L.{g}) (PF PF2) :
      beh_adeq_rel
        ([], Sum.inl
          (⟨(takePropTreeEx P ktr, takePropTreeEx P ktr_p, Tr.spin), PF⟩ :
            beh_adeq_state_normal.{g}))
        (ExCoU._co.ccons (ExTr._op._take (EventProp.{g} P))
          (fun _ =>
            ([], Sum.inl
              (⟨(ktr (eventPropVal.{g} x), ktr_p (eventPropVal.{g} x),
                Tr.spin), PF2⟩ : beh_adeq_state_normal.{g}))))
  | beh_adeq_ub_ret (retv : Any.t.{g}) :
      beh_adeq_rel ([], Sum.inr (Tr.done retv))
        (ExCoU._co.ccons (ExTr._op._done retv) ExTr.void_recT)
  | beh_adeq_ub_abort :
      beh_adeq_rel ([], Sum.inr Tr.abort)
        (ExCoU._co.ccons ExTr._op._abort ExTr.void_recT)
  | beh_adeq_ub_error :
      beh_adeq_rel ([], Sum.inr Tr.error)
        (ExCoU._co.ccons ExTr._op._error ExTr.void_recT)
  | beh_adeq_ub_spin :
      beh_adeq_rel ([], Sum.inr Tr.spin)
        (ExCoU._co.ccons ExTr._op._tau (fun _ => ([], Sum.inr Tr.spin)))
  | beh_adeq_ub_hang (O : Type (g+1)) (fn : String) (args : O) :
      beh_adeq_rel ([], Sum.inr (Tr.hang (hangE.obs_hang fn O args)))
        (ExCoU._co.ccons
          (ExTr._op._hang (hangE.obs_hang (prefix_io ++ fn) O args))
          ExTr.void_recT)
  | beh_adeq_ub_io (O I : Type (g+1)) (fn : String) (args : O)
      (retv : I) (tr : Tr.t.{g}) :
      beh_adeq_rel
        ([], Sum.inr (Tr.interact (outinE.obs_io fn O I args retv) tr))
        (ExCoU._co.ccons
          (ExTr._op._interact
            (outinE.obs_io (prefix_io ++ fn) O I args retv))
          (fun _ => ([], Sum.inr tr)))

private theorem upaco_beh_to_beh {itr : Beh.L.{g}} {tr : Tr.t.{g}} :
    upaco2 Beh._of_itree Bot2 itr tr → Beh.of_itree itr tr := by
  intro h
  cases h with
  | inl hp => exact hp
  | inr hb => exact False.elim hb

private theorem ret_ne_tau_ex {retv : Any.t.{g}} {t : Beh.L.{g}} :
    Ret (E := coreE.{g}) (R := Any.t.{g}) retv ≠ Tau t := by
  intro h
  have ho := congrArg observe h
  unfold Ret Tau at ho
  simp at ho

private theorem tau_inj_ex {t t' : Beh.L.{g}} (h : Tau t = Tau t') : t = t' := by
  have ho := congrArg observe h
  unfold Tau at ho
  simp at ho
  exact ho

private theorem ioTreeEx_ne_tau {O I : Type (g+1)} {fn : String} {args : O}
    {k : I → Beh.L.{g}} {t : Beh.L.{g}} :
    ioTreeEx fn args k ≠ Tau t := by
  intro h
  unfold ioTreeEx at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis Tau at ho
  simp at ho

private theorem chooseTreeEx_ne_tau {X : Type (g+1)}
    {k : X → Beh.L.{g}} {t : Beh.L.{g}} :
    chooseTreeEx X k ≠ Tau t := by
  intro h
  unfold chooseTreeEx at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis Tau at ho
  simp at ho

private theorem takeTreeEx_ne_tau {X : Type (g+1)}
    {k : X → Beh.L.{g}} {t : Beh.L.{g}} :
    takeTreeEx X k ≠ Tau t := by
  intro h
  unfold takeTreeEx at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis Tau at ho
  simp at ho

private theorem ret_inj_ex {a b : Any.t.{g}}
    (h : Ret (E := coreE.{g}) (R := Any.t.{g}) a =
      Ret (E := coreE.{g}) (R := Any.t.{g}) b) :
    a = b := by
  have ho := congrArg observe h
  unfold Ret at ho
  simp at ho
  exact ho

private theorem ret_ne_ioTreeEx {O I : Type (g+1)} {fn : String} {args : O}
    {k : I → Beh.L.{g}} {retv : Any.t.{g}} :
    Ret (E := coreE.{g}) (R := Any.t.{g}) retv ≠ ioTreeEx fn args k := by
  intro h
  unfold ioTreeEx at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Ret Vis at ho
  simp at ho

private theorem ret_ne_chooseTreeEx {X : Type (g+1)} {k : X → Beh.L.{g}}
    {retv : Any.t.{g}} :
    Ret (E := coreE.{g}) (R := Any.t.{g}) retv ≠ chooseTreeEx X k := by
  intro h
  unfold chooseTreeEx at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Ret Vis at ho
  simp at ho

private theorem ret_ne_takeTreeEx {X : Type (g+1)} {k : X → Beh.L.{g}}
    {retv : Any.t.{g}} :
    Ret (E := coreE.{g}) (R := Any.t.{g}) retv ≠ takeTreeEx X k := by
  intro h
  unfold takeTreeEx at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Ret Vis at ho
  simp at ho

private theorem chooseTreeEx_ne_ioTreeEx {X : Type (g+1)} {k : X → Beh.L.{g}}
    {O I : Type (g+1)} {fn : String} {args : O} {kio : I → Beh.L.{g}} :
    chooseTreeEx X k ≠ ioTreeEx fn args kio := by
  intro h
  unfold chooseTreeEx ioTreeEx at h
  repeat rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis at ho
  simp at ho
  rcases ho with ⟨hX, hev, _⟩
  subst hX
  cases hev

private theorem takeTreeEx_ne_ioTreeEx {X : Type (g+1)} {k : X → Beh.L.{g}}
    {O I : Type (g+1)} {fn : String} {args : O} {kio : I → Beh.L.{g}} :
    takeTreeEx X k ≠ ioTreeEx fn args kio := by
  intro h
  unfold takeTreeEx ioTreeEx at h
  repeat rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis at ho
  simp at ho
  rcases ho with ⟨hX, hev, _⟩
  subst hX
  cases hev

private theorem takeTreeEx_ne_chooseTreeEx {Y : Type (g+1)} {ktake : Y → Beh.L.{g}}
    {X : Type (g+1)} {k : X → Beh.L.{g}} :
    takeTreeEx Y ktake ≠ chooseTreeEx X k := by
  intro h
  unfold takeTreeEx chooseTreeEx at h
  repeat rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis at ho
  simp at ho
  rcases ho with ⟨hX, hev, _⟩
  subst hX
  cases hev

private theorem ioTreeEx_ne_chooseTreeEx {O I : Type (g+1)} {fn : String}
    {args : O} {kio : I → Beh.L.{g}} {X : Type (g+1)} {k : X → Beh.L.{g}} :
    ioTreeEx fn args kio ≠ chooseTreeEx X k := by
  intro h
  exact chooseTreeEx_ne_ioTreeEx h.symm

private theorem ioTreeEx_ne_takeTreeEx {O I : Type (g+1)} {fn : String}
    {args : O} {kio : I → Beh.L.{g}} {X : Type (g+1)} {k : X → Beh.L.{g}} :
    ioTreeEx fn args kio ≠ takeTreeEx X k := by
  intro h
  exact takeTreeEx_ne_ioTreeEx h.symm

private theorem chooseTreeEx_ne_takeTreeEx {X : Type (g+1)} {k : X → Beh.L.{g}}
    {Y : Type (g+1)} {ktake : Y → Beh.L.{g}} :
    chooseTreeEx X k ≠ takeTreeEx Y ktake := by
  intro h
  exact takeTreeEx_ne_chooseTreeEx h.symm

private theorem chooseTreeEx_inj {X : Type (g+1)} {k₁ k₂ : X → Beh.L.{g}}
    (h : chooseTreeEx X k₁ = chooseTreeEx X k₂) :
    k₁ = k₂ := by
  unfold chooseTreeEx at h
  repeat rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis at ho
  simp at ho
  exact ho

private theorem takeTreeEx_inj {X : Type (g+1)} {k₁ k₂ : X → Beh.L.{g}}
    (h : takeTreeEx X k₁ = takeTreeEx X k₂) :
    k₁ = k₂ := by
  unfold takeTreeEx at h
  repeat rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis at ho
  simp at ho
  exact ho

private theorem prophTree_ne_tau {fn : String} {arg : Any.t.{g}}
    {itr t : Beh.L.{g}} :
    (proph_call_core fn arg ;;; Tau (Tau itr)) ≠ Tau t := by
  intro h
  unfold proph_call_core at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis Tau at ho
  simp at ho

private theorem prophTree_tail_inj {fn fn' : String} {arg arg' : Any.t.{g}}
    {itr itr' : Beh.L.{g}}
    (h : (proph_call_core fn arg ;;; Tau (Tau itr)) =
      (proph_call_core fn' arg' ;;; Tau (Tau itr'))) :
    itr = itr' := by
  unfold proph_call_core at h
  repeat rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis at ho
  simp at ho
  rcases ho with ⟨⟨hfn, harg⟩, hkEq⟩
  have hTau : Tau (Tau itr) = Tau (Tau itr') := congrFun hkEq prophUnitVal
  exact tau_inj_ex (tau_inj_ex hTau)

private theorem tr_interact_obs_io_inj {O I : Type (g+1)} {fn : String}
    {args : O} {rv ret : I} {evs tr : Tr.t.{g}}
    (HTR : Tr.interact (outinE.obs_io fn O I args rv) evs =
      Tr.interact (outinE.obs_io fn O I args ret) tr) :
    rv = ret ∧ evs = tr := by
  have hd := congrArg PFunctor.M.dest HTR
  unfold Tr.interact Tr.mk at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst
  have Hrv : rv = ret := by
    apply Tr.Shape.noConfusion (P := rv = ret) hfst
    intro hobs
    apply outinE.noConfusion (P := rv = ret) hobs
    intro hfn hO hI hargs hrv
    cases hfn
    cases hO
    cases hI
    cases hargs
    exact eq_of_heq hrv
  have HTR' : Tr.interact (outinE.obs_io fn O I args ret) evs =
      Tr.interact (outinE.obs_io fn O I args ret) tr := by
    simpa [Hrv] using HTR
  have hobj := by
    unfold Tr.interact Tr.mk at HTR'
    exact PFunctor.M.mk_inj HTR'
  change ((⟨Tr.Shape.interact (outinE.obs_io fn O I args ret),
      fun _ : Tr.Children (Tr.Shape.interact (outinE.obs_io fn O I args ret)) => evs⟩ :
      Sigma (fun sh : Tr.Shape.{g} => Tr.Children sh → Tr.t.{g})) =
    (⟨Tr.Shape.interact (outinE.obs_io fn O I args ret),
      fun _ : Tr.Children (Tr.Shape.interact (outinE.obs_io fn O I args ret)) => tr⟩ :
      Sigma (fun sh : Tr.Shape.{g} => Tr.Children sh → Tr.t.{g}))) at hobj
  rw [Sigma.ext_iff] at hobj
  rcases hobj with ⟨_, hsnd⟩
  have Hevs : evs = tr := by
    have hfun : (fun _ : PUnit.{g+3} => evs) =
        (fun _ : PUnit.{g+3} => tr) := heq_iff_eq.mp hsnd
    exact congrFun hfun PUnit.unit
  exact ⟨Hrv, Hevs⟩

private theorem tr_interact_tail_inj {hd hd' : outinE.{g}} {evs tr : Tr.t.{g}}
    (HTR : Tr.interact hd evs = Tr.interact hd' tr) :
    evs = tr := by
  have hobj := by
    unfold Tr.interact Tr.mk at HTR
    exact PFunctor.M.mk_inj HTR
  change ((⟨Tr.Shape.interact hd,
      fun _ : Tr.Children (Tr.Shape.interact hd) => evs⟩ :
      Sigma (fun sh : Tr.Shape.{g} => Tr.Children sh → Tr.t.{g})) =
    (⟨Tr.Shape.interact hd',
      fun _ : Tr.Children (Tr.Shape.interact hd') => tr⟩ :
      Sigma (fun sh : Tr.Shape.{g} => Tr.Children sh → Tr.t.{g}))) at hobj
  rw [Sigma.ext_iff] at hobj
  rcases hobj with ⟨hshape, hsnd⟩
  have hfun : (fun _ : PUnit.{g+3} => evs) =
      (fun _ : PUnit.{g+3} => tr) := heq_iff_eq.mp hsnd
  exact congrFun hfun PUnit.unit

private theorem tr_done_inj {retv retv' : Any.t.{g}}
    (h : Tr.done retv = Tr.done retv') :
    retv = retv' := by
  have hd := congrArg PFunctor.M.dest h
  unfold Tr.done Tr.mk at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst
  apply Tr.Shape.noConfusion (P := retv = retv') hfst
  intro hret
  exact hret

private theorem tr_spin_ne_done {retv : Any.t.{g}} :
    Tr.spin ≠ Tr.done retv := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold Tr.spin Tr.done Tr.mk at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem tr_spin_ne_abort : Tr.spin.{g} ≠ Tr.abort := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold Tr.spin Tr.abort Tr.mk at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem tr_spin_ne_error : Tr.spin.{g} ≠ Tr.error := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold Tr.spin Tr.error Tr.mk at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem tr_spin_ne_hang {O : Type (g+1)} {fn : String} {args : O} :
    Tr.spin ≠ Tr.hang (hangE.obs_hang fn O args) := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold Tr.spin Tr.hang Tr.mk at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem tr_spin_ne_interact {O I : Type (g+1)} {fn : String}
    {args : O} {rv : I} {tr : Tr.t.{g}} :
    Tr.spin ≠ Tr.interact (outinE.obs_io fn O I args rv) tr := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold Tr.spin Tr.interact Tr.mk at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

@[rocq_alias beh_tau_bind]
theorem beh_tau_bind (itr : Beh.L.{g}) (tr : Tr.t.{g})
    (SIM : Beh.of_itree (Tau itr) tr) :
    Beh.of_itree itr tr := by
  let P : Beh.L.{g} → Tr.t.{g} → Prop :=
    fun t tr => ∀ itr0, t = Tau itr0 → Beh.of_itree itr0 tr
  have hP : Beh.of_itree <2= P := by
    apply Beh.of_itree_ind P
    intro t tr PR itr0 HT
    cases PR with
    | sb_final retv =>
        exact False.elim (ret_ne_tau_ex HT)
    | sb_abort t =>
        apply paco2_fold
        exact Beh._of_itree.sb_abort itr0
    | sb_spin t SPIN =>
        subst HT
        apply paco2_fold
        exact Beh._of_itree.sb_spin itr0 (spin_tau itr0 SPIN)
    | sb_tau t evs STEP =>
        have Ht : t = itr0 := tau_inj_ex HT
        subst Ht
        exact STEP.1
    | sb_hang O I fn args k =>
        exact False.elim (ioTreeEx_ne_tau (O := O) (I := I) (fn := fn)
          (args := args) (k := k) HT)
    | sb_interact O I fn args rv evs k TL =>
        exact False.elim (ioTreeEx_ne_tau (O := O) (I := I) (fn := fn)
          (args := args) (k := k) HT)
    | sb_choose X k evs x STEP =>
        exact False.elim (chooseTreeEx_ne_tau (X := X) (k := k) HT)
    | sb_take X k evs STEP =>
      exact False.elim (takeTreeEx_ne_tau (X := X) (k := k) HT)
  exact hP (Tau itr) tr SIM itr rfl

@[rocq_alias beh_io_bind]
theorem beh_io_bind {O I : Type (g+1)} (args : O) (ret : I)
    (fn : String) (ktr : I → Beh.L.{g}) (tr : Tr.t.{g})
    (SIM : Beh.of_itree (ioTreeEx fn args ktr)
      (Tr.interact (outinE.obs_io fn O I args ret) tr)) :
    Beh.of_itree (ktr ret) tr := by
  let P : Beh.L.{g} → Tr.t.{g} → Prop := fun t trc =>
    t = ioTreeEx fn args ktr →
    trc = Tr.interact (outinE.obs_io fn O I args ret) tr →
    Beh.of_itree (ktr ret) tr
  have hP : Beh.of_itree <2= P := by
    apply Beh.of_itree_ind P
    intro t trc PR HT HTR
    cases PR with
    | sb_final retv =>
        exact False.elim (ret_ne_ioTreeEx HT)
    | sb_abort t =>
        have hd := congrArg PFunctor.M.dest HTR
        unfold Tr.abort Tr.interact Tr.mk at hd
        simp at hd
        cases hd
    | sb_spin t SPIN =>
        exact False.elim (spin_novis t SPIN O I fn args ktr HT)
    | sb_tau t evs STEP =>
        exact False.elim (ioTreeEx_ne_tau HT.symm)
    | sb_hang O0 I0 fn0 args0 k =>
        have hd := congrArg PFunctor.M.dest HTR
        unfold Tr.hang Tr.interact Tr.mk at hd
        simp at hd
        cases hd
    | sb_interact O0 I0 fn0 args0 rv evs k TL =>
        unfold ioTreeEx at HT
        repeat rw [itreeS.bind_trigger] at HT
        have ho := congrArg observe HT
        unfold Vis at ho
        simp at ho
        rcases ho with ⟨hX, hev, hk⟩
        apply coreE.noConfusion (P := Beh.of_itree (ktr ret) tr) hX hev
        intro hO hI hfn hargs
        cases hO
        cases hI
        cases hfn
        cases hargs
        have hkEq : (fun x : I => k x) = (fun x : I => ktr x) := eq_of_heq hk
        rcases tr_interact_obs_io_inj HTR with ⟨Hrv, Hevs⟩
        have Hk : k rv = ktr ret := by
          rw [Hrv]
          exact congrFun hkEq ret
        exact Hevs ▸ Hk ▸ TL
    | sb_choose X k evs x STEP =>
        exact False.elim (chooseTreeEx_ne_ioTreeEx HT)
    | sb_take X k evs STEP =>
        exact False.elim (takeTreeEx_ne_ioTreeEx HT)
  exact hP _ _ SIM rfl rfl

private theorem beh_tau_of {itr : Beh.L.{g}} {tr : Tr.t.{g}}
    (BEH : Beh.of_itree itr tr) :
    Beh.of_itree (Tau itr) tr := by
  apply paco2_fold
  exact Beh._of_itree.sb_tau itr tr
    (paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2 itr tr BEH)

private theorem beh_choose_of {X : Type (g+1)} {ktr : X → Beh.L.{g}}
    {tr : Tr.t.{g}} (x : X) (BEH : Beh.of_itree (ktr x) tr) :
    Beh.of_itree (chooseTreeEx X ktr) tr := by
  apply paco2_fold
  exact Beh._of_itree.sb_choose X ktr tr x
    (paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2 (ktr x) tr BEH)

private theorem beh_take_of {X : Type (g+1)} {ktr : X → Beh.L.{g}}
    {tr : Tr.t.{g}} (BEH : ∀ x : X, Beh.of_itree (ktr x) tr) :
    Beh.of_itree (takeTreeEx X ktr) tr := by
  apply paco2_fold
  exact Beh._of_itree.sb_take X ktr tr
    (fun x => paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2 (ktr x) tr (BEH x))

private theorem upaco_state_spin_to_state_spin {t : Beh.L.{g}} :
    upaco1 Beh._state_spin Bot1 t → Beh.state_spin t := by
  intro h
  cases h with
  | inl hp => exact hp
  | inr hb => exact False.elim hb

private theorem beh_spin_of_upaco_state_spin {t : Beh.L.{g}}
    (SPIN : upaco1 Beh._state_spin Bot1 t) :
    Beh.of_itree t Tr.spin := by
  apply paco2_fold
  exact Beh._of_itree.sb_spin t (upaco_state_spin_to_state_spin SPIN)

private theorem upaco_comp_to_comp {itr itr_p : Beh.L.{g}} :
    upaco2 (@_comp_sim.{g}) Bot2 itr itr_p → comp_sim itr itr_p := by
  intro h
  cases h with
  | inl hp => exact hp
  | inr hb => exact False.elim hb

private theorem comp_sim_ret_inv (retv : Any.t.{g}) {itr_p : Beh.L.{g}}
    (SIM : comp_sim (Ret (E := coreE.{g}) (R := Any.t.{g}) retv) itr_p) :
    itr_p = Ret (E := coreE.{g}) (R := Any.t.{g}) retv := by
  have cstep :=
    paco2_unfold (@_comp_sim.{g}) comp_sim_mon Bot2
      (Ret (E := coreE.{g}) (R := Any.t.{g}) retv) itr_p SIM
  generalize hsrc : (Ret (E := coreE.{g}) (R := Any.t.{g}) retv) = src at cstep
  cases cstep with
  | comp_ret retv' =>
      have H : retv = retv' := ret_inj_ex hsrc
      subst H
      rfl
  | comp_tau _ _ _ =>
      exact False.elim (ret_ne_tau_ex hsrc)
  | comp_choose _ _ _ _ =>
      exact False.elim (ret_ne_chooseTreeEx hsrc)
  | comp_take _ _ _ _ =>
      exact False.elim (ret_ne_takeTreeEx hsrc)
  | comp_io _ _ _ _ _ _ _ =>
      exact False.elim (ret_ne_ioTreeEx hsrc)
  | comp_prophecy _ _ _ _ _ =>
      exact False.elim (ret_ne_tau_ex hsrc)

private theorem comp_sim_tau_inv {itr0 itr_p : Beh.L.{g}}
    (SIM : comp_sim (Tau itr0) itr_p) :
    (∃ itr_tgt, itr_p = Tau itr_tgt ∧ comp_sim itr0 itr_tgt) ∨
    (∃ fn arg itr_tgt,
      itr_p = proph_call_core fn arg ;;; Tau (Tau itr_tgt) ∧
      comp_sim itr0 itr_tgt) := by
  have cstep :=
    paco2_unfold (@_comp_sim.{g}) comp_sim_mon Bot2 (Tau itr0) itr_p SIM
  generalize hsrc : (Tau itr0 : Beh.L.{g}) = src at cstep
  cases cstep with
  | comp_ret _ =>
      exact False.elim (ret_ne_tau_ex hsrc.symm)
  | comp_tau itr_src itr_tgt NEXT =>
      have H : itr0 = itr_src := tau_inj_ex hsrc
      subst H
      exact Or.inl ⟨itr_tgt, rfl, upaco_comp_to_comp NEXT⟩
  | comp_choose _ _ _ _ =>
      exact False.elim (chooseTreeEx_ne_tau hsrc.symm)
  | comp_take _ _ _ _ =>
      exact False.elim (takeTreeEx_ne_tau hsrc.symm)
  | comp_io _ _ _ _ _ _ _ =>
      exact False.elim (ioTreeEx_ne_tau hsrc.symm)
  | comp_prophecy fn arg itr_src itr_tgt NEXT =>
      have H : itr0 = itr_src := tau_inj_ex hsrc
      subst H
      exact Or.inr ⟨fn, arg, itr_tgt, rfl, upaco_comp_to_comp NEXT⟩

private theorem comp_sim_io_inv {O I : Type (g+1)} (fn : String) (args : O)
    (ktr : I → Beh.L.{g}) {itr_p : Beh.L.{g}}
    (SIM : comp_sim (ioTreeEx fn args ktr) itr_p) :
    ∃ ktr_tgt : I → Beh.L.{g},
      itr_p = ioTreeEx (prefix_io ++ fn) args ktr_tgt ∧
      ∀ x, comp_sim (ktr x) (ktr_tgt x) := by
  have cstep :=
    paco2_unfold (@_comp_sim.{g}) comp_sim_mon Bot2
      (ioTreeEx fn args ktr) itr_p SIM
  generalize hsrc : (ioTreeEx fn args ktr : Beh.L.{g}) = src at cstep
  cases cstep with
  | comp_ret _ =>
      exact False.elim (ret_ne_ioTreeEx hsrc.symm)
  | comp_tau _ _ _ =>
      exact False.elim (ioTreeEx_ne_tau hsrc)
  | comp_choose _ _ _ _ =>
      exact False.elim (chooseTreeEx_ne_ioTreeEx hsrc.symm)
  | comp_take _ _ _ _ =>
      exact False.elim (takeTreeEx_ne_ioTreeEx hsrc.symm)
  | comp_io O0 I0 fn0 arg0 ktr_src ktr_tgt NEXT =>
      unfold ioTreeEx at hsrc
      repeat rw [itreeS.bind_trigger] at hsrc
      have ho := congrArg observe hsrc
      unfold Vis at ho
      simp at ho
      rcases ho with ⟨hX, hev, hk⟩
      apply coreE.noConfusion
        (P := ∃ kt : I → Beh.L.{g},
          (ioTreeEx (prefix_io ++ fn0) arg0 ktr_tgt : Beh.L.{g}) =
            ioTreeEx (prefix_io ++ fn) args kt ∧
          ∀ x, comp_sim (ktr x) (kt x)) hX hev
      intro hO hI hfn hargs
      cases hO
      cases hI
      cases hfn
      cases hargs
      have hkEq : (fun x : I => ktr x) = (fun x : I => ktr_src x) := eq_of_heq hk
      exact ⟨ktr_tgt, rfl, fun x => by
        rw [congrFun hkEq x]
        exact upaco_comp_to_comp (NEXT x)⟩
  | comp_prophecy _ _ _ _ _ =>
      exact False.elim (ioTreeEx_ne_tau hsrc)

private theorem comp_sim_choose_inv {X : Type (g+1)} (ktr : X → Beh.L.{g})
    {itr_p : Beh.L.{g}} (SIM : comp_sim (chooseTreeEx X ktr) itr_p) :
    ∃ ktr_tgt : X → Beh.L.{g},
      itr_p = chooseTreeEx X ktr_tgt ∧ ∀ x, comp_sim (ktr x) (ktr_tgt x) := by
  have cstep :=
    paco2_unfold (@_comp_sim.{g}) comp_sim_mon Bot2
      (chooseTreeEx X ktr) itr_p SIM
  generalize hsrc : (chooseTreeEx X ktr : Beh.L.{g}) = src at cstep
  cases cstep with
  | comp_ret _ =>
      exact False.elim (ret_ne_chooseTreeEx hsrc.symm)
  | comp_tau _ _ _ =>
      exact False.elim (chooseTreeEx_ne_tau hsrc)
  | comp_choose X0 ktr_src ktr_tgt NEXT =>
      unfold chooseTreeEx at hsrc
      repeat rw [itreeS.bind_trigger] at hsrc
      have ho := congrArg observe hsrc
      unfold Vis at ho
      simp at ho
      rcases ho with ⟨hX, hev, hk⟩
      cases hX
      cases hev
      have hkEq : (fun x : X => ktr x) = (fun x : X => ktr_src x) := eq_of_heq hk
      exact ⟨ktr_tgt, rfl, fun x => by
        rw [congrFun hkEq x]
        exact upaco_comp_to_comp (NEXT x)⟩
  | comp_take _ _ _ _ =>
      exact False.elim (takeTreeEx_ne_chooseTreeEx hsrc.symm)
  | comp_io _ _ _ _ _ _ _ =>
      exact False.elim (ioTreeEx_ne_chooseTreeEx hsrc.symm)
  | comp_prophecy _ _ _ _ _ =>
      exact False.elim (chooseTreeEx_ne_tau hsrc)

private theorem comp_sim_take_inv {X : Type (g+1)} (ktr : X → Beh.L.{g})
    {itr_p : Beh.L.{g}} (SIM : comp_sim (takeTreeEx X ktr) itr_p) :
    ∃ P : Prop, ∃ hX : X = EventProp.{g} P,
      ∃ ktr_tgt : X → Beh.L.{g},
        itr_p = takeTreeEx X ktr_tgt ∧
        ∀ x : X, comp_sim (ktr x) (ktr_tgt x) := by
  have cstep :=
    paco2_unfold (@_comp_sim.{g}) comp_sim_mon Bot2
      (takeTreeEx X ktr) itr_p SIM
  generalize hsrc : (takeTreeEx X ktr : Beh.L.{g}) = src at cstep
  cases cstep with
  | comp_ret _ =>
      exact False.elim (ret_ne_takeTreeEx hsrc.symm)
  | comp_tau _ _ _ =>
      exact False.elim (takeTreeEx_ne_tau hsrc)
  | comp_choose _ _ _ _ =>
      exact False.elim (chooseTreeEx_ne_takeTreeEx hsrc.symm)
  | comp_take P ktr_src ktr_tgt NEXT =>
      unfold takeTreeEx at hsrc
      repeat rw [itreeS.bind_trigger] at hsrc
      have ho := congrArg observe hsrc
      unfold Vis at ho
      simp at ho
      rcases ho with ⟨hX, hev, hk⟩
      cases hX
      cases hev
      have hkEq :
          (fun x : EventProp.{g} P => ktr x) =
            (fun x : EventProp.{g} P => ktr_src x) := eq_of_heq hk
      exact ⟨P, rfl, ktr_tgt, rfl, fun x => by
        have H : comp_sim (ktr x) (ktr_tgt x) := by
          rw [congrFun hkEq x]
          exact upaco_comp_to_comp (NEXT x)
        simpa using H⟩
  | comp_io _ _ _ _ _ _ _ =>
      exact False.elim (ioTreeEx_ne_takeTreeEx hsrc.symm)
  | comp_prophecy _ _ _ _ _ =>
      exact False.elim (takeTreeEx_ne_tau hsrc)

@[rocq_alias steps_silent_exist]
theorem steps_silent_exist (tr : Tr.t.{g}) (itr itr_p : Beh.L.{g})
    (NS : tr ≠ Tr.spin)
    (NA : tr ≠ Tr.abort)
    (SIM : comp_sim itr itr_p)
    (BEH : Beh.of_itree itr tr) :
    ∃ itr' itr_p' hd tl,
      steps_silent tr (itr', itr_p') (itr, itr_p) (hd :: tl) ∧
      comp_sim itr' itr_p' ∧ Beh.of_itree itr' tr := by
  let P : Beh.L.{g} → Tr.t.{g} → Prop :=
    fun itr tr =>
      ∀ itr_p,
        tr ≠ Tr.spin →
        tr ≠ Tr.abort →
        comp_sim itr itr_p →
        ∃ itr' itr_p' hd tl,
          steps_silent tr (itr', itr_p') (itr, itr_p) (hd :: tl) ∧
          comp_sim itr' itr_p' ∧ Beh.of_itree itr' tr
  have hP : Beh.of_itree <2= P := by
    apply Beh.of_itree_ind P
    intro itr tr PR itr_p NS NA SIM
    cases PR with
    | sb_final retv =>
        have Hret := comp_sim_ret_inv retv SIM
        subst Hret
        refine ⟨Ret (E := coreE.{g}) (R := Any.t.{g}) retv,
          Ret (E := coreE.{g}) (R := Any.t.{g}) retv,
          Sum.inl (ExTr._op._done retv), [], ?_, ?_, ?_⟩
        · exact steps_silent.steps_silent_ret retv rfl rfl
        · apply paco2_fold
          exact _comp_sim.comp_ret retv
        · apply paco2_fold
          exact Beh._of_itree.sb_final retv
    | sb_abort itr =>
        exact False.elim (NA rfl)
    | sb_spin itr SPIN =>
        exact False.elim (NS rfl)
    | sb_tau itr0 evs STEP =>
        rcases comp_sim_tau_inv SIM with Htau | Hproph
        · rcases Htau with ⟨itr_tgt, Hitrp, SIMtail⟩
          subst Hitrp
          rcases STEP.2 itr_tgt NS NA SIMtail with
            ⟨itr', itr_p', hd, tl, SIL, SIM', BEH'⟩
          refine ⟨itr', itr_p', Sum.inl ExTr._op._tau, hd :: tl, ?_, SIM', BEH'⟩
          exact steps_silent.steps_silent_tau (hd :: tl) itr0 itr_tgt SIL
        · rcases Hproph with ⟨fn, arg, itr_tgt, Hitrp, SIMtail⟩
          subst Hitrp
          rcases STEP.2 itr_tgt NS NA SIMtail with
            ⟨itr', itr_p', hd, tl, SIL, SIM', BEH'⟩
          refine ⟨itr', itr_p',
            Sum.inl
              (ExTr._op._interact
                (outinE.obs_io (prefix_proph ++ fn) Any.t.{g} prophUnit.{g}
                  arg prophUnitVal)),
            Sum.inl ExTr._op._tau :: Sum.inl ExTr._op._tau :: hd :: tl,
            ?_, SIM', BEH'⟩
          apply steps_silent.steps_silent_proph fn arg
          apply steps_silent.steps_silent_tau
          apply steps_silent.steps_silent_tau
          exact SIL
    | sb_hang O I fn args k =>
        rcases comp_sim_io_inv fn args k SIM with ⟨ktr_tgt, Hitrp, NEXT⟩
        subst Hitrp
        refine ⟨ioTreeEx fn args k, ioTreeEx (prefix_io ++ fn) args ktr_tgt,
          Sum.inl (ExTr._op._hang (hangE.obs_hang (prefix_io ++ fn) O args)),
          [], ?_, ?_, ?_⟩
        · exact steps_silent.steps_silent_hang O I fn args k ktr_tgt rfl rfl
        · apply paco2_fold
          exact _comp_sim.comp_io O I fn args k ktr_tgt
            (fun x => Or.inl (NEXT x))
        · apply paco2_fold
          exact Beh._of_itree.sb_hang O I fn args k
    | sb_interact O I fn args rv evs k TL =>
        rcases comp_sim_io_inv fn args k SIM with ⟨ktr_tgt, Hitrp, NEXT⟩
        subst Hitrp
        refine ⟨ioTreeEx fn args k, ioTreeEx (prefix_io ++ fn) args ktr_tgt,
          Sum.inl
            (ExTr._op._interact
              (outinE.obs_io (prefix_io ++ fn) O I args rv)),
          [], ?_, ?_, ?_⟩
        · exact steps_silent.steps_silent_interact O I fn args rv k ktr_tgt evs rfl rfl
        · apply paco2_fold
          exact _comp_sim.comp_io O I fn args k ktr_tgt
            (fun x => Or.inl (NEXT x))
        · apply paco2_fold
          exact Beh._of_itree.sb_interact O I fn args rv evs k (Or.inl TL)
    | sb_choose X k evs x STEP =>
        rcases comp_sim_choose_inv k SIM with ⟨ktr_tgt, Hitrp, NEXT⟩
        subst Hitrp
        rcases STEP.2 (ktr_tgt x) NS NA (NEXT x) with
          ⟨itr', itr_p', hd, tl, SIL, SIM', BEH'⟩
        refine ⟨itr', itr_p', Sum.inl (ExTr._op._choose X x), hd :: tl,
          ?_, SIM', BEH'⟩
        exact steps_silent.steps_silent_choose X x (hd :: tl) k ktr_tgt SIL
    | sb_take X k evs STEP =>
        rcases comp_sim_take_inv k SIM with ⟨P, hX, ktr_tgt, Hitrp, NEXT⟩
        cases hX
        subst Hitrp
        by_cases HP : P
        · rcases (STEP (eventPropVal.{g} HP)).2
            (ktr_tgt (eventPropVal.{g} HP)) NS NA
            (NEXT (eventPropVal.{g} HP)) with
            ⟨itr', itr_p', hd, tl, SIL, SIM', BEH'⟩
          refine ⟨itr', itr_p', Sum.inl (ExTr._op._take (EventProp.{g} P)), hd :: tl,
            ?_, SIM', BEH'⟩
          exact steps_silent.steps_silent_take_success P HP (hd :: tl) k ktr_tgt SIL
        · let contraP : P → False := fun p => HP p
          refine ⟨takePropTreeEx P k, takePropTreeEx P ktr_tgt, Sum.inr P, [], ?_, ?_, ?_⟩
          · exact steps_silent.steps_silent_take_ub P contraP k ktr_tgt rfl
          · apply paco2_fold
            exact _comp_sim.comp_take P k ktr_tgt
              (fun x => False.elim (eventProp_false_elim contraP x))
          · apply paco2_fold
            exact Beh._of_itree.sb_take (EventProp.{g} P) k tr
              (fun x => False.elim (eventProp_false_elim contraP x))
  exact hP itr tr BEH itr_p NS NA SIM

@[rocq_alias tr_itr_final]
inductive tr_itr_final : Tr.t.{g} → Beh.L.{g} → Prop where
  | tif_ret (retv : Any.t.{g}) :
      tr_itr_final (Tr.done retv)
        (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)
  | tif_abort (itr : Beh.L.{g}) :
      tr_itr_final Tr.abort itr
  | tif_hang (O I : Type (g+1)) (fn : String) (args : O)
      (ktr : I → Beh.L.{g}) :
      tr_itr_final (Tr.hang (hangE.obs_hang fn O args))
        (ioTreeEx fn args ktr)
  | tif_io (O I : Type (g+1)) (fn : String) (args : O) (retv : I)
      (evs : Tr.t.{g}) (ktr : I → Beh.L.{g}) :
      tr_itr_final (Tr.interact (outinE.obs_io fn O I args retv) evs)
        (ioTreeEx fn args ktr)
  | tif_ub (P : Prop) (FLS : P → False)
      (tr : Tr.t.{g}) (ktr : EventProp.{g} P → Beh.L.{g}) :
      tr_itr_final tr (takePropTreeEx P ktr)

private theorem steps_silent_aux_pair (tr : Tr.t.{g})
    (itrs_final itrs : Beh.L.{g} × Beh.L.{g})
    (l : beh_adeq_cont.{g})
    (STEPS : steps_silent tr itrs_final itrs l) :
    tr_itr_final tr itrs_final.1 := by
  induction STEPS with
  | steps_silent_ret retv RET_OP RET_FINAL =>
      subst RET_OP
      cases RET_FINAL
      exact tr_itr_final.tif_ret retv
  | steps_silent_abort ABORT_OP =>
      subst ABORT_OP
      exact tr_itr_final.tif_abort itrs_final.1
  | steps_silent_hang O I fn args ktr1 ktr2 HANG_OP HANG_FINAL =>
      subst HANG_OP
      cases HANG_FINAL
      exact tr_itr_final.tif_hang O I fn args ktr1
  | steps_silent_interact O I fn args retv ktr1 ktr2 trtl INTERACT_OP INTERACT_FINAL =>
      subst INTERACT_OP
      cases INTERACT_FINAL
      exact tr_itr_final.tif_io O I fn args retv trtl ktr1
  | steps_silent_choose X x l ktr1 ktr2 SELF IH =>
      exact IH
  | steps_silent_tau l itr1 itr2 SELF IH =>
      exact IH
  | steps_silent_take_success P p l ktr1 ktr2 SELF IH =>
      exact IH
  | steps_silent_take_ub P contra ktr1 ktr2 UB_FINAL =>
      cases UB_FINAL
      exact tr_itr_final.tif_ub P contra tr ktr1
  | steps_silent_proph fn args l itr1 itr2 SELF IH =>
      exact IH

@[rocq_alias steps_silent_aux]
theorem steps_silent_aux (tr : Tr.t.{g}) (itr itr_p itr' itr_p' : Beh.L.{g})
    (l : beh_adeq_cont.{g})
    (STEPS : steps_silent tr (itr', itr_p') (itr, itr_p) l) :
    tr_itr_final tr itr' :=
  steps_silent_aux_pair tr (itr', itr_p') (itr, itr_p) l STEPS

private theorem steps_silent_aux2_pair (tr : Tr.t.{g})
    (itrs_final itrs : Beh.L.{g} × Beh.L.{g})
    (l : beh_adeq_cont.{g})
    (SIM : comp_sim itrs.1 itrs.2)
    (STEPS : steps_silent tr itrs_final itrs l) :
    comp_sim itrs_final.1 itrs_final.2 := by
  induction STEPS with
  | steps_silent_ret retv RET_OP RET_FINAL =>
      exact SIM
  | steps_silent_abort ABORT_OP =>
      exact SIM
  | steps_silent_hang O I fn args ktr1 ktr2 HANG_OP HANG_FINAL =>
      exact SIM
  | steps_silent_interact O I fn args retv ktr1 ktr2 trtl INTERACT_OP INTERACT_FINAL =>
      exact SIM
  | steps_silent_choose X x l ktr1 ktr2 SELF IH =>
      rcases comp_sim_choose_inv ktr1 SIM with ⟨ktr_tgt, Htgt, NEXT⟩
      have hk : ktr2 = ktr_tgt := chooseTreeEx_inj Htgt
      have SIMx : comp_sim (ktr1 x) (ktr2 x) := by
        rw [congrFun hk x]
        exact NEXT x
      exact IH SIMx
  | steps_silent_tau l itr1 itr2 SELF IH =>
      rcases comp_sim_tau_inv SIM with Htau | Hproph
      · rcases Htau with ⟨itr_tgt, Htgt, NEXT⟩
        have ht : itr2 = itr_tgt := tau_inj_ex Htgt
        have SIMtail : comp_sim itr1 itr2 := by
          rw [ht]
          exact NEXT
        exact IH SIMtail
      · rcases Hproph with ⟨fn, arg, itr_tgt, Htgt, NEXT⟩
        exact False.elim (prophTree_ne_tau Htgt.symm)
  | steps_silent_take_success P p l ktr1 ktr2 SELF IH =>
      rcases comp_sim_take_inv ktr1 SIM with ⟨P', hP, ktr_tgt, Htgt, NEXT⟩
      have hk : ktr2 = ktr_tgt := takeTreeEx_inj Htgt
      have SIMp :
          comp_sim (ktr1 (eventPropVal.{g} p))
            (ktr2 (eventPropVal.{g} p)) := by
        rw [congrFun hk (eventPropVal.{g} p)]
        exact NEXT (eventPropVal.{g} p)
      exact IH SIMp
  | steps_silent_take_ub P contra ktr1 ktr2 UB_FINAL =>
      exact SIM
  | steps_silent_proph fn args l itr1 itr2 SELF IH =>
      rcases comp_sim_tau_inv SIM with Htau | Hproph
      · rcases Htau with ⟨itr_tgt, Htgt, NEXT⟩
        exact False.elim (prophTree_ne_tau Htgt)
      · rcases Hproph with ⟨fn', arg', itr_tgt, Htgt, NEXT⟩
        have ht : itr2 = itr_tgt := prophTree_tail_inj Htgt
        have SIMtail : comp_sim itr1 itr2 := by
          rw [ht]
          exact NEXT
        have SIMtau : comp_sim (Tau itr1) (Tau itr2) := by
          apply paco2_fold
          exact _comp_sim.comp_tau itr1 itr2 (Or.inl SIMtail)
        have SIMtaus : comp_sim (Tau (Tau itr1)) (Tau (Tau itr2)) := by
          apply paco2_fold
          exact _comp_sim.comp_tau (Tau itr1) (Tau itr2) (Or.inl SIMtau)
        exact IH SIMtaus

@[rocq_alias steps_silent_aux2]
theorem steps_silent_aux2 (tr : Tr.t.{g}) (itr itr_p itr' itr_p' : Beh.L.{g})
    (l : beh_adeq_cont.{g})
    (SIM : comp_sim itr itr_p)
    (STEPS : steps_silent tr (itr', itr_p') (itr, itr_p) l) :
    comp_sim itr' itr_p' :=
  steps_silent_aux2_pair tr (itr', itr_p') (itr, itr_p) l SIM STEPS

private theorem steps_silent_aux3_pair (tr : Tr.t.{g})
    (itrs_final itrs : Beh.L.{g} × Beh.L.{g})
    (l : beh_adeq_cont.{g})
    (BEH : Beh.of_itree itrs_final.1 tr)
    (STEPS : steps_silent tr itrs_final itrs l) :
    Beh.of_itree itrs.1 tr := by
  induction STEPS with
  | steps_silent_ret retv RET_OP RET_FINAL =>
      exact BEH
  | steps_silent_abort ABORT_OP =>
      exact BEH
  | steps_silent_hang O I fn args ktr1 ktr2 HANG_OP HANG_FINAL =>
      exact BEH
  | steps_silent_interact O I fn args retv ktr1 ktr2 trtl INTERACT_OP INTERACT_FINAL =>
      exact BEH
  | steps_silent_choose X x l ktr1 ktr2 SELF IH =>
      exact beh_choose_of x IH
  | steps_silent_tau l itr1 itr2 SELF IH =>
      exact beh_tau_of IH
  | steps_silent_take_success P p l ktr1 ktr2 SELF IH =>
      apply beh_take_of
      intro p'
      have hp : p' = eventPropVal.{g} p := Subsingleton.elim p' (eventPropVal.{g} p)
      simpa [hp] using IH
  | steps_silent_take_ub P contra ktr1 ktr2 UB_FINAL =>
      exact BEH
  | steps_silent_proph fn args l itr1 itr2 SELF IH =>
      exact beh_tau_bind (Tau itr1) tr IH

@[rocq_alias steps_silent_aux3]
theorem steps_silent_aux3 (tr : Tr.t.{g}) (itr itr_p itr' itr_p' : Beh.L.{g})
    (l : beh_adeq_cont.{g})
    (BEH : Beh.of_itree itr' tr)
    (STEPS : steps_silent tr (itr', itr_p') (itr, itr_p) l) :
    Beh.of_itree itr tr :=
  steps_silent_aux3_pair tr (itr', itr_p') (itr, itr_p) l BEH STEPS

@[rocq_alias beh_adeq_cont_add]
theorem beh_adeq_cont_add
    (hd : ExTr._op.{g} ⊕ Prop) (l : beh_adeq_cont.{g})
    (st : beh_adeq_state_normal.{g} ⊕ Tr.t.{g})
    (op : ExTr._op.{g}) (xs : ExTr._deg op → beh_adeq_state.{g})
    (args : ExTr._deg op → ExTr.t.{g})
    (TRN : transition hd (l, st) = ExCoU._co.ccons op xs)
    (CCL : ∀ idx : ExTr._deg op,
      ExCoU.cclos ExTr._t beh_adeq_rel (xs idx) (args idx)) :
    ExCoU.cclos ExTr._t beh_adeq_rel (hd :: l, st)
      (ExCoU.cfold ExTr._t (ExCoU._co.ccons op args)) := by
  apply paco2_fold
  refine ExCoU._cclos.cclos_intro (C := ExTr._t) (hd :: l, st) op xs args ?_ ?_
  · rw [← TRN]
    exact beh_adeq_rel.beh_adeq_ind hd l st
  · intro idx
    exact Or.inl (CCL idx)

private theorem beh_adeq_step_ub_exists (tr : Tr.t.{g}) :
    ∃ ext : ExCoU._co ExTr._t.{g} beh_adeq_state.{g},
      beh_adeq_rel ([], Sum.inr tr) ext := by
  rw [← PFunctor.M.mk_dest tr]
  rcases PFunctor.M.dest tr with ⟨shape, children⟩
  cases shape with
  | done retv =>
      have hchildren :
          children = (fun idx : Tr.Children (Tr.Shape.done retv) => nomatch idx) := by
        funext idx
        cases idx
      rw [hchildren]
      change ∃ ext, beh_adeq_rel ([], Sum.inr (Tr.done retv)) ext
      exact ⟨ExCoU._co.ccons (ExTr._op._done retv) ExTr.void_recT,
        beh_adeq_rel.beh_adeq_ub_ret retv⟩
  | abort =>
      have hchildren :
          children = (fun idx : Tr.Children Tr.Shape.abort => nomatch idx) := by
        funext idx
        cases idx
      rw [hchildren]
      change ∃ ext, beh_adeq_rel ([], Sum.inr Tr.abort) ext
      exact ⟨ExCoU._co.ccons ExTr._op._abort ExTr.void_recT,
        beh_adeq_rel.beh_adeq_ub_abort⟩
  | error =>
      have hchildren :
          children = (fun idx : Tr.Children Tr.Shape.error => nomatch idx) := by
        funext idx
        cases idx
      rw [hchildren]
      change ∃ ext, beh_adeq_rel ([], Sum.inr Tr.error) ext
      exact ⟨ExCoU._co.ccons ExTr._op._error ExTr.void_recT,
        beh_adeq_rel.beh_adeq_ub_error⟩
  | spin =>
      have hchildren :
          children = (fun idx : Tr.Children Tr.Shape.spin => nomatch idx) := by
        funext idx
        cases idx
      rw [hchildren]
      change ∃ ext, beh_adeq_rel ([], Sum.inr Tr.spin) ext
      exact ⟨ExCoU._co.ccons ExTr._op._tau (fun _ => ([], Sum.inr Tr.spin)),
        beh_adeq_rel.beh_adeq_ub_spin⟩
  | hang hange =>
      cases hange with
      | obs_hang fn O args =>
          have hchildren :
              children =
                (fun i : Tr.Children (Tr.Shape.hang (hangE.obs_hang fn O args)) =>
                  nomatch i) := by
            funext i
            cases i
          rw [hchildren]
          have hEq :
              (PFunctor.M.mk
                ⟨Tr.Shape.hang (hangE.obs_hang fn O args),
                  (fun i : Tr.Children (Tr.Shape.hang (hangE.obs_hang fn O args)) =>
                    nomatch i)⟩ : Tr.t.{g}) =
                Tr.hang (hangE.obs_hang fn O args) := by
            unfold Tr.hang Tr.mk
            exact congrArg PFunctor.M.mk
              (Sigma.ext rfl (heq_of_eq (by funext i; cases i)))
          exact ⟨ExCoU._co.ccons
              (ExTr._op._hang (hangE.obs_hang (prefix_io ++ fn) O args))
              ExTr.void_recT,
            by
              rw [hEq]
              exact beh_adeq_rel.beh_adeq_ub_hang O fn args⟩
  | interact hd =>
      cases hd with
      | obs_io fn O I args retv =>
          let trtl : Tr.t.{g} := children PUnit.unit
          have hchildren :
              children = (fun _ : PUnit.{g+3} => trtl) := by
            funext idx
            cases idx
            rfl
          rw [hchildren]
          change ∃ ext,
            beh_adeq_rel
              ([], Sum.inr (Tr.interact (outinE.obs_io fn O I args retv) trtl)) ext
          exact ⟨ExCoU._co.ccons
              (ExTr._op._interact
                (outinE.obs_io (prefix_io ++ fn) O I args retv))
              (fun _ => ([], Sum.inr trtl)),
            beh_adeq_rel.beh_adeq_ub_io O I fn args retv trtl⟩

theorem beh_adeq_step_exists :
    ∀ beh_st : beh_adeq_state.{g},
      ∃ ext : ExCoU._co ExTr._t.{g} beh_adeq_state.{g},
        beh_adeq_rel beh_st ext := by
  classical
  intro beh_st
  rcases beh_st with ⟨l, st⟩
  cases l with
  | cons hd tl =>
      exact ⟨transition hd (tl, st), beh_adeq_rel.beh_adeq_ind hd tl st⟩
  | nil =>
      cases st with
      | inr tr =>
          exact beh_adeq_step_ub_exists tr
      | inl stn =>
          rcases stn with ⟨⟨itr1, itr2, tr⟩, PF⟩
          rcases PF with ⟨SIM, BEH⟩
          by_cases Hspin : tr = Tr.spin
          · subst tr
            have SPIN : Beh.state_spin itr1 := behave_spin_spins itr1 BEH
            have SPstep :=
              paco1_unfold Beh._state_spin Beh.state_spin_mon Bot1 itr1 SPIN
            cases SPstep with
            | state_spin_tau itr SPINtl =>
                rcases comp_sim_tau_inv SIM with Htau | Hproph
                · rcases Htau with ⟨itr_tgt, Htgt, NEXT⟩
                  cases Htgt
                  let PF2 : comp_sim itr itr_tgt ∧ Beh.of_itree itr Tr.spin :=
                    ⟨NEXT, beh_tau_bind itr Tr.spin BEH⟩
                  exact ⟨_, beh_adeq_rel.beh_adeq_tau_spin itr itr_tgt ⟨SIM, BEH⟩ PF2⟩
                · rcases Hproph with ⟨fn, arg, itr_tgt, Htgt, NEXT⟩
                  cases Htgt
                  have SIMtau : comp_sim (Tau itr) (Tau itr_tgt) := by
                    apply paco2_fold
                    exact _comp_sim.comp_tau itr itr_tgt (Or.inl NEXT)
                  have SIMtaus : comp_sim (Tau (Tau itr)) (Tau (Tau itr_tgt)) := by
                    apply paco2_fold
                    exact _comp_sim.comp_tau (Tau itr) (Tau itr_tgt) (Or.inl SIMtau)
                  let PF2 :
                      comp_sim (Tau (Tau itr)) (Tau (Tau itr_tgt)) ∧
                        Beh.of_itree (Tau (Tau itr)) Tr.spin :=
                    ⟨SIMtaus, beh_tau_of BEH⟩
                  exact ⟨_, beh_adeq_rel.beh_adeq_proph_spin fn arg itr itr_tgt
                    ⟨SIM, BEH⟩ PF2⟩
            | state_spin_choose X ktr SPINx =>
                rcases SPINx with ⟨x, SPINtl⟩
                rcases comp_sim_choose_inv ktr SIM with ⟨ktr_tgt, Htgt, NEXT⟩
                cases Htgt
                let BEHtl : Beh.of_itree (ktr x) Tr.spin :=
                  beh_spin_of_upaco_state_spin SPINtl
                let PF2 : comp_sim (ktr x) (ktr_tgt x) ∧ Beh.of_itree (ktr x) Tr.spin :=
                  ⟨NEXT x, BEHtl⟩
                exact ⟨_, beh_adeq_rel.beh_adeq_choose_spin X x ktr ktr_tgt
                  ⟨SIM, BEH⟩ PF2 BEHtl⟩
            | state_spin_take X ktr SPINall =>
                rcases comp_sim_take_inv ktr SIM with ⟨P, hX, ktr_tgt, Htgt, NEXT⟩
                cases hX
                cases Htgt
                by_cases HP : P
                · let x : EventProp.{g} P := eventPropVal.{g} HP
                  let PF2 :
                      comp_sim (ktr x) (ktr_tgt x) ∧ Beh.of_itree (ktr x) Tr.spin :=
                    ⟨NEXT x, beh_spin_of_upaco_state_spin (SPINall x)⟩
                  exact ⟨_, beh_adeq_rel.beh_adeq_take_spin P HP ktr ktr_tgt
                    ⟨SIM, BEH⟩ PF2⟩
                · let contra : P → False := fun p => HP p
                  have SIL :
                      steps_silent Tr.spin
                        (takePropTreeEx P ktr, takePropTreeEx P ktr_tgt)
                        (takePropTreeEx P ktr, takePropTreeEx P ktr_tgt) [Sum.inr P] :=
                    steps_silent.steps_silent_take_ub P contra ktr ktr_tgt rfl
                  exact ⟨_, beh_adeq_rel.beh_adeq_take_ub Tr.spin P contra
                    ktr ktr_tgt (takePropTreeEx P ktr) (takePropTreeEx P ktr_tgt)
                    (Sum.inr P) [] ⟨SIM, BEH⟩ SIL⟩
          · by_cases Habort : tr = Tr.abort
            · subst tr
              exact ⟨_, beh_adeq_rel.beh_adeq_abort itr1 itr2 ⟨SIM, BEH⟩⟩
            · rcases steps_silent_exist tr itr1 itr2 Hspin Habort SIM BEH with
                ⟨itr', itr_p', hd, tl, SIL, SIM', BEH'⟩
              have TIF := steps_silent_aux tr itr1 itr2 itr' itr_p' (hd :: tl) SIL
              cases TIF with
              | tif_ret retv =>
                  have Htgt := comp_sim_ret_inv retv SIM'
                  cases Htgt
                  exact ⟨_, beh_adeq_rel.beh_adeq_done retv itr1 itr2 hd tl
                    ⟨SIM, BEH⟩ SIL⟩
              | tif_abort itr =>
                  exact False.elim (Habort rfl)
              | tif_hang O I fn args ktr =>
                  rcases comp_sim_io_inv fn args ktr SIM' with ⟨ktr_tgt, Htgt, NEXT⟩
                  cases Htgt
                  exact ⟨_, beh_adeq_rel.beh_adeq_hang O I fn args ktr ktr_tgt
                    itr1 itr2 hd tl ⟨SIM, BEH⟩ SIL⟩
              | tif_io O I fn args retv evs ktr =>
                  rcases comp_sim_io_inv fn args ktr SIM' with ⟨ktr_tgt, Htgt, NEXT⟩
                  cases Htgt
                  let PF_after :
                      comp_sim (ktr retv) (ktr_tgt retv) ∧
                        Beh.of_itree (ktr retv) evs :=
                    ⟨NEXT retv, beh_io_bind args retv fn ktr evs BEH'⟩
                  exact ⟨_, beh_adeq_rel.beh_adeq_interact O I fn args retv
                    ktr ktr_tgt itr1 itr2 hd tl evs ⟨SIM, BEH⟩ PF_after SIL⟩
              | tif_ub P FLS tr0 ktr =>
                  rcases comp_sim_take_inv ktr SIM' with ⟨P', hP, ktr_tgt, Htgt, NEXT⟩
                  cases Htgt
                  exact ⟨_, beh_adeq_rel.beh_adeq_take_ub tr P FLS
                    ktr ktr_tgt itr1 itr2 hd tl ⟨SIM, BEH⟩ SIL⟩

@[rocq_alias beh_adeq_step]
noncomputable opaque beh_adeq_step (beh_st : beh_adeq_state.{g}) :
    { ext : ExCoU._co ExTr._t.{g} beh_adeq_state.{g} //
      beh_adeq_rel beh_st ext } :=
  ⟨Classical.choose (beh_adeq_step_exists beh_st),
    Classical.choose_spec (beh_adeq_step_exists beh_st)⟩

private theorem upaco_cclos_to_cclos {st : beh_adeq_state.{g}} {extr : ExTr.t.{g}} :
    upaco2 (ExCoU._cclos ExTr._t beh_adeq_rel) Bot2 st extr →
      ExCoU.cclos ExTr._t beh_adeq_rel st extr := by
  intro h
  cases h with
  | inl hp => exact hp
  | inr hb => exact False.elim hb

private theorem cclos_inv {st : beh_adeq_state.{g}} {extr : ExTr.t.{g}}
    (H : ExCoU.cclos ExTr._t beh_adeq_rel st extr) :
    ∃ (op : ExTr._op.{g}) (xs : ExTr._deg op → beh_adeq_state.{g})
      (args : ExTr._deg op → ExTr.t.{g}),
      extr = ExCoU.cfold ExTr._t (ExCoU._co.ccons op args) ∧
      beh_adeq_rel st (ExCoU._co.ccons op xs) ∧
      ∀ idx : ExTr._deg op,
        ExCoU.cclos ExTr._t beh_adeq_rel (xs idx) (args idx) := by
  have hstep :=
    paco2_unfold (ExCoU._cclos ExTr._t beh_adeq_rel)
      (ExCoU.cclos_mon ExTr._t beh_adeq_rel) Bot2 st extr H
  cases hstep with
  | cclos_intro op xs args REL INF =>
      exact ⟨op, xs, args, rfl, REL, fun idx => upaco_cclos_to_cclos (INF idx)⟩

private theorem cclos_cont_inv
    (hd : ExTr._op.{g} ⊕ Prop) (l : beh_adeq_cont.{g})
    (st : beh_adeq_state_normal.{g} ⊕ Tr.t.{g}) {extr : ExTr.t.{g}}
    (H : ExCoU.cclos ExTr._t beh_adeq_rel (hd :: l, st) extr) :
    ∃ (op : ExTr._op.{g}) (xs : ExTr._deg op → beh_adeq_state.{g})
      (args : ExTr._deg op → ExTr.t.{g}),
      extr = ExCoU.cfold ExTr._t (ExCoU._co.ccons op args) ∧
      transition hd (l, st) = ExCoU._co.ccons op xs ∧
      ∀ idx : ExTr._deg op,
        ExCoU.cclos ExTr._t beh_adeq_rel (xs idx) (args idx) := by
  rcases cclos_inv H with ⟨op, xs, args, Hextr, REL, INF⟩
  generalize hst : ((hd :: l, st) : beh_adeq_state.{g}) = st0 at REL
  generalize hext :
    (ExCoU._co.ccons op xs : ExCoU._co ExTr._t.{g} beh_adeq_state.{g}) = ext at REL
  cases REL with
  | beh_adeq_interact =>
      have hfst := congrArg Prod.fst hst
      simp at hfst
  | beh_adeq_hang =>
      have hfst := congrArg Prod.fst hst
      simp at hfst
  | beh_adeq_done =>
      have hfst := congrArg Prod.fst hst
      simp at hfst
  | beh_adeq_abort =>
      have hfst := congrArg Prod.fst hst
      simp at hfst
  | beh_adeq_take_ub =>
      have hfst := congrArg Prod.fst hst
      simp at hfst
  | beh_adeq_ind =>
      cases hst
      exact ⟨op, xs, args, Hextr, hext.symm, INF⟩
  | beh_adeq_proph_spin =>
      have hfst := congrArg Prod.fst hst
      simp at hfst
  | beh_adeq_tau_spin =>
      have hfst := congrArg Prod.fst hst
      simp at hfst
  | beh_adeq_choose_spin =>
      have hfst := congrArg Prod.fst hst
      simp at hfst
  | beh_adeq_take_spin =>
      have hfst := congrArg Prod.fst hst
      simp at hfst
  | beh_adeq_ub_ret =>
      have hfst := congrArg Prod.fst hst
      simp at hfst
  | beh_adeq_ub_abort =>
      have hfst := congrArg Prod.fst hst
      simp at hfst
  | beh_adeq_ub_error =>
      have hfst := congrArg Prod.fst hst
      simp at hfst
  | beh_adeq_ub_spin =>
      have hfst := congrArg Prod.fst hst
      simp at hfst
  | beh_adeq_ub_hang =>
      have hfst := congrArg Prod.fst hst
      simp at hfst
  | beh_adeq_ub_io =>
      have hfst := congrArg Prod.fst hst
      simp at hfst

private theorem state_normal_trace_eq
    {itr itrp itr' itrp' : Beh.L.{g}} {tr tr' : Tr.t.{g}}
    {PF : comp_sim itr itrp ∧ Beh.of_itree itr tr}
    {PF' : comp_sim itr' itrp' ∧ Beh.of_itree itr' tr'}
    (h : (([], Sum.inl (⟨(itr, itrp, tr), PF⟩ : beh_adeq_state_normal.{g})) :
        beh_adeq_state.{g}) =
      ([], Sum.inl (⟨(itr', itrp', tr'), PF'⟩ : beh_adeq_state_normal.{g}))) :
    tr = tr' := by
  have hs := Sum.inl.inj (congrArg Prod.snd h)
  exact congrArg (fun st : beh_adeq_state_normal.{g} => st.val.2.2) hs

private theorem cfold_done_eq {retv : Any.t.{g}}
    (args : ExTr._deg (ExTr._op._done retv) → ExTr.t.{g}) :
    ExCoU.cfold ExTr._t (ExCoU._co.ccons (ExTr._op._done retv) args) =
      ExTr.done retv := by
  unfold ExTr.done ExCoU.cfold ExCoU.toObj
  apply congrArg PFunctor.M.mk
  exact Sigma.ext rfl (heq_of_eq (by funext idx; cases idx))

private theorem cfold_abort_eq
    (args : ExTr._deg (ExTr._op._abort : ExTr._op.{g}) → ExTr.t.{g}) :
    ExCoU.cfold ExTr._t (ExCoU._co.ccons ExTr._op._abort args) =
      ExTr.abort := by
  unfold ExTr.abort ExCoU.cfold ExCoU.toObj
  apply congrArg PFunctor.M.mk
  exact Sigma.ext rfl (heq_of_eq (by funext idx; cases idx))

private theorem cfold_error_eq
    (args : ExTr._deg (ExTr._op._error : ExTr._op.{g}) → ExTr.t.{g}) :
    ExCoU.cfold ExTr._t (ExCoU._co.ccons ExTr._op._error args) =
      ExTr.error := by
  unfold ExTr.error ExCoU.cfold ExCoU.toObj
  apply congrArg PFunctor.M.mk
  exact Sigma.ext rfl (heq_of_eq (by funext idx; cases idx))

private theorem cfold_hang_eq {e : hangE.{g}}
    (args : ExTr._deg (ExTr._op._hang e) → ExTr.t.{g}) :
    ExCoU.cfold ExTr._t (ExCoU._co.ccons (ExTr._op._hang e) args) =
      ExTr.hang e := by
  unfold ExTr.hang ExCoU.cfold ExCoU.toObj
  apply congrArg PFunctor.M.mk
  exact Sigma.ext rfl (heq_of_eq (by funext idx; cases idx))

private theorem cfold_interact_eq {hd : outinE.{g}}
    (args : ExTr._deg (ExTr._op._interact hd) → ExTr.t.{g}) :
    ExCoU.cfold ExTr._t (ExCoU._co.ccons (ExTr._op._interact hd) args) =
      ExTr.interact hd (args PUnit.unit) := by
  unfold ExTr.interact ExCoU.cfold ExCoU.toObj
  apply congrArg PFunctor.M.mk
  exact Sigma.ext rfl (heq_of_eq (by funext idx; cases idx; rfl))

private theorem cfold_tau_eq
    (args : ExTr._deg (ExTr._op._tau : ExTr._op.{g}) → ExTr.t.{g}) :
    ExCoU.cfold ExTr._t (ExCoU._co.ccons ExTr._op._tau args) =
      ExTr.tau (args PUnit.unit) := by
  unfold ExTr.tau ExCoU.cfold ExCoU.toObj
  apply congrArg PFunctor.M.mk
  exact Sigma.ext rfl (heq_of_eq (by funext idx; cases idx; rfl))

private theorem cfold_choose_eq {X : Type (g+1)} {x : X}
    (args : ExTr._deg (ExTr._op._choose X x) → ExTr.t.{g}) :
    ExCoU.cfold ExTr._t (ExCoU._co.ccons (ExTr._op._choose X x) args) =
      ExTr.choose X x (args PUnit.unit) := by
  unfold ExTr.choose ExCoU.cfold ExCoU.toObj
  apply congrArg PFunctor.M.mk
  exact Sigma.ext rfl (heq_of_eq (by funext idx; cases idx; rfl))

private theorem cfold_take_eq {X : Type (g+1)}
    (args : ExTr._deg (ExTr._op._take X) → ExTr.t.{g}) :
    ExCoU.cfold ExTr._t (ExCoU._co.ccons (ExTr._op._take X) args) =
      ExTr.take X (args PUnit.unit) := by
  unfold ExTr.take ExCoU.cfold ExCoU.toObj
  apply congrArg PFunctor.M.mk
  exact Sigma.ext rfl (heq_of_eq (by funext idx; cases idx; rfl))

@[rocq_alias beh_adeq_rel_sound1_ub_spin]
theorem beh_adeq_rel_sound1_ub_spin :
    ∀ extr : ExTr.t.{g},
      ExCoU.cclos ExTr._t beh_adeq_rel ([], Sum.inr Tr.spin) extr →
      extr_spin extr := by
  let L : ExTr.t.{g} → Prop :=
    fun extr => ExCoU.cclos ExTr._t beh_adeq_rel ([], Sum.inr Tr.spin) extr
  have hacc : L <1= extr_spin := by
    apply paco1_acc _extr_spin
    intro rr _hbot hcih extr HC
    rcases cclos_inv HC with ⟨op, xs, args, Hextr, REL, INF⟩
    subst extr
    generalize hst : (([], Sum.inr Tr.spin) : beh_adeq_state.{g}) = st at REL
    generalize hext :
      (ExCoU._co.ccons op xs : ExCoU._co ExTr._t.{g} beh_adeq_state.{g}) = ext at REL
    cases REL with
    | beh_adeq_interact =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_hang =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_done =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_abort =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_take_ub =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_ind =>
        have hfst := congrArg Prod.fst hst
        simp at hfst
    | beh_adeq_proph_spin =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_tau_spin =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_choose_spin =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_take_spin =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_ub_ret retv =>
        have hs := congrArg Prod.snd hst
        simp at hs
        exact False.elim (tr_spin_ne_done hs)
    | beh_adeq_ub_abort =>
        have hs := congrArg Prod.snd hst
        simp at hs
        exact False.elim (tr_spin_ne_abort hs)
    | beh_adeq_ub_error =>
        have hs := congrArg Prod.snd hst
        simp at hs
        exact False.elim (tr_spin_ne_error hs)
    | beh_adeq_ub_spin =>
        cases hext
        cases hst
        apply paco1_fold
        exact _extr_spin.extr_spin_tau (args PUnit.unit)
          (Or.inr (hcih (args PUnit.unit) (INF PUnit.unit)))
    | beh_adeq_ub_hang =>
        have hs := congrArg Prod.snd hst
        simp at hs
        exact False.elim (tr_spin_ne_hang hs)
    | beh_adeq_ub_io =>
        have hs := congrArg Prod.snd hst
        simp at hs
        exact False.elim (tr_spin_ne_interact hs)
  intro extr HC
  exact hacc extr HC

private theorem steps_silent_spin_sound
    {itrs_final itrs : Beh.L.{g} × Beh.L.{g}}
    {l : beh_adeq_cont.{g}} (STEPS : steps_silent Tr.spin itrs_final itrs l) :
    ∀ extr : ExTr.t.{g},
      ExCoU.cclos ExTr._t beh_adeq_rel (l, Sum.inr Tr.spin) extr →
      extr_spin extr := by
  induction STEPS with
  | steps_silent_ret retv RET_OP RET_FINAL =>
      intro extr Hcl
      exact False.elim (tr_spin_ne_done RET_OP)
  | steps_silent_abort ABORT_OP =>
      intro extr Hcl
      exact False.elim (tr_spin_ne_abort ABORT_OP)
  | steps_silent_hang O I fn args ktr1 ktr2 HANG_OP HANG_FINAL =>
      intro extr Hcl
      exact False.elim (tr_spin_ne_hang HANG_OP)
  | steps_silent_interact O I fn args retv ktr1 ktr2 trtl INTERACT_OP INTERACT_FINAL =>
      intro extr Hcl
      exact False.elim (tr_spin_ne_interact INTERACT_OP)
  | steps_silent_choose X x l ktr1 ktr2 SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv (Sum.inl (ExTr._op._choose X x)) l
          (Sum.inr Tr.spin) Hcl with
        ⟨op, xs, args, Hextr, TRN, INF⟩
      subst extr
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_choose_eq args]
      apply paco1_fold
      exact _extr_spin.extr_spin_choose X x (args PUnit.unit)
        (Or.inl (IH (args PUnit.unit) (INF PUnit.unit)))
  | steps_silent_tau l itr1 itr2 SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv (Sum.inl ExTr._op._tau) l
          (Sum.inr Tr.spin) Hcl with
        ⟨op, xs, args, Hextr, TRN, INF⟩
      subst extr
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_tau_eq args]
      apply paco1_fold
      exact _extr_spin.extr_spin_tau (args PUnit.unit)
        (Or.inl (IH (args PUnit.unit) (INF PUnit.unit)))
  | steps_silent_take_success P p l ktr1 ktr2 SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv
          (Sum.inl (ExTr._op._take (EventProp.{g} P))) l
          (Sum.inr Tr.spin) Hcl with
        ⟨op, xs, args, Hextr, TRN, INF⟩
      subst extr
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_take_eq args]
      apply paco1_fold
      exact _extr_spin.extr_spin_take (EventProp.{g} P) (args PUnit.unit)
        (Or.inl (IH (args PUnit.unit) (INF PUnit.unit)))
  | steps_silent_take_ub P contra ktr1 ktr2 UB_FINAL =>
      intro extr Hcl
      rcases cclos_cont_inv (Sum.inr P) [] (Sum.inr Tr.spin) Hcl with
        ⟨op, xs, args, Hextr, TRN, INF⟩
      subst extr
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_take_eq args]
      apply paco1_fold
      exact _extr_spin.extr_spin_take (EventProp.{g} P) (args PUnit.unit)
        (Or.inl (beh_adeq_rel_sound1_ub_spin (args PUnit.unit) (INF PUnit.unit)))
  | steps_silent_proph fn args l itr1 itr2 SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv
          (Sum.inl
            (ExTr._op._interact
              (outinE.obs_io (prefix_proph ++ fn) Any.t.{g} prophUnit.{g}
                args prophUnitVal))) l (Sum.inr Tr.spin) Hcl with
        ⟨op, xs, args', Hextr, TRN, INF⟩
      subst extr
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_interact_eq args']
      apply paco1_fold
      exact _extr_spin.extr_spin_prophecy fn args (args' PUnit.unit)
        (Or.inl (IH (args' PUnit.unit) (INF PUnit.unit)))

@[rocq_alias beh_adeq_rel_sound1_spin]
theorem beh_adeq_rel_sound1_spin :
    ∀ (itr itr_p : Beh.L.{g}) (extr : ExTr.t.{g})
      (PF : comp_sim itr itr_p ∧ Beh.of_itree itr Tr.spin),
      ExCoU.cclos ExTr._t beh_adeq_rel
        ([], Sum.inl (⟨(itr, itr_p, Tr.spin), PF⟩ :
          beh_adeq_state_normal.{g})) extr →
      extr_spin extr := by
  let L : ExTr.t.{g} → Prop :=
    fun extr =>
      ∃ (itr itr_p : Beh.L.{g})
        (PF : comp_sim itr itr_p ∧ Beh.of_itree itr Tr.spin),
        ExCoU.cclos ExTr._t beh_adeq_rel
          ([], Sum.inl (⟨(itr, itr_p, Tr.spin), PF⟩ :
            beh_adeq_state_normal.{g})) extr
  have hacc : L <1= extr_spin := by
    apply paco1_acc _extr_spin
    intro rr _hbot hcih extr HC
    rcases HC with ⟨itr, itr_p, PF, HC⟩
    rcases cclos_inv HC with ⟨op, xs, cargs, Hextr, REL, INF⟩
    subst extr
    generalize hst :
      (([], Sum.inl (⟨(itr, itr_p, Tr.spin), PF⟩ :
        beh_adeq_state_normal.{g})) : beh_adeq_state.{g}) = st at REL
    generalize hext :
      (ExCoU._co.ccons op xs : ExCoU._co ExTr._t.{g} beh_adeq_state.{g}) = ext at REL
    cases REL with
    | beh_adeq_interact =>
        have htr := state_normal_trace_eq hst
        exact False.elim (tr_spin_ne_interact htr)
    | beh_adeq_hang =>
        have htr := state_normal_trace_eq hst
        exact False.elim (tr_spin_ne_hang htr)
    | beh_adeq_done =>
        have htr := state_normal_trace_eq hst
        exact False.elim (tr_spin_ne_done htr)
    | beh_adeq_abort =>
        have htr := state_normal_trace_eq hst
        exact False.elim (tr_spin_ne_abort htr)
    | beh_adeq_take_ub tr0 P FLS ktr_final1 ktr_final2 itr1 itr2 hd l PF_before STEP =>
        have htr := state_normal_trace_eq hst
        cases htr
        have Hcl :
            ExCoU.cclos ExTr._t beh_adeq_rel (hd :: l, Sum.inr Tr.spin)
              (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) :=
          beh_adeq_cont_add hd l (Sum.inr Tr.spin) op xs cargs hext.symm INF
        exact paco1_mon _extr_spin
          (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) Bot1 rr
          (steps_silent_spin_sound STEP
            (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) Hcl)
          (fun _ hbot => False.elim hbot)
    | beh_adeq_ind =>
        have hfst := congrArg Prod.fst hst
        simp at hfst
    | beh_adeq_proph_spin fn arg itr0 itr_p0 PF0 PF2 =>
        cases hst
        cases hext
        rw [cfold_interact_eq cargs]
        apply paco1_fold
        exact _extr_spin.extr_spin_prophecy fn arg (cargs PUnit.unit)
          (Or.inr (hcih (cargs PUnit.unit)
            ⟨Tau (Tau itr0), Tau (Tau itr_p0), PF2, INF PUnit.unit⟩))
    | beh_adeq_tau_spin itr0 itr_p0 PF0 PF2 =>
        cases hst
        cases hext
        rw [cfold_tau_eq cargs]
        apply paco1_fold
        exact _extr_spin.extr_spin_tau (cargs PUnit.unit)
          (Or.inr (hcih (cargs PUnit.unit)
            ⟨itr0, itr_p0, PF2, INF PUnit.unit⟩))
    | beh_adeq_choose_spin X x ktr ktr_p PF0 PF2 STEP =>
        cases hst
        cases hext
        rw [cfold_choose_eq cargs]
        apply paco1_fold
        exact _extr_spin.extr_spin_choose X x (cargs PUnit.unit)
          (Or.inr (hcih (cargs PUnit.unit)
            ⟨ktr x, ktr_p x, PF2, INF PUnit.unit⟩))
    | beh_adeq_take_spin P x ktr ktr_p PF0 PF2 =>
        cases hst
        cases hext
        rw [cfold_take_eq cargs]
        apply paco1_fold
        exact _extr_spin.extr_spin_take (EventProp.{g} P) (cargs PUnit.unit)
          (Or.inr (hcih (cargs PUnit.unit)
            ⟨ktr (eventPropVal.{g} x), ktr_p (eventPropVal.{g} x), PF2,
              INF PUnit.unit⟩))
    | beh_adeq_ub_ret =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_ub_abort =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_ub_error =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_ub_spin =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_ub_hang =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_ub_io =>
        have hs := congrArg Prod.snd hst
        simp at hs
  intro itr itr_p extr PF HC
  exact hacc extr ⟨itr, itr_p, PF, HC⟩

@[rocq_alias beh_adeq_rel_sound1_ub]
theorem beh_adeq_rel_sound1_ub :
    ∀ (tr : Tr.t.{g}) (extr : ExTr.t.{g}),
      ExCoU.cclos ExTr._t beh_adeq_rel ([], Sum.inr tr) extr →
      tr_extr_relation tr extr := by
  let L : Tr.t.{g} → ExTr.t.{g} → Prop :=
    fun tr extr => ExCoU.cclos ExTr._t beh_adeq_rel ([], Sum.inr tr) extr
  have hacc : L <2= tr_extr_relation := by
    apply paco2_acc _tr_extr_relation
    intro rr _hbot hcih tr extr HC
    rcases cclos_inv HC with ⟨op, xs, args, Hextr, REL, INF⟩
    subst extr
    generalize hst : (([], Sum.inr tr) : beh_adeq_state.{g}) = st at REL
    generalize hext :
      (ExCoU._co.ccons op xs : ExCoU._co ExTr._t.{g} beh_adeq_state.{g}) = ext at REL
    cases REL with
    | beh_adeq_interact =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_hang =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_done =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_abort =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_take_ub =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_ind =>
        have hfst := congrArg Prod.fst hst
        simp at hfst
    | beh_adeq_proph_spin =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_tau_spin =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_choose_spin =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_take_spin =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_ub_ret retv =>
        have htr : tr = Tr.done retv := Sum.inr.inj (congrArg Prod.snd hst)
        cases htr
        cases hext
        rw [cfold_done_eq args]
        apply paco2_fold
        exact _tr_extr_relation.extr_done retv
    | beh_adeq_ub_abort =>
        have htr : tr = Tr.abort := Sum.inr.inj (congrArg Prod.snd hst)
        cases htr
        cases hext
        rw [cfold_abort_eq args]
        apply paco2_fold
        exact _tr_extr_relation.extr_abort
    | beh_adeq_ub_error =>
        have htr : tr = Tr.error := Sum.inr.inj (congrArg Prod.snd hst)
        cases htr
        cases hext
        rw [cfold_error_eq args]
        apply paco2_fold
        exact _tr_extr_relation.extr_error
    | beh_adeq_ub_spin =>
        have htr : tr = Tr.spin := Sum.inr.inj (congrArg Prod.snd hst)
        cases htr
        cases hext
        rw [cfold_tau_eq args]
        apply paco2_fold
        exact _tr_extr_relation.extr_case_spin (ExTr.tau (args PUnit.unit))
          (beh_adeq_rel_sound1_ub_spin (ExTr.tau (args PUnit.unit))
            (by
              rw [← cfold_tau_eq args]
              apply paco2_fold
              exact ExCoU._cclos.cclos_intro
                (C := ExTr._t) ([], Sum.inr Tr.spin) ExTr._op._tau
                (fun _ => ([], Sum.inr Tr.spin)) args
                beh_adeq_rel.beh_adeq_ub_spin
                (fun idx => Or.inl (INF idx))))
    | beh_adeq_ub_hang O fn arg =>
        have htr : tr = Tr.hang (hangE.obs_hang fn O arg) :=
          Sum.inr.inj (congrArg Prod.snd hst)
        cases htr
        cases hext
        rw [cfold_hang_eq args]
        apply paco2_fold
        exact _tr_extr_relation.extr_hang fn O arg
    | beh_adeq_ub_io O I fn arg rv trtl =>
        have htr : tr = Tr.interact (outinE.obs_io fn O I arg rv) trtl :=
          Sum.inr.inj (congrArg Prod.snd hst)
        cases htr
        cases hext
        rw [cfold_interact_eq args]
        apply paco2_fold
        exact _tr_extr_relation.extr_interact fn O I arg rv trtl
          (args PUnit.unit) (Or.inr (hcih trtl (args PUnit.unit) (INF PUnit.unit)))
  intro tr extr HC
  exact hacc tr extr HC

private theorem steps_silent_done_sound1 (retv : Any.t.{g})
    {itrs : Beh.L.{g} × Beh.L.{g}} {l : beh_adeq_cont.{g}}
    (STEPS : steps_silent (Tr.done retv)
      (Ret (E := coreE.{g}) (R := Any.t.{g}) retv,
       Ret (E := coreE.{g}) (R := Any.t.{g}) retv) itrs l) :
    ∀ (st : beh_adeq_state_normal.{g} ⊕ Tr.t.{g}) (extr : ExTr.t.{g}),
      ExCoU.cclos ExTr._t beh_adeq_rel (l, st) extr →
      tr_extr_relation (Tr.done retv) extr := by
  induction STEPS with
  | steps_silent_ret retv' RET_OP RET_FINAL =>
      intro st extr Hcl
      have hret : retv = retv' := tr_done_inj RET_OP
      cases hret
      rcases cclos_cont_inv (Sum.inl (ExTr._op._done retv)) [] st Hcl with
        ⟨op, xs, args, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_done_eq args]
      apply paco2_fold
      exact _tr_extr_relation.extr_done retv
  | steps_silent_abort ABORT_OP =>
      intro st extr Hcl
      have hd := congrArg PFunctor.M.dest ABORT_OP
      unfold Tr.done Tr.abort Tr.mk at hd
      have hfst := congrArg Sigma.fst hd
      simp at hfst
  | steps_silent_hang O I fn args ktr1 ktr2 HANG_OP HANG_FINAL =>
      intro st extr Hcl
      have hd := congrArg PFunctor.M.dest HANG_OP
      unfold Tr.done Tr.hang Tr.mk at hd
      have hfst := congrArg Sigma.fst hd
      simp at hfst
  | steps_silent_interact O I fn args rv ktr1 ktr2 trtl INTERACT_OP INTERACT_FINAL =>
      intro st extr Hcl
      have hd := congrArg PFunctor.M.dest INTERACT_OP
      unfold Tr.done Tr.interact Tr.mk at hd
      have hfst := congrArg Sigma.fst hd
      simp at hfst
  | steps_silent_choose X x l ktr1 ktr2 SELF IH =>
      intro st extr Hcl
      rcases cclos_cont_inv (Sum.inl (ExTr._op._choose X x)) l st Hcl with
        ⟨op, xs, args, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_choose_eq args]
      apply paco2_fold
      exact _tr_extr_relation.extr_choose_ind X x (args PUnit.unit)
        (Tr.done retv) (tr_extr_relation_step (IH st (args PUnit.unit) (INF PUnit.unit)))
  | steps_silent_tau l itr1 itr2 SELF IH =>
      intro st extr Hcl
      rcases cclos_cont_inv (Sum.inl ExTr._op._tau) l st Hcl with
        ⟨op, xs, args, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_tau_eq args]
      apply paco2_fold
      exact _tr_extr_relation.extr_tau_ind (args PUnit.unit)
        (Tr.done retv) (tr_extr_relation_step (IH st (args PUnit.unit) (INF PUnit.unit)))
  | steps_silent_take_success P p l ktr1 ktr2 SELF IH =>
      intro st extr Hcl
      rcases cclos_cont_inv
          (Sum.inl (ExTr._op._take (EventProp.{g} P))) l st Hcl with
        ⟨op, xs, args, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_take_eq args]
      apply paco2_fold
      exact _tr_extr_relation.extr_take_ind (EventProp.{g} P) (args PUnit.unit)
        (Tr.done retv) (tr_extr_relation_step (IH st (args PUnit.unit) (INF PUnit.unit)))
  | steps_silent_take_ub P contra ktr1 ktr2 UB_FINAL =>
      intro st extr Hcl
      have hfst := congrArg Prod.fst UB_FINAL
      exact False.elim (ret_ne_takeTreeEx (X := EventProp.{g} P) hfst)
  | steps_silent_proph fn args l itr1 itr2 SELF IH =>
      intro st extr Hcl
      rcases cclos_cont_inv
          (Sum.inl
            (ExTr._op._interact
              (outinE.obs_io (prefix_proph ++ fn) Any.t.{g} prophUnit.{g}
                args prophUnitVal))) l st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_interact_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_prophecy_ind fn args (cargs PUnit.unit)
        (Tr.done retv)
        (tr_extr_relation_step (IH st (cargs PUnit.unit) (INF PUnit.unit)))

private theorem steps_silent_hang_sound1 {O I : Type (g+1)}
    (fn : String) (arg : O) (ktr1 ktr2 : I → Beh.L.{g})
    {itrs : Beh.L.{g} × Beh.L.{g}} {l : beh_adeq_cont.{g}}
    (STEPS : steps_silent (Tr.hang (hangE.obs_hang fn O arg))
      (ioTreeEx fn arg ktr1, ioTreeEx (prefix_io ++ fn) arg ktr2) itrs l) :
    ∀ (st : beh_adeq_state_normal.{g} ⊕ Tr.t.{g}) (extr : ExTr.t.{g}),
      ExCoU.cclos ExTr._t beh_adeq_rel (l, st) extr →
      tr_extr_relation (Tr.hang (hangE.obs_hang fn O arg)) extr := by
  induction STEPS with
  | steps_silent_ret retv RET_OP RET_FINAL =>
      intro st extr Hcl
      have hd := congrArg PFunctor.M.dest RET_OP
      unfold Tr.hang Tr.done Tr.mk at hd
      have hfst := congrArg Sigma.fst hd
      simp at hfst
  | steps_silent_abort ABORT_OP =>
      intro st extr Hcl
      have hd := congrArg PFunctor.M.dest ABORT_OP
      unfold Tr.hang Tr.abort Tr.mk at hd
      have hfst := congrArg Sigma.fst hd
      simp at hfst
  | steps_silent_hang O' I' fn' args' ktr1' ktr2' HANG_OP HANG_FINAL =>
      intro st extr Hcl
      rw [HANG_OP]
      rcases cclos_cont_inv
          (Sum.inl
            (ExTr._op._hang (hangE.obs_hang (prefix_io ++ fn') O' args'))) [] st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_hang_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_hang fn' O' args'
  | steps_silent_interact O' I' fn' args' rv ktr1' ktr2' trtl INTERACT_OP INTERACT_FINAL =>
      intro st extr Hcl
      have hd := congrArg PFunctor.M.dest INTERACT_OP
      unfold Tr.hang Tr.interact Tr.mk at hd
      have hfst := congrArg Sigma.fst hd
      simp at hfst
  | steps_silent_choose X x l ktr1' ktr2' SELF IH =>
      intro st extr Hcl
      rcases cclos_cont_inv (Sum.inl (ExTr._op._choose X x)) l st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_choose_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_choose_ind X x (cargs PUnit.unit)
        (Tr.hang (hangE.obs_hang fn O arg))
        (tr_extr_relation_step (IH st (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_tau l itr1 itr2 SELF IH =>
      intro st extr Hcl
      rcases cclos_cont_inv (Sum.inl ExTr._op._tau) l st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_tau_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_tau_ind (cargs PUnit.unit)
        (Tr.hang (hangE.obs_hang fn O arg))
        (tr_extr_relation_step (IH st (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_take_success P p l ktr1' ktr2' SELF IH =>
      intro st extr Hcl
      rcases cclos_cont_inv
          (Sum.inl (ExTr._op._take (EventProp.{g} P))) l st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_take_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_take_ind (EventProp.{g} P) (cargs PUnit.unit)
        (Tr.hang (hangE.obs_hang fn O arg))
        (tr_extr_relation_step (IH st (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_take_ub P contra ktr1' ktr2' UB_FINAL =>
      intro st extr Hcl
      have hfst := congrArg Prod.fst UB_FINAL
      exact False.elim (ioTreeEx_ne_takeTreeEx hfst)
  | steps_silent_proph fn' args' l itr1 itr2 SELF IH =>
      intro st extr Hcl
      rcases cclos_cont_inv
          (Sum.inl
            (ExTr._op._interact
              (outinE.obs_io (prefix_proph ++ fn') Any.t.{g} prophUnit.{g}
                args' prophUnitVal))) l st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_interact_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_prophecy_ind fn' args' (cargs PUnit.unit)
        (Tr.hang (hangE.obs_hang fn O arg))
        (tr_extr_relation_step (IH st (cargs PUnit.unit) (INF PUnit.unit)))

private theorem steps_silent_take_ub_sound1
    {P : Prop} (ktr1 ktr2 : EventProp.{g} P → Beh.L.{g})
    {tr : Tr.t.{g}} {itrs : Beh.L.{g} × Beh.L.{g}}
    {l : beh_adeq_cont.{g}}
    (STEPS : steps_silent tr
      (takePropTreeEx P ktr1, takePropTreeEx P ktr2) itrs l) :
    ∀ extr : ExTr.t.{g},
      ExCoU.cclos ExTr._t beh_adeq_rel (l, Sum.inr tr) extr →
      tr_extr_relation tr extr := by
  induction STEPS with
  | steps_silent_ret retv RET_OP RET_FINAL =>
      intro extr Hcl
      cases RET_OP
      rcases cclos_cont_inv (Sum.inl (ExTr._op._done retv)) [] (Sum.inr (Tr.done retv)) Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_done_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_done retv
  | steps_silent_abort ABORT_OP =>
      intro extr Hcl
      cases ABORT_OP
      rcases cclos_cont_inv (Sum.inl ExTr._op._abort) [] (Sum.inr Tr.abort) Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_abort_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_abort
  | steps_silent_hang O I fn args ktr1' ktr2' HANG_OP HANG_FINAL =>
      intro extr Hcl
      have hfst := congrArg Prod.fst HANG_FINAL
      exact False.elim (ioTreeEx_ne_takeTreeEx hfst.symm)
  | steps_silent_interact O I fn args rv ktr1' ktr2' trtl INTERACT_OP INTERACT_FINAL =>
      intro extr Hcl
      have hfst := congrArg Prod.fst INTERACT_FINAL
      exact False.elim (ioTreeEx_ne_takeTreeEx hfst.symm)
  | steps_silent_choose X x l ktr1' ktr2' SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv (Sum.inl (ExTr._op._choose X x)) l (Sum.inr tr) Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_choose_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_choose_ind X x (cargs PUnit.unit) tr
        (tr_extr_relation_step (IH (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_tau l itr1 itr2 SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv (Sum.inl ExTr._op._tau) l (Sum.inr tr) Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_tau_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_tau_ind (cargs PUnit.unit) tr
        (tr_extr_relation_step (IH (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_take_success P' p l ktr1' ktr2' SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv
          (Sum.inl (ExTr._op._take (EventProp.{g} P'))) l (Sum.inr tr) Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_take_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_take_ind (EventProp.{g} P') (cargs PUnit.unit) tr
        (tr_extr_relation_step (IH (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_take_ub P' contra ktr1' ktr2' UB_FINAL =>
      intro extr Hcl
      rcases cclos_cont_inv (Sum.inr P') [] (Sum.inr tr) Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_take_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_take_ind (EventProp.{g} P') (cargs PUnit.unit) tr
        (tr_extr_relation_step
          (beh_adeq_rel_sound1_ub tr (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_proph fn args l itr1 itr2 SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv
          (Sum.inl
            (ExTr._op._interact
              (outinE.obs_io (prefix_proph ++ fn) Any.t.{g} prophUnit.{g}
                args prophUnitVal))) l (Sum.inr tr) Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_interact_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_prophecy_ind fn args (cargs PUnit.unit) tr
        (tr_extr_relation_step (IH (cargs PUnit.unit) (INF PUnit.unit)))

private theorem steps_silent_interact_sound1 {O I : Type (g+1)}
    (fn : String) (arg : O) (rv : I) (evs : Tr.t.{g})
    (ktr1 ktr2 : I → Beh.L.{g})
    {itrs : Beh.L.{g} × Beh.L.{g}} {l : beh_adeq_cont.{g}}
    {st_after : beh_adeq_state_normal.{g} ⊕ Tr.t.{g}}
    (STEPS : steps_silent
      (Tr.interact (outinE.obs_io fn O I arg rv) evs)
      (ioTreeEx fn arg ktr1, ioTreeEx (prefix_io ++ fn) arg ktr2) itrs l)
    (TAIL : ∀ extr : ExTr.t.{g},
      ExCoU.cclos ExTr._t beh_adeq_rel ([], st_after) extr →
      tr_extr_relation evs extr) :
    ∀ extr : ExTr.t.{g},
      ExCoU.cclos ExTr._t beh_adeq_rel (l, st_after) extr →
      tr_extr_relation (Tr.interact (outinE.obs_io fn O I arg rv) evs) extr := by
  induction STEPS with
  | steps_silent_ret retv RET_OP RET_FINAL =>
      intro extr Hcl
      have hfst := congrArg Prod.fst RET_FINAL
      exact False.elim (ret_ne_ioTreeEx hfst.symm)
  | steps_silent_abort ABORT_OP =>
      intro extr Hcl
      have hd := congrArg PFunctor.M.dest ABORT_OP
      unfold Tr.interact Tr.abort Tr.mk at hd
      have hfst := congrArg Sigma.fst hd
      simp at hfst
  | steps_silent_hang O' I' fn' args' ktr1' ktr2' HANG_OP HANG_FINAL =>
      intro extr Hcl
      have hd := congrArg PFunctor.M.dest HANG_OP
      unfold Tr.interact Tr.hang Tr.mk at hd
      have hfst := congrArg Sigma.fst hd
      simp at hfst
  | steps_silent_interact O' I' fn' args' rv' ktr1' ktr2' trtl INTERACT_OP INTERACT_FINAL =>
      intro extr Hcl
      have htail : evs = trtl := tr_interact_tail_inj INTERACT_OP
      rw [INTERACT_OP]
      rcases cclos_cont_inv
          (Sum.inl
            (ExTr._op._interact
              (outinE.obs_io (prefix_io ++ fn') O' I' args' rv'))) [] st_after Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_interact_eq cargs]
      apply paco2_fold
      have TAIL' : tr_extr_relation trtl (cargs PUnit.unit) := by
        rw [← htail]
        exact TAIL (cargs PUnit.unit) (INF PUnit.unit)
      exact _tr_extr_relation.extr_interact fn' O' I' args' rv' trtl
        (cargs PUnit.unit)
        (Or.inl TAIL')
  | steps_silent_choose X x l ktr1' ktr2' SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv (Sum.inl (ExTr._op._choose X x)) l st_after Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_choose_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_choose_ind X x (cargs PUnit.unit)
        (Tr.interact (outinE.obs_io fn O I arg rv) evs)
        (tr_extr_relation_step (IH (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_tau l itr1 itr2 SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv (Sum.inl ExTr._op._tau) l st_after Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_tau_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_tau_ind (cargs PUnit.unit)
        (Tr.interact (outinE.obs_io fn O I arg rv) evs)
        (tr_extr_relation_step (IH (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_take_success P p l ktr1' ktr2' SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv
          (Sum.inl (ExTr._op._take (EventProp.{g} P))) l st_after Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_take_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_take_ind (EventProp.{g} P) (cargs PUnit.unit)
        (Tr.interact (outinE.obs_io fn O I arg rv) evs)
        (tr_extr_relation_step (IH (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_take_ub P contra ktr1' ktr2' UB_FINAL =>
      intro extr Hcl
      have hfst := congrArg Prod.fst UB_FINAL
      exact False.elim (ioTreeEx_ne_takeTreeEx hfst)
  | steps_silent_proph fn' args' l itr1 itr2 SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv
          (Sum.inl
            (ExTr._op._interact
              (outinE.obs_io (prefix_proph ++ fn') Any.t.{g} prophUnit.{g}
                args' prophUnitVal))) l st_after Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_interact_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_prophecy_ind fn' args' (cargs PUnit.unit)
        (Tr.interact (outinE.obs_io fn O I arg rv) evs)
        (tr_extr_relation_step (IH (cargs PUnit.unit) (INF PUnit.unit)))

private theorem steps_silent_interact_sound1_open
    {r : Tr.t.{g} → ExTr.t.{g} → Prop}
    {O I : Type (g+1)}
    (fn : String) (arg : O) (rv : I) (evs : Tr.t.{g})
    (ktr1 ktr2 : I → Beh.L.{g})
    {itrs : Beh.L.{g} × Beh.L.{g}} {l : beh_adeq_cont.{g}}
    {st_after : beh_adeq_state_normal.{g} ⊕ Tr.t.{g}}
    (STEPS : steps_silent
      (Tr.interact (outinE.obs_io fn O I arg rv) evs)
      (ioTreeEx fn arg ktr1, ioTreeEx (prefix_io ++ fn) arg ktr2) itrs l)
    (TAIL : ∀ extr : ExTr.t.{g},
      ExCoU.cclos ExTr._t beh_adeq_rel ([], st_after) extr →
      upaco2 (@_tr_extr_relation.{g}) r evs extr) :
    ∀ extr : ExTr.t.{g},
      ExCoU.cclos ExTr._t beh_adeq_rel (l, st_after) extr →
      paco2 (@_tr_extr_relation.{g}) r
        (Tr.interact (outinE.obs_io fn O I arg rv) evs) extr := by
  induction STEPS with
  | steps_silent_ret retv RET_OP RET_FINAL =>
      intro extr Hcl
      have hfst := congrArg Prod.fst RET_FINAL
      exact False.elim (ret_ne_ioTreeEx hfst.symm)
  | steps_silent_abort ABORT_OP =>
      intro extr Hcl
      have hd := congrArg PFunctor.M.dest ABORT_OP
      unfold Tr.interact Tr.abort Tr.mk at hd
      have hfst := congrArg Sigma.fst hd
      simp at hfst
  | steps_silent_hang O' I' fn' args' ktr1' ktr2' HANG_OP HANG_FINAL =>
      intro extr Hcl
      have hd := congrArg PFunctor.M.dest HANG_OP
      unfold Tr.interact Tr.hang Tr.mk at hd
      have hfst := congrArg Sigma.fst hd
      simp at hfst
  | steps_silent_interact O' I' fn' args' rv' ktr1' ktr2' trtl INTERACT_OP INTERACT_FINAL =>
      intro extr Hcl
      have htail : evs = trtl := tr_interact_tail_inj INTERACT_OP
      rw [INTERACT_OP]
      rcases cclos_cont_inv
          (Sum.inl
            (ExTr._op._interact
              (outinE.obs_io (prefix_io ++ fn') O' I' args' rv'))) [] st_after Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_interact_eq cargs]
      apply paco2_fold
      have TAIL' : upaco2 (@_tr_extr_relation.{g}) r trtl (cargs PUnit.unit) := by
        rw [← htail]
        exact TAIL (cargs PUnit.unit) (INF PUnit.unit)
      exact _tr_extr_relation.extr_interact fn' O' I' args' rv' trtl
        (cargs PUnit.unit) TAIL'
  | steps_silent_choose X x l ktr1' ktr2' SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv (Sum.inl (ExTr._op._choose X x)) l st_after Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_choose_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_choose_ind X x (cargs PUnit.unit)
        (Tr.interact (outinE.obs_io fn O I arg rv) evs)
        (tr_extr_relation_step_current (IH (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_tau l itr1 itr2 SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv (Sum.inl ExTr._op._tau) l st_after Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_tau_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_tau_ind (cargs PUnit.unit)
        (Tr.interact (outinE.obs_io fn O I arg rv) evs)
        (tr_extr_relation_step_current (IH (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_take_success P p l ktr1' ktr2' SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv
          (Sum.inl (ExTr._op._take (EventProp.{g} P))) l st_after Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_take_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_take_ind (EventProp.{g} P) (cargs PUnit.unit)
        (Tr.interact (outinE.obs_io fn O I arg rv) evs)
        (tr_extr_relation_step_current (IH (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_take_ub P contra ktr1' ktr2' UB_FINAL =>
      intro extr Hcl
      have hfst := congrArg Prod.fst UB_FINAL
      exact False.elim (ioTreeEx_ne_takeTreeEx hfst)
  | steps_silent_proph fn' args' l itr1 itr2 SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv
          (Sum.inl
            (ExTr._op._interact
              (outinE.obs_io (prefix_proph ++ fn') Any.t.{g} prophUnit.{g}
                args' prophUnitVal))) l st_after Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_interact_eq cargs]
      apply paco2_fold
      exact _tr_extr_relation.extr_prophecy_ind fn' args' (cargs PUnit.unit)
        (Tr.interact (outinE.obs_io fn O I arg rv) evs)
        (tr_extr_relation_step_current (IH (cargs PUnit.unit) (INF PUnit.unit)))

@[rocq_alias beh_adeq_rel_sound1]
theorem beh_adeq_rel_sound1 :
    ∀ (itr itr_p : Beh.L.{g}) (tr : Tr.t.{g})
      (PF : comp_sim itr itr_p ∧ Beh.of_itree itr tr) (extr : ExTr.t.{g}),
      ExCoU.cclos ExTr._t beh_adeq_rel
        ([], Sum.inl (⟨(itr, itr_p, tr), PF⟩ :
          beh_adeq_state_normal.{g})) extr →
      tr_extr_relation tr extr := by
  let L : Tr.t.{g} → ExTr.t.{g} → Prop :=
    fun tr extr =>
      ∃ (itr itr_p : Beh.L.{g})
        (PF : comp_sim itr itr_p ∧ Beh.of_itree itr tr),
        ExCoU.cclos ExTr._t beh_adeq_rel
          ([], Sum.inl (⟨(itr, itr_p, tr), PF⟩ :
            beh_adeq_state_normal.{g})) extr
  have hacc : L <2= tr_extr_relation := by
    apply paco2_acc _tr_extr_relation
    intro rr _hbot hcih tr extr HC
    rcases HC with ⟨itr, itr_p, PF, HC⟩
    by_cases Hspin : tr = Tr.spin
    · subst tr
      apply paco2_fold
      exact _tr_extr_relation.extr_case_spin extr
        (beh_adeq_rel_sound1_spin itr itr_p extr PF HC)
    · rcases cclos_inv HC with ⟨op, xs, cargs, Hextr, REL, INF⟩
      generalize hst :
        (([], Sum.inl (⟨(itr, itr_p, tr), PF⟩ :
          beh_adeq_state_normal.{g})) : beh_adeq_state.{g}) = st at REL
      generalize hext :
        (ExCoU._co.ccons op xs : ExCoU._co ExTr._t.{g} beh_adeq_state.{g}) = ext at REL
      cases REL with
      | beh_adeq_interact O I fn arg rv ktr1 ktr2 itr1 itr2 hd l evs PF_before PF_after STEP =>
          have htr := state_normal_trace_eq hst
          cases htr
          let st_after : beh_adeq_state_normal.{g} ⊕ Tr.t.{g} :=
            Sum.inl (⟨(ktr1 rv, ktr2 rv, evs), PF_after⟩ :
              beh_adeq_state_normal.{g})
          have Hcl :
              ExCoU.cclos ExTr._t beh_adeq_rel (hd :: l, st_after)
                (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) :=
            beh_adeq_cont_add hd l st_after op xs cargs hext.symm INF
          rw [Hextr]
          exact steps_silent_interact_sound1_open
            (r := rr) fn arg rv evs ktr1 ktr2 STEP
            (fun extr HCtail =>
              Or.inr (hcih evs extr ⟨ktr1 rv, ktr2 rv, PF_after, HCtail⟩))
            (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) Hcl
      | beh_adeq_hang O I fn arg ktr1 ktr2 itr1 itr2 hd l PF_before STEP =>
          have htr := state_normal_trace_eq hst
          cases htr
          let st_after : beh_adeq_state_normal.{g} ⊕ Tr.t.{g} :=
            Sum.inl dummy_cont
          have Hcl :
              ExCoU.cclos ExTr._t beh_adeq_rel (hd :: l, st_after)
                (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) :=
            beh_adeq_cont_add hd l st_after op xs cargs hext.symm INF
          rw [Hextr]
          exact tr_extr_relation_lift
            (steps_silent_hang_sound1 fn arg ktr1 ktr2 STEP st_after
              (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) Hcl)
      | beh_adeq_done retv itr1 itr2 hd l PF_before STEP =>
          have htr := state_normal_trace_eq hst
          cases htr
          let st_after : beh_adeq_state_normal.{g} ⊕ Tr.t.{g} :=
            Sum.inl dummy_cont
          have Hcl :
              ExCoU.cclos ExTr._t beh_adeq_rel (hd :: l, st_after)
                (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) :=
            beh_adeq_cont_add hd l st_after op xs cargs hext.symm INF
          rw [Hextr]
          exact tr_extr_relation_lift
            (steps_silent_done_sound1 retv STEP st_after
              (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) Hcl)
      | beh_adeq_abort itr1 itr2 PF_before =>
          have htr := state_normal_trace_eq hst
          cases htr
          cases hext
          rw [Hextr, cfold_abort_eq cargs]
          apply paco2_fold
          exact _tr_extr_relation.extr_abort
      | beh_adeq_take_ub tr0 P FLS ktr_final1 ktr_final2 itr1 itr2 hd l PF_before STEP =>
          have htr := state_normal_trace_eq hst
          cases htr
          let st_after : beh_adeq_state_normal.{g} ⊕ Tr.t.{g} :=
            Sum.inr tr
          have Hcl :
              ExCoU.cclos ExTr._t beh_adeq_rel (hd :: l, st_after)
                (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) :=
            beh_adeq_cont_add hd l st_after op xs cargs hext.symm INF
          rw [Hextr]
          exact tr_extr_relation_lift
            (steps_silent_take_ub_sound1 ktr_final1 ktr_final2 STEP
              (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) Hcl)
      | beh_adeq_ind =>
          have hfst := congrArg Prod.fst hst
          simp at hfst
      | beh_adeq_proph_spin =>
          have htr := state_normal_trace_eq hst
          exact False.elim (Hspin htr)
      | beh_adeq_tau_spin =>
          have htr := state_normal_trace_eq hst
          exact False.elim (Hspin htr)
      | beh_adeq_choose_spin =>
          have htr := state_normal_trace_eq hst
          exact False.elim (Hspin htr)
      | beh_adeq_take_spin =>
          have htr := state_normal_trace_eq hst
          exact False.elim (Hspin htr)
      | beh_adeq_ub_ret =>
          have hs := congrArg Prod.snd hst
          simp at hs
      | beh_adeq_ub_abort =>
          have hs := congrArg Prod.snd hst
          simp at hs
      | beh_adeq_ub_error =>
          have hs := congrArg Prod.snd hst
          simp at hs
      | beh_adeq_ub_spin =>
          have hs := congrArg Prod.snd hst
          simp at hs
      | beh_adeq_ub_hang =>
          have hs := congrArg Prod.snd hst
          simp at hs
      | beh_adeq_ub_io =>
          have hs := congrArg Prod.snd hst
          simp at hs
  intro itr itr_p tr PF extr HC
  exact hacc tr extr ⟨itr, itr_p, PF, HC⟩

private theorem steps_silent_done_sound2 (retv : Any.t.{g})
    {itrs : Beh.L.{g} × Beh.L.{g}} {l : beh_adeq_cont.{g}}
    (STEPS : steps_silent (Tr.done retv)
      (Ret (E := coreE.{g}) (R := Any.t.{g}) retv,
       Ret (E := coreE.{g}) (R := Any.t.{g}) retv) itrs l) :
    ∀ (st : beh_adeq_state_normal.{g} ⊕ Tr.t.{g}) (extr : ExTr.t.{g}),
      ExCoU.cclos ExTr._t beh_adeq_rel (l, st) extr →
      ExBeh.of_itree itrs.2 extr := by
  induction STEPS with
  | steps_silent_ret retv' RET_OP RET_FINAL =>
      intro st extr Hcl
      have hret : retv = retv' := tr_done_inj RET_OP
      cases hret
      rcases cclos_cont_inv (Sum.inl (ExTr._op._done retv)) [] st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_done_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_final retv
  | steps_silent_abort ABORT_OP =>
      intro st extr Hcl
      rcases cclos_cont_inv (Sum.inl ExTr._op._abort) [] st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_abort_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_abort
        (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)
  | steps_silent_hang O I fn args ktr1 ktr2 HANG_OP HANG_FINAL =>
      intro st extr Hcl
      have hd := congrArg PFunctor.M.dest HANG_OP
      unfold Tr.done Tr.hang Tr.mk at hd
      have hfst := congrArg Sigma.fst hd
      simp at hfst
  | steps_silent_interact O I fn args rv ktr1 ktr2 trtl INTERACT_OP INTERACT_FINAL =>
      intro st extr Hcl
      have hd := congrArg PFunctor.M.dest INTERACT_OP
      unfold Tr.done Tr.interact Tr.mk at hd
      have hfst := congrArg Sigma.fst hd
      simp at hfst
  | steps_silent_choose X x l ktr1 ktr2 SELF IH =>
      intro st extr Hcl
      rcases cclos_cont_inv (Sum.inl (ExTr._op._choose X x)) l st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_choose_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_choose X x ktr2 (cargs PUnit.unit)
        (Or.inl (IH st (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_tau l itr1 itr2 SELF IH =>
      intro st extr Hcl
      rcases cclos_cont_inv (Sum.inl ExTr._op._tau) l st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_tau_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_tau itr2 (cargs PUnit.unit)
        (Or.inl (IH st (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_take_success P p l ktr1 ktr2 SELF IH =>
      intro st extr Hcl
      rcases cclos_cont_inv
          (Sum.inl (ExTr._op._take (EventProp.{g} P))) l st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_take_eq cargs]
      apply paco2_fold
      apply ExBeh._of_itreeF.sb_take (EventProp.{g} P) ktr2 (cargs PUnit.unit)
      intro p'
      have hp : p' = eventPropVal.{g} p := Subsingleton.elim p' (eventPropVal.{g} p)
      rw [hp]
      exact Or.inl (IH st (cargs PUnit.unit) (INF PUnit.unit))
  | steps_silent_take_ub P contra ktr1 ktr2 UB_FINAL =>
      intro st extr Hcl
      have hfst := congrArg Prod.fst UB_FINAL
      exact False.elim (ret_ne_takeTreeEx (X := EventProp.{g} P) hfst)
  | steps_silent_proph fn args l itr1 itr2 SELF IH =>
      intro st extr Hcl
      rcases cclos_cont_inv
          (Sum.inl
            (ExTr._op._interact
              (outinE.obs_io (prefix_proph ++ fn) Any.t.{g} prophUnit.{g}
                args prophUnitVal))) l st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_interact_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_interact Any.t.{g} prophUnit.{g}
        (prefix_proph ++ fn) args prophUnitVal (cargs PUnit.unit)
        (fun _ : prophUnit.{g} => Tau (Tau itr2))
        (Or.inl (IH st (cargs PUnit.unit) (INF PUnit.unit)))

private theorem steps_silent_hang_sound2 {O I : Type (g+1)}
    (fn : String) (arg : O) (ktr1 ktr2 : I → Beh.L.{g})
    {itrs : Beh.L.{g} × Beh.L.{g}} {l : beh_adeq_cont.{g}}
    (STEPS : steps_silent (Tr.hang (hangE.obs_hang fn O arg))
      (ioTreeEx fn arg ktr1, ioTreeEx (prefix_io ++ fn) arg ktr2) itrs l) :
    ∀ (st : beh_adeq_state_normal.{g} ⊕ Tr.t.{g}) (extr : ExTr.t.{g}),
      ExCoU.cclos ExTr._t beh_adeq_rel (l, st) extr →
      ExBeh.of_itree itrs.2 extr := by
  induction STEPS with
  | steps_silent_ret retv RET_OP RET_FINAL =>
      intro st extr Hcl
      have hd := congrArg PFunctor.M.dest RET_OP
      unfold Tr.hang Tr.done Tr.mk at hd
      have hfst := congrArg Sigma.fst hd
      simp at hfst
  | steps_silent_abort ABORT_OP =>
      intro st extr Hcl
      rcases cclos_cont_inv (Sum.inl ExTr._op._abort) [] st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_abort_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_abort (ioTreeEx (prefix_io ++ fn) arg ktr2)
  | steps_silent_hang O' I' fn' args' ktr1' ktr2' HANG_OP HANG_FINAL =>
      intro st extr Hcl
      have htgt := congrArg Prod.snd HANG_FINAL
      rw [htgt]
      rcases cclos_cont_inv
          (Sum.inl
            (ExTr._op._hang (hangE.obs_hang (prefix_io ++ fn') O' args'))) [] st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_hang_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_hang O' I' fn' args' ktr2'
  | steps_silent_interact O' I' fn' args' rv ktr1' ktr2' trtl INTERACT_OP INTERACT_FINAL =>
      intro st extr Hcl
      have hd := congrArg PFunctor.M.dest INTERACT_OP
      unfold Tr.hang Tr.interact Tr.mk at hd
      have hfst := congrArg Sigma.fst hd
      simp at hfst
  | steps_silent_choose X x l ktr1' ktr2' SELF IH =>
      intro st extr Hcl
      rcases cclos_cont_inv (Sum.inl (ExTr._op._choose X x)) l st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_choose_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_choose X x ktr2' (cargs PUnit.unit)
        (Or.inl (IH st (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_tau l itr1 itr2 SELF IH =>
      intro st extr Hcl
      rcases cclos_cont_inv (Sum.inl ExTr._op._tau) l st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_tau_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_tau itr2 (cargs PUnit.unit)
        (Or.inl (IH st (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_take_success P p l ktr1' ktr2' SELF IH =>
      intro st extr Hcl
      rcases cclos_cont_inv
          (Sum.inl (ExTr._op._take (EventProp.{g} P))) l st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_take_eq cargs]
      apply paco2_fold
      apply ExBeh._of_itreeF.sb_take (EventProp.{g} P) ktr2' (cargs PUnit.unit)
      intro p'
      have hp : p' = eventPropVal.{g} p := Subsingleton.elim p' (eventPropVal.{g} p)
      rw [hp]
      exact Or.inl (IH st (cargs PUnit.unit) (INF PUnit.unit))
  | steps_silent_take_ub P contra ktr1' ktr2' UB_FINAL =>
      intro st extr Hcl
      have hfst := congrArg Prod.fst UB_FINAL
      exact False.elim (ioTreeEx_ne_takeTreeEx hfst)
  | steps_silent_proph fn' args' l itr1 itr2 SELF IH =>
      intro st extr Hcl
      rcases cclos_cont_inv
          (Sum.inl
            (ExTr._op._interact
              (outinE.obs_io (prefix_proph ++ fn') Any.t.{g} prophUnit.{g}
                args' prophUnitVal))) l st Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_interact_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_interact Any.t.{g} prophUnit.{g}
        (prefix_proph ++ fn') args' prophUnitVal (cargs PUnit.unit)
        (fun _ : prophUnit.{g} => Tau (Tau itr2))
        (Or.inl (IH st (cargs PUnit.unit) (INF PUnit.unit)))

private theorem steps_silent_take_ub_sound2
    {P : Prop} (ktr1 ktr2 : EventProp.{g} P → Beh.L.{g})
    {tr : Tr.t.{g}} {itrs : Beh.L.{g} × Beh.L.{g}}
    {l : beh_adeq_cont.{g}}
    (STEPS : steps_silent tr
      (takePropTreeEx P ktr1, takePropTreeEx P ktr2) itrs l) :
    ∀ extr : ExTr.t.{g},
      ExCoU.cclos ExTr._t beh_adeq_rel (l, Sum.inr tr) extr →
      ExBeh.of_itree itrs.2 extr := by
  induction STEPS with
  | steps_silent_ret retv RET_OP RET_FINAL =>
      intro extr Hcl
      have hfst := congrArg Prod.fst RET_FINAL
      exact False.elim (ret_ne_takeTreeEx (X := EventProp.{g} P) hfst.symm)
  | steps_silent_abort ABORT_OP =>
      intro extr Hcl
      rcases cclos_cont_inv (Sum.inl ExTr._op._abort) [] (Sum.inr tr) Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_abort_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_abort (takePropTreeEx P ktr2)
  | steps_silent_hang O I fn args ktr1' ktr2' HANG_OP HANG_FINAL =>
      intro extr Hcl
      have hfst := congrArg Prod.fst HANG_FINAL
      exact False.elim (ioTreeEx_ne_takeTreeEx hfst.symm)
  | steps_silent_interact O I fn args rv ktr1' ktr2' trtl INTERACT_OP INTERACT_FINAL =>
      intro extr Hcl
      have hfst := congrArg Prod.fst INTERACT_FINAL
      exact False.elim (ioTreeEx_ne_takeTreeEx hfst.symm)
  | steps_silent_choose X x l ktr1' ktr2' SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv (Sum.inl (ExTr._op._choose X x)) l (Sum.inr tr) Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_choose_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_choose X x ktr2' (cargs PUnit.unit)
        (Or.inl (IH (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_tau l itr1 itr2 SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv (Sum.inl ExTr._op._tau) l (Sum.inr tr) Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_tau_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_tau itr2 (cargs PUnit.unit)
        (Or.inl (IH (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_take_success P' p l ktr1' ktr2' SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv
          (Sum.inl (ExTr._op._take (EventProp.{g} P'))) l (Sum.inr tr) Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_take_eq cargs]
      apply paco2_fold
      apply ExBeh._of_itreeF.sb_take (EventProp.{g} P') ktr2' (cargs PUnit.unit)
      intro p'
      have hp : p' = eventPropVal.{g} p := Subsingleton.elim p' (eventPropVal.{g} p)
      rw [hp]
      exact Or.inl (IH (cargs PUnit.unit) (INF PUnit.unit))
  | steps_silent_take_ub P' contra ktr1' ktr2' UB_FINAL =>
      intro extr Hcl
      have htgt := congrArg Prod.snd UB_FINAL
      rcases cclos_cont_inv (Sum.inr P') [] (Sum.inr tr) Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [htgt]
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_take_eq cargs]
      apply paco2_fold
      apply ExBeh._of_itreeF.sb_take (EventProp.{g} P') ktr2' (cargs PUnit.unit)
      intro p
      exact False.elim (eventProp_false_elim contra p)
  | steps_silent_proph fn args l itr1 itr2 SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv
          (Sum.inl
            (ExTr._op._interact
              (outinE.obs_io (prefix_proph ++ fn) Any.t.{g} prophUnit.{g}
                args prophUnitVal))) l (Sum.inr tr) Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_interact_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_interact Any.t.{g} prophUnit.{g}
        (prefix_proph ++ fn) args prophUnitVal (cargs PUnit.unit)
        (fun _ : prophUnit.{g} => Tau (Tau itr2))
        (Or.inl (IH (cargs PUnit.unit) (INF PUnit.unit)))

private theorem steps_silent_interact_sound2_open
    {r : Beh.L.{g} → ExTr.t.{g} → Prop}
    {O I : Type (g+1)}
    (fn : String) (arg : O) (rv : I) (evs : Tr.t.{g})
    (ktr1 ktr2 : I → Beh.L.{g})
    {itrs : Beh.L.{g} × Beh.L.{g}} {l : beh_adeq_cont.{g}}
    {st_after : beh_adeq_state_normal.{g} ⊕ Tr.t.{g}}
    (STEPS : steps_silent
      (Tr.interact (outinE.obs_io fn O I arg rv) evs)
      (ioTreeEx fn arg ktr1, ioTreeEx (prefix_io ++ fn) arg ktr2) itrs l)
    (TAIL : ∀ extr : ExTr.t.{g},
      ExCoU.cclos ExTr._t beh_adeq_rel ([], st_after) extr →
      upaco2 ExBeh._of_itreeF r (ktr2 rv) extr) :
    ∀ extr : ExTr.t.{g},
      ExCoU.cclos ExTr._t beh_adeq_rel (l, st_after) extr →
      paco2 ExBeh._of_itreeF r itrs.2 extr := by
  induction STEPS with
  | steps_silent_ret retv RET_OP RET_FINAL =>
      intro extr Hcl
      have hfst := congrArg Prod.fst RET_FINAL
      exact False.elim (ret_ne_ioTreeEx hfst.symm)
  | steps_silent_abort ABORT_OP =>
      intro extr Hcl
      rcases cclos_cont_inv (Sum.inl ExTr._op._abort) [] st_after Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_abort_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_abort (ioTreeEx (prefix_io ++ fn) arg ktr2)
  | steps_silent_hang O' I' fn' args' ktr1' ktr2' HANG_OP HANG_FINAL =>
      intro extr Hcl
      have hd := congrArg PFunctor.M.dest HANG_OP
      unfold Tr.interact Tr.hang Tr.mk at hd
      have hfst := congrArg Sigma.fst hd
      simp at hfst
  | steps_silent_interact O' I' fn' args' rv' ktr1' ktr2' trtl INTERACT_OP INTERACT_FINAL =>
      intro extr Hcl
      have htgt := congrArg Prod.snd INTERACT_FINAL
      have hret_tail : ktr2 rv = ktr2' rv' := by
        unfold ioTreeEx at htgt
        repeat rw [itreeS.bind_trigger] at htgt
        have ho := congrArg observe htgt
        unfold Vis at ho
        simp at ho
        rcases ho with ⟨hX, hev, hk⟩
        apply coreE.noConfusion (P := ktr2 rv = ktr2' rv') hX hev
        intro hO hI hfn hargs
        cases hO
        cases hI
        have hrv : rv = rv' := by
          have hd := congrArg PFunctor.M.dest INTERACT_OP
          unfold Tr.interact Tr.mk at hd
          have hfst := congrArg Sigma.fst hd
          simp at hfst
          apply Tr.Shape.noConfusion (P := rv = rv') hfst
          intro hobs
          apply outinE.noConfusion (P := rv = rv') hobs
          intro _ hO' hI' _ hrv'
          cases hO'
          cases hI'
          exact eq_of_heq hrv'
        have hkEq : (fun x : I => ktr2 x) = (fun x : I => ktr2' x) := eq_of_heq hk
        rw [hrv]
        exact congrFun hkEq rv'
      rw [htgt]
      rcases cclos_cont_inv
          (Sum.inl
            (ExTr._op._interact
              (outinE.obs_io (prefix_io ++ fn') O' I' args' rv'))) [] st_after Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_interact_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_interact O' I' (prefix_io ++ fn') args' rv'
        (cargs PUnit.unit) ktr2'
        (by
          have tail : upaco2 ExBeh._of_itreeF r (ktr2' rv') (cargs PUnit.unit) := by
            rw [← hret_tail]
            exact TAIL (cargs PUnit.unit) (INF PUnit.unit)
          exact tail)
  | steps_silent_choose X x l ktr1' ktr2' SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv (Sum.inl (ExTr._op._choose X x)) l st_after Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_choose_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_choose X x ktr2' (cargs PUnit.unit)
        (Or.inl (IH (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_tau l itr1 itr2 SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv (Sum.inl ExTr._op._tau) l st_after Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_tau_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_tau itr2 (cargs PUnit.unit)
        (Or.inl (IH (cargs PUnit.unit) (INF PUnit.unit)))
  | steps_silent_take_success P p l ktr1' ktr2' SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv
          (Sum.inl (ExTr._op._take (EventProp.{g} P))) l st_after Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_take_eq cargs]
      apply paco2_fold
      apply ExBeh._of_itreeF.sb_take (EventProp.{g} P) ktr2' (cargs PUnit.unit)
      intro p'
      have hp : p' = eventPropVal.{g} p := Subsingleton.elim p' (eventPropVal.{g} p)
      rw [hp]
      exact Or.inl (IH (cargs PUnit.unit) (INF PUnit.unit))
  | steps_silent_take_ub P contra ktr1' ktr2' UB_FINAL =>
      intro extr Hcl
      have hfst := congrArg Prod.fst UB_FINAL
      exact False.elim (ioTreeEx_ne_takeTreeEx hfst)
  | steps_silent_proph fn' args' l itr1 itr2 SELF IH =>
      intro extr Hcl
      rcases cclos_cont_inv
          (Sum.inl
            (ExTr._op._interact
              (outinE.obs_io (prefix_proph ++ fn') Any.t.{g} prophUnit.{g}
                args' prophUnitVal))) l st_after Hcl with
        ⟨op, xs, cargs, Hextr, TRN, INF⟩
      rw [Hextr]
      dsimp [transition] at TRN
      cases TRN
      rw [cfold_interact_eq cargs]
      apply paco2_fold
      exact ExBeh._of_itreeF.sb_interact Any.t.{g} prophUnit.{g}
        (prefix_proph ++ fn') args' prophUnitVal (cargs PUnit.unit)
        (fun _ : prophUnit.{g} => Tau (Tau itr2))
        (Or.inl (IH (cargs PUnit.unit) (INF PUnit.unit)))

private theorem beh_adeq_rel_sound2_spin :
    ∀ (itr itr_p : Beh.L.{g})
      (PF : comp_sim itr itr_p ∧ Beh.of_itree itr Tr.spin) (extr : ExTr.t.{g}),
      ExCoU.cclos ExTr._t beh_adeq_rel
        ([], Sum.inl (⟨(itr, itr_p, Tr.spin), PF⟩ :
          beh_adeq_state_normal.{g})) extr →
      ExBeh.of_itree itr_p extr := by
  let L : Beh.L.{g} → ExTr.t.{g} → Prop :=
    fun itr_p extr =>
      ∃ (itr : Beh.L.{g})
        (PF : comp_sim itr itr_p ∧ Beh.of_itree itr Tr.spin),
        ExCoU.cclos ExTr._t beh_adeq_rel
          ([], Sum.inl (⟨(itr, itr_p, Tr.spin), PF⟩ :
            beh_adeq_state_normal.{g})) extr
  have hacc : L <2= ExBeh.of_itree := by
    apply paco2_acc ExBeh._of_itreeF
    intro rr _hbot hcih itr_p extr HC
    rcases HC with ⟨itr, PF, HC⟩
    rcases cclos_inv HC with ⟨op, xs, cargs, Hextr, REL, INF⟩
    generalize hst :
      (([], Sum.inl (⟨(itr, itr_p, Tr.spin), PF⟩ :
        beh_adeq_state_normal.{g})) : beh_adeq_state.{g}) = st at REL
    generalize hext :
      (ExCoU._co.ccons op xs : ExCoU._co ExTr._t.{g} beh_adeq_state.{g}) = ext at REL
    cases REL with
    | beh_adeq_interact =>
        have htr := state_normal_trace_eq hst
        exact False.elim (tr_spin_ne_interact htr)
    | beh_adeq_hang =>
        have htr := state_normal_trace_eq hst
        exact False.elim (tr_spin_ne_hang htr)
    | beh_adeq_done =>
        have htr := state_normal_trace_eq hst
        exact False.elim (tr_spin_ne_done htr)
    | beh_adeq_abort =>
        have htr := state_normal_trace_eq hst
        exact False.elim (tr_spin_ne_abort htr)
    | beh_adeq_take_ub tr0 P FLS ktr_final1 ktr_final2 itr1 itr2 hd l PF_before STEP =>
        have htr := state_normal_trace_eq hst
        cases htr
        let st_after : beh_adeq_state_normal.{g} ⊕ Tr.t.{g} := Sum.inr Tr.spin
        have Hcl :
            ExCoU.cclos ExTr._t beh_adeq_rel (hd :: l, st_after)
              (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) :=
          beh_adeq_cont_add hd l st_after op xs cargs hext.symm INF
        have hitrp : itr_p = itr2 := by
          have hs := Sum.inl.inj (congrArg Prod.snd hst)
          exact congrArg (fun st : beh_adeq_state_normal.{g} => st.val.2.1) hs
        rw [hitrp]
        rw [Hextr]
        exact ExBeh.of_itree_lift
          (steps_silent_take_ub_sound2 ktr_final1 ktr_final2 STEP
            (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) Hcl)
    | beh_adeq_ind =>
        have hfst := congrArg Prod.fst hst
        simp at hfst
    | beh_adeq_proph_spin fn arg itr0 itr_p0 PF0 PF2 =>
        cases hst
        cases hext
        rw [Hextr, cfold_interact_eq cargs]
        apply paco2_fold
        exact ExBeh._of_itreeF.sb_interact Any.t.{g} prophUnit.{g}
          (prefix_proph ++ fn) arg prophUnitVal (cargs PUnit.unit)
          (fun _ : prophUnit.{g} => Tau (Tau itr_p0))
          (Or.inr (hcih (Tau (Tau itr_p0)) (cargs PUnit.unit)
            ⟨Tau (Tau itr0), PF2, INF PUnit.unit⟩))
    | beh_adeq_tau_spin itr0 itr_p0 PF0 PF2 =>
        cases hst
        cases hext
        rw [Hextr, cfold_tau_eq cargs]
        apply paco2_fold
        exact ExBeh._of_itreeF.sb_tau itr_p0 (cargs PUnit.unit)
          (Or.inr (hcih itr_p0 (cargs PUnit.unit)
            ⟨itr0, PF2, INF PUnit.unit⟩))
    | beh_adeq_choose_spin X x ktr ktr_p PF0 PF2 STEP =>
        cases hst
        cases hext
        rw [Hextr, cfold_choose_eq cargs]
        apply paco2_fold
        exact ExBeh._of_itreeF.sb_choose X x ktr_p (cargs PUnit.unit)
          (Or.inr (hcih (ktr_p x) (cargs PUnit.unit)
            ⟨ktr x, PF2, INF PUnit.unit⟩))
    | beh_adeq_take_spin P x ktr ktr_p PF0 PF2 =>
        cases hst
        cases hext
        rw [Hextr, cfold_take_eq cargs]
        apply paco2_fold
        apply ExBeh._of_itreeF.sb_take (EventProp.{g} P) ktr_p (cargs PUnit.unit)
        intro p'
        have hp : p' = eventPropVal.{g} x := Subsingleton.elim p' (eventPropVal.{g} x)
        rw [hp]
        exact Or.inr (hcih (ktr_p (eventPropVal.{g} x)) (cargs PUnit.unit)
          ⟨ktr (eventPropVal.{g} x), PF2, INF PUnit.unit⟩)
    | beh_adeq_ub_ret =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_ub_abort =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_ub_error =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_ub_spin =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_ub_hang =>
        have hs := congrArg Prod.snd hst
        simp at hs
    | beh_adeq_ub_io =>
        have hs := congrArg Prod.snd hst
        simp at hs
  intro itr itr_p PF extr HC
  exact hacc itr_p extr ⟨itr, PF, HC⟩

@[rocq_alias beh_adeq_rel_sound2]
theorem beh_adeq_rel_sound2 :
    ∀ (itr itr_p : Beh.L.{g}) (tr : Tr.t.{g})
      (PF : comp_sim itr itr_p ∧ Beh.of_itree itr tr) (extr : ExTr.t.{g}),
      ExCoU.cclos ExTr._t beh_adeq_rel
        ([], Sum.inl (⟨(itr, itr_p, tr), PF⟩ :
          beh_adeq_state_normal.{g})) extr →
      ExBeh.of_itree itr_p extr := by
  let L : Beh.L.{g} → ExTr.t.{g} → Prop :=
    fun itr_p extr =>
      ∃ (itr : Beh.L.{g}) (tr : Tr.t.{g})
        (PF : comp_sim itr itr_p ∧ Beh.of_itree itr tr),
        ExCoU.cclos ExTr._t beh_adeq_rel
          ([], Sum.inl (⟨(itr, itr_p, tr), PF⟩ :
            beh_adeq_state_normal.{g})) extr
  have hacc : L <2= ExBeh.of_itree := by
    apply paco2_acc ExBeh._of_itreeF
    intro rr _hbot hcih itr_p extr HC
    rcases HC with ⟨itr, tr, PF, HC⟩
    by_cases Hspin : tr = Tr.spin
    · subst tr
      exact ExBeh.of_itree_lift
        (beh_adeq_rel_sound2_spin itr itr_p PF extr HC)
    · rcases cclos_inv HC with ⟨op, xs, cargs, Hextr, REL, INF⟩
      generalize hst :
        (([], Sum.inl (⟨(itr, itr_p, tr), PF⟩ :
          beh_adeq_state_normal.{g})) : beh_adeq_state.{g}) = st at REL
      generalize hext :
        (ExCoU._co.ccons op xs : ExCoU._co ExTr._t.{g} beh_adeq_state.{g}) = ext at REL
      cases REL with
      | beh_adeq_interact O I fn arg rv ktr1 ktr2 itr1 itr2 hd l evs PF_before PF_after STEP =>
          have htr := state_normal_trace_eq hst
          cases htr
          have hitrp : itr_p = itr2 := by
            have hs := Sum.inl.inj (congrArg Prod.snd hst)
            exact congrArg (fun st : beh_adeq_state_normal.{g} => st.val.2.1) hs
          rw [hitrp]
          let st_after : beh_adeq_state_normal.{g} ⊕ Tr.t.{g} :=
            Sum.inl (⟨(ktr1 rv, ktr2 rv, evs), PF_after⟩ :
              beh_adeq_state_normal.{g})
          have Hcl :
              ExCoU.cclos ExTr._t beh_adeq_rel (hd :: l, st_after)
                (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) :=
            beh_adeq_cont_add hd l st_after op xs cargs hext.symm INF
          rw [Hextr]
          exact steps_silent_interact_sound2_open
            (r := rr) fn arg rv evs ktr1 ktr2 STEP
            (fun extr HCtail =>
              Or.inr (hcih (ktr2 rv) extr
                ⟨ktr1 rv, evs, PF_after, HCtail⟩))
            (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) Hcl
      | beh_adeq_hang O I fn arg ktr1 ktr2 itr1 itr2 hd l PF_before STEP =>
          have htr := state_normal_trace_eq hst
          cases htr
          have hitrp : itr_p = itr2 := by
            have hs := Sum.inl.inj (congrArg Prod.snd hst)
            exact congrArg (fun st : beh_adeq_state_normal.{g} => st.val.2.1) hs
          rw [hitrp]
          let st_after : beh_adeq_state_normal.{g} ⊕ Tr.t.{g} :=
            Sum.inl dummy_cont
          have Hcl :
              ExCoU.cclos ExTr._t beh_adeq_rel (hd :: l, st_after)
                (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) :=
            beh_adeq_cont_add hd l st_after op xs cargs hext.symm INF
          rw [Hextr]
          exact ExBeh.of_itree_lift
            (steps_silent_hang_sound2 fn arg ktr1 ktr2 STEP st_after
              (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) Hcl)
      | beh_adeq_done retv itr1 itr2 hd l PF_before STEP =>
          have htr := state_normal_trace_eq hst
          cases htr
          have hitrp : itr_p = itr2 := by
            have hs := Sum.inl.inj (congrArg Prod.snd hst)
            exact congrArg (fun st : beh_adeq_state_normal.{g} => st.val.2.1) hs
          rw [hitrp]
          let st_after : beh_adeq_state_normal.{g} ⊕ Tr.t.{g} :=
            Sum.inl dummy_cont
          have Hcl :
              ExCoU.cclos ExTr._t beh_adeq_rel (hd :: l, st_after)
                (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) :=
            beh_adeq_cont_add hd l st_after op xs cargs hext.symm INF
          rw [Hextr]
          exact ExBeh.of_itree_lift
            (steps_silent_done_sound2 retv STEP st_after
              (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) Hcl)
      | beh_adeq_abort itr1 itr2 PF_before =>
          have htr := state_normal_trace_eq hst
          cases htr
          have hitrp : itr_p = itr2 := by
            have hs := Sum.inl.inj (congrArg Prod.snd hst)
            exact congrArg (fun st : beh_adeq_state_normal.{g} => st.val.2.1) hs
          rw [hitrp]
          cases hext
          rw [Hextr, cfold_abort_eq cargs]
          apply paco2_fold
          exact ExBeh._of_itreeF.sb_abort itr2
      | beh_adeq_take_ub tr0 P FLS ktr_final1 ktr_final2 itr1 itr2 hd l PF_before STEP =>
          have htr := state_normal_trace_eq hst
          cases htr
          have hitrp : itr_p = itr2 := by
            have hs := Sum.inl.inj (congrArg Prod.snd hst)
            exact congrArg (fun st : beh_adeq_state_normal.{g} => st.val.2.1) hs
          rw [hitrp]
          let st_after : beh_adeq_state_normal.{g} ⊕ Tr.t.{g} := Sum.inr tr
          have Hcl :
              ExCoU.cclos ExTr._t beh_adeq_rel (hd :: l, st_after)
                (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) :=
            beh_adeq_cont_add hd l st_after op xs cargs hext.symm INF
          rw [Hextr]
          exact ExBeh.of_itree_lift
            (steps_silent_take_ub_sound2 ktr_final1 ktr_final2 STEP
              (ExCoU.cfold ExTr._t (ExCoU._co.ccons op cargs)) Hcl)
      | beh_adeq_ind =>
          have hfst := congrArg Prod.fst hst
          simp at hfst
      | beh_adeq_proph_spin =>
          have htr := state_normal_trace_eq hst
          exact False.elim (Hspin htr)
      | beh_adeq_tau_spin =>
          have htr := state_normal_trace_eq hst
          exact False.elim (Hspin htr)
      | beh_adeq_choose_spin =>
          have htr := state_normal_trace_eq hst
          exact False.elim (Hspin htr)
      | beh_adeq_take_spin =>
          have htr := state_normal_trace_eq hst
          exact False.elim (Hspin htr)
      | beh_adeq_ub_ret =>
          have hs := congrArg Prod.snd hst
          simp at hs
      | beh_adeq_ub_abort =>
          have hs := congrArg Prod.snd hst
          simp at hs
      | beh_adeq_ub_error =>
          have hs := congrArg Prod.snd hst
          simp at hs
      | beh_adeq_ub_spin =>
          have hs := congrArg Prod.snd hst
          simp at hs
      | beh_adeq_ub_hang =>
          have hs := congrArg Prod.snd hst
          simp at hs
      | beh_adeq_ub_io =>
          have hs := congrArg Prod.snd hst
          simp at hs
  intro itr itr_p tr PF extr HC
  exact hacc itr_p extr ⟨itr, tr, PF, HC⟩

@[rocq_alias comp_sim_tgt_extr_exists]
theorem comp_sim_tgt_extr_exists
    (itr itr_p : Beh.L.{g}) (tr : Tr.t.{g})
    (BEH : Beh.of_itree itr tr)
    (COMP_SIM : comp_sim itr itr_p) :
    ∃ extr : ExTr.t.{g},
      tr_extr_relation tr extr ∧ ExBeh.of_itree itr_p extr := by
  let PF : comp_sim itr itr_p ∧ Beh.of_itree itr tr := ⟨COMP_SIM, BEH⟩
  let st : beh_adeq_state.{g} :=
    ([], Sum.inl (⟨(itr, itr_p, tr), PF⟩ : beh_adeq_state_normal.{g}))
  rcases ExCoU.clos_coind ExTr._t beh_adeq_step st with ⟨extr, HC⟩
  exact ⟨extr,
    beh_adeq_rel_sound1 itr itr_p tr PF extr HC,
    beh_adeq_rel_sound2 itr itr_p tr PF extr HC⟩

end TREXTRREL

end

end CRIS
