/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.GSim.GSim
public import CRIS.Modules.Mod
public import CRIS.Modules.SModTr
public import Paco.gpacotac
public meta import Iris.Std.RocqPorting

@[expose] public section

/-!
# Global-simulation auxiliary lemmas

Lean port of `theories/simulations/gsim/GSimAux.v`.

The Coq file works with the notation `⇓cris` for `ModTr.handle_crisE`
interpretation and then repeatedly normalizes a selected thread through
`LModTr.interp_stateE (iterV (handle_callE ...))`.  The monomorphic Lean
version keeps thin local aliases for those Coq shapes, but all event payloads
and continuations are direct.
-/

set_option linter.style.nameCheck false
set_option linter.unusedVariables false

namespace CRIS

open itreeS
open Paco
open Iris Iris.Discrete Iris.Discrete.CMRA BI Iris.Std
open scoped itreeS.ITreeNotations

noncomputable section

@[rocq_alias GSimAux.crisTrans]
abbrev crisTrans.{g} {«Σ» : GRA.{g+1}}
    (itr : Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (lmodE.{g} (GRAUR «Σ»)) Any.t.{g} :=
  ModTr.trans Any.t.{g} itr

scoped notation "⇓cris" => crisTrans
scoped notation "⇓sb(" m ")" => SB.sandbox m
scoped notation "⇓smod(" sp ")" => SModTr.trans sp

/-- Local-module thread return type corresponding to Coq `Any.t`. -/
abbrev lmodThreadRet.{g} : Type (g+1) :=
  Any.t.{g}

/-- Local-module thread tree. -/
abbrev lmodThread.{g} («Σ» : GRA.{g+1}) : Type (g+2) :=
  Citree.{g} (lmodE.{g} (GRAUR «Σ»)) lmodThreadRet.{g}

/-- Local-module program environment. -/
abbrev lmodProg.{g} («Σ» : GRA.{g+1}) : Type (g+2) :=
  String → Option (Any.t.{g} → lmodThread.{g} «Σ»)

/-- Scheduler state for local-module threads. -/
abbrev thsState.{g} («Σ» : GRA.{g+1}) : Type (g+2) :=
  Nat × List (lmodThread.{g} «Σ»)

/-- Thread return type corresponding to Coq `(lstateT * Any.t)%type`. -/
@[rocq_alias GSimAux.threadRet]
abbrev threadRet.{g} («Σ» : GRA.{g+1}) : Type (g+1) :=
  lstateT.{g} (GRAUR «Σ») × Any.t.{g}

def handleCallE.{g} {«Σ» : GRA.{g+1}} (prog : lmodProg.{g} «Σ») :
    thsState.{g} «Σ» →
      itreeV (lstateE.{g} (GRAUR «Σ») +' coreE.{g})
        (thsState.{g} «Σ» ⊕ lmodThreadRet.{g}) :=
  LModTr.handle_callE prog

@[rocq_alias GSimAux.interpThread]
abbrev interpThread.{g} {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»)) : Citree.{g} coreE.{g} (threadRet.{g} «Σ») :=
  LModTr.interp_stateE (E := coreE.{g}) lmodThreadRet.{g}
    (iterV (handleCallE prog) (tid, tp)) st

@[rocq_alias GSimAux.crisCore]
abbrev crisCore.{g} {«Σ» : GRA.{g+1}} {X : Type (g+1)}
    (ev : coreE.{g} X)
    (k : X → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  ITree.bind (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X ev) k

@[rocq_alias GSimAux.threadCore]
abbrev threadCore.{g} {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»)) {X : Type (g+1)} (ev : coreE.{g} X)
    (k : X → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} coreE.{g} (threadRet.{g} «Σ») :=
  ITree.bind (trigger (E := coreE.{g}) (F := coreE.{g}) X ev)
    (fun x => Tau (interpThread prog tid (tp.set tid (⇓cris (k x))) st))

@[rocq_alias GSimAux.crisChoose]
abbrev crisChoose.{g} {«Σ» : GRA.{g+1}} (X : Type (g+1))
    (k : X → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  crisCore (coreE.Choose X) k

@[rocq_alias GSimAux.crisTake]
abbrev crisTake.{g} {«Σ» : GRA.{g+1}} (X : Type (g+1))
    (k : X → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  crisCore (coreE.Take X) k

@[rocq_alias GSimAux.crisIO]
abbrev crisIO.{g} {«Σ» : GRA.{g+1}} {O I : Type (g+1)}
    (fn : String) (args : O)
    (k : I → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  crisCore (coreE.IO (O := O) (I := I) fn args) k

@[rocq_alias GSimAux.crisCallCore]
abbrev crisCallCore.{g} {«Σ» : GRA.{g+1}} {X : Type (g+1)}
    (ev : callE.{g} X)
    (k : X → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  ITree.bind (trigger (E := callE.{g}) (F := crisE.{g} «Σ») X ev) k

@[rocq_alias GSimAux.crisCall]
abbrev crisCall.{g} {«Σ» : GRA.{g+1}} (fn : String) (args : Any.t.{g})
    (k : Any.t.{g} → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  crisCallCore (callE.Call fn args) k

@[rocq_alias GSimAux.crisSpawn]
abbrev crisSpawn.{g} {«Σ» : GRA.{g+1}} (fn : String) (args : Any.t.{g})
    (k : Nat → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  crisCallCore (callE.Spawn fn args)
    (fun tid : EventNat.{g} => k tid.down)

@[rocq_alias GSimAux.crisYield]
abbrev crisYield.{g} {«Σ» : GRA.{g+1}} (tid' : Nat)
    (k : Unit → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  crisCallCore (callE.Yield tid')
    (fun _ : EventUnit.{g} => k ())

@[rocq_alias GSimAux.crisGetTid]
abbrev crisGetTid.{g} {«Σ» : GRA.{g+1}}
    (k : Nat → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  crisCallCore callE.GetTid
    (fun tid : EventNat.{g} => k tid.down)

abbrev stateGetDefault.{g} (st : GMap key (Option (Any.t.{g}))) (k : key) :
    Any.t.{g} :=
  match PartialMap.get? st k with
  | some (some v) => v
  | _ => Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())

@[rocq_alias GSimAux.crisSGet]
abbrev crisSGet.{g} {«Σ» : GRA.{g+1}} (key : key)
    (k : Any.t.{g} → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  ITree.bind
    (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») Any.t.{g} (pgE.SGet key))
    k

@[rocq_alias GSimAux.crisSPut]
abbrev crisSPut.{g} {«Σ» : GRA.{g+1}} (key : key) (val : Any.t.{g})
    (k : Unit → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  ITree.bind
    (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
      EventUnit.{g} (pgE.SPut key val))
    (fun _ : EventUnit.{g} => k ())

@[rocq_alias GSimAux.crisAssume]
abbrev crisAssume.{g} {«Σ» : GRA.{g+1}} (P : iProp «Σ»)
    (k : Unit → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  ITree.bind
    (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
      EventUnit.{g} (agE.Assume P))
    (fun _ : EventUnit.{g} => k ())

@[rocq_alias GSimAux.crisAssumeRes]
abbrev crisAssumeRes.{g} {«Σ» : GRA.{g+1}} (res : GRAUR «Σ»)
    (k : Unit → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  ITree.bind
    (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
      EventUnit.{g} (agE.AssumeRes res))
    (fun _ : EventUnit.{g} => k ())

@[rocq_alias GSimAux.crisGuarantee]
abbrev crisGuarantee.{g} {«Σ» : GRA.{g+1}} (P : iProp «Σ»)
    (k : Unit → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  ITree.bind
    (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
      EventUnit.{g} (agE.Guarantee P))
    (fun _ : EventUnit.{g} => k ())

abbrev callThread.{g} {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (fn : String) (args : Any.t.{g})
    (k : Any.t.{g} → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    lmodThread.{g} «Σ» :=
  bd <- unwrapU (E := lmodE.{g} (GRAUR «Σ»)) (prog fn) ;;
  x <- bd args ;;
  Tau (⇓cris (k x))

abbrev callThreadCont.{g} {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»)) (fn : String) (args : Any.t.{g})
    (k : Any.t.{g} → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} coreE.{g} (threadRet.{g} «Σ») :=
  LModTr.interp_stateE (E := coreE.{g}) lmodThreadRet.{g}
    (bd <- unwrapU (E := lstateE.{g} (GRAUR «Σ») +' coreE.{g}) (prog fn) ;;
    iterV (handleCallE prog)
      (tid, tp.set tid
        (x <- bd args ;;
        Tau (⇓cris (k x)))))
    st

abbrev spawnThreadCont.{g} {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»)) (fn : String) (args : Any.t.{g})
    (k : Nat → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    Citree.{g} coreE.{g} (threadRet.{g} «Σ») :=
  LModTr.interp_stateE (E := coreE.{g}) lmodThreadRet.{g}
    (bd <- unwrapU (E := lstateE.{g} (GRAUR «Σ») +' coreE.{g}) (prog fn) ;;
    iterV (handleCallE prog)
      (tid, (tp.set tid (⇓cris (k tp.length))) ++ [bd args]))
    st

@[rocq_alias GSimAux.crisTrans_tau]
theorem crisTrans_tau {«Σ» : GRA.{g+1}}
    (k : Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    ⇓cris (Tau k) = Tau (⇓cris k) := by
  unfold crisTrans
  rw [Red.tau]

@[rocq_alias GSimAux.crisTrans_core]
theorem crisTrans_core {«Σ» : GRA.{g+1}} {X : Type (g+1)} (ev : coreE.{g} X)
    (k : X → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    ⇓cris (crisCore ev k) =
      (x <- trigger (E := coreE.{g}) (F := lmodE.{g} (GRAUR «Σ»)) X ev ;;
      ⇓cris (k x)) := by
  unfold crisTrans crisCore
  rw [Red.bind]
  rw [Red.core]

@[rocq_alias GSimAux.crisTrans_call]
theorem crisTrans_call {«Σ» : GRA.{g+1}} {X : Type (g+1)} (ev : callE.{g} X)
    (k : X → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    ⇓cris (crisCallCore ev k) =
      (x <- trigger (E := callE.{g}) (F := lmodE.{g} (GRAUR «Σ»)) X ev ;;
      ⇓cris (k x)) := by
  unfold crisTrans crisCallCore
  rw [Red.bind]
  rw [Red.call]

@[rocq_alias GSimAux.crisTrans_pg]
theorem crisTrans_pg {«Σ» : GRA.{g+1}} {X : Type (g+1)} (ev : pgE.{g} X)
    (k : X → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    ⇓cris (x <- trigger (E := pgE.{g}) (F := crisE.{g} «Σ») X ev ;;
      k x) =
      (x <- itreeV_itree (ModTr.handle_pgE X ev) ;;
      ⇓cris (k x)) := by
  unfold crisTrans
  rw [Red.bind]
  rw [Red.pg]

@[rocq_alias GSimAux.crisTrans_ag]
theorem crisTrans_ag {«Σ» : GRA.{g+1}} {X : Type (g+1)} (ev : agE.{g} «Σ» X)
    (k : X → Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    ⇓cris (x <- trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev ;;
      k x) =
      (x <- itreeV_itree (ModTr.handle_agE («Σ» := «Σ») X ev) ;;
      ⇓cris (k x)) := by
  unfold crisTrans
  rw [Red.bind]
  cases ev with
  | Assume P =>
      simp [ModTr.handle_agE, Red.Assume]
  | AssumeRes r =>
      simp [ModTr.handle_agE, Red.AssumeRes]
  | Guarantee P =>
      simp [ModTr.handle_agE, Red.Guarantee]

@[rocq_alias GSimAux.interpThread_tau]
theorem interpThread_tau {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»))
    (k : Citree.{g} (crisE.{g} «Σ») (Any.t.{g}))
    (Hi : tp[tid]? = some (⇓cris (Tau k))) :
    interpThread prog tid tp st =
      Tau (interpThread prog tid (tp.set tid (⇓cris k)) st) := by
  rw [crisTrans_tau] at Hi
  unfold interpThread
  rw [unfold_iterV]
  simp [handleCallE, LModTr.handle_callE, Hi, Tau, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  unfold LModTr.interp_stateE
  rw [itreeS.interp_state_tau]
  rfl

@[rocq_alias GSimAux.interpThread_core]
theorem interpThread_core {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»)) {X : Type (g+1)} (ev : coreE.{g} X)
    (k : X → Citree.{g} (crisE.{g} «Σ») (Any.t.{g}))
    (Hi : tp[tid]? = some (⇓cris (crisCore ev k))) :
    interpThread prog tid tp st = threadCore prog tid tp st ev k := by
  rw [crisTrans_core] at Hi
  unfold trigger ITree.trigger at Hi
  rw [itreeS.bind_vis] at Hi
  simp [itreeS.bind_ret_l] at Hi
  change tp[tid]? =
    some (Vis (sum1.inr1 (sum1.inr1 ev)) (fun x => ⇓cris (k x))) at Hi
  unfold interpThread threadCore
  rw [unfold_iterV]
  simp [handleCallE, LModTr.handle_callE, Hi, Tau, Vis, go, observe]
  unfold itreeV_itree
  simp
  rw [itreeS.bind_trigger]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_vis, itreeS.case_sum1, LModTr.pure_state,
    itreeS.bind_vis, itreeS.bind_ret_l, itreeS.bind_bind]
  conv_lhs =>
    rw [itreeS.bind_trigger]
  unfold trigger ITree.trigger
  conv_rhs =>
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]
  change
    Vis ev (fun x => Tau (interpThread prog tid (tp.set tid (⇓cris (k x))) st)) =
    Vis ev (fun x => Tau (interpThread prog tid (tp.set tid (⇓cris (k x))) st))
  rfl

private theorem interpThread_lmod_core {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»)) {X : Type (g+1)} (ev : coreE.{g} X)
    (ktr : X → lmodThread.{g} «Σ»)
    (Hi : tp[tid]? = some
      (ITree.bind
        (trigger (E := coreE.{g}) (F := lmodE.{g} (GRAUR «Σ»)) X ev) ktr)) :
    interpThread prog tid tp st =
      ITree.bind
        (trigger (E := coreE.{g}) (F := coreE.{g}) X ev)
        (fun x : X =>
          Tau (interpThread prog tid (tp.set tid (ktr x)) st)) := by
  unfold trigger ITree.trigger at Hi
  rw [itreeS.bind_vis] at Hi
  simp [itreeS.bind_ret_l] at Hi
  change tp[tid]? = some (Vis (sum1.inr1 (sum1.inr1 ev))
    (fun x : X => ktr x)) at Hi
  unfold interpThread
  rw [unfold_iterV]
  simp [handleCallE, LModTr.handle_callE, Hi, Tau, Vis, go, observe]
  unfold itreeV_itree
  simp
  rw [itreeS.bind_trigger]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_vis, itreeS.case_sum1, LModTr.pure_state,
    itreeS.bind_vis, itreeS.bind_ret_l, itreeS.bind_bind]
  conv_lhs =>
    rw [itreeS.bind_trigger]
  unfold trigger ITree.trigger
  conv_rhs =>
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]
  rfl

private theorem interpThread_lstate_sget {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»))
    (ktr : lstateT.{g} (GRAUR «Σ») →
      lmodThread.{g} «Σ»)
    (Hi : tp[tid]? = some
      (ITree.bind
        (trigger (E := lstateE.{g} (GRAUR «Σ»))
          (F := lmodE.{g} (GRAUR «Σ»))
          (lstateT.{g} (GRAUR «Σ»)) sGet) ktr)) :
    interpThread prog tid tp st =
      Tau (interpThread prog tid
        (tp.set tid (ktr st)) st) := by
  unfold trigger ITree.trigger at Hi
  rw [itreeS.bind_vis] at Hi
  simp [itreeS.bind_ret_l] at Hi
  change tp[tid]? = some (Vis (sum1.inr1 (sum1.inl1 sGet))
    (fun x : lstateT.{g} (GRAUR «Σ») => ktr x)) at Hi
  unfold interpThread
  rw [unfold_iterV]
  simp [handleCallE, LModTr.handle_callE, Hi, Tau, Vis, go, observe]
  unfold itreeV_itree
  simp
  rw [itreeS.bind_trigger]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_vis, itreeS.case_sum1, LModTr.handle_stateE,
    itreeS.bind_vis, itreeS.bind_ret_l, sGet]
  rfl

private theorem interpThread_lstate_sput {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st st' : lstateT.{g} (GRAUR «Σ»))
    (ktr : EventUnit.{g} →
      lmodThread.{g} «Σ»)
    (Hi : tp[tid]? = some
      (ITree.bind
        (trigger (E := lstateE.{g} (GRAUR «Σ»))
          (F := lmodE.{g} (GRAUR «Σ»))
          (EventUnit.{g}) (sPut st')) ktr)) :
    interpThread prog tid tp st =
      Tau (interpThread prog tid
        (tp.set tid (ktr PUnit.unit)) st') := by
  unfold trigger ITree.trigger at Hi
  rw [itreeS.bind_vis] at Hi
  simp [itreeS.bind_ret_l] at Hi
  change tp[tid]? = some (Vis (sum1.inr1 (sum1.inl1 (sPut st')))
    (fun x : EventUnit.{g} => ktr x)) at Hi
  unfold interpThread
  rw [unfold_iterV]
  simp [handleCallE, LModTr.handle_callE, Hi, Tau, Vis, go, observe]
  unfold itreeV_itree
  simp
  rw [itreeS.bind_trigger]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_vis, itreeS.case_sum1, LModTr.handle_stateE,
    itreeS.bind_vis, itreeS.bind_ret_l, sPut]
  rfl

@[simp] private theorem list_set_set_same {α : Type u} (l : List α) (i : Nat) (a b : α) :
    (l.set i a).set i b = l.set i b := by
  apply List.ext_getElem?
  intro j
  simp [List.getElem?_set]

private abbrev assumeCond {«Σ» : GRA.{g+1}} (P : iProp «Σ»)
    (old new : GRAUR «Σ») : Prop :=
  ✓ new ∧ ((Own new : iProp «Σ») ⊢ iprop(|==> (P ∗ Own old)))

private abbrev guaranteeCond {«Σ» : GRA.{g+1}} (P : iProp «Σ»)
    (old new : GRAUR «Σ») : Prop :=
  ✓ new ∧ ((Own old : iProp «Σ») ⊢ iprop(|==> (P ∗ Own new)))

private abbrev assumeAfterTake.{g} {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : GMap key (Option (Any.t.{g}))) (rs : GRAUR «Σ»)
    (P : iProp «Σ»)
    (k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g}))
    (rs2 : EventResource.{g} «Σ») :
    Citree.{g} coreE.{g} (threadRet.{g} «Σ») :=
  let rs2v : GRAUR «Σ» := rs2
  Tau (ITree.bind
    (trigger (E := coreE.{g}) (F := coreE.{g})
      (EventProp.{g} (assumeCond P rs rs2v))
      (coreE.Take (EventProp.{g} (assumeCond P rs rs2v))))
    (fun _ : EventProp.{g} (assumeCond P rs rs2v) =>
      Tau (Tau (Tau (interpThread prog tid (tp.set tid (⇓cris (k ()))) (st, rs2v))))))

private abbrev assumeResAfterCheck.{g} {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : GMap key (Option (Any.t.{g}))) (rs rs2 : GRAUR «Σ»)
    (k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g}))
    (_h : EventProp.{g} (✓ (rs2 • rs))) :
    Citree.{g} coreE.{g} (threadRet.{g} «Σ») :=
  Tau (Tau (Tau (interpThread prog tid (tp.set tid (⇓cris (k ()))) (st, rs2 • rs))))

private abbrev guaranteeAfterChoose.{g} {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : GMap key (Option (Any.t.{g}))) (rs : GRAUR «Σ»)
    (P : iProp «Σ»)
    (k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g}))
    (rs2 : EventResource.{g} «Σ») :
    Citree.{g} coreE.{g} (threadRet.{g} «Σ») :=
  let rs2v : GRAUR «Σ» := rs2
  Tau (ITree.bind
    (trigger (E := coreE.{g}) (F := coreE.{g})
      (EventProp.{g} (guaranteeCond P rs rs2v))
      (coreE.Choose (EventProp.{g} (guaranteeCond P rs rs2v))))
    (fun _ : EventProp.{g} (guaranteeCond P rs rs2v) =>
      Tau (Tau (Tau (interpThread prog tid (tp.set tid (⇓cris (k ()))) (st, rs2v))))))

private theorem interpThread_assume {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : GMap key (Option (Any.t.{g}))) (rs : GRAUR «Σ») (P : iProp «Σ»)
    (k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g}))
    (Hi : tp[tid]? = some (⇓cris (crisAssume P k))) :
    interpThread prog tid tp (st, rs) =
      Tau (ITree.bind
        (trigger (E := coreE.{g}) (F := coreE.{g})
          (EventResource.{g} «Σ»)
          (coreE.Take (EventResource.{g} «Σ»)))
        (assumeAfterTake prog tid tp st rs P k)) := by
  have htid_lt : tid < tp.length := (List.getElem?_eq_some_iff.mp Hi).1
  unfold crisAssume at Hi
  rw [crisTrans_ag (ev := agE.Assume P)
    (k := fun _ : EventUnit.{g} => k ())] at Hi
  simp [ModTr.handle_agE, ModTr.handle_Assume, ModTr.get_res, itreeV_itree,
    trigger, ITree.trigger, itreeS.bind_vis, itreeS.bind_ret_l, itreeS.bind_bind] at Hi
  rw [interpThread_lstate_sget
    (ktr := fun x : lstateT.{g} (GRAUR «Σ») =>
      ITree.bind
        (trigger (E := coreE.{g}) (F := lmodE.{g} (GRAUR «Σ»))
          (EventResource.{g} «Σ»)
          (coreE.Take (EventResource.{g} «Σ»)))
        (fun rs2 : EventResource.{g} «Σ» =>
          ITree.bind
            (assume (E := lmodE.{g} (GRAUR «Σ»))
              (assumeCond P x.2 rs2))
            (fun _ : Unit =>
              ITree.bind
                (ModTr.put_res rs2)
                (fun _ : EventUnit.{g} => ⇓cris (k ())))))
    (Hi := by
      rw [Hi]
      unfold trigger ITree.trigger
      simp [itreeS.bind_vis, itreeS.bind_ret_l])]
  rw [interpThread_lmod_core
    (ev := coreE.Take (EventResource.{g} «Σ»))
    (ktr := fun rs2 : EventResource.{g} «Σ» =>
      ITree.bind
        (assume (E := lmodE.{g} (GRAUR «Σ»)) (assumeCond P rs rs2))
        (fun _ : Unit =>
          ITree.bind
            (ModTr.put_res rs2)
            (fun _ : EventUnit.{g} => ⇓cris (k ())))
    )
    (Hi := by
      simp [htid_lt])]
  apply congrArg Tau
  apply congrArg
  funext rs2
  unfold assumeAfterTake
  rw [interpThread_lmod_core
    (ev := coreE.Take (EventProp.{g} (assumeCond P rs rs2)))
    (ktr := fun _ : EventProp.{g} (assumeCond P rs rs2) =>
      ITree.bind
        (ModTr.put_res rs2)
        (fun _ : EventUnit.{g} => ⇓cris (k ())))
    (Hi := by
      simp [htid_lt]
      unfold assume
      rw [itreeS.bind_bind]
      simp [trigger, ITree.trigger, itreeS.bind_vis, itreeS.bind_ret_l])]
  apply congrArg Tau
  rw [interpThread_lstate_sget
    (ktr := fun x : lstateT.{g} (GRAUR «Σ») =>
      ITree.bind
        (trigger (E := lstateE.{g} (GRAUR «Σ»))
          (F := lmodE.{g} (GRAUR «Σ»))
          (EventUnit.{g}) (sPut (x.1, rs2)))
        (fun _ : EventUnit.{g} => ⇓cris (k ())))
    (Hi := by
      simp [htid_lt]
      unfold ModTr.put_res
      rw [itreeS.bind_bind])]
  rw [interpThread_lstate_sput
    (st' := (st, rs2))
    (ktr := fun _ : EventUnit.{g} => ⇓cris (k ()))
    (Hi := by
      simp [htid_lt])]
  simp

private theorem interpThread_assumeRes {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : GMap key (Option (Any.t.{g}))) (rs radd : GRAUR «Σ»)
    (k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g}))
    (Hi : tp[tid]? = some (⇓cris (crisAssumeRes radd k))) :
    interpThread prog tid tp (st, rs) =
      Tau (ITree.bind
        (trigger (E := coreE.{g}) (F := coreE.{g})
          (EventProp.{g} (✓ (radd • rs)))
          (coreE.Take (EventProp.{g} (✓ (radd • rs))))
        )
        (assumeResAfterCheck prog tid tp st rs radd k)) := by
  have htid_lt : tid < tp.length := (List.getElem?_eq_some_iff.mp Hi).1
  unfold crisAssumeRes at Hi
  rw [crisTrans_ag (ev := agE.AssumeRes radd)
    (k := fun _ : EventUnit.{g} => k ())] at Hi
  simp [ModTr.handle_agE, ModTr.handle_AssumeRes, ModTr.get_res, itreeV_itree,
    ITree.trigger, itreeS.bind_vis, itreeS.bind_ret_l, itreeS.bind_bind] at Hi
  rw [interpThread_lstate_sget
    (ktr := fun x : lstateT.{g} (GRAUR «Σ») =>
      ITree.bind
        (assume (E := lmodE.{g} (GRAUR «Σ»)) (✓ (radd • x.2)))
        fun _ : Unit =>
          ITree.bind
            (ModTr.put_res (radd • x.2))
            fun _ : EventUnit.{g} =>
              ⇓cris (k ()))
    (Hi := by
      rw [Hi]
      unfold trigger ITree.trigger
      simp [itreeS.bind_vis, itreeS.bind_ret_l])]
  rw [interpThread_lmod_core
    (ev := coreE.Take (EventProp.{g} (✓ (radd • rs))))
    (ktr := fun _ : EventProp.{g} (✓ (radd • rs)) =>
      ITree.bind
        (ModTr.put_res (radd • rs))
        (fun _ : EventUnit.{g} => ⇓cris (k ())))
    (Hi := by
      simp [htid_lt]
      unfold assume
      rw [itreeS.bind_bind]
      simp [trigger, ITree.trigger, itreeS.bind_vis, itreeS.bind_ret_l])]
  apply congrArg Tau
  apply congrArg
  funext h
  unfold assumeResAfterCheck
  rw [interpThread_lstate_sget
    (ktr := fun x : lstateT.{g} (GRAUR «Σ») =>
      ITree.bind
        (trigger (E := lstateE.{g} (GRAUR «Σ»))
          (F := lmodE.{g} (GRAUR «Σ»))
          (EventUnit.{g}) (sPut (x.1, radd • rs)))
        (fun _ : EventUnit.{g} => ⇓cris (k ())))
    (Hi := by
      simp [htid_lt]
      unfold ModTr.put_res
      rw [itreeS.bind_bind])]
  rw [interpThread_lstate_sput
    (st' := (st, radd • rs))
    (ktr := fun _ : EventUnit.{g} => ⇓cris (k ()))
    (Hi := by
      simp [htid_lt])]
  simp

private theorem interpThread_guarantee {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : GMap key (Option (Any.t.{g}))) (rs : GRAUR «Σ») (P : iProp «Σ»)
    (k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g}))
    (Hi : tp[tid]? = some (⇓cris (crisGuarantee P k))) :
    interpThread prog tid tp (st, rs) =
      Tau (ITree.bind
        (trigger (E := coreE.{g}) (F := coreE.{g})
          (EventResource.{g} «Σ»)
          (coreE.Choose (EventResource.{g} «Σ»)))
        (guaranteeAfterChoose prog tid tp st rs P k)) := by
  have htid_lt : tid < tp.length := (List.getElem?_eq_some_iff.mp Hi).1
  unfold crisGuarantee at Hi
  rw [crisTrans_ag (ev := agE.Guarantee P)
    (k := fun _ : EventUnit.{g} => k ())] at Hi
  simp [ModTr.handle_agE, ModTr.handle_Guarantee, ModTr.get_res, itreeV_itree,
    trigger, ITree.trigger, itreeS.bind_vis, itreeS.bind_ret_l, itreeS.bind_bind] at Hi
  rw [interpThread_lstate_sget
    (ktr := fun x : lstateT.{g} (GRAUR «Σ») =>
      ITree.bind
        (trigger (E := coreE.{g}) (F := lmodE.{g} (GRAUR «Σ»))
          (EventResource.{g} «Σ»)
          (coreE.Choose (EventResource.{g} «Σ»)))
        (fun rs2 : EventResource.{g} «Σ» =>
          ITree.bind
            (guarantee (E := lmodE.{g} (GRAUR «Σ»))
              (guaranteeCond P x.2 rs2))
            (fun _ : Unit =>
              ITree.bind
                (ModTr.put_res rs2)
                (fun _ : EventUnit.{g} => ⇓cris (k ())))))
    (Hi := by
      rw [Hi]
      unfold trigger ITree.trigger
      simp [itreeS.bind_vis, itreeS.bind_ret_l])]
  rw [interpThread_lmod_core
    (ev := coreE.Choose (EventResource.{g} «Σ»))
    (ktr := fun rs2 : EventResource.{g} «Σ» =>
      ITree.bind
        (guarantee (E := lmodE.{g} (GRAUR «Σ»))
          (guaranteeCond P rs rs2))
        (fun _ : Unit =>
          ITree.bind
            (ModTr.put_res rs2)
            (fun _ : EventUnit.{g} => ⇓cris (k ())))
    )
    (Hi := by
      simp [htid_lt])]
  apply congrArg Tau
  apply congrArg
  funext rs2
  unfold guaranteeAfterChoose
  rw [interpThread_lmod_core
    (ev := coreE.Choose (EventProp.{g} (guaranteeCond P rs rs2)))
    (ktr := fun _ : EventProp.{g} (guaranteeCond P rs rs2) =>
      ITree.bind
        (ModTr.put_res rs2)
        (fun _ : EventUnit.{g} => ⇓cris (k ())))
    (Hi := by
      simp [htid_lt]
      unfold guarantee
      rw [itreeS.bind_bind]
      simp [trigger, ITree.trigger, itreeS.bind_vis, itreeS.bind_ret_l])]
  apply congrArg Tau
  rw [interpThread_lstate_sget
    (ktr := fun x : lstateT.{g} (GRAUR «Σ») =>
      ITree.bind
        (trigger (E := lstateE.{g} (GRAUR «Σ»))
          (F := lmodE.{g} (GRAUR «Σ»))
          (EventUnit.{g}) (sPut (x.1, rs2)))
        (fun _ : EventUnit.{g} => ⇓cris (k ())))
    (Hi := by
      simp [htid_lt]
      unfold ModTr.put_res
      rw [itreeS.bind_bind])]
  rw [interpThread_lstate_sput
    (st' := (st, rs2))
    (ktr := fun _ : EventUnit.{g} => ⇓cris (k ()))
    (Hi := by
      simp [htid_lt])]
  simp

@[rocq_alias GSimAux.interpThread_gettid]
theorem interpThread_gettid {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»))
    (k : Nat → Citree.{g} (crisE.{g} «Σ») (Any.t.{g}))
    (Hi : tp[tid]? = some (⇓cris (crisGetTid k))) :
    interpThread prog tid tp st =
      Tau (interpThread prog tid (tp.set tid (⇓cris (k tid))) st) := by
  rw [crisTrans_call] at Hi
  unfold trigger ITree.trigger at Hi
  rw [itreeS.bind_vis] at Hi
  simp [itreeS.bind_ret_l] at Hi
  change tp[tid]? = some (Vis (sum1.inl1 callE.GetTid)
    (fun x : EventNat.{g} => ⇓cris (k x.down))) at Hi
  unfold interpThread
  rw [unfold_iterV]
  simp [handleCallE, LModTr.handle_callE, Hi, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  unfold LModTr.interp_stateE
  rw [itreeS.interp_state_tau]
  rfl

@[rocq_alias GSimAux.interpThread_yield]
theorem interpThread_yield {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid tid' : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»))
    (k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g}))
    (Hi : tp[tid]? = some (⇓cris (crisYield tid' k))) :
    interpThread prog tid tp st =
      Tau (interpThread prog tid' (tp.set tid (⇓cris (k ()))) st) := by
  rw [crisTrans_call] at Hi
  unfold trigger ITree.trigger at Hi
  rw [itreeS.bind_vis] at Hi
  simp [itreeS.bind_ret_l] at Hi
  change tp[tid]? = some (Vis (sum1.inl1 (callE.Yield tid'))
    (fun _ : EventUnit.{g} => ⇓cris (k ()))) at Hi
  unfold interpThread
  rw [unfold_iterV]
  simp [handleCallE, LModTr.handle_callE, Hi, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  unfold LModTr.interp_stateE
  rw [itreeS.interp_state_tau]
  rfl

@[rocq_alias GSimAux.interpThread_call]
theorem interpThread_call {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»)) (fn : String) (args : Any.t.{g})
    (k : Any.t.{g} → Citree.{g} (crisE.{g} «Σ») (Any.t.{g}))
    (Hi : tp[tid]? = some (⇓cris (crisCall fn args k))) :
    interpThread prog tid tp st =
      Tau (callThreadCont prog tid tp st fn args k) := by
  rw [crisTrans_call] at Hi
  unfold trigger ITree.trigger at Hi
  rw [itreeS.bind_vis] at Hi
  simp [itreeS.bind_ret_l] at Hi
  change tp[tid]? = some (Vis (sum1.inl1 (callE.Call fn args))
    (fun x : Any.t.{g} => ⇓cris (k x))) at Hi
  unfold interpThread callThreadCont
  rw [unfold_iterV]
  simp [handleCallE, LModTr.handle_callE, Hi, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_tau, itreeS.bind_bind, itreeS.bind_ret_l]
  rfl

@[rocq_alias GSimAux.interpThread_spawn]
theorem interpThread_spawn {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»)) (fn : String) (args : Any.t.{g})
    (k : Nat → Citree.{g} (crisE.{g} «Σ») (Any.t.{g}))
    (Hi : tp[tid]? = some (⇓cris (crisSpawn fn args k))) :
    interpThread prog tid tp st =
      Tau (spawnThreadCont prog tid tp st fn args k) := by
  rw [crisTrans_call] at Hi
  unfold trigger ITree.trigger at Hi
  rw [itreeS.bind_vis] at Hi
  simp [itreeS.bind_ret_l] at Hi
  change tp[tid]? = some (Vis (sum1.inl1 (callE.Spawn fn args))
    (fun x : EventNat.{g} => ⇓cris (k x.down))) at Hi
  have htid_lt : tid < tp.length := (List.getElem?_eq_some_iff.mp Hi).1
  unfold interpThread spawnThreadCont
  rw [unfold_iterV]
  simp [handleCallE, LModTr.handle_callE, Hi, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_tau, itreeS.bind_bind]
  cases prog fn
  · simp [unwrapU, itreeS.bind_ret_l]
    rfl
  · simp [unwrapU, itreeS.bind_ret_l]
    rfl

@[rocq_alias GSimAux.interpThread_sget]
theorem interpThread_sget {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : GMap key (Option (Any.t.{g}))) (rs : GRAUR «Σ») (key : key)
    (k : Any.t.{g} → Citree.{g} (crisE.{g} «Σ») (Any.t.{g}))
    (Hi : tp[tid]? = some (⇓cris (crisSGet key k))) :
    interpThread prog tid tp (st, rs) =
      Tau (interpThread prog tid
        (tp.set tid (⇓cris (k (stateGetDefault st key)))) (st, rs)) := by
  unfold crisSGet at Hi
  rw [crisTrans_pg (ev := pgE.SGet key)
    (k := fun x : Any.t.{g} => k x)] at Hi
  simp [ModTr.handle_pgE, ModTr.get_kv, itreeV_itree, ITree.trigger,
    itreeS.bind_vis, itreeS.bind_ret_l] at Hi
  change tp[tid]? = some (Vis (sum1.inr1 (sum1.inl1 sGet))
    (fun x : lstateT.{g} (GRAUR «Σ») =>
      ⇓cris (k (stateGetDefault x.1 key)))) at Hi
  unfold interpThread
  rw [unfold_iterV]
  simp [handleCallE, LModTr.handle_callE, Hi, Tau, Vis, go, observe]
  unfold itreeV_itree
  simp
  rw [itreeS.bind_trigger]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_vis, itreeS.case_sum1, LModTr.handle_stateE,
    itreeS.bind_vis, itreeS.bind_ret_l, stateGetDefault]
  simp [sGet, itreeS.bind_ret_l]
  rfl

@[rocq_alias GSimAux.interpThread_sput]
theorem interpThread_sput {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : GMap key (Option (Any.t.{g}))) (rs : GRAUR «Σ») (key : key)
    (val : Any.t.{g})
    (k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g}))
    (Hi : tp[tid]? = some (⇓cris (crisSPut key val k))) :
    interpThread prog tid tp (st, rs) =
      Tau (Tau (interpThread prog tid
        (tp.set tid (⇓cris (k ()))) (PartialMap.insert st key (some val), rs))) := by
  unfold crisSPut at Hi
  rw [crisTrans_pg (ev := pgE.SPut key val)
    (k := fun _ : EventUnit.{g} => k ())] at Hi
  simp [ModTr.handle_pgE, ModTr.put_kv, itreeV_itree, trigger, ITree.trigger,
    itreeS.bind_vis, itreeS.bind_ret_l] at Hi
  change tp[tid]? = some (Vis (sum1.inr1 (sum1.inl1 sGet))
    (fun x : lstateT.{g} (GRAUR «Σ») =>
      Vis (sum1.inr1 (sum1.inl1
        (sPut (PartialMap.insert x.1 key (some val), x.2))))
        (fun _ : EventUnit.{g} => ⇓cris (k ())))) at Hi
  have htid_lt : tid < tp.length := (List.getElem?_eq_some_iff.mp Hi).1
  unfold interpThread
  rw [unfold_iterV]
  simp [handleCallE, LModTr.handle_callE, Hi, Tau, Vis, go, observe]
  unfold itreeV_itree
  simp
  rw [itreeS.bind_trigger]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_vis, itreeS.case_sum1, LModTr.handle_stateE,
    itreeS.bind_vis, itreeS.bind_ret_l, sGet]
  rw [unfold_iterV]
  simp [LModTr.handle_callE, List.getElem?_set_self htid_lt, Tau, go, observe]
  unfold itreeV_itree
  simp
  rw [itreeS.bind_trigger]
  simp [itreeS.interp_state_vis, itreeS.case_sum1, LModTr.handle_stateE,
    itreeS.bind_vis, itreeS.bind_ret_l, sPut]
  rfl

namespace GSimAux

@[rocq_alias GSimAux.gsim_flag]
theorem gsim_flag
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t p_s1 p_t1 : smj}
    {i_s : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    {i_t : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    (SRC : smj_le p_s1 p_s) (TGT : smj_le p_t1 p_t)
    (SIM : gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s1 p_t1 i_s i_t) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t i_s i_t := by
  guclo flagC_spec
  exact flagC.flagC_intro p_s1 p_s p_t1 p_t RR i_s i_t SRC TGT SIM

end GSimAux

@[rocq_alias GSimAux.gsim_tau_src]
theorem gsim_tau_src
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj} {st_s : lstateT.{g} (GRAUR «Σ»)}
    {itr_t : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    {prog_s : lmodProg.{g} «Σ»}
    {tid_s : Nat} {tp_s : List (lmodThread.{g} «Σ»)}
    {k : Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hi : tp_s[tid_s]? = some (⇓cris (Tau k)))
    (SIM : gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR smj_top p_t
      (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris k)) st_s) itr_t) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s st_s) itr_t := by
  rw [interpThread_tau (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauL p_s p_t smj_top _ _ SIM

@[rocq_alias GSimAux.gsim_tau_tgt]
theorem gsim_tau_tgt
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {itr_s : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    {st_t : lstateT.{g} (GRAUR «Σ»)}
    {prog_t : lmodProg.{g} «Σ»}
    {tid_t : Nat} {tp_t : List (lmodThread.{g} «Σ»)}
    {k : Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hi : tp_t[tid_t]? = some (⇓cris (Tau k)))
    (SIM : gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s smj_top
      itr_s (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris k)) st_t)) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      itr_s (interpThread prog_t tid_t tp_t st_t) := by
  rw [interpThread_tau (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauR p_s p_t smj_top _ _ SIM

@[rocq_alias GSimAux.gsim_Choose_src]
theorem gsim_Choose_src
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj} {st_s : lstateT.{g} (GRAUR «Σ»)}
    {prog_s : lmodProg.{g} «Σ»}
    {tid_s : Nat} {tp_s : List (lmodThread.{g} «Σ»)}
    (X : Type (g+1))
    {k : X → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    {itr_t : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    (Hi : tp_s[tid_s]? = some (⇓cris (crisChoose X k)))
    (SIM : ∃ x : X,
      gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
        (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR smj_top p_t
        (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k x))) st_s) itr_t) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s st_s) itr_t := by
  rcases SIM with ⟨x, Hk⟩
  rw [interpThread_core (ev := coreE.Choose X) (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_chooseL p_s p_t smj_top X
    (fun x : X =>
      Tau (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k x))) st_s))
    itr_t x (by
      guclo gsim_indC_spec
      exact gsim_def.gsim_tauL smj_top p_t smj_top _ _ Hk)

@[rocq_alias GSimAux.gsim_Choose_tgt]
theorem gsim_Choose_tgt
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj} {st_t : lstateT.{g} (GRAUR «Σ»)}
    {prog_t : lmodProg.{g} «Σ»}
    {tid_t : Nat} {tp_t : List (lmodThread.{g} «Σ»)}
    (X : Type (g+1))
    {k : X → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    {itr_s : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    (Hi : tp_t[tid_t]? = some (⇓cris (crisChoose X k)))
    (SIM : ∀ x : X,
      gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
        (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s smj_top
        itr_s (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k x))) st_t)) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      itr_s (interpThread prog_t tid_t tp_t st_t) := by
  rw [interpThread_core (ev := coreE.Choose X) (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_chooseR p_s p_t smj_top X itr_s
    (fun x : X =>
      Tau (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k x))) st_t))
    (fun x => by
      guclo gsim_indC_spec
      exact gsim_def.gsim_tauR p_s smj_top smj_top _ _ (SIM x))

@[rocq_alias GSimAux.gsim_Take_src]
theorem gsim_Take_src
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj} {st_s : lstateT.{g} (GRAUR «Σ»)}
    {prog_s : lmodProg.{g} «Σ»}
    {tid_s : Nat} {tp_s : List (lmodThread.{g} «Σ»)}
    (X : Type (g+1))
    {k : X → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    {itr_t : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    (Hi : tp_s[tid_s]? = some (⇓cris (crisTake X k)))
    (SIM : ∀ x : X,
      gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
        (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR smj_top p_t
        (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k x))) st_s) itr_t) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s st_s) itr_t := by
  rw [interpThread_core (ev := coreE.Take X) (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_takeL p_s p_t smj_top X
    (fun x : X =>
      Tau (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k x))) st_s))
    itr_t (fun x => by
      guclo gsim_indC_spec
      exact gsim_def.gsim_tauL smj_top p_t smj_top _ _ (SIM x))

@[rocq_alias GSimAux.gsim_Take_tgt]
theorem gsim_Take_tgt
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj} {st_t : lstateT.{g} (GRAUR «Σ»)}
    {prog_t : lmodProg.{g} «Σ»}
    {tid_t : Nat} {tp_t : List (lmodThread.{g} «Σ»)}
    (X : Type (g+1))
    {k : X → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    {itr_s : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    (Hi : tp_t[tid_t]? = some (⇓cris (crisTake X k)))
    (SIM : ∃ x : X,
      gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
        (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s smj_top
        itr_s (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k x))) st_t)) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      itr_s (interpThread prog_t tid_t tp_t st_t) := by
  rcases SIM with ⟨x, Hk⟩
  rw [interpThread_core (ev := coreE.Take X) (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_takeR p_s p_t smj_top X itr_s
    (fun x : X =>
      Tau (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k x))) st_t))
    x (by
      guclo gsim_indC_spec
      exact gsim_def.gsim_tauR p_s smj_top smj_top _ _ Hk)

@[rocq_alias GSimAux.gsim_IO]
theorem gsim_IO
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {O I : Type (g+1)} {p_s p_t : smj}
    {st_s st_t : lstateT.{g} (GRAUR «Σ»)}
    {prog_s : lmodProg.{g} «Σ»}
    {prog_t : lmodProg.{g} «Σ»}
    {tid_s tid_t : Nat}
    {tp_s : List (lmodThread.{g} «Σ»)}
    {tp_t : List (lmodThread.{g} «Σ»)}
    {fn : String} {args : O}
    {k_s : I → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    {k_t : I → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (His : tp_s[tid_s]? = some (⇓cris (crisIO fn args k_s)))
    (Hit : tp_t[tid_t]? = some (⇓cris (crisIO fn args k_t)))
    (SIM : ∀ ret : I,
      gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
        (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR smj_top smj_top
        (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k_s ret))) st_s)
        (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k_t ret))) st_t)) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s st_s)
      (interpThread prog_t tid_t tp_t st_t) := by
  rw [interpThread_core (ev := coreE.IO (O := O) (I := I) fn args) (Hi := His)]
  rw [interpThread_core (ev := coreE.IO (O := O) (I := I) fn args) (Hi := Hit)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_io p_s p_t smj_top smj_top O I
    (fun retv : I =>
      Tau (interpThread prog_s tid_s
        (tp_s.set tid_s (⇓cris (k_s retv))) st_s))
    (fun retv : I =>
      Tau (interpThread prog_t tid_t
        (tp_t.set tid_t (⇓cris (k_t retv))) st_t))
    fn args (fun ret_src ret_tgt Hret => by
      cases Hret
      guclo gsim_indC_spec
      exact gsim_def.gsim_tauL smj_top smj_top smj_top _ _ (by
        guclo gsim_indC_spec
        exact gsim_def.gsim_tauR smj_top smj_top smj_top _ _ (SIM ret_src)))

@[rocq_alias GSimAux.gsim_Call_src]
theorem gsim_Call_src
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj} {st_s st_t : lstateT.{g} (GRAUR «Σ»)}
    {prog_s : lmodProg.{g} «Σ»}
    {prog_t : lmodProg.{g} «Σ»}
    {tid_s tid_t : Nat}
    {tp_s : List (lmodThread.{g} «Σ»)}
    {tp_t : List (lmodThread.{g} «Σ»)}
    {fn : String} {args : Any.t.{g}}
    {k : Any.t.{g} → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hi : tp_s[tid_s]? = some (⇓cris (crisCall fn args k)))
    (SIM : gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR smj_top p_t
      (callThreadCont prog_s tid_s tp_s st_s fn args k)
      (interpThread prog_t tid_t tp_t st_t)) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s st_s)
      (interpThread prog_t tid_t tp_t st_t) := by
  rw [interpThread_call (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauL p_s p_t smj_top _ _ SIM

@[rocq_alias GSimAux.gsim_Call_tgt]
theorem gsim_Call_tgt
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj} {st_s st_t : lstateT.{g} (GRAUR «Σ»)}
    {prog_s : lmodProg.{g} «Σ»}
    {prog_t : lmodProg.{g} «Σ»}
    {tid_s tid_t : Nat}
    {tp_s : List (lmodThread.{g} «Σ»)}
    {tp_t : List (lmodThread.{g} «Σ»)}
    {fn : String} {args : Any.t.{g}}
    {k : Any.t.{g} → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hi : tp_t[tid_t]? = some (⇓cris (crisCall fn args k)))
    (SIM : gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s smj_top
      (interpThread prog_s tid_s tp_s st_s)
      (callThreadCont prog_t tid_t tp_t st_t fn args k)) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s st_s)
      (interpThread prog_t tid_t tp_t st_t) := by
  rw [interpThread_call (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauR p_s p_t smj_top _ _ SIM

@[rocq_alias GSimAux.gsim_Spawn_src]
theorem gsim_Spawn_src
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {itr_t : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    {st_s : lstateT.{g} (GRAUR «Σ»)}
    {prog_s : lmodProg.{g} «Σ»}
    {tid_s : Nat} {tp_s : List (lmodThread.{g} «Σ»)}
    {fn : String} {args : Any.t.{g}}
    {k : Nat → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hi : tp_s[tid_s]? = some (⇓cris (crisSpawn fn args k)))
    (SIM : gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR smj_top p_t
      (spawnThreadCont prog_s tid_s tp_s st_s fn args k) itr_t) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s st_s) itr_t := by
  rw [interpThread_spawn (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauL p_s p_t smj_top _ _ SIM

@[rocq_alias GSimAux.gsim_Spawn_tgt]
theorem gsim_Spawn_tgt
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {itr_s : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    {st_t : lstateT.{g} (GRAUR «Σ»)}
    {prog_t : lmodProg.{g} «Σ»}
    {tid_t : Nat} {tp_t : List (lmodThread.{g} «Σ»)}
    {fn : String} {args : Any.t.{g}}
    {k : Nat → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hi : tp_t[tid_t]? = some (⇓cris (crisSpawn fn args k)))
    (SIM : gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s smj_top
      itr_s (spawnThreadCont prog_t tid_t tp_t st_t fn args k)) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      itr_s (interpThread prog_t tid_t tp_t st_t) := by
  rw [interpThread_spawn (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauR p_s p_t smj_top _ _ SIM

@[rocq_alias GSimAux.gsim_GetTid_src]
theorem gsim_GetTid_src
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {itr_t : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    {st_s : lstateT.{g} (GRAUR «Σ»)}
    {prog_s : lmodProg.{g} «Σ»}
    {tid_s : Nat} {tp_s : List (lmodThread.{g} «Σ»)}
    {k : Nat → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hi : tp_s[tid_s]? = some (⇓cris (crisGetTid k)))
    (SIM : gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR smj_top p_t
      (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k tid_s))) st_s)
      itr_t) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s st_s) itr_t := by
  rw [interpThread_gettid (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauL p_s p_t smj_top _ _ SIM

@[rocq_alias GSimAux.gsim_GetTid_tgt]
theorem gsim_GetTid_tgt
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {itr_s : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    {st_t : lstateT.{g} (GRAUR «Σ»)}
    {prog_t : lmodProg.{g} «Σ»}
    {tid_t : Nat} {tp_t : List (lmodThread.{g} «Σ»)}
    {k : Nat → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hi : tp_t[tid_t]? = some (⇓cris (crisGetTid k)))
    (SIM : gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s smj_top
      itr_s
      (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k tid_t))) st_t)) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      itr_s (interpThread prog_t tid_t tp_t st_t) := by
  rw [interpThread_gettid (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauR p_s p_t smj_top _ _ SIM

@[rocq_alias GSimAux.gsim_Yield_src]
theorem gsim_Yield_src
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {itr_t : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    {st_s : lstateT.{g} (GRAUR «Σ»)}
    {prog_s : lmodProg.{g} «Σ»}
    {tid_s tid_s2 : Nat} {tp_s : List (lmodThread.{g} «Σ»)}
    {k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hi : tp_s[tid_s]? = some (⇓cris (crisYield tid_s2 k)))
    (SIM : gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR smj_top p_t
      (interpThread prog_s tid_s2 (tp_s.set tid_s (⇓cris (k ()))) st_s)
      itr_t) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s st_s) itr_t := by
  rw [interpThread_yield (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauL p_s p_t smj_top _ _ SIM

@[rocq_alias GSimAux.gsim_Yield_tgt]
theorem gsim_Yield_tgt
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {itr_s : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    {st_t : lstateT.{g} (GRAUR «Σ»)}
    {prog_t : lmodProg.{g} «Σ»}
    {tid_t tid_t2 : Nat} {tp_t : List (lmodThread.{g} «Σ»)}
    {k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hi : tp_t[tid_t]? = some (⇓cris (crisYield tid_t2 k)))
    (SIM : gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s smj_top
      itr_s
      (interpThread prog_t tid_t2 (tp_t.set tid_t (⇓cris (k ()))) st_t)) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      itr_s (interpThread prog_t tid_t tp_t st_t) := by
  rw [interpThread_yield (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauR p_s p_t smj_top _ _ SIM

@[rocq_alias GSimAux.gsim_SGet_tgt]
theorem gsim_SGet_tgt
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {itr_s : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    {st_t : GMap key (Option (Any.t.{g}))} {rs_t : GRAUR «Σ»}
    {prog_t : lmodProg.{g} «Σ»}
    {tid_t : Nat} {tp_t : List (lmodThread.{g} «Σ»)}
    {key : key}
    {k : Any.t.{g} → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hin : tp_t[tid_t]? = some (⇓cris (crisSGet key k)))
    (_WF : FinMap.map_Forall
      (fun _ (v : Option (Any.t.{g})) => v.isSome = true) st_t)
    (SIM : gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s smj_top
      itr_s
      (interpThread prog_t tid_t
        (tp_t.set tid_t (⇓cris (k (stateGetDefault st_t key)))) (st_t, rs_t))) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      itr_s (interpThread prog_t tid_t tp_t (st_t, rs_t)) := by
  rw [interpThread_sget (Hi := Hin)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauR p_s p_t smj_top _ _ SIM

@[rocq_alias GSimAux.gsim_SGet_src]
theorem gsim_SGet_src
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {itr_t : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    {st_s : GMap key (Option (Any.t.{g}))} {rs_s : GRAUR «Σ»}
    {prog_s : lmodProg.{g} «Σ»}
    {tid_s : Nat} {tp_s : List (lmodThread.{g} «Σ»)}
    {key : key}
    {k : Any.t.{g} → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hin : tp_s[tid_s]? = some (⇓cris (crisSGet key k)))
    (_WF : FinMap.map_Forall
      (fun _ (v : Option (Any.t.{g})) => v.isSome = true) st_s)
    (SIM : gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR smj_top p_t
      (interpThread prog_s tid_s
        (tp_s.set tid_s (⇓cris (k (stateGetDefault st_s key)))) (st_s, rs_s))
      itr_t) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s (st_s, rs_s)) itr_t := by
  rw [interpThread_sget (Hi := Hin)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauL p_s p_t smj_top _ _ SIM

@[rocq_alias GSimAux.gsim_SPut_tgt]
theorem gsim_SPut_tgt
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {itr_s : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    {st_t : GMap key (Option (Any.t.{g}))} {rs_t : GRAUR «Σ»}
    {prog_t : lmodProg.{g} «Σ»}
    {tid_t : Nat} {tp_t : List (lmodThread.{g} «Σ»)}
    {key : key} {val : Any.t.{g}}
    {k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hin : tp_t[tid_t]? = some (⇓cris (crisSPut key val k)))
    (_WF : FinMap.map_Forall
      (fun _ (v : Option (Any.t.{g})) => v.isSome = true) st_t)
    (SIM : gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s smj_top
      itr_s
      (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k ())))
        (PartialMap.insert st_t key (some val), rs_t))) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      itr_s (interpThread prog_t tid_t tp_t (st_t, rs_t)) := by
  rw [interpThread_sput (Hi := Hin)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauR p_s p_t smj_top _ _ (by
    guclo gsim_indC_spec
    exact gsim_def.gsim_tauR p_s smj_top smj_top _ _ SIM)

@[rocq_alias GSimAux.gsim_SPut_src]
theorem gsim_SPut_src
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {itr_t : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    {st_s : GMap key (Option (Any.t.{g}))} {rs_s : GRAUR «Σ»}
    {prog_s : lmodProg.{g} «Σ»}
    {tid_s : Nat} {tp_s : List (lmodThread.{g} «Σ»)}
    {key : key} {val : Any.t.{g}}
    {k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hin : tp_s[tid_s]? = some (⇓cris (crisSPut key val k)))
    (_WF : FinMap.map_Forall
      (fun _ (v : Option (Any.t.{g})) => v.isSome = true) st_s)
    (SIM : gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR smj_top p_t
      (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k ())))
        (PartialMap.insert st_s key (some val), rs_s))
      itr_t) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s (st_s, rs_s)) itr_t := by
  rw [interpThread_sput (Hi := Hin)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauL p_s p_t smj_top _ _ (by
    guclo gsim_indC_spec
    exact gsim_def.gsim_tauL smj_top p_t smj_top _ _ SIM)

@[rocq_alias GSimAux.gsim_Assume_src]
theorem gsim_Assume_src
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {st_s : GMap key (Option (Any.t.{g}))} {rs_s : GRAUR «Σ»}
    {prog_s : lmodProg.{g} «Σ»}
    {tid_s : Nat} {tp_s : List (lmodThread.{g} «Σ»)}
    {P : iProp «Σ»}
    {k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    {itr_t : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    (Hi : tp_s[tid_s]? = some (⇓cris (crisAssume P k)))
    (SIM : ∀ rs_s2 : GRAUR «Σ»,
      ✓ rs_s2 ∧ ((Own rs_s2 : iProp «Σ») ⊢ iprop(|==> (P ∗ Own rs_s))) →
      gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
        (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR smj_top p_t
        (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k ()))) (st_s, rs_s2))
        itr_t) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s (st_s, rs_s)) itr_t := by
  rw [interpThread_assume (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauL p_s p_t smj_top _ _ (by
    guclo gsim_indC_spec
    exact gsim_def.gsim_takeL smj_top p_t smj_top (EventResource.{g} «Σ»)
      (assumeAfterTake prog_s tid_s tp_s st_s rs_s P k) itr_t (fun rs_s2 => by
        unfold assumeAfterTake
        guclo gsim_indC_spec
        exact gsim_def.gsim_tauL smj_top p_t smj_top _ _ (by
          guclo gsim_indC_spec
          exact gsim_def.gsim_takeL smj_top p_t smj_top
            (EventProp.{g} (assumeCond P rs_s rs_s2))
            (fun _ : EventProp.{g} (assumeCond P rs_s rs_s2) =>
              Tau (Tau (Tau (interpThread prog_s tid_s
                (tp_s.set tid_s (⇓cris (k ()))) (st_s, rs_s2)))))
            itr_t (fun h => by
              guclo gsim_indC_spec
              exact gsim_def.gsim_tauL smj_top p_t smj_top _ _ (by
                guclo gsim_indC_spec
                exact gsim_def.gsim_tauL smj_top p_t smj_top _ _ (by
                  guclo gsim_indC_spec
                  exact gsim_def.gsim_tauL smj_top p_t smj_top _ _
                    (SIM rs_s2 h.down.down)))))))

@[rocq_alias GSimAux.gsim_Assume_tgt]
theorem gsim_Assume_tgt
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {st_s : lstateT.{g} (GRAUR «Σ»)}
    {st_t : GMap key (Option (Any.t.{g}))} {rs_t : GRAUR «Σ»}
    {prog_s : lmodProg.{g} «Σ»}
    {prog_t : lmodProg.{g} «Σ»}
    {tid_s tid_t : Nat}
    {tp_s : List (lmodThread.{g} «Σ»)}
    {tp_t : List (lmodThread.{g} «Σ»)}
    {P : iProp «Σ»}
    {k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hi : tp_t[tid_t]? = some (⇓cris (crisAssume P k)))
    (SIM : ∃ rs_t2 : GRAUR «Σ»,
      ✓ rs_t2 ∧ ((Own rs_t2 : iProp «Σ») ⊢ iprop(|==> (P ∗ Own rs_t))) ∧
      gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
        (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s smj_top
        (interpThread prog_s tid_s tp_s st_s)
        (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k ()))) (st_t, rs_t2))) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s st_s)
      (interpThread prog_t tid_t tp_t (st_t, rs_t)) := by
  rcases SIM with ⟨rs_t2, Hvalid, Hown, Hsim⟩
  let Hcond : assumeCond P rs_t rs_t2 := ⟨Hvalid, Hown⟩
  rw [interpThread_assume (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauR p_s p_t smj_top _ _ (by
    guclo gsim_indC_spec
    exact gsim_def.gsim_takeR p_s smj_top smj_top
      (EventResource.{g} «Σ»)
      (interpThread prog_s tid_s tp_s st_s)
      (assumeAfterTake prog_t tid_t tp_t st_t rs_t P k)
      rs_t2 (by
        unfold assumeAfterTake
        guclo gsim_indC_spec
        exact gsim_def.gsim_tauR p_s smj_top smj_top _ _ (by
          guclo gsim_indC_spec
          exact gsim_def.gsim_takeR p_s smj_top smj_top
            (EventProp.{g} (assumeCond P rs_t rs_t2))
            (interpThread prog_s tid_s tp_s st_s)
            (fun _ : EventProp.{g} (assumeCond P rs_t rs_t2) =>
              Tau (Tau (Tau (interpThread prog_t tid_t
                (tp_t.set tid_t (⇓cris (k ()))) (st_t, rs_t2)))))
            (ULift.up (PLift.up Hcond)) (by
              guclo gsim_indC_spec
              exact gsim_def.gsim_tauR p_s smj_top smj_top _ _ (by
                guclo gsim_indC_spec
                exact gsim_def.gsim_tauR p_s smj_top smj_top _ _ (by
                  guclo gsim_indC_spec
                  exact gsim_def.gsim_tauR p_s smj_top smj_top _ _ Hsim))))))

@[rocq_alias GSimAux.gsim_AssumeRes_src]
theorem gsim_AssumeRes_src
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {st_s : GMap key (Option (Any.t.{g}))} {rs_s radd_s : GRAUR «Σ»}
    {prog_s : lmodProg.{g} «Σ»}
    {tid_s : Nat} {tp_s : List (lmodThread.{g} «Σ»)}
    {k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    {itr_t : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    (Hi : tp_s[tid_s]? = some (⇓cris (crisAssumeRes radd_s k)))
    (SIM : ✓ (radd_s • rs_s) →
      gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
        (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR smj_top p_t
        (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k ())))
          (st_s, radd_s • rs_s))
        itr_t) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s (st_s, rs_s)) itr_t := by
  rw [interpThread_assumeRes (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauL p_s p_t smj_top _ _ (by
    guclo gsim_indC_spec
    exact gsim_def.gsim_takeL smj_top p_t smj_top
      (EventProp.{g} (✓ (radd_s • rs_s)))
      (assumeResAfterCheck prog_s tid_s tp_s st_s rs_s radd_s k)
      itr_t (fun h => by
        unfold assumeResAfterCheck
        guclo gsim_indC_spec
        exact gsim_def.gsim_tauL smj_top p_t smj_top _ _ (by
          guclo gsim_indC_spec
          exact gsim_def.gsim_tauL smj_top p_t smj_top _ _ (by
            guclo gsim_indC_spec
            exact gsim_def.gsim_tauL smj_top p_t smj_top _ _
              (SIM h.down.down)))))

@[rocq_alias GSimAux.gsim_AssumeRes_tgt]
theorem gsim_AssumeRes_tgt
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {itr_s : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    {st_t : GMap key (Option (Any.t.{g}))} {rs_t radd_t : GRAUR «Σ»}
    {prog_t : lmodProg.{g} «Σ»}
    {tid_t : Nat} {tp_t : List (lmodThread.{g} «Σ»)}
    {k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hi : tp_t[tid_t]? = some (⇓cris (crisAssumeRes radd_t k)))
    (SIM : ✓ (radd_t • rs_t) ∧
      gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
        (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s smj_top
        itr_s
        (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k ())))
          (st_t, radd_t • rs_t))) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      itr_s (interpThread prog_t tid_t tp_t (st_t, rs_t)) := by
  rcases SIM with ⟨Hvalid, Hsim⟩
  rw [interpThread_assumeRes (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauR p_s p_t smj_top _ _ (by
    guclo gsim_indC_spec
    exact gsim_def.gsim_takeR p_s smj_top smj_top
      (EventProp.{g} (✓ (radd_t • rs_t))) itr_s
      (assumeResAfterCheck prog_t tid_t tp_t st_t rs_t radd_t k)
      (ULift.up (PLift.up Hvalid)) (by
        unfold assumeResAfterCheck
        guclo gsim_indC_spec
        exact gsim_def.gsim_tauR p_s smj_top smj_top _ _ (by
          guclo gsim_indC_spec
          exact gsim_def.gsim_tauR p_s smj_top smj_top _ _ (by
            guclo gsim_indC_spec
            exact gsim_def.gsim_tauR p_s smj_top smj_top _ _ Hsim))))

@[rocq_alias GSimAux.gsim_Guarantee_src]
theorem gsim_Guarantee_src
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {st_s : GMap key (Option (Any.t.{g}))} {rs_s : GRAUR «Σ»}
    {prog_s : lmodProg.{g} «Σ»}
    {tid_s : Nat} {tp_s : List (lmodThread.{g} «Σ»)}
    {P : iProp «Σ»}
    {k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    {itr_t : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    (Hi : tp_s[tid_s]? = some (⇓cris (crisGuarantee P k)))
    (SIM : ∃ rs_s2 : GRAUR «Σ»,
      ✓ rs_s2 ∧ ((Own rs_s : iProp «Σ») ⊢ iprop(|==> (P ∗ Own rs_s2))) ∧
      gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
        (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR smj_top p_t
        (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k ()))) (st_s, rs_s2))
        itr_t) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s (st_s, rs_s)) itr_t := by
  rcases SIM with ⟨rs_s2, Hvalid, Hown, Hsim⟩
  let Hcond : guaranteeCond P rs_s rs_s2 := ⟨Hvalid, Hown⟩
  rw [interpThread_guarantee (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauL p_s p_t smj_top _ _ (by
    guclo gsim_indC_spec
    exact gsim_def.gsim_chooseL smj_top p_t smj_top
      (EventResource.{g} «Σ»)
      (guaranteeAfterChoose prog_s tid_s tp_s st_s rs_s P k) itr_t
      rs_s2 (by
        unfold guaranteeAfterChoose
        guclo gsim_indC_spec
        exact gsim_def.gsim_tauL smj_top p_t smj_top _ _ (by
          guclo gsim_indC_spec
          exact gsim_def.gsim_chooseL smj_top p_t smj_top
            (EventProp.{g} (guaranteeCond P rs_s rs_s2))
            (fun _ : EventProp.{g} (guaranteeCond P rs_s rs_s2) =>
              Tau (Tau (Tau (interpThread prog_s tid_s
                (tp_s.set tid_s (⇓cris (k ()))) (st_s, rs_s2)))))
            itr_t (ULift.up (PLift.up Hcond)) (by
              guclo gsim_indC_spec
              exact gsim_def.gsim_tauL smj_top p_t smj_top _ _ (by
                guclo gsim_indC_spec
                exact gsim_def.gsim_tauL smj_top p_t smj_top _ _ (by
                  guclo gsim_indC_spec
                  exact gsim_def.gsim_tauL smj_top p_t smj_top _ _ Hsim))))))

@[rocq_alias GSimAux.gsim_Guarantee_tgt]
theorem gsim_Guarantee_tgt
    {r g : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    {p_s p_t : smj}
    {itr_s : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)}
    {st_t : GMap key (Option (Any.t.{g}))} {rs_t : GRAUR «Σ»}
    {prog_t : lmodProg.{g} «Σ»}
    {tid_t : Nat} {tp_t : List (lmodThread.{g} «Σ»)}
    {P : iProp «Σ»}
    {k : Unit → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})}
    (Hi : tp_t[tid_t]? = some (⇓cris (crisGuarantee P k)))
    (SIM : ∀ rs_t2 : GRAUR «Σ»,
      ✓ rs_t2 ∧ ((Own rs_t : iProp «Σ») ⊢ iprop(|==> (P ∗ Own rs_t2))) →
      gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
        (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s smj_top
        itr_s
        (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k ()))) (st_t, rs_t2))) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) r g
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR p_s p_t
      itr_s (interpThread prog_t tid_t tp_t (st_t, rs_t)) := by
  rw [interpThread_guarantee (Hi := Hi)]
  guclo gsim_indC_spec
  exact gsim_def.gsim_tauR p_s p_t smj_top _ _ (by
    guclo gsim_indC_spec
    exact gsim_def.gsim_chooseR p_s smj_top smj_top
      (EventResource.{g} «Σ») itr_s
      (guaranteeAfterChoose prog_t tid_t tp_t st_t rs_t P k) (fun rs_t2 => by
        unfold guaranteeAfterChoose
        guclo gsim_indC_spec
        exact gsim_def.gsim_tauR p_s smj_top smj_top _ _ (by
          guclo gsim_indC_spec
          exact gsim_def.gsim_chooseR p_s smj_top smj_top
            (EventProp.{g} (guaranteeCond P rs_t rs_t2)) itr_s
            (fun _ : EventProp.{g} (guaranteeCond P rs_t rs_t2) =>
              Tau (Tau (Tau (interpThread prog_t tid_t
                (tp_t.set tid_t (⇓cris (k ()))) (st_t, rs_t2)))))
            (fun h => by
              guclo gsim_indC_spec
              exact gsim_def.gsim_tauR p_s smj_top smj_top _ _ (by
                guclo gsim_indC_spec
                exact gsim_def.gsim_tauR p_s smj_top smj_top _ _ (by
                  guclo gsim_indC_spec
                  exact gsim_def.gsim_tauR p_s smj_top smj_top _ _
                    (SIM rs_t2 h.down.down)))))))

end

end CRIS
