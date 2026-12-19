/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Prophecy.ExtendedBehavior
public import Paco.gpaco5
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Extended simulations for prophecy compilation

Lean port of `library/prophecy/SimGEx.v`.
-/

namespace CRIS

open itreeS
open Paco
open scoped itreeS.ITreeNotations

set_option linter.style.nameCheck false
set_option linter.unusedVariables false

noncomputable section

abbrev SimGExRel.{g} :=
  Bool → Bool → ExTr.t.{g} → Beh.L.{g} → Beh.L.{g} → Prop

@[rocq_alias simg_ex_def]
inductive simg_ex_def.{g} (coself self : SimGExRel.{g}) :
    SimGExRel.{g} where
  | simg_ex_ret (ps pt : Bool) (retv : Any.t.{g}) :
      simg_ex_def coself self ps pt (ExTr.done retv)
        (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)
        (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)
  | simg_ex_abort (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g}) :
      simg_ex_def coself self ps pt ExTr.abort itr_src itr_tgt
  | simg_ex_hang (ps pt : Bool) (O I : Type (g+1))
      (ktr_src0 ktr_tgt0 : I → Beh.L.{g}) (fn : String) (varg : O) :
      simg_ex_def coself self ps pt
        (ExTr.hang (hangE.obs_hang (prefix_io ++ fn) O varg))
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) fn varg)) ktr_src0)
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) (prefix_io ++ fn) varg)) ktr_tgt0)
  | simg_ex_interact_normal (ps pt ps0 pt0 : Bool)
      (O I : Type (g+1)) (ktr_src0 ktr_tgt0 : I → Beh.L.{g})
      (fn : String) (varg : O) (vret : I) (extr : ExTr.t.{g})
      (SIM : self ps0 pt0 extr (ktr_src0 vret) (ktr_tgt0 vret)) :
      simg_ex_def coself self ps pt
        (ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I varg vret) extr)
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) fn varg)) ktr_src0)
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) (prefix_io ++ fn) varg)) ktr_tgt0)
  | simg_ex_interact_proph (ps pt pt0 : Bool)
      (O I : Type (g+1)) (itr_src0 : Beh.L.{g}) (ktr_tgt0 : I → Beh.L.{g})
      (fn : String) (varg : O) (vret : I) (extr : ExTr.t.{g})
      (SIM : self ps pt0 extr itr_src0 (ktr_tgt0 vret)) :
      simg_ex_def coself self ps pt
        (ExTr.interact (outinE.obs_io (prefix_proph ++ fn) O I varg vret) extr)
        itr_src0
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) (prefix_proph ++ fn) varg)) ktr_tgt0)
  | simg_ex_tauR (ps pt pt0 : Bool)
      (itr_src0 itr_tgt0 : Beh.L.{g}) (extr : ExTr.t.{g})
      (SIM : self ps pt0 extr itr_src0 itr_tgt0) :
      simg_ex_def coself self ps pt (ExTr.tau extr) itr_src0 (Tau itr_tgt0)
  | simg_ex_tauL (ps pt ps0 : Bool) (extr : ExTr.t.{g})
      (itr_src0 itr_tgt0 : Beh.L.{g})
      (SIM : self ps0 pt extr itr_src0 itr_tgt0) :
      simg_ex_def coself self ps pt extr (Tau itr_src0) itr_tgt0
  | simg_ex_chooseR (ps pt pt0 : Bool)
      (X : Type (g+1)) (x : X) (itr_src0 : Beh.L.{g})
      (ktr_tgt0 : X → Beh.L.{g}) (extr : ExTr.t.{g})
      (SIM : self ps pt0 extr itr_src0 (ktr_tgt0 x)) :
      simg_ex_def coself self ps pt (ExTr.choose X x extr) itr_src0
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) ktr_tgt0)
  | simg_ex_chooseL (ps pt ps0 : Bool)
      (X : Type (g+1)) (ktr_src0 : X → Beh.L.{g})
      (itr_tgt0 : Beh.L.{g}) (extr : ExTr.t.{g})
      (x : X) (SIM : self ps0 pt extr (ktr_src0 x) itr_tgt0) :
      simg_ex_def coself self ps pt extr
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) ktr_src0)
        itr_tgt0
  | simg_ex_takeR (ps pt pt0 : Bool)
      (X : Type (g+1)) (itr_src0 : Beh.L.{g})
      (ktr_tgt0 : X → Beh.L.{g}) (extr : ExTr.t.{g})
      (x : X) (SIM : self ps pt0 extr itr_src0 (ktr_tgt0 x)) :
      simg_ex_def coself self ps pt (ExTr.take X extr) itr_src0
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Take X)) ktr_tgt0)
  | simg_ex_takeL (ps pt ps0 : Bool)
      (X : Type (g+1)) (ktr_src0 : X → Beh.L.{g})
      (itr_tgt0 : Beh.L.{g}) (extr : ExTr.t.{g})
      (SIM : ∀ x, self ps0 pt extr (ktr_src0 x) itr_tgt0) :
      simg_ex_def coself self ps pt extr
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Take X)) ktr_src0)
        itr_tgt0
  | simg_ex_progress (itr_src itr_tgt : Beh.L.{g}) (extr : ExTr.t.{g})
      (SIM : coself false false extr itr_src itr_tgt) :
      simg_ex_def coself self true true extr itr_src itr_tgt

@[rocq_alias simg_ex_def_mon]
theorem simg_ex_def_mon
    {simg_ex simg_ex' P P' : SimGExRel.{g}}
    (LESIM : simg_ex <5= simg_ex') (LE : P <5= P') :
    simg_ex_def simg_ex P <5= simg_ex_def simg_ex' P' := by
  intro ps pt extr itr_src itr_tgt PR
  cases PR with
  | simg_ex_ret ps pt retv =>
      exact simg_ex_def.simg_ex_ret ps pt retv
  | simg_ex_abort ps pt itr_src itr_tgt =>
      exact simg_ex_def.simg_ex_abort ps pt itr_src itr_tgt
  | simg_ex_hang ps pt O I ktr_src0 ktr_tgt0 fn varg =>
      exact simg_ex_def.simg_ex_hang ps pt O I ktr_src0 ktr_tgt0 fn varg
  | simg_ex_interact_normal ps pt ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg vret extr SIM =>
      exact simg_ex_def.simg_ex_interact_normal ps pt ps0 pt0 O I ktr_src0 ktr_tgt0
        fn varg vret extr (LE ps0 pt0 extr (ktr_src0 vret) (ktr_tgt0 vret) SIM)
  | simg_ex_interact_proph ps pt pt0 O I itr_src ktr_tgt0 fn varg vret extr SIM =>
      exact simg_ex_def.simg_ex_interact_proph ps pt pt0 O I itr_src ktr_tgt0
        fn varg vret extr (LE ps pt0 extr itr_src (ktr_tgt0 vret) SIM)
  | simg_ex_tauR ps pt pt0 itr_src itr_tgt extr SIM =>
      exact simg_ex_def.simg_ex_tauR ps pt pt0 itr_src itr_tgt extr
        (LE ps pt0 extr itr_src itr_tgt SIM)
  | simg_ex_tauL ps pt ps0 extr itr_src itr_tgt SIM =>
      exact simg_ex_def.simg_ex_tauL ps pt ps0 extr itr_src itr_tgt
        (LE ps0 pt extr itr_src itr_tgt SIM)
  | simg_ex_chooseR ps pt pt0 X x itr_src ktr_tgt0 extr SIM =>
      exact simg_ex_def.simg_ex_chooseR ps pt pt0 X x itr_src ktr_tgt0 extr
        (LE ps pt0 extr itr_src (ktr_tgt0 x) SIM)
  | simg_ex_chooseL ps pt ps0 X ktr_src0 itr_tgt extr x SIM =>
      exact simg_ex_def.simg_ex_chooseL ps pt ps0 X ktr_src0 itr_tgt extr x
        (LE ps0 pt extr (ktr_src0 x) itr_tgt SIM)
  | simg_ex_takeR ps pt pt0 X itr_src ktr_tgt0 extr x SIM =>
      exact simg_ex_def.simg_ex_takeR ps pt pt0 X itr_src ktr_tgt0 extr x
        (LE ps pt0 extr itr_src (ktr_tgt0 x) SIM)
  | simg_ex_takeL ps pt ps0 X ktr_src0 itr_tgt extr SIM =>
      exact simg_ex_def.simg_ex_takeL ps pt ps0 X ktr_src0 itr_tgt extr
        (fun x => LE ps0 pt extr (ktr_src0 x) itr_tgt (SIM x))
  | simg_ex_progress itr_src itr_tgt extr SIM =>
      exact simg_ex_def.simg_ex_progress itr_src itr_tgt extr
        (LESIM false false extr itr_src itr_tgt SIM)

@[rocq_alias _simg_ex]
inductive _simg_ex.{g} (simg_ex : SimGExRel.{g}) :
    SimGExRel.{g} where
  | simg_ex_ret (ps pt : Bool) (retv : Any.t.{g}) :
      _simg_ex simg_ex ps pt (ExTr.done retv)
        (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)
        (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)
  | simg_ex_abort (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g}) :
      _simg_ex simg_ex ps pt ExTr.abort itr_src itr_tgt
  | simg_ex_hang (ps pt : Bool) (O I : Type (g+1))
      (ktr_src0 ktr_tgt0 : I → Beh.L.{g}) (fn : String) (varg : O) :
      _simg_ex simg_ex ps pt
        (ExTr.hang (hangE.obs_hang (prefix_io ++ fn) O varg))
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) fn varg)) ktr_src0)
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) (prefix_io ++ fn) varg)) ktr_tgt0)
  | simg_ex_interact_normal (ps pt ps0 pt0 : Bool)
      (O I : Type (g+1)) (ktr_src0 ktr_tgt0 : I → Beh.L.{g})
      (fn : String) (varg : O) (vret : I) (extr : ExTr.t.{g})
      (SIM : _simg_ex simg_ex ps0 pt0 extr (ktr_src0 vret) (ktr_tgt0 vret)) :
      _simg_ex simg_ex ps pt
        (ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I varg vret) extr)
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) fn varg)) ktr_src0)
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) (prefix_io ++ fn) varg)) ktr_tgt0)
  | simg_ex_interact_proph (ps pt pt0 : Bool)
      (O I : Type (g+1)) (itr_src0 : Beh.L.{g}) (ktr_tgt0 : I → Beh.L.{g})
      (fn : String) (varg : O) (vret : I) (extr : ExTr.t.{g})
      (SIM : _simg_ex simg_ex ps pt0 extr itr_src0 (ktr_tgt0 vret)) :
      _simg_ex simg_ex ps pt
        (ExTr.interact (outinE.obs_io (prefix_proph ++ fn) O I varg vret) extr)
        itr_src0
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) (prefix_proph ++ fn) varg)) ktr_tgt0)
  | simg_ex_tauR (ps pt pt0 : Bool)
      (itr_src0 itr_tgt0 : Beh.L.{g}) (extr : ExTr.t.{g})
      (SIM : _simg_ex simg_ex ps pt0 extr itr_src0 itr_tgt0) :
      _simg_ex simg_ex ps pt (ExTr.tau extr) itr_src0 (Tau itr_tgt0)
  | simg_ex_tauL (ps pt ps0 : Bool) (extr : ExTr.t.{g})
      (itr_src0 itr_tgt0 : Beh.L.{g})
      (SIM : _simg_ex simg_ex ps0 pt extr itr_src0 itr_tgt0) :
      _simg_ex simg_ex ps pt extr (Tau itr_src0) itr_tgt0
  | simg_ex_chooseR (ps pt pt0 : Bool)
      (X : Type (g+1)) (x : X) (itr_src0 : Beh.L.{g})
      (ktr_tgt0 : X → Beh.L.{g}) (extr : ExTr.t.{g})
      (SIM : _simg_ex simg_ex ps pt0 extr itr_src0 (ktr_tgt0 x)) :
      _simg_ex simg_ex ps pt (ExTr.choose X x extr) itr_src0
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) ktr_tgt0)
  | simg_ex_chooseL (ps pt ps0 : Bool)
      (X : Type (g+1)) (ktr_src0 : X → Beh.L.{g})
      (itr_tgt0 : Beh.L.{g}) (extr : ExTr.t.{g})
      (x : X) (SIM : _simg_ex simg_ex ps0 pt extr (ktr_src0 x) itr_tgt0) :
      _simg_ex simg_ex ps pt extr
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) ktr_src0)
        itr_tgt0
  | simg_ex_takeR (ps pt pt0 : Bool)
      (X : Type (g+1)) (itr_src0 : Beh.L.{g})
      (ktr_tgt0 : X → Beh.L.{g}) (extr : ExTr.t.{g})
      (x : X) (SIM : _simg_ex simg_ex ps pt0 extr itr_src0 (ktr_tgt0 x)) :
      _simg_ex simg_ex ps pt (ExTr.take X extr) itr_src0
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Take X)) ktr_tgt0)
  | simg_ex_takeL (ps pt ps0 : Bool)
      (X : Type (g+1)) (ktr_src0 : X → Beh.L.{g})
      (itr_tgt0 : Beh.L.{g}) (extr : ExTr.t.{g})
      (SIM : ∀ x, _simg_ex simg_ex ps0 pt extr (ktr_src0 x) itr_tgt0) :
      _simg_ex simg_ex ps pt extr
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Take X)) ktr_src0)
        itr_tgt0
  | simg_ex_progress (itr_src itr_tgt : Beh.L.{g}) (extr : ExTr.t.{g})
      (SIM : simg_ex false false extr itr_src itr_tgt) :
      _simg_ex simg_ex true true extr itr_src itr_tgt

@[rocq_alias _simg_ex_intro]
theorem _simg_ex_intro {simg_ex : SimGExRel.{g}} :
    simg_ex_def simg_ex (_simg_ex simg_ex) <5= _simg_ex simg_ex := by
  intro ps pt extr itr_src itr_tgt SIM
  cases SIM with
  | simg_ex_ret ps pt retv =>
      exact _simg_ex.simg_ex_ret ps pt retv
  | simg_ex_abort ps pt itr_src itr_tgt =>
      exact _simg_ex.simg_ex_abort ps pt itr_src itr_tgt
  | simg_ex_hang ps pt O I ktr_src0 ktr_tgt0 fn varg =>
      exact _simg_ex.simg_ex_hang ps pt O I ktr_src0 ktr_tgt0 fn varg
  | simg_ex_interact_normal ps pt ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg vret extr SIM =>
      exact _simg_ex.simg_ex_interact_normal ps pt ps0 pt0 O I ktr_src0 ktr_tgt0
        fn varg vret extr SIM
  | simg_ex_interact_proph ps pt pt0 O I itr_src ktr_tgt0 fn varg vret extr SIM =>
      exact _simg_ex.simg_ex_interact_proph ps pt pt0 O I itr_src ktr_tgt0
        fn varg vret extr SIM
  | simg_ex_tauR ps pt pt0 itr_src itr_tgt extr SIM =>
      exact _simg_ex.simg_ex_tauR ps pt pt0 itr_src itr_tgt extr SIM
  | simg_ex_tauL ps pt ps0 extr itr_src itr_tgt SIM =>
      exact _simg_ex.simg_ex_tauL ps pt ps0 extr itr_src itr_tgt SIM
  | simg_ex_chooseR ps pt pt0 X x itr_src ktr_tgt0 extr SIM =>
      exact _simg_ex.simg_ex_chooseR ps pt pt0 X x itr_src ktr_tgt0 extr SIM
  | simg_ex_chooseL ps pt ps0 X ktr_src0 itr_tgt extr x SIM =>
      exact _simg_ex.simg_ex_chooseL ps pt ps0 X ktr_src0 itr_tgt extr x SIM
  | simg_ex_takeR ps pt pt0 X itr_src ktr_tgt0 extr x SIM =>
      exact _simg_ex.simg_ex_takeR ps pt pt0 X itr_src ktr_tgt0 extr x SIM
  | simg_ex_takeL ps pt ps0 X ktr_src0 itr_tgt extr SIM =>
      exact _simg_ex.simg_ex_takeL ps pt ps0 X ktr_src0 itr_tgt extr SIM
  | simg_ex_progress itr_src itr_tgt extr SIM =>
      exact _simg_ex.simg_ex_progress itr_src itr_tgt extr SIM

@[rocq_alias simg_ex_tarski]
theorem simg_ex_tarski (simg_ex P : SimGExRel.{g})
    (SIM : simg_ex_def simg_ex P <5= P) :
    _simg_ex simg_ex <5= P := by
  intro ps pt extr itr_src itr_tgt PR
  induction PR with
  | simg_ex_ret ps pt retv =>
      exact SIM ps pt (ExTr.done retv) (Ret retv) (Ret retv)
        (simg_ex_def.simg_ex_ret ps pt retv)
  | simg_ex_abort ps pt itr_src itr_tgt =>
      exact SIM ps pt ExTr.abort itr_src itr_tgt
        (simg_ex_def.simg_ex_abort ps pt itr_src itr_tgt)
  | simg_ex_hang ps pt O I ktr_src0 ktr_tgt0 fn varg =>
      exact SIM ps pt (ExTr.hang (hangE.obs_hang (prefix_io ++ fn) O varg))
        (ITree.bind
          (ITree.trigger (E := coreE) I (coreE.IO (O := O) (I := I) fn varg))
          ktr_src0)
        (ITree.bind
          (ITree.trigger (E := coreE) I
            (coreE.IO (O := O) (I := I) (prefix_io ++ fn) varg))
          ktr_tgt0)
        (simg_ex_def.simg_ex_hang ps pt O I ktr_src0 ktr_tgt0 fn varg)
  | simg_ex_interact_normal ps pt ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg vret extr
      SIMrec IH =>
      exact SIM ps pt
        (ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I varg vret) extr)
        (ITree.bind
          (ITree.trigger (E := coreE) I (coreE.IO (O := O) (I := I) fn varg))
          ktr_src0)
        (ITree.bind
          (ITree.trigger (E := coreE) I
            (coreE.IO (O := O) (I := I) (prefix_io ++ fn) varg))
          ktr_tgt0)
        (simg_ex_def.simg_ex_interact_normal ps pt ps0 pt0 O I ktr_src0 ktr_tgt0
          fn varg vret extr IH)
  | simg_ex_interact_proph ps pt pt0 O I itr_src ktr_tgt0 fn varg vret extr
      SIMrec IH =>
      exact SIM ps pt
        (ExTr.interact (outinE.obs_io (prefix_proph ++ fn) O I varg vret) extr)
        itr_src
        (ITree.bind
          (ITree.trigger (E := coreE) I
            (coreE.IO (O := O) (I := I) (prefix_proph ++ fn) varg)) ktr_tgt0)
        (simg_ex_def.simg_ex_interact_proph ps pt pt0 O I itr_src ktr_tgt0
          fn varg vret extr IH)
  | simg_ex_tauR ps pt pt0 itr_src itr_tgt extr SIMrec IH =>
      exact SIM ps pt (ExTr.tau extr) itr_src (Tau itr_tgt)
        (simg_ex_def.simg_ex_tauR ps pt pt0 itr_src itr_tgt extr IH)
  | simg_ex_tauL ps pt ps0 extr itr_src itr_tgt SIMrec IH =>
      exact SIM ps pt extr (Tau itr_src) itr_tgt
        (simg_ex_def.simg_ex_tauL ps pt ps0 extr itr_src itr_tgt IH)
  | simg_ex_chooseR ps pt pt0 X x itr_src ktr_tgt0 extr SIMrec IH =>
      exact SIM ps pt (ExTr.choose X x extr) itr_src
        (ITree.bind (ITree.trigger (E := coreE) X (coreE.Choose X)) ktr_tgt0)
        (simg_ex_def.simg_ex_chooseR ps pt pt0 X x itr_src ktr_tgt0 extr IH)
  | simg_ex_chooseL ps pt ps0 X ktr_src0 itr_tgt extr x SIMrec IH =>
      exact SIM ps pt extr
        (ITree.bind (ITree.trigger (E := coreE) X (coreE.Choose X)) ktr_src0)
        itr_tgt
        (simg_ex_def.simg_ex_chooseL ps pt ps0 X ktr_src0 itr_tgt extr x IH)
  | simg_ex_takeR ps pt pt0 X itr_src ktr_tgt0 extr x SIMrec IH =>
      exact SIM ps pt (ExTr.take X extr) itr_src
        (ITree.bind (ITree.trigger (E := coreE) X (coreE.Take X)) ktr_tgt0)
        (simg_ex_def.simg_ex_takeR ps pt pt0 X itr_src ktr_tgt0 extr x IH)
  | simg_ex_takeL ps pt ps0 X ktr_src0 itr_tgt extr SIMrec IH =>
      exact SIM ps pt extr
        (ITree.bind (ITree.trigger (E := coreE) X (coreE.Take X)) ktr_src0)
        itr_tgt
        (simg_ex_def.simg_ex_takeL ps pt ps0 X ktr_src0 itr_tgt extr IH)
  | simg_ex_progress itr_src itr_tgt extr SIMrec =>
      exact SIM true true extr itr_src itr_tgt
        (simg_ex_def.simg_ex_progress itr_src itr_tgt extr SIMrec)

@[rocq_alias simg_ex]
def simg_ex : SimGExRel.{g} :=
  paco5 _simg_ex Bot5

@[rocq_alias simg_ex_mon]
theorem simg_ex_mon : monotone5 (@_simg_ex.{g}) := by
  intro ps pt extr itr_src itr_tgt r r' PR LE
  apply simg_ex_tarski r (_simg_ex r')
  · intro ps pt extr itr_src itr_tgt REL
    exact _simg_ex_intro ps pt extr itr_src itr_tgt
      (simg_ex_def_mon LE (fun _ _ _ _ _ h => h) ps pt extr itr_src itr_tgt REL)
  · exact PR

private theorem upaco_simg_ex_to_simg_ex
    {ps pt : Bool} {extr : ExTr.t.{g}} {itr_src itr_tgt : Beh.L.{g}} :
    upaco5 (@_simg_ex.{g}) Bot5 ps pt extr itr_src itr_tgt →
      simg_ex ps pt extr itr_src itr_tgt := by
  intro h
  cases h with
  | inl hp => exact hp
  | inr hb => exact False.elim hb

@[rocq_alias simg_ex_ind]
theorem simg_ex_ind (P : SimGExRel.{g})
    (SIM : simg_ex_def simg_ex (simg_ex ∩₅ P) <5= P) :
    simg_ex <5= P := by
  intro ps pt extr itr_src itr_tgt PR
  have hunfold :
      _simg_ex (upaco5 (@_simg_ex.{g}) Bot5) ps pt extr itr_src itr_tgt :=
    paco5_unfold (@_simg_ex.{g}) simg_ex_mon Bot5 ps pt extr itr_src itr_tgt PR
  let Q : SimGExRel.{g} :=
    fun ps pt extr itr_src itr_tgt =>
      simg_ex ps pt extr itr_src itr_tgt ∧ P ps pt extr itr_src itr_tgt
  have hQ : Q ps pt extr itr_src itr_tgt := by
    apply simg_ex_tarski (upaco5 (@_simg_ex.{g}) Bot5) Q
    · intro ps pt extr itr_src itr_tgt REL
      constructor
      · apply paco5_fold
        exact _simg_ex_intro ps pt extr itr_src itr_tgt
          (simg_ex_def_mon (fun _ _ _ _ _ h => h)
            (fun ps pt extr itr_src itr_tgt h =>
              paco5_unfold (@_simg_ex.{g}) simg_ex_mon Bot5
                ps pt extr itr_src itr_tgt h.1)
            ps pt extr itr_src itr_tgt REL)
      · apply SIM
        exact simg_ex_def_mon (fun _ _ _ _ _ h => upaco_simg_ex_to_simg_ex h)
          (fun _ _ _ _ _ h => h) ps pt extr itr_src itr_tgt REL
    · exact hunfold
  exact hQ.2

private theorem beh_of_itree_step_simg {t : Beh.L.{g}} {tr : Tr.t.{g}}
    (BEH : Beh.of_itree t tr) :
    Beh._of_itree (upaco2 Beh._of_itree Bot2) t tr := by
  exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2 t tr BEH

private theorem beh_paco_step_simg {r : Beh.L.{g} → Tr.t.{g} → Prop}
    {t : Beh.L.{g}} {tr : Tr.t.{g}}
    (BEH : paco2 Beh._of_itree r t tr) :
    Beh._of_itree (upaco2 Beh._of_itree r) t tr := by
  exact paco2_unfold Beh._of_itree Beh.of_itree_mon r t tr BEH

private theorem beh_of_itree_lift_simg {r : Beh.L.{g} → Tr.t.{g} → Prop}
    {t : Beh.L.{g}} {tr : Tr.t.{g}}
    (BEH : Beh.of_itree t tr) :
    paco2 Beh._of_itree r t tr :=
  paco2_mon Beh._of_itree t tr Bot2 r BEH (fun _ _ hbot => False.elim hbot)

private theorem of_itree_ret_simg {retv : Any.t.{g}} :
    Beh.of_itree (Ret (E := coreE.{g}) (R := Any.t.{g}) retv) (Tr.done retv) := by
  apply paco2_fold
  exact Beh._of_itree.sb_final retv

private theorem of_itree_hang_simg {O I : Type (g+1)} {fn : String} {arg : O}
    (k : I → Beh.L.{g}) :
    Beh.of_itree
      (ITree.bind
        (ITree.trigger (E := coreE.{g}) I
          (coreE.IO (O := O) (I := I) fn arg)) k)
      (Tr.hang (hangE.obs_hang fn O arg)) := by
  apply paco2_fold
  exact Beh._of_itree.sb_hang O I fn arg k

private theorem of_itree_tau_simg {t : Beh.L.{g}} {tr : Tr.t.{g}}
    (BEH : Beh.of_itree t tr) :
    Beh.of_itree (Tau t) tr := by
  apply paco2_fold
  exact Beh._of_itree.sb_tau t tr (beh_of_itree_step_simg BEH)

private theorem of_itree_tau_gen_simg {r : Beh.L.{g} → Tr.t.{g} → Prop}
    {t : Beh.L.{g}} {tr : Tr.t.{g}}
    (BEH : paco2 Beh._of_itree r t tr) :
    paco2 Beh._of_itree r (Tau t) tr := by
  apply paco2_fold
  exact Beh._of_itree.sb_tau t tr (beh_paco_step_simg BEH)

private theorem of_itree_choose_simg {X : Type (g+1)} {k : X → Beh.L.{g}}
    {tr : Tr.t.{g}} (x : X) (BEH : Beh.of_itree (k x) tr) :
    Beh.of_itree (chooseTreeEx X k) tr := by
  apply paco2_fold
  exact Beh._of_itree.sb_choose X k tr x (beh_of_itree_step_simg BEH)

private theorem of_itree_choose_gen_simg {r : Beh.L.{g} → Tr.t.{g} → Prop}
    {X : Type (g+1)} {k : X → Beh.L.{g}}
    {tr : Tr.t.{g}} (x : X) (BEH : paco2 Beh._of_itree r (k x) tr) :
    paco2 Beh._of_itree r (chooseTreeEx X k) tr := by
  apply paco2_fold
  exact Beh._of_itree.sb_choose X k tr x (beh_paco_step_simg BEH)

private theorem of_itree_take_simg {X : Type (g+1)} {k : X → Beh.L.{g}}
    {tr : Tr.t.{g}} (BEH : ∀ x : X, Beh.of_itree (k x) tr) :
    Beh.of_itree (takeTreeEx X k) tr := by
  apply paco2_fold
  exact Beh._of_itree.sb_take X k tr (fun x => beh_of_itree_step_simg (BEH x))

private theorem of_itree_take_gen_simg {r : Beh.L.{g} → Tr.t.{g} → Prop}
    {X : Type (g+1)} {k : X → Beh.L.{g}}
    {tr : Tr.t.{g}} (BEH : ∀ x : X, paco2 Beh._of_itree r (k x) tr) :
    paco2 Beh._of_itree r (takeTreeEx X k) tr := by
  apply paco2_fold
  exact Beh._of_itree.sb_take X k tr (fun x => beh_paco_step_simg (BEH x))

private theorem of_itree_interact_gen_simg {r : Beh.L.{g} → Tr.t.{g} → Prop}
    {O I : Type (g+1)} {fn : String} {arg : O} {rv : I}
    {tr : Tr.t.{g}} (k : I → Beh.L.{g})
    (TAIL : r (k rv) tr) :
    paco2 Beh._of_itree r
      (ITree.bind
        (ITree.trigger (E := coreE.{g}) I
          (coreE.IO (O := O) (I := I) fn arg)) k)
      (Tr.interact (outinE.obs_io fn O I arg rv) tr) := by
  apply paco2_fold
  exact Beh._of_itree.sb_interact O I fn arg rv tr k (Or.inr TAIL)

private theorem of_itree_abort_gen_simg {r : Beh.L.{g} → Tr.t.{g} → Prop}
    (t : Beh.L.{g}) :
    paco2 Beh._of_itree r t Tr.abort := by
  apply paco2_fold
  exact Beh._of_itree.sb_abort t

private theorem state_spin_paco_step_simg {r : Beh.L.{g} → Prop}
    {t : Beh.L.{g}} (SPIN : paco1 Beh._state_spin r t) :
    Beh._state_spin (upaco1 Beh._state_spin r) t := by
  exact paco1_unfold Beh._state_spin Beh.state_spin_mon r t SPIN

private theorem state_spin_tau_gen_simg {r : Beh.L.{g} → Prop}
    {t : Beh.L.{g}} (SPIN : paco1 Beh._state_spin r t) :
    paco1 Beh._state_spin r (Tau t) := by
  apply paco1_fold
  exact Beh._state_spin.state_spin_tau t (Or.inl SPIN)

private theorem state_spin_choose_gen_simg {r : Beh.L.{g} → Prop}
    {X : Type (g+1)} {k : X → Beh.L.{g}}
    (x : X) (SPIN : paco1 Beh._state_spin r (k x)) :
    paco1 Beh._state_spin r
      (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) k) := by
  apply paco1_fold
  exact Beh._state_spin.state_spin_choose X k ⟨x, Or.inl SPIN⟩

private theorem state_spin_take_gen_simg {r : Beh.L.{g} → Prop}
    {X : Type (g+1)} {k : X → Beh.L.{g}}
    (SPIN : ∀ x : X, paco1 Beh._state_spin r (k x)) :
    paco1 Beh._state_spin r
      (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Take X)) k) := by
  apply paco1_fold
  exact Beh._state_spin.state_spin_take X k (fun x => Or.inl (SPIN x))

private theorem state_spin_tau_base_simg {r : Beh.L.{g} → Prop}
    {t : Beh.L.{g}} (SPIN : r t) :
    paco1 Beh._state_spin r (Tau t) := by
  apply paco1_fold
  exact Beh._state_spin.state_spin_tau t (Or.inr SPIN)

private theorem state_spin_choose_base_simg {r : Beh.L.{g} → Prop}
    {X : Type (g+1)} {k : X → Beh.L.{g}}
    (x : X) (SPIN : r (k x)) :
    paco1 Beh._state_spin r
      (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) k) := by
  apply paco1_fold
  exact Beh._state_spin.state_spin_choose X k ⟨x, Or.inr SPIN⟩

private theorem state_spin_take_base_simg {r : Beh.L.{g} → Prop}
    {X : Type (g+1)} {k : X → Beh.L.{g}}
    (SPIN : ∀ x : X, r (k x)) :
    paco1 Beh._state_spin r
      (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Take X)) k) := by
  apply paco1_fold
  exact Beh._state_spin.state_spin_take X k (fun x => Or.inr (SPIN x))

private theorem extr_done_inj_simg {retv retv' : Any.t.{g}}
    (h : ExTr.done retv = ExTr.done retv') :
    retv = retv' := by
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.done ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst
  apply ExTr._op.noConfusion (P := retv = retv') hfst
  intro hret
  exact hret

private theorem extr_abort_ne_done_simg {retv : Any.t.{g}} :
    ExTr.abort ≠ ExTr.done retv := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.abort ExTr.done ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_hang_ne_done_simg {O : Type (g+1)} {fn : String} {args : O}
    {retv : Any.t.{g}} :
    ExTr.hang (hangE.obs_hang fn O args) ≠ ExTr.done retv := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.hang ExTr.done ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_interact_ne_done_simg {O I : Type (g+1)}
    {fn : String} {args : O} {rv : I} {extr : ExTr.t.{g}} {retv : Any.t.{g}} :
    ExTr.interact (outinE.obs_io fn O I args rv) extr ≠ ExTr.done retv := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.interact ExTr.done ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_tau_ne_done_simg {extr : ExTr.t.{g}} {retv : Any.t.{g}} :
    ExTr.tau extr ≠ ExTr.done retv := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.tau ExTr.done ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_choose_ne_done_simg {X : Type (g+1)} {x : X}
    {extr : ExTr.t.{g}} {retv : Any.t.{g}} :
    ExTr.choose X x extr ≠ ExTr.done retv := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.choose ExTr.done ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_take_ne_done_simg {X : Type (g+1)} {extr : ExTr.t.{g}}
    {retv : Any.t.{g}} :
    ExTr.take X extr ≠ ExTr.done retv := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.take ExTr.done ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem prefix_proph_ne_prefix_io_adequacy_simg (fn fn0 : String) :
    prefix_proph ++ fn ≠ prefix_io ++ fn0 := by
  intro h
  have hd := congrArg String.toList h
  unfold prefix_proph prefix_io at hd
  simp at hd

private theorem outinE_normal_ne_proph_simg
    {O0 I0 O I : Type (g+1)} {fn0 fn : String}
    {arg0 : O0} {rv0 : I0} {arg : O} {rv : I} :
    outinE.obs_io (prefix_io ++ fn0) O0 I0 arg0 rv0 ≠
      outinE.obs_io (prefix_proph ++ fn) O I arg rv := by
  intro h
  apply outinE.noConfusion (P := False) h
  intro hfn _ _ _ _
  exact prefix_proph_ne_prefix_io_adequacy_simg fn fn0 hfn.symm

private theorem outinE_proph_ne_normal_simg
    {O0 I0 O I : Type (g+1)} {fn0 fn : String}
    {arg0 : O0} {rv0 : I0} {arg : O} {rv : I} :
    outinE.obs_io (prefix_proph ++ fn0) O0 I0 arg0 rv0 ≠
      outinE.obs_io (prefix_io ++ fn) O I arg rv := by
  intro h
  exact outinE_normal_ne_proph_simg h.symm

private theorem extr_abort_ne_hang_simg {e : hangE.{g}} :
    ExTr.abort ≠ ExTr.hang e := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.abort ExTr.hang ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_abort_ne_interact_simg {hd : outinE.{g}} {extr : ExTr.t.{g}} :
    ExTr.abort ≠ ExTr.interact hd extr := by
  intro h
  have hdEq := congrArg PFunctor.M.dest h
  unfold ExTr.abort ExTr.interact ExCoU.cfold ExCoU.toObj at hdEq
  have hfst := congrArg Sigma.fst hdEq
  simp at hfst

private theorem extr_abort_ne_tau_simg {extr : ExTr.t.{g}} :
    ExTr.abort ≠ ExTr.tau extr := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.abort ExTr.tau ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_abort_ne_choose_simg {X : Type (g+1)} {x : X}
    {extr : ExTr.t.{g}} :
    ExTr.abort ≠ ExTr.choose X x extr := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.abort ExTr.choose ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_abort_ne_take_simg {X : Type (g+1)} {extr : ExTr.t.{g}} :
    ExTr.abort ≠ ExTr.take X extr := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.abort ExTr.take ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_hang_ne_interact_simg {e : hangE.{g}} {hd : outinE.{g}}
    {extr : ExTr.t.{g}} :
    ExTr.hang e ≠ ExTr.interact hd extr := by
  intro h
  have hdEq := congrArg PFunctor.M.dest h
  unfold ExTr.hang ExTr.interact ExCoU.cfold ExCoU.toObj at hdEq
  have hfst := congrArg Sigma.fst hdEq
  simp at hfst

private theorem extr_hang_ne_tau_simg {e : hangE.{g}} {extr : ExTr.t.{g}} :
    ExTr.hang e ≠ ExTr.tau extr := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.hang ExTr.tau ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_hang_ne_choose_simg {e : hangE.{g}} {X : Type (g+1)}
    {x : X} {extr : ExTr.t.{g}} :
    ExTr.hang e ≠ ExTr.choose X x extr := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.hang ExTr.choose ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_hang_ne_take_simg {e : hangE.{g}} {X : Type (g+1)}
    {extr : ExTr.t.{g}} :
    ExTr.hang e ≠ ExTr.take X extr := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.hang ExTr.take ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_interact_ne_tau_simg {hd : outinE.{g}} {extr extr' : ExTr.t.{g}} :
    ExTr.interact hd extr ≠ ExTr.tau extr' := by
  intro h
  have hdEq := congrArg PFunctor.M.dest h
  unfold ExTr.interact ExTr.tau ExCoU.cfold ExCoU.toObj at hdEq
  have hfst := congrArg Sigma.fst hdEq
  simp at hfst

private theorem extr_interact_ne_choose_simg {hd : outinE.{g}} {extr extr' : ExTr.t.{g}}
    {X : Type (g+1)} {x : X} :
    ExTr.interact hd extr ≠ ExTr.choose X x extr' := by
  intro h
  have hdEq := congrArg PFunctor.M.dest h
  unfold ExTr.interact ExTr.choose ExCoU.cfold ExCoU.toObj at hdEq
  have hfst := congrArg Sigma.fst hdEq
  simp at hfst

private theorem extr_interact_ne_take_simg {hd : outinE.{g}} {extr extr' : ExTr.t.{g}}
    {X : Type (g+1)} :
    ExTr.interact hd extr ≠ ExTr.take X extr' := by
  intro h
  have hdEq := congrArg PFunctor.M.dest h
  unfold ExTr.interact ExTr.take ExCoU.cfold ExCoU.toObj at hdEq
  have hfst := congrArg Sigma.fst hdEq
  simp at hfst

private theorem extr_tau_ne_choose_simg {extr extr' : ExTr.t.{g}}
    {X : Type (g+1)} {x : X} :
    ExTr.tau extr ≠ ExTr.choose X x extr' := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.tau ExTr.choose ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_tau_ne_take_simg {extr extr' : ExTr.t.{g}}
    {X : Type (g+1)} :
    ExTr.tau extr ≠ ExTr.take X extr' := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.tau ExTr.take ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_choose_ne_take_simg {X : Type (g+1)} {x : X}
    {extr extr' : ExTr.t.{g}} {Y : Type (g+1)} :
    ExTr.choose X x extr ≠ ExTr.take Y extr' := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.choose ExTr.take ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_hang_elim_simg {e e' : hangE.{g}} {P : Prop}
    (h : ExTr.hang e = ExTr.hang e') (K : e = e' → P) : P := by
  have hobj := by
    unfold ExTr.hang ExCoU.cfold ExCoU.toObj at h
    exact PFunctor.M.mk_inj h
  change ((⟨ExTr._op._hang e, ExTr.void_recT⟩ :
      Sigma (fun sh : ExTr._op.{g} => ExTr._deg sh → ExTr.t.{g})) =
    (⟨ExTr._op._hang e', ExTr.void_recT⟩ :
      Sigma (fun sh : ExTr._op.{g} => ExTr._deg sh → ExTr.t.{g}))) at hobj
  have he := congrArg Sigma.fst hobj
  simp at he
  exact K he

private theorem extr_interact_elim_simg
    {hd hd' : outinE.{g}} {extr extr' : ExTr.t.{g}} {P : Prop}
    (h : ExTr.interact hd extr = ExTr.interact hd' extr')
    (K : hd = hd' → extr = extr' → P) : P := by
  have hobj := by
    unfold ExTr.interact ExCoU.cfold ExCoU.toObj at h
    exact PFunctor.M.mk_inj h
  change ((⟨ExTr._op._interact hd,
      fun _ : ExTr._deg (ExTr._op._interact hd) => extr⟩ :
      Sigma (fun sh : ExTr._op.{g} => ExTr._deg sh → ExTr.t.{g})) =
    (⟨ExTr._op._interact hd',
      fun _ : ExTr._deg (ExTr._op._interact hd') => extr'⟩ :
      Sigma (fun sh : ExTr._op.{g} => ExTr._deg sh → ExTr.t.{g}))) at hobj
  have hhd := congrArg Sigma.fst hobj
  simp at hhd
  cases hhd
  rw [Sigma.ext_iff] at hobj
  rcases hobj with ⟨_, hsnd⟩
  have hfun : (fun _ : PUnit.{g+3} => extr) =
      (fun _ : PUnit.{g+3} => extr') := heq_iff_eq.mp hsnd
  exact K rfl (congrFun hfun PUnit.unit)

private theorem extr_tau_elim_simg
    {extr extr' : ExTr.t.{g}} {P : Prop}
    (h : ExTr.tau extr = ExTr.tau extr')
    (K : extr = extr' → P) : P := by
  have hobj := by
    unfold ExTr.tau ExCoU.cfold ExCoU.toObj at h
    exact PFunctor.M.mk_inj h
  change ((⟨ExTr._op._tau,
      fun _ : ExTr._deg (ExTr._op._tau : ExTr._op.{g}) => extr⟩ :
      Sigma (fun sh : ExTr._op.{g} => ExTr._deg sh → ExTr.t.{g})) =
    (⟨ExTr._op._tau,
      fun _ : ExTr._deg (ExTr._op._tau : ExTr._op.{g}) => extr'⟩ :
      Sigma (fun sh : ExTr._op.{g} => ExTr._deg sh → ExTr.t.{g}))) at hobj
  rw [Sigma.ext_iff] at hobj
  rcases hobj with ⟨_, hsnd⟩
  have hfun : (fun _ : PUnit.{g+3} => extr) =
      (fun _ : PUnit.{g+3} => extr') := heq_iff_eq.mp hsnd
  exact K (congrFun hfun PUnit.unit)

private theorem extr_choose_elim_simg
    {X X' : Type (g+1)} {x : X} {x' : X'} {extr extr' : ExTr.t.{g}}
    {P : Prop}
    (h : ExTr.choose X x extr = ExTr.choose X' x' extr')
    (K : ∀ (hX : X = X'), HEq x x' → extr = extr' → P) : P := by
  have hobj := by
    unfold ExTr.choose ExCoU.cfold ExCoU.toObj at h
    exact PFunctor.M.mk_inj h
  change ((⟨ExTr._op._choose X x,
      fun _ : ExTr._deg (ExTr._op._choose X x) => extr⟩ :
      Sigma (fun sh : ExTr._op.{g} => ExTr._deg sh → ExTr.t.{g})) =
    (⟨ExTr._op._choose X' x',
      fun _ : ExTr._deg (ExTr._op._choose X' x') => extr'⟩ :
      Sigma (fun sh : ExTr._op.{g} => ExTr._deg sh → ExTr.t.{g}))) at hobj
  have hop := congrArg Sigma.fst hobj
  simp at hop
  rcases hop with ⟨hX, hx⟩
  cases hX
  have hxEq : x = x' := eq_of_heq hx
  cases hxEq
  rw [Sigma.ext_iff] at hobj
  rcases hobj with ⟨_, hsnd⟩
  have hfun : (fun _ : PUnit.{g+3} => extr) =
      (fun _ : PUnit.{g+3} => extr') := heq_iff_eq.mp hsnd
  exact K rfl HEq.rfl (congrFun hfun PUnit.unit)

private theorem extr_take_elim_simg
    {X X' : Type (g+1)} {extr extr' : ExTr.t.{g}} {P : Prop}
    (h : ExTr.take X extr = ExTr.take X' extr')
    (K : X = X' → extr = extr' → P) : P := by
  have hobj := by
    unfold ExTr.take ExCoU.cfold ExCoU.toObj at h
    exact PFunctor.M.mk_inj h
  change ((⟨ExTr._op._take X,
      fun _ : ExTr._deg (ExTr._op._take X) => extr⟩ :
      Sigma (fun sh : ExTr._op.{g} => ExTr._deg sh → ExTr.t.{g})) =
    (⟨ExTr._op._take X',
      fun _ : ExTr._deg (ExTr._op._take X') => extr'⟩ :
      Sigma (fun sh : ExTr._op.{g} => ExTr._deg sh → ExTr.t.{g}))) at hobj
  have hX := congrArg Sigma.fst hobj
  simp at hX
  cases hX
  rw [Sigma.ext_iff] at hobj
  rcases hobj with ⟨_, hsnd⟩
  have hfun : (fun _ : PUnit.{g+3} => extr) =
      (fun _ : PUnit.{g+3} => extr') := heq_iff_eq.mp hsnd
  exact K rfl (congrFun hfun PUnit.unit)

private theorem of_itree_hang_of_eq_simg
    {O J I : Type (g+1)} {fn0 fn : String} {varg : O} {i : I}
    (ktr_src0 : J → Beh.L.{g})
    (EQ : ExTr.hang (hangE.obs_hang (prefix_io ++ fn0) O varg) =
      ExTr.hang (hangE.obs_hang (prefix_io ++ fn) I i)) :
    Beh.of_itree
      (ITree.bind
        (ITree.trigger (E := coreE.{g}) J
          (coreE.IO (O := O) (I := J) fn0 varg)) ktr_src0)
      (Tr.hang (hangE.obs_hang fn I i)) := by
  apply extr_hang_elim_simg EQ
  intro he
  apply hangE.noConfusion
    (P := Beh.of_itree
      (ITree.bind
        (ITree.trigger (E := coreE.{g}) J
          (coreE.IO (O := O) (I := J) fn0 varg)) ktr_src0)
      (Tr.hang (hangE.obs_hang fn I i))) he
  intro hfn hI harg
  cases hI
  have hfn' : fn0 = fn := by
    unfold prefix_io at hfn
    simp at hfn
    exact hfn
  cases hfn'
  cases harg
  exact of_itree_hang_simg ktr_src0

private theorem of_itree_interact_normal_of_eq_simg
    {r : Beh.L.{g} → Tr.t.{g} → Prop}
    {O0 I0 O I : Type (g+1)} {fn0 fn : String}
    {arg0 : O0} {rv0 : I0} {arg : O} {rv : I}
    {extr0 extr : ExTr.t.{g}} {tr : Tr.t.{g}}
    (ktr_src0 : I0 → Beh.L.{g})
    (EQ : ExTr.interact (outinE.obs_io (prefix_io ++ fn0) O0 I0 arg0 rv0) extr0 =
      ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg rv) extr)
    (TAIL : extr0 = extr → r (ktr_src0 rv0) tr) :
    paco2 Beh._of_itree r
      (ITree.bind
        (ITree.trigger (E := coreE.{g}) I0
          (coreE.IO (O := O0) (I := I0) fn0 arg0)) ktr_src0)
      (Tr.interact (outinE.obs_io fn O I arg rv) tr) := by
  apply extr_interact_elim_simg EQ
  intro hhd htail
  apply outinE.noConfusion
    (P := paco2 Beh._of_itree r
      (ITree.bind
        (ITree.trigger (E := coreE.{g}) I0
          (coreE.IO (O := O0) (I := I0) fn0 arg0)) ktr_src0)
      (Tr.interact (outinE.obs_io fn O I arg rv) tr)) hhd
  intro hfn hO hI harg hrv
  cases hO
  cases hI
  have hfn' : fn0 = fn := by
    unfold prefix_io at hfn
    simp at hfn
    exact hfn
  cases hfn'
  cases harg
  have hrv' : rv0 = rv := eq_of_heq hrv
  cases hrv'
  exact of_itree_interact_gen_simg ktr_src0 (TAIL htail)

@[rocq_alias simg_ex_adequacy_ret_aux]
theorem simg_ex_adequacy_ret_aux
    (pt' : Bool) (retv : Any.t.{g})
    (PRE : ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
      pt' = true ∧ pt = false →
      simg_ex ps pt (ExTr.done retv) itr_src itr_tgt →
      Beh.of_itree itr_src (Tr.done retv))
    (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (LE : pt = true → pt' = true)
    (SIM : simg_ex ps pt (ExTr.done retv) itr_src itr_tgt) :
    Beh.of_itree itr_src (Tr.done retv) := by
  let P : SimGExRel.{g} := fun ps pt extr itr_src itr_tgt =>
    (pt = true → pt' = true) →
    extr = ExTr.done retv →
    Beh.of_itree itr_src (Tr.done retv)
  have HP : simg_ex <5= P := by
    apply simg_ex_ind P
    intro ps pt extr itr_src itr_tgt STEP LE' EQ
    cases STEP with
    | simg_ex_ret ps0 pt0 retv0 =>
        have Hret : retv0 = retv := extr_done_inj_simg EQ
        simpa [← Hret] using (of_itree_ret_simg (retv := retv0))
    | simg_ex_abort ps0 pt0 itr_src0 itr_tgt0 =>
        exact False.elim (extr_abort_ne_done_simg EQ)
    | simg_ex_hang ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg =>
        exact False.elim (extr_hang_ne_done_simg EQ)
    | simg_ex_interact_normal ps0 pt0 ps1 pt1 O I ktr_src0 ktr_tgt0 fn varg vret
        extr0 SIM0 =>
        exact False.elim (extr_interact_ne_done_simg EQ)
    | simg_ex_interact_proph ps0 pt0 pt1 O I itr_src0 ktr_tgt0 fn varg vret
        extr0 SIM0 =>
        exact False.elim (extr_interact_ne_done_simg EQ)
    | simg_ex_tauR ps0 pt0 pt1 itr_src0 itr_tgt0 extr0 SIM0 =>
        exact False.elim (extr_tau_ne_done_simg EQ)
    | simg_ex_tauL ps0 pt0 ps1 extr0 itr_src0 itr_tgt0 SIM0 =>
        exact of_itree_tau_simg (SIM0.2 LE' EQ)
    | simg_ex_chooseR ps0 pt0 pt1 X x itr_src0 ktr_tgt0 extr0 SIM0 =>
        exact False.elim (extr_choose_ne_done_simg EQ)
    | simg_ex_chooseL ps0 pt0 ps1 X ktr_src0 itr_tgt0 extr0 x SIM0 =>
        exact of_itree_choose_simg x (SIM0.2 LE' EQ)
    | simg_ex_takeR ps0 pt0 pt1 X itr_src0 ktr_tgt0 extr0 x SIM0 =>
        exact False.elim (extr_take_ne_done_simg EQ)
    | simg_ex_takeL ps0 pt0 ps1 X ktr_src0 itr_tgt0 extr0 SIM0 =>
        exact of_itree_take_simg (fun x => (SIM0 x).2 LE' EQ)
    | simg_ex_progress itr_src0 itr_tgt0 extr0 SIM0 =>
        exact PRE false false itr_src itr_tgt ⟨LE' rfl, rfl⟩
          (by simpa [EQ] using SIM0)
  exact HP ps pt (ExTr.done retv) itr_src itr_tgt SIM LE rfl

@[rocq_alias simg_ex_adequacy_ret]
theorem simg_ex_adequacy_ret
    (retv : Any.t.{g}) (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (SIM : simg_ex ps pt (ExTr.done retv) itr_src itr_tgt) :
    Beh.of_itree itr_src (Tr.done retv) := by
  exact simg_ex_adequacy_ret_aux pt retv
    (fun ps0 pt0 itr_src0 itr_tgt0 LE0 SIM0 => by
      rcases LE0 with ⟨Hpt, Hfalse⟩
      subst pt0
      exact simg_ex_adequacy_ret_aux false retv
        (fun ps1 pt1 itr_src1 itr_tgt1 LE1 SIM1 => by
          rcases LE1 with ⟨Hbad, Hfalse1⟩
          cases Hbad)
        ps0 false itr_src0 itr_tgt0
        (by
          intro h
          cases h)
        SIM0)
    ps pt itr_src itr_tgt
    (fun h => h)
    SIM

-- No target step produces error. Only source steps and progress remain
-- until an empty Take admits the trace.
@[rocq_alias simg_ex_adequacy_error_aux]
theorem simg_ex_adequacy_error_aux
    (pt' : Bool)
    (PRE : ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
      pt' = true ∧ pt = false →
      simg_ex ps pt ExTr.error itr_src itr_tgt →
      Beh.of_itree itr_src Tr.error)
    (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (LE : pt = true → pt' = true)
    (SIM : simg_ex ps pt ExTr.error itr_src itr_tgt) :
    Beh.of_itree itr_src Tr.error := by
  let P : SimGExRel.{g} := fun ps pt extr itr_src itr_tgt =>
    (pt = true → pt' = true) →
    extr = ExTr.error →
    Beh.of_itree itr_src Tr.error
  have HP : simg_ex <5= P := by
    apply simg_ex_ind P
    intro ps pt extr itr_src itr_tgt STEP LE' EQ
    cases STEP with
    | simg_ex_ret ps0 pt0 retv0 =>
        exact False.elim (ExTr.done_ne_error EQ)
    | simg_ex_abort ps0 pt0 itr_src0 itr_tgt0 =>
        exact False.elim (ExTr.abort_ne_error EQ)
    | simg_ex_hang ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg =>
        exact False.elim (ExTr.hang_ne_error EQ)
    | simg_ex_interact_normal ps0 pt0 ps1 pt1 O I ktr_src0 ktr_tgt0 fn varg vret
        extr0 SIM0 =>
        exact False.elim (ExTr.interact_ne_error EQ)
    | simg_ex_interact_proph ps0 pt0 pt1 O I itr_src0 ktr_tgt0 fn varg vret
        extr0 SIM0 =>
        exact False.elim (ExTr.interact_ne_error EQ)
    | simg_ex_tauR ps0 pt0 pt1 itr_src0 itr_tgt0 extr0 SIM0 =>
        exact False.elim (ExTr.tau_ne_error EQ)
    | simg_ex_tauL ps0 pt0 ps1 extr0 itr_src0 itr_tgt0 SIM0 =>
        exact of_itree_tau_simg (SIM0.2 LE' EQ)
    | simg_ex_chooseR ps0 pt0 pt1 X x itr_src0 ktr_tgt0 extr0 SIM0 =>
        exact False.elim (ExTr.choose_ne_error EQ)
    | simg_ex_chooseL ps0 pt0 ps1 X ktr_src0 itr_tgt0 extr0 x SIM0 =>
        exact of_itree_choose_simg x (SIM0.2 LE' EQ)
    | simg_ex_takeR ps0 pt0 pt1 X itr_src0 ktr_tgt0 extr0 x SIM0 =>
        exact False.elim (ExTr.take_ne_error EQ)
    | simg_ex_takeL ps0 pt0 ps1 X ktr_src0 itr_tgt0 extr0 SIM0 =>
        exact of_itree_take_simg (fun x => (SIM0 x).2 LE' EQ)
    | simg_ex_progress itr_src0 itr_tgt0 extr0 SIM0 =>
        exact PRE false false itr_src itr_tgt ⟨LE' rfl, rfl⟩
          (by simpa [EQ] using SIM0)
  exact HP ps pt ExTr.error itr_src itr_tgt SIM LE rfl

@[rocq_alias simg_ex_adequacy_error]
theorem simg_ex_adequacy_error
    (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (SIM : simg_ex ps pt ExTr.error itr_src itr_tgt) :
    Beh.of_itree itr_src Tr.error := by
  exact simg_ex_adequacy_error_aux pt
    (fun ps0 pt0 itr_src0 itr_tgt0 LE0 SIM0 => by
      rcases LE0 with ⟨Hpt, Hfalse⟩
      subst pt0
      exact simg_ex_adequacy_error_aux false
        (fun ps1 pt1 itr_src1 itr_tgt1 LE1 SIM1 => by
          rcases LE1 with ⟨Hbad, Hfalse1⟩
          cases Hbad)
        ps0 false itr_src0 itr_tgt0
        (by
          intro h
          cases h)
        SIM0)
    ps pt itr_src itr_tgt
    (fun h => h)
    SIM

@[rocq_alias simg_ex_adequacy_hang_aux]
theorem simg_ex_adequacy_hang_aux
    (pt' : Bool) (fn : String) (I : Type (g+1)) (i : I)
    (PRE : ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
      pt' = true ∧ pt = false →
      simg_ex ps pt (ExTr.hang (hangE.obs_hang (prefix_io ++ fn) I i))
        itr_src itr_tgt →
      Beh.of_itree itr_src (Tr.hang (hangE.obs_hang fn I i)))
    (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (LE : pt = true → pt' = true)
    (SIM : simg_ex ps pt (ExTr.hang (hangE.obs_hang (prefix_io ++ fn) I i))
      itr_src itr_tgt) :
    Beh.of_itree itr_src (Tr.hang (hangE.obs_hang fn I i)) := by
  let P : SimGExRel.{g} := fun ps pt extr itr_src itr_tgt =>
    (pt = true → pt' = true) →
    extr = ExTr.hang (hangE.obs_hang (prefix_io ++ fn) I i) →
    Beh.of_itree itr_src (Tr.hang (hangE.obs_hang fn I i))
  have HP : simg_ex <5= P := by
    apply simg_ex_ind P
    intro ps pt extr itr_src itr_tgt STEP LE' EQ
    cases STEP with
    | simg_ex_ret ps0 pt0 retv0 =>
        exact False.elim (extr_hang_ne_done_simg EQ.symm)
    | simg_ex_abort ps0 pt0 itr_src0 itr_tgt0 =>
        exact False.elim (extr_abort_ne_hang_simg EQ)
    | simg_ex_hang ps0 pt0 O J ktr_src0 ktr_tgt0 fn0 varg =>
        exact of_itree_hang_of_eq_simg ktr_src0 EQ
    | simg_ex_interact_normal ps0 pt0 ps1 pt1 O J ktr_src0 ktr_tgt0 fn0 varg vret
        extr0 SIM0 =>
        exact False.elim (extr_hang_ne_interact_simg EQ.symm)
    | simg_ex_interact_proph ps0 pt0 pt1 O J itr_src0 ktr_tgt0 fn0 varg vret
        extr0 SIM0 =>
        exact False.elim (extr_hang_ne_interact_simg EQ.symm)
    | simg_ex_tauR ps0 pt0 pt1 itr_src0 itr_tgt0 extr0 SIM0 =>
        exact False.elim (extr_hang_ne_tau_simg EQ.symm)
    | simg_ex_tauL ps0 pt0 ps1 extr0 itr_src0 itr_tgt0 SIM0 =>
        exact of_itree_tau_simg (SIM0.2 LE' EQ)
    | simg_ex_chooseR ps0 pt0 pt1 X x itr_src0 ktr_tgt0 extr0 SIM0 =>
        exact False.elim (extr_hang_ne_choose_simg EQ.symm)
    | simg_ex_chooseL ps0 pt0 ps1 X ktr_src0 itr_tgt0 extr0 x SIM0 =>
        exact of_itree_choose_simg x (SIM0.2 LE' EQ)
    | simg_ex_takeR ps0 pt0 pt1 X itr_src0 ktr_tgt0 extr0 x SIM0 =>
        exact False.elim (extr_hang_ne_take_simg EQ.symm)
    | simg_ex_takeL ps0 pt0 ps1 X ktr_src0 itr_tgt0 extr0 SIM0 =>
        exact of_itree_take_simg (fun x => (SIM0 x).2 LE' EQ)
    | simg_ex_progress itr_src0 itr_tgt0 extr0 SIM0 =>
        exact PRE false false itr_src itr_tgt ⟨LE' rfl, rfl⟩
          (by simpa [EQ] using SIM0)
  exact HP ps pt (ExTr.hang (hangE.obs_hang (prefix_io ++ fn) I i))
    itr_src itr_tgt SIM LE rfl

@[rocq_alias simg_ex_adequacy_hang]
theorem simg_ex_adequacy_hang
    (fn : String) (I : Type (g+1)) (i : I)
    (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (SIM : simg_ex ps pt (ExTr.hang (hangE.obs_hang (prefix_io ++ fn) I i))
      itr_src itr_tgt) :
    Beh.of_itree itr_src (Tr.hang (hangE.obs_hang fn I i)) := by
  exact simg_ex_adequacy_hang_aux pt fn I i
    (fun ps0 pt0 itr_src0 itr_tgt0 LE0 SIM0 => by
      rcases LE0 with ⟨Hpt, Hfalse⟩
      subst pt0
      exact simg_ex_adequacy_hang_aux false fn I i
        (fun ps1 pt1 itr_src1 itr_tgt1 LE1 SIM1 => by
          rcases LE1 with ⟨Hbad, Hfalse1⟩
          cases Hbad)
        ps0 false itr_src0 itr_tgt0
        (by
          intro h
          cases h)
        SIM0)
    ps pt itr_src itr_tgt
    (fun h => h)
    SIM

@[rocq_alias simg_ex_adequacy_interact_normal_aux]
theorem simg_ex_adequacy_interact_normal_aux
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (pt' : Bool) (fn : String) (O I : Type (g+1)) (arg : O) (rv : I)
    (tr : Tr.t.{g}) (extr : ExTr.t.{g})
    (CIH : ∀ ps pt extr tr itr_src itr_tgt,
      tr_extr_relation tr extr →
      simg_ex ps pt extr itr_src itr_tgt →
      r itr_src tr)
    (PRE : ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
      pt' = true ∧ pt = false →
      simg_ex ps pt
        (ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg rv) extr)
        itr_src itr_tgt →
      paco2 Beh._of_itree r itr_src
        (Tr.interact (outinE.obs_io fn O I arg rv) tr))
    (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (TL : tr_extr_relation tr extr)
    (LE : pt = true → pt' = true)
    (SIM : simg_ex ps pt
      (ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg rv) extr)
      itr_src itr_tgt) :
    paco2 Beh._of_itree r itr_src
      (Tr.interact (outinE.obs_io fn O I arg rv) tr) := by
  let P : SimGExRel.{g} := fun ps pt extr' itr_src itr_tgt =>
    (pt = true → pt' = true) →
    extr' = ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg rv) extr →
    paco2 Beh._of_itree r itr_src
      (Tr.interact (outinE.obs_io fn O I arg rv) tr)
  have HP : simg_ex <5= P := by
    apply simg_ex_ind P
    intro ps pt extr' itr_src itr_tgt STEP LE' EQ
    cases STEP with
    | simg_ex_ret ps0 pt0 retv0 =>
        exact False.elim (extr_interact_ne_done_simg EQ.symm)
    | simg_ex_abort ps0 pt0 itr_src0 itr_tgt0 =>
        exact False.elim (extr_abort_ne_interact_simg EQ)
    | simg_ex_hang ps0 pt0 O0 I0 ktr_src0 ktr_tgt0 fn0 varg =>
        exact False.elim (extr_hang_ne_interact_simg EQ)
    | simg_ex_interact_normal ps0 pt0 ps1 pt1 O0 I0 ktr_src0 ktr_tgt0 fn0 varg vret
        extr0 SIM0 =>
        exact of_itree_interact_normal_of_eq_simg ktr_src0 EQ
          (fun htail =>
            CIH ps1 pt1 extr tr (ktr_src0 vret) (ktr_tgt0 vret) TL
              (by
                cases htail
                exact SIM0.1))
    | simg_ex_interact_proph ps0 pt0 pt1 O0 I0 itr_src0 ktr_tgt0 fn0 varg vret
        extr0 SIM0 =>
        apply extr_interact_elim_simg EQ
        intro hhd _
        exact False.elim (outinE_proph_ne_normal_simg hhd)
    | simg_ex_tauR ps0 pt0 pt1 itr_src0 itr_tgt0 extr0 SIM0 =>
        exact False.elim (extr_interact_ne_tau_simg EQ.symm)
    | simg_ex_tauL ps0 pt0 ps1 extr0 itr_src0 itr_tgt0 SIM0 =>
        exact of_itree_tau_gen_simg (SIM0.2 LE' EQ)
    | simg_ex_chooseR ps0 pt0 pt1 X x itr_src0 ktr_tgt0 extr0 SIM0 =>
        exact False.elim (extr_interact_ne_choose_simg EQ.symm)
    | simg_ex_chooseL ps0 pt0 ps1 X ktr_src0 itr_tgt0 extr0 x SIM0 =>
        exact of_itree_choose_gen_simg x (SIM0.2 LE' EQ)
    | simg_ex_takeR ps0 pt0 pt1 X itr_src0 ktr_tgt0 extr0 x SIM0 =>
        exact False.elim (extr_interact_ne_take_simg EQ.symm)
    | simg_ex_takeL ps0 pt0 ps1 X ktr_src0 itr_tgt0 extr0 SIM0 =>
        exact of_itree_take_gen_simg (fun x => (SIM0 x).2 LE' EQ)
    | simg_ex_progress itr_src0 itr_tgt0 extr0 SIM0 =>
        exact PRE false false itr_src itr_tgt ⟨LE' rfl, rfl⟩
          (by simpa [EQ] using SIM0)
  exact HP ps pt
    (ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg rv) extr)
    itr_src itr_tgt SIM LE rfl

@[rocq_alias simg_ex_adequacy_interact_normal]
theorem simg_ex_adequacy_interact_normal
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (fn : String) (O I : Type (g+1)) (arg : O) (rv : I)
    (tr : Tr.t.{g}) (extr : ExTr.t.{g})
    (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (CIH : ∀ ps pt extr tr itr_src itr_tgt,
      tr_extr_relation tr extr →
      simg_ex ps pt extr itr_src itr_tgt →
      r itr_src tr)
    (TL : tr_extr_relation tr extr)
    (SIM : simg_ex ps pt
      (ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg rv) extr)
      itr_src itr_tgt) :
    paco2 Beh._of_itree r itr_src
      (Tr.interact (outinE.obs_io fn O I arg rv) tr) := by
  exact simg_ex_adequacy_interact_normal_aux r pt fn O I arg rv tr extr CIH
    (fun ps0 pt0 itr_src0 itr_tgt0 LE0 SIM0 => by
      rcases LE0 with ⟨Hpt, Hfalse⟩
      subst pt0
      exact simg_ex_adequacy_interact_normal_aux r false fn O I arg rv tr extr CIH
        (fun ps1 pt1 itr_src1 itr_tgt1 LE1 SIM1 => by
          rcases LE1 with ⟨Hbad, Hfalse1⟩
          cases Hbad)
        ps0 false itr_src0 itr_tgt0 TL
        (by
          intro h
          cases h)
        SIM0)
    ps pt itr_src itr_tgt TL
    (fun h => h)
    SIM

private theorem extr_spin_done_false_simg {retv : Any.t.{g}}
    (SPIN : extr_spin (ExTr.done retv)) : False := by
  have HU := paco1_unfold (@_extr_spin.{g}) extr_spin_mon Bot1 (ExTr.done retv) SPIN
  generalize ht : ExTr.done retv = t at HU
  cases HU with
  | extr_spin_tau t STEP =>
      exact extr_tau_ne_done_simg ht.symm
  | extr_spin_choose T x t STEP =>
      exact extr_choose_ne_done_simg ht.symm
  | extr_spin_take P t STEP =>
      exact extr_take_ne_done_simg ht.symm
  | extr_spin_prophecy fn arg extrtl STEP =>
      exact extr_interact_ne_done_simg ht.symm

private theorem extr_spin_abort_false_simg
    (SPIN : extr_spin (ExTr.abort : ExTr.t.{g})) : False := by
  have HU := paco1_unfold (@_extr_spin.{g}) extr_spin_mon Bot1
    (ExTr.abort : ExTr.t.{g}) SPIN
  generalize ht : (ExTr.abort : ExTr.t.{g}) = t at HU
  cases HU with
  | extr_spin_tau t STEP =>
      exact extr_abort_ne_tau_simg ht
  | extr_spin_choose T x t STEP =>
      exact extr_abort_ne_choose_simg ht
  | extr_spin_take P t STEP =>
      exact extr_abort_ne_take_simg ht
  | extr_spin_prophecy fn arg extrtl STEP =>
      exact extr_abort_ne_interact_simg ht

private theorem extr_spin_hang_false_simg {e : hangE.{g}}
    (SPIN : extr_spin (ExTr.hang e)) : False := by
  have HU := paco1_unfold (@_extr_spin.{g}) extr_spin_mon Bot1 (ExTr.hang e) SPIN
  generalize ht : ExTr.hang e = t at HU
  cases HU with
  | extr_spin_tau t STEP =>
      exact extr_hang_ne_tau_simg ht
  | extr_spin_choose T x t STEP =>
      exact extr_hang_ne_choose_simg ht
  | extr_spin_take P t STEP =>
      exact extr_hang_ne_take_simg ht
  | extr_spin_prophecy fn arg extrtl STEP =>
      exact extr_hang_ne_interact_simg ht

private theorem extr_spin_interact_normal_false_simg
    {O I : Type (g+1)} {fn : String} {arg : O} {rv : I} {extr : ExTr.t.{g}}
    (SPIN : extr_spin
      (ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg rv) extr)) :
    False := by
  have HU := paco1_unfold (@_extr_spin.{g}) extr_spin_mon Bot1
    (ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg rv) extr) SPIN
  generalize ht :
    ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg rv) extr = t at HU
  cases HU with
  | extr_spin_tau t STEP =>
      exact extr_interact_ne_tau_simg ht
  | extr_spin_choose T x t STEP =>
      exact extr_interact_ne_choose_simg ht
  | extr_spin_take P t STEP =>
      exact extr_interact_ne_take_simg ht
  | extr_spin_prophecy fn0 arg0 extrtl STEP =>
      apply extr_interact_elim_simg ht
      intro hhd _
      exact False.elim (outinE_normal_ne_proph_simg hhd)

private theorem extr_spin_interact_proph_inv_simg
    {O I : Type (g+1)} {fn : String} {arg : O} {rv : I} {extr : ExTr.t.{g}}
    (SPIN : extr_spin
      (ExTr.interact (outinE.obs_io (prefix_proph ++ fn) O I arg rv) extr)) :
    extr_spin extr := by
  have HU := paco1_unfold (@_extr_spin.{g}) extr_spin_mon Bot1
    (ExTr.interact (outinE.obs_io (prefix_proph ++ fn) O I arg rv) extr) SPIN
  generalize ht :
    ExTr.interact (outinE.obs_io (prefix_proph ++ fn) O I arg rv) extr = t at HU
  cases HU with
  | extr_spin_tau t STEP =>
      exact False.elim (extr_interact_ne_tau_simg ht)
  | extr_spin_choose T x t STEP =>
      exact False.elim (extr_interact_ne_choose_simg ht)
  | extr_spin_take P t STEP =>
      exact False.elim (extr_interact_ne_take_simg ht)
  | extr_spin_prophecy fn0 arg0 extrtl STEP =>
      apply extr_interact_elim_simg ht
      intro _ htail
      cases STEP with
      | inl hp =>
          cases htail
          exact hp
      | inr hb => exact False.elim hb

private theorem extr_spin_tau_inv_simg {extr : ExTr.t.{g}}
    (SPIN : extr_spin (ExTr.tau extr)) : extr_spin extr := by
  have HU := paco1_unfold (@_extr_spin.{g}) extr_spin_mon Bot1 (ExTr.tau extr) SPIN
  generalize ht : ExTr.tau extr = t at HU
  cases HU with
  | extr_spin_tau t STEP =>
      apply extr_tau_elim_simg ht
      intro htail
      cases STEP with
      | inl hp =>
          cases htail
          exact hp
      | inr hb => exact False.elim hb
  | extr_spin_choose T x t STEP =>
      exact False.elim (extr_tau_ne_choose_simg ht)
  | extr_spin_take P t STEP =>
      exact False.elim (extr_tau_ne_take_simg ht)
  | extr_spin_prophecy fn arg extrtl STEP =>
      exact False.elim (extr_interact_ne_tau_simg ht.symm)

private theorem extr_spin_choose_inv_simg {X : Type (g+1)} {x : X}
    {extr : ExTr.t.{g}} (SPIN : extr_spin (ExTr.choose X x extr)) :
    extr_spin extr := by
  have HU := paco1_unfold (@_extr_spin.{g}) extr_spin_mon Bot1
    (ExTr.choose X x extr) SPIN
  generalize ht : ExTr.choose X x extr = t at HU
  cases HU with
  | extr_spin_tau t STEP =>
      exact False.elim (extr_tau_ne_choose_simg ht.symm)
  | extr_spin_choose T y t STEP =>
      apply extr_choose_elim_simg ht
      intro _ _ htail
      cases STEP with
      | inl hp =>
          cases htail
          exact hp
      | inr hb => exact False.elim hb
  | extr_spin_take P t STEP =>
      exact False.elim (extr_choose_ne_take_simg ht)
  | extr_spin_prophecy fn arg extrtl STEP =>
      exact False.elim (extr_interact_ne_choose_simg ht.symm)

private theorem extr_spin_take_inv_simg {X : Type (g+1)} {extr : ExTr.t.{g}}
    (SPIN : extr_spin (ExTr.take X extr)) : extr_spin extr := by
  have HU := paco1_unfold (@_extr_spin.{g}) extr_spin_mon Bot1 (ExTr.take X extr) SPIN
  generalize ht : ExTr.take X extr = t at HU
  cases HU with
  | extr_spin_tau t STEP =>
      exact False.elim (extr_tau_ne_take_simg ht.symm)
  | extr_spin_choose T y t STEP =>
      exact False.elim (extr_choose_ne_take_simg ht.symm)
  | extr_spin_take P t STEP =>
      apply extr_take_elim_simg ht
      intro _ htail
      cases STEP with
      | inl hp =>
          cases htail
          exact hp
      | inr hb => exact False.elim hb
  | extr_spin_prophecy fn arg extrtl STEP =>
      exact False.elim (extr_interact_ne_take_simg ht.symm)

@[rocq_alias simg_ex_adequacy_spin_aux]
theorem simg_ex_adequacy_spin_aux
    (r : Beh.L.{g} → Prop)
    (CIH : ∀ (extr : ExTr.t.{g}) (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g}),
      extr_spin extr →
      simg_ex ps pt extr itr_src itr_tgt →
      r itr_src)
    (ps' : Bool) (extr : ExTr.t.{g})
    (PRE : ∀ ps pt extr (itr_src itr_tgt : Beh.L.{g}),
      ps' = true ∧ ps = false →
      extr_spin extr →
      simg_ex ps pt extr itr_src itr_tgt →
      paco1 Beh._state_spin r itr_src)
    (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (LE : ps = true → ps' = true)
    (SPIN : extr_spin extr)
    (SIM : simg_ex ps pt extr itr_src itr_tgt) :
    paco1 Beh._state_spin r itr_src := by
  let P : SimGExRel.{g} := fun ps pt extr itr_src itr_tgt =>
    (ps = true → ps' = true) →
    extr_spin extr →
    paco1 Beh._state_spin r itr_src
  have HP : simg_ex <5= P := by
    apply simg_ex_ind P
    intro ps pt extr itr_src itr_tgt STEP LE' SPIN'
    cases STEP with
    | simg_ex_ret ps0 pt0 retv =>
        exact False.elim (extr_spin_done_false_simg SPIN')
    | simg_ex_abort ps0 pt0 itr_src0 itr_tgt0 =>
        exact False.elim (extr_spin_abort_false_simg SPIN')
    | simg_ex_hang ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg =>
        exact False.elim (extr_spin_hang_false_simg SPIN')
    | simg_ex_interact_normal ps0 pt0 ps1 pt1 O I ktr_src0 ktr_tgt0 fn varg vret
        extr0 SIM0 =>
        exact False.elim (extr_spin_interact_normal_false_simg SPIN')
    | simg_ex_interact_proph ps0 pt0 pt1 O I itr_src0 ktr_tgt0 fn varg vret
        extr0 SIM0 =>
        exact SIM0.2 LE' (extr_spin_interact_proph_inv_simg SPIN')
    | simg_ex_tauR ps0 pt0 pt1 itr_src0 itr_tgt0 extr0 SIM0 =>
        exact SIM0.2 LE' (extr_spin_tau_inv_simg SPIN')
    | simg_ex_tauL ps0 pt0 ps1 extr0 itr_src0 itr_tgt0 SIM0 =>
        exact state_spin_tau_base_simg
          (CIH extr ps1 pt itr_src0 itr_tgt SPIN' SIM0.1)
    | simg_ex_chooseR ps0 pt0 pt1 X x itr_src0 ktr_tgt0 extr0 SIM0 =>
        exact SIM0.2 LE' (extr_spin_choose_inv_simg SPIN')
    | simg_ex_chooseL ps0 pt0 ps1 X ktr_src0 itr_tgt0 extr0 x SIM0 =>
        exact state_spin_choose_base_simg x
          (CIH extr ps1 pt (ktr_src0 x) itr_tgt SPIN' SIM0.1)
    | simg_ex_takeR ps0 pt0 pt1 X itr_src0 ktr_tgt0 extr0 x SIM0 =>
        exact SIM0.2 LE' (extr_spin_take_inv_simg SPIN')
    | simg_ex_takeL ps0 pt0 ps1 X ktr_src0 itr_tgt0 extr0 SIM0 =>
        exact state_spin_take_base_simg
          (fun x => CIH extr ps1 pt (ktr_src0 x) itr_tgt SPIN' (SIM0 x).1)
    | simg_ex_progress itr_src0 itr_tgt0 extr0 SIM0 =>
        exact PRE false false extr itr_src itr_tgt ⟨LE' rfl, rfl⟩ SPIN' SIM0
  exact HP ps pt extr itr_src itr_tgt SIM LE SPIN

@[rocq_alias simg_ex_adequacy_spin]
theorem simg_ex_adequacy_spin
    (extr : ExTr.t.{g}) (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (SPIN : extr_spin extr)
    (SIM : simg_ex ps pt extr itr_src itr_tgt) :
    Beh.of_itree itr_src Tr.spin := by
  let L : Beh.L.{g} → Prop :=
    fun itr => ∃ (extr : ExTr.t.{g}) (ps pt : Bool) (itr_tgt : Beh.L.{g}),
      extr_spin extr ∧ simg_ex ps pt extr itr itr_tgt
  have Hstate : Beh.state_spin itr_src := by
    have hacc : L <1= Beh.state_spin := by
      apply paco1_acc Beh._state_spin
      intro rr _hbot hcih itr HC
      rcases HC with ⟨extr0, ps0, pt0, itr_tgt0, SPIN0, SIM0⟩
      let CIH : ∀ (extr : ExTr.t.{g}) (ps pt : Bool)
          (itr_src itr_tgt : Beh.L.{g}),
          extr_spin extr →
          simg_ex ps pt extr itr_src itr_tgt →
          rr itr_src :=
        fun extr ps pt itr_src itr_tgt SPIN SIM =>
          hcih itr_src ⟨extr, ps, pt, itr_tgt, SPIN, SIM⟩
      exact simg_ex_adequacy_spin_aux rr CIH ps0 extr0
        (fun ps1 pt1 extr1 itr_src1 itr_tgt1 LE1 SPIN1 SIM1 => by
          rcases LE1 with ⟨Hps, Hfalse⟩
          subst ps1
          exact simg_ex_adequacy_spin_aux rr CIH false extr1
            (fun ps2 pt2 extr2 itr_src2 itr_tgt2 LE2 SPIN2 SIM2 => by
              rcases LE2 with ⟨Hbad, Hfalse2⟩
              cases Hbad)
            false pt1 itr_src1 itr_tgt1
            (by
              intro h
              cases h)
            SPIN1 SIM1)
        ps0 pt0 itr itr_tgt0
        (fun h => h)
        SPIN0 SIM0
    exact hacc itr_src ⟨extr, ps, pt, itr_tgt, SPIN, SIM⟩
  apply paco2_fold
  exact Beh._of_itree.sb_spin itr_src Hstate

@[rocq_alias simg_ex_adequacy_interact_proph_aux]
theorem simg_ex_adequacy_interact_proph_aux
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (pt' : Bool) (fn : String) (arg : Any.t.{g})
    (tr : Tr.t.{g}) (extr : ExTr.t.{g})
    (CIH : ∀ ps pt extr tr itr_src itr_tgt,
      tr_extr_relation tr extr →
      simg_ex ps pt extr itr_src itr_tgt →
      r itr_src tr)
    (STEP : ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
      simg_ex ps pt extr itr_src itr_tgt →
      paco2 Beh._of_itree r itr_src tr)
    (PRE : ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
      pt' = true ∧ pt = false →
      simg_ex ps pt
        (ExTr.interact
          (outinE.obs_io (prefix_proph ++ fn) Any.t.{g} prophUnit.{g}
            arg prophUnitVal) extr)
        itr_src itr_tgt →
      paco2 Beh._of_itree r itr_src tr)
    (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (TL : tr_extr_relation tr extr)
    (LE : pt = true → pt' = true)
    (SIM : simg_ex ps pt
      (ExTr.interact
        (outinE.obs_io (prefix_proph ++ fn) Any.t.{g} prophUnit.{g}
          arg prophUnitVal) extr)
      itr_src itr_tgt) :
    paco2 Beh._of_itree r itr_src tr := by
  let P : SimGExRel.{g} := fun ps pt extr' itr_src itr_tgt =>
    (pt = true → pt' = true) →
    extr' = ExTr.interact
      (outinE.obs_io (prefix_proph ++ fn) Any.t.{g} prophUnit.{g}
        arg prophUnitVal) extr →
    paco2 Beh._of_itree r itr_src tr
  have HP : simg_ex <5= P := by
    apply simg_ex_ind P
    intro ps pt extr' itr_src itr_tgt CASE LE' EQ
    cases CASE with
    | simg_ex_ret ps0 pt0 retv0 =>
        exact False.elim (extr_interact_ne_done_simg EQ.symm)
    | simg_ex_abort ps0 pt0 itr_src0 itr_tgt0 =>
        exact False.elim (extr_abort_ne_interact_simg EQ)
    | simg_ex_hang ps0 pt0 O I ktr_src0 ktr_tgt0 fn0 varg =>
        exact False.elim (extr_hang_ne_interact_simg EQ)
    | simg_ex_interact_normal ps0 pt0 ps1 pt1 O I ktr_src0 ktr_tgt0 fn0 varg vret
        extr0 SIM0 =>
        apply extr_interact_elim_simg EQ
        intro hhd _
        exact False.elim (outinE_normal_ne_proph_simg hhd)
    | simg_ex_interact_proph ps0 pt0 pt1 O I itr_src0 ktr_tgt0 fn0 varg vret
        extr0 SIM0 =>
        apply extr_interact_elim_simg EQ
        intro hhd htail
        apply outinE.noConfusion
          (P := paco2 Beh._of_itree r itr_src tr) hhd
        intro hfn hO hI harg hrv
        cases hO
        cases hI
        have hfn' : fn0 = fn := by
          unfold prefix_proph at hfn
          simp at hfn
          exact hfn
        cases hfn'
        cases harg
        have hrv' : vret = prophUnitVal := eq_of_heq hrv
        cases hrv'
        cases htail
        exact STEP ps pt1 itr_src (ktr_tgt0 prophUnitVal) SIM0.1
    | simg_ex_tauR ps0 pt0 pt1 itr_src0 itr_tgt0 extr0 SIM0 =>
        exact False.elim (extr_interact_ne_tau_simg EQ.symm)
    | simg_ex_tauL ps0 pt0 ps1 extr0 itr_src0 itr_tgt0 SIM0 =>
        exact of_itree_tau_gen_simg (SIM0.2 LE' EQ)
    | simg_ex_chooseR ps0 pt0 pt1 X x itr_src0 ktr_tgt0 extr0 SIM0 =>
        exact False.elim (extr_interact_ne_choose_simg EQ.symm)
    | simg_ex_chooseL ps0 pt0 ps1 X ktr_src0 itr_tgt0 extr0 x SIM0 =>
        exact of_itree_choose_gen_simg x (SIM0.2 LE' EQ)
    | simg_ex_takeR ps0 pt0 pt1 X itr_src0 ktr_tgt0 extr0 x SIM0 =>
        exact False.elim (extr_interact_ne_take_simg EQ.symm)
    | simg_ex_takeL ps0 pt0 ps1 X ktr_src0 itr_tgt0 extr0 SIM0 =>
        exact of_itree_take_gen_simg (fun x => (SIM0 x).2 LE' EQ)
    | simg_ex_progress itr_src0 itr_tgt0 extr0 SIM0 =>
        exact PRE false false itr_src itr_tgt ⟨LE' rfl, rfl⟩
          (by simpa [EQ] using SIM0)
  exact HP ps pt
    (ExTr.interact
      (outinE.obs_io (prefix_proph ++ fn) Any.t.{g} prophUnit.{g}
        arg prophUnitVal) extr)
    itr_src itr_tgt SIM LE rfl

@[rocq_alias simg_ex_adequacy_interact_proph]
theorem simg_ex_adequacy_interact_proph
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (fn : String) (arg : Any.t.{g}) (tr : Tr.t.{g}) (extr : ExTr.t.{g})
    (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (STEP : ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
      simg_ex ps pt extr itr_src itr_tgt →
      paco2 Beh._of_itree r itr_src tr)
    (CIH : ∀ ps pt extr tr itr_src itr_tgt,
      tr_extr_relation tr extr →
      simg_ex ps pt extr itr_src itr_tgt →
      r itr_src tr)
    (TL : tr_extr_relation tr extr)
    (SIM : simg_ex ps pt
      (ExTr.interact
        (outinE.obs_io (prefix_proph ++ fn) Any.t.{g} prophUnit.{g}
          arg prophUnitVal) extr)
      itr_src itr_tgt) :
    paco2 Beh._of_itree r itr_src tr := by
  exact simg_ex_adequacy_interact_proph_aux r pt fn arg tr extr CIH STEP
    (fun ps0 pt0 itr_src0 itr_tgt0 LE0 SIM0 => by
      rcases LE0 with ⟨Hpt, Hfalse⟩
      subst pt0
      exact simg_ex_adequacy_interact_proph_aux r false fn arg tr extr CIH STEP
        (fun ps1 pt1 itr_src1 itr_tgt1 LE1 SIM1 => by
          rcases LE1 with ⟨Hbad, Hfalse1⟩
          cases Hbad)
        ps0 false itr_src0 itr_tgt0 TL
        (by
          intro h
          cases h)
        SIM0)
    ps pt itr_src itr_tgt TL
    (fun h => h)
    SIM

@[rocq_alias simg_ex_adequacy_tau_aux]
theorem simg_ex_adequacy_tau_aux
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (pt' : Bool) (tr : Tr.t.{g}) (extr : ExTr.t.{g})
    (CIH : ∀ ps pt extr tr itr_src itr_tgt,
      tr_extr_relation tr extr →
      simg_ex ps pt extr itr_src itr_tgt →
      r itr_src tr)
    (STEP : ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
      simg_ex ps pt extr itr_src itr_tgt →
      paco2 Beh._of_itree r itr_src tr)
    (PRE : ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
      pt' = true ∧ pt = false →
      simg_ex ps pt (ExTr.tau extr) itr_src itr_tgt →
      paco2 Beh._of_itree r itr_src tr)
    (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (TL : tr_extr_relation tr extr)
    (LE : pt = true → pt' = true)
    (SIM : simg_ex ps pt (ExTr.tau extr) itr_src itr_tgt) :
    paco2 Beh._of_itree r itr_src tr := by
  let P : SimGExRel.{g} := fun ps pt extr' itr_src itr_tgt =>
    (pt = true → pt' = true) →
    extr' = ExTr.tau extr →
    paco2 Beh._of_itree r itr_src tr
  have HP : simg_ex <5= P := by
    apply simg_ex_ind P
    intro ps pt extr' itr_src itr_tgt CASE LE' EQ
    cases CASE with
    | simg_ex_ret ps0 pt0 retv0 =>
        exact False.elim (extr_tau_ne_done_simg EQ.symm)
    | simg_ex_abort ps0 pt0 itr_src0 itr_tgt0 =>
        exact False.elim (extr_abort_ne_tau_simg EQ)
    | simg_ex_hang ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg =>
        exact False.elim (extr_hang_ne_tau_simg EQ)
    | simg_ex_interact_normal ps0 pt0 ps1 pt1 O I ktr_src0 ktr_tgt0 fn varg vret
        extr0 SIM0 =>
        exact False.elim (extr_interact_ne_tau_simg EQ)
    | simg_ex_interact_proph ps0 pt0 pt1 O I itr_src0 ktr_tgt0 fn varg vret
        extr0 SIM0 =>
        exact False.elim (extr_interact_ne_tau_simg EQ)
    | simg_ex_tauR ps0 pt0 pt1 itr_src0 itr_tgt0 extr0 SIM0 =>
        apply extr_tau_elim_simg EQ
        intro htail
        cases htail
        exact STEP ps pt1 itr_src itr_tgt0 SIM0.1
    | simg_ex_tauL ps0 pt0 ps1 extr0 itr_src0 itr_tgt0 SIM0 =>
        exact of_itree_tau_gen_simg (SIM0.2 LE' EQ)
    | simg_ex_chooseR ps0 pt0 pt1 X x itr_src0 ktr_tgt0 extr0 SIM0 =>
        exact False.elim (extr_tau_ne_choose_simg EQ.symm)
    | simg_ex_chooseL ps0 pt0 ps1 X ktr_src0 itr_tgt0 extr0 x SIM0 =>
        exact of_itree_choose_gen_simg x (SIM0.2 LE' EQ)
    | simg_ex_takeR ps0 pt0 pt1 X itr_src0 ktr_tgt0 extr0 x SIM0 =>
        exact False.elim (extr_tau_ne_take_simg EQ.symm)
    | simg_ex_takeL ps0 pt0 ps1 X ktr_src0 itr_tgt0 extr0 SIM0 =>
        exact of_itree_take_gen_simg (fun x => (SIM0 x).2 LE' EQ)
    | simg_ex_progress itr_src0 itr_tgt0 extr0 SIM0 =>
        exact PRE false false itr_src itr_tgt ⟨LE' rfl, rfl⟩
          (by simpa [EQ] using SIM0)
  exact HP ps pt (ExTr.tau extr) itr_src itr_tgt SIM LE rfl

@[rocq_alias simg_ex_adequacy_tau]
theorem simg_ex_adequacy_tau
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (tr : Tr.t.{g}) (extr : ExTr.t.{g})
    (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (STEP : ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
      simg_ex ps pt extr itr_src itr_tgt →
      paco2 Beh._of_itree r itr_src tr)
    (CIH : ∀ ps pt extr tr itr_src itr_tgt,
      tr_extr_relation tr extr →
      simg_ex ps pt extr itr_src itr_tgt →
      r itr_src tr)
    (TL : tr_extr_relation tr extr)
    (SIM : simg_ex ps pt (ExTr.tau extr) itr_src itr_tgt) :
    paco2 Beh._of_itree r itr_src tr := by
  exact simg_ex_adequacy_tau_aux r pt tr extr CIH STEP
    (fun ps0 pt0 itr_src0 itr_tgt0 LE0 SIM0 => by
      rcases LE0 with ⟨Hpt, Hfalse⟩
      subst pt0
      exact simg_ex_adequacy_tau_aux r false tr extr CIH STEP
        (fun ps1 pt1 itr_src1 itr_tgt1 LE1 SIM1 => by
          rcases LE1 with ⟨Hbad, Hfalse1⟩
          cases Hbad)
        ps0 false itr_src0 itr_tgt0 TL
        (by
          intro h
          cases h)
        SIM0)
    ps pt itr_src itr_tgt TL
    (fun h => h)
    SIM

@[rocq_alias simg_ex_adequacy_choose_aux]
theorem simg_ex_adequacy_choose_aux
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (X : Type (g+1)) (x : X) (pt' : Bool)
    (tr : Tr.t.{g}) (extr : ExTr.t.{g})
    (CIH : ∀ ps pt extr tr itr_src itr_tgt,
      tr_extr_relation tr extr →
      simg_ex ps pt extr itr_src itr_tgt →
      r itr_src tr)
    (STEP : ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
      simg_ex ps pt extr itr_src itr_tgt →
      paco2 Beh._of_itree r itr_src tr)
    (PRE : ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
      pt' = true ∧ pt = false →
      simg_ex ps pt (ExTr.choose X x extr) itr_src itr_tgt →
      paco2 Beh._of_itree r itr_src tr)
    (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (TL : tr_extr_relation tr extr)
    (LE : pt = true → pt' = true)
    (SIM : simg_ex ps pt (ExTr.choose X x extr) itr_src itr_tgt) :
    paco2 Beh._of_itree r itr_src tr := by
  let P : SimGExRel.{g} := fun ps pt extr' itr_src itr_tgt =>
    (pt = true → pt' = true) →
    extr' = ExTr.choose X x extr →
    paco2 Beh._of_itree r itr_src tr
  have HP : simg_ex <5= P := by
    apply simg_ex_ind P
    intro ps pt extr' itr_src itr_tgt CASE LE' EQ
    cases CASE with
    | simg_ex_ret ps0 pt0 retv0 =>
        exact False.elim (extr_choose_ne_done_simg EQ.symm)
    | simg_ex_abort ps0 pt0 itr_src0 itr_tgt0 =>
        exact False.elim (extr_abort_ne_choose_simg EQ)
    | simg_ex_hang ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg =>
        exact False.elim (extr_hang_ne_choose_simg EQ)
    | simg_ex_interact_normal ps0 pt0 ps1 pt1 O I ktr_src0 ktr_tgt0 fn varg vret
        extr0 SIM0 =>
        exact False.elim (extr_interact_ne_choose_simg EQ)
    | simg_ex_interact_proph ps0 pt0 pt1 O I itr_src0 ktr_tgt0 fn varg vret
        extr0 SIM0 =>
        exact False.elim (extr_interact_ne_choose_simg EQ)
    | simg_ex_tauR ps0 pt0 pt1 itr_src0 itr_tgt0 extr0 SIM0 =>
        exact False.elim (extr_tau_ne_choose_simg EQ)
    | simg_ex_tauL ps0 pt0 ps1 extr0 itr_src0 itr_tgt0 SIM0 =>
        exact of_itree_tau_gen_simg (SIM0.2 LE' EQ)
    | simg_ex_chooseR ps0 pt0 pt1 X0 x0 itr_src0 ktr_tgt0 extr0 SIM0 =>
        apply extr_choose_elim_simg EQ
        intro hX hx htail
        cases hX
        have hx' : x0 = x := eq_of_heq hx
        cases hx'
        cases htail
        exact STEP ps pt1 itr_src (ktr_tgt0 x) SIM0.1
    | simg_ex_chooseL ps0 pt0 ps1 X0 ktr_src0 itr_tgt0 extr0 x0 SIM0 =>
        exact of_itree_choose_gen_simg x0 (SIM0.2 LE' EQ)
    | simg_ex_takeR ps0 pt0 pt1 X0 itr_src0 ktr_tgt0 extr0 x0 SIM0 =>
        exact False.elim (extr_choose_ne_take_simg EQ.symm)
    | simg_ex_takeL ps0 pt0 ps1 X0 ktr_src0 itr_tgt0 extr0 SIM0 =>
        exact of_itree_take_gen_simg (fun x0 => (SIM0 x0).2 LE' EQ)
    | simg_ex_progress itr_src0 itr_tgt0 extr0 SIM0 =>
        exact PRE false false itr_src itr_tgt ⟨LE' rfl, rfl⟩
          (by simpa [EQ] using SIM0)
  exact HP ps pt (ExTr.choose X x extr) itr_src itr_tgt SIM LE rfl

@[rocq_alias simg_ex_adequacy_choose]
theorem simg_ex_adequacy_choose
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (X : Type (g+1)) (x : X)
    (tr : Tr.t.{g}) (extr : ExTr.t.{g})
    (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (STEP : ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
      simg_ex ps pt extr itr_src itr_tgt →
      paco2 Beh._of_itree r itr_src tr)
    (CIH : ∀ ps pt extr tr itr_src itr_tgt,
      tr_extr_relation tr extr →
      simg_ex ps pt extr itr_src itr_tgt →
      r itr_src tr)
    (TL : tr_extr_relation tr extr)
    (SIM : simg_ex ps pt (ExTr.choose X x extr) itr_src itr_tgt) :
    paco2 Beh._of_itree r itr_src tr := by
  exact simg_ex_adequacy_choose_aux r X x pt tr extr CIH STEP
    (fun ps0 pt0 itr_src0 itr_tgt0 LE0 SIM0 => by
      rcases LE0 with ⟨Hpt, Hfalse⟩
      subst pt0
      exact simg_ex_adequacy_choose_aux r X x false tr extr CIH STEP
        (fun ps1 pt1 itr_src1 itr_tgt1 LE1 SIM1 => by
          rcases LE1 with ⟨Hbad, Hfalse1⟩
          cases Hbad)
        ps0 false itr_src0 itr_tgt0 TL
        (by
          intro h
          cases h)
        SIM0)
    ps pt itr_src itr_tgt TL
    (fun h => h)
    SIM

@[rocq_alias simg_ex_adequacy_take_aux]
theorem simg_ex_adequacy_take_aux
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (X : Type (g+1)) (pt' : Bool)
    (tr : Tr.t.{g}) (extr : ExTr.t.{g})
    (CIH : ∀ ps pt extr tr itr_src itr_tgt,
      tr_extr_relation tr extr →
      simg_ex ps pt extr itr_src itr_tgt →
      r itr_src tr)
    (STEP : ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
      simg_ex ps pt extr itr_src itr_tgt →
      paco2 Beh._of_itree r itr_src tr)
    (PRE : ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
      pt' = true ∧ pt = false →
      simg_ex ps pt (ExTr.take X extr) itr_src itr_tgt →
      paco2 Beh._of_itree r itr_src tr)
    (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (TL : tr_extr_relation tr extr)
    (LE : pt = true → pt' = true)
    (SIM : simg_ex ps pt (ExTr.take X extr) itr_src itr_tgt) :
    paco2 Beh._of_itree r itr_src tr := by
  let P : SimGExRel.{g} := fun ps pt extr' itr_src itr_tgt =>
    (pt = true → pt' = true) →
    extr' = ExTr.take X extr →
    paco2 Beh._of_itree r itr_src tr
  have HP : simg_ex <5= P := by
    apply simg_ex_ind P
    intro ps pt extr' itr_src itr_tgt CASE LE' EQ
    cases CASE with
    | simg_ex_ret ps0 pt0 retv0 =>
        exact False.elim (extr_take_ne_done_simg EQ.symm)
    | simg_ex_abort ps0 pt0 itr_src0 itr_tgt0 =>
        exact False.elim (extr_abort_ne_take_simg EQ)
    | simg_ex_hang ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg =>
        exact False.elim (extr_hang_ne_take_simg EQ)
    | simg_ex_interact_normal ps0 pt0 ps1 pt1 O I ktr_src0 ktr_tgt0 fn varg vret
        extr0 SIM0 =>
        exact False.elim (extr_interact_ne_take_simg EQ)
    | simg_ex_interact_proph ps0 pt0 pt1 O I itr_src0 ktr_tgt0 fn varg vret
        extr0 SIM0 =>
        exact False.elim (extr_interact_ne_take_simg EQ)
    | simg_ex_tauR ps0 pt0 pt1 itr_src0 itr_tgt0 extr0 SIM0 =>
        exact False.elim (extr_tau_ne_take_simg EQ)
    | simg_ex_tauL ps0 pt0 ps1 extr0 itr_src0 itr_tgt0 SIM0 =>
        exact of_itree_tau_gen_simg (SIM0.2 LE' EQ)
    | simg_ex_chooseR ps0 pt0 pt1 X0 x0 itr_src0 ktr_tgt0 extr0 SIM0 =>
        exact False.elim (extr_choose_ne_take_simg EQ)
    | simg_ex_chooseL ps0 pt0 ps1 X0 ktr_src0 itr_tgt0 extr0 x SIM0 =>
        exact of_itree_choose_gen_simg x (SIM0.2 LE' EQ)
    | simg_ex_takeR ps0 pt0 pt1 X0 itr_src0 ktr_tgt0 extr0 x SIM0 =>
        apply extr_take_elim_simg EQ
        intro hX htail
        cases hX
        cases htail
        exact STEP ps pt1 itr_src (ktr_tgt0 x) SIM0.1
    | simg_ex_takeL ps0 pt0 ps1 X0 ktr_src0 itr_tgt0 extr0 SIM0 =>
        exact of_itree_take_gen_simg (fun x => (SIM0 x).2 LE' EQ)
    | simg_ex_progress itr_src0 itr_tgt0 extr0 SIM0 =>
        exact PRE false false itr_src itr_tgt ⟨LE' rfl, rfl⟩
          (by simpa [EQ] using SIM0)
  exact HP ps pt (ExTr.take X extr) itr_src itr_tgt SIM LE rfl

@[rocq_alias simg_ex_adequacy_take]
theorem simg_ex_adequacy_take
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (X : Type (g+1))
    (tr : Tr.t.{g}) (extr : ExTr.t.{g})
    (ps pt : Bool) (itr_src itr_tgt : Beh.L.{g})
    (STEP : ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
      simg_ex ps pt extr itr_src itr_tgt →
      paco2 Beh._of_itree r itr_src tr)
    (CIH : ∀ ps pt extr tr itr_src itr_tgt,
      tr_extr_relation tr extr →
      simg_ex ps pt extr itr_src itr_tgt →
      r itr_src tr)
    (TL : tr_extr_relation tr extr)
    (SIM : simg_ex ps pt (ExTr.take X extr) itr_src itr_tgt) :
    paco2 Beh._of_itree r itr_src tr := by
  exact simg_ex_adequacy_take_aux r X pt tr extr CIH STEP
    (fun ps0 pt0 itr_src0 itr_tgt0 LE0 SIM0 => by
      rcases LE0 with ⟨Hpt, Hfalse⟩
      subst pt0
      exact simg_ex_adequacy_take_aux r X false tr extr CIH STEP
        (fun ps1 pt1 itr_src1 itr_tgt1 LE1 SIM1 => by
          rcases LE1 with ⟨Hbad, Hfalse1⟩
          cases Hbad)
        ps0 false itr_src0 itr_tgt0 TL
        (by
          intro h
          cases h)
        SIM0)
    ps pt itr_src itr_tgt TL
    (fun h => h)
    SIM

@[rocq_alias simg_ex_adequacy]
theorem simg_ex_adequacy
    (ps pt : Bool) (extr : ExTr.t.{g}) (tr : Tr.t.{g})
    (itr_src itr_tgt : Beh.L.{g})
    (TREL : tr_extr_relation tr extr)
    (SIM : simg_ex ps pt extr itr_src itr_tgt) :
    Beh.of_itree itr_src tr := by
  let L : Beh.L.{g} → Tr.t.{g} → Prop :=
    fun itr tr => ∃ (ps pt : Bool) (extr : ExTr.t.{g}) (itr_tgt : Beh.L.{g}),
      tr_extr_relation tr extr ∧ simg_ex ps pt extr itr itr_tgt
  have hacc : L <2= Beh.of_itree := by
    apply paco2_acc Beh._of_itree
    intro rr _hbot hcih itr tr HC
    rcases HC with ⟨ps0, pt0, extr0, itr_tgt0, TREL0, SIM0⟩
    let CIH : ∀ ps pt extr tr itr_src itr_tgt,
        tr_extr_relation tr extr →
        simg_ex ps pt extr itr_src itr_tgt →
        rr itr_src tr :=
      fun ps pt extr tr itr_src itr_tgt TREL SIM =>
        hcih itr_src tr ⟨ps, pt, extr, itr_tgt, TREL, SIM⟩
    let P : Tr.t.{g} → ExTr.t.{g} → Prop := fun tr extr =>
      ∀ ps pt (itr_src itr_tgt : Beh.L.{g}),
        simg_ex ps pt extr itr_src itr_tgt →
        paco2 Beh._of_itree rr itr_src tr
    have HP : tr_extr_relation <2= P := by
      apply tr_extr_relation_ind P
      intro tr extr REL
      cases REL with
      | extr_done retv =>
          intro ps pt itr_src itr_tgt SIM
          exact beh_of_itree_lift_simg (simg_ex_adequacy_ret retv ps pt itr_src itr_tgt SIM)
      | extr_abort =>
          intro ps pt itr_src itr_tgt SIM
          exact of_itree_abort_gen_simg itr_src
      | extr_error =>
          intro ps pt itr_src itr_tgt SIM
          exact beh_of_itree_lift_simg (simg_ex_adequacy_error ps pt itr_src itr_tgt SIM)
      | extr_hang fn O arg =>
          intro ps pt itr_src itr_tgt SIM
          exact beh_of_itree_lift_simg
            (simg_ex_adequacy_hang fn O arg ps pt itr_src itr_tgt SIM)
      | extr_interact fn O I arg rv trtl extrtl TL =>
          intro ps pt itr_src itr_tgt SIM
          exact simg_ex_adequacy_interact_normal rr fn O I arg rv trtl extrtl
            ps pt itr_src itr_tgt CIH TL SIM
      | extr_case_spin extr SPIN =>
          intro ps pt itr_src itr_tgt SIM
          exact beh_of_itree_lift_simg
            (simg_ex_adequacy_spin extr ps pt itr_src itr_tgt SPIN SIM)
      | extr_prophecy_ind fn arg extrtl tr STEP =>
          intro ps pt itr_src itr_tgt SIM
          exact simg_ex_adequacy_interact_proph rr fn arg tr extrtl
            ps pt itr_src itr_tgt
            (fun ps' pt' itr_src' itr_tgt' SIM' =>
              STEP.2 ps' pt' itr_src' itr_tgt' SIM')
            CIH STEP.1 SIM
      | extr_tau_ind extrtl tr STEP =>
          intro ps pt itr_src itr_tgt SIM
          exact simg_ex_adequacy_tau rr tr extrtl ps pt itr_src itr_tgt
            (fun ps' pt' itr_src' itr_tgt' SIM' =>
              STEP.2 ps' pt' itr_src' itr_tgt' SIM')
            CIH STEP.1 SIM
      | extr_choose_ind X x extrtl tr STEP =>
          intro ps pt itr_src itr_tgt SIM
          exact simg_ex_adequacy_choose rr X x tr extrtl ps pt itr_src itr_tgt
            (fun ps' pt' itr_src' itr_tgt' SIM' =>
              STEP.2 ps' pt' itr_src' itr_tgt' SIM')
            CIH STEP.1 SIM
      | extr_take_ind X extrtl tr STEP =>
          intro ps pt itr_src itr_tgt SIM
          exact simg_ex_adequacy_take rr X tr extrtl ps pt itr_src itr_tgt
            (fun ps' pt' itr_src' itr_tgt' SIM' =>
              STEP.2 ps' pt' itr_src' itr_tgt' SIM')
            CIH STEP.1 SIM
    exact HP tr extr0 TREL0 ps0 pt0 itr itr_tgt0 SIM0
  exact hacc itr_src tr ⟨ps, pt, extr, itr_tgt, TREL, SIM⟩

private theorem upaco_exbeh_to_exbeh
    {itr : Beh.L.{g}} {extr : ExTr.t.{g}} :
    upaco2 ExBeh._of_itreeF Bot2 itr extr →
      paco2 ExBeh._of_itreeF Bot2 itr extr := by
  intro h
  cases h with
  | inl hp => exact hp
  | inr hb => exact False.elim hb

private theorem simg_ex_paco_unfold
    {r : SimGExRel.{g}} {ps pt : Bool} {extr : ExTr.t.{g}}
    {itr_src itr_tgt : Beh.L.{g}} :
    paco5 _simg_ex r ps pt extr itr_src itr_tgt →
      _simg_ex (upaco5 _simg_ex r) ps pt extr itr_src itr_tgt := by
  intro h
  exact paco5_unfold _simg_ex simg_ex_mon r ps pt extr itr_src itr_tgt h

private theorem ret_ne_tau_ex_simg {retv : Any.t.{g}} {t : Beh.L.{g}} :
    Ret (E := coreE.{g}) (R := Any.t.{g}) retv ≠ Tau t := by
  intro h
  have ho := congrArg observe h
  unfold Ret Tau at ho
  simp at ho

private theorem tau_inj_ex_simg {t t' : Beh.L.{g}} (h : Tau t = Tau t') : t = t' := by
  have ho := congrArg observe h
  unfold Tau at ho
  simp at ho
  exact ho

private theorem ioTreeEx_ne_tau_simg {O I : Type (g+1)} {fn : String} {args : O}
    {k : I → Beh.L.{g}} {t : Beh.L.{g}} :
    ioTreeEx fn args k ≠ Tau t := by
  intro h
  unfold ioTreeEx at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis Tau at ho
  simp at ho

private theorem chooseTreeEx_ne_tau_simg {X : Type (g+1)}
    {k : X → Beh.L.{g}} {t : Beh.L.{g}} :
    chooseTreeEx X k ≠ Tau t := by
  intro h
  unfold chooseTreeEx at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis Tau at ho
  simp at ho

private theorem takeTreeEx_ne_tau_simg {X : Type (g+1)}
    {k : X → Beh.L.{g}} {t : Beh.L.{g}} :
    takeTreeEx X k ≠ Tau t := by
  intro h
  unfold takeTreeEx at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis Tau at ho
  simp at ho

private theorem ret_inj_ex_simg {a b : Any.t.{g}}
    (h : Ret (E := coreE.{g}) (R := Any.t.{g}) a =
      Ret (E := coreE.{g}) (R := Any.t.{g}) b) :
    a = b := by
  have ho := congrArg observe h
  unfold Ret at ho
  simp at ho
  exact ho

private theorem ret_ne_ioTreeEx_simg {O I : Type (g+1)} {fn : String} {args : O}
    {k : I → Beh.L.{g}} {retv : Any.t.{g}} :
    Ret (E := coreE.{g}) (R := Any.t.{g}) retv ≠ ioTreeEx fn args k := by
  intro h
  unfold ioTreeEx at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Ret Vis at ho
  simp at ho

private theorem ret_ne_chooseTreeEx_simg {X : Type (g+1)} {k : X → Beh.L.{g}}
    {retv : Any.t.{g}} :
    Ret (E := coreE.{g}) (R := Any.t.{g}) retv ≠ chooseTreeEx X k := by
  intro h
  unfold chooseTreeEx at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Ret Vis at ho
  simp at ho

private theorem ret_ne_takeTreeEx_simg {X : Type (g+1)} {k : X → Beh.L.{g}}
    {retv : Any.t.{g}} :
    Ret (E := coreE.{g}) (R := Any.t.{g}) retv ≠ takeTreeEx X k := by
  intro h
  unfold takeTreeEx at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Ret Vis at ho
  simp at ho

private theorem chooseTreeEx_ne_ioTreeEx_simg {X : Type (g+1)} {k : X → Beh.L.{g}}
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

private theorem takeTreeEx_ne_ioTreeEx_simg {X : Type (g+1)} {k : X → Beh.L.{g}}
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

private theorem takeTreeEx_ne_chooseTreeEx_simg {Y : Type (g+1)}
    {ktake : Y → Beh.L.{g}} {X : Type (g+1)} {k : X → Beh.L.{g}} :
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

private theorem chooseTreeEx_ne_takeTreeEx_simg {X : Type (g+1)} {k : X → Beh.L.{g}}
    {Y : Type (g+1)} {ktake : Y → Beh.L.{g}} :
    chooseTreeEx X k ≠ takeTreeEx Y ktake := by
  intro h
  exact takeTreeEx_ne_chooseTreeEx_simg h.symm

private theorem prefix_proph_ne_prefix_io_simg (fn fn0 : String) :
    prefix_proph ++ fn ≠ prefix_io ++ fn0 := by
  intro h
  have hd := congrArg String.toList h
  unfold prefix_proph prefix_io at hd
  simp at hd

private theorem exbeh_tau_inv_simg {t : Beh.L.{g}} {extr : ExTr.t.{g}} :
    paco2 ExBeh._of_itreeF Bot2 (Tau t) extr →
      extr = ExTr.abort ∨
        ∃ extr', extr = ExTr.tau extr' ∧ paco2 ExBeh._of_itreeF Bot2 t extr' := by
  intro H
  generalize htar : Tau t = tgt at H
  have HU := paco2_unfold ExBeh._of_itreeF ExBeh.of_itree_mon Bot2 tgt extr H
  cases HU with
  | sb_final retv =>
      exfalso
      exact ret_ne_tau_ex_simg htar.symm
  | sb_abort tgt =>
      exact Or.inl rfl
  | sb_tau t' evs STEP =>
      have ht : t = t' := tau_inj_ex_simg htar
      subst t'
      exact Or.inr ⟨evs, rfl, upaco_exbeh_to_exbeh STEP⟩
  | sb_hang O I fn args k =>
      exfalso
      exact ioTreeEx_ne_tau_simg (fn := prefix_io ++ fn) (args := args) (k := k)
        htar.symm
  | sb_interact O I fn args rv evs k TL =>
      exfalso
      exact ioTreeEx_ne_tau_simg (fn := fn) (args := args) (k := k) htar.symm
  | sb_choose X x k evs STEP =>
      exfalso
      exact chooseTreeEx_ne_tau_simg (X := X) (k := k) htar.symm
  | sb_take X k evs STEP =>
      exfalso
      exact takeTreeEx_ne_tau_simg (X := X) (k := k) htar.symm

private theorem exbeh_choose_inv_simg {X : Type (g+1)} {ktr : X → Beh.L.{g}}
    {extr : ExTr.t.{g}} :
    paco2 ExBeh._of_itreeF Bot2 (chooseTreeEx X ktr) extr →
      extr = ExTr.abort ∨
        ∃ x extr', extr = ExTr.choose X x extr' ∧
          paco2 ExBeh._of_itreeF Bot2 (ktr x) extr' := by
  intro H
  generalize htar : (chooseTreeEx X ktr : Beh.L.{g}) = tgt at H
  have HU := paco2_unfold ExBeh._of_itreeF ExBeh.of_itree_mon Bot2 tgt extr H
  cases HU with
  | sb_final retv =>
      exfalso
      exact ret_ne_chooseTreeEx_simg htar.symm
  | sb_abort tgt =>
      exact Or.inl rfl
  | sb_tau t evs STEP =>
      exfalso
      exact chooseTreeEx_ne_tau_simg htar
  | sb_hang O I fn args k =>
      exfalso
      exact chooseTreeEx_ne_ioTreeEx_simg htar
  | sb_interact O I fn args rv evs k TL =>
      exfalso
      exact chooseTreeEx_ne_ioTreeEx_simg htar
  | sb_choose X0 x k evs STEP =>
      unfold chooseTreeEx at htar
      repeat rw [itreeS.bind_trigger] at htar
      have ho := congrArg observe htar
      unfold Vis at ho
      simp at ho
      rcases ho with ⟨hX, hev, hk⟩
      subst hX
      cases hev
      have hkEq : (fun z : X => ktr z) = (fun z : X => k z) := eq_of_heq hk
      have hxEq : ktr x = k x := congrFun hkEq x
      exact Or.inr ⟨x, evs, rfl, hxEq ▸ upaco_exbeh_to_exbeh STEP⟩
  | sb_take X0 k evs STEP =>
      exfalso
      exact chooseTreeEx_ne_takeTreeEx_simg htar

private theorem exbeh_take_inv_simg {X : Type (g+1)} {ktr : X → Beh.L.{g}}
    {extr : ExTr.t.{g}} :
    paco2 ExBeh._of_itreeF Bot2 (takeTreeEx X ktr) extr →
      extr = ExTr.abort ∨
        ∃ extr', extr = ExTr.take X extr' ∧
          ∀ x, paco2 ExBeh._of_itreeF Bot2 (ktr x) extr' := by
  intro H
  generalize htar : (takeTreeEx X ktr : Beh.L.{g}) = tgt at H
  have HU := paco2_unfold ExBeh._of_itreeF ExBeh.of_itree_mon Bot2 tgt extr H
  cases HU with
  | sb_final retv =>
      exfalso
      exact ret_ne_takeTreeEx_simg htar.symm
  | sb_abort tgt =>
      exact Or.inl rfl
  | sb_tau t evs STEP =>
      exfalso
      exact takeTreeEx_ne_tau_simg htar
  | sb_hang O I fn args k =>
      exfalso
      exact takeTreeEx_ne_ioTreeEx_simg htar
  | sb_interact O I fn args rv evs k TL =>
      exfalso
      exact takeTreeEx_ne_ioTreeEx_simg htar
  | sb_choose X0 x k evs STEP =>
      exfalso
      exact takeTreeEx_ne_chooseTreeEx_simg htar
  | sb_take X0 k evs STEP =>
      unfold takeTreeEx at htar
      repeat rw [itreeS.bind_trigger] at htar
      have ho := congrArg observe htar
      unfold Vis at ho
      simp at ho
      rcases ho with ⟨hX, hev, hk⟩
      subst hX
      cases hev
      have hkEq : (fun z : X => ktr z) = (fun z : X => k z) := eq_of_heq hk
      refine Or.inr ⟨evs, rfl, ?_⟩
      intro x
      have hxEq : ktr x = k x := congrFun hkEq x
      exact hxEq ▸ upaco_exbeh_to_exbeh (STEP x)

private theorem exbeh_io_normal_inv_simg {O I : Type (g+1)} {fn : String}
    {arg : O} {ktr : I → Beh.L.{g}} {extr : ExTr.t.{g}} :
    paco2 ExBeh._of_itreeF Bot2 (ioTreeEx (prefix_io ++ fn) arg ktr) extr →
      extr = ExTr.abort ∨
        extr = ExTr.hang (hangE.obs_hang (prefix_io ++ fn) O arg) ∨
        ∃ ret extr', extr =
          ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg ret) extr' ∧
          paco2 ExBeh._of_itreeF Bot2 (ktr ret) extr' := by
  intro H
  generalize htar : (ioTreeEx (prefix_io ++ fn) arg ktr : Beh.L.{g}) = tgt at H
  have HU := paco2_unfold ExBeh._of_itreeF ExBeh.of_itree_mon Bot2 tgt extr H
  cases HU with
  | sb_final retv =>
      exfalso
      exact ret_ne_ioTreeEx_simg htar.symm
  | sb_abort tgt =>
      exact Or.inl rfl
  | sb_tau t evs STEP =>
      exfalso
      exact ioTreeEx_ne_tau_simg htar
  | sb_hang O0 I0 fn0 args0 k =>
      unfold ioTreeEx at htar
      repeat rw [itreeS.bind_trigger] at htar
      have ho := congrArg observe htar
      unfold Vis at ho
      simp at ho
      rcases ho with ⟨hX, hev, hk⟩
      apply coreE.noConfusion
        (P := ExTr.hang (hangE.obs_hang (prefix_io ++ fn0) O0 args0) =
            ExTr.abort ∨
          ExTr.hang (hangE.obs_hang (prefix_io ++ fn0) O0 args0) =
            ExTr.hang (hangE.obs_hang (prefix_io ++ fn) O arg) ∨
          ∃ ret extr', ExTr.hang (hangE.obs_hang (prefix_io ++ fn0) O0 args0) =
            ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg ret) extr' ∧
            paco2 ExBeh._of_itreeF Bot2 (ktr ret) extr') hX hev
      intro hO hI hfn hargs
      cases hO
      cases hI
      cases hargs
      exact Or.inr (Or.inl (by simp [hfn]))
  | sb_interact O0 I0 fn0 args0 rv evs k TL =>
      unfold ioTreeEx at htar
      repeat rw [itreeS.bind_trigger] at htar
      have ho := congrArg observe htar
      unfold Vis at ho
      simp at ho
      rcases ho with ⟨hX, hev, hk⟩
      apply coreE.noConfusion
        (P := ExTr.interact (outinE.obs_io fn0 O0 I0 args0 rv) evs =
            ExTr.abort ∨
          ExTr.interact (outinE.obs_io fn0 O0 I0 args0 rv) evs =
            ExTr.hang (hangE.obs_hang (prefix_io ++ fn) O arg) ∨
          ∃ ret extr', ExTr.interact (outinE.obs_io fn0 O0 I0 args0 rv) evs =
            ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg ret) extr' ∧
            paco2 ExBeh._of_itreeF Bot2 (ktr ret) extr') hX hev
      intro hO hI hfn hargs
      cases hO
      cases hI
      cases hargs
      have hkEq : (fun x : I => ktr x) = (fun x : I => k x) := eq_of_heq hk
      have hxEq : ktr rv = k rv := congrFun hkEq rv
      exact Or.inr (Or.inr ⟨rv, evs, by simp [hfn],
        hxEq ▸ upaco_exbeh_to_exbeh TL⟩)
  | sb_choose X x k evs STEP =>
      exfalso
      exact chooseTreeEx_ne_ioTreeEx_simg htar.symm
  | sb_take X k evs STEP =>
      exfalso
      exact takeTreeEx_ne_ioTreeEx_simg htar.symm

private theorem exbeh_io_proph_inv_simg {O I : Type (g+1)} {fn : String}
    {arg : O} {ktr : I → Beh.L.{g}} {extr : ExTr.t.{g}} :
    paco2 ExBeh._of_itreeF Bot2 (ioTreeEx (prefix_proph ++ fn) arg ktr) extr →
      extr = ExTr.abort ∨
        ∃ ret extr', extr =
          ExTr.interact (outinE.obs_io (prefix_proph ++ fn) O I arg ret) extr' ∧
          paco2 ExBeh._of_itreeF Bot2 (ktr ret) extr' := by
  intro H
  generalize htar : (ioTreeEx (prefix_proph ++ fn) arg ktr : Beh.L.{g}) = tgt at H
  have HU := paco2_unfold ExBeh._of_itreeF ExBeh.of_itree_mon Bot2 tgt extr H
  cases HU with
  | sb_final retv =>
      exfalso
      exact ret_ne_ioTreeEx_simg htar.symm
  | sb_abort tgt =>
      exact Or.inl rfl
  | sb_tau t evs STEP =>
      exfalso
      exact ioTreeEx_ne_tau_simg htar
  | sb_hang O0 I0 fn0 args0 k =>
      unfold ioTreeEx at htar
      repeat rw [itreeS.bind_trigger] at htar
      have ho := congrArg observe htar
      unfold Vis at ho
      simp at ho
      rcases ho with ⟨hX, hev, hk⟩
      apply coreE.noConfusion
        (P := ExTr.hang (hangE.obs_hang (prefix_io ++ fn0) O0 args0) =
            ExTr.abort ∨
          ∃ ret extr', ExTr.hang (hangE.obs_hang (prefix_io ++ fn0) O0 args0) =
            ExTr.interact (outinE.obs_io (prefix_proph ++ fn) O I arg ret) extr' ∧
            paco2 ExBeh._of_itreeF Bot2 (ktr ret) extr') hX hev
      intro hO hI hfn hargs
      exact False.elim (prefix_proph_ne_prefix_io_simg fn fn0 hfn)
  | sb_interact O0 I0 fn0 args0 rv evs k TL =>
      unfold ioTreeEx at htar
      repeat rw [itreeS.bind_trigger] at htar
      have ho := congrArg observe htar
      unfold Vis at ho
      simp at ho
      rcases ho with ⟨hX, hev, hk⟩
      apply coreE.noConfusion
        (P := ExTr.interact (outinE.obs_io fn0 O0 I0 args0 rv) evs =
            ExTr.abort ∨
          ∃ ret extr', ExTr.interact (outinE.obs_io fn0 O0 I0 args0 rv) evs =
            ExTr.interact (outinE.obs_io (prefix_proph ++ fn) O I arg ret) extr' ∧
            paco2 ExBeh._of_itreeF Bot2 (ktr ret) extr') hX hev
      intro hO hI hfn hargs
      cases hO
      cases hI
      cases hargs
      have hkEq : (fun x : I => ktr x) = (fun x : I => k x) := eq_of_heq hk
      have hxEq : ktr rv = k rv := congrFun hkEq rv
      exact Or.inr ⟨rv, evs, by simp [hfn], hxEq ▸ upaco_exbeh_to_exbeh TL⟩
  | sb_choose X x k evs STEP =>
      exfalso
      exact chooseTreeEx_ne_ioTreeEx_simg htar.symm
  | sb_take X k evs STEP =>
      exfalso
      exact takeTreeEx_ne_ioTreeEx_simg htar.symm

private theorem exbeh_ret_inv_simg {retv : Any.t.{g}} {extr : ExTr.t.{g}} :
    paco2 ExBeh._of_itreeF Bot2
      (Ret (E := coreE.{g}) (R := Any.t.{g}) retv) extr →
      extr = ExTr.abort ∨ extr = ExTr.done retv := by
  intro H
  generalize htar : (Ret (E := coreE.{g}) (R := Any.t.{g}) retv) = tgt at H
  have HU := paco2_unfold ExBeh._of_itreeF ExBeh.of_itree_mon Bot2 tgt extr H
  cases HU with
  | sb_final retv' =>
      have Hret : retv = retv' := ret_inj_ex_simg htar
      subst retv'
      exact Or.inr rfl
  | sb_abort tgt =>
      exact Or.inl rfl
  | sb_tau t evs STEP =>
      exfalso
      exact ret_ne_tau_ex_simg htar
  | sb_hang O I fn args k =>
      exfalso
      exact ret_ne_ioTreeEx_simg htar
  | sb_interact O I fn args rv evs k TL =>
      exfalso
      exact ret_ne_ioTreeEx_simg htar
  | sb_choose X x k evs STEP =>
      exfalso
      exact ret_ne_chooseTreeEx_simg htar
  | sb_take X k evs STEP =>
      exfalso
      exact ret_ne_takeTreeEx_simg htar

@[rocq_alias wsimg]
def wsimg (r : SimGExRel.{g}) (ps pt : Bool) (extr : ExTr.t.{g})
    (itr_src itr_tgt : Beh.L.{g}) : Prop :=
  paco2 ExBeh._of_itreeF Bot2 itr_tgt extr →
    paco5 _simg_ex r ps pt extr itr_src itr_tgt

@[rocq_alias wsimg_tau_src]
theorem wsimg_tau_src
    (r : SimGExRel.{g}) (ps pt : Bool) (extr : ExTr.t.{g})
    (itr_src itr_tgt : Beh.L.{g})
    (NEXT : wsimg r true pt extr itr_src itr_tgt) :
    wsimg r ps pt extr (Tau itr_src) itr_tgt := by
  intro HTGT
  apply paco5_fold
  exact _simg_ex.simg_ex_tauL ps pt true extr itr_src itr_tgt
    (simg_ex_paco_unfold (NEXT HTGT))

@[rocq_alias wsimg_take_src]
theorem wsimg_take_src
    (r : SimGExRel.{g}) (ps pt : Bool) (extr : ExTr.t.{g})
    (P : Type (g+1)) (ktr_src : P → Beh.L.{g}) (itr_tgt : Beh.L.{g})
    (NEXT : ∀ p : P, wsimg r true pt extr (ktr_src p) itr_tgt) :
    wsimg r ps pt extr
      (ITree.bind (ITree.trigger (E := coreE.{g}) P (coreE.Take P)) ktr_src)
      itr_tgt := by
  intro HTGT
  apply paco5_fold
  exact _simg_ex.simg_ex_takeL ps pt true P ktr_src itr_tgt extr
    (fun p => simg_ex_paco_unfold ((NEXT p) HTGT))

@[rocq_alias wsimg_choose_src]
theorem wsimg_choose_src
    (r : SimGExRel.{g}) (ps pt : Bool) (extr : ExTr.t.{g})
    (X : Type (g+1)) (ktr_src : X → Beh.L.{g}) (itr_tgt : Beh.L.{g})
    (NEXT : ∃ x : X, wsimg r true pt extr (ktr_src x) itr_tgt) :
    wsimg r ps pt extr
      (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) ktr_src)
      itr_tgt := by
  intro HTGT
  rcases NEXT with ⟨x, NEXT⟩
  apply paco5_fold
  exact _simg_ex.simg_ex_chooseL ps pt true X ktr_src itr_tgt extr x
    (simg_ex_paco_unfold (NEXT HTGT))

@[rocq_alias wsimg_tau_tgt]
theorem wsimg_tau_tgt
    (r : SimGExRel.{g}) (ps pt : Bool) (extr : ExTr.t.{g})
    (itr_src itr_tgt : Beh.L.{g})
    (NEXT :
      ∀ extr' (EQ : extr = ExTr.tau extr'),
        wsimg r ps true extr' itr_src itr_tgt) :
    wsimg r ps pt extr itr_src (Tau itr_tgt) := by
  intro HTGT
  rcases exbeh_tau_inv_simg HTGT with Habort | ⟨extr', Hextr, Hstep⟩
  · subst extr
    apply paco5_fold
    exact _simg_ex.simg_ex_abort ps pt itr_src (Tau itr_tgt)
  · subst extr
    apply paco5_fold
    exact _simg_ex.simg_ex_tauR ps pt true itr_src itr_tgt extr'
      (simg_ex_paco_unfold ((NEXT extr' rfl) Hstep))

@[rocq_alias wsimg_choose_tgt]
theorem wsimg_choose_tgt
    (r : SimGExRel.{g}) (ps pt : Bool) (extr : ExTr.t.{g})
    (X : Type (g+1)) (itr_src : Beh.L.{g}) (ktr_tgt : X → Beh.L.{g})
    (NEXT :
      ∀ x extr' (EQ : extr = ExTr.choose X x extr'),
        wsimg r ps true extr' itr_src (ktr_tgt x)) :
    wsimg r ps pt extr itr_src
      (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) ktr_tgt) := by
  intro HTGT
  rcases exbeh_choose_inv_simg HTGT with Habort | ⟨x, extr', Hextr, Hstep⟩
  · subst extr
    apply paco5_fold
    exact _simg_ex.simg_ex_abort ps pt itr_src
      (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) ktr_tgt)
  · subst extr
    apply paco5_fold
    exact _simg_ex.simg_ex_chooseR ps pt true X x itr_src ktr_tgt extr'
      (simg_ex_paco_unfold ((NEXT x extr' rfl) Hstep))

@[rocq_alias wsimg_take_tgt]
theorem wsimg_take_tgt
    (r : SimGExRel.{g}) (ps pt : Bool) (extr : ExTr.t.{g})
    (P : Type (g+1)) (itr_src : Beh.L.{g}) (ktr_tgt : P → Beh.L.{g})
    (NEXT :
      ∀ extr' (EQ : extr = ExTr.take P extr'),
        ∃ p : P, wsimg r ps true extr' itr_src (ktr_tgt p)) :
    wsimg r ps pt extr itr_src
      (ITree.bind (ITree.trigger (E := coreE.{g}) P (coreE.Take P)) ktr_tgt) := by
  intro HTGT
  rcases exbeh_take_inv_simg HTGT with Habort | ⟨extr', Hextr, Hstep⟩
  · subst extr
    apply paco5_fold
    exact _simg_ex.simg_ex_abort ps pt itr_src
      (ITree.bind (ITree.trigger (E := coreE.{g}) P (coreE.Take P)) ktr_tgt)
  · subst extr
    rcases NEXT extr' rfl with ⟨p, NEXTp⟩
    apply paco5_fold
    exact _simg_ex.simg_ex_takeR ps pt true P itr_src ktr_tgt extr' p
      (simg_ex_paco_unfold (NEXTp (Hstep p)))

@[rocq_alias wsimg_io_normal]
theorem wsimg_io_normal
    (r : SimGExRel.{g}) (ps pt : Bool) (extr : ExTr.t.{g})
    (fn : String) (O I : Type (g+1)) (arg : O)
    (ktr_src ktr_tgt : I → Beh.L.{g})
    (NEXT :
      ∀ extr' (ret : I)
        (EQ : extr =
          ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg ret) extr'),
        wsimg r true true extr' (ktr_src ret) (ktr_tgt ret)) :
    wsimg r ps pt extr
      (ITree.bind
        (ITree.trigger (E := coreE.{g}) I
          (coreE.IO (O := O) (I := I) fn arg)) ktr_src)
      (ITree.bind
        (ITree.trigger (E := coreE.{g}) I
          (coreE.IO (O := O) (I := I) (prefix_io ++ fn) arg)) ktr_tgt) := by
  intro HTGT
  rcases exbeh_io_normal_inv_simg HTGT with Habort | Hrest
  · subst extr
    apply paco5_fold
    exact _simg_ex.simg_ex_abort ps pt
      (ITree.bind
        (ITree.trigger (E := coreE.{g}) I
          (coreE.IO (O := O) (I := I) fn arg)) ktr_src)
      (ITree.bind
        (ITree.trigger (E := coreE.{g}) I
          (coreE.IO (O := O) (I := I) (prefix_io ++ fn) arg)) ktr_tgt)
  · rcases Hrest with Hhang | ⟨ret, extr', Hextr, Hstep⟩
    · subst extr
      apply paco5_fold
      exact _simg_ex.simg_ex_hang ps pt O I ktr_src ktr_tgt fn arg
    · subst extr
      apply paco5_fold
      exact _simg_ex.simg_ex_interact_normal ps pt true true O I ktr_src ktr_tgt
        fn arg ret extr' (simg_ex_paco_unfold ((NEXT extr' ret rfl) Hstep))

@[rocq_alias wsimg_io_proph]
theorem wsimg_io_proph
    (r : SimGExRel.{g}) (ps pt : Bool) (extr : ExTr.t.{g})
    (fn : String) (O I : Type (g+1)) (arg : O)
    (itr_src : Beh.L.{g}) (ktr_tgt : I → Beh.L.{g})
    (NEXT :
      ∀ extr' (ret : I)
        (EQ : extr =
          ExTr.interact (outinE.obs_io (prefix_proph ++ fn) O I arg ret) extr'),
        wsimg r ps true extr' itr_src (ktr_tgt ret)) :
    wsimg r ps pt extr itr_src
      (ITree.bind
        (ITree.trigger (E := coreE.{g}) I
          (coreE.IO (O := O) (I := I) (prefix_proph ++ fn) arg)) ktr_tgt) := by
  intro HTGT
  rcases exbeh_io_proph_inv_simg HTGT with Habort | ⟨ret, extr', Hextr, Hstep⟩
  · subst extr
    apply paco5_fold
    exact _simg_ex.simg_ex_abort ps pt itr_src
      (ITree.bind
        (ITree.trigger (E := coreE.{g}) I
          (coreE.IO (O := O) (I := I) (prefix_proph ++ fn) arg)) ktr_tgt)
  · subst extr
    apply paco5_fold
    exact _simg_ex.simg_ex_interact_proph ps pt true O I itr_src ktr_tgt fn arg ret
      extr' (simg_ex_paco_unfold ((NEXT extr' ret rfl) Hstep))

@[rocq_alias wsimg_ret]
theorem wsimg_ret
    (r : SimGExRel.{g}) (ps pt : Bool) (retv : Any.t.{g}) (extr : ExTr.t.{g}) :
    wsimg r ps pt extr
      (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)
      (Ret (E := coreE.{g}) (R := Any.t.{g}) retv) := by
  intro HTGT
  rcases exbeh_ret_inv_simg HTGT with Habort | Hdone
  · subst extr
    apply paco5_fold
    exact _simg_ex.simg_ex_abort ps pt
      (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)
      (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)
  · subst extr
    apply paco5_fold
    exact _simg_ex.simg_ex_ret ps pt retv

@[rocq_alias wsimg_endsim]
theorem wsimg_endsim
    (r : SimGExRel.{g}) (extr : ExTr.t.{g}) (itr_src itr_tgt : Beh.L.{g})
    (NEXT : paco2 ExBeh._of_itreeF Bot2 itr_tgt extr →
      r false false extr itr_src itr_tgt) :
    wsimg r true true extr itr_src itr_tgt := by
  intro HTGT
  apply paco5_fold
  exact _simg_ex.simg_ex_progress itr_src itr_tgt extr (Or.inr (NEXT HTGT))

end

end CRIS
