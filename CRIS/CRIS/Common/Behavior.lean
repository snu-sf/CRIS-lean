/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Events
public import Paco.paco2

@[expose] public section

set_option linter.style.nameCheck false

namespace CRIS

open itreeS
open Paco

/-! # Behaviors for CRIS interaction trees

Lean port of `theories/common/Behavior.v`.

The Coq trace type is coinductive.  Lean represents it with the same
polynomial-M encoding already used by `itreeS.itree`.
-/

/-! ## Observable traces -/

@[rocq_alias outinE]
inductive outinE.{g} : Type (g+2) where
  | obs_io (fn : String) (O I : Type (g+1)) (args : O) (rv : I)

@[rocq_alias hangE]
inductive hangE.{g} : Type (g+2) where
  | obs_hang (fn : String) (O : Type (g+1)) (args : O)

namespace Tr

inductive Shape.{g} : Type (g+2) where
  | done (retv : Any.t.{g})
  | abort
  | spin
  | hang (e : hangE.{g})
  | interact (hd : outinE.{g})
  | error

def Children.{g} : Shape.{g} → Type (g+2)
  | .done _ => PEmpty.{g+3}
  | .abort => PEmpty.{g+3}
  | .spin => PEmpty.{g+3}
  | .hang _ => PEmpty.{g+3}
  | .interact _ => PUnit.{g+3}
  | .error => PEmpty.{g+3}

def P.{g} : PFunctor :=
  ⟨Shape.{g}, Children.{g}⟩

@[rocq_alias Tr.t]
abbrev t.{g} : Type _ :=
  P.{g}.M

def mk.{g} (shape : Shape.{g}) (children : Children.{g} shape → t.{g}) : t.{g} :=
  PFunctor.M.mk ⟨shape, children⟩

@[rocq_alias Tr.done]
def done (retv : Any.t.{g}) : t.{g} :=
  mk (.done retv) (fun i => nomatch i)

@[rocq_alias Tr.abort]
def abort : t.{g} :=
  mk .abort (fun i => nomatch i)

@[rocq_alias Tr.spin]
def spin : t.{g} :=
  mk .spin (fun i => nomatch i)

@[rocq_alias Tr.hang]
def hang (e : hangE.{g}) : t.{g} :=
  mk (.hang e) (fun i => nomatch i)

@[rocq_alias Tr.interact]
def interact (hd : outinE.{g}) (tl : t.{g}) : t.{g} :=
  mk (.interact hd) (fun _ => tl)

@[rocq_alias Tr.error]
def error : t.{g} :=
  mk .error (fun i => nomatch i)

/-- Only a finite prefix of completed I/O events can lead to an error. -/
@[rocq_alias Tr.has_error]
inductive has_error.{g} : t.{g} → Prop where
  | error_here : has_error error
  | error_interact (hd : outinE.{g}) (tl : t.{g}) (ERR : has_error tl) :
      has_error (interact hd tl)

end Tr

namespace Beh

abbrev L.{g} :=
  Citree.{g} coreE.{g} Any.t.{g}

@[rocq_alias Beh.t]
abbrev t.{g} : Type _ :=
  Tr.t.{g} → Prop

@[rocq_alias Beh.improves]
def improves (src tgt : t.{g}) : Prop :=
  tgt <1= src

@[rocq_alias Beh.safe]
def safe (b : t.{g}) : Prop :=
  ∀ tr, b tr → ¬ Tr.has_error tr

@[rocq_alias Beh.improves_safe]
theorem improves_safe (src tgt : t.{g}) (INCL : improves src tgt) (SAFE : safe src) :
    safe tgt :=
  fun tr H => SAFE tr (INCL tr H)

-- There is no unconditional rule for error. An empty Take admits every trace
-- via sb_take, including error. An empty Choose does not.
@[rocq_alias Beh._state_spin]
inductive _state_spin.{g} (state_spin : L.{g} → Prop) : L.{g} → Prop where
  | state_spin_tau (t : L.{g}) (SPIN : state_spin t) :
      _state_spin state_spin (Tau t)
  | state_spin_choose (X : Type (g+1))
      (k : X → L.{g})
      (SPIN : ∃ x : X, state_spin (k x)) :
      _state_spin state_spin
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) k)
  | state_spin_take (X : Type (g+1))
      (k : X → L.{g})
      (SPIN : ∀ x : X, state_spin (k x)) :
      _state_spin state_spin
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Take X)) k)

@[rocq_alias Beh.state_spin]
def state_spin : L.{g} → Prop :=
  paco1 _state_spin Bot1

@[rocq_alias Beh.state_spin_mon]
theorem state_spin_mon : monotone1 (α := L.{g}) _state_spin := by
  intro x r r' h le
  cases h with
  | state_spin_tau t SPIN =>
      exact _state_spin.state_spin_tau t (le t SPIN)
  | state_spin_choose X k SPIN =>
      rcases SPIN with ⟨x, hx⟩
      exact _state_spin.state_spin_choose X k ⟨x, le (k x) hx⟩
  | state_spin_take X k SPIN =>
      exact _state_spin.state_spin_take X k (fun x => le (k x) (SPIN x))

@[rocq_alias Beh._of_itreeF]
inductive _of_itreeF.{g} (coself self : L.{g} → Tr.t.{g} → Prop) :
    L.{g} → Tr.t.{g} → Prop where
  | sb_final (retv : Any.t.{g}) :
      _of_itreeF coself self
        (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)
        (Tr.done retv)
  | sb_abort (t : L.{g}) :
      _of_itreeF coself self t Tr.abort
  | sb_spin (t : L.{g}) (SPIN : state_spin t) :
      _of_itreeF coself self t Tr.spin
  | sb_tau (t : L.{g}) (evs : Tr.t.{g}) (STEP : self t evs) :
      _of_itreeF coself self (Tau t) evs
  | sb_hang (O I : Type (g+1)) (fn : String) (args : O)
      (k : I → L.{g}) :
      _of_itreeF coself self
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) fn args)) k)
        (Tr.hang (hangE.obs_hang fn O args))
  | sb_interact (O I : Type (g+1)) (fn : String) (args : O)
      (rv : I) (evs : Tr.t.{g}) (k : I → L.{g})
      (TL : coself (k rv) evs) :
      _of_itreeF coself self
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) fn args)) k)
        (Tr.interact (outinE.obs_io fn O I args rv) evs)
  | sb_choose (X : Type (g+1))
      (k : X → L.{g}) (evs : Tr.t.{g})
      (x : X) (STEP : self (k x) evs) :
      _of_itreeF coself self
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) k) evs
  | sb_take (X : Type (g+1))
      (k : X → L.{g}) (evs : Tr.t.{g})
      (STEP : ∀ x : X, self (k x) evs) :
      _of_itreeF coself self
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Take X)) k) evs

@[rocq_alias Beh._of_itree]
inductive _of_itree.{g} (coself : L.{g} → Tr.t.{g} → Prop) :
    L.{g} → Tr.t.{g} → Prop where
  | sb_final (retv : Any.t.{g}) :
      _of_itree coself
        (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)
        (Tr.done retv)
  | sb_abort (t : L.{g}) :
      _of_itree coself t Tr.abort
  | sb_spin (t : L.{g}) (SPIN : state_spin t) :
      _of_itree coself t Tr.spin
  | sb_tau (t : L.{g}) (evs : Tr.t.{g}) (STEP : _of_itree coself t evs) :
      _of_itree coself (Tau t) evs
  | sb_hang (O I : Type (g+1)) (fn : String) (args : O)
      (k : I → L.{g}) :
      _of_itree coself
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) fn args)) k)
        (Tr.hang (hangE.obs_hang fn O args))
  | sb_interact (O I : Type (g+1)) (fn : String) (args : O)
      (rv : I) (evs : Tr.t.{g}) (k : I → L.{g})
      (TL : coself (k rv) evs) :
      _of_itree coself
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) fn args)) k)
        (Tr.interact (outinE.obs_io fn O I args rv) evs)
  | sb_choose (X : Type (g+1))
      (k : X → L.{g}) (evs : Tr.t.{g})
      (x : X) (STEP : _of_itree coself (k x) evs) :
      _of_itree coself
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) k) evs
  | sb_take (X : Type (g+1))
      (k : X → L.{g}) (evs : Tr.t.{g})
      (STEP : ∀ x : X, _of_itree coself (k x) evs) :
      _of_itree coself
        (ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Take X)) k) evs

@[rocq_alias Beh.of_itree]
def of_itree : L.{g} → Tr.t.{g} → Prop :=
  paco2 _of_itree Bot2

theorem _of_itreeF_mono {coself coself' self self' : L.{g} → Tr.t.{g} → Prop}
    (hcoself : coself <2= coself') (hself : self <2= self') :
    _of_itreeF coself self <2= _of_itreeF coself' self' := by
  intro tr evs h
  cases h with
  | sb_final retv =>
      exact _of_itreeF.sb_final retv
  | sb_abort tr =>
      exact _of_itreeF.sb_abort tr
  | sb_spin tr SPIN =>
      exact _of_itreeF.sb_spin tr SPIN
  | sb_tau tr evs STEP =>
      exact _of_itreeF.sb_tau tr evs (hself tr evs STEP)
  | sb_hang O I fn args k =>
      exact _of_itreeF.sb_hang O I fn args k
  | sb_interact O I fn args r evs k TL =>
      exact _of_itreeF.sb_interact O I fn args r evs k
        (hcoself (k r) evs TL)
  | sb_choose X k evs x STEP =>
      exact _of_itreeF.sb_choose X k evs x (hself (k x) evs STEP)
  | sb_take X k evs STEP =>
      exact _of_itreeF.sb_take X k evs (fun x => hself (k x) evs (STEP x))

@[rocq_alias Beh._of_itree_intro]
theorem _of_itree_intro {coself : L.{g} → Tr.t.{g} → Prop}
    {tr : L.{g}} {evs : Tr.t.{g}}
    (REL : _of_itreeF coself (_of_itree coself) tr evs) :
    _of_itree coself tr evs := by
  cases REL with
  | sb_final retv =>
      exact _of_itree.sb_final retv
  | sb_abort tr =>
      exact _of_itree.sb_abort tr
  | sb_spin tr SPIN =>
      exact _of_itree.sb_spin tr SPIN
  | sb_tau tr evs STEP =>
      exact _of_itree.sb_tau tr evs STEP
  | sb_hang O I fn args k =>
      exact _of_itree.sb_hang O I fn args k
  | sb_interact O I fn args r evs k TL =>
      exact _of_itree.sb_interact O I fn args r evs k TL
  | sb_choose X k evs x STEP =>
      exact _of_itree.sb_choose X k evs x STEP
  | sb_take X k evs STEP =>
      exact _of_itree.sb_take X k evs STEP

@[rocq_alias Beh.of_itree_tarski]
theorem of_itree_tarski {coself rel : L.{g} → Tr.t.{g} → Prop}
    (FIX : _of_itreeF coself rel <2= rel) :
    _of_itree coself <2= rel := by
  intro tr evs h
  induction h with
  | sb_final retv =>
      exact FIX _ _ (_of_itreeF.sb_final retv)
  | sb_abort tr =>
      exact FIX _ _ (_of_itreeF.sb_abort tr)
  | sb_spin tr SPIN =>
      exact FIX _ _ (_of_itreeF.sb_spin tr SPIN)
  | sb_tau tr evs _ ih =>
      exact FIX _ _ (_of_itreeF.sb_tau tr evs ih)
  | sb_hang O I fn args k =>
      exact FIX _ _ (_of_itreeF.sb_hang O I fn args k)
  | sb_interact O I fn args r evs k TL =>
      exact FIX _ _ (_of_itreeF.sb_interact O I fn args r evs k TL)
  | sb_choose X k evs x _ ih =>
      exact FIX _ _ (_of_itreeF.sb_choose X k evs x ih)
  | sb_take X k evs _ ih =>
      exact FIX _ _ (_of_itreeF.sb_take X k evs ih)

@[rocq_alias Beh.of_itree_mon]
theorem of_itree_mon : monotone2 (β := fun _ : L.{g} => Tr.t.{g}) _of_itree := by
  intro tr evs r r' h le
  exact of_itree_tarski (coself := r) (rel := _of_itree r') (by
    intro tr evs REL
    exact _of_itree_intro
      (_of_itreeF_mono le (fun _ _ h => h) tr evs REL)) tr evs h

@[rocq_alias Beh.of_itree_ind]
theorem of_itree_ind (P : L.{g} → Tr.t.{g} → Prop)
    (SIM : _of_itreeF of_itree (fun tr evs => of_itree tr evs ∧ P tr evs) <2= P) :
    of_itree <2= P := by
  intro tr evs h
  have hunfold :
      _of_itree (upaco2 _of_itree Bot2) tr evs :=
    paco2_unfold _of_itree of_itree_mon Bot2 tr evs h
  have hrel :
      (fun tr evs => of_itree tr evs ∧ P tr evs) tr evs :=
    of_itree_tarski
      (coself := upaco2 _of_itree Bot2)
      (rel := fun tr evs => of_itree tr evs ∧ P tr evs)
      (by
        intro tr evs REL
        constructor
        · apply paco2_fold
          exact _of_itree_intro
            (_of_itreeF_mono (fun _ _ h => h)
              (fun tr evs h => paco2_unfold _of_itree of_itree_mon Bot2 tr evs h.1)
              tr evs REL)
        · apply SIM
          exact _of_itreeF_mono
            (fun tr evs h => by
              cases h with
              | inl hp => exact hp
              | inr hbot => exact False.elim hbot)
            (fun _ _ h => h) tr evs REL)
      tr evs hunfold
  exact hrel.2

end Beh

end CRIS
