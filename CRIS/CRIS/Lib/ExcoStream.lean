/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Std.Streams
public import Paco.paco2
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Stream closure helper

Lean port of `theories/lib/exco_stream.v`, adapted to the existing
function-based `Iris.Std.stream` representation.
-/

namespace CRIS

open Iris.Std
open Paco

abbrev stream (T : Type u) : Type u := Iris.Std.stream T

@[rocq_alias _stream]
inductive _stream (T : Type u) (B : Type v) : Type (max u v) where
  | scons (t : T) (s : B)

def sfix_lookup {T : Type u} {X : Type v} (f : X → _stream T X) : Nat → X → T
  | 0, x =>
      match f x with
      | _stream.scons t _ => t
  | n + 1, x =>
      match f x with
      | _stream.scons _ x' => sfix_lookup f n x'

@[rocq_alias sfix]
def sfix {T : Type u} {X : Type v} (f : X → _stream T X) (x : X) : stream T where
  lookup n := sfix_lookup f n x

@[rocq_alias stream_unfold]
theorem stream_unfold {T : Type u} (s : stream T) :
    s = scons (shead s) (stail s) := by
  apply stream_ext
  intro n
  cases n <;> rfl

@[rocq_alias sfix_unfold]
theorem sfix_unfold {T : Type u} {X : Type v} (f : X → _stream T X) (x : X) :
    sfix f x =
      match f x with
      | _stream.scons t x' => scons t (sfix f x') := by
  apply stream_ext
  intro n
  cases h : f x with
  | scons t x' =>
      cases n <;> simp [sfix, sfix_lookup, Iris.Std.scons, h]

@[rocq_alias _sclos]
inductive _sclos {T : Type u} {X : Type v} (R : X → _stream T X → Prop)
    (self : X → stream T → Prop) : X → stream T → Prop where
  | sclos_intro (x : X) (t : T) (x' : X) (s : stream T)
      (REL : R x (_stream.scons t x'))
      (INF : self x' s) :
      _sclos R self x (scons t s)

@[rocq_alias sclos]
def sclos {T : Type u} {X : Type v} (R : X → _stream T X → Prop) :
    X → stream T → Prop :=
  paco2 (_sclos R) Bot2

@[rocq_alias sclos_mon]
theorem sclos_mon {T : Type u} {X : Type v} (R : X → _stream T X → Prop) :
    monotone2 (_sclos R) := by
  intro x s r r' h le
  cases h with
  | sclos_intro t x' s REL INF =>
      exact _sclos.sclos_intro x t x' s REL (le x' s INF)

@[rocq_alias sclos_fix]
def sclos_fix {T : Type u} {X : Type v} {ur : X → _stream T X → Prop}
    (STEP : ∀ x, { ux : _stream T X // ur x ux }) (x : X) : stream T :=
  sfix (fun x => (STEP x).1) x

@[rocq_alias sclos_coind]
noncomputable opaque sclos_coind {T : Type u} {X : Type v}
    {ur : X → _stream T X → Prop}
    (STEP : ∀ x, { ux : _stream T X // ur x ux }) (x : X) :
    { s : stream T // sclos ur x s } := by
  refine ⟨sclos_fix STEP x, ?_⟩
  let l : X → stream T → Prop := fun x s => s = sclos_fix STEP x
  have ACC : l <2== sclos ur := by
    apply paco2_acc (_sclos ur)
    intro rr _INC CIH x s EQS
    subst s
    apply paco2_fold
    rcases EQ : STEP x with ⟨ux, REL⟩
    cases ux with
    | scons t x' =>
        rw [sclos_fix, sfix_unfold, EQ]
        exact _sclos.sclos_intro x t x' (sclos_fix STEP x') REL
          (Or.inr (CIH x' (sclos_fix STEP x') rfl))
  exact ACC x (sclos_fix STEP x) rfl

end CRIS
