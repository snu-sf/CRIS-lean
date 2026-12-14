/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Batteries.Data.List.Perm
public import Iris.Std.Positives
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # CompCert error monad

The error-code and result fragment of `CompCert-intptr/lib/Errors.v` used by
the ClightPlus front end.
-/

namespace ClightPlus.Errors

@[rocq_alias Errors.errcode]
inductive errcode : Type where
  | MSG (s : String)
  | CTX (id : Pos)
  | POS (p : Pos)
  deriving DecidableEq, Repr

export errcode (MSG CTX POS)

@[rocq_alias Errors.errmsg]
abbrev errmsg := List errcode

@[rocq_alias Errors.msg]
def msg (s : String) : errmsg := [MSG s]

@[rocq_alias Errors.res]
inductive res (A : Type u) : Type u where
  | OK (a : A)
  | Error (msg : errmsg)
  deriving DecidableEq, Repr

export res (OK Error)

@[rocq_alias Errors.bind]
def bind {A B : Type} (f : res A) (g : A → res B) : res B :=
  match f with
  | OK x => g x
  | Error msg => Error msg

@[rocq_alias Errors.bind2]
def bind2 {A B C : Type} (f : res (A × B)) (g : A → B → res C) :
    res C :=
  match f with
  | OK (x, y) => g x y
  | Error msg => Error msg

@[rocq_alias Errors.bind_inversion]
theorem bind_inversion {A B : Type} (f : res A) (g : A → res B)
    (y : B) (H : bind f g = OK y) :
    ∃ x, f = OK x ∧ g x = OK y := by
  cases f with
  | Error msg => simp [bind] at H
  | OK x =>
      exact ⟨x, rfl, by simpa [bind] using H⟩

@[rocq_alias Errors.bind2_inversion]
theorem bind2_inversion {A B C : Type} (f : res (A × B))
    (g : A → B → res C) (z : C) (H : bind2 f g = OK z) :
    ∃ x y, f = OK (x, y) ∧ g x y = OK z := by
  cases f with
  | Error msg => simp [bind2] at H
  | OK p =>
      rcases p with ⟨x, y⟩
      exact ⟨x, y, rfl, by simpa [bind2] using H⟩

@[rocq_alias Errors.assertion_failed]
def assertion_failed {A : Type} : res A := Error (msg "Assertion failed")

@[rocq_alias Errors.mmap]
def mmap {A B : Type} (f : A → res B) : List A → res (List B)
  | [] => OK []
  | hd :: tl =>
      match f hd with
      | Error msg => Error msg
      | OK hd' =>
          match mmap f tl with
          | Error msg => Error msg
          | OK tl' => OK (hd' :: tl')

@[rocq_alias Errors.mmap_inversion]
theorem mmap_inversion {A B : Type} (f : A → res B) (l : List A)
    (l' : List B) (H : mmap f l = OK l') :
    List.Forall₂ (fun x y => f x = OK y) l l' := by
  induction l generalizing l' with
  | nil =>
      simp [mmap] at H
      subst l'
      exact .nil
  | cons hd tl IH =>
      simp only [mmap] at H
      cases HF : f hd with
      | Error msg => simp [HF] at H
      | OK hd' =>
          simp only [HF] at H
          cases HT : mmap f tl with
          | Error msg => simp [HT] at H
          | OK tl' =>
              simp only [HT] at H
              cases H
              exact .cons HF (IH tl' HT)

end ClightPlus.Errors
