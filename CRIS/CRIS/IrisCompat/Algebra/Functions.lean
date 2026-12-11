/-
Copyright (c) 2026 Iris-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Algebra.Functions
public import CRIS.IrisCompat.Algebra.LocalUpdates
public import CRIS.IrisCompat.Algebra.Updates
meta import Iris.Std.RocqPorting

@[expose] public section

namespace Iris.Discrete

open Iris.Discrete.CMRA

/-!
# Discrete Function CMRA Helpers (setoid-free)

Following the simplified Coq `iris/algebra/functions.v`: dependent insertion,
singleton functions, lookup lemmas, and pointwise update lemmas using
Leibniz equality.
-/

@[rocq_alias cris.discrete_fun]
abbrev DiscreteFun {A : Type u} (B : A → Type v) : Type (max u v) := (x : A) → B x

infixr:25 " -d> " => fun A B => DiscreteFun (A := A) (fun _ => B)

export Iris (discreteFunInsert discreteFunSingleton)

section funcs

variable [DecidableEq A] {B : A → Type v}

@[simp, rocq_alias cris.discrete_fun_lookup_insert]
theorem discreteFunLookupInsert (f : DiscreteFun B) (x : A) (y : B x) :
    discreteFunInsert x y f x = y :=
  Iris.discreteFunInsert_self f x y

@[simp, rocq_alias cris.discrete_fun_lookup_insert_ne]
theorem discreteFunLookupInsert_ne (f : DiscreteFun B) {x x' : A} (y : B x)
    (h : x ≠ x') : discreteFunInsert x y f x' = f x' :=
  Iris.discreteFunInsert_of_ne f x x' y h

end funcs

section discreteFunCMRA

variable {A : Type u} {B : A → Type v} [∀ x, UCMRA (B x)]

@[simp, rocq_alias cris.discrete_fun_lookup_op]
theorem discreteFunLookupOp (f g : DiscreteFun B) (x : A) : (f • g) x = f x • g x :=
  rfl

@[rocq_alias cris.discrete_fun_included_spec_1]
theorem discreteFunIncludedSpec1 (f g : DiscreteFun B) (x : A) :
    f ≼ g → f x ≼ g x := by
  rintro ⟨h, EQ⟩
  exact ⟨h x, congrFun EQ x⟩

end discreteFunCMRA

section pointwiseUpdates

variable {A : Type u} {B : A → Type v} [∀ x, UCMRA (B x)]

@[rocq_alias cris.discrete_fun_update]
theorem discreteFunUpdate (f g : DiscreteFun B) :
    (∀ a, f a ~~>₀ g a) → (f : DiscreteFun B) ~~>₀ g := by
  intro h mz hv
  intro x
  cases mz with
  | none =>
    have : ✓ ((f : DiscreteFun B) •? none) x := hv x
    show ✓ ((g : DiscreteFun B) •? none) x
    exact h x none this
  | some mf =>
    have : ✓ ((f : DiscreteFun B) •? some mf) x := hv x
    have hvx : ✓ (f x •? some (mf x)) := this
    have := h x (some (mf x)) hvx
    show ✓ ((g : DiscreteFun B) •? some mf) x
    exact this

@[rocq_alias cris.discrete_fun_local_update]
theorem discreteFunLocalUpdate (f g f' g' : DiscreteFun B) :
    (∀ a, (f a, g a) ~l~>₀ (f' a, g' a)) →
      (f, g) ~l~>₀ (f', g') := by
  intro h mz hv heq
  constructor
  · intro a
    cases mz with
    | none =>
        exact (h a none (hv a) (congrFun heq a)).1
    | some mf =>
        exact (h a (some (mf a)) (hv a) (congrFun heq a)).1
  · funext a
    cases mz with
    | none =>
        exact (h a none (hv a) (congrFun heq a)).2
    | some mf =>
        exact (h a (some (mf a)) (hv a) (congrFun heq a)).2

end pointwiseUpdates

section cmra

variable [DecidableEq A] {B : A → Type v} [∀ x, UCMRA (B x)]

@[simp, rocq_alias cris.discrete_fun_lookup_singleton]
theorem discreteFunLookupSingleton (x : A) (y : B x) :
    discreteFunSingleton x y x = y :=
  Iris.discreteFunSingleton_self y

@[simp, rocq_alias cris.discrete_fun_lookup_singleton_ne]
theorem discreteFunLookupSingleton_ne {x x' : A} (y : B x) (h : x ≠ x') :
    discreteFunSingleton x y x' = unit :=
  Iris.discreteFunSingleton_of_ne y h

@[rocq_alias cris.discrete_fun_singleton_valid]
theorem discreteFunSingletonValid (x : A) (y : B x) :
    ✓ discreteFunSingleton x y ↔ ✓ y :=
  Iris.discreteFunSingleton_valid_iff y

@[rocq_alias cris.discrete_fun_singleton_op]
theorem discreteFunSingletonOp (x : A) (y₁ y₂ : B x) :
    discreteFunSingleton x y₁ • discreteFunSingleton x y₂ =
      discreteFunSingleton x (y₁ • y₂) :=
  Iris.discreteFunSingleton_op_eq y₁ y₂

@[rocq_alias cris.discrete_fun_singleton_update]
theorem discreteFunSingletonUpdate (x : A) {y₁ y₂ : B x} (h : y₁ ~~>₀ y₂) :
    discreteFunSingleton x y₁ ~~>₀ discreteFunSingleton x y₂ := by
  apply discreteFunUpdate
  intro a
  by_cases hxa : x = a
  · subst a
    rw [discreteFunLookupSingleton, discreteFunLookupSingleton]
    exact h
  · rw [discreteFunLookupSingleton_ne _ hxa, discreteFunLookupSingleton_ne _ hxa]
    exact Update.id

omit [DecidableEq A] in
/-- Pointwise `CoreId` lifts to the discrete-function CMRA. -/
@[rocq_alias cris.discrete_fun_core_id]
theorem discreteFun_core_id (f : DiscreteFun B) (Hf : ∀ x, CoreId (f x)) :
    CoreId f where
  core_id := by
    show CMRA.pcore f = some f
    show some (fun x => CMRA.core (f x)) = some f
    have hext : (fun x => CMRA.core (f x)) = f := by
      funext x
      have hcore := (Hf x).core_id
      have heq : CMRA.pcore (f x) = some (CMRA.core (f x)) :=
        CMRA.pcore_eq_core _
      have heq' : some (CMRA.core (f x)) = some (f x) := heq.symm.trans hcore
      exact Option.some.inj heq'
    rw [hext]

theorem discreteFunSingleton_core_id (x : A) (y : B x) [CoreId y] :
    CoreId (discreteFunSingleton x y) := Iris.instDiscreteFunSingletonCoreId x y

end cmra

end Iris.Discrete
