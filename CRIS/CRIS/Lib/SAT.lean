/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Lib.StdAxioms
public import CRIS.Lib.sflib
public meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS

/-! # Stratified Algebraic Theories (CRIS port)

Lean port of `theories/lib/SAT.v`.

This file provides the syntax+atoms infrastructure for stratified syntactic
propositions used by `sProp.v`.  It defines:

* `SAT.t` — a syntax with atoms (operators with arities).
* `GAT.t` — a global algebraic theory: a `Nat`-indexed family of `SAT.t`s.
* `GTerm.t` — stratified terms over a `GAT.t`.
* `SATIntp.t` and `GATIntp.t` — interpretations into a semantic domain.
* `GTermSem.t` — semantics of stratified terms.
* `SATRed` — basic reduction lemmas.
-/

/-- A level is a natural number (stratification level). -/
@[rocq_alias level]
abbrev level : Type := Nat

/-! ## SAT — Stratified Algebraic Theory -/

namespace SAT

/-- A *syntax with atoms*: a type of operators and a per-operator arity that
may depend on the previous-level term type.  Marked as a typeclass so that
operators can be inferred from the operator value, mirroring Coq's
`SAT.t` class.

Universe polymorphic: `ops : Type u` lives at level `u`, and `arity` takes
a previous-level type at level `u` and returns a type at level `u`.  Coq's
implicit `Type` polymorphism is mirrored here via the explicit `.{u}`
parameter. -/
@[rocq_alias SAT.t]
class t.{u} : Type (u+1) where
  ops : Type u
  arity : ops → Type u → Type u

/-- The empty SAT: no operators. -/
@[rocq_alias SAT.emp, reducible]
def emp.{u} : t.{u} where
  ops := PEmpty
  arity op _ := op.elim

end SAT

/-! ## GAT — Global Algebraic Theory -/

namespace GAT

/-- A *global algebraic theory*: a `Nat`-indexed family of `SAT.t`s. -/
@[rocq_alias GAT.t]
class t.{u} : Type (u+1) where
  __GATOM : Nat → SAT.t.{u}

/-- Coercion exposing the underlying `Nat → SAT.t` of a `GAT.t`. -/
@[reducible] instance : CoeFun GAT.t.{u} (fun _ => Nat → SAT.t.{u}) where
  coe α := α.__GATOM

/-- `inG F GF` says that the SAT `F` appears in the GAT `GF` at some index. -/
@[rocq_alias GAT.inG]
class inG.{u} (F : SAT.t.{u}) (GF : t.{u}) : Type u where
  inG_id : Nat
  inG_prf : F = GF.__GATOM inG_id

/-- The empty GAT: every level is the empty SAT. -/
@[rocq_alias GAT.emp, reducible]
def emp.{u} : t.{u} where
  __GATOM _ := SAT.emp.{u}

end GAT

/-! ## GTerm — Stratified terms -/

namespace GTerm

/-- Raw term constructor: either a lift of a previous-level term or an
operator from one of the SATs in `α`. -/
@[rocq_alias GTerm.term]
inductive term.{u} (α : GAT.t.{u}) (term_prev : Type u) : Type u
  | _lift (p : term_prev) : term α term_prev
  | _cur (i : Nat) (op : (α.__GATOM i).ops)
         (args : (α.__GATOM i).arity op term_prev → term α term_prev) :
      term α term_prev

/-- Type of "previous-level" terms: empty at level 0, `term` at level `n+1`. -/
@[rocq_alias GTerm._t]
def _t.{u} (α : GAT.t.{u}) : level → Type u
  | 0     => PEmpty
  | n + 1 => term α (_t α n)

/-- The previous-level term type. -/
@[rocq_alias GTerm.t_prev]
def t_prev.{u} (α : GAT.t.{u}) (n : level) : Type u := _t α n

/-- The current-level term type. -/
@[rocq_alias GTerm.t]
def t.{u} (α : GAT.t.{u}) (n : level) : Type u := t_prev α (n + 1)

/-- Lift a level-`n` term to level `n+1`. -/
@[rocq_alias GTerm.lift]
def lift.{u} {α : GAT.t.{u}} {n : level} (p : t α n) : t α (n + 1) :=
  term._lift p

/-- Iterated lift by `k` levels. -/
@[rocq_alias GTerm.liftn]
def liftn.{u} {α : GAT.t.{u}} (k : Nat) {n : level} (p : t α n) : t α (k + n) :=
  match k with
  | 0      => (Nat.zero_add n).symm ▸ p
  | k' + 1 => (Nat.succ_add k' n).symm ▸ lift (n := k' + n) (liftn k' p)

/-- Build a term using an operator from a SAT contained in the GAT. -/
@[rocq_alias GTerm.cur]
def cur.{u} {α : GAT.t.{u}} {A : SAT.t.{u}} [H : GAT.inG A α] {n : level}
    (op : A.ops) (args : A.arity op (t_prev α n) → t α n) : t α n := by
  obtain ⟨i, hi⟩ := H
  subst hi
  exact term._cur i op args

end GTerm

/-! ## SATIntp — Interpretation of a single SAT -/

namespace SATIntp

/-- An interpretation of `A : SAT.t` into a semantic domain `Δ`, given a
fixed ambient GAT `α`. -/
@[rocq_alias SATIntp.t]
class t.{u, v} (Δ : Type v) (α : GAT.t.{u}) (A : SAT.t.{u}) : Type (max u v) where
  sem :
    ∀ (n : level) (op : A.ops)
      (_args : A.arity op (GTerm.t_prev α n) → GTerm.t α n)
      (_Args : A.arity op (GTerm.t_prev α n) → Δ),
      Δ

end SATIntp

/-! ## GATIntp — Interpretation of an entire GAT -/

namespace GATIntp

/-- An interpretation of every SAT in `α` into a semantic domain `Δ`. -/
@[rocq_alias GATIntp.t]
class t.{u, v} (Δ : Type v) (α : GAT.t.{u}) : Type (max u v) where
  gsem : ∀ i, SATIntp.t Δ α (α.__GATOM i)

/-- `inG A α B β` says that the interpretation `B` of `A` appears in the
interpretation `β` of `α` at the corresponding index. -/
@[rocq_alias GATIntp.inG]
class inG.{u, v} (Δ : Type v) (A : SAT.t.{u}) (α : GAT.t.{u})
    (B : SATIntp.t Δ α A) (β : t Δ α) [INA : GAT.inG A α] : Prop where
  inG_prf :
    @Eq.rec _ A (fun X _ => SATIntp.t Δ α X) B _ INA.inG_prf
      = β.gsem INA.inG_id

end GATIntp

/-! ## GTermSem — Semantics of stratified terms -/

namespace GTermSem

/-- Inner fixpoint: interpret a `term α (GTerm.t_prev α n)` given the
(semantic) interpretation `recT : GTerm.t_prev α n → Δ` of the previous
level.  This is structural recursion over the syntax tree.  The result is
the semantics of a `t α n` (which definitionally unfolds to
`term α (t_prev α n)`). -/
def termSem.{u, v} {Δ : Type v} {α : GAT.t.{u}} [β : GATIntp.t Δ α]
    (n : level) (recT : GTerm.t_prev α n → Δ) :
    GTerm.term α (GTerm.t_prev α n) → Δ
  | GTerm.term._lift p       => recT p
  | GTerm.term._cur i op args =>
      (β.gsem i).sem n op args
        (fun x => termSem n recT (args x))

/-- Semantics of previous-level terms.  At level 0 the domain is `Empty`,
so the function is vacuously total via `Empty.elim`; at higher levels we
recurse using `termSem` with the previous level's semantics. -/
@[rocq_alias GTermSem._t]
def _t.{u, v} {Δ : Type v} {α : GAT.t.{u}} [β : GATIntp.t Δ α] :
    (n : level) → GTerm.t_prev α n → Δ
  | 0,     x   => PEmpty.elim x
  | n + 1, syn => termSem (β := β) n (_t n) syn

/-- Previous-level semantics. -/
@[rocq_alias GTermSem.t_prev]
def t_prev.{u, v} {Δ : Type v} {α : GAT.t.{u}} [β : GATIntp.t Δ α] (n : level) :
    GTerm.t_prev α n → Δ := _t (β := β) n

/-- Current-level semantics. -/
@[rocq_alias GTermSem.t]
def t.{u, v} {Δ : Type v} {α : GAT.t.{u}} [β : GATIntp.t Δ α] (n : level) :
    GTerm.t α n → Δ := t_prev (β := β) (n + 1)

end GTermSem

/-! ## SATRed — Basic reduction lemmas

Note: `GTerm.cur` performs a dependent `subst` over the `inG_prf` proof and
then applies `term._cur`.  Symbolically reducing it requires the same
`subst`/`Eq.rec` machinery, mirroring the Coq pattern of destructing both
`INA` and `INB` and substituting before reducing definitionally.
-/

namespace SATRed

variable {Δ : Type v} {α : GAT.t.{u}} [β : GATIntp.t Δ α]

/-- Reduction lemma for `cur`: pushing the semantics through a `cur`
constructor unfolds to the underlying `SATIntp` semantics. -/
@[rocq_alias SATRed.cur]
theorem cur {A : SAT.t.{u}} {B : SATIntp.t Δ α A}
    [INA : GAT.inG A α] [INB : GATIntp.inG Δ A α B β]
    (n : level) (op : A.ops) (args : A.arity op (GTerm.t_prev α n) → GTerm.t α n) :
    GTermSem.t (β := β) n (GTerm.cur op args)
      = B.sem n op args (fun x => GTermSem.t (β := β) n (args x)) := by
  obtain ⟨i, hi⟩ := INA
  subst hi
  obtain ⟨hB⟩ := INB
  -- After substitution `INA.inG_prf` becomes `rfl`, so `hB` says `B = β.gsem i`.
  simp at hB
  subst hB
  -- Now `GTerm.cur op args = term._cur i op args` and the goal is reflexivity
  -- after unfolding the semantics.
  unfold GTerm.cur GTermSem.t GTermSem.t_prev
  show GTermSem._t (n + 1) (GTerm.term._cur i op args)
        = (β.gsem i).sem n op args (fun x => GTermSem._t (n + 1) (args x))
  show GTermSem.termSem n (GTermSem._t n) (GTerm.term._cur i op args)
        = (β.gsem i).sem n op args (fun x => GTermSem._t (n + 1) (args x))
  rfl

/-- Lifting an empty term at level 0 is vacuously equal to anything (the
Coq proof discharges this by destructing the level-0 term, which is
inhabited only via the `Empty` placeholder). -/
@[rocq_alias SATRed.lift_0]
theorem lift_0 (t : GTerm.t_prev α 0) (d : Δ) :
    GTermSem.t_prev (β := β) 1 (GTerm.term._lift t) = d := by
  exact (PEmpty.elim t : _)

/-- Lifting commutes with semantics.

The Coq proof uses `reflexivity`; in Lean we need to explicitly unfold the
relevant definitions. -/
@[rocq_alias SATRed.lift]
theorem lift (n : level) (tm : GTerm.t α n) :
    GTermSem.t (β := β) (n + 1) (GTerm.lift tm) = GTermSem.t (β := β) n tm := by
  unfold GTermSem.t GTermSem.t_prev GTerm.lift
  show GTermSem._t (n + 1 + 1) (GTerm.term._lift tm) = GTermSem._t (n + 1) tm
  show GTermSem.termSem (n + 1) (GTermSem._t (n + 1)) (GTerm.term._lift tm)
        = GTermSem._t (n + 1) tm
  rfl

end SATRed

/-! ## Notations

Mirroring Coq's `SAT_scope` notations from `SAT.v`:

* `⟦ F, n ⟧` for the term semantics at level `n`.
* `⟦ F ⟧`    for the term semantics at any (inferred) level.
* `⟨ op, args ⟩` for the syntactic `cur` constructor.
* `⤉ p`     for the syntactic `lift`.
-/

@[inherit_doc GTermSem.t]
notation:max "⟦ " F ", " n " ⟧" => GTermSem.t n F

@[inherit_doc GTermSem.t]
notation:max "⟦ " F " ⟧" => GTermSem.t _ F

@[inherit_doc GTerm.cur]
notation:max "⟨ " op ", " args " ⟩" => GTerm.cur op args

@[inherit_doc GTerm.lift]
prefix:max "⤉ " => GTerm.lift

end CRIS
