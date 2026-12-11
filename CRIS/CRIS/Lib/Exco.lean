/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import itreeS.Internal.Utils
public import Paco.paco2
public import Paco.paco3
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Explicit coinductive construction helpers

Lean port of the non-indexed part of `theories/lib/exco.v`.
-/

namespace CRIS

/-! ## Indexed construction -/

namespace SPF

@[rocq_alias SPF.t]
class t where
  I : Type uI
  shp : I → Type uS
  deg : ∀ i, shp i → I → Type uD

end SPF

namespace ExCo

open Paco

@[rocq_alias ExCo._co]
inductive _co (C : SPF.t.{uI, uS, uD}) (self : C.I → Type uX) (i : C.I) where
  | ccons (op : C.shp i) (args : ∀ j, C.deg i op j → self j)

@[rocq_alias ExCo.ccons]
abbrev ccons (C : SPF.t.{uI, uS, uD}) {self : C.I → Type uX} {i : C.I}
    (op : C.shp i) (args : ∀ j, C.deg i op j → self j) : _co C self i :=
  _co.ccons op args

namespace Approx

/-- A finite-depth approximation to the indexed M-type. -/
inductive CofixA (C : SPF.t.{uI, uS, uD}) : ℕ → C.I → Type _ where
  | continue {i} : CofixA C 0 i
  | intro {n i} (op : C.shp i)
      (args : ∀ j, C.deg i op j → CofixA C n j) : CofixA C (n + 1) i

def head' {C : SPF.t.{uI, uS, uD}} :
    ∀ {n i}, CofixA C (n + 1) i → C.shp i
  | _, _, .intro op _ => op

def children' {C : SPF.t.{uI, uS, uD}} {n i}
    (x : CofixA C (n + 1) i) :
    ∀ j, C.deg i (head' x) j → CofixA C n j :=
  match x with
  | .intro _ args => args

/-- Adjacent finite approximations agree at every visible node. -/
inductive Agree (C : SPF.t.{uI, uS, uD}) :
    ∀ {n i}, CofixA C n i → CofixA C (n + 1) i → Prop where
  | continu {i} (x : CofixA C 0 i) (y : CofixA C 1 i) : Agree C x y
  | intro {n i} {op : C.shp i}
      (xs : ∀ j, C.deg i op j → CofixA C n j)
      (args : ∀ j, C.deg i op j → CofixA C (n + 1) j)
      (INF : ∀ j idx, Agree C (xs j idx) (args j idx)) :
      Agree C (.intro op xs) (.intro op args)

def AllAgree {C : SPF.t.{uI, uS, uD}} {i : C.I}
    (x : ∀ n, CofixA C n i) : Prop :=
  ∀ n, Agree C (x n) (x (n + 1))

theorem agree_children {C : SPF.t.{uI, uS, uD}} {n i}
    (x : CofixA C (n + 1) i) (y : CofixA C (n + 2) i)
    {j : C.I} {idx : C.deg i (head' x) j} {idx' : C.deg i (head' y) j}
    (EQ : HEq idx idx') (AGREE : Agree C x y) :
    Agree C (children' x j idx) (children' y j idx') := by
  cases AGREE with
  | intro xs args INF =>
      cases EQ
      exact INF j idx

theorem children'_heq {C : SPF.t.{uI, uS, uD}} {n i}
    {x y : CofixA C (n + 1) i} {j : C.I}
    {idx : C.deg i (head' x) j} {idx' : C.deg i (head' y) j}
    (EQ : x = y) (IDX : HEq idx idx') :
    HEq (children' x j idx) (children' y j idx') := by
  cases EQ
  cases IDX
  rfl

theorem agree_head {C : SPF.t.{uI, uS, uD}} {n i}
    (x : CofixA C (n + 1) i) (y : CofixA C (n + 2) i)
    (AGREE : Agree C x y) : head' x = head' y := by
  cases AGREE with
  | intro => rfl

theorem cofixA_eq_zero {C : SPF.t.{uI, uS, uD}} {i : C.I}
    (x y : CofixA C 0 i) : x = y := by
  cases x
  cases y
  rfl

end Approx

/-- The indexed greatest fixed point, represented by coherent finite approximations. -/
@[rocq_alias ExCo.co]
structure co (C : SPF.t.{uI, uS, uD}) (i : C.I) where
  approx : ∀ n, Approx.CofixA C n i
  consistent : Approx.AllAgree approx

theorem co_ext (C : SPF.t.{uI, uS, uD}) {i : C.I} (x y : co C i)
    (EQ : ∀ n, x.approx n = y.approx n) : x = y := by
  cases x
  cases y
  congr with n
  exact EQ n

noncomputable def sCorec (C : SPF.t.{uI, uS, uD}) {X : C.I → Type uX}
    (f : ∀ i, X i → _co C X i) {i : C.I} (x : X i) :
    ∀ n, Approx.CofixA C n i
  | 0 => .continue
  | n + 1 =>
      _co.rec (motive := fun _ => Approx.CofixA C (n + 1) i)
        (fun op args => .intro op (fun j idx => sCorec C f (args j idx) n))
        (f i x)

theorem sCorec_succ (C : SPF.t.{uI, uS, uD}) {X : C.I → Type uX}
    (f : ∀ i, X i → _co C X i) (i : C.I) (x : X i) (n : ℕ) :
    sCorec C f x (n + 1) =
      match f i x with
      | .ccons op args =>
          .intro op (fun j idx => sCorec C f (args j idx) n) := by
  change (_co.rec (motive := fun _ => Approx.CofixA C (n + 1) i)
    (fun op args => .intro op (fun j idx => sCorec C f (args j idx) n)) (f i x)) = _
  exact _co.rec (motive := fun c =>
      (_co.rec (motive := fun _ => Approx.CofixA C (n + 1) i)
        (fun op args => .intro op (fun j idx => sCorec C f (args j idx) n)) c) =
      match c with
      | .ccons op args =>
          .intro op (fun j idx => sCorec C f (args j idx) n))
    (fun _ _ => rfl) (f i x)

private theorem sCorec_step_agree (C : SPF.t.{uI, uS, uD})
    {X : C.I → Type uX} (f : ∀ i, X i → _co C X i) (n : ℕ)
    (IH : ∀ j (x : X j),
      Approx.Agree C (sCorec C f x n) (sCorec C f x (n + 1)))
    {i : C.I} (c : _co C X i) :
    Approx.Agree C
      (_co.rec (motive := fun _ => Approx.CofixA C (n + 1) i)
        (fun op args => .intro op (fun j idx => sCorec C f (args j idx) n)) c)
      (_co.rec (motive := fun _ => Approx.CofixA C (n + 2) i)
        (fun op args => .intro op (fun j idx => sCorec C f (args j idx) (n + 1))) c) :=
  _co.rec (motive := fun c =>
      Approx.Agree C
        (_co.rec (motive := fun _ => Approx.CofixA C (n + 1) i)
          (fun op args => .intro op (fun j idx => sCorec C f (args j idx) n)) c)
        (_co.rec (motive := fun _ => Approx.CofixA C (n + 2) i)
          (fun op args => .intro op (fun j idx => sCorec C f (args j idx) (n + 1))) c))
    (fun _ args => .intro _ _ (fun j idx => IH j (args j idx))) c

theorem sCorec_consistent (C : SPF.t.{uI, uS, uD})
    {X : C.I → Type uX} (f : ∀ i, X i → _co C X i) {i : C.I} (x : X i) :
    Approx.AllAgree (sCorec C f x) := by
  intro n
  induction n generalizing i x with
  | zero => exact .continu _ _
  | succ n IH =>
      exact sCorec_step_agree C f n
        (fun j y => IH (i := j) (x := y)) (f i x)

def head (C : SPF.t.{uI, uS, uD}) {i : C.I} (c : co C i) : C.shp i :=
  Approx.head' (c.approx 1)

theorem head_succ (C : SPF.t.{uI, uS, uD}) {i : C.I}
    (n m : ℕ) (c : co C i) :
    Approx.head' (c.approx (n + 1)) = Approx.head' (c.approx (m + 1)) := by
  have NEXT : ∀ k,
      Approx.head' (c.approx (k + 1)) = Approx.head' (c.approx (k + 2)) := by
    intro k
    exact Approx.agree_head (c.approx (k + 1)) (c.approx (k + 2))
      (c.consistent (k + 1))
  have ZERO : ∀ k,
      Approx.head' (c.approx (k + 1)) = Approx.head' (c.approx 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k IH => exact (NEXT k).symm.trans IH
  exact (ZERO n).trans (ZERO m).symm

def children (C : SPF.t.{uI, uS, uD}) {i : C.I} (c : co C i)
    {j : C.I} (idx : C.deg i (head C c) j) : co C j where
  approx n :=
    Approx.children' (c.approx (n + 1)) j
      (cast (congrArg (fun op => C.deg i op j) (head_succ C n 0 c).symm) idx)
  consistent := by
    intro n
    apply Approx.agree_children (c.approx (n + 1)) (c.approx (n + 2))
      (AGREE := c.consistent (n + 1))
    trans idx
    · apply cast_heq
    · symm
      apply cast_heq

def dest (C : SPF.t.{uI, uS, uD}) {i : C.I} (c : co C i) :
    _co C (co C) i :=
  .ccons (head C c) (fun _ idx => children C c idx)

@[rocq_alias ExCo.cfold]
def cfold (C : SPF.t.{uI, uS, uD}) {i : C.I} (c : _co C (co C) i) : co C i :=
  match c with
  | .ccons op args =>
      { approx := fun
          | 0 => .continue
          | n + 1 => .intro op (fun j idx => (args j idx).approx n)
        consistent := by
          intro n
          cases n with
          | zero => exact .continu _ _
          | succ n =>
              exact .intro _ _ (fun j idx => (args j idx).consistent n) }

theorem cfold_dest (C : SPF.t.{uI, uS, uD}) {i : C.I} (c : co C i) :
    cfold C (dest C c) = c := by
  apply co_ext C
  intro n
  cases n with
  | zero => exact Approx.cofixA_eq_zero _ _
  | succ n =>
      cases EQ : c.approx (n + 1) with
      | intro op args =>
          have HEAD : op = head C c := by
            simpa [head, EQ, Approx.head'] using head_succ C n 0 c
          revert args
          rw [HEAD]
          intro args EQ
          simp only [cfold, dest]
          congr with j idx
          dsimp only [children]
          change Approx.children' (c.approx (n + 1)) j _ =
            Approx.children' (.intro (head C c) args) j idx
          apply eq_of_heq
          apply Approx.children'_heq EQ
          apply cast_heq

@[rocq_alias ExCo.cfix]
noncomputable def cfix (C : SPF.t.{uI, uS, uD}) {X : C.I → Type uX}
    (f : ∀ i, X i → _co C X i) {i : C.I} (x : X i) : co C i where
  approx := sCorec C f x
  consistent := sCorec_consistent C f x

@[rocq_alias ExCo.cunfold]
theorem cunfold (C : SPF.t.{uI, uS, uD}) {i : C.I} (c : co C i) :
    c = cfold C (dest C c) := by
  exact (cfold_dest C c).symm

@[rocq_alias ExCo.cfix_unfold]
theorem cfix_unfold (C : SPF.t.{uI, uS, uD}) {X : C.I → Type uX}
    (f : ∀ i, X i → _co C X i) (i : C.I) (x : X i) :
    cfix C f x =
      match f i x with
      | .ccons op args =>
          cfold C (.ccons op (fun j idx => cfix C f (args j idx))) := by
  apply co_ext C
  intro n
  cases n with
  | zero =>
      cases f i x
      rfl
  | succ n =>
      change sCorec C f x (n + 1) = _
      rw [sCorec_succ]
      cases f i x
      rfl

@[rocq_alias ExCo._cclos]
inductive _cclos (C : SPF.t.{uI, uS, uD}) {X : C.I → Type uX}
    (R : ∀ i, X i → _co C X i → Prop)
    (self : ∀ i, X i → co C i → Prop) : ∀ i, X i → co C i → Prop where
  | cclos_intro (i : C.I) (x : X i) (op : C.shp i)
      (xs : ∀ j, C.deg i op j → X j)
      (args : ∀ j, C.deg i op j → co C j)
      (REL : R i x (.ccons op xs))
      (INF : ∀ j idx, self j (xs j idx) (args j idx)) :
      _cclos C R self i x (cfold C (.ccons op args))

@[rocq_alias ExCo.cclos]
def cclos (C : SPF.t.{uI, uS, uD}) {X : C.I → Type uX}
    (R : ∀ i, X i → _co C X i → Prop) : ∀ i, X i → co C i → Prop :=
  paco3 (_cclos C R) Bot3

@[rocq_alias ExCo.cclos_mon]
theorem cclos_mon (C : SPF.t.{uI, uS, uD}) {X : C.I → Type uX}
    (R : ∀ i, X i → _co C X i → Prop) :
    monotone3 (_cclos C R) := by
  intro i x c r r' IN LE
  cases IN with
  | cclos_intro op xs args REL INF =>
      exact .cclos_intro i x op xs args REL
        (fun j idx => LE j (xs j idx) (args j idx) (INF j idx))

@[rocq_alias ExCo.clos_fix]
noncomputable def clos_fix (C : SPF.t.{uI, uS, uD}) {X : C.I → Type uX}
    {ur : ∀ i, X i → _co C X i → Prop}
    (STEP : ∀ i x, {ux : _co C X i // ur i x ux}) (i : C.I) (x : X i) : co C i :=
  cfix C (fun i x => (STEP i x).1) x

@[rocq_alias ExCo.clos_coind]
noncomputable opaque clos_coind (C : SPF.t.{uI, uS, uD}) {X : C.I → Type uX}
    {ur : ∀ i, X i → _co C X i → Prop}
    (STEP : ∀ i x, {ux : _co C X i // ur i x ux}) (i : C.I) (x : X i) :
    {c : co C i // cclos C ur i x c} := by
  refine ⟨clos_fix C STEP i x, ?_⟩
  let l : ∀ i, X i → co C i → Prop := fun i x c => c = clos_fix C STEP i x
  have ACC : ∀ i x c, l i x c → cclos C ur i x c := by
    apply paco3_acc (_cclos C ur) l Bot3
    intro rr _INC CIH i x c EQ
    subst c
    apply paco3_fold (_cclos C ur) rr
    rcases EQ : STEP i x with ⟨ux, REL⟩
    cases ux with
    | ccons op xs =>
        rw [clos_fix, cfix_unfold, EQ]
        refine _cclos.cclos_intro i x op xs
          (fun j idx => clos_fix C STEP j (xs j idx)) REL ?_
        intro j idx
        exact Or.inr (CIH j (xs j idx) (clos_fix C STEP j (xs j idx)) rfl)
  exact ACC i x (clos_fix C STEP i x) rfl

end ExCo

/-! ## Non-indexed construction -/

namespace SPFU

@[rocq_alias SPFU.t]
class t where
  shp : Type u
  deg : shp → Type v

end SPFU

namespace ExCoU

open Paco

@[rocq_alias ExCoU._co]
inductive _co (C : SPFU.t.{u, v}) (self : Type w) : Type (max u v w) where
  | ccons (op : C.shp) (args : C.deg op → self)

@[rocq_alias ExCoU.ccons]
abbrev ccons (C : SPFU.t.{u, v}) {self : Type w}
    (op : C.shp) (args : C.deg op → self) : _co C self :=
  _co.ccons op args

def P (C : SPFU.t.{u, v}) : PFunctor.{u, v} :=
  ⟨C.shp, C.deg⟩

def toObj (C : SPFU.t.{u, v}) {self : Type w} : _co C self → (P C).Obj self
  | _co.ccons op args => ⟨op, args⟩

def fromObj (C : SPFU.t.{u, v}) {self : Type w} : (P C).Obj self → _co C self
  | ⟨op, args⟩ => _co.ccons op args

@[rocq_alias ExCoU.co]
abbrev co (C : SPFU.t.{u, v}) :=
  (P C).M

@[rocq_alias ExCoU.cfold]
def cfold (C : SPFU.t.{u, v}) (c : _co C (co C)) : co C :=
  PFunctor.M.mk (toObj C c)

@[rocq_alias ExCoU.cfix]
def cfix (C : SPFU.t.{u, v}) {X : Type w} (f : X → _co C X) (x : X) : co C :=
  PFunctor.M.corec' (P := P C)
    (fun rec x =>
      match f x with
      | _co.ccons op args => Sum.inr ⟨op, fun idx => rec (args idx)⟩)
    x

@[rocq_alias ExCoU.cunfold]
theorem cunfold (C : SPFU.t.{u, v}) (c : co C) :
    c = cfold C (fromObj C (PFunctor.M.dest c)) := by
  rw [← PFunctor.M.mk_dest c]
  rfl

@[rocq_alias ExCoU.cfix_unfold]
theorem cfix_unfold (C : SPFU.t.{u, v}) {X : Type w} (f : X → _co C X) (x : X) :
    cfix C f x =
      match f x with
      | _co.ccons op args => cfold C (_co.ccons op (fun idx => cfix C f (args idx))) := by
  unfold cfix cfold
  rw [PFunctor.M.unfold_corec']
  cases f x
  rfl

@[rocq_alias ExCoU._cclos]
inductive _cclos (C : SPFU.t.{u, v}) {X : Type w} (R : X → _co C X → Prop)
    (self : X → co C → Prop) : X → co C → Prop where
  | cclos_intro (x : X) (op : C.shp) (xs : C.deg op → X)
      (args : C.deg op → co C)
      (REL : R x (_co.ccons op xs))
      (INF : ∀ idx, self (xs idx) (args idx)) :
      _cclos C R self x (cfold C (_co.ccons op args))

@[rocq_alias ExCoU.cclos]
def cclos (C : SPFU.t.{u, v}) {X : Type w} (R : X → _co C X → Prop) :
    X → co C → Prop :=
  paco2 (_cclos C R) Bot2

@[rocq_alias ExCoU.cclos_mon]
theorem cclos_mon (C : SPFU.t.{u, v}) {X : Type w} (R : X → _co C X → Prop) :
    monotone2 (_cclos C R) := by
  intro x0 c r r' h le
  cases h with
  | cclos_intro op xs args REL INF =>
      refine _cclos.cclos_intro x0 op xs args REL ?_
      intro idx
      exact le (xs idx) (args idx) (INF idx)

@[rocq_alias ExCoU.clos_fix]
def clos_fix (C : SPFU.t.{u, v}) {X : Type w} {ur : X → _co C X → Prop}
    (STEP : ∀ x, { ux : _co C X // ur x ux }) (x : X) : co C :=
  cfix C (fun x => (STEP x).1) x

@[rocq_alias ExCoU.clos_coind]
noncomputable opaque clos_coind (C : SPFU.t.{u, v}) {X : Type w}
    {ur : X → _co C X → Prop}
    (STEP : ∀ x, { ux : _co C X // ur x ux }) (x : X) :
    { c : co C // cclos C ur x c } := by
  refine ⟨clos_fix C STEP x, ?_⟩
  let l : X → co C → Prop := fun x c => c = clos_fix C STEP x
  have hacc : l <2== cclos C ur := by
    apply paco2_acc (_cclos C ur)
    intro rr _hbot hcih x c hc
    subst c
    apply paco2_fold
    rcases hstep : STEP x with ⟨ux, hrel⟩
    cases ux with
    | ccons op xs =>
        rw [clos_fix, cfix_unfold, hstep]
        exact _cclos.cclos_intro x op xs (fun idx => clos_fix C STEP (xs idx))
          hrel (fun idx => Or.inr (hcih (xs idx) (clos_fix C STEP (xs idx)) rfl))
  exact hacc x (clos_fix C STEP x) rfl

end ExCoU

end CRIS
