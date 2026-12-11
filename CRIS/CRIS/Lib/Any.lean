/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Lib.StdAxioms
public meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS

/-! # The `Any` universal-type wrapper (CRIS port)

Lean port of `theories/lib/Any.v`.

`Any.t` is a heterogeneous container that can hold either a value of any type
(`upcast`), a `T → Any.t` function (`upf`), or a pair built out of `upf bool`
(`pair`).  Downcasts are partial.

The Coq development gives `aType`, `AType`, and `Any.t` fixed universes, while
event signatures are polymorphic.  In Lean we make these aliases explicitly
universe-polymorphic and keep their universe parameter separate from the event
universe in downstream definitions.
-/

@[rocq_alias aType]
abbrev aType.{u} : Type (u+1) := Type u

@[rocq_alias AType]
abbrev AType.{u} : Type (u+2) := Type (u+1)

@[rocq_alias sType]
abbrev sType.{u} : Type (u+1) := Type u

namespace Any

/-- A boxed value: a (carrier) type together with a value inhabiting it. -/
@[rocq_alias Any.box]
structure box.{u} where
  ty : aType.{u}
  val : ty

/-- The carrier of `Any.t`. -/
@[rocq_alias Any._t]
inductive _t.{u} : AType.{u}
  | _upcast : box.{u} → _t
  | _upfun : ∀ {T : aType.{u}}, (T → _t) → _t

/-- The carrier type for `Any.t`. -/
@[rocq_alias t]
abbrev t.{u} : AType.{u} := _t.{u}

/-- The Boolean type used internally by `pair`, lifted into the current universe. -/
abbrev boolT.{u} : Type u := ULift.{u, 0} Bool

/-- Upcast a value of any type into `Any.t`. -/
@[rocq_alias upcast]
def upcast {T : aType.{u}} (val : T) : t.{u} :=
  _t._upcast ⟨T, val⟩

/-- Upcast a function `T → Any.t`. -/
@[rocq_alias upf]
def upf {T : aType.{u}} (f : T → t.{u}) : t.{u} := _t._upfun f

/-- Pair two `Any.t` values via `upf bool`. -/
@[rocq_alias pair]
def pair (a0 a1 : t.{u}) : t.{u} :=
  upf (T := boolT.{u}) (fun b => if b.down then a0 else a1)

@[rocq_alias Any._downcast]
noncomputable def _downcast {T : aType.{u}} (b : box.{u}) : Option T :=
  letI : Decidable (b.ty = T) := Classical.propDecidable _
  if h : b.ty = T then
    some (Eq.recOn h b.val)
  else
    none

/-- Try to downcast an `Any.t` to type `T`. -/
@[rocq_alias downcast]
noncomputable def downcast {T : aType.{u}} (a : t.{u}) : Option T :=
  match a with
  | _t._upcast b => _downcast b
  | _t._upfun _ => none

@[rocq_alias Any._downf]
noncomputable def _downf {T T' : aType.{u}} (f : T' → t.{u}) :
    Option (T → t.{u}) :=
  letI : Decidable (T' = T) := Classical.propDecidable _
  if h : T' = T then
    some (Eq.recOn h f)
  else
    none

/-- Try to downcast an `Any.t` to a function `T → Any.t`. -/
@[rocq_alias downf]
noncomputable def downf {T : aType.{u}} (a : t.{u}) : Option (T → t.{u}) :=
  match a with
  | _t._upcast _ => none
  | _t._upfun (T := _) f => _downf (T := T) f

/-- Try to split an `Any.t` into a pair. -/
@[rocq_alias split]
noncomputable def split (a : t.{u}) : Option (t.{u} × t.{u}) :=
  (downf (T := boolT.{u}) a).map (fun f => (f ⟨true⟩, f ⟨false⟩))

/-! ## Round-trip lemmas -/

@[rocq_alias upcast_downcast]
theorem upcast_downcast {T : aType.{u}} (a : T) : downcast (upcast a) = some a := by
  simp [downcast, upcast, _downcast]

@[rocq_alias downcast_upcast]
theorem downcast_upcast {T : aType.{u}} (v : T) (a : t.{u})
    (h : downcast a = some v) : upcast v = a := by
  cases a with
  | _upcast b =>
    cases b with
      | mk ty val =>
      simp [downcast, _downcast] at h
      rcases h with ⟨hty, hv⟩
      subst hty
      simp at hv
      subst hv
      rfl
  | _upfun _ => simp [downcast] at h

@[rocq_alias upf_downf]
theorem upf_downf {T : aType.{u}} (f : T → t.{u}) : downf (upf f) = some f := by
  simp [downf, upf, _downf]

@[rocq_alias downf_upf]
theorem downf_upf {T : aType.{u}} (a : t.{u}) (f : T → t.{u})
    (h : downf a = some f) : a = upf f := by
  cases a with
  | _upcast _ => simp [downf] at h
  | @_upfun T' g =>
    simp [downf, _downf] at h
    rcases h with ⟨hT, hf⟩
    subst hT
    simp at hf
    subst hf
    rfl

@[rocq_alias cris.pair_split]
theorem pair_split (a0 a1 : t.{u}) :
    split (pair a0 a1) = some (a0, a1) := by
  unfold pair split
  rw [upf_downf]
  rfl

@[rocq_alias split_pair]
theorem split_pair (a a0 a1 : t.{u})
    (SPLIT : split a = some (a0, a1)) : a = pair a0 a1 := by
  unfold split at SPLIT
  cases h : downf (T := boolT.{u}) a with
  | none => rw [h] at SPLIT; simp at SPLIT
  | some f =>
    rw [h] at SPLIT
    simp at SPLIT
    rcases SPLIT with ⟨hf0, hf1⟩
    have ha := downf_upf a f h
    rw [ha]
    unfold pair
    congr 1
    funext b
    cases b with
    | up b => cases b <;> simp [hf0.symm, hf1.symm]

@[rocq_alias upcast_split]
theorem upcast_split {T : aType.{u}} (v : T) : split (upcast v) = none := by
  show ((downf (T := boolT.{u}) (_t._upcast (⟨T, v⟩ : box))).map _) = none
  rfl

@[rocq_alias pair_downcast]
theorem pair_downcast (a0 a1 : t.{u}) (T : aType.{u}) :
    @downcast T (pair a0 a1) = none := by
  rfl

@[rocq_alias upcast_inj]
theorem upcast_inj {A B : aType.{u}} (a : A) (b : B)
    (EQ : upcast a = upcast b) : A = B ∧ HEq a b := by
  injection EQ with hbox
  cases hbox
  exact ⟨rfl, HEq.rfl⟩

@[rocq_alias pair_inj]
theorem pair_inj {a b c d : t.{u}} (H : pair a b = pair c d) :
    a = c ∧ b = d := by
  have h1 := pair_split a b
  have h2 := pair_split c d
  rw [H] at h1
  rw [h2] at h1
  injection h1 with h1
  injection h1 with hac hbd
  exact ⟨hac.symm, hbd.symm⟩

end Any

namespace SAny

@[rocq_alias SAny.box]
structure box.{u} where
  ty : sType.{u}
  val : ty

@[rocq_alias SAny._t]
inductive _t.{u} : Type (u+1)
  | _upcast : box.{u} → _t
  | _upfun : ∀ {T : sType.{u}}, (T → _t) → _t

@[rocq_alias SAny.t]
abbrev t.{u} : Type (u+1) := _t.{u}

abbrev boolT.{u} : Type u := ULift.{u, 0} Bool

/-- Upcast a value of any small type into `SAny.t`. -/
@[rocq_alias SAny.upcast]
def upcast {T : sType.{u}} (val : T) : t.{u} :=
  _t._upcast ⟨T, val⟩

@[rocq_alias SAny.upf]
def upf {T : sType.{u}} (f : T → t.{u}) : t.{u} := _t._upfun f

@[rocq_alias SAny.pair]
def pair (a0 a1 : t.{u}) : t.{u} :=
  upf (T := boolT.{u}) (fun b => if b.down then a0 else a1)

@[rocq_alias SAny._downcast]
noncomputable def _downcast {T : sType.{u}} (b : box.{u}) : Option T :=
  letI : Decidable (b.ty = T) := Classical.propDecidable _
  if h : b.ty = T then
    some (Eq.recOn h b.val)
  else
    none

/-- Try to downcast an `SAny.t` to type `T`. -/
@[rocq_alias SAny.downcast]
noncomputable def downcast {T : sType.{u}} (a : t.{u}) : Option T :=
  match a with
  | _t._upcast b => _downcast b
  | _t._upfun _ => none

@[rocq_alias SAny._downf]
noncomputable def _downf {T T' : sType.{u}} (f : T' → t.{u}) :
    Option (T → t.{u}) :=
  letI : Decidable (T' = T) := Classical.propDecidable _
  if h : T' = T then
    some (Eq.recOn h f)
  else
    none

@[rocq_alias SAny.downf]
noncomputable def downf {T : sType.{u}} (a : t.{u}) : Option (T → t.{u}) :=
  match a with
  | _t._upcast _ => none
  | _t._upfun (T := T') f => _downf (T := T) (T' := T') f

@[rocq_alias SAny.split]
noncomputable def split (a : t.{u}) : Option (t.{u} × t.{u}) :=
  (downf (T := boolT.{u}) a).map (fun f => (f ⟨true⟩, f ⟨false⟩))

@[rocq_alias SAny.upcast_downcast]
theorem upcast_downcast {T : sType.{u}} (a : T) : downcast (upcast a) = some a := by
  simp [downcast, upcast, _downcast]

@[rocq_alias SAny.downcast_upcast]
theorem downcast_upcast {T : sType.{u}} (v : T) (a : t.{u})
    (h : downcast a = some v) : upcast v = a := by
  cases a with
  | _upcast b =>
      cases b with
      | mk ty val =>
          simp [downcast, _downcast] at h
          rcases h with ⟨hty, hv⟩
          subst hty
          simp at hv
          subst hv
          rfl
  | _upfun _ => simp [downcast] at h

@[rocq_alias SAny.upcast_inj]
theorem upcast_inj {A B : sType.{u}} (a : A) (b : B)
    (EQ : upcast a = upcast b) : A = B ∧ HEq a b := by
  injection EQ with hbox
  cases hbox
  exact ⟨rfl, HEq.rfl⟩

@[rocq_alias SAny.upf_downf]
theorem upf_downf {T : sType.{u}} (f : T → t.{u}) : downf (upf f) = some f := by
  simp [downf, upf, _downf]

@[rocq_alias SAny.downf_upf]
theorem downf_upf {T : sType.{u}} (a : t.{u}) (f : T → t.{u})
    (h : downf a = some f) : a = upf f := by
  cases a with
  | _upcast _ => simp [downf] at h
  | @_upfun T' g =>
      simp [downf, _downf] at h
      rcases h with ⟨hT, hf⟩
      subst hT
      simp at hf
      subst hf
      rfl

@[rocq_alias SAny.pair_split]
theorem pair_split (a0 a1 : t.{u}) :
    split (pair a0 a1) = some (a0, a1) := by
  unfold pair split
  rw [upf_downf]
  rfl

@[rocq_alias SAny.split_pair]
theorem split_pair (a a0 a1 : t.{u}) (SPLIT : split a = some (a0, a1)) :
    a = pair a0 a1 := by
  unfold split at SPLIT
  cases h : downf (T := boolT.{u}) a with
  | none =>
      rw [h] at SPLIT
      simp at SPLIT
  | some f =>
      rw [h] at SPLIT
      simp at SPLIT
      rcases SPLIT with ⟨hf0, hf1⟩
      have ha := downf_upf a f h
      rw [ha]
      unfold pair
      congr 1
      funext b
      cases b with
      | up b => cases b <;> simp [hf0.symm, hf1.symm]

@[rocq_alias SAny.upcast_split]
theorem upcast_split {T : sType.{u}} (v : T) : split (upcast v) = none := by
  show ((downf (T := boolT.{u}) (_t._upcast (⟨T, v⟩ : box))).map _) = none
  rfl

@[rocq_alias SAny.pair_downcast]
theorem pair_downcast (a0 a1 : t.{u}) (T : sType.{u}) :
    @downcast T (pair a0 a1) = none := by
  rfl

@[rocq_alias SAny.pair_inj]
theorem pair_inj {a b c d : t.{u}} (H : pair a b = pair c d) :
    a = c ∧ b = d := by
  have h1 := pair_split a b
  have h2 := pair_split c d
  rw [H] at h1
  rw [h2] at h1
  injection h1 with h1
  injection h1 with hac hbd
  exact ⟨hac.symm, hbd.symm⟩

end SAny

@[inherit_doc Any.upcast]
notation:9 a "↑" => Any.upcast a

@[inherit_doc Any.downcast]
notation:9 a "↓" => Any.downcast a

@[inherit_doc SAny.upcast]
notation:9 a "↑↑" => SAny.upcast a

@[inherit_doc SAny.downcast]
notation:9 a "↓↓" => SAny.downcast a

end CRIS
