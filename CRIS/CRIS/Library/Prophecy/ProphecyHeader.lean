/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Lib.Any
public import CRIS.Common.Events
public import CRIS.IrisCompat.Std.Mapset
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Prophecy function signatures

Lean port of `library/prophecy/ProphecyHeader.v`.
-/

namespace CRIS

open Iris.Std

namespace Prophecy

@[rocq_alias Prophecy.ID]
abbrev ID.{g} : Type (g+1) := String × SAny.t.{g}

@[rocq_alias Prophecy.ID_dec]
noncomputable instance ID_dec : DecidableEq ID.{g} := Classical.decEq _

@[rocq_alias Prophecy.firstn]
def firstn {Obs : Type u} (rs : Nat → Obs) : Nat → List Obs
  | 0 => []
  | n + 1 => rs n :: firstn rs n

@[rocq_alias Prophecy.consistent_until]
def consistent_until {Pro Obs : Type u} (consistent : List Obs → Pro → Prop) :
    List Obs → Pro → Prop
  | [], p => consistent [] p ∧ True
  | obs_hd :: obs_tl, p =>
      consistent (obs_hd :: obs_tl) p ∧ consistent_until consistent obs_tl p

@[rocq_alias Prophecy.t]
structure t : Type (u+1) where
  Pro : Type u
  Obs : Type u
  consistent : List Obs → Pro → Prop
  obs_default : Obs
  coverage : ∀ obs_seq : Nat → Obs, ∃ p : Pro, ∀ i, consistent (firstn obs_seq i) p

@[rocq_alias Prophecy.prophecy_consistent_until]
theorem prophecy_consistent_until (proph : t.{u}) :
    ∀ obs_seq : Nat → proph.Obs,
      ∃ p : proph.Pro, ∀ i, consistent_until proph.consistent (firstn obs_seq i) p := by
  intro obs_seq
  rcases proph.coverage obs_seq with ⟨p, Hp⟩
  refine ⟨p, ?_⟩
  intro i
  induction i with
  | zero =>
      constructor
      · exact Hp 0
      · trivial
  | succ i IH =>
      constructor
      · exact Hp (i + 1)
      · exact IH

@[rocq_alias Prophecy.new]
def «new».{g} (mn : String) : fnsig_t Prophecy.ID.{g} (ULift.{g+1,0} Unit) :=
  fnsig ("φ.new" ++ mn) (fntyp Prophecy.ID.{g} (ULift.{g+1,0} Unit))

@[rocq_alias Prophecy.resolve]
def resolve.{g} (mn : String) :
    fnsig_t (Prophecy.ID.{g} × SAny.t.{g}) (ULift.{g+1,0} Unit) :=
  fnsig ("φ.resolve" ++ mn)
    (fntyp (Prophecy.ID.{g} × SAny.t.{g}) (ULift.{g+1,0} Unit))

@[rocq_alias Prophecy.close]
def close.{g} (mn : String) : fnsig_t Prophecy.ID.{g} (ULift.{g+1,0} Unit) :=
  fnsig ("φ.close" ++ mn) (fntyp Prophecy.ID.{g} (ULift.{g+1,0} Unit))

@[rocq_alias Prophecy.exports]
def exports (mn : String) : GSet String :=
  LawfulSet.ofList [(fn_name (Prophecy.«new».{0} mn)),
    (fn_name (Prophecy.resolve.{0} mn)), (fn_name (Prophecy.close.{0} mn))]

end Prophecy

end CRIS
