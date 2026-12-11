/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Lib.Any
public import CRIS.IrisCompat.Std.Mapset
public import Iris.Std.Namespaces
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping function names

Lean port of `library/helping/HelpingHeader.v`.
-/

namespace CRIS

open Iris.Std

namespace Helping

@[rocq_alias Helping.run]
def run (mn : String) : String := "★" ++ mn

@[rocq_alias Helping.help]
def help (mn : String) : String := "☆" ++ mn

@[rocq_alias Helping.exports]
def exports (mn : String) : GSet String :=
  LawfulSet.ofList [run mn, help mn]

end Helping

/-- Lean representation of Coq's `option namespace` when used as an `Any.t`
payload without a larger companion field. -/
abbrev HelpNamespace.{g} : Type (g+1) := ULift.{g+1,0} (Option Namespace)

@[rocq_alias help_state]
inductive help_state.{g} where
  | Pend (N : Option Namespace) (arg : SAny.t.{g})
  | InProgress
  | Done (ret : SAny.t.{g})

end CRIS
