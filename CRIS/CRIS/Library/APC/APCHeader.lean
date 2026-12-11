/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.APC.Ordinal
public import CRIS.IrisCompat.Std.Mapset
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # APC function signature header

Lean port of `library/apc/APCHeader.v`.
-/

namespace CRIS

/-- Lean representation of Coq's `Ord.t` when used as an `Any.t` payload. -/
abbrev APCOrd.{g} : Type (g+1) := ULift.{g+1,1} Ord.t

/-- Lean representation of Coq's `unit` when used as an `Any.t` payload. -/
@[rocq_alias APCUnit]
abbrev APCUnit.{g} : Type (g+1) := ULift.{g+1,0} Unit

namespace APC

open Iris.Std

@[rocq_alias APC.apc]
def apc.{g} : fnsig_t APCOrd.{g} APCUnit.{g} :=
  fnsig "APC.apc" (fntyp APCOrd.{g} APCUnit.{g})

@[rocq_alias APC.exports]
def exports.{g} : GSet String := {fn_name apc.{g}}

end APC
end CRIS
