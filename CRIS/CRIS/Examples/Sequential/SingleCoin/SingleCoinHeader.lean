/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Events
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Single-coin function signatures

Lean port of `sequential/single_coin/SingleCoinHeader.v`.
-/

namespace CRIS

/-- Lean representation of Coq's `unit` for `SingleCoin` arguments. -/
abbrev SingleCoinUnit.{g} : Type g := ULift.{g,0} Unit

/-- Lean representation of Coq's `nat` for `SingleCoin` arguments/results. -/
abbrev SingleCoinNat.{g} : Type g := ULift.{g,0} Nat

/-- Lean representation of Coq's `bool` for `SingleCoin` results. -/
abbrev SingleCoinBool.{g} : Type g := ULift.{g,0} Bool

namespace SingleCoinHdr

@[rocq_alias SingleCoinHdr.new]
def «new».{g} : fnsig_t SingleCoinUnit.{g+1} SingleCoinNat.{g+1} :=
  fnsig "SingleCoin.new" (fntyp SingleCoinUnit.{g+1} SingleCoinNat.{g+1})

@[rocq_alias SingleCoinHdr.read]
def read.{g} : fnsig_t SingleCoinNat.{g+1} SingleCoinBool.{g+1} :=
  fnsig "SingleCoin.read" (fntyp SingleCoinNat.{g+1} SingleCoinBool.{g+1})

end SingleCoinHdr

end CRIS
