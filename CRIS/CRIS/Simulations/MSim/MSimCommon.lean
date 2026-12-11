/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Modules.Mod
public import Batteries.Data.List.Perm
public import CRIS.IrisCompat.Std.FinMapDom
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Module simulation common definitions

Lean port of `theories/simulations/msim/MSimCommon.v`.
-/

namespace CRIS

open itreeS Iris Iris.Discrete BI Iris.Std

set_option linter.unusedVariables false

/-- Contextuality mode for module simulation. -/
@[rocq_alias contextuality]
inductive contextuality : Type where
  | «open» : contextuality
  | closed : contextuality

/-- Return relation type used by module simulation. -/
@[rocq_alias retr_type]
abbrev retr_type.{g,rs,rt} («Σ» : GRA.{g+1}) (Rs : Type rs) (Rt : Type rt) :
    Type _ :=
  Rs -> Rt -> iProp «Σ»

/-- Raw module-simulation relation type. -/
@[rocq_alias msim_type]
abbrev msim_type.{g,rs,rt}
    («Σ» : GRA.{g+1}) (Rs : Type rs) (Rt : Type rt) : Type _ :=
  Bool -> Bool ->
    itree (crisE.{g} «Σ») Rs ->
    itree (crisE.{g} «Σ») Rt ->
    GRAUR «Σ» -> Prop

section Ist

universe g r

variable {«Σ» : GRA.{g+1}}

@[rocq_alias ist_with_eq]
def ist_with_eq {R : Type r} (Ist : iProp «Σ») : retr_type.{g,r,r} «Σ» R R :=
  fun r_src r_tgt => iprop(⌜r_src = r_tgt⌝ ∗ Ist)

end Ist

@[rocq_alias submseteq_NoDup]
theorem submseteq_NoDup {A : Type u} (lt ls : List A)
    (SUB : List.Subperm ls lt) (ND : lt.Nodup) : ls.Nodup := by
  rcases SUB with ⟨ls', PERM, SUBLIST⟩
  exact PERM.nodup_iff.mp (ND.sublist SUBLIST)

end CRIS
