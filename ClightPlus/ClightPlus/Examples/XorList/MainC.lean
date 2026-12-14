/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusExprgen
public import ClightPlus.Compiler.ClightPlusgen
public import ClightPlus.Examples.XorList.CSource.Main
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Compiled xor-list main module

Lean port of `examples/xorlist/MainC.v`.
-/

namespace ClightPlus.XorList.MainC

open CRIS
open Iris BI

noncomputable section

section MainC

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

@[rocq_alias MainC.t]
def t (genv : GEnv.t.{0}) (ce : cp_cenv) («public» : List String) :
    CRIS.Mod.t.{0} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) ∅
    (compile («Σ» := «Σ») main.prog genv ce «public»)

end MainC

set_option allowUnsafeReducibility true in
attribute [irreducible] main.public_idents

end

end ClightPlus.XorList.MainC
