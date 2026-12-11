/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.Common.ConcRA
public import CRIS.Common.StatePredicate
public import CRIS.Modules.Mod
public import CRIS.Simulations.MSim.MSimCommon
public import CRIS.Simulations.MSim.ISim
public import CRIS.Simulations.MSim.ISimFacts
public import CRIS.Simulations.MSim.ISimAdequacy
public import CRIS.Simulations.CtxRefine.CtxRefine
public import CRIS.Simulations.CtxRefine.ClosedAdequacy
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Main contextual-refinement adequacy

This file contains the main lemma of CRIS: `ISim.t` implies `ctx_refines`.
Lean port of `theories/simulations/ctxrefine/MainAdequacy.v`.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std

section ADEQUACY

universe g

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG0 : crisG Γ «Σ» α β τ]

include τ crisG0 in
@[rocq_alias main_adequacy]
theorem main_adequacy
    (Mt Ms : Mod.t.{g} «Σ») (Ist : stateGS «Σ» → iProp «Σ») :
    ISim.t (Γ := Γ) (α := α) (β := β)
        contextuality.open Ms Mt Ist ⊢
      ctx_refines (Γ := Γ) (α := α) (β := β) Mt Ms := by
  iintro SIM %Ctx
  iapply lsim_closed_adequacy
  iapply (ISim_adequacy (τ := τ) contextuality.open)
  iapply ISim_ctx
  iexact SIM

end ADEQUACY

end CRIS
