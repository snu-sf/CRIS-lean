/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Scheduler.SchTactics

@[expose] public section

/-! # Focused regression tests for scheduler yield tactics -/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option quotPrecheck false

noncomputable section

section Yield

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [stateGS «Σ»] [schGS Γ «Σ» α]

variable (fls : GMap fname (Option (fbody.{g+1} «Σ»)))
variable (flt : GMap fname (Option (fbody.{g+1} «Σ»)))
variable (Ist : iProp «Σ»)
variable (grel : isim_rel.{g+1,g+1,g+1} «Σ»)
variable {R_s R_t : Type (g+1)}
variable (RR : retr_type.{g+1,g+1,g+1} «Σ» R_s R_t)
variable (ps pt : Bool)
variable (i_s : itree (crisE.{g+1} «Σ») R_s)
variable (i_t : itree (crisE.{g+1} «Σ») R_t)
variable (N : Namespace)

local notation "E_N" => ((↑N : CoPset), (↑N : CoPset))
local notation "Y" =>
  SB.sandbox (msk_true («Σ» := «Σ»))
    (SModTr.trans (Γ := Γ) (α := α) (β := β)
      (∅ : specmap «Σ»)
      (Sch.yield (E := crisE «Σ»)))
local notation "Y_N" =>
  SB.sandbox (msk_true («Σ» := «Σ»))
    (SModTr.trans (Γ := Γ) (α := α) (β := β)
      (∅ : specmap «Σ»)
      (Sch.yield_namespace (E := crisE «Σ») («Σ» := «Σ»)
        (α := α) (β := β) (some N)))
local notation "W" p:arg q:arg src:arg tgt:arg =>
  wsim (Γ := Γ) (α := α) (β := β) fls flt Ist E_N grel
    R_s R_t RR p q src tgt

-- Pins the namespace-source/plain-target branch used by `IncrIAproof`.
example :
    iprop(Ist ∗ (Ist -∗ W true true (Y_N ;;; i_s) i_t)) ⊢
    W ps pt (Y_N ;;; i_s) (Y ;;; i_t) := by
  iintro ⟨IST, Hsim⟩
  sYield

-- Repeated calls must reuse the invariant returned by the preceding yield rule.
example :
    iprop(Ist ∗ (Ist -∗ W true true (Y_N ;;; i_s) i_t)) ⊢
    W ps pt (Y_N ;;; i_s) (Y ;;; Y ;;; i_t) := by
  iintro ⟨IST, Hsim⟩
  sYield
  sYield

-- A source-only namespace yield must not change the target program.
example :
    W true pt i_s i_t ⊢
    W ps pt (Y_N ;;; i_s) i_t := by
  iintro H
  sYieldS
  iexact H

-- `sYields` consumes every immediately matchable target yield, but not the source yield.
example :
    iprop(Ist ∗ (Ist -∗ W true true (Y_N ;;; i_s) i_t)) ⊢
    W ps pt (Y_N ;;; i_s) (Y ;;; Y ;;; i_t) := by
  iintro ⟨IST, Hsim⟩
  sYields

-- A failed iteration must roll back the `cStepsT` prelude instead of consuming `Tau`.
example :
    iprop(Ist ∗ (Ist -∗ W true true i_s i_t)) ⊢
    W ps pt (Y_N ;;; i_s) (Tau i_t) := by
  iintro ⟨IST, Hsim⟩
  sYields
  cStepT
  sYieldS
  iapply Hsim
  iexact IST

end Yield

end
end CRIS
