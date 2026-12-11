/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.Map.MapIMproof
public import CRIS.Examples.Sequential.Map.MapMAproof
public import CRIS.Simulations.CtxRefine.CtxRefineFacts
public import CRIS.Simulations.CtxRefine.MainAdequacy
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Map concrete-to-abstract proof

Lean port of `sequential/map/MapIAproof.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace MapIA

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} [α : GAT.t.{g+2}]
variable [β : GATIntp.t (iProp «Σ») α] {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [mapMGS «Σ»] [mapGS «Σ»] [memGS «Σ»]

@[rocq_alias MapIA.ctxr]
theorem ctxr (sp_s sp_mem : specmap.{g+1} «Σ»)
    (MapInSpMap : MapA.sp («Σ» := «Σ») ⊆ sp_s) :
    MapA.init_cond («Σ» := «Σ») ⊢
      ctx_refines (Γ := Γ) (α := α) (β := β)
        (MapI.t (Γ := Γ) (α := α) (β := β) (τ := τ) ★
          MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)
        (MapA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_s ★
          MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem) := by
  iintro H
  jIntros (ctx_refines_BiProset (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)) SRC
  have HMapIM :
      ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
        (MapI.t (Γ := Γ) (α := α) (β := β) (τ := τ) ★
          MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)
        (MapM.t (Γ := Γ) (α := α) (β := β) (τ := τ)
            (MapM.sp («Σ» := «Σ»)) ★
          MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem) := by
    simpa only [MapIM.SRC, MapIM.TGT] using
      (MapIM.ctxr (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) (sp_s := MapM.sp («Σ» := «Σ»)) (sp_mem := sp_mem)
        (specmap_subseteq_reflexive «Σ» (MapM.sp («Σ» := «Σ»))))
  jPoseProof HMapIM with SRC as ⟨MAP, MEM⟩
  have HMapMA :
      MapA.init_cond («Σ» := «Σ») ⊢
        ctx_refines (Γ := Γ) (α := α) (β := β)
          (MapM.t (Γ := Γ) (α := α) (β := β) (τ := τ)
            (MapM.sp («Σ» := «Σ»)))
          (MapA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_s) := by
    simpa only [MapMA.MapA, MapMA.MapM] using
      (MapMA.ctxr (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) (sp_s := sp_s) (sp_t := MapM.sp («Σ» := «Σ»))
        MapInSpMap (specmap_subseteq_reflexive «Σ» (MapM.sp («Σ» := «Σ»))))
  jPoseProof HMapMA $$ H with MAP as MAP
  jFrame

end MapIA

end

end CRIS
