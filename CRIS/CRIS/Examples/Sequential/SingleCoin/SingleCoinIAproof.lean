/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.SingleCoin.SingleCoinIPproof
public import CRIS.Examples.Sequential.SingleCoin.SingleCoinPAproof
public import CRIS.Library.Prophecy.ProphecyFacts
public import CRIS.Simulations.CtxRefine.CtxRefineFacts
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Single-coin concrete-to-abstract proof

Lean port of `sequential/single_coin/SingleCoinIAproof.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace SingleCoinIA

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} [α : GAT.t.{g+2}]
variable [β : GATIntp.t (iProp «Σ») α] {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [prophGS «Σ»] [coinGS «Σ»]

variable (sp : specmap.{g+1} «Σ»)

@[rocq_alias SingleCoinIA.ctxr]
theorem ctxr (md : Mod.t.{g+1} «Σ») :
    real_mod md →
    iprop(ProphecyA.initial_cond («Σ» := «Σ») ∗
      SingleCoinA.init_cond («Σ» := «Σ»)) ⊢
      refines (Γ := Γ) (α := α) (β := β)
        (SingleCoinI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) ★ md)
        (SingleCoinA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp ★ md) := by
  intro Hreal
  have HrealP : ∀ mn : String,
      real_mod (SingleCoinP.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) mn) := by
    intro mn fno x hx
    unfold SingleCoinP.t SMod.to_mod Mod.fnsems SMod.fnsems SingleCoinP.Mod at hx
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at hx
    cases hget : (SingleCoinP.fnsems («Σ» := «Σ») mn)[fno]? with
    | none =>
        simp [hget] at hx
    | some opt =>
        cases opt with
        | none =>
            simp [hget] at hx
            subst x
            trivial
        | some y =>
            simp [hget, SMod.fnsem_to_mod] at hx
            subst x
            cases y with
            | mk msk0 bd =>
                have hmask : msk0 = SingleCoinP.mask («Σ» := «Σ») := by
                  change PartialMap.get? (SingleCoinP.fnsems («Σ» := «Σ») mn) fno =
                    some (some (msk0, bd)) at hget
                  unfold SingleCoinP.fnsems at hget
                  rw [Iris.Std.LawfulPartialMap.ofList_cons,
                    Iris.Std.lookup_insert_Some] at hget
                  rcases hget with ⟨_, hget⟩ | ⟨_, hget⟩
                  · injection hget with hget
                    exact (congrArg Prod.fst hget).symm
                  rw [Iris.Std.LawfulPartialMap.ofList_cons,
                    Iris.Std.lookup_insert_Some] at hget
                  rcases hget with ⟨_, hget⟩ | ⟨_, hget⟩
                  · injection hget with hget
                    exact (congrArg Prod.fst hget).symm
                  change PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fno =
                    some (some (msk0, bd)) at hget
                  rw [Iris.Std.lookup_empty] at hget
                  cases hget
                rw [hmask]
                constructor
                · intro P
                  rfl
                · intro X htake
                  letI : Decidable (∃ P : Prop, X = EventProp.{g+1} P) :=
                    Classical.propDecidable _
                  simp [SingleCoinP.mask, msk_real] at htake
                  exact of_decide_eq_true htake
  iintro H
  icases H with ⟨HP, HC⟩
  iapply (prophecy_main (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (mds := SingleCoinA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) sp)
    (mdt := SingleCoinI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ))
    (ctx := md)
    (mdm := fun mn =>
      SingleCoinP.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
    HrealP Hreal)
  isplitl []
  · iintro %mn
    iapply (main_adequacy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ)
      (Mt := SingleCoinIP.MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) mn)
      (Ms := SingleCoinIP.MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) mn)
      (Ist := SingleCoinIP.IstFull (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) mn))
    iapply (SingleCoinIP.sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) (mn := mn))
  · isplitl [HP]
    · iexact HP
    · iintro %mn
      iapply (main_adequacy (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ)
        (Mt := SingleCoinPA.MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn)
        (Ms := SingleCoinPA.MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) (sp := sp))
        (Ist := SingleCoinPA.Ist («Σ» := «Σ»)))
      iapply (SingleCoinPA.sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) (mn := mn) (sp := sp))
      iexact HC

end SingleCoinIA

end

end CRIS
