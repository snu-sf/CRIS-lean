/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.ProgramProof.ClightPlusModuleTemplate
public import ClightPlus.ProofMode.ClightPlusMaskProof
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! Contract cancellation connects the annotated module to its fixed raw N endpoint. -/
namespace ClightPlus
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]

include τ crisG0 in
theorem cancelled_module_refinement (prog : Clight.program) (env : ModuleTemplate.Environment)
    (pre post : ModuleTemplate.Conditions («Σ» := «Σ») prog env) :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
      (SMod.to_mod (Γ := Γ) (β := β) ∅ (SMod.cancel (ModuleTemplate.N prog env pre post)))
      (SMod.to_mod (Γ := Γ) (β := β) ∅ (ModuleTemplate.raw prog env .N)) := by
  apply mask_refinement (Γ := Γ) (β := β) (τ := τ)
  · rfl
  · rfl
  · intro fn entry H
    simp only [SMod.to_mod, SMod.fnsems, PartialMap.get?, Std.ExtTreeMap.getElem?_map] at H
    cases E : (ModuleTemplate.raw («Σ» := «Σ») prog env .N).fnsems[fn]? with
    | none => simp [E] at H
    | some rawentry =>
      obtain ⟨body, rfl⟩ := ModuleTemplate.raw_lookup prog env .N fn rawentry E
      simp only [E, Option.map, Option.some.injEq] at H
      subst entry
      refine ⟨msk_real (msk_scp [] msk_true), ModuleTemplate.contract_mask,
        SModTr.trans_fnsem (Γ := Γ) (β := β) ∅ (none, body), rfl, ?_, ?_⟩
      · have Hin : fn ∈ FinMapDom.dom (ModuleTemplate.raw («Σ» := «Σ») prog env .N).fnsems :=
          Iris.Std.elem_of_dom_2 E
        simp [SMod.to_mod, SMod.fnsems, SMod.cancel, ModuleTemplate.N,
          PartialMap.get?, Std.ExtTreeMap.getElem?_map, E,
          ModuleTemplate.attach, Hin, SMod.cancel_fnsem, SMod.fnsem_to_mod]
      · intro X e Hmsk
        cases e with
        | inl1 a => cases a <;> simpa [msk_real] using Hmsk
        | inr1 e =>
          cases e with
          | inl1 c => exact Hmsk
          | inr1 e =>
            cases e with
            | inl1 p => exact Hmsk
            | inr1 c => cases c <;> simp_all [msk_real, ModuleTemplate.contract_mask, ProgramTemplate.contract_mask, msk_scp, msk_true]
end
end ClightPlus
