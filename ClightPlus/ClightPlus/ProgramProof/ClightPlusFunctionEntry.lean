/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.ProgramProof.ClightPlusModuleTemplate

@[expose] public section

/-! Enter a function simulation from exact compiled-body lookups. Contract attachment,
translation, and sandbox lookup are discharged here; the client supplies body simulation. -/
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
namespace ClightPlus
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]
namespace ModuleTemplate
variable (prog : Clight.program) (env : Environment)
variable (pre post : Conditions («Σ» := «Σ») prog env) (sp : specmap.{0} «Σ»)
theorem sim_fun_intro (fn : Function («Σ» := «Σ») prog env)
    (bodyN bodyU : fbody.{0} «Σ»)
    (HN : PartialMap.get? (raw («Σ» := «Σ») prog env .N).fnsems fn.val =
      some (some (msk_real (msk_scp [] msk_true), (none, bodyN))))
    (HU : PartialMap.get? (raw («Σ» := «Σ») prog env .U).fnsems fn.val =
      some (some (msk_real (msk_scp [] msk_true), (none, bodyU))))
    (SIM : ∀ [STATE : stateGS «Σ»]
      (_WFS : Mod.wf (source (Γ := Γ) (β := β) (τ := τ) prog env pre post sp))
      (_WFT : Mod.wf (target (Γ := Γ) (β := β) (τ := τ) prog env)),
      ⊢@{iProp «Σ»} isim_fsem (Γ := Γ) (α := α) (β := β)
        (sandbox_fnsemmap (source (Γ := Γ) (β := β) (τ := τ) prog env pre post sp).fnsems)
        (sandbox_fnsemmap (target (Γ := Γ) (β := β) (τ := τ) prog env).fnsems)
        (Ist STATE) contextuality.open
        (SB.sandbox_body (contract_mask, SModTr.trans_fnsem (Γ := Γ) (β := β) sp
          (fsp_some (contract prog env pre post fn), bodyN)))
        (SB.sandbox_body (msk_real (msk_scp [] msk_true),
          SModTr.trans_fnsem (Γ := Γ) (β := β) ∅ (none, bodyU)))) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
      (source (Γ := Γ) (β := β) (τ := τ) prog env pre post sp)
      (target (Γ := Γ) (β := β) (τ := τ) prog env) Ist fn.val := by
  refine cStart_sim_fun_intro ?_ ?_ SIM
  · intro _ _
    rw [sandbox_fnsemmap_lookup, source_lookup, HN]
    simp only [attach, dif_pos fn.property, Option.map_some]
    rfl
  · intro _ _
    simp only [sandbox_fnsemmap_lookup, target, U, SMod.to_mod, Mod.fnsems,
      SMod.fnsems, cStart_lookup_extTreeMap_map]
    rw [HU]
    rfl
end ModuleTemplate
namespace ProgramTemplate
variable (prog : Clight.program)
variable (pre post : Conditions («Σ» := «Σ») prog) (sp : specmap.{0} «Σ»)
theorem sim_fun_intro (fn : Function («Σ» := «Σ») prog)
    (bodyN bodyU : fbody.{0} «Σ»)
    (HN : PartialMap.get? (raw («Σ» := «Σ») prog .N).fnsems fn.val =
      some (some (msk_real (msk_scp [] msk_true), (none, bodyN))))
    (HU : PartialMap.get? (raw («Σ» := «Σ») prog .U).fnsems fn.val =
      some (some (msk_real (msk_scp [] msk_true), (none, bodyU))))
    (SIM : ∀ [STATE : stateGS «Σ»]
      (_WFS : Mod.wf (source (Γ := Γ) (β := β) (τ := τ) prog pre post sp))
      (_WFT : Mod.wf (target (Γ := Γ) (β := β) (τ := τ) prog)),
      ⊢@{iProp «Σ»} isim_fsem (Γ := Γ) (α := α) (β := β)
        (sandbox_fnsemmap (source (Γ := Γ) (β := β) (τ := τ) prog pre post sp).fnsems)
        (sandbox_fnsemmap (target (Γ := Γ) (β := β) (τ := τ) prog).fnsems)
        (Ist STATE) contextuality.open
        (SB.sandbox_body (contract_mask, SModTr.trans_fnsem (Γ := Γ) (β := β) sp
          (fsp_some (contract prog pre post fn), bodyN)))
        (SB.sandbox_body (msk_real (msk_scp [] msk_true),
          SModTr.trans_fnsem (Γ := Γ) (β := β) ∅ (none, bodyU)))) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
      (source (Γ := Γ) (β := β) (τ := τ) prog pre post sp)
      (target (Γ := Γ) (β := β) (τ := τ) prog) Ist fn.val := by
  refine cStart_sim_fun_intro ?_ ?_ SIM
  · intro _ _
    rw [sandbox_fnsemmap_lookup, source_lookup, HN]
    simp only [attach, dif_pos fn.property, Option.map_some]
    rfl
  · intro _ _
    simp only [sandbox_fnsemmap_lookup, target, U, SMod.to_mod, Mod.fnsems,
      SMod.fnsems, cStart_lookup_extTreeMap_map]
    rw [HU]
    rfl
end ProgramTemplate
end
end ClightPlus
