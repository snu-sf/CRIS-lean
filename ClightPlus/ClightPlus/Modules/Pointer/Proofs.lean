module
public import ClightPlus.Modules.Pointer.Proofs.Main
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Modules.Pointer
open CRIS itreeS Iris BI Iris.Std ModuleTemplate
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [clightmemGS «Σ»]
namespace Proofs
theorem completed : Completed (Γ := Γ) (β := β) (τ := τ) := by
  apply IndependentProof.of_functions
  intro env args VALID sp REQ IMPORTS MEMORY fn
  have BIND : InternalBinding env "bump" (Ctypes.Tfunction (Ctypes.Tcons (Clightdefs.tptr Clightdefs.tint) Ctypes.Tnil) Clightdefs.tvoid cc_default) := by
    change Facts.Requirements env at REQ
    unfold Facts.Requirements at REQ
    tauto
  rcases fn with ⟨fn, IN⟩
  change (PartialMap.get? (ModuleTemplate.raw («Σ» := «Σ») AST.prog env .N).fnsems fn).isSome = true at IN
  rw [Function.raw_functions] at IN
  by_cases B : fname.funid "bump" = fn
  · subst fn
    exact Function.bump_simulation env sp MEMORY
  · by_cases M : fname.funid "main" = fn
    · subst fn
      exact Function.main_simulation env sp IMPORTS BIND MEMORY
    · simp only [lookup_insert_ne B, lookup_insert_ne M, lookup_empty, Option.isSome_none, Bool.false_eq_true] at IN
end Proofs
end
end ClightPlus.Modules.Pointer
