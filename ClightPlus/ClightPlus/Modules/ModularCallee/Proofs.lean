module
public import ClightPlus.Modules.ModularCallee.Layout
import all Init.Data.String.Defs
public import ClightPlus.Modules.ModularCallee.Proofs.Function
@[expose] public section
namespace ClightPlus.Modules.ModularCallee
open CRIS itreeS Iris BI Iris.Std ModuleTemplate
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [clightmemGS «Σ»]
namespace Proofs
-- Import additional proof and helper files from this module's Proofs/ directory.
theorem completed : Completed (Γ := Γ) (β := β) (τ := τ) := by
  apply IndependentProof.of_functions
  intro env args VALID sp REQ IMPORTS MEMORY fn
  rcases fn with ⟨fn, IN⟩
  change (PartialMap.get? (ModuleTemplate.raw («Σ» := «Σ») AST.prog env .N).fnsems fn).isSome = true at IN
  rw [Function.raw_functions] at IN
  by_cases E : fname.funid "read_shared" = fn
  · subst fn
    exact Function.reader_simulation env sp REQ.1 MEMORY
  · simp only [lookup_insert_ne E, lookup_empty, Option.isSome_none, Bool.false_eq_true] at IN
end Proofs
end
end ClightPlus.Modules.ModularCallee
