module
public import ClightPlus.Modules.Coverage.Proofs.Function
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Modules.Coverage
open CRIS itreeS Iris BI Iris.Std ModuleTemplate
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [clightmemGS «Σ»]
namespace Proofs
theorem completed : Completed (Γ := Γ) (β := β) (τ := τ) := by
  apply IndependentProof.of_functions
  intro env args VALID sp REQ IMPORTS MEMORY
  exact Function.function_proofs env REQ.1 sp MEMORY
end Proofs
end
end ClightPlus.Modules.Coverage
