module
public import ClightPlus.Modules.ModularCaller.Contracts
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Modules.ModularCaller
open CRIS itreeS Iris BI Iris.Std ModuleTemplate
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [clightmemGS «Σ»]
def Completed : Prop := IndependentProof (Γ := Γ) (β := β) (τ := τ) Contracts.interface
end
end ClightPlus.Modules.ModularCaller
