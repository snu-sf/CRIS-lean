module
public import ClightPlus.Assemblies.Argv.Resources
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Assemblies.Argv
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode ModuleTemplate ModularCertification Ctypes Clightdefs
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option smartUnfolding false
open CRIS itreeS Iris BI Iris.Std ModuleTemplate
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ] [clightmemGS «Σ»]
namespace Entry
theorem resources (args : Startup.arguments) : uninit ((1 : Iris.Std.Qp) / 2) ⊢@{iProp «Σ»}
  ArgvInitTemplate.entry_pre prog args (pre args) (post args) mainFunction := by
  iintro U
  iunfold ArgvInitTemplate.entry_pre
  isplitl [U]
  · iexact U
  · iintro %argv ⟨_, _, ARGV⟩
    imodintro
    iexists (()↑ : Any.t.{0})
    isplitl [ARGV]
    · iunfold pre, Modules.Argv.Contracts.pre
      iexists argv
      iframe
      ipure_intro; rfl
    · iintro %ret POST
      imodintro
      iunfold post, Modules.Argv.Contracts.post in POST
      ipure POST
      ipure_intro
      exact ⟨Int.repr (Modules.Argv.Contracts.result args), POST⟩
end Entry
end
end ClightPlus.Assemblies.Argv
