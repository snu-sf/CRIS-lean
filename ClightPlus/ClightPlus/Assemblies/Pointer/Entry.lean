module
public import ClightPlus.Assemblies.Pointer.Resources
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Assemblies.Pointer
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
def meta_arg : Any.t.{0} := (()↑ : Any.t.{0})
theorem resources (args : Startup.arguments) : uninit ((1 : Iris.Std.Qp) / 2) ⊢@{iProp «Σ»}
  InitTemplate.entry_pre prog (pre args) (post args) mainFunction meta_arg := by
  simp only [InitTemplate.entry_pre, pre, post, mainFunction]
  iintro U
  isplitl [U]
  · iexact U
  · isplitl []
    · iintro ⟨GLOBALS, _⟩
      imodintro
      iunfold ClightPlus.Modules.Pointer.Contracts.pre
      simp only [function_1, if_neg (by decide : fname.funid "main" ≠ fname.funid "bump")]
      ipure_intro; trivial
    · iintro %ret POST
      imodintro
      iunfold Modules.Pointer.Contracts.post in POST
      ieval (change (iprop(∃ n : Int.int, ⌜ret = ((Vint n)↑ : Any.t.{0})⌝) : iProp «Σ») ⊢ _) in POST
      icases POST with ⟨%n, %EQ⟩
      ipure_intro
      exact ⟨n, EQ⟩
end Entry
end
end ClightPlus.Assemblies.Pointer
