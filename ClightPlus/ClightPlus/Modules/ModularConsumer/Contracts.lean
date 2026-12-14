module
public import ClightPlus.Modules.ModularConsumer.Facts
import all Init.Data.String.Defs
public import ClightPlus.Examples.Modular.Contracts
@[expose] public section
namespace ClightPlus.Modules.ModularConsumer
open CRIS itreeS Iris BI Iris.Std ModuleTemplate
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [clightmemGS «Σ»]
open AST Ctypes Clightdefs
namespace Contracts
-- Shared symbolic ownership and return-value contracts.
def pre (env : Environment) (_args : Startup.arguments) : Conditions («Σ» := «Σ») AST.prog env :=
  fun _ => ModularExample.pre env
def post (env : Environment) (_args : Startup.arguments) : Conditions («Σ» := «Σ») AST.prog env :=
  fun _ => ModularExample.post env
/-- This caller discards the result and accepts any defined C value. -/
def acceptable (v : val) : Prop := v ≠ Vundef
def required (env : Environment) : fspec.{0} «Σ» :=
  fspec_simple (fun x : Any.t.{0} => (ModularExample.pre env x,
    fun ret => iprop(∃ v : val, ⌜ret = (v↑ : Any.t.{0})⌝ ∗ ⌜acceptable v⌝)))
def imports (env : Environment) (_args : Startup.arguments) : specmap.{0} «Σ» :=
  (PartialMap.singleton (fname.funid "read_shared") (fspec_to_rel (required env)), false)
def interface : Interface «Σ» where
  prog := AST.prog
  requirements := Facts.Requirements
  pre := pre
  post := post
  imports := imports
end Contracts
end
end ClightPlus.Modules.ModularConsumer
