module
public import ClightPlus.Assemblies.Coverage.Facts
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Assemblies.Coverage
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode ModuleTemplate ModularCertification Ctypes Clightdefs
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option smartUnfolding false
open CRIS itreeS Iris BI Iris.Std ModuleTemplate
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [clightmemGS «Σ»]
def body_0 (mode : FailureMode.t) : fbody.{0} «Σ» :=
  FailureMode.cfun mode (fntyp (List val) val)
    (Variadic.interp_function env.genv env.ce env.publics ClightPlus.Modules.Coverage.AST.f_main mode)
omit [clightmemGS «Σ»] in
theorem raw_functions (mode : FailureMode.t) :
  (ProgramTemplate.raw («Σ» := «Σ») prog mode).fnsems = (PartialMap.insert ∅ (fname.funid "main") (some (msk_real (msk_scp [] msk_true), (none, body_0 mode)))) := by
  with_unfolding_all rfl
omit [clightmemGS «Σ»] in
theorem raw_m0 (mode : FailureMode.t) :
  (ModuleTemplate.raw («Σ» := «Σ») ClightPlus.Modules.Coverage.AST.prog env mode).fnsems = (PartialMap.insert ∅ (fname.funid "main") (some (msk_real (msk_scp [] msk_true), (none, body_0 mode)))) := by
  with_unfolding_all rfl
def local_0 : ModuleTemplate.Function («Σ» := «Σ») ClightPlus.Modules.Coverage.AST.prog env :=
  ⟨fname.funid "main", by
    change (PartialMap.get? _ _).isSome = true
    rw [raw_m0]
    simp [lookup_insert, lookup_insert_ne]⟩
def function_0 : ProgramTemplate.Function («Σ» := «Σ») prog :=
  ⟨fname.funid "main", by
    change (PartialMap.get? _ _).isSome = true
    rw [raw_functions]
    simp [lookup_insert, lookup_insert_ne]⟩
def mainFunction : ProgramTemplate.Function («Σ» := «Σ») prog := function_0
def units : List (Interface «Σ») := [ClightPlus.Modules.Coverage.Contracts.interface]
omit [clightmemGS «Σ»] in
theorem function_domain (mode : FailureMode.t) (fn : fname) :
  fn ∈ FinMapDom.dom (ProgramTemplate.raw («Σ» := «Σ») prog mode).fnsems ↔
    fn = fname.funid "main" := by
  change (PartialMap.get? _ fn).isSome = true ↔ _
  by_cases H0 : fname.funid "main" = fn
  · subst fn; simp [raw_functions, lookup_insert, lookup_insert_ne]
  simp [raw_functions, lookup_insert_ne, lookup_empty, H0, Ne.symm H0]
end
end ClightPlus.Assemblies.Coverage
