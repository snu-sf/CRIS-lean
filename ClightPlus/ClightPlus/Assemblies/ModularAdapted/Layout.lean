module
public import ClightPlus.Assemblies.ModularAdapted.Facts
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Assemblies.ModularAdapted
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
    (Variadic.interp_function env.genv env.ce env.publics ClightPlus.Modules.ModularConsumer.AST.f_consume_shared mode)
def body_1 (mode : FailureMode.t) : fbody.{0} «Σ» :=
  FailureMode.cfun mode (fntyp (List val) val)
    (Variadic.interp_function env.genv env.ce env.publics ClightPlus.Modules.ModularCaller.AST.f_main mode)
def body_2 (mode : FailureMode.t) : fbody.{0} «Σ» :=
  FailureMode.cfun mode (fntyp (List val) val)
    (Variadic.interp_function env.genv env.ce env.publics ClightPlus.Modules.ModularCallee.AST.f_read_shared mode)
omit [clightmemGS «Σ»] in
theorem raw_functions (mode : FailureMode.t) :
  (ProgramTemplate.raw («Σ» := «Σ») prog mode).fnsems = (PartialMap.insert (PartialMap.insert (PartialMap.insert ∅ (fname.funid "read_shared") (some (msk_real (msk_scp [] msk_true), (none, body_2 mode)))) (fname.funid "main") (some (msk_real (msk_scp [] msk_true), (none, body_1 mode)))) (fname.funid "consume_shared") (some (msk_real (msk_scp [] msk_true), (none, body_0 mode)))) := by
  with_unfolding_all rfl
omit [clightmemGS «Σ»] in
theorem raw_m0 (mode : FailureMode.t) :
  (ModuleTemplate.raw («Σ» := «Σ») ClightPlus.Modules.ModularCaller.AST.prog env mode).fnsems = (PartialMap.insert ∅ (fname.funid "main") (some (msk_real (msk_scp [] msk_true), (none, body_1 mode)))) := by
  with_unfolding_all rfl
omit [clightmemGS «Σ»] in
theorem raw_m1 (mode : FailureMode.t) :
  (ModuleTemplate.raw («Σ» := «Σ») ClightPlus.Modules.ModularConsumer.AST.prog env mode).fnsems = (PartialMap.insert ∅ (fname.funid "consume_shared") (some (msk_real (msk_scp [] msk_true), (none, body_0 mode)))) := by
  with_unfolding_all rfl
omit [clightmemGS «Σ»] in
theorem raw_m2 (mode : FailureMode.t) :
  (ModuleTemplate.raw («Σ» := «Σ») ClightPlus.Modules.ModularCallee.AST.prog env mode).fnsems = (PartialMap.insert ∅ (fname.funid "read_shared") (some (msk_real (msk_scp [] msk_true), (none, body_2 mode)))) := by
  with_unfolding_all rfl
def local_0 : ModuleTemplate.Function («Σ» := «Σ») ClightPlus.Modules.ModularConsumer.AST.prog env :=
  ⟨fname.funid "consume_shared", by
    change (PartialMap.get? _ _).isSome = true
    rw [raw_m1]
    simp [lookup_insert, lookup_insert_ne]⟩
def function_0 : ProgramTemplate.Function («Σ» := «Σ») prog :=
  ⟨fname.funid "consume_shared", by
    change (PartialMap.get? _ _).isSome = true
    rw [raw_functions]
    simp [lookup_insert, lookup_insert_ne]⟩
def local_1 : ModuleTemplate.Function («Σ» := «Σ») ClightPlus.Modules.ModularCaller.AST.prog env :=
  ⟨fname.funid "main", by
    change (PartialMap.get? _ _).isSome = true
    rw [raw_m0]
    simp [lookup_insert, lookup_insert_ne]⟩
def function_1 : ProgramTemplate.Function («Σ» := «Σ») prog :=
  ⟨fname.funid "main", by
    change (PartialMap.get? _ _).isSome = true
    rw [raw_functions]
    simp [lookup_insert, lookup_insert_ne]⟩
def local_2 : ModuleTemplate.Function («Σ» := «Σ») ClightPlus.Modules.ModularCallee.AST.prog env :=
  ⟨fname.funid "read_shared", by
    change (PartialMap.get? _ _).isSome = true
    rw [raw_m2]
    simp [lookup_insert, lookup_insert_ne]⟩
def function_2 : ProgramTemplate.Function («Σ» := «Σ») prog :=
  ⟨fname.funid "read_shared", by
    change (PartialMap.get? _ _).isSome = true
    rw [raw_functions]
    simp [lookup_insert, lookup_insert_ne]⟩
def mainFunction : ProgramTemplate.Function («Σ» := «Σ») prog := function_1
def units : List (Interface «Σ») := [ClightPlus.Modules.ModularCaller.Contracts.interface, ClightPlus.Modules.ModularConsumer.Contracts.interface, ClightPlus.Modules.ModularCallee.Contracts.interface]
omit [clightmemGS «Σ»] in
theorem function_domain (mode : FailureMode.t) (fn : fname) :
  fn ∈ FinMapDom.dom (ProgramTemplate.raw («Σ» := «Σ») prog mode).fnsems ↔
    fn = fname.funid "consume_shared" ∨ fn = fname.funid "main" ∨ fn = fname.funid "read_shared" := by
  change (PartialMap.get? _ fn).isSome = true ↔ _
  by_cases H0 : fname.funid "consume_shared" = fn
  · subst fn; simp [raw_functions, lookup_insert, lookup_insert_ne]
  by_cases H1 : fname.funid "main" = fn
  · subst fn; simp [raw_functions, lookup_insert, lookup_insert_ne]
  by_cases H2 : fname.funid "read_shared" = fn
  · subst fn; simp [raw_functions, lookup_insert, lookup_insert_ne]
  simp [raw_functions, lookup_insert_ne, lookup_empty, H0, Ne.symm H0, H1, Ne.symm H1, H2, Ne.symm H2]
end
end ClightPlus.Assemblies.ModularAdapted
