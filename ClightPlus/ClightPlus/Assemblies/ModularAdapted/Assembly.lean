module
public import ClightPlus.Assemblies.ModularAdapted.Entry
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
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ] [clightmemGS «Σ»]
def programAssembly (args : Startup.arguments) :
  AdaptedProgramAssembly (Γ := Γ) (β := β) (τ := τ) prog args (pre args) (post args) (sp args) where
  units := units
  srcs := sources
  sources := rfl
  identifiers := by decide +kernel
  unique := by decide +kernel
  linked := linked
  proofs := by
    intro u IN
    simp only [units, List.mem_cons, List.not_mem_nil, _root_.or_false] at IN
    rcases IN with rfl | rfl | rfl
    · exact ClightPlus.Modules.ModularCaller.Proofs.completed
    · exact ClightPlus.Modules.ModularConsumer.Proofs.completed
    · exact ClightPlus.Modules.ModularCallee.Proofs.completed
  selectedPre := selectedPre args
  selectedPost := selectedPost args
  bindings := by
    intro u IN
    simp only [units, List.mem_cons, List.not_mem_nil, _root_.or_false] at IN
    rcases IN with rfl | rfl | rfl
    · exact ⟨requirements_m0, imports_m0 args⟩
    · exact ⟨requirements_m1, imports_m1 args⟩
    · exact ⟨requirements_m2, imports_m2 args⟩
  providers := by
    intro u IN
    simp only [units, List.mem_cons, List.not_mem_nil, _root_.or_false] at IN
    rcases IN with rfl | rfl | rfl
    · exact provider_m0 args
    · exact provider_m1 args
    · exact provider_m2 args
  agreement := agreement args
def assembly (args : Startup.arguments) : LegacyAssembly (Γ := Γ) (β := β) (τ := τ) prog args where
  pre := pre args
  post := post args
  main := mainFunction
  main_name := by rw [main_symbol]; rfl
  idx := 2
  fd := ClightPlus.Modules.ModularCaller.AST.f_main
  main_id := by simpa only [main_symbol] using! id_2
  main_def := by simpa only [main_symbol] using! def_2
  main_type := main_type
  environment_wf := wf
  memory := by simpa only [sp_eq] using memory_specs («Σ» := «Σ») args
  main_lookup := by simpa only [sp_eq] using! lookup_1 args
  entry_lookup := by simpa only [sp_eq] using entry_lookup («Σ» := «Σ») args
  program := by simpa only [sp_eq] using (programAssembly (Γ := Γ) (β := β) (τ := τ) args).refinement
  meta_arg := Entry.meta_arg
  entry_resources := Entry.resources args
end
theorem certified : Certification.claim_all_args prog := by
  apply assemble_all_args prog false types init input
  · intro β τ Hinv Hcris args VALID
    exact target_wf (Γ := Certification.behavioralΓ) (β := β) (τ := τ)
  · intro β τ Hinv Hcris Hmem args VALID
    exact ⟨assembly (Γ := Certification.behavioralΓ) (β := β) (τ := τ) args⟩
end ClightPlus.Assemblies.ModularAdapted
