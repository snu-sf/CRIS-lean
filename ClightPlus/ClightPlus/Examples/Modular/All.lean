module
public import ClightPlus.Examples.Modular.AssemblyContracts
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.ModularExample.Assembly
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode ModuleTemplate ModularCertification AST
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option smartUnfolding false
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

def programAssembly (args : Startup.arguments) :
    ProgramAssembly (Γ := Γ) (β := β) (τ := τ) prog args pre post sp where
  units := units
  srcs := sources
  sources := rfl
  identifiers := by decide +kernel
  unique := by decide +kernel
  linked := linked
  proofs := by
    intro u IN
    simp only [units, List.mem_cons, List.not_mem_nil, _root_.or_false] at IN
    rcases IN with rfl | rfl
    · exact Caller.module_proof
    · exact Callee.module_proof
  bindings := by
    intro u IN
    simp only [units, List.mem_cons, List.not_mem_nil, _root_.or_false] at IN
    rcases IN with rfl | rfl
    · refine ⟨?_, ?_, caller_specs⟩
      · exact ⟨wf, 2, f_reader, reader_id, reader_def, rfl⟩
      · constructor
        · intro fn fsp LOOK
          change PartialMap.get? (PartialMap.singleton (fname.funid "read_shared")
            (fspec_to_rel (ModularExample.contract («Σ» := «Σ») env))) fn = some fsp at LOOK
          rw [lookup_singleton_Some] at LOOK
          obtain ⟨rfl, rfl⟩ := LOOK
          exact reader_lookup
        · intro _; rfl
    · refine ⟨wf, ?_, callee_specs⟩
      constructor
      · intro fn fsp LOOK
        change PartialMap.get? (∅ : GMap fname (fspec_rel «Σ»)) fn = some fsp at LOOK
        simp only [lookup_empty] at LOOK
        cases LOOK
      · intro _; rfl
  agreement := agreement args

def assembly (args : Startup.arguments) :
    LegacyAssembly (Γ := Γ) (β := β) (τ := τ) prog args where
  pre := pre
  post := post
  main := mainFunction
  main_name := by
    simp [mainFunction, prog, Clightdefs.mkprogram, main, Clightdefs.string_of_ident_of_string]
  idx := 1
  fd := f_main
  main_id := by
    simpa [prog, Clightdefs.mkprogram, main, Clightdefs.string_of_ident_of_string] using main_id
  main_def := by
    simpa [prog, Clightdefs.mkprogram, main, Clightdefs.string_of_ident_of_string] using main_def
  main_type := main_type
  environment_wf := wf
  memory := memory_specs
  main_lookup := main_lookup
  entry_lookup := entry_lookup
  program := (programAssembly args).refinement
  meta_arg := (()↑ : Any.t.{0})
  entry_resources := entry_resources
end

theorem certified : Certification.claim_all_args prog := by
  apply assemble_all_args prog false types init input
  · intro β τ Hinv Hcris args VALID
    exact target_wf (Γ := Certification.behavioralΓ) (β := β) (τ := τ)
  · intro β τ Hinv Hcris Hmem args VALID
    exact ⟨assembly (Γ := Certification.behavioralΓ) (β := β) (τ := τ) args⟩
end ClightPlus.ModularExample.Assembly
