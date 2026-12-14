module
public import ClightPlus.Examples.Modular.AssemblyFacts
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

def env : Environment := .ofProgram prog
def pre : ProgramTemplate.Conditions («Σ» := «Σ») prog := fun _ => ModularExample.pre env
def post : ProgramTemplate.Conditions («Σ» := «Σ») prog := fun _ => ModularExample.post env

omit [clightmemGS «Σ»] in
set_option smartUnfolding true in
theorem raw_functions (mode : FailureMode.t) :
    (ProgramTemplate.raw («Σ» := «Σ») prog mode).fnsems =
    PartialMap.insert
      (PartialMap.insert ∅ (fname.funid "read_shared")
        (some (msk_real (msk_scp [] msk_true), (none, Callee.compiled env mode))))
      (fname.funid "main")
        (some (msk_real (msk_scp [] msk_true), (none, Caller.compiled env mode))) := by
  simp only [ProgramTemplate.raw, compile_mode, prog, Clightdefs.mkprogram, get_fnsems_mode,
    reader, main, Clightdefs.string_of_ident_of_string,
    Callee.compiled, Caller.compiled, env, Environment.ofProgram, ProgramTemplate.genv]

omit [clightmemGS «Σ»] in
theorem function_domain (mode : FailureMode.t) (fn : fname) :
    fn ∈ FinMapDom.dom (ProgramTemplate.raw («Σ» := «Σ») prog mode).fnsems ↔
      fn = fname.funid "main" ∨ fn = fname.funid "read_shared" := by
  change (PartialMap.get? _ fn).isSome = true ↔ _
  rw [raw_functions]
  by_cases M : fname.funid "main" = fn
  · subst fn; simp [lookup_insert]
  · rw [lookup_insert_ne M]
    by_cases R : fname.funid "read_shared" = fn
    · subst fn; simp [lookup_insert]
    · simp [lookup_insert_ne R, lookup_empty, Ne.symm M, Ne.symm R]

def mainFunction : ProgramTemplate.Function («Σ» := «Σ») prog :=
  ⟨fname.funid "main", by
    change (PartialMap.get? _ _).isSome = true
    rw [raw_functions, lookup_insert]; rfl⟩
def readerFunction : ProgramTemplate.Function («Σ» := «Σ») prog :=
  ⟨fname.funid "read_shared", by
    change (PartialMap.get? _ _).isSome = true
    rw [raw_functions, lookup_insert_ne (by decide), lookup_insert]; rfl⟩

def units : List (Interface «Σ») := [callerInterface, calleeInterface]
def sp : specmap.{0} «Σ» := WholeTemplate.sp prog pre post mainFunction

theorem agreement (args : Startup.arguments) :
    SMod.addL ((units («Σ» := «Σ»)).map (fun u =>
      ModuleTemplate.N u.prog env (u.pre env args) (u.post env args))) =
    ProgramTemplate.N prog pre post := by
  apply SMod.t_eq
  · have SORT : merge_sort Iris.Std.String.le [] = [] :=
      List.Perm.eq_nil (merge_sort_Permutation Iris.Std.String.le [])
    simp [units, SMod.addL, SMod.add, SMod.empty, SMod.scopes,
      callerInterface, calleeInterface, ModuleTemplate.N, ProgramTemplate.N, SORT]
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro fn
    have M : fname.funid "main" ∈ FinMapDom.dom
        (ProgramTemplate.raw («Σ» := «Σ») prog .N).fnsems := (mainFunction («Σ» := «Σ»)).property
    have R : fname.funid "read_shared" ∈ FinMapDom.dom
        (ProgramTemplate.raw («Σ» := «Σ») prog .N).fnsems := (readerFunction («Σ» := «Σ»)).property
    have CM : fname.funid "main" ∈ FinMapDom.dom
        (ModuleTemplate.raw («Σ» := «Σ») caller env .N).fnsems :=
      (Caller.mainFunction («Σ» := «Σ») env).property
    have CR : fname.funid "read_shared" ∈ FinMapDom.dom
        (ModuleTemplate.raw («Σ» := «Σ») callee env .N).fnsems :=
      (Callee.readerFunction («Σ» := «Σ») env).property
    by_cases Hmain : fname.funid "main" = fn
    · subst fn
      simp [units, callerInterface, calleeInterface, SMod.addL, SMod.add, SMod.empty, SMod.fnsems,
        ModuleTemplate.N, ProgramTemplate.N, raw_functions, Caller.raw_functions, Callee.raw_functions,
        Std.ExtTreeMap.getElem?_map, ModuleTemplate.attach, ProgramTemplate.attach,
        lookup_union_with_uwnd_raw, M, CM, mainFunction, Caller.mainFunction,
        ModuleTemplate.contract, ProgramTemplate.contract, pre, post,
        PartialMap.get?, PartialMap.insert, Std.ExtTreeMap.getElem?_insert] <;>
          simp_all [Std.ExtTreeMap.getElem?_alter, ModuleTemplate.attach, ProgramTemplate.attach,
            ModuleTemplate.contract, ProgramTemplate.contract, pre, post, contract_mask]
    · by_cases Hreader : fname.funid "read_shared" = fn
      · subst fn
        simp [units, callerInterface, calleeInterface, SMod.addL, SMod.add, SMod.empty, SMod.fnsems,
          ModuleTemplate.N, ProgramTemplate.N, raw_functions, Caller.raw_functions, Callee.raw_functions,
          Std.ExtTreeMap.getElem?_map, ModuleTemplate.attach, ProgramTemplate.attach,
          lookup_union_with_uwnd_raw, R, CR, readerFunction, Callee.readerFunction,
          ModuleTemplate.contract, ProgramTemplate.contract, pre, post,
          PartialMap.get?, PartialMap.insert, Std.ExtTreeMap.getElem?_insert] <;>
          simp_all [Std.ExtTreeMap.getElem?_alter, ModuleTemplate.attach, ProgramTemplate.attach,
            ModuleTemplate.contract, ProgramTemplate.contract, pre, post, contract_mask]
      · simp [units, callerInterface, calleeInterface, SMod.addL, SMod.add, SMod.empty, SMod.fnsems,
          ModuleTemplate.N, ProgramTemplate.N, raw_functions, Caller.raw_functions, Callee.raw_functions,
          Std.ExtTreeMap.getElem?_map, lookup_union_with_uwnd_raw,
          PartialMap.get?, PartialMap.insert, Std.ExtTreeMap.getElem?_insert, Hmain, Hreader, Ne.symm Hmain, Ne.symm Hreader] <;>
          simp_all [Std.ExtTreeMap.getElem?_alter, ModuleTemplate.attach, ProgramTemplate.attach,
            ModuleTemplate.contract, ProgramTemplate.contract, pre, post, contract_mask]
  · with_unfolding_all rfl
end
end ClightPlus.ModularExample.Assembly
