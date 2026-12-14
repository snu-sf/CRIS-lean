module
public import ClightPlus.Assemblies.Pointer.Layout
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
-- Authored assembly contracts and compatibility proofs; regeneration preserves this file.
def pre (args : Startup.arguments) : ProgramTemplate.Conditions («Σ» := «Σ») prog := ClightPlus.Modules.Pointer.Contracts.pre env args
def post (args : Startup.arguments) : ProgramTemplate.Conditions («Σ» := «Σ») prog := ClightPlus.Modules.Pointer.Contracts.post env args
def sp (args : Startup.arguments) : specmap.{0} «Σ» := WholeTemplate.sp prog (pre args) (post args) mainFunction
def selectedPre (args : Startup.arguments) (u : Interface «Σ») :
    Conditions («Σ» := «Σ») u.prog env := u.pre env args
def selectedPost (args : Startup.arguments) (u : Interface «Σ») :
    Conditions («Σ» := «Σ») u.prog env := u.post env args
theorem sp_eq (args : Startup.arguments) : sp («Σ» := «Σ») args = WholeTemplate.sp prog (pre args) (post args) mainFunction := by
  rfl
theorem agreement (args : Startup.arguments) :
  SMod.addL ((units («Σ» := «Σ»)).map (fun u =>
    ModuleTemplate.N u.prog env (selectedPre args u) (selectedPost args u))) =
    ProgramTemplate.N prog (pre args) (post args) := by
  change SMod.add (ProgramTemplate.N prog (pre args) (post args)) (SMod.empty «Σ») = _
  apply SMod.t_eq
  · change merge_sort Iris.Std.String.le [] = []
    exact List.Perm.eq_nil (merge_sort_Permutation Iris.Std.String.le [])
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro fn
    simp only [SMod.add, SMod.fnsems, SMod.empty, lookup_union_with_uwnd_raw, lookup_empty]
    cases (ProgramTemplate.N («Σ» := «Σ») prog (pre args) (post args)).fnsems[fn]? <;> rfl
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro key
    simp [SMod.add, SMod.initial_st, SMod.empty, ProgramTemplate.N,
      lookup_union_with_uwnd_raw, lookup_empty]
theorem lookup_0 (args : Startup.arguments) : PartialMap.get? (sp («Σ» := «Σ») args).1 (fname.funid "bump") =
  fsp_some (ProgramTemplate.contract («Σ» := «Σ») prog (pre args) (post args) function_0) := by
  obtain ⟨body, _, LOOK⟩ := ProgramTemplate.N_lookup prog (pre args) (post args) (function_0 («Σ» := «Σ»))
  simp only [sp_eq, WholeTemplate.sp, WholeTemplate.annotated, SMod.sp_from, SMod.sp_core_from,
      lookup_omap_id, cStart_lookup_extTreeMap_map, SMod.fnsems, SMod.add,
      lookup_union_with_uwnd,
      InitTemplate.N, ProgramTemplate.singleton, MemN.Mod, MemN.fnsems,
      ExternalTemplate.N, ExternalTemplate.fnsems, LawfulPartialMap.ofList_cons,
      cStart_lookup_extTreeMap_map]
  have LOOK' : PartialMap.get? (ProgramTemplate.N prog (pre args) (post args)).fnsems (fname.funid "bump") = some (some (ProgramTemplate.contract_mask,
      (fsp_some (ProgramTemplate.contract («Σ» := «Σ») prog (pre args) (post args) function_0), body))) := LOOK
  rw [LOOK']
  repeat first
    | rw [lookup_singleton]
    | rw [lookup_singleton_ne (by decide)]
    | rw [lookup_insert]
    | rw [lookup_insert_ne (by decide)]
  rfl
theorem lookup_1 (args : Startup.arguments) : PartialMap.get? (sp («Σ» := «Σ») args).1 (fname.funid "main") =
  fsp_some (ProgramTemplate.contract («Σ» := «Σ») prog (pre args) (post args) function_1) := by
  obtain ⟨body, _, LOOK⟩ := ProgramTemplate.N_lookup prog (pre args) (post args) (function_1 («Σ» := «Σ»))
  simp only [sp_eq, WholeTemplate.sp, WholeTemplate.annotated, SMod.sp_from, SMod.sp_core_from,
      lookup_omap_id, cStart_lookup_extTreeMap_map, SMod.fnsems, SMod.add,
      lookup_union_with_uwnd,
      InitTemplate.N, ProgramTemplate.singleton, MemN.Mod, MemN.fnsems,
      ExternalTemplate.N, ExternalTemplate.fnsems, LawfulPartialMap.ofList_cons,
      cStart_lookup_extTreeMap_map]
  have LOOK' : PartialMap.get? (ProgramTemplate.N prog (pre args) (post args)).fnsems (fname.funid "main") = some (some (ProgramTemplate.contract_mask,
      (fsp_some (ProgramTemplate.contract («Σ» := «Σ») prog (pre args) (post args) function_1), body))) := LOOK
  rw [LOOK']
  repeat first
    | rw [lookup_singleton]
    | rw [lookup_singleton_ne (by decide)]
    | rw [lookup_insert]
    | rw [lookup_insert_ne (by decide)]
  rfl
theorem entry_lookup (args : Startup.arguments) : PartialMap.get? (sp («Σ» := «Σ») args).1 fname.entry =
  fsp_some (InitTemplate.spec («Σ» := «Σ») prog (pre args) (post args) mainFunction) := by
  simp only [sp_eq, WholeTemplate.sp, WholeTemplate.annotated, SMod.sp_from, SMod.sp_core_from,
      lookup_omap_id, cStart_lookup_extTreeMap_map, SMod.fnsems, SMod.add,
      lookup_union_with_uwnd, ProgramTemplate.N, raw_functions,
      InitTemplate.N, ProgramTemplate.singleton, MemN.Mod, MemN.fnsems,
      ExternalTemplate.N, ExternalTemplate.fnsems, LawfulPartialMap.ofList_cons,
      cStart_lookup_extTreeMap_map]
  repeat first
    | rw [lookup_singleton]
    | rw [lookup_singleton_ne (by decide)]
    | rw [lookup_insert]
    | rw [lookup_insert_ne (by decide)]
  rfl
theorem memory_specs (args : Startup.arguments) : MemN.sp (get_genv prog) ⊆ sp («Σ» := «Σ») args := by
  constructor
  · intro fn fsp FIND
    simp only [MemN.sp, MemA.sp, LawfulPartialMap.ofList_cons, lookup_insert_Some] at FIND
    repeat' (rcases FIND with ⟨rfl, rfl⟩ | ⟨_, FIND⟩)
    all_goals try { change PartialMap.get? (∅ : GMap fname (fspec_rel «Σ»)) fn = some fsp at FIND
                    simp only [lookup_empty] at FIND; cases FIND }
    all_goals
      simp only [sp_eq, WholeTemplate.sp, WholeTemplate.annotated, SMod.sp_from, SMod.sp_core_from,
      lookup_omap_id, cStart_lookup_extTreeMap_map, SMod.fnsems, SMod.add,
      lookup_union_with_uwnd, ProgramTemplate.N, raw_functions,
      InitTemplate.N, ProgramTemplate.singleton, MemN.Mod, MemN.fnsems,
      ExternalTemplate.N, ExternalTemplate.fnsems, LawfulPartialMap.ofList_cons,
      cStart_lookup_extTreeMap_map]
      repeat first
        | rw [lookup_singleton]
        | rw [lookup_singleton_ne (by decide)]
        | rw [lookup_insert]
        | rw [lookup_insert_ne (by decide)]
      rfl
  · intro _; rfl
theorem imports_m0 (args : Startup.arguments) :
    Supports (sp («Σ» := «Σ») args) (ClightPlus.Modules.Pointer.Contracts.imports env args) := by
  apply Supports.of_subset
  constructor
  · intro fn fsp FIND
    simp only [ClightPlus.Modules.Pointer.Contracts.imports, lookup_singleton_Some] at FIND
    obtain ⟨rfl, rfl⟩ := FIND
    simpa [pre, post, ProgramTemplate.contract, ClightPlus.Modules.Pointer.Contracts.pre,
      ClightPlus.Modules.Pointer.Contracts.post, ClightPlus.Modules.Pointer.Contracts.bump_spec, ClightPlus.Modules.Pointer.Contracts.bump_pre,
      ClightPlus.Modules.Pointer.Contracts.bump_post, function_0] using! lookup_0 («Σ» := «Σ») args
  · intro H; cases H
theorem provider_m0 (args : Startup.arguments) (fn : Function («Σ» := «Σ») ClightPlus.Modules.Pointer.AST.prog env) :
    ⊢@{iProp «Σ»} fspec_imply
      (fspec_to_rel (ModuleTemplate.contract ClightPlus.Modules.Pointer.AST.prog env
        (ClightPlus.Modules.Pointer.Contracts.pre env args) (ClightPlus.Modules.Pointer.Contracts.post env args) fn))
      (fspec_to_rel (ModuleTemplate.contract ClightPlus.Modules.Pointer.AST.prog env
        (selectedPre args ClightPlus.Modules.Pointer.Contracts.interface) (selectedPost args ClightPlus.Modules.Pointer.Contracts.interface) fn)) := by
  exact fspec_imply_refl _
end
end ClightPlus.Assemblies.Pointer
