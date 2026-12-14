module
public import ClightPlus.Assemblies.ModularAdapted.Layout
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
-- Authored assembly contracts and compatibility proofs; regeneration preserves this file.
def value_post (_ : Any.t.{0}) (ret : Any.t.{0}) : iProp «Σ» :=
  iprop(∃ v : val, ⌜ret = (v↑ : Any.t.{0})⌝)
def pre (args : Startup.arguments) : ProgramTemplate.Conditions («Σ» := «Σ») prog := fun fn =>
  if fn.val = fname.funid "consume_shared" then ClightPlus.Modules.ModularConsumer.Contracts.pre env args local_0 else
  if fn.val = fname.funid "main" then ClightPlus.Modules.ModularCaller.Contracts.pre env args local_1 else
  if fn.val = fname.funid "read_shared" then ClightPlus.Modules.ModularCallee.Contracts.pre env args local_2 else
  fun _ _ => iprop(⌜False⌝)
def post (args : Startup.arguments) : ProgramTemplate.Conditions («Σ» := «Σ») prog := fun fn =>
  if fn.val = fname.funid "consume_shared" then value_post else
  if fn.val = fname.funid "main" then ClightPlus.Modules.ModularCaller.Contracts.post env args local_1 else
  if fn.val = fname.funid "read_shared" then ClightPlus.Modules.ModularCallee.Contracts.post env args local_2 else
  fun _ _ => iprop(⌜False⌝)
def sp (args : Startup.arguments) : specmap.{0} «Σ» := WholeTemplate.sp prog (pre args) (post args) mainFunction
def selectedPre (args : Startup.arguments) (u : Interface «Σ») :
    Conditions («Σ» := «Σ») u.prog env := u.pre env args
def selectedPost (args : Startup.arguments) (u : Interface «Σ») :
    Conditions («Σ» := «Σ») u.prog env := fun fn =>
  if fn.val = fname.funid "consume_shared" then value_post else u.post env args fn
theorem sp_eq (args : Startup.arguments) : sp («Σ» := «Σ») args = WholeTemplate.sp prog (pre args) (post args) mainFunction := by
  rfl
theorem agreement (args : Startup.arguments) :
  SMod.addL ((units («Σ» := «Σ»)).map (fun u =>
    ModuleTemplate.N u.prog env (selectedPre args u) (selectedPost args u))) =
    ProgramTemplate.N prog (pre args) (post args) := by
  apply SMod.t_eq
  · have SORT : merge_sort Iris.Std.String.le [] = [] :=
      List.Perm.eq_nil (merge_sort_Permutation Iris.Std.String.le [])
    simp [units, SMod.addL, SMod.add, SMod.empty, SMod.scopes,
      ModuleTemplate.N, ProgramTemplate.N, SORT, ClightPlus.Modules.ModularCaller.Contracts.interface, ClightPlus.Modules.ModularConsumer.Contracts.interface, ClightPlus.Modules.ModularCallee.Contracts.interface]
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro fn
    have L0 : fname.funid "consume_shared" ∈ FinMapDom.dom (ModuleTemplate.raw («Σ» := «Σ») ClightPlus.Modules.ModularConsumer.AST.prog env .N).fnsems := (local_0 («Σ» := «Σ»)).property
    have P0 : fname.funid "consume_shared" ∈ FinMapDom.dom (ProgramTemplate.raw («Σ» := «Σ») prog .N).fnsems := (function_0 («Σ» := «Σ»)).property
    by_cases H0 : fname.funid "consume_shared" = fn
    · subst fn
      simp_all [selectedPre, selectedPost, SMod.addL, SMod.add, SMod.empty, SMod.fnsems,
      ModuleTemplate.N, ProgramTemplate.N, Std.ExtTreeMap.getElem?_map,
      ModuleTemplate.attach, ProgramTemplate.attach, lookup_union_with_uwnd_raw,
      PartialMap.get?, PartialMap.insert, Std.ExtTreeMap.getElem?_insert,
      Std.ExtTreeMap.getElem?_alter, ModuleTemplate.contract, ProgramTemplate.contract,
      pre, post, ModuleTemplate.contract_mask, ProgramTemplate.contract_mask, units, ClightPlus.Modules.ModularCaller.Contracts.interface, ClightPlus.Modules.ModularConsumer.Contracts.interface, ClightPlus.Modules.ModularCallee.Contracts.interface, raw_functions, raw_m0, raw_m1, raw_m2, local_0, function_0, local_1, function_1, local_2, function_2]
    have L1 : fname.funid "main" ∈ FinMapDom.dom (ModuleTemplate.raw («Σ» := «Σ») ClightPlus.Modules.ModularCaller.AST.prog env .N).fnsems := (local_1 («Σ» := «Σ»)).property
    have P1 : fname.funid "main" ∈ FinMapDom.dom (ProgramTemplate.raw («Σ» := «Σ») prog .N).fnsems := (function_1 («Σ» := «Σ»)).property
    by_cases H1 : fname.funid "main" = fn
    · subst fn
      simp_all [selectedPre, selectedPost, SMod.addL, SMod.add, SMod.empty, SMod.fnsems,
      ModuleTemplate.N, ProgramTemplate.N, Std.ExtTreeMap.getElem?_map,
      ModuleTemplate.attach, ProgramTemplate.attach, lookup_union_with_uwnd_raw,
      PartialMap.get?, PartialMap.insert, Std.ExtTreeMap.getElem?_insert,
      Std.ExtTreeMap.getElem?_alter, ModuleTemplate.contract, ProgramTemplate.contract,
      pre, post, ModuleTemplate.contract_mask, ProgramTemplate.contract_mask, units, ClightPlus.Modules.ModularCaller.Contracts.interface, ClightPlus.Modules.ModularConsumer.Contracts.interface, ClightPlus.Modules.ModularCallee.Contracts.interface, raw_functions, raw_m0, raw_m1, raw_m2, local_0, function_0, local_1, function_1, local_2, function_2]
    have L2 : fname.funid "read_shared" ∈ FinMapDom.dom (ModuleTemplate.raw («Σ» := «Σ») ClightPlus.Modules.ModularCallee.AST.prog env .N).fnsems := (local_2 («Σ» := «Σ»)).property
    have P2 : fname.funid "read_shared" ∈ FinMapDom.dom (ProgramTemplate.raw («Σ» := «Σ») prog .N).fnsems := (function_2 («Σ» := «Σ»)).property
    by_cases H2 : fname.funid "read_shared" = fn
    · subst fn
      simp_all [selectedPre, selectedPost, SMod.addL, SMod.add, SMod.empty, SMod.fnsems,
      ModuleTemplate.N, ProgramTemplate.N, Std.ExtTreeMap.getElem?_map,
      ModuleTemplate.attach, ProgramTemplate.attach, lookup_union_with_uwnd_raw,
      PartialMap.get?, PartialMap.insert, Std.ExtTreeMap.getElem?_insert,
      Std.ExtTreeMap.getElem?_alter, ModuleTemplate.contract, ProgramTemplate.contract,
      pre, post, ModuleTemplate.contract_mask, ProgramTemplate.contract_mask, units, ClightPlus.Modules.ModularCaller.Contracts.interface, ClightPlus.Modules.ModularConsumer.Contracts.interface, ClightPlus.Modules.ModularCallee.Contracts.interface, raw_functions, raw_m0, raw_m1, raw_m2, local_0, function_0, local_1, function_1, local_2, function_2]
    simp_all [selectedPre, selectedPost, SMod.addL, SMod.add, SMod.empty, SMod.fnsems,
      ModuleTemplate.N, ProgramTemplate.N, Std.ExtTreeMap.getElem?_map,
      ModuleTemplate.attach, ProgramTemplate.attach, lookup_union_with_uwnd_raw,
      PartialMap.get?, PartialMap.insert, Std.ExtTreeMap.getElem?_insert,
      Std.ExtTreeMap.getElem?_alter, ModuleTemplate.contract, ProgramTemplate.contract,
      pre, post, ModuleTemplate.contract_mask, ProgramTemplate.contract_mask, units, ClightPlus.Modules.ModularCaller.Contracts.interface, ClightPlus.Modules.ModularConsumer.Contracts.interface, ClightPlus.Modules.ModularCallee.Contracts.interface, raw_functions, raw_m0, raw_m1, raw_m2, local_0, function_0, local_1, function_1, local_2, function_2]
  · with_unfolding_all rfl
theorem lookup_0 (args : Startup.arguments) : PartialMap.get? (sp («Σ» := «Σ») args).1 (fname.funid "consume_shared") =
  fsp_some (ProgramTemplate.contract («Σ» := «Σ») prog (pre args) (post args) function_0) := by
  obtain ⟨body, _, LOOK⟩ := ProgramTemplate.N_lookup prog (pre args) (post args) (function_0 («Σ» := «Σ»))
  simp only [sp_eq, WholeTemplate.sp, WholeTemplate.annotated, SMod.sp_from, SMod.sp_core_from,
      lookup_omap_id, cStart_lookup_extTreeMap_map, SMod.fnsems, SMod.add,
      lookup_union_with_uwnd,
      InitTemplate.N, ProgramTemplate.singleton, MemN.Mod, MemN.fnsems,
      ExternalTemplate.N, ExternalTemplate.fnsems, LawfulPartialMap.ofList_cons,
      cStart_lookup_extTreeMap_map]
  have LOOK' : PartialMap.get? (ProgramTemplate.N prog (pre args) (post args)).fnsems (fname.funid "consume_shared") = some (some (ProgramTemplate.contract_mask,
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
theorem lookup_2 (args : Startup.arguments) : PartialMap.get? (sp («Σ» := «Σ») args).1 (fname.funid "read_shared") =
  fsp_some (ProgramTemplate.contract («Σ» := «Σ») prog (pre args) (post args) function_2) := by
  obtain ⟨body, _, LOOK⟩ := ProgramTemplate.N_lookup prog (pre args) (post args) (function_2 («Σ» := «Σ»))
  simp only [sp_eq, WholeTemplate.sp, WholeTemplate.annotated, SMod.sp_from, SMod.sp_core_from,
      lookup_omap_id, cStart_lookup_extTreeMap_map, SMod.fnsems, SMod.add,
      lookup_union_with_uwnd,
      InitTemplate.N, ProgramTemplate.singleton, MemN.Mod, MemN.fnsems,
      ExternalTemplate.N, ExternalTemplate.fnsems, LawfulPartialMap.ofList_cons,
      cStart_lookup_extTreeMap_map]
  have LOOK' : PartialMap.get? (ProgramTemplate.N prog (pre args) (post args)).fnsems (fname.funid "read_shared") = some (some (ProgramTemplate.contract_mask,
      (fsp_some (ProgramTemplate.contract («Σ» := «Σ») prog (pre args) (post args) function_2), body))) := LOOK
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
    Supports (sp («Σ» := «Σ») args) (ClightPlus.Modules.ModularCaller.Contracts.imports env args) := by
  constructor
  · intro fn req LOOK
    simp only [ClightPlus.Modules.ModularCaller.Contracts.imports, lookup_singleton_Some] at LOOK
    obtain ⟨rfl, rfl⟩ := LOOK
    refine ⟨_, lookup_2 («Σ» := «Σ») args, ?_⟩
    simp only [pre, post, ProgramTemplate.contract, ModuleTemplate.contract, local_0, function_0, local_1, function_1, local_2, function_2, ClightPlus.Modules.ModularCaller.Contracts.pre, ClightPlus.Modules.ModularCaller.Contracts.post, ClightPlus.Modules.ModularConsumer.Contracts.pre, ClightPlus.Modules.ModularConsumer.Contracts.post, ClightPlus.Modules.ModularCallee.Contracts.pre, ClightPlus.Modules.ModularCallee.Contracts.post, Subtype.coe_mk]
    exact fspec_imply_refl _
  · intro h; cases h
theorem provider_m0 (args : Startup.arguments) (fn : Function («Σ» := «Σ») ClightPlus.Modules.ModularCaller.AST.prog env) :
    ⊢@{iProp «Σ»} fspec_imply
      (fspec_to_rel (ModuleTemplate.contract ClightPlus.Modules.ModularCaller.AST.prog env
        (ClightPlus.Modules.ModularCaller.Contracts.pre env args) (ClightPlus.Modules.ModularCaller.Contracts.post env args) fn))
      (fspec_to_rel (ModuleTemplate.contract ClightPlus.Modules.ModularCaller.AST.prog env
        (selectedPre args ClightPlus.Modules.ModularCaller.Contracts.interface) (selectedPost args ClightPlus.Modules.ModularCaller.Contracts.interface) fn)) := by
  rcases fn with ⟨fn, IN⟩
  change (PartialMap.get? (ModuleTemplate.raw («Σ» := «Σ») ClightPlus.Modules.ModularCaller.AST.prog env .N).fnsems fn).isSome = true at IN
  rw [raw_m0] at IN
  by_cases H : fname.funid "main" = fn
  · subst fn
    exact fspec_imply_refl _
  · simp only [lookup_insert_ne H, lookup_empty, Option.isSome_none, Bool.false_eq_true] at IN
theorem imports_m1 (args : Startup.arguments) :
    Supports (sp («Σ» := «Σ») args) (ClightPlus.Modules.ModularConsumer.Contracts.imports env args) := by
  constructor
  · intro fn req LOOK
    simp only [ClightPlus.Modules.ModularConsumer.Contracts.imports, lookup_singleton_Some] at LOOK
    obtain ⟨rfl, rfl⟩ := LOOK
    refine ⟨_, lookup_2 («Σ» := «Σ») args, ?_⟩
    simp only [pre, post, ProgramTemplate.contract, ModuleTemplate.contract, local_0, function_0, local_1, function_1, local_2, function_2, ClightPlus.Modules.ModularCaller.Contracts.pre, ClightPlus.Modules.ModularCaller.Contracts.post, ClightPlus.Modules.ModularConsumer.Contracts.pre, ClightPlus.Modules.ModularConsumer.Contracts.post, ClightPlus.Modules.ModularCallee.Contracts.pre, ClightPlus.Modules.ModularCallee.Contracts.post, Subtype.coe_mk]
    change ⊢@{iProp «Σ»} fspec_imply (fspec_to_rel (ModularExample.contract env))
      (fspec_to_rel (ClightPlus.Modules.ModularConsumer.Contracts.required env))
    unfold ModularExample.contract ClightPlus.Modules.ModularConsumer.Contracts.required
    apply simple_consequence
    · intro x a; exact .rfl
    · intro x ret
      iintro POST
      iunfold ModularExample.post in POST
      icases POST with ⟨%n, %EQ⟩
      iexists (Vint n)
      isplitl []
      · ipure_intro; exact EQ
      · ipure_intro; simp [ClightPlus.Modules.ModularConsumer.Contracts.acceptable]
  · intro h; cases h
theorem provider_m1 (args : Startup.arguments) (fn : Function («Σ» := «Σ») ClightPlus.Modules.ModularConsumer.AST.prog env) :
    ⊢@{iProp «Σ»} fspec_imply
      (fspec_to_rel (ModuleTemplate.contract ClightPlus.Modules.ModularConsumer.AST.prog env
        (ClightPlus.Modules.ModularConsumer.Contracts.pre env args) (ClightPlus.Modules.ModularConsumer.Contracts.post env args) fn))
      (fspec_to_rel (ModuleTemplate.contract ClightPlus.Modules.ModularConsumer.AST.prog env
        (selectedPre args ClightPlus.Modules.ModularConsumer.Contracts.interface) (selectedPost args ClightPlus.Modules.ModularConsumer.Contracts.interface) fn)) := by
  rcases fn with ⟨fn, IN⟩
  change (PartialMap.get? (ModuleTemplate.raw («Σ» := «Σ») ClightPlus.Modules.ModularConsumer.AST.prog env .N).fnsems fn).isSome = true at IN
  rw [raw_m1] at IN
  by_cases H : fname.funid "consume_shared" = fn
  · subst fn
    change ⊢@{iProp «Σ»} fspec_imply (fspec_to_rel (ModularExample.contract env))
      (fspec_to_rel (fspec_simple (fun x : Any.t.{0} => (ModularExample.pre env x, value_post x))))
    unfold ModularExample.contract
    apply simple_consequence
    · intro x a; exact .rfl
    · intro x ret
      iintro POST
      iunfold ModularExample.post in POST
      icases POST with ⟨%n, %EQ⟩
      iunfold value_post
      iexists (Vint n)
      ipure_intro; exact EQ
  · simp only [lookup_insert_ne H, lookup_empty, Option.isSome_none, Bool.false_eq_true] at IN
theorem imports_m2 (args : Startup.arguments) :
    Supports (sp («Σ» := «Σ») args) (ClightPlus.Modules.ModularCallee.Contracts.imports env args) := by
  apply Supports.of_subset
  constructor
  · intro fn req LOOK
    change PartialMap.get? (∅ : GMap fname (fspec_rel «Σ»)) fn = some req at LOOK
    simp only [lookup_empty] at LOOK
    cases LOOK
  · intro h; cases h
theorem provider_m2 (args : Startup.arguments) (fn : Function («Σ» := «Σ») ClightPlus.Modules.ModularCallee.AST.prog env) :
    ⊢@{iProp «Σ»} fspec_imply
      (fspec_to_rel (ModuleTemplate.contract ClightPlus.Modules.ModularCallee.AST.prog env
        (ClightPlus.Modules.ModularCallee.Contracts.pre env args) (ClightPlus.Modules.ModularCallee.Contracts.post env args) fn))
      (fspec_to_rel (ModuleTemplate.contract ClightPlus.Modules.ModularCallee.AST.prog env
        (selectedPre args ClightPlus.Modules.ModularCallee.Contracts.interface) (selectedPost args ClightPlus.Modules.ModularCallee.Contracts.interface) fn)) := by
  rcases fn with ⟨fn, IN⟩
  change (PartialMap.get? (ModuleTemplate.raw («Σ» := «Σ») ClightPlus.Modules.ModularCallee.AST.prog env .N).fnsems fn).isSome = true at IN
  rw [raw_m2] at IN
  by_cases H : fname.funid "read_shared" = fn
  · subst fn
    exact fspec_imply_refl _
  · simp only [lookup_insert_ne H, lookup_empty, Option.isSome_none, Bool.false_eq_true] at IN
end
end ClightPlus.Assemblies.ModularAdapted
