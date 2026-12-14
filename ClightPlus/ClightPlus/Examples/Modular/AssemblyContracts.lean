module
public import ClightPlus.Examples.Modular.AssemblyResources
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

theorem main_lookup : PartialMap.get? (sp («Σ» := «Σ»)).1 (fname.funid "main") =
    fsp_some (ProgramTemplate.contract prog pre post (mainFunction («Σ» := «Σ»))) := by
  obtain ⟨body, _, LOOK⟩ := ProgramTemplate.N_lookup prog pre post (mainFunction («Σ» := «Σ»))
  simp only [sp, WholeTemplate.sp, WholeTemplate.annotated, SMod.sp_from, SMod.sp_core_from,
    lookup_omap_id, cStart_lookup_extTreeMap_map, SMod.fnsems, SMod.add, lookup_union_with_uwnd]
  have LOOK' : PartialMap.get? (ProgramTemplate.N prog pre post).fnsems (fname.funid "main") =
      some (some (ProgramTemplate.contract_mask,
        (fsp_some (ProgramTemplate.contract («Σ» := «Σ») prog pre post mainFunction), body))) := LOOK
  simp only [LOOK']
  simp only [InitTemplate.N, ProgramTemplate.singleton, MemN.Mod, MemN.fnsems,
    ExternalTemplate.N, ExternalTemplate.fnsems, LawfulPartialMap.ofList_cons]
  repeat first
    | rw [lookup_singleton_ne (by decide)]
    | rw [lookup_insert]
    | rw [lookup_insert_ne (by decide)]
  rfl

theorem reader_lookup : PartialMap.get? (sp («Σ» := «Σ»)).1 (fname.funid "read_shared") =
    fsp_some (ProgramTemplate.contract prog pre post (readerFunction («Σ» := «Σ»))) := by
  obtain ⟨body, _, LOOK⟩ := ProgramTemplate.N_lookup prog pre post (readerFunction («Σ» := «Σ»))
  simp only [sp, WholeTemplate.sp, WholeTemplate.annotated, SMod.sp_from, SMod.sp_core_from,
    lookup_omap_id, cStart_lookup_extTreeMap_map, SMod.fnsems, SMod.add, lookup_union_with_uwnd]
  have LOOK' : PartialMap.get? (ProgramTemplate.N prog pre post).fnsems (fname.funid "read_shared") =
      some (some (ProgramTemplate.contract_mask,
        (fsp_some (ProgramTemplate.contract («Σ» := «Σ») prog pre post readerFunction), body))) := LOOK
  simp only [LOOK']
  simp only [InitTemplate.N, ProgramTemplate.singleton, MemN.Mod, MemN.fnsems,
    ExternalTemplate.N, ExternalTemplate.fnsems, LawfulPartialMap.ofList_cons]
  repeat first
    | rw [lookup_singleton_ne (by decide)]
    | rw [lookup_insert]
    | rw [lookup_insert_ne (by decide)]
  rfl

theorem entry_lookup : PartialMap.get? (sp («Σ» := «Σ»)).1 fname.entry =
    fsp_some (InitTemplate.spec prog pre post (mainFunction («Σ» := «Σ»))) := by
  simp only [sp, WholeTemplate.sp, WholeTemplate.annotated, SMod.sp_from, SMod.sp_core_from,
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

theorem memory_specs : MemN.sp (get_genv prog) ⊆ sp («Σ» := «Σ») := by
  constructor
  · intro fn fsp FIND
    simp only [MemN.sp, MemA.sp, LawfulPartialMap.ofList_cons, lookup_insert_Some] at FIND
    repeat' (rcases FIND with ⟨rfl, rfl⟩ | ⟨_, FIND⟩)
    all_goals try { change PartialMap.get? (∅ : GMap fname (fspec_rel «Σ»)) fn = some fsp at FIND
                    simp only [lookup_empty] at FIND; cases FIND }
    all_goals
      simp only [sp, WholeTemplate.sp, WholeTemplate.annotated, SMod.sp_from, SMod.sp_core_from,
        lookup_omap_id, cStart_lookup_extTreeMap_map, SMod.fnsems, SMod.add,
        lookup_union_with_uwnd, ProgramTemplate.N, raw_functions,
        InitTemplate.N, ProgramTemplate.singleton, MemN.Mod, MemN.fnsems,
        ExternalTemplate.N, ExternalTemplate.fnsems, LawfulPartialMap.ofList_cons,
        cStart_lookup_extTreeMap_map]
      repeat first
        | rw [lookup_singleton_ne (by decide)]
        | rw [lookup_insert]
        | rw [lookup_insert_ne (by decide)]
      rfl
  · intro _; rfl


theorem caller_specs : SMod.sp_from
    (ModuleTemplate.N caller env (fun _ => ModularExample.pre env)
      (fun _ => ModularExample.post env)) ⊆ sp («Σ» := «Σ») := by
  constructor
  · intro fn fsp FIND
    by_cases E : fname.funid "main" = fn
    · subst fn
      obtain ⟨body, _, LOOK⟩ := ModuleTemplate.N_lookup caller env
        (fun _ => ModularExample.pre env) (fun _ => ModularExample.post env)
        (Caller.mainFunction («Σ» := «Σ») env)
      have EQ : PartialMap.get? (SMod.sp_from
          (ModuleTemplate.N caller env (fun _ => ModularExample.pre env)
            (fun _ => ModularExample.post env))).1 (fname.funid "main") =
          fsp_some (fspec_to_rel (ModularExample.contract («Σ» := «Σ») env)) := by
        simp only [SMod.sp_from, SMod.sp_core_from, lookup_omap_id,
          cStart_lookup_extTreeMap_map, SMod.fnsems,
          show (Caller.mainFunction («Σ» := «Σ») env).val = fname.funid "main" from rfl] at LOOK ⊢
        rw [LOOK]
        rfl
      rw [EQ] at FIND
      cases FIND
      exact main_lookup
    · simp only [SMod.sp_from, SMod.sp_core_from, lookup_omap_id,
        cStart_lookup_extTreeMap_map, SMod.fnsems, ModuleTemplate.N,
        cStart_lookup_extTreeMap_map, Caller.raw_functions, lookup_insert_ne E,
        lookup_empty, Option.map_none, Option.bind_none] at FIND
      cases FIND
  · intro _; rfl

theorem callee_specs : SMod.sp_from
    (ModuleTemplate.N callee env (fun _ => ModularExample.pre env)
      (fun _ => ModularExample.post env)) ⊆ sp («Σ» := «Σ») := by
  constructor
  · intro fn fsp FIND
    by_cases E : fname.funid "read_shared" = fn
    · subst fn
      obtain ⟨body, _, LOOK⟩ := ModuleTemplate.N_lookup callee env
        (fun _ => ModularExample.pre env) (fun _ => ModularExample.post env)
        (Callee.readerFunction («Σ» := «Σ») env)
      have EQ : PartialMap.get? (SMod.sp_from
          (ModuleTemplate.N callee env (fun _ => ModularExample.pre env)
            (fun _ => ModularExample.post env))).1 (fname.funid "read_shared") =
          fsp_some (fspec_to_rel (ModularExample.contract («Σ» := «Σ») env)) := by
        simp only [SMod.sp_from, SMod.sp_core_from, lookup_omap_id,
          cStart_lookup_extTreeMap_map, SMod.fnsems,
          show (Callee.readerFunction («Σ» := «Σ») env).val = fname.funid "read_shared" from rfl] at LOOK ⊢
        rw [LOOK]
        rfl
      rw [EQ] at FIND
      cases FIND
      exact reader_lookup
    · simp only [SMod.sp_from, SMod.sp_core_from, lookup_omap_id,
        cStart_lookup_extTreeMap_map, SMod.fnsems, ModuleTemplate.N,
        cStart_lookup_extTreeMap_map, Callee.raw_functions, lookup_insert_ne E,
        lookup_empty, Option.map_none, Option.bind_none] at FIND
      cases FIND
  · intro _; rfl
end
end ClightPlus.ModularExample.Assembly
