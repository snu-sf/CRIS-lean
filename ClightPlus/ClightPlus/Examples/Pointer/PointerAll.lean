module
public import ClightPlus.Examples.Pointer.PointerMainProof
public import ClightPlus.ProgramProof.ClightPlusCertification
public import ClightPlus.CompilerProof.ClightPlusgenLink
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Pointer
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
open AST
set_option maxHeartbeats 4000000
set_option smartUnfolding false
set_option maxRecDepth 10000
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

theorem function_domain (fn : fname) :
    fn ∈ FinMapDom.dom (ProgramTemplate.raw («Σ» := «Σ») prog .N).fnsems ↔
      fn = fname.funid "bump" ∨ fn = fname.funid "main" := by
  change (PartialMap.get? _ fn).isSome = true ↔ _
  rw [raw_functions]
  by_cases B : fname.funid "bump" = fn
  · subst fn
    simp [lookup_insert]
  · rw [lookup_insert_ne B]
    by_cases M : fname.funid "main" = fn
    · subst fn
      simp [lookup_insert]
    · simp [lookup_insert_ne M, lookup_empty, Ne.symm B, Ne.symm M]

theorem function_proofs (sp : specmap.{0} «Σ»)
    (PROGRAM : SMod.sp_from (ProgramTemplate.N prog pre post) ⊆ sp)
    (MEMORY : MemN.sp (get_genv prog) ⊆ sp) :
    ProgramTemplate.FunctionProofs (Γ := Γ) (β := β) (τ := τ) prog pre post sp := by
  intro arg
  rcases arg with ⟨fn, IN⟩
  rcases (function_domain fn).mp IN with rfl | rfl
  · exact bump_simulation sp MEMORY
  · exact main_simulation sp PROGRAM MEMORY

namespace All

def annotated : SMod.t.{0} «Σ» := WholeTemplate.annotated prog pre post main_function
def sp : specmap.{0} «Σ» := SMod.sp_from (annotated («Σ» := «Σ»))

theorem main_lookup : PartialMap.get? (sp («Σ» := «Σ»)).1 (fname.funid "main") =
    fsp_some (ProgramTemplate.contract prog pre post (main_function («Σ» := «Σ»))) := by
  obtain ⟨body, _, LOOK⟩ := ProgramTemplate.N_lookup prog pre post (main_function («Σ» := «Σ»))
  simp only [sp, annotated, WholeTemplate.annotated, SMod.sp_from, SMod.sp_core_from,
    lookup_omap_id, cStart_lookup_extTreeMap_map, SMod.fnsems, SMod.add, lookup_union_with_uwnd]
  have LOOK' : PartialMap.get? (ProgramTemplate.N prog pre post).fnsems (fname.funid "main") =
      some (some (ProgramTemplate.contract_mask,
        (fsp_some (ProgramTemplate.contract («Σ» := «Σ») prog pre post main_function), body))) := LOOK
  simp only [LOOK']
  simp only [InitTemplate.N, ProgramTemplate.singleton, MemN.Mod, MemN.fnsems,
    ExternalTemplate.N, ExternalTemplate.fnsems, LawfulPartialMap.ofList_cons]
  repeat first
    | rw [lookup_singleton_ne (by decide)]
    | rw [lookup_insert]
    | rw [lookup_insert_ne (by decide)]
  rfl

theorem bump_lookup : PartialMap.get? (sp («Σ» := «Σ»)).1 (fname.funid "bump") =
    fsp_some (ProgramTemplate.contract prog pre post (bump («Σ» := «Σ»))) := by
  obtain ⟨body, _, LOOK⟩ := ProgramTemplate.N_lookup prog pre post (bump («Σ» := «Σ»))
  simp only [sp, annotated, WholeTemplate.annotated, SMod.sp_from, SMod.sp_core_from,
    lookup_omap_id, cStart_lookup_extTreeMap_map, SMod.fnsems, SMod.add, lookup_union_with_uwnd]
  have LOOK' : PartialMap.get? (ProgramTemplate.N prog pre post).fnsems (fname.funid "bump") =
      some (some (ProgramTemplate.contract_mask,
        (fsp_some (ProgramTemplate.contract («Σ» := «Σ») prog pre post bump), body))) := LOOK
  simp only [LOOK']
  simp only [InitTemplate.N, ProgramTemplate.singleton, MemN.Mod, MemN.fnsems,
    ExternalTemplate.N, ExternalTemplate.fnsems, LawfulPartialMap.ofList_cons]
  repeat first
    | rw [lookup_singleton_ne (by decide)]
    | rw [lookup_insert]
    | rw [lookup_insert_ne (by decide)]
  rfl

theorem entry_lookup : PartialMap.get? (sp («Σ» := «Σ»)).1 fname.entry =
    fsp_some (InitTemplate.spec prog pre post (main_function («Σ» := «Σ»))) := by
  simp only [sp, annotated, WholeTemplate.annotated, SMod.sp_from, SMod.sp_core_from,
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

theorem program_contract_lookup (fn : ProgramTemplate.Function («Σ» := «Σ») prog) :
    PartialMap.get? (SMod.sp_from (ProgramTemplate.N («Σ» := «Σ») prog pre post)).1 fn.val =
      fsp_some (ProgramTemplate.contract prog pre post fn) := by
  obtain ⟨body, _, LOOK⟩ := ProgramTemplate.N_lookup prog pre post fn
  simp only [SMod.sp_from, SMod.sp_core_from, lookup_omap_id,
    cStart_lookup_extTreeMap_map, SMod.fnsems, LOOK, Option.bind_some,
    Option.map_some, id_eq, fsp_some]

theorem program_specs : SMod.sp_from (ProgramTemplate.N prog pre post) ⊆ sp («Σ» := «Σ») := by
  constructor
  · intro fn fsp FIND
    by_cases B : fname.funid "bump" = fn
    · subst fn
      have EQ := program_contract_lookup (bump («Σ» := «Σ»))
      change PartialMap.get? (SMod.sp_from (ProgramTemplate.N prog pre post)).1
        (fname.funid "bump") = _ at EQ
      rw [EQ] at FIND
      cases FIND
      exact bump_lookup
    · by_cases M : fname.funid "main" = fn
      · subst fn
        have EQ := program_contract_lookup (main_function («Σ» := «Σ»))
        change PartialMap.get? (SMod.sp_from (ProgramTemplate.N prog pre post)).1
          (fname.funid "main") = _ at EQ
        rw [EQ] at FIND
        cases FIND
        exact main_lookup
      · simp only [SMod.sp_from, SMod.sp_core_from, lookup_omap_id,
          cStart_lookup_extTreeMap_map, SMod.fnsems, ProgramTemplate.N,
          cStart_lookup_extTreeMap_map, raw_functions, lookup_insert_ne B,
          lookup_insert_ne M, lookup_empty, Option.map_none, Option.bind_none] at FIND
        cases FIND
  · intro _; rfl

theorem memory_specs : MemN.sp (get_genv prog) ⊆ sp («Σ» := «Σ») := by
  constructor
  · intro fn fsp FIND
    simp only [MemN.sp, MemA.sp, LawfulPartialMap.ofList_cons, lookup_insert_Some] at FIND
    repeat' (rcases FIND with ⟨rfl, rfl⟩ | ⟨_, FIND⟩)
    all_goals try { change PartialMap.get? (∅ : GMap fname (fspec_rel «Σ»)) fn = some fsp at FIND
                    simp only [lookup_empty] at FIND; cases FIND }
    all_goals
      simp only [sp, annotated, WholeTemplate.annotated, SMod.sp_from, SMod.sp_core_from,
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

omit [clightmemGS «Σ»] in
include τ crisG0 in
theorem target_wf : Mod.wf (WholeTemplate.raw (Γ := Γ) (β := β) (τ := τ) prog .U) := by
  change Mod.wf
    (InitI.t (Γ := Γ) (β := β) (τ := τ) prog (get_genv prog) ★
      SMod.to_mod (Γ := Γ) (β := β) ∅ (compile prog (get_genv prog) (get_ce prog) (get_public prog)) ★
      MemI.t (Γ := Γ) (β := β) (τ := τ) (get_genv prog) ★
      ExtI.Default (Γ := Γ) (β := β) (τ := τ))
  have DOMAIN (fn : fname) :
      fn ∈ FinMapDom.dom (SMod.to_mod (Γ := Γ) (β := β) (∅ : specmap «Σ»)
        (compile prog (get_genv prog) (get_ce prog) (get_public prog))).fnsems ↔
      fn = fname.funid "bump" ∨ fn = fname.funid "main" := by
    rw [cStart_dom_to_mod]
    change fn ∈ FinMapDom.dom (ProgramTemplate.raw («Σ» := «Σ») prog .U).fnsems ↔ _
    change (PartialMap.get? _ fn).isSome = true ↔ _
    set_option smartUnfolding true in
    have RAW : (ProgramTemplate.raw («Σ» := «Σ») prog .U).fnsems =
        PartialMap.insert
          (PartialMap.insert ∅ (fname.funid "main")
            (some (msk_real (msk_scp [] msk_true), (none, compiled .U f_main))))
          (fname.funid "bump")
            (some (msk_real (msk_scp [] msk_true), (none, compiled .U f_bump))) := by
      simp only [ProgramTemplate.raw, compile_mode]
      rw [pointer_defs]
      simp only [global_definitions, get_fnsems_mode]
      simp only [compiled, ProgramTemplate.genv, _main, _bump,
        Clightdefs.string_of_ident_of_string]
    rw [RAW]
    by_cases B : fname.funid "bump" = fn
    · subst fn; simp [lookup_insert]
    · rw [lookup_insert_ne B]
      by_cases M : fname.funid "main" = fn
      · subst fn; simp [lookup_insert]
      · simp [lookup_insert_ne M, lookup_empty, Ne.symm B, Ne.symm M]
  wf_decompose
  · apply Iris.Std.map_disjoint_dom_2
    intro fn LEFT RIGHT
    set_unfold in LEFT
    set_unfold in RIGHT
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at LEFT RIGHT
    repeat' (rcases LEFT with LEFT | LEFT)
    all_goals try subst fn
    all_goals exact (by decide : ¬ _) RIGHT
  ·
    change List.Nodup _
    dsimp only [Mod.scopes, Mod.add, InitI.t, InitI.t_mode, MemI.t, MemI.t_mode,
      ExtI.Default, ExtI.Default_mode, ExtI.t, ExtI.t_mode, SMod.to_mod,
      SMod.scopes, InitI.Mod, InitI.Mod_mode, MemI.Mod, MemI.Mod_mode,
      ExtI.Mod, ExtI.Mod_mode, compile, compile_mode]
    unfold MemI.scopes
    have SORT (xs : List String) : (merge_sort Iris.Std.String.le xs).Nodup ↔ xs.Nodup :=
      (merge_sort_Permutation Iris.Std.String.le xs).nodup_iff
    simpa only [List.nil_append, List.append_nil, SORT] using
      (by decide : (["Mem"] : List String).Nodup)
  · apply Iris.Std.map_disjoint_dom_2
    intro fn LEFT RIGHT
    have LEFT' := (DOMAIN fn).mp LEFT
    have RIGHT' := (LinkLibE.clight_elem_dom_fnsems_add _ _ fn).mp RIGHT
    set_unfold in RIGHT'
    rcases LEFT' with rfl | rfl
    all_goals exact (by decide : ¬ _) RIGHT'
  ·
    change List.Nodup _
    dsimp only [Mod.scopes, Mod.add, InitI.t, InitI.t_mode, MemI.t, MemI.t_mode,
      ExtI.Default, ExtI.Default_mode, ExtI.t, ExtI.t_mode, SMod.to_mod,
      SMod.scopes, InitI.Mod, InitI.Mod_mode, MemI.Mod, MemI.Mod_mode,
      ExtI.Mod, ExtI.Mod_mode, compile, compile_mode]
    unfold MemI.scopes
    have SORT (xs : List String) : (merge_sort Iris.Std.String.le xs).Nodup ↔ xs.Nodup :=
      (merge_sort_Permutation Iris.Std.String.le xs).nodup_iff
    simpa only [List.nil_append, List.append_nil, SORT] using
      (by decide : (["Mem"] : List String).Nodup)
  · apply Iris.Std.map_disjoint_dom_2
    intro fn LEFT RIGHT
    set_unfold in LEFT
    subst fn
    have RIGHT' := (LinkLibE.clight_elem_dom_fnsems_add _ _ fname.entry).mp RIGHT
    rcases RIGHT' with PROG | REST
    · have IMP := (DOMAIN fname.entry).mp PROG
      cases IMP <;> contradiction
    · have REST' := (LinkLibE.clight_elem_dom_fnsems_add _ _ fname.entry).mp REST
      set_unfold in REST'
      exact (by decide : ¬ _) REST'
  ·
    change List.Nodup _
    dsimp only [Mod.scopes, Mod.add, InitI.t, InitI.t_mode, MemI.t, MemI.t_mode,
      ExtI.Default, ExtI.Default_mode, ExtI.t, ExtI.t_mode, SMod.to_mod,
      SMod.scopes, InitI.Mod, InitI.Mod_mode, MemI.Mod, MemI.Mod_mode,
      ExtI.Mod, ExtI.Mod_mode, compile, compile_mode]
    unfold MemI.scopes
    have SORT (xs : List String) : (merge_sort Iris.Std.String.le xs).Nodup ↔ xs.Nodup :=
      (merge_sort_Permutation Iris.Std.String.le xs).nodup_iff
    simpa only [List.nil_append, List.append_nil, SORT] using
      (by decide : (["Mem"] : List String).Nodup)

theorem entry_resources : uninit ((1 : Iris.Std.Qp) / 2) ⊢@{iProp «Σ»}
    InitTemplate.entry_pre prog pre post main_function (()↑ : Any.t.{0}) := by
  iintro U
  iunfold InitTemplate.entry_pre
  isplitl [U]
  · iexact U
  · isplitl []
    · iintro _
      imodintro
      iunfold pre
      simp only [main_function, if_neg (by decide : fname.funid "main" ≠ fname.funid "bump")]
      ipure_intro; trivial
    · iintro %ret POST
      imodintro
      iunfold post in POST
      ieval (change (iprop(∃ n : Int.int, ⌜ret = ((Vint n)↑ : Any.t.{0})⌝) : iProp «Σ») ⊢ _) in POST
      icases POST with ⟨%n, %EQ⟩
      ipure_intro
      exact ⟨n, EQ⟩

include τ crisG0 in
theorem whole_refinement :
    iprop(MemA.InitCond (get_genv prog) ∗ uninit ((1 : Iris.Std.Qp) / 2) ∗
      Cancel.init_res (Γ := Γ) (β := β) (τ := τ)) ⊢
    refines (Γ := Γ) (β := β)
      (WholeTemplate.raw (Γ := Γ) (β := β) (τ := τ) prog .U)
      (WholeTemplate.raw (Γ := Γ) (β := β) (τ := τ) prog .N) := by
  have MAIN : (main_function («Σ» := «Σ»)).val =
      fname.funid (Clightdefs.string_of_ident prog.prog_main) := by
    rw [pointer_main]
    simp only [main_function, _main, Clightdefs.string_of_ident_of_string]
  have ID : (CEnv.load_genvenv (get_genv prog)).id2blk
      (Clightdefs.string_of_ident prog.prog_main) = some 57 := by
    simpa only [pointer_main, _main, Clightdefs.string_of_ident_of_string] using main_id
  have DEF : (get_genv prog)[57]? = some (Clightdefs.string_of_ident prog.prog_main,
      ((Gfun (F := Clight.fundef) (V := Ctypes.type) (Ctypes.fundef.Internal f_main))↑ : Any.t.{0})) := by
    simpa only [pointer_main, _main, Clightdefs.string_of_ident_of_string] using main_def
  have TYP : Clight.type_of_function f_main =
      Ctypes.Tfunction Ctypes.Tnil Ctypes.type_int32s cc_default := by
    simp [Clight.type_of_function, Ctypes.type_of_params, f_main, Clightdefs.tint, Ctypes.type_int32s]
  iintro ⟨MEM, U, CANCEL⟩
  ihave PRE := entry_resources («Σ» := «Σ») $$ U
  iapply WholeTemplate.refinement prog pre post main_function MAIN 57 f_main ID DEF TYP
    genv_wf memory_specs main_lookup entry_lookup
    (function_proofs (Γ := Γ) (β := β) (τ := τ) sp program_specs memory_specs) (()↑ : Any.t.{0})
  iframe

end All
end

theorem lmod_refinement : Certification.claim prog := by
  apply Certification.close prog genv_types genv_init
  · intro β τ Hinv Hcris
    exact All.target_wf (Γ := Certification.behavioralΓ)
      («Σ» := Certification.behavioralSigma) (β := β) (τ := τ)
  · intro β τ Hinv Hcris Hmem
    exact All.whole_refinement (Γ := Certification.behavioralΓ)
      («Σ» := Certification.behavioralSigma) (β := β) (τ := τ)
end ClightPlus.Pointer
