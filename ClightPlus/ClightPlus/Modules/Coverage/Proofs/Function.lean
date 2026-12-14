module
public import ClightPlus.Modules.Coverage.Layout
public import ClightPlus.ProgramProof.ClightPlusWholeTemplate
public import ClightPlus.ProofMode.ClightPlusMemTactics
public import ClightPlus.ProofMode.CProofMode
import all Init.Data.String.Defs
public import ClightPlus.ProofMode.ClightPlusGlobalTactics
public import ClightPlus.ProofMode.ClightPlusExecution
public import ClightPlus.Verification.ClightPlusVariadicExtraExecution
@[expose] public section
namespace ClightPlus.Modules.Coverage.Proofs.Function
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
open AST Ctypes Clight ModuleTemplate Contracts
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]
variable (env : Environment)

def compiled (mode : FailureMode.t) (f : Clight.function) : fbody.{0} «Σ» :=
  FailureMode.cfun mode (fntyp (List val) val)
    (Variadic.interp_function env.genv env.ce env.publics f mode)

omit [clightmemGS «Σ»] in
theorem raw_functions (mode : FailureMode.t) :
    (ModuleTemplate.raw («Σ» := «Σ») prog env mode).fnsems =
      PartialMap.insert ∅ (fname.funid "main")
        (some (msk_real (msk_scp [] msk_true), (none, compiled env mode f_main))) := by
  simp only [ModuleTemplate.raw, compile_mode, program_defs, global_definitions, get_fnsems_mode]
  simp only [compiled, _main, Clightdefs.string_of_ident_of_string]

def main_function : ModuleTemplate.Function («Σ» := «Σ») prog env :=
  ⟨fname.funid "main", by
    change (PartialMap.get? _ _).isSome = true
    rw [raw_functions, lookup_insert]; rfl⟩

variable (WF : GEnv.wf env.genv)
variable (sp : specmap.{0} «Σ») (MEMORY : MemN.sp env.genv ⊆ sp)
local notation "source" => ModuleTemplate.source (Γ := Γ) (β := β) (τ := τ) prog env (pre env []) (post env []) sp
local notation "target" => ModuleTemplate.target (Γ := Γ) (β := β) (τ := τ) prog env
include WF MEMORY in
theorem main_simulation :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open source target
      ModuleTemplate.Ist (fname.funid "main") := by
  have LOAD : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»)) := by
    apply MEMORY.1
    simp [MemN.sp, MemA.sp, LawfulPartialMap.ofList_cons, fnsig, fn_name,
      MemName.init_mem, MemName.salloc, MemName.sfree, MemName.load, lookup_insert_ne, lookup_insert]
  have MALLOC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.malloc)) =
      fsp_some (MemA.malloc_spec («Σ» := «Σ»)) := by
    apply MEMORY.1
    simp [MemN.sp, MemA.sp, LawfulPartialMap.ofList_cons, fnsig, fn_name,
      MemName.init_mem, MemName.salloc, MemName.sfree, MemName.load, MemName.store,
      MemName.sub_ptr, MemName.cmp_ptr, MemName.non_null, MemName.get_valid_ptr, MemName.malloc,
      lookup_insert_ne, lookup_insert]
  have FREE : PartialMap.get? sp.1 (fname.funid (fn_name MemName.free)) =
      fsp_some (MemA.free_spec («Σ» := «Σ»)) := by
    apply MEMORY.1
    simp [MemN.sp, MemA.sp, LawfulPartialMap.ofList_cons, fnsig, fn_name,
      MemName.init_mem, MemName.salloc, MemName.sfree, MemName.load, MemName.store,
      MemName.sub_ptr, MemName.cmp_ptr, MemName.non_null, MemName.get_valid_ptr, MemName.malloc, MemName.free,
      lookup_insert_ne, lookup_insert]
  refine cStart_sim_fun_intro
    (fs := SB.sandbox_body (ProgramTemplate.contract_mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (β := β) sp
        (fsp_some (ModuleTemplate.contract («Σ» := «Σ») prog env (pre env []) (post env []) (main_function env)), compiled env .N f_main)))
    (ft := SB.sandbox_body (msk_real (msk_scp [] msk_true),
      SModTr.trans_fnsem (Γ := Γ) (β := β) ∅ (none, compiled env .U f_main))) ?_ ?_ ?_
  · intro _ _
    rw [sandbox_fnsemmap_lookup, ModuleTemplate.source_lookup, raw_functions, lookup_insert]
    have IN : fname.funid "main" ∈ FinMapDom.dom
      (ModuleTemplate.raw («Σ» := «Σ») prog env .N).fnsems := (main_function env).property
    simp only [ModuleTemplate.attach, dif_pos IN, Option.map_some]
    rfl
  · intro _ _
    simp only [sandbox_fnsemmap_lookup, ModuleTemplate.target, ModuleTemplate.U,
      SMod.to_mod, Mod.fnsems, SMod.fnsems, cStart_lookup_extTreeMap_map]
    rw [raw_functions, lookup_insert]
    rfl
  · intro STATE _ _
    _cStart_fun_body
    irename: (ModuleTemplate.Ist _) => IST
    cNormS
    iapply wsim_take_src_fspec
    iintro %marg
    cNormS
    iapply wsim_take_src
    iintro %varg
    cNormS
    iapply wsim_assume_src
    iintro ASM
    iunfold ModuleTemplate.contract, fspec_simple, fspec_mk in ASM
    icases ASM with ⟨%EQ, PRE⟩
    subst varg
    iunfold pre in PRE
    icases PRE with ⟨%ARG, %RUNTIME, GLOBAL⟩
    subst_vars
    obtain ⟨⟨malloc_idx, malloc_def⟩, ⟨free_idx, free_def⟩⟩ := RUNTIME
    have malloc_id : (CEnv.load_genvenv env.genv).id2blk "malloc" = some malloc_idx := by
      apply (CEnv.load_genvenv_wf env.genv WF "malloc" malloc_idx).mpr
      simp only [CEnv.load_genvenv, malloc_def, Option.map_some]
    have free_id : (CEnv.load_genvenv env.genv).id2blk "free" = some free_idx := by
      apply (CEnv.load_genvenv_wf env.genv WF "free" free_idx).mpr
      simp only [CEnv.load_genvenv, free_def, Option.map_some]
    iunfold GlobalResource in GLOBAL
    icases GLOBAL with ⟨%seed_idx, %seed_def, GLOBAL⟩
    have seed_id : (CEnv.load_genvenv env.genv).id2blk "seed" = some seed_idx := by
      apply (CEnv.load_genvenv_wf env.genv WF "seed" seed_idx).mpr
      simp only [CEnv.load_genvenv, seed_def, Option.map_some]
    simp only [genv_permissions, Any.upcast_downcast] at *
    icases GLOBAL with ⟨⟨%mg, GLIVE, _, GPOINTS⟩, _⟩
    unfold compiled FailureMode.cfun
    simp only [Any.upcast_downcast, FailureMode.unwrap]
    cStepsS; cStepsT
    have FIXED : f_main.fn_callconv.cc_vararg = none := rfl
    simp only [Variadic.interp_function, Variadic.function_entry,
      FIXED, function_entry_c_mode]
    have ENTRY : (id_list_norepet_c (var_names f_main.fn_vars) &&
      id_list_norepet_c (var_names f_main.fn_params) &&
      id_list_disjoint_c (var_names f_main.fn_params) (var_names f_main.fn_temps)) = true := by
      simp [id_list_norepet_c, id_list_disjoint_c, var_names, f_main,
        _p, _n, _t'1, _t'2, Clightdefs.ident_of_string, Clightdefs.ident_of_bytes]
    rw [ENTRY]
    simp only [if_true, f_main, alloc_variables_c_mode, bind_parameter_temps,
      create_undef_temps, FailureMode.unwrap, VariadicStmt.interpreter_run]
    cStepsS; cStepsT
    cvStepsS; cvStepsT
    cStepsT; cvStepsT
    simp only [Variadic.scall, eval_call_args_c_mode, call_argtypes, cc_default, typeof, Cop.classify_fun,
      eval_expr_c_mode, eval_exprlist_c_mode, _eval_lvalue_c_mode,
      alist_find, List.filter_nil, Clightdefs.tptr, Clightdefs.tint, Clightdefs.tvoid, Clightdefs.tulong]
    cStepsS; cStepsT
    have VALID_MALLOC : valid_ident _malloc = true := by decide
    have NAME_MALLOC : Clightdefs.string_of_ident _malloc = "malloc" :=
      Clightdefs.string_of_ident_of_string _
    simp only [VALID_MALLOC, Bool.not_true, if_false, NAME_MALLOC, malloc_id,
      deref_loc_c_mode, Ctypes.access_mode, sem_cast_c_mode, Cop.classify_cast,
      sem_cast_c_body_mode, cast_to_ptr_mode, is_ptr_val, Archi.ptr64, if_true,
      Cop.cast_int_long]
    cStepsS; cStepsT
    cNormS; cNormT
    simp only [Ptrofs.eq_true, if_true,
      SuccNat2Pos.pred_id, malloc_def,
      FailureMode.unwrap, Variadic.call_body, Variadic.extcall, volatile_extcall, Any.upcast_downcast,
      Clight.type_of_fundef, cc_default, Clightdefs.tulong, Clightdefs.tptr, Clightdefs.tvoid,
      _extcall_c_mode, FailureMode.ccall]
    cStepsS; cStepsT
    simp only [Any.upcast_downcast, FailureMode.unwrap, Clight.type_of_fundef, cc_default, if_true,
      _extcall_c_mode, FailureMode.ccall]
    cStepsS; cStepsT
    cNormS; cNormT
    try iapply wsim_tau_src
    try iapply wsim_tau_tgt
    rw [MALLOC]
    try rw [(show PartialMap.get? (∅ : specmap «Σ»).1
      (fname.funid (fn_name MemName.malloc)) = none from lookup_empty)]
    cNormS; cNormT
    unfold MemA.malloc_spec
    cHoareCallS (Ptrofs.repr 4) with [] as (ret) POST IST
    · ipure_intro
      constructor
      · congr 1
        simp [Vptrofs, Archi.ptr64, Ptrofs.to_int64, Ptrofs.repr, Int64.repr,
          Ptrofs.unsigned, Ptrofs.intval, wordRepr, wordModulus, Ptrofs.wordsize,
          Int.signed_repr 4 (by decide)]
      · simp [Ptrofs.unsigned_repr, Ptrofs.max_unsigned, wordMaxUnsigned, wordModulus,
          Ptrofs.wordsize, Archi.ptr64]
    · icases POST with ⟨%m, %vaddr, %EQ, POINTS, LIVE⟩
      rcases EQ with ⟨rfl, SZ⟩
      simp only [Any.upcast_downcast, FailureMode.unwrap, VariadicStmt.resume, set_opttemp_alist]
      cStepsS; cStepsT
      cvStepsS; cvStepsT
      cStepsT; cvStepsT
      simp only [eval_expr_c_mode]
      cStepsS; cStepsT
      simp (disch := decide) only [alist_add, alist_remove, List.filter_cons, List.filter_nil,
        Bool.not_true, Bool.not_false, alist_find, rel_dec_eq_true_iff, rel_dec_eq_false_iff,
        if_pos, if_neg, FailureMode.unwrap]
      cStepsS; cStepsT
      cvStepsS; cvStepsT
      cStepsT; cvStepsT
      simp only [Variadic.scall, eval_call_args_c_mode, call_argtypes, cc_default, typeof, Cop.classify_fun,
        eval_expr_c_mode, eval_exprlist_c_mode, _eval_lvalue_c_mode,
        alist_find, List.filter_nil, Clightdefs.tptr, Clightdefs.tint, Clightdefs.tvoid]
      cStepsS; cStepsT
      have VALID_FREE : valid_ident _free = true := by decide
      have NAME_FREE : Clightdefs.string_of_ident _free = "free" :=
        Clightdefs.string_of_ident_of_string _
      ihave %PTR := live_is_ptr vaddr m Dynamic 1 $$ LIVE
      have CAST {eff : CRIS.iEvent.{0}} [coreE.{0} -< eff] (mode : FailureMode.t) :
          cast_to_ptr_mode (eff := eff) mode vaddr = Ret vaddr := by
        cases vaddr <;> simp_all [is_ptr_val, cast_to_ptr_mode, Archi.ptr64]
      simp only [VALID_FREE, Bool.not_true, if_false, NAME_FREE, free_id,
        deref_loc_c_mode, Ctypes.access_mode, sem_cast_c_mode, Cop.classify_cast,
        sem_cast_c_body_mode, Archi.ptr64, if_true, CAST]
      cStepsS; cStepsT
      simp (disch := decide) only [alist_add, alist_remove, List.filter_cons, List.filter_nil,
        Bool.not_true, Bool.not_false, alist_find, rel_dec_eq_true_iff, rel_dec_eq_false_iff,
        if_pos, if_neg, FailureMode.unwrap]
      cStepsS; cStepsT
      simp only [CAST]
      cStepsS; cStepsT
      simp only [Ptrofs.eq_true, if_true,
        SuccNat2Pos.pred_id, free_def,
        FailureMode.unwrap, Variadic.call_body, Variadic.extcall, volatile_extcall, Any.upcast_downcast,
        Clight.type_of_fundef, cc_default, Clightdefs.tptr, Clightdefs.tvoid, _extcall_c_mode, FailureMode.ccall]
      cStepsS; cStepsT
      simp only [Any.upcast_downcast, FailureMode.unwrap, Clight.type_of_fundef, cc_default, if_true,
        _extcall_c_mode, FailureMode.ccall]
      cStepsS; cStepsT
      cNormS; cNormT
      try iapply wsim_tau_src
      try iapply wsim_tau_tgt
      rw [FREE]
      try rw [(show PartialMap.get? (∅ : specmap «Σ»).1
        (fname.funid (fn_name MemName.free)) = none from lookup_empty)]
      cNormS; cNormT
      unfold MemA.free_spec
      cHoareCallS () with [LIVE POINTS] as (ret) POST IST
      · iexists m, List.replicate (Ptrofs.unsigned (Ptrofs.repr 4)).toNat memval.Undef, vaddr
        isplitl []
        · ipure_intro
          refine ⟨rfl, ?_⟩
          rw [SZ, List.length_replicate]
          exact _root_.Int.toNat_of_nonneg (Ptrofs.unsigned_range _).1
        · iframe
      · ipure POST
        subst ret
        simp only [Any.upcast_downcast, FailureMode.unwrap, VariadicStmt.resume, set_opttemp_alist]
        cStepsS; cStepsT
        cvStepsS; cvStepsT
        cStepsT; cvStepsT
        repeat' first
          | cProgress (simp (disch := decide) only [eval_expr_c_mode, eval_lvalue_c_mode,
              _eval_lvalue_c_mode, typeof, alist_add, alist_remove, alist_find,
              List.filter_cons, List.filter_nil, Bool.not_true, Bool.not_false,
              rel_dec_eq_true_iff, rel_dec_eq_false_iff, if_pos, if_neg,
              Clightdefs.tint, binary_op_c_mode, sem_cmp_c_mode, sem_cmp_c_body_mode,
              Cop.classify_cmp, Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes,
              sem_binarith_c_mode, Cop.classify_binarith, Cop.binarith_type,
              sem_cast_c_mode, Cop.classify_cast, sem_cast_c_body_mode, Cop.cast_int_int,
              sem_binarith_c_body_mode, sem_add_c_mode, sem_add_c_body_mode, Cop.classify_add,
              bool_val_c_mode, bool_val_c_body_mode, Cop.classify_bool, Val.of_bool,
              Vtrue, Vfalse, Int.cmp, wordCmp, wordLt, wordSigned, Int.eq, wordEq,
              Int.add, wordAdd, Int.repr, Int.zero, Int.one, wordRepr, wordModulus,
              wordHalfModulus, Archi.ptr64, FailureMode.unwrap, VariadicStmt.resume])
          | cProgress cStepsS
          | cProgress cStepsT
          | cProgress cvStepsS
          | cProgress cvStepsT
        have NAME_SEED : Clightdefs.string_of_ident _seed = "seed" :=
          Clightdefs.string_of_ident_of_string _
        simp only [NAME_SEED, seed_id, deref_loc_c_mode, Ctypes.access_mode, FailureMode.ccall]
        cStepsS; cStepsT
        try simp only [deref_loc_c_mode, Ctypes.access_mode, FailureMode.ccall]
        cStepsS; cStepsT
        have BLOCK : ∀ k : Nat, (Pos.succ^[k]) Pos.P1 = Pos.of_succ_nat k := by
          intro k
          induction k with
          | zero => rfl
          | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
        rw [BLOCK seed_idx] at *
        simp only [v_seed, Genv.perm_globvar, genv_points_to, Bool.false_eq_true, if_false]
        icases GPOINTS with ⟨GPOINTS, _⟩
        cNormS; cNormT
        try iapply wsim_tau_src
        try iapply wsim_tau_tgt
        rw [LOAD]
        try rw [(show PartialMap.get? (∅ : specmap «Σ»).1
          (fname.funid (fn_name MemName.load)) = none from lookup_empty)]
        cNormS; cNormT
        cMemLoad (Mint32, Vptr (Pos.of_succ_nat seed_idx) Ptrofs.zero, mg, Unfreeable,
          ((1 : Iris.Std.Qp) / 2), Ptrofs.zero, (1 : Iris.Std.Qp), encode_val Mint32 (Vint (Int.repr 3)))
          with [GLIVE GPOINTS] as (ret) POST IST
        · isplitl []
          · ipure_intro
            refine ⟨True.intro, encode_val_length _ _, Mem.encode_val_change_check_false _ _,
              by decide, by simp [Ptrofs.unsigned_zero, size_chunk]⟩
          · simp only [Val.subl, Vptrofs, Archi.ptr64, if_true,
              Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), Ptrofs.sub_idem,
              Ptrofs.zero]
            iframe
        · icases POST with ⟨%value, %EQ, GLIVE, GPOINTS⟩
          rcases EQ with ⟨rfl, DECODE⟩
          have VALUE : decode_val Mint32 (encode_val Mint32 (Vint (Int.repr 3))) =
              Vint (Int.repr 3) := by
            simpa only [decode_encode_val] using! decode_encode_val_general (Vint (Int.repr 3)) Mint32 Mint32
          rw [VALUE] at DECODE
          subst value
          simp only [Any.upcast_downcast, FailureMode.unwrap, VariadicStmt.resume]
          cStepsS; cStepsT
          cvStepsS; cvStepsT
          cStepsT; cvStepsT
          repeat' first
            | cProgress (simp (disch := decide) only [eval_expr_c_mode, eval_lvalue_c_mode,
                _eval_lvalue_c_mode, typeof, alist_add, alist_remove, alist_find,
                List.filter_cons, List.filter_nil, Bool.not_true, Bool.not_false,
                rel_dec_eq_true_iff, rel_dec_eq_false_iff, if_pos, if_neg,
                Clightdefs.tint, binary_op_c_mode, sem_cmp_c_mode, sem_cmp_c_body_mode,
                Cop.classify_cmp, Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes,
                sem_binarith_c_mode, Cop.classify_binarith, Cop.binarith_type,
                sem_cast_c_mode, Cop.classify_cast, sem_cast_c_body_mode, Cop.cast_int_int,
                sem_binarith_c_body_mode, sem_add_c_mode, sem_add_c_body_mode, Cop.classify_add,
                bool_val_c_mode, bool_val_c_body_mode, Cop.classify_bool, Val.of_bool,
                Vtrue, Vfalse, Int.cmp, wordCmp, wordLt, wordSigned, Int.eq, wordEq,
                Int.add, wordAdd, Int.repr, Int.zero, Int.one, wordRepr, wordModulus,
                wordHalfModulus, Archi.ptr64, FailureMode.unwrap, VariadicStmt.resume,
                interp_runtime_free_mode, blocks_of_env, PTree.elements, free_list_aux_mode,
                List.map_nil, PTree_Properties.of_list, PTree.xelements, List.foldl, PTree.empty])
            | cProgress cStepsS
            | cProgress cStepsT
            | cProgress cvStepsS
            | cProgress cvStepsT
          cForceS ((Vint (Int.repr 5))↑ : Any.t.{0})
          cNormS
          iapply wsim_guarantee_src
          isplitl []
          · iunfold ModuleTemplate.contract, fspec_simple, fspec_mk
            isplitl []
            · ipure_intro
              simp [Int.repr, wordRepr, wordModulus]
            · iunfold post
              ipure_intro
              simp [Int.repr, wordRepr, wordModulus]
          · cNormS; cNormT
            iapply wsim_ret
            iunfold ist_with_eq
            isplitl []
            · ipure_intro
              simp [Int.repr, wordRepr, wordModulus]
            · iexact IST

theorem function_domain (fn : fname) :
    fn ∈ FinMapDom.dom (ModuleTemplate.raw («Σ» := «Σ») prog env .N).fnsems ↔
      fn = fname.funid "main" := by
  change (PartialMap.get? _ fn).isSome = true ↔ _
  rw [raw_functions]
  by_cases M : fname.funid "main" = fn
  · subst fn; simp [lookup_insert]
  · simp [lookup_insert_ne M, lookup_empty, Ne.symm M]

include WF in
theorem function_proofs
    (MEMORY : MemN.sp env.genv ⊆ sp) :
    ModuleTemplate.FunctionProofs (Γ := Γ) (β := β) (τ := τ) prog env (pre env []) (post env []) sp := by
  rintro ⟨fn, IN⟩
  obtain rfl := (function_domain env fn).mp IN
  exact main_simulation env WF sp MEMORY
end
end ClightPlus.Modules.Coverage.Proofs.Function
