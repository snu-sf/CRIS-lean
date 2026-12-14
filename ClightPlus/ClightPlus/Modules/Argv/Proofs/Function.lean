module
public import ClightPlus.Modules.Argv.Layout
public import ClightPlus.Modules.Argv.Proofs.Helpers
public import ClightPlus.ProgramProof.ClightPlusWholeTemplate
public import ClightPlus.ProofMode.ClightPlusMemTactics
public import ClightPlus.ProofMode.CProofMode
import all Init.Data.String.Defs
public import ClightPlus.ProgramProof.ClightPlusStartupFacts
public import ClightPlus.ProofMode.ClightPlusExecution
public import ClightPlus.Verification.ClightPlusVariadicExtraExecution
@[expose] public section
namespace ClightPlus.Modules.Argv.Proofs.Function
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
open AST Ctypes Clight StartupSpec ModuleTemplate Contracts
open Helpers
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency.types false
private theorem lt_signed_decide (x y : int) :
    Int.cmp Clt x y = decide (Int.signed x < Int.signed y) := by rfl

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

variable (args : Startup.arguments)
variable (VALID : Startup.valid_input args)
variable (sp : specmap.{0} «Σ») (MEMORY : MemN.sp env.genv ⊆ sp)
local notation "source" => ModuleTemplate.source (Γ := Γ) (β := β) (τ := τ) prog env (pre env args) (post env args) sp
local notation "target" => ModuleTemplate.target (Γ := Γ) (β := β) (τ := τ) prog env
include VALID MEMORY in
theorem main_simulation :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open source target
      ModuleTemplate.Ist (fname.funid "main") := by
  have LOAD : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»)) := by
    apply MEMORY.1
    simp [MemN.sp, MemA.sp, LawfulPartialMap.ofList_cons, fnsig, fn_name,
      MemName.init_mem, MemName.salloc, MemName.sfree, MemName.load, lookup_insert_ne, lookup_insert]
  have STORE : PartialMap.get? sp.1 (fname.funid (fn_name MemName.store)) =
      fsp_some (MemA.store_spec («Σ» := «Σ»)) := by
    apply MEMORY.1
    simp [MemN.sp, MemA.sp, LawfulPartialMap.ofList_cons, fnsig, fn_name,
      MemName.init_mem, MemName.salloc, MemName.sfree, MemName.load, MemName.store,
      lookup_insert_ne, lookup_insert]
  refine cStart_sim_fun_intro
    (fs := SB.sandbox_body (ProgramTemplate.contract_mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (β := β) sp
        (fsp_some (ModuleTemplate.contract («Σ» := «Σ») prog env (pre env args) (post env args) (main_function env)), compiled env .N f_main)))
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
    icases PRE with ⟨%argv, %EQ, ARGV⟩
    rcases EQ with rfl
    iunfold ArgvStorage in ARGV
    icases ARGV with ⟨%ps, %LEN, STRINGS, ARRAY⟩
    iunfold block_storage in ARRAY
    icases ARRAY with ⟨%ma, %ba, %EQ, ARRAY, LIVE⟩
    rcases EQ with ⟨rfl, BLK, SZ⟩
    unfold compiled FailureMode.cfun
    simp only [Any.upcast_downcast, FailureMode.unwrap]
    cStepsS; cStepsT
    have FIXED : f_main.fn_callconv.cc_vararg = none := rfl
    simp only [Variadic.interp_function, Variadic.function_entry,
      FIXED, function_entry_c_mode]
    cStepsS; cStepsT
    have ENTRY : (id_list_norepet_c (var_names f_main.fn_vars) &&
      id_list_norepet_c (var_names f_main.fn_params) &&
      id_list_disjoint_c (var_names f_main.fn_params) (var_names f_main.fn_temps)) = true := by
      simp [id_list_norepet_c, id_list_disjoint_c, var_names, f_main,
        _argc, _argv, _first, _t'1, _t'2, _t'3, _t'4,
        Clightdefs.ident_of_string, Clightdefs.ident_of_bytes]
      decide
    rw [ENTRY]
    simp only [if_true, f_main, alloc_variables_c_mode, bind_parameter_temps,
      create_undef_temps, FailureMode.unwrap, VariadicStmt.interpreter_run]
    cStepsS; cStepsT
    cvStepsS; cvStepsT
    cStepsT; cvStepsT
    simp only [eval_expr_c_mode, eval_lvalue_c_mode, _eval_lvalue_c_mode]
    cStepsS; cStepsT
    simp (disch := decide) only [alist_add, alist_find, alist_remove, List.filter_cons,
      List.filter_nil, rel_dec_eq_true_iff, rel_dec_eq_false_iff, if_pos, if_neg,
      Bool.not_true, Bool.not_false, FailureMode.unwrap]
    cStepsS; cStepsT
    simp only [binary_op_c_mode, sem_add_c_mode, sem_add_c_body_mode,
      typeof, Cop.classify_add, Clightdefs.tptr, Clightdefs.tint, Clightdefs.tschar,
      sizeof, Archi.ptr64, if_true]
    cStepsS; cStepsT
    simp only [Ctypes.typeconv, sem_add_ptr_int_c_mode, Archi.ptr64, if_true, sizeof,
      FailureMode.unwrap, deref_loc_c_mode, Ctypes.access_mode, FailureMode.ccall]
    cStepsS; cStepsT
    simp only [Ctypes.remove_attributes, Ctypes.change_attributes, sizeof, Archi.ptr64, if_true,
      Cop.ptrofs_of_int, is_ptr_val]
    cStepsS; cStepsT
    rw [sentinel_offset args VALID]
    rw [StartupProof.argv_sentinel]
    ihave ⟨PREFIX, SENTINEL⟩ := points_to_split (Vptr ba Ptrofs.zero)
      (encoded Mptr ps) (encode_val Mptr Vnullptr) ma 1 $$ ARRAY
    simp only [Val.addl, Vptrofs, Archi.ptr64, if_true,
      Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), Ptrofs.add_zero_l,
      StartupProof.encoded_length, LEN]
    have BYTES : _root_.Int.ofNat (encoded Mptr ps).length =
        Startup.argc args * size_chunk Mptr := by
      simpa only [LEN, Startup.argc] using! StartupProof.encoded_length Mptr ps
    rw [BYTES]
    cNormS; cNormT
    try iapply wsim_tau_src
    try iapply wsim_tau_tgt
    rw [LOAD]
    try rw [(show PartialMap.get? (∅ : specmap «Σ»).1
      (fname.funid (fn_name MemName.load)) = none from lookup_empty)]
    cNormS; cNormT
    cMemLoad (Mptr, Vptr ba (Ptrofs.repr (Startup.argc args * size_chunk Mptr)),
      ma, Local, (1 : Iris.Std.Qp), Ptrofs.repr (Startup.argc args * size_chunk Mptr),
      (1 : Iris.Std.Qp), encode_val Mptr Vnullptr) with [LIVE SENTINEL] as (ret) POST IST
    · isplitl []
      · ipure_intro
        refine ⟨True.intro, encode_val_length _ _, ?_, by simp [Mptr, Archi.ptr64], ?_⟩
        · exact Mem.encode_val_change_check_false _ _
        · rw [Ptrofs.unsigned_repr _ (sentinel_bound args VALID)]
          exact dvd_mul_left _ _
      · simp only [Val.subl, Vptrofs, Archi.ptr64, if_true,
          Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), Ptrofs.sub_idem]
        iframe
    · icases POST with ⟨%value, %EQ, LIVE, SENTINEL⟩
      rcases EQ with ⟨rfl, DECODE⟩
      rw [StartupProof.sentinel_roundtrip] at DECODE
      subst value
      simp only [Any.upcast_downcast, FailureMode.unwrap, ITree.on_left]
      cStepsS; cStepsT
      cvStepsS; cvStepsT
      cStepsT; cvStepsT
      simp only [eval_expr_c_mode, sem_cast_c_mode, Cop.classify_cast, sem_cast_c_body_mode,
        Clightdefs.tint, Clightdefs.tschar, Clightdefs.tptr, Clightdefs.tvoid,
        Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes,
        Archi.ptr64, if_true, Vnullptr, Cop.cast_int_long]
      cStepsS; cStepsT
      simp (disch := decide) only [alist_find, rel_dec_eq_true_iff, rel_dec_eq_false_iff,
        if_pos, if_neg, FailureMode.unwrap]
      cStepsS; cStepsT
      simp only [binary_op_c_mode, sem_cmp_c_mode, sem_cmp_c_body_mode, Cop.classify_cmp,
        typeof, Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes,
        FailureMode.ccall]
      cStepsS; cStepsT
      try iapply wsim_tau_src
      try iapply wsim_tau_tgt
      have CMP : PartialMap.get? sp.1 (fname.funid (fn_name MemName.cmp_ptr)) =
          fsp_some (MemA.cmp_ptr_spec («Σ» := «Σ»)) := by
        apply MEMORY.1
        simp [MemN.sp, MemA.sp, LawfulPartialMap.ofList_cons, fnsig, fn_name,
          MemName.init_mem, MemName.salloc, MemName.sfree, MemName.load, MemName.store,
          MemName.sub_ptr, MemName.cmp_ptr, lookup_insert_ne, lookup_insert]
      rw [CMP]
      try rw [(show PartialMap.get? (∅ : specmap «Σ»).1
        (fname.funid (fn_name MemName.cmp_ptr)) = none from lookup_empty)]
      cNormS; cNormT
      unfold MemA.cmp_ptr_spec add_fspec MemA.cmp_ptr_spec0
      cHoareCallS (Sum.inl Cne) with [] as (ret) CMPPOST IST
      · ipure_intro
        change ((Cne, Vlong Int64.zero, Vlong (Int64.repr (Int.signed Int.zero)))↑ : Any.t) = _
        simp only [Int.signed_zero, Vnullptr, Archi.ptr64, if_true, Int64.zero]
      · ipure CMPPOST
        subst ret
        simp only [Any.upcast_downcast, FailureMode.unwrap, Val.of_bool,
          bool_val_c_mode, Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes,
          Cop.classify_bool, Clightdefs.tint, typeof]
        cStepsS; cStepsT
        cvStepsS; cvStepsT
        cStepsT; cvStepsT
        simp only [bool_val_c_body_mode, Vfalse, Int.eq_true, Bool.not_true]
        cStepsS; cStepsT
        cvStepsS; cvStepsT
        cStepsT; cvStepsT
        simp only [eval_expr_c_mode]
        cStepsS; cStepsT
        simp (disch := decide) only [alist_find, rel_dec_eq_true_iff, rel_dec_eq_false_iff,
          if_pos, if_neg, FailureMode.unwrap]
        cStepsS; cStepsT
        simp only [binary_op_c_mode, sem_cmp_c_mode, sem_cmp_c_body_mode, Cop.classify_cmp,
          typeof, Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes,
          Clightdefs.tint]
        cStepsS; cStepsT
        simp only [sem_binarith_c_mode, Cop.classify_binarith, Cop.binarith_type,
          sem_cast_c_mode, Cop.classify_cast, sem_cast_c_body_mode, Cop.cast_int_int, Archi.ptr64, if_true]
        cStepsS; cStepsT
        simp only [sem_binarith_c_body_mode, FailureMode.unwrap]
        cStepsS; cStepsT
        have CMP_LT : Int.cmp Clt (Int.repr (Startup.argc args)) (Int.repr 2) =
            decide (Startup.argc args < 2) := by
          rw [lt_signed_decide]
          rw [StartupProof.argc_signed args VALID, Int.signed_repr 2 (by decide)]
        rw [CMP_LT]
        by_cases SMALL : Startup.argc args < 2
        · simp only [SMALL, decide_true, Val.of_bool]
          cStepsS; cStepsT
          cvStepsS; cvStepsT
          simp only [bool_val_c_mode, bool_val_c_body_mode, Cop.classify_bool,
            Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes,
            Vtrue, (show Int.eq Int.one Int.zero = false by simp [Int.eq, wordEq, Int.one, Int.zero, Int.repr, wordRepr, wordModulus]), Bool.not_false]
          cStepsS; cStepsT
          cvStepsS; cvStepsT
          cStepsT; cvStepsT
          simp (disch := decide) only [eval_expr_c_mode, alist_find, rel_dec_eq_true_iff, rel_dec_eq_false_iff, if_pos, if_neg,
            FailureMode.unwrap, typeof, sem_cast_c_mode, Cop.classify_cast,
            sem_cast_c_body_mode, Archi.ptr64, if_true, Cop.cast_int_int]
          cStepsS; cStepsT
          simp only [VariadicStmt.resume, interp_runtime_free_mode, blocks_of_env, PTree.elements,
            free_list_aux_mode, List.map_nil, PTree_Properties.of_list, PTree.xelements, List.foldl, PTree.empty]
          cStepsS; cStepsT
          cForceS ((Vint (Int.repr (Startup.argc args)))↑ : Any.t.{0})
          cNormS
          iapply wsim_guarantee_src
          isplitl []
          · iunfold ModuleTemplate.contract, fspec_simple, fspec_mk
            isplitl []
            · ipure_intro; trivial
            · iunfold post
              ipure_intro
              have RESULT : result args = Startup.argc args := by
                cases args with
                | nil => rfl
                | cons a rest =>
                  cases rest with
                  | nil => rfl
                  | cons b rest => simp [Startup.argc] at SMALL; omega
              rw [RESULT]
          · try simp only [VariadicStmt.resume, interp_runtime_free_mode, blocks_of_env, PTree.elements,
              free_list_aux_mode, List.map_nil, PTree_Properties.of_list, PTree.xelements,
              List.foldl, PTree.empty, Any.upcast_downcast, FailureMode.unwrap, ITree.on_left]
            cStepsS; cStepsT
            cNormS; cNormT
            iapply wsim_ret
            iunfold ist_with_eq
            isplitl []
            · ipure_intro; rfl
            · iexact IST
        · simp only [SMALL, decide_false, Val.of_bool]
          cStepsS; cStepsT
          cvStepsS; cvStepsT
          simp only [bool_val_c_mode, bool_val_c_body_mode, Cop.classify_bool,
            Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes,
            Vfalse, Int.eq_true, Bool.not_true]
          cStepsS; cStepsT
          cvStepsS; cvStepsT
          cStepsT; cvStepsT
          obtain ⟨a0, a1, rest, rfl⟩ : ∃ a0 a1 rest, args = a0 :: a1 :: rest := by
            cases args with
            | nil => simp [Startup.argc] at SMALL
            | cons a0 rest =>
              cases rest with
              | nil => simp [Startup.argc] at SMALL
              | cons a1 rest => exact ⟨a0, a1, rest, rfl⟩
          obtain ⟨p0, p1, ps, rfl⟩ : ∃ p0 p1 tail, ps = p0 :: p1 :: tail := by
            cases ps with
            | nil => simp at LEN
            | cons p0 tail =>
              cases tail with
              | nil => simp at LEN
              | cons p1 ps => exact ⟨p0, p1, ps, rfl⟩
          icases STRINGS with ⟨STRING0, STRING1, STRINGS⟩
          iunfold block_storage in STRING1
          icases STRING1 with ⟨%m1, %b1, %EQ1, BYTES1, LIVE1⟩
          rcases EQ1 with ⟨rfl, BLK1, SZ1⟩
          have ENC (p : val) (ps : List val) : encoded Mptr (p :: ps) =
              encode_val Mptr p ++ encoded Mptr ps := rfl
          rw [ENC] at *
          ihave ⟨SLOT0, REST⟩ := points_to_split (Vptr ba Ptrofs.zero)
            (encode_val Mptr p0) (encoded Mptr (Vptr b1 Ptrofs.zero :: ps)) ma 1 $$ PREFIX
          have MLEN (v : val) : (encode_val Mptr v).length = 8 := by
            simp [encode_val_length, Mptr, Archi.ptr64, size_chunk_nat, size_chunk]
          simp only [MLEN, Val.addl, Vptrofs, Archi.ptr64, if_true,
            Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), Ptrofs.add_zero_l]
          rw [ENC] at *
          ihave ⟨SLOT1, REST⟩ := points_to_split (Vptr ba (Ptrofs.repr 8))
            (encode_val Mptr (Vptr b1 Ptrofs.zero)) (encoded Mptr ps) ma 1 $$ REST
          simp only [Val.subl, Vptrofs, Archi.ptr64, if_true,
            Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), Ptrofs.sub_idem] at *
          simp only [eval_expr_c_mode, eval_lvalue_c_mode, _eval_lvalue_c_mode]
          cStepsS; cStepsT
          simp (disch := decide) only [alist_add, alist_find, alist_remove, List.filter_cons,
            List.filter_nil, rel_dec_eq_true_iff, rel_dec_eq_false_iff, if_pos, if_neg,
            Bool.not_true, Bool.not_false, FailureMode.unwrap]
          cStepsS; cStepsT
          simp only [binary_op_c_mode, sem_add_c_mode, sem_add_c_body_mode, typeof,
            Cop.classify_add, Clightdefs.tptr, Clightdefs.tint, Clightdefs.tschar,
            Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes,
            sem_add_ptr_int_c_mode, Archi.ptr64, if_true, sizeof, Cop.ptrofs_of_int,
            is_ptr_val, deref_loc_c_mode, Ctypes.access_mode, FailureMode.ccall]
          cStepsS; cStepsT
          have OFFSET1 : Ptrofs.add Ptrofs.zero
              (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints (Int.repr 1))) = Ptrofs.repr 8 := by
            simp [Ptrofs.add_zero_l, Ptrofs.mul, Ptrofs.of_ints, Int.signed_repr 1 (by decide),
              Ptrofs.repr, wordMul, wordRepr, wordModulus, Ptrofs.wordsize, Archi.ptr64]
          rw [OFFSET1]
          cNormS; cNormT
          try iapply wsim_tau_src
          try iapply wsim_tau_tgt
          rw [LOAD]
          try rw [(show PartialMap.get? (∅ : specmap «Σ»).1
            (fname.funid (fn_name MemName.load)) = none from lookup_empty)]
          cNormS; cNormT
          cMemLoad (Mptr, Vptr ba (Ptrofs.repr 8), ma, Local, (1 : Iris.Std.Qp), Ptrofs.repr 8,
            (1 : Iris.Std.Qp), encode_val Mptr (Vptr b1 Ptrofs.zero)) with [LIVE SLOT1] as (ret) POST IST
          · isplitl []
            · ipure_intro
              refine ⟨True.intro, encode_val_length _ _, Mem.encode_val_change_check_false _ _,
                by simp [Mptr, Archi.ptr64], ?_⟩
              simp [Ptrofs.unsigned_repr, Mptr, Archi.ptr64, size_chunk,
                Ptrofs.max_unsigned, wordMaxUnsigned, wordModulus, Ptrofs.wordsize]
            · simp only [Val.subl, Vptrofs, Archi.ptr64, if_true,
                Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), Ptrofs.sub_idem]
              iframe
          · icases POST with ⟨%value, %EQ, LIVE, SLOT1⟩
            rcases EQ with ⟨rfl, DECODE⟩
            ihave %PTR1 := decode_encode_ptr_live (Vptr b1 Ptrofs.zero) m1 Local 1 $$ LIVE1
            rw [PTR1] at DECODE
            subst value
            simp only [Any.upcast_downcast, FailureMode.unwrap, ITree.on_left]
            cStepsS; cStepsT
            cvStepsS; cvStepsT
            cStepsT; cvStepsT
            simp only [eval_expr_c_mode, eval_lvalue_c_mode, _eval_lvalue_c_mode]
            cStepsS; cStepsT
            simp (disch := decide) only [alist_add, alist_find, alist_remove, List.filter_cons,
              List.filter_nil, rel_dec_eq_true_iff, rel_dec_eq_false_iff, if_pos, if_neg,
              Bool.not_true, Bool.not_false, FailureMode.unwrap]
            cStepsS; cStepsT
            simp only [binary_op_c_mode, sem_add_c_mode, sem_add_c_body_mode, typeof,
              Cop.classify_add, Clightdefs.tptr, Clightdefs.tint, Clightdefs.tschar,
              Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes,
              sem_add_ptr_int_c_mode, Archi.ptr64, if_true, sizeof, Cop.ptrofs_of_int,
              is_ptr_val, deref_loc_c_mode, Ctypes.access_mode, FailureMode.ccall]
            cStepsS; cStepsT
            have OFFSET0 : Ptrofs.add Ptrofs.zero
                (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints (Int.repr 0))) = Ptrofs.zero := by
              simp [Ptrofs.add_zero_l, Ptrofs.mul, Ptrofs.of_ints, Int.signed_repr 0 (by decide),
                Ptrofs.zero, Ptrofs.add, wordAdd, Ptrofs.repr, wordMul, wordRepr, wordModulus, Ptrofs.wordsize, Archi.ptr64]
            rw [OFFSET0]
            obtain ⟨tail, HEAD⟩ := string_head a1
            rw [HEAD] at *
            ihave ⟨FIRST, TAIL⟩ := points_to_split (Vptr b1 Ptrofs.zero)
              (encode_val Mint8unsigned (Startup.byte_value (a1.headD Byte.zero))) tail m1 1 $$ BYTES1
            cNormS; cNormT
            try iapply wsim_tau_src
            try iapply wsim_tau_tgt
            rw [LOAD]
            try rw [(show PartialMap.get? (∅ : specmap «Σ»).1
              (fname.funid (fn_name MemName.load)) = none from lookup_empty)]
            cNormS; cNormT
            cMemLoad (Mint8signed, Vptr b1 Ptrofs.zero, m1, Local, (1 : Iris.Std.Qp), Ptrofs.zero,
              (1 : Iris.Std.Qp), encode_val Mint8signed (Startup.byte_value (a1.headD Byte.zero)))
              with [LIVE1 FIRST] as (ret) POST IST
            · isplitl []
              · ipure_intro
                refine ⟨True.intro, encode_val_length _ _, Mem.encode_val_change_check_false _ _,
                  by decide, ?_⟩
                simp [Ptrofs.unsigned_zero, size_chunk]
              · simp only [Val.subl, Vptrofs, Archi.ptr64, if_true,
                  Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), Ptrofs.sub_idem]
                have SIGNED : encode_val Mint8unsigned (Startup.byte_value (a1.headD Byte.zero)) =
                    encode_val Mint8signed (Startup.byte_value (a1.headD Byte.zero)) := by
                  simp only [Startup.byte_value, encode_val]
                rw [SIGNED] at *
                iframe
            · icases POST with ⟨%value, %EQ, LIVE1, FIRST⟩
              rcases EQ with ⟨rfl, DECODE⟩
              have FIRST1 : decode_val Mint8signed
                  (encode_val Mint8signed (Startup.byte_value (a1.headD Byte.zero))) =
                  Vint (Int.sign_ext 8 (Int.repr (Byte.unsigned (a1.headD Byte.zero)))) := by
                simpa only [Startup.byte_value, decode_encode_val] using!
                  decode_encode_val_general (Startup.byte_value (a1.headD Byte.zero)) Mint8signed Mint8signed
              rw [FIRST1] at DECODE
              subst value
              simp only [Any.upcast_downcast, FailureMode.unwrap, ITree.on_left]
              cStepsS; cStepsT
              cvStepsS; cvStepsT
              cStepsT; cvStepsT
              simp only [eval_expr_c_mode, typeof, sem_cast_c_mode, Cop.classify_cast, sem_cast_c_body_mode,
                Cop.cast_int_int, Clightdefs.tschar, Clightdefs.tuchar, Archi.ptr64, if_true]
              cStepsS; cStepsT
              simp (disch := decide) only [alist_find, rel_dec_eq_true_iff, rel_dec_eq_false_iff,
                if_pos, if_neg, FailureMode.unwrap]
              cStepsS; cStepsT
              cvStepsS; cvStepsT
              cStepsT; cvStepsT
              simp only [eval_expr_c_mode, eval_lvalue_c_mode, _eval_lvalue_c_mode]
              cStepsS; cStepsT
              simp (disch := decide) only [alist_add, alist_find, alist_remove, List.filter_cons,
                List.filter_nil, rel_dec_eq_true_iff, rel_dec_eq_false_iff, if_pos, if_neg,
                Bool.not_true, Bool.not_false, FailureMode.unwrap]
              cStepsS; cStepsT
              simp only [binary_op_c_mode, sem_add_c_mode, sem_add_c_body_mode, typeof,
                Cop.classify_add, Clightdefs.tptr, Clightdefs.tint, Clightdefs.tschar,
                Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes,
                sem_add_ptr_int_c_mode, Archi.ptr64, if_true, sizeof, Cop.ptrofs_of_int,
                is_ptr_val, deref_loc_c_mode, Ctypes.access_mode, FailureMode.ccall]
              cStepsS; cStepsT
              rw [OFFSET1]
              cNormS; cNormT
              try iapply wsim_tau_src
              try iapply wsim_tau_tgt
              rw [LOAD]
              try rw [(show PartialMap.get? (∅ : specmap «Σ»).1
                (fname.funid (fn_name MemName.load)) = none from lookup_empty)]
              cNormS; cNormT
              cMemLoad (Mptr, Vptr ba (Ptrofs.repr 8), ma, Local, (1 : Iris.Std.Qp), Ptrofs.repr 8,
                (1 : Iris.Std.Qp), encode_val Mptr (Vptr b1 Ptrofs.zero)) with [LIVE SLOT1] as (ret) POST IST
              · isplitl []
                · ipure_intro
                  refine ⟨True.intro, encode_val_length _ _, Mem.encode_val_change_check_false _ _,
                    by simp [Mptr, Archi.ptr64], ?_⟩
                  simp [Ptrofs.unsigned_repr, Mptr, Archi.ptr64, size_chunk,
                    Ptrofs.max_unsigned, wordMaxUnsigned, wordModulus, Ptrofs.wordsize]
                · simp only [Val.subl, Vptrofs, Archi.ptr64, if_true,
                    Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), Ptrofs.sub_idem]
                  iframe
              · icases POST with ⟨%value, %EQ, LIVE, SLOT1⟩
                rcases EQ with ⟨rfl, DECODE⟩
                rw [PTR1] at DECODE
                subst value
                simp only [Any.upcast_downcast, FailureMode.unwrap, ITree.on_left]
                cStepsS; cStepsT
                cvStepsS; cvStepsT
                cStepsT; cvStepsT
                simp only [eval_expr_c_mode, eval_lvalue_c_mode, _eval_lvalue_c_mode]
                cStepsS; cStepsT
                simp (disch := decide) only [alist_add, alist_find, alist_remove, List.filter_cons,
                  List.filter_nil, rel_dec_eq_true_iff, rel_dec_eq_false_iff, if_pos, if_neg,
                  Bool.not_true, Bool.not_false, FailureMode.unwrap]
                cStepsS; cStepsT
                simp only [binary_op_c_mode, sem_add_c_mode, sem_add_c_body_mode, typeof,
                  Cop.classify_add, Clightdefs.tptr, Clightdefs.tint, Clightdefs.tschar,
                  Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes,
                  sem_add_ptr_int_c_mode, Archi.ptr64, if_true, sizeof, Cop.ptrofs_of_int,
                  is_ptr_val, deref_loc_c_mode, Ctypes.access_mode, FailureMode.ccall]
                cStepsS; cStepsT
                rw [OFFSET0]
                simp only [sem_cast_c_mode, typeof, Cop.classify_cast, sem_cast_c_body_mode,
                  Cop.cast_int_int, Clightdefs.tint, Clightdefs.tschar, Archi.ptr64, if_true,
                  assign_loc_c_mode, Ctypes.access_mode, FailureMode.ccall]
                cStepsS; cStepsT
                have ZERO : Int.sign_ext 8 (Int.repr 0) = Int.zero := by
                  simp [Int.sign_ext, wordSignExt, Int.repr, wordRepr, wordModulus, Int.zero]
                rw [ZERO]
                cNormS; cNormT
                try iapply wsim_tau_src
                try iapply wsim_tau_tgt
                rw [STORE]
                try rw [(show PartialMap.get? (∅ : specmap «Σ»).1
                  (fname.funid (fn_name MemName.store)) = none from lookup_empty)]
                cNormS; cNormT
                cMemStore (Mint8signed, Vptr b1 Ptrofs.zero, m1, Ptrofs.zero, Local,
                  (1 : Iris.Std.Qp), Vint Int.zero) with [LIVE1 FIRST] as (ret) POST IST
                · iexists encode_val Mint8signed (Startup.byte_value (a1.headD Byte.zero))
                  isplitl []
                  · ipure_intro
                    exact ⟨True.intro, encode_val_length _ _, by simp [Ptrofs.unsigned_zero, size_chunk]⟩
                  · simp only [Val.subl, Vptrofs, Archi.ptr64, if_true,
                      Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), Ptrofs.sub_idem]
                    iframe
                · icases POST with ⟨%mvs, %EQ, LIVE1, FIRST⟩
                  rcases EQ with ⟨rfl, rfl⟩
                  simp only [Any.upcast_downcast, FailureMode.unwrap, ITree.on_left]
                  cStepsS; cStepsT
                  cvStepsS; cvStepsT
                  cStepsT; cvStepsT
                  simp (disch := decide) only [eval_expr_c_mode, alist_add, alist_find, alist_remove,
                    List.filter_cons, List.filter_nil, Bool.not_true, Bool.not_false,
                    rel_dec_eq_true_iff, rel_dec_eq_false_iff, if_pos, if_neg,
                    FailureMode.unwrap, typeof, sem_cast_c_mode, Cop.classify_cast,
                    sem_cast_c_body_mode, Archi.ptr64, if_true, Cop.cast_int_int,
                    Clightdefs.tint, Clightdefs.tuchar]
                  cStepsS; cStepsT
                  simp only [VariadicStmt.resume, interp_runtime_free_mode, blocks_of_env, PTree.elements,
                    free_list_aux_mode, List.map_nil, PTree_Properties.of_list, PTree.xelements,
                    List.foldl, PTree.empty, ITree.on_left]
                  cStepsS; cStepsT
                  rw [byte_cast]
                  cForceS ((Vint (Int.repr (Byte.unsigned (a1.headD Byte.zero))))↑ : Any.t.{0})
                  cNormS
                  iapply wsim_guarantee_src
                  isplitl []
                  · iunfold ModuleTemplate.contract, fspec_simple, fspec_mk
                    isplitl []
                    · ipure_intro; trivial
                    · iunfold post
                      ipure_intro
                      rfl
                  · try simp only [VariadicStmt.resume, interp_runtime_free_mode, blocks_of_env, PTree.elements,
                      free_list_aux_mode, List.map_nil, PTree_Properties.of_list, PTree.xelements,
                      List.foldl, PTree.empty, Any.upcast_downcast, FailureMode.unwrap, ITree.on_left,
                      byte_cast]
                    cStepsS; cStepsT
                    cNormS; cNormT
                    iapply wsim_ret
                    iunfold ist_with_eq
                    isplitl []
                    · ipure_intro; rfl
                    · iexact IST

theorem function_domain (fn : fname) :
    fn ∈ FinMapDom.dom (ModuleTemplate.raw («Σ» := «Σ») prog env .N).fnsems ↔
      fn = fname.funid "main" := by
  change (PartialMap.get? _ fn).isSome = true ↔ _
  rw [raw_functions]
  by_cases M : fname.funid "main" = fn
  · subst fn; simp [lookup_insert]
  · simp [lookup_insert_ne M, lookup_empty, Ne.symm M]

include VALID in
theorem function_proofs
    (MEMORY : MemN.sp env.genv ⊆ sp) :
    ModuleTemplate.FunctionProofs (Γ := Γ) (β := β) (τ := τ) prog env (pre env args) (post env args) sp := by
  rintro ⟨fn, IN⟩
  obtain rfl := (function_domain env fn).mp IN
  exact main_simulation env args VALID sp MEMORY
end
end ClightPlus.Modules.Argv.Proofs.Function
