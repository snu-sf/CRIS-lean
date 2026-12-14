module
public import ClightPlus.Examples.Pointer.PointerProof
public import ClightPlus.Examples.Pointer.PointerFacts
public import ClightPlus.ProofMode.ClightPlusExecution
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Pointer
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
open AST Ctypes Clight
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

def main_function : ProgramTemplate.Function («Σ» := «Σ») prog :=
  ⟨fname.funid "main", by
    change (PartialMap.get? _ _).isSome = true
    rw [raw_functions, lookup_insert_ne (by decide), lookup_insert]
    rfl⟩

variable (sp : specmap.{0} «Σ»)
variable (PROGRAM : SMod.sp_from (ProgramTemplate.N prog pre post) ⊆ sp)
variable (MEMORY : MemN.sp (get_genv prog) ⊆ sp)
local notation "source" => ProgramTemplate.source (Γ := Γ) (β := β) (τ := τ) prog pre post sp
local notation "target" => ProgramTemplate.target (Γ := Γ) (β := β) (τ := τ) prog
include PROGRAM MEMORY in
theorem main_simulation :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open source target
      ProgramTemplate.Ist (fname.funid "main") := by
  have LOAD : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»)) := by
    apply MEMORY.1
    simp [MemN.sp, MemA.sp, LawfulPartialMap.ofList_cons, fnsig, fn_name,
      MemName.init_mem, MemName.salloc, MemName.sfree, MemName.load, lookup_insert_ne, lookup_insert]
  letI : COptionNorm (PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)))
      (fsp_some (MemA.load_spec («Σ» := «Σ»))) := ⟨LOAD⟩
  have STORE : PartialMap.get? sp.1 (fname.funid (fn_name MemName.store)) =
      fsp_some (MemA.store_spec («Σ» := «Σ»)) := by
    apply MEMORY.1
    simp [MemN.sp, MemA.sp, LawfulPartialMap.ofList_cons, fnsig, fn_name,
      MemName.init_mem, MemName.salloc, MemName.sfree, MemName.load, MemName.store,
      lookup_insert_ne, lookup_insert]
  have SALLOC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.salloc)) =
      fsp_some (MemA.salloc_spec («Σ» := «Σ»)) := by
    apply MEMORY.1
    simp [MemN.sp, MemA.sp, LawfulPartialMap.ofList_cons, fnsig, fn_name,
      MemName.init_mem, MemName.salloc, lookup_insert_ne, lookup_insert]
  have SFREE : PartialMap.get? sp.1 (fname.funid (fn_name MemName.sfree)) =
      fsp_some (MemA.sfree_spec («Σ» := «Σ»)) := by
    apply MEMORY.1
    simp [MemN.sp, MemA.sp, LawfulPartialMap.ofList_cons, fnsig, fn_name,
      MemName.init_mem, MemName.salloc, MemName.sfree, lookup_insert_ne, lookup_insert]
  have BUMP : PartialMap.get? sp.1 (fname.funid "bump") =
      fsp_some (ProgramTemplate.contract prog pre post (bump («Σ» := «Σ»))) := by
    apply PROGRAM.1
    obtain ⟨body, _, LOOK⟩ := ProgramTemplate.N_lookup prog pre post (bump («Σ» := «Σ»))
    change PartialMap.get? (SMod.sp_core_from (ProgramTemplate.N prog pre post)) (bump («Σ» := «Σ»)).val = _
    simp only [SMod.sp_core_from, lookup_omap_id, cStart_lookup_extTreeMap_map,
      SMod.fnsems, LOOK, Option.bind_some, Option.map_some, id_eq, fsp_some]
  refine cStart_sim_fun_intro
    (fs := SB.sandbox_body (ProgramTemplate.contract_mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (β := β) sp
        (fsp_some (ProgramTemplate.contract («Σ» := «Σ») prog pre post main_function), compiled .N f_main)))
    (ft := SB.sandbox_body (msk_real (msk_scp [] msk_true),
      SModTr.trans_fnsem (Γ := Γ) (β := β) ∅ (none, compiled .U f_main))) ?_ ?_ ?_
  · intro _ _
    rw [sandbox_fnsemmap_lookup, ProgramTemplate.source_lookup (Γ := Γ) (β := β) (τ := τ)
        prog pre post sp (fname.funid "main"), raw_functions, lookup_insert_ne (by decide), lookup_insert]
    have IN : fname.funid "main" ∈ FinMapDom.dom
      (ProgramTemplate.raw («Σ» := «Σ») prog .N).fnsems := main_function.property
    simp only [ProgramTemplate.attach, dif_pos IN, Option.map_some]
    rfl
  · intro _ _
    simp only [sandbox_fnsemmap_lookup, ProgramTemplate.target, ProgramTemplate.U,
      SMod.to_mod, Mod.fnsems, SMod.fnsems, cStart_lookup_extTreeMap_map]
    rw [raw_functions, lookup_insert_ne (by decide), lookup_insert]
    rfl
  · intro STATE _ _
    _cStart_fun_body
    irename: (ProgramTemplate.Ist _) => IST
    cNormS
    iapply wsim_take_src_fspec
    iintro %marg
    cNormS
    iapply wsim_take_src
    iintro %varg
    cNormS
    iapply wsim_assume_src
    iintro ASM
    iunfold ProgramTemplate.contract, fspec_simple, fspec_mk in ASM
    icases ASM with ⟨%EQ, PRE⟩
    subst varg
    iunfold pre in PRE
    rename_i arg
    ieval (change (iprop(⌜arg = (([] : List val)↑ : Any.t.{0})⌝) : iProp «Σ») ⊢ _) in PRE
    ipure PRE
    subst_vars
    unfold compiled FailureMode.cfun
    simp only [Any.upcast_downcast, FailureMode.unwrap]
    cStepsS; cStepsT
    simp only [Variadic.interp_function, Variadic.function_entry,
      (show f_main.fn_callconv.cc_vararg = none from rfl), function_entry_c_mode]
    have ENTRY : (id_list_norepet_c (var_names f_main.fn_vars) &&
      id_list_norepet_c (var_names f_main.fn_params) &&
      id_list_disjoint_c (var_names f_main.fn_params) (var_names f_main.fn_temps)) = true := by
      simp [id_list_norepet_c, id_list_disjoint_c, var_names, f_main]
    rw [ENTRY]
    simp only [if_true, f_main, alloc_variables_c_mode, sizeof, Clightdefs.tint,
      FailureMode.ccall]
    cStepsS; cStepsT
    try iapply wsim_tau_src
    try iapply wsim_tau_tgt
    rw [SALLOC, (show PartialMap.get? (∅ : specmap «Σ»).1
      (fname.funid (fn_name MemName.salloc)) = none from lookup_empty)]
    cNormS; cNormT
    cMemSalloc (4 : _root_.Int) with [] as (ret) POST IST
    · ipure_intro
      simp [Ptrofs.max_unsigned, wordMaxUnsigned, Ptrofs.wordsize, Archi.ptr64, wordModulus]
    · icases POST with ⟨%m, %vaddr, %b, %EQ, POINTS, LIVE⟩
      rcases EQ with ⟨rfl, BLK, SZ⟩
      ihave ⟨LIVE, EQUIV⟩ := live_trivial_offset m vaddr Local 1 b BLK $$ LIVE
      ihave POINTS := equiv_point_comm vaddr (Vptr b Ptrofs.zero) 1 m _ $$ EQUIV POINTS
      simp only [Any.upcast_downcast, FailureMode.unwrap, bind_parameter_temps,
        create_undef_temps, VariadicStmt.interpreter_run]
      cNormS; cNormT
      simp only [ClightStmtSim.exec_bind, SRed.bind, SBRed.bind, bind_bind]
      clFoldExec
      try simp only [f_main]
      simp only [VariadicStmt.run_seq, ClightStmtSim.exec_tau, bind_tau]
      iapply wsim_tau_src
      iapply wsim_tau_tgt
      iapply wsim_tau_src
      iapply wsim_tau_tgt
      rw [VariadicStmt.run_assign, VariadicStmt.run_assign]
      simp only [ClightStmtSim.exec_bind, ClightStmtSim.exec_unfold, SRed.bind, SBRed.bind, bind_bind]

      simp only [eval_lvalue_c_mode, _eval_lvalue_c_mode, eval_expr_c_mode,
        alist_add, alist_find, rel_dec_eq_true_iff, ↓reduceIte,
        typeof, sem_cast_c_mode, Cop.classify_cast, sem_cast_c_body_mode,
        Archi.ptr64, Cop.cast_int_int, assign_loc_c_mode, Ctypes.access_mode,
        FailureMode.unwrap, FailureMode.ccall]
      have VALID_VALUE : valid_ident _value = true := by decide
      simp only [VALID_VALUE, Bool.not_true, if_false]
      cStepsS; cStepsT
      cNormS; cNormT
      try iapply wsim_tau_src
      try iapply wsim_tau_tgt
      rw [STORE]
      try rw [(show PartialMap.get? (∅ : specmap «Σ»).1
        (fname.funid (fn_name MemName.store)) = none from lookup_empty)]
      cNormS; cNormT
      cMemStore (Mint32, Vptr b Ptrofs.zero, m, Ptrofs.zero, Local, (1 : Iris.Std.Qp), Vint Int.zero)
        with [LIVE POINTS] as (ret) POST IST
      · iexists List.replicate (4 : _root_.Int).toNat memval.Undef
        isplitl []
        · ipure_intro
          exact ⟨rfl, rfl, by simp [Ptrofs.unsigned_zero, size_chunk]⟩
        · simp only [Val.subl, Vptrofs, Archi.ptr64, if_true,
            Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), Ptrofs.sub_idem]
          iframe
      · icases POST with ⟨%mvs, %EQ, LIVE, POINTS⟩
        rcases EQ with ⟨rfl, rfl⟩
        simp only [Any.upcast_downcast, FailureMode.unwrap, ITree.on_left]
        cNormS; cNormT
        clFoldExec
        simp only [VariadicStmt.run_skip_seq, ClightStmtSim.exec_tau, bind_tau]
        iapply wsim_tau_src
        iapply wsim_tau_tgt
        simp only [VariadicStmt.run_seq, ClightStmtSim.exec_tau, bind_tau]
        iapply wsim_tau_src
        iapply wsim_tau_tgt
        rw [VariadicStmt.run_call, VariadicStmt.run_call]
        simp only [ClightStmtSim.exec_bind, ClightStmtSim.exec_unfold, SRed.bind, SBRed.bind, bind_bind]
        simp only [Variadic.scall, eval_call_args_c_mode, call_argtypes,
          cc_default, typeof, Cop.classify_fun,
          eval_expr_c_mode, eval_exprlist_c_mode, _eval_lvalue_c_mode,
          alist_find, alist_remove, List.filter_nil, rel_dec_eq_true_iff,
          Clightdefs.tptr, Clightdefs.tint, Clightdefs.tvoid]
        cStepsS; cStepsT
        have VALID_BUMP : valid_ident _bump = true := by decide
        have NE : _bump ≠ _value := by decide
        have NAME : Clightdefs.string_of_ident _bump = "bump" :=
          Clightdefs.string_of_ident_of_string _
        simp only [VALID_BUMP, VALID_VALUE, Bool.not_true, if_false, NE, NAME, bump_id,
          deref_loc_c_mode, Ctypes.access_mode, sem_cast_c_mode, Cop.classify_cast,
          sem_cast_c_body_mode, cast_to_ptr_mode, is_ptr_val, Archi.ptr64, if_true]
        cStepsS; cStepsT
        cNormS; cNormT
        simp only [Ptrofs.eq_true, if_true,
          (show (Pos.toNat (Pos.of_succ_nat 56)).pred = 56 by rfl), bump_def,
          FailureMode.unwrap, Variadic.call_body, Any.upcast_downcast]
        cStepsS; cStepsT
        simp only [Clight.type_of_fundef, Clight.type_of_function, f_bump, cc_default,
          Clightdefs.tint, Clightdefs.tvoid, Clightdefs.tptr, ↓reduceIte, FailureMode.ccall]
        cStepsS; cStepsT
        cNormS; cNormT
        try iapply wsim_tau_src
        try iapply wsim_tau_tgt
        simp only [Any.upcast_downcast]
        cStepsS; cStepsT
        simp only [type_of_params, ↓reduceIte]
        cStepsS; cStepsT
        cNormS; cNormT
        try iapply wsim_tau_src
        try iapply wsim_tau_tgt
        simp only [fn_name, fnsig]
        rw [BUMP]
        try rw [(show PartialMap.get? (∅ : specmap «Σ»).1 (fname.funid "bump") = none from lookup_empty)]
        cNormS; cNormT
        unfold ProgramTemplate.contract
        cHoareCallS ((m, b, Int.zero)↑ : Any.t.{0}) with [LIVE POINTS] as (ret) POST IST
        · iunfold pre
          simp only [bump, ↓reduceIte]
          iexists m, b, Int.zero
          isplitl []
          · ipure_intro; constructor <;> first | rfl | trivial
          · simp only [Val.subl, Vptrofs, Archi.ptr64, if_true,
              Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), Ptrofs.sub_idem] at *
            iframe
        · iunfold post in POST
          simp only [bump, ↓reduceIte] at *
          icases POST with ⟨%m', %b', %n', %EQ, LIVE, POINTS⟩
          rcases EQ with ⟨META, rfl⟩
          have CAST := congrArg (fun x : Any.t.{0} => Any.downcast (T := metadata × block × Int.int) x) META
          simp only [Any.upcast_downcast, Option.some.injEq, Prod.mk.injEq] at CAST
          rcases CAST with ⟨rfl, rfl, rfl⟩
          simp only [Any.upcast_downcast, FailureMode.unwrap, Int.add_zero_l, ITree.on_left,
            set_opttemp_alist]
          cNormS; cNormT
          clFoldExec
          simp only [VariadicStmt.run_skip_seq, ClightStmtSim.exec_tau, bind_tau]
          iapply wsim_tau_src
          iapply wsim_tau_tgt
          simp only [VariadicStmt.run_seq, ClightStmtSim.exec_tau, bind_tau]
          iapply wsim_tau_src
          iapply wsim_tau_tgt
          rw [VariadicStmt.run_set, VariadicStmt.run_set]
          simp only [ClightStmtSim.exec_bind, ClightStmtSim.exec_unfold, SRed.bind, SBRed.bind, bind_bind]
          simp only [eval_expr_c_mode, VALID_VALUE, Bool.not_true, if_false,
            alist_find, rel_dec_eq_true_iff, ↓reduceIte, typeof, deref_loc_c_mode,
            Ctypes.access_mode, FailureMode.unwrap, FailureMode.ccall]
          cStepsS; cStepsT
          cNormS; cNormT
          try iapply wsim_tau_src
          try iapply wsim_tau_tgt
          rw [LOAD]
          try rw [(show PartialMap.get? (∅ : specmap «Σ»).1
            (fname.funid (fn_name MemName.load)) = none from lookup_empty)]
          cNormS; cNormT
          cMemLoad (Mint32, Vptr b Ptrofs.zero, m, Local, (1 : Iris.Std.Qp), Ptrofs.zero,
            (1 : Iris.Std.Qp), encode_val Mint32 (Vint Int.one)) with [LIVE POINTS] as (ret) POST IST
          · isplitl []
            · ipure_intro
              refine ⟨True.intro, encode_val_length _ _, ?_, by decide, ?_⟩
              · exact Mem.encode_val_change_check_false _ _
              · simp [Ptrofs.unsigned_zero, size_chunk]
            · simp only [Val.subl, Vptrofs, Archi.ptr64, if_true,
                Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), Ptrofs.sub_idem]
              iframe
          · icases POST with ⟨%value, %EQ, LIVE, POINTS⟩
            rcases EQ with ⟨rfl, DECODE⟩
            have VALUE : decode_val Mint32 (encode_val Mint32 (Vint Int.one)) = Vint Int.one :=
              by simpa only [decode_encode_val] using decode_encode_val_general (Vint Int.one) Mint32 Mint32
            rw [VALUE] at DECODE
            subst value
            simp only [Any.upcast_downcast, FailureMode.unwrap, ITree.on_left]
            cNormS; cNormT
            clFoldExec
            simp only [VariadicStmt.run_skip_seq, ClightStmtSim.exec_tau, bind_tau]
            iapply wsim_tau_src
            iapply wsim_tau_tgt
            rw [VariadicStmt.run_return, VariadicStmt.run_return]
            simp only [ClightStmtSim.exec_bind, ClightStmtSim.exec_unfold, SRed.bind, SBRed.bind, bind_bind]
            simp only [eval_expr_c_mode, alist_add, alist_find, rel_dec_eq_true_iff,
              ↓reduceIte, FailureMode.unwrap, typeof, sem_cast_c_mode, Cop.classify_cast,
              sem_cast_c_body_mode, Archi.ptr64, Cop.cast_int_int, ITree.on_left]
            cStepsS; cStepsT
            simp only [interp_runtime_free_mode]
            have ENV : PTree.elements (PTree_Properties.of_list
                [(_value, (b, Ctypes.Tint I32 Signed noattr))]) =
                [(_value, (b, Ctypes.Tint I32 Signed noattr))] := by rfl
            simp only [ENV, blocks_of_env, List.map_cons, List.map_nil, block_of_binding,
              sizeof, free_list_aux_mode, FailureMode.ccall]
            cStepsS; cStepsT
            cNormS; cNormT
            try iapply wsim_tau_src
            try iapply wsim_tau_tgt
            rw [SFREE]
            try rw [(show PartialMap.get? (∅ : specmap «Σ»).1
              (fname.funid (fn_name MemName.sfree)) = none from lookup_empty)]
            cNormS; cNormT
            cMemSfree with [LIVE POINTS] as (ret) POST IST
            · iexists m, encode_val Mint32 (Vint Int.one), Vptr b Ptrofs.zero
              isplitl []
              · ipure_intro
                simp only [BLK, SZ, encode_val_length, size_chunk_nat]
                constructor <;> first | rfl | trivial
              · simp only [Val.subl, Vptrofs, Archi.ptr64, if_true,
                  Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), Ptrofs.sub_idem] at *
                iframe
            · ipure POST
              subst ret
              simp only [Any.upcast_downcast, FailureMode.unwrap, free_list_aux_mode]
              cStepsS; cStepsT
              cForceS ((Vint Int.one)↑ : Any.t.{0})
              cNormS
              iapply wsim_guarantee_src
              isplitl []
              · isplitl []
                · ipure_intro; trivial
                · iunfold post
                  ieval (change _ ⊢ (iprop(∃ n : Int.int, ⌜((Vint Int.one)↑ : Any.t.{0}) = ((Vint n)↑ : Any.t.{0})⌝) : iProp «Σ»))
                  iexists Int.one
                  ipure_intro; rfl
              · cNormS; cNormT
                iapply wsim_ret
                iunfold ist_with_eq
                isplitl []
                · ipure_intro; rfl
                · iexact IST
end
end ClightPlus.Pointer
