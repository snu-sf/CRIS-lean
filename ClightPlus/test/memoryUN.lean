module

public import ClightPlus.Mem.UN.ClightPlusMemUNproof
public meta import Lean

@[expose] public section

namespace ClightPlus.MemoryUNTests
open CRIS itreeS Iris BI Iris.Std

noncomputable section
variable {«Σ» : GRA.{1}} [clightmemGS «Σ»] (genv : GEnv.t.{0})

-- Check the registered contract, mask, and concrete N body for every operation.
theorem lookup_init_mem :
    PartialMap.get? (MemN.fnsems («Σ» := «Σ») genv) (fid MemName.init_mem) =
      some (some (msk_scp MemI.scopes msk_true,
        (fsp_some (MemA.init_mem_spec («Σ» := «Σ») genv),
          cfunN (E := crisE.{0} «Σ») MemName.init_mem
            (MemI.init_mem_mode genv .N)))) := by
  unfold MemN.fnsems
  simp (disch := decide) only [fn_name, LawfulPartialMap.ofList_cons,
    lookup_insert, lookup_insert_ne]
  rfl

theorem lookup_salloc :
    PartialMap.get? (MemN.fnsems («Σ» := «Σ») genv) (fid MemName.salloc) =
      some (some (msk_scp MemI.scopes msk_true,
        (fsp_some (MemA.salloc_spec («Σ» := «Σ»)),
          cfunN (E := crisE.{0} «Σ») MemName.salloc
            (MemI.salloc_mode .N)))) := by
  unfold MemN.fnsems
  simp (disch := decide) only [fn_name, LawfulPartialMap.ofList_cons,
    lookup_insert, lookup_insert_ne]
  rfl

theorem lookup_sfree :
    PartialMap.get? (MemN.fnsems («Σ» := «Σ») genv) (fid MemName.sfree) =
      some (some (msk_scp MemI.scopes msk_true,
        (fsp_some (MemA.sfree_spec («Σ» := «Σ»)),
          cfunN (E := crisE.{0} «Σ») MemName.sfree
            (MemI.sfree_mode .N)))) := by
  unfold MemN.fnsems
  simp (disch := decide) only [fn_name, LawfulPartialMap.ofList_cons,
    lookup_insert, lookup_insert_ne]
  rfl

theorem lookup_load :
    PartialMap.get? (MemN.fnsems («Σ» := «Σ») genv) (fid MemName.load) =
      some (some (msk_scp MemI.scopes msk_true,
        (fsp_some (MemA.load_spec («Σ» := «Σ»)),
          cfunN (E := crisE.{0} «Σ») MemName.load
            (MemI.load_mode .N)))) := by
  unfold MemN.fnsems
  simp (disch := decide) only [fn_name, LawfulPartialMap.ofList_cons,
    lookup_insert, lookup_insert_ne]
  rfl

theorem lookup_store :
    PartialMap.get? (MemN.fnsems («Σ» := «Σ») genv) (fid MemName.store) =
      some (some (msk_scp MemI.scopes msk_true,
        (fsp_some (MemA.store_spec («Σ» := «Σ»)),
          cfunN (E := crisE.{0} «Σ») MemName.store
            (MemI.store_mode .N)))) := by
  unfold MemN.fnsems
  simp (disch := decide) only [fn_name, LawfulPartialMap.ofList_cons,
    lookup_insert, lookup_insert_ne]
  rfl

theorem lookup_sub_ptr :
    PartialMap.get? (MemN.fnsems («Σ» := «Σ») genv) (fid MemName.sub_ptr) =
      some (some (msk_scp MemI.scopes msk_true,
        (fsp_some (MemA.sub_ptr_spec («Σ» := «Σ»)),
          cfunN (E := crisE.{0} «Σ») MemName.sub_ptr
            (MemI.sub_ptr_mode .N)))) := by
  unfold MemN.fnsems
  simp (disch := decide) only [fn_name, LawfulPartialMap.ofList_cons,
    lookup_insert, lookup_insert_ne]
  rfl

theorem lookup_cmp_ptr :
    PartialMap.get? (MemN.fnsems («Σ» := «Σ») genv) (fid MemName.cmp_ptr) =
      some (some (msk_scp MemI.scopes msk_true,
        (fsp_some (MemA.cmp_ptr_spec («Σ» := «Σ»)),
          cfunN (E := crisE.{0} «Σ») MemName.cmp_ptr
            (MemI.cmp_ptr_mode .N)))) := by
  unfold MemN.fnsems
  simp (disch := decide) only [fn_name, LawfulPartialMap.ofList_cons,
    lookup_insert, lookup_insert_ne]
  rfl

theorem lookup_get_valid_ptr :
    PartialMap.get? (MemN.fnsems («Σ» := «Σ») genv) (fid MemName.get_valid_ptr) =
      some (some (msk_scp MemI.scopes msk_true,
        (fsp_some (MemA.get_valid_ptr_spec («Σ» := «Σ»)),
          cfunN (E := crisE.{0} «Σ») MemName.get_valid_ptr
            (MemI.get_valid_ptr_mode .N)))) := by
  unfold MemN.fnsems
  simp (disch := decide) only [fn_name, LawfulPartialMap.ofList_cons,
    lookup_insert, lookup_insert_ne]
  rfl

theorem lookup_non_null :
    PartialMap.get? (MemN.fnsems («Σ» := «Σ») genv) (fid MemName.non_null) =
      some (some (msk_scp MemI.scopes msk_true,
        (fsp_some (MemA.non_null_spec («Σ» := «Σ»)),
          cfunN (E := crisE.{0} «Σ») MemName.non_null
            (MemI.non_null_mode .N)))) := by
  unfold MemN.fnsems
  simp (disch := decide) only [fn_name, LawfulPartialMap.ofList_cons,
    lookup_insert, lookup_insert_ne]
  rfl

theorem lookup_malloc :
    PartialMap.get? (MemN.fnsems («Σ» := «Σ») genv) (fid MemName.malloc) =
      some (some (msk_scp MemI.scopes msk_true,
        (fsp_some (MemA.malloc_spec («Σ» := «Σ»)),
          cfunN (E := crisE.{0} «Σ») MemName.malloc
            (MemI.malloc_mode .N)))) := by
  unfold MemN.fnsems
  simp (disch := decide) only [fn_name, LawfulPartialMap.ofList_cons,
    lookup_insert, lookup_insert_ne]
  rfl

theorem lookup_free :
    PartialMap.get? (MemN.fnsems («Σ» := «Σ») genv) (fid MemName.free) =
      some (some (msk_scp MemI.scopes msk_true,
        (fsp_some (MemA.free_spec («Σ» := «Σ»)),
          cfunN (E := crisE.{0} «Σ») MemName.free
            (MemI.free_mode .N)))) := by
  unfold MemN.fnsems
  simp (disch := decide) only [fn_name, LawfulPartialMap.ofList_cons,
    lookup_insert, lookup_insert_ne]
  rfl

theorem lookup_memcpy :
    PartialMap.get? (MemN.fnsems («Σ» := «Σ») genv) (fid MemName.memcpy) =
      some (some (msk_scp MemI.scopes msk_true,
        (fsp_some (MemA.memcpy_spec («Σ» := «Σ»)),
          cfunN (E := crisE.{0} «Σ») MemName.memcpy
            (MemI.memcpy_mode .N)))) := by
  unfold MemN.fnsems
  simp (disch := decide) only [fn_name, LawfulPartialMap.ofList_cons,
    lookup_insert, lookup_insert_ne]
  rfl

theorem lookup_capture :
    PartialMap.get? (MemN.fnsems («Σ» := «Σ») genv) (fid MemName.capture) =
      some (some (msk_scp MemI.scopes msk_true,
        (fsp_some (MemA.capture_spec («Σ» := «Σ»)),
          cfunN (E := crisE.{0} «Σ») MemName.capture
            (MemI.capture_mode .N)))) := by
  unfold MemN.fnsems
  simp (disch := decide) only [fn_name, LawfulPartialMap.ofList_cons,
    lookup_insert, lookup_insert_ne]
  rfl

theorem concrete_initial_state :
    (MemN.Mod («Σ» := «Σ») genv).initial_st = (MemI.Mod («Σ» := «Σ») genv).initial_st := rfl

theorem exact_contract_domain (fn : fname) :
    fn ∈ FinMapDom.dom (MemN.fnsems («Σ» := «Σ») genv) ↔
      fn ∈ FinMapDom.dom (MemN.sp («Σ» := «Σ») genv).1 :=
  MemUNProof.domain_exact genv fn

theorem exact_U_domain (fn : fname) :
    fn ∈ FinMapDom.dom (MemN.fnsems («Σ» := «Σ») genv) ↔
      fn ∈ FinMapDom.dom (MemI.fnsems («Σ» := «Σ») genv) :=
  MemUNProof.domain_eq_U genv fn

#print axioms MemUNProof.ctx_refines_mem

-- Include definitions and generated equations, plus all newly shared I/A helpers.
open Lean in
run_meta do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let helpers := #[
    ``ClightPlus.initSizeTailAt,
    ``ClightPlus.initAddressIA,
    ``ClightPlus.failedSizeIA,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.points_to_auth_valid,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.points_to_included,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.points_to_lookup,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.points_to_getN,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.points_to_range_readable,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.points_to_range_writable,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.points_to_full,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.points_to_loadbytes,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.sim_concrete_cases,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.base_captured,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.ptr_arith,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.to_ptr_long_valid,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.points_to_to_ptr,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.points_to_ranges_compatible,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.store_points,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.sim_cnt_store,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.sim_mem_store,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.store_points_self,
    ``ClightPlus.ClightPlusMemIAproof_memcpy.sim_mem_store_self,
    ``ClightPlus.ClightPlusMemIAproof_capture.sim_concrete_cases,
    ``ClightPlus.ClightPlusMemIAproof_capture.sim_allocated_perm_in_range,
    ``ClightPlus.ClightPlusMemIAproof_capture.sim_allocated_perm_zero,
    ``ClightPlus.ClightPlusMemIAproof_capture.sim_concrete_shot,
    ``ClightPlus.ClightPlusMemIAproof_capture.perm_max_lookup,
    ``ClightPlus.ClightPlusMemIAproof_capture.sim_mem_allocated_separated,
    ``ClightPlus.ClightPlusMemIAproof_capture.sim_mem_point_allocated,
    ``ClightPlus.ClightPlusMemIAproof_capture.sim_mem_size_nonunit,
    ``ClightPlus.ClightPlusMemIAproof_capture.sim_mem_address_nonunit,
    ``ClightPlus.ClightPlusMemIAproof_capture.id2blk_none_cons,
    ``ClightPlus.ClightPlusMemIAproof_capture.id2blk_zero,
    ``ClightPlus.ClightPlusMemIAproof_capture.allocated_auth_nonunit,
    ``ClightPlus.ClightPlusMemIAproof_capture.has_offset_vptr_info,
    ``ClightPlus.ClightPlusMemIAproof_capture.size_auth_shot,
    ``ClightPlus.ClightPlusMemIAproof_capture.capture_addr_range,
    ``ClightPlus.ClightPlusMemIAproof_capture.captured_equiv_prov,
    ``ClightPlus.initMemResource,
    ``ClightPlus.initMemResource_null_split,
    ``ClightPlus.failedMemResource,
    ``ClightPlus.failedMemResource_null_split,
    ``ClightPlus.res_init_success,
    ``ClightPlus.res_init_failure,
    ``ClightPlus.failed_mem_sim,
    ``ClightPlus.fname_ofList_map_Forall,
    ``ClightPlus.fname_mem_dom_ofList_iff,
    ``ClightPlus.ClightPlusMemIAproof_getvalidptr.sim_concrete_cases,
    ``ClightPlus.ClightPlusMemIAproof_getvalidptr.base_captured,
    ``ClightPlus.ClightPlusMemIAproof_getvalidptr.ptr_arith,
    ``ClightPlus.ClightPlusMemIAproof_getvalidptr.long_not_zero,
    ``ClightPlus.ClightPlusMemIAproof_getvalidptr.ptr64_val_cases,
    ``ClightPlus.ClightPlusMemIAproof_getvalidptr.allocated_perm,
    ``ClightPlus.ClightPlusMemIAproof_getvalidptr.allocated_valid_pointer,
    ``ClightPlus.ClightPlusMemIAproof_getvalidptr.to_ptr_long_valid,
    ``ClightPlus.ClightPlusMemIAproof_malloc.malloc_header_valid_access,
    ``ClightPlus.ClightPlusMemIAproof_malloc.malloc_store_eq,
    ``ClightPlus.ClightPlusMemIAproof_malloc.unsigned_to_int64,
    ``ClightPlus.ClightPlusMemIAproof_malloc.malloc_header_encoding,
    ``ClightPlus.ClightPlusMemIAproof_malloc.malloc_mem_contents_fresh,
    ``ClightPlus.ClightPlusMemIAproof_malloc.malloc_mem_contents_old,
    ``ClightPlus.ClightPlusMemIAproof_malloc.malloc_mem_access_fresh,
    ``ClightPlus.ClightPlusMemIAproof_malloc.malloc_mem_access_old,
    ``ClightPlus.ClightPlusMemIAproof_nonnull.long_not_zero,
    ``ClightPlus.ClightPlusMemIAproof_nonnull.ptr64_val_cases,
    ``ClightPlus.ClightPlusMemIAproof_nonnull.cmpu_zero_ne,
    ``ClightPlus.ClightPlusMemIAproof_nonnull.allocated_perm,
    ``ClightPlus.ClightPlusMemIAproof_nonnull.allocated_weak_valid_pointer,
    ``ClightPlus.ClightPlusMemIAproof_load.sim_concrete_cases,
    ``ClightPlus.ClightPlusMemIAproof_load.points_to_included,
    ``ClightPlus.ClightPlusMemIAproof_load.points_to_lookup,
    ``ClightPlus.ClightPlusMemIAproof_load.points_to_valid_access,
    ``ClightPlus.ClightPlusMemIAproof_load.points_to_getN,
    ``ClightPlus.ClightPlusMemIAproof_load.points_to_load,
    ``ClightPlus.ClightPlusMemIAproof_load.base_captured,
    ``ClightPlus.ClightPlusMemIAproof_load.ptr_arith,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.sim_concrete_cases,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.base_captured,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.ptr_arith,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.long_not_zero,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.ptr64_val_cases,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.allocated_perm,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.allocated_valid_pointer,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.allocated_weak_valid_pointer,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.cmp_int64_base,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.cmp_ptrofs,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.cmp_null_long,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.cmp_long_null,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.cmp_null_ptr,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.cmp_ptr_null,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.to_int_ptr,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.denormalize_same_block_offset,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.denormalize_addr_in_block,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.captured_valid_addr_in_block,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.long_ptr_pointer_branch_same,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.ptr_long_pointer_branch_same,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.cmplu_long_ptr_same,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.cmplu_ptr_long_same,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.to_ptr_long_valid,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.captured_valid_address_ne,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.captured_valid_sum_range,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.captured_valid_repr_ne,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.captured_valid_long_repr_ne,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.captured_valid_repr_long_ne,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.cmplu_long_long_disjoint,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.cmplu_ptr_ptr_disjoint,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.cmplu_long_ptr_disjoint,
    ``ClightPlus.ClightPlusMemIAproof_cmpptr.cmplu_ptr_long_disjoint,
    ``ClightPlus.ClightPlusMemIAproof_store.points_to_auth_valid,
    ``ClightPlus.ClightPlusMemIAproof_store.points_to_full,
    ``ClightPlus.ClightPlusMemIAproof_store.points_to_valid_access_write,
    ``ClightPlus.ClightPlusMemIAproof_store.sim_concrete_cases,
    ``ClightPlus.ClightPlusMemIAproof_store.base_captured,
    ``ClightPlus.ClightPlusMemIAproof_store.ptr_arith,
    ``ClightPlus.ClightPlusMemIAproof_store.store_points,
    ``ClightPlus.ClightPlusMemIAproof_store.sim_cnt_store,
    ``ClightPlus.ClightPlusMemIAproof_store.sim_mem_store,
    ``ClightPlus.ClightPlusMemIAproof_subptr.sim_concrete_cases,
    ``ClightPlus.ClightPlusMemIAproof_subptr.base_captured,
    ``ClightPlus.ClightPlusMemIAproof_subptr.ptr_arith,
    ``ClightPlus.ClightPlusMemIAproof_subptr.of_int64_sub,
    ``ClightPlus.ClightPlusMemIAproof_subptr.offsets_sub_eq,
    ``ClightPlus.ClightPlusMemIAproof_subptr.of_int64_repr_add,
    ``ClightPlus.ClightPlusMemIAproof_subptr.ptr_offset_repr,
    ``ClightPlus.ClightPlusMemIAproof_subptr.mixed_sub_left,
    ``ClightPlus.ClightPlusMemIAproof_subptr.mixed_sub_right,
    ``ClightPlus.ClightPlusMemIAproof_subptr.to_int_ptr,
    ``ClightPlus.ClightPlusMemIAproof_subptr.denormalize_same_block_offset,
    ``ClightPlus.ClightPlusMemIAproof_subptr.ptr_int_pointer_branch,
    ``ClightPlus.ClightPlusMemIAproof_subptr.int_ptr_pointer_branch,
    ``ClightPlus.ClightPlusMemIAproof_subptr.sem_sub_ptr_long,
    ``ClightPlus.ClightPlusMemIAproof_subptr.sem_sub_long_ptr,
    ``ClightPlus.ClightPlusMemIAproof_subptr.long_not_zero,
    ``ClightPlus.ClightPlusMemIAproof_subptr.ptr64_val_cases,
    ``ClightPlus.ClightPlusMemIAproof_subptr.size_condition,
    ``ClightPlus.ClightPlusMemIAproof_subptr.divs_sub_repr,
    ``ClightPlus.ClightPlusMemIAproof_free.sim_concrete_cases,
    ``ClightPlus.ClightPlusMemIAproof_free.base_captured,
    ``ClightPlus.ClightPlusMemIAproof_free.ptr_arith,
    ``ClightPlus.ClightPlusMemIAproof_free.to_ptr_long_valid,
    ``ClightPlus.ClightPlusMemIAproof_free.normalize_inj_bytes,
    ``ClightPlus.ClightPlusMemIAproof_free.dynamic_header_load,
    ``ClightPlus.ClightPlusMemIAproof_free.free_isnull_false]
  let mut checked := 0
  for (name, _) in env.constants.toList do
    let str := name.toString
    if str.startsWith "ClightPlus.MemN." ||
        str.startsWith "ClightPlus.MemUNProof." ||
        str.startsWith "ClightPlus.ClightPlusMemUNproof_" ||
        str.startsWith "ClightPlus.MemoryUNTests." ||
        str.startsWith "_private.ClightPlus.Mem.ClightPlusMemN." ||
        str.startsWith "_private.ClightPlus.Mem.UN.ClightPlusMemUNproof" ||
        helpers.contains name then
      let axioms ← collectAxioms name
      unless axioms.all (allowed.contains ·) do
        throwError "unexpected assumptions in {name}: {axioms}"
      checked := checked + 1
  unless checked > helpers.size + 13 do
    throwError "memory audit selected too few declarations: {checked}"
  logInfo m!"Checked assumptions of {checked} memory declarations and regressions."

end
end ClightPlus.MemoryUNTests
