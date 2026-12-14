module
public import ClightPlus.Examples.Pointer.PointerAST
public import ClightPlus.CompilerProof.ClightPlusInitProof
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Pointer
open CRIS Iris.Std AST
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem genv_names : (get_genv prog).map Prod.fst =
  ["__builtin_ais_annot", "__builtin_bswap64", "__builtin_bswap", "__builtin_bswap32", "__builtin_bswap16", "__builtin_clz", "__builtin_clzl", "__builtin_clzll", "__builtin_ctz", "__builtin_ctzl", "__builtin_ctzll", "__builtin_fabs", "__builtin_fabsf", "__builtin_fsqrt", "__builtin_sqrt", "__builtin_memcpy_aligned", "__builtin_sel", "__builtin_annot", "__builtin_annot_intval", "__builtin_membar", "__builtin_va_start", "__builtin_va_arg", "__builtin_va_copy", "__builtin_va_end", "__compcert_va_int32", "__compcert_va_int64", "__compcert_va_float64", "__compcert_va_composite", "__builtin_unreachable", "__builtin_expect", "__compcert_i64_dtos", "__compcert_i64_dtou", "__compcert_i64_stod", "__compcert_i64_utod", "__compcert_i64_stof", "__compcert_i64_utof", "__compcert_i64_sdiv", "__compcert_i64_udiv", "__compcert_i64_smod", "__compcert_i64_umod", "__compcert_i64_shl", "__compcert_i64_shr", "__compcert_i64_sar", "__compcert_i64_smulh", "__compcert_i64_umulh", "__builtin_fmax", "__builtin_fmin", "__builtin_fmadd", "__builtin_fmsub", "__builtin_fnmadd", "__builtin_fnmsub", "__builtin_read16_reversed", "__builtin_read32_reversed", "__builtin_write16_reversed", "__builtin_write32_reversed", "__builtin_debug", "bump", "main"] := by
  simp only [get_genv, pointer_defs, global_definitions, List.map_cons, List.map_nil,
    ___builtin_ais_annot, ___builtin_annot, ___builtin_annot_intval, ___builtin_bswap, ___builtin_bswap16, ___builtin_bswap32, ___builtin_bswap64, ___builtin_clz, ___builtin_clzl, ___builtin_clzll, ___builtin_ctz, ___builtin_ctzl, ___builtin_ctzll, ___builtin_debug, ___builtin_expect, ___builtin_fabs, ___builtin_fabsf, ___builtin_fmadd, ___builtin_fmax, ___builtin_fmin, ___builtin_fmsub, ___builtin_fnmadd, ___builtin_fnmsub, ___builtin_fsqrt, ___builtin_membar, ___builtin_memcpy_aligned, ___builtin_read16_reversed, ___builtin_read32_reversed, ___builtin_sel, ___builtin_sqrt, ___builtin_unreachable, ___builtin_va_arg, ___builtin_va_copy, ___builtin_va_end, ___builtin_va_start, ___builtin_write16_reversed, ___builtin_write32_reversed, ___compcert_i64_dtos, ___compcert_i64_dtou, ___compcert_i64_sar, ___compcert_i64_sdiv, ___compcert_i64_shl, ___compcert_i64_shr, ___compcert_i64_smod, ___compcert_i64_smulh, ___compcert_i64_stod, ___compcert_i64_stof, ___compcert_i64_udiv, ___compcert_i64_umod, ___compcert_i64_umulh, ___compcert_i64_utod, ___compcert_i64_utof, ___compcert_va_composite, ___compcert_va_float64, ___compcert_va_int32, ___compcert_va_int64, _bump, _main, Clightdefs.string_of_ident_of_string]

theorem genv_wf : GEnv.wf (get_genv prog) := by
  unfold GEnv.wf
  rw [genv_names]
  decide

theorem genv_types : type_cond (get_genv prog) := by
  unfold type_cond get_genv
  rw [List.forall_iff_forall_mem]
  intro st IN
  obtain ⟨⟨id, gd⟩, _, rfl⟩ := List.mem_map.mp IN
  simp only [Any.upcast_downcast, ne_eq, Option.some_ne_none, not_false_eq_true]


theorem genv_init : mem_init_cond (get_genv prog) (get_genv prog) := by
  refine ⟨genv_types, ?_⟩
  intro name v IN
  unfold get_genv at IN
  obtain ⟨⟨id, gd⟩, IN, EQ⟩ := List.mem_map.mp IN
  have CAST := congrArg (fun x : String × Any.t.{0} =>
    Any.downcast (T := globdef Clight.fundef Ctypes.type) x.2) EQ
  simp only [Any.upcast_downcast, Option.some.injEq] at CAST
  subst gd
  simp only [pointer_defs, global_definitions, List.mem_cons, List.not_mem_nil] at IN
  rcases IN with IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN
  all_goals cases IN

theorem bump_id : (CEnv.load_genvenv (get_genv prog)).id2blk "bump" = some 56 := by
  simp [CEnv.load_genvenv, get_genv, pointer_defs, global_definitions,
    ___builtin_ais_annot, ___builtin_annot, ___builtin_annot_intval, ___builtin_bswap, ___builtin_bswap16, ___builtin_bswap32, ___builtin_bswap64, ___builtin_clz, ___builtin_clzl, ___builtin_clzll, ___builtin_ctz, ___builtin_ctzl, ___builtin_ctzll, ___builtin_debug, ___builtin_expect, ___builtin_fabs, ___builtin_fabsf, ___builtin_fmadd, ___builtin_fmax, ___builtin_fmin, ___builtin_fmsub, ___builtin_fnmadd, ___builtin_fnmsub, ___builtin_fsqrt, ___builtin_membar, ___builtin_memcpy_aligned, ___builtin_read16_reversed, ___builtin_read32_reversed, ___builtin_sel, ___builtin_sqrt, ___builtin_unreachable, ___builtin_va_arg, ___builtin_va_copy, ___builtin_va_end, ___builtin_va_start, ___builtin_write16_reversed, ___builtin_write32_reversed, ___compcert_i64_dtos, ___compcert_i64_dtou, ___compcert_i64_sar, ___compcert_i64_sdiv, ___compcert_i64_shl, ___compcert_i64_shr, ___compcert_i64_smod, ___compcert_i64_smulh, ___compcert_i64_stod, ___compcert_i64_stof, ___compcert_i64_udiv, ___compcert_i64_umod, ___compcert_i64_umulh, ___compcert_i64_utod, ___compcert_i64_utof, ___compcert_va_composite, ___compcert_va_float64, ___compcert_va_int32, ___compcert_va_int64, _bump, _main, _p, _value, Clightdefs.string_of_ident_of_string, find_idx_red]

theorem main_id : (CEnv.load_genvenv (get_genv prog)).id2blk "main" = some 57 := by
  simp [CEnv.load_genvenv, get_genv, pointer_defs, global_definitions,
    ___builtin_ais_annot, ___builtin_annot, ___builtin_annot_intval, ___builtin_bswap, ___builtin_bswap16, ___builtin_bswap32, ___builtin_bswap64, ___builtin_clz, ___builtin_clzl, ___builtin_clzll, ___builtin_ctz, ___builtin_ctzl, ___builtin_ctzll, ___builtin_debug, ___builtin_expect, ___builtin_fabs, ___builtin_fabsf, ___builtin_fmadd, ___builtin_fmax, ___builtin_fmin, ___builtin_fmsub, ___builtin_fnmadd, ___builtin_fnmsub, ___builtin_fsqrt, ___builtin_membar, ___builtin_memcpy_aligned, ___builtin_read16_reversed, ___builtin_read32_reversed, ___builtin_sel, ___builtin_sqrt, ___builtin_unreachable, ___builtin_va_arg, ___builtin_va_copy, ___builtin_va_end, ___builtin_va_start, ___builtin_write16_reversed, ___builtin_write32_reversed, ___compcert_i64_dtos, ___compcert_i64_dtou, ___compcert_i64_sar, ___compcert_i64_sdiv, ___compcert_i64_shl, ___compcert_i64_shr, ___compcert_i64_smod, ___compcert_i64_smulh, ___compcert_i64_stod, ___compcert_i64_stof, ___compcert_i64_udiv, ___compcert_i64_umod, ___compcert_i64_umulh, ___compcert_i64_utod, ___compcert_i64_utof, ___compcert_va_composite, ___compcert_va_float64, ___compcert_va_int32, ___compcert_va_int64, _bump, _main, _p, _value, Clightdefs.string_of_ident_of_string, find_idx_red]


theorem bump_def : (get_genv prog)[56]? =
    some ("bump", ((Gfun (F := Clight.fundef) (V := Ctypes.type) (Ctypes.fundef.Internal f_bump))↑ : Any.t.{0})) := by
  simp only [get_genv, pointer_defs, global_definitions, List.map_cons, List.map_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero, _bump, Clightdefs.string_of_ident_of_string]

theorem main_def : (get_genv prog)[57]? =
    some ("main", ((Gfun (F := Clight.fundef) (V := Ctypes.type) (Ctypes.fundef.Internal f_main))↑ : Any.t.{0})) := by
  simp only [get_genv, pointer_defs, global_definitions, List.map_cons, List.map_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero, _main, Clightdefs.string_of_ident_of_string]

theorem pointer_main : prog.prog_main = _main := by rfl
end ClightPlus.Pointer
