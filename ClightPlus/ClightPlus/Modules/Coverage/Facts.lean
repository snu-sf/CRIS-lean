module
public import ClightPlus.Modules.Coverage.AST
public import ClightPlus.ProgramProof.ClightPlusModuleBindings
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Modules.Coverage
open CRIS Iris.Std ModuleTemplate AST Ctypes Clightdefs
namespace Facts
def Requirements (env : Environment) : Prop :=
  GEnv.wf env.genv ∧
  List.Subset (get_ce AST.prog) env.ce ∧
  List.Subset (get_public AST.prog) env.publics ∧
  FunctionBinding env "__builtin_ais_annot" (Ctypes.Tfunction (Ctypes.Tcons (tptr tschar) Ctypes.Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false }) ∧
  FunctionBinding env "__builtin_bswap64" (Ctypes.Tfunction (Ctypes.Tcons tulong Ctypes.Tnil) tulong cc_default) ∧
  FunctionBinding env "__builtin_bswap" (Ctypes.Tfunction (Ctypes.Tcons tuint Ctypes.Tnil) tuint cc_default) ∧
  FunctionBinding env "__builtin_bswap32" (Ctypes.Tfunction (Ctypes.Tcons tuint Ctypes.Tnil) tuint cc_default) ∧
  FunctionBinding env "__builtin_bswap16" (Ctypes.Tfunction (Ctypes.Tcons tushort Ctypes.Tnil) tushort cc_default) ∧
  FunctionBinding env "__builtin_clz" (Ctypes.Tfunction (Ctypes.Tcons tuint Ctypes.Tnil) tint cc_default) ∧
  FunctionBinding env "__builtin_clzl" (Ctypes.Tfunction (Ctypes.Tcons tulong Ctypes.Tnil) tint cc_default) ∧
  FunctionBinding env "__builtin_clzll" (Ctypes.Tfunction (Ctypes.Tcons tulong Ctypes.Tnil) tint cc_default) ∧
  FunctionBinding env "__builtin_ctz" (Ctypes.Tfunction (Ctypes.Tcons tuint Ctypes.Tnil) tint cc_default) ∧
  FunctionBinding env "__builtin_ctzl" (Ctypes.Tfunction (Ctypes.Tcons tulong Ctypes.Tnil) tint cc_default) ∧
  FunctionBinding env "__builtin_ctzll" (Ctypes.Tfunction (Ctypes.Tcons tulong Ctypes.Tnil) tint cc_default) ∧
  FunctionBinding env "__builtin_fabs" (Ctypes.Tfunction (Ctypes.Tcons tdouble Ctypes.Tnil) tdouble cc_default) ∧
  FunctionBinding env "__builtin_fabsf" (Ctypes.Tfunction (Ctypes.Tcons tfloat Ctypes.Tnil) tfloat cc_default) ∧
  FunctionBinding env "__builtin_fsqrt" (Ctypes.Tfunction (Ctypes.Tcons tdouble Ctypes.Tnil) tdouble cc_default) ∧
  FunctionBinding env "__builtin_sqrt" (Ctypes.Tfunction (Ctypes.Tcons tdouble Ctypes.Tnil) tdouble cc_default) ∧
  FunctionBinding env "__builtin_memcpy_aligned" (Ctypes.Tfunction (Ctypes.Tcons (tptr tvoid) (Ctypes.Tcons (tptr tvoid) (Ctypes.Tcons tulong (Ctypes.Tcons tulong Ctypes.Tnil)))) tvoid cc_default) ∧
  FunctionBinding env "__builtin_sel" (Ctypes.Tfunction (Ctypes.Tcons tbool Ctypes.Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false }) ∧
  FunctionBinding env "__builtin_annot" (Ctypes.Tfunction (Ctypes.Tcons (tptr tschar) Ctypes.Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false }) ∧
  FunctionBinding env "__builtin_annot_intval" (Ctypes.Tfunction (Ctypes.Tcons (tptr tschar) (Ctypes.Tcons tint Ctypes.Tnil)) tint cc_default) ∧
  FunctionBinding env "__builtin_membar" (Ctypes.Tfunction Ctypes.Tnil tvoid cc_default) ∧
  FunctionBinding env "__builtin_va_start" (Ctypes.Tfunction (Ctypes.Tcons (tptr tvoid) Ctypes.Tnil) tvoid cc_default) ∧
  FunctionBinding env "__builtin_va_arg" (Ctypes.Tfunction (Ctypes.Tcons (tptr tvoid) (Ctypes.Tcons tuint Ctypes.Tnil)) tvoid cc_default) ∧
  FunctionBinding env "__builtin_va_copy" (Ctypes.Tfunction (Ctypes.Tcons (tptr tvoid) (Ctypes.Tcons (tptr tvoid) Ctypes.Tnil)) tvoid cc_default) ∧
  FunctionBinding env "__builtin_va_end" (Ctypes.Tfunction (Ctypes.Tcons (tptr tvoid) Ctypes.Tnil) tvoid cc_default) ∧
  FunctionBinding env "__compcert_va_int32" (Ctypes.Tfunction (Ctypes.Tcons (tptr tvoid) Ctypes.Tnil) tuint cc_default) ∧
  FunctionBinding env "__compcert_va_int64" (Ctypes.Tfunction (Ctypes.Tcons (tptr tvoid) Ctypes.Tnil) tulong cc_default) ∧
  FunctionBinding env "__compcert_va_float64" (Ctypes.Tfunction (Ctypes.Tcons (tptr tvoid) Ctypes.Tnil) tdouble cc_default) ∧
  FunctionBinding env "__compcert_va_composite" (Ctypes.Tfunction (Ctypes.Tcons (tptr tvoid) (Ctypes.Tcons tulong Ctypes.Tnil)) (tptr tvoid) cc_default) ∧
  FunctionBinding env "__builtin_unreachable" (Ctypes.Tfunction Ctypes.Tnil tvoid cc_default) ∧
  FunctionBinding env "__builtin_expect" (Ctypes.Tfunction (Ctypes.Tcons tlong (Ctypes.Tcons tlong Ctypes.Tnil)) tlong cc_default) ∧
  FunctionBinding env "__compcert_i64_dtos" (Ctypes.Tfunction (Ctypes.Tcons tdouble Ctypes.Tnil) tlong cc_default) ∧
  FunctionBinding env "__compcert_i64_dtou" (Ctypes.Tfunction (Ctypes.Tcons tdouble Ctypes.Tnil) tulong cc_default) ∧
  FunctionBinding env "__compcert_i64_stod" (Ctypes.Tfunction (Ctypes.Tcons tlong Ctypes.Tnil) tdouble cc_default) ∧
  FunctionBinding env "__compcert_i64_utod" (Ctypes.Tfunction (Ctypes.Tcons tulong Ctypes.Tnil) tdouble cc_default) ∧
  FunctionBinding env "__compcert_i64_stof" (Ctypes.Tfunction (Ctypes.Tcons tlong Ctypes.Tnil) tfloat cc_default) ∧
  FunctionBinding env "__compcert_i64_utof" (Ctypes.Tfunction (Ctypes.Tcons tulong Ctypes.Tnil) tfloat cc_default) ∧
  FunctionBinding env "__compcert_i64_sdiv" (Ctypes.Tfunction (Ctypes.Tcons tlong (Ctypes.Tcons tlong Ctypes.Tnil)) tlong cc_default) ∧
  FunctionBinding env "__compcert_i64_udiv" (Ctypes.Tfunction (Ctypes.Tcons tulong (Ctypes.Tcons tulong Ctypes.Tnil)) tulong cc_default) ∧
  FunctionBinding env "__compcert_i64_smod" (Ctypes.Tfunction (Ctypes.Tcons tlong (Ctypes.Tcons tlong Ctypes.Tnil)) tlong cc_default) ∧
  FunctionBinding env "__compcert_i64_umod" (Ctypes.Tfunction (Ctypes.Tcons tulong (Ctypes.Tcons tulong Ctypes.Tnil)) tulong cc_default) ∧
  FunctionBinding env "__compcert_i64_shl" (Ctypes.Tfunction (Ctypes.Tcons tlong (Ctypes.Tcons tint Ctypes.Tnil)) tlong cc_default) ∧
  FunctionBinding env "__compcert_i64_shr" (Ctypes.Tfunction (Ctypes.Tcons tulong (Ctypes.Tcons tint Ctypes.Tnil)) tulong cc_default) ∧
  FunctionBinding env "__compcert_i64_sar" (Ctypes.Tfunction (Ctypes.Tcons tlong (Ctypes.Tcons tint Ctypes.Tnil)) tlong cc_default) ∧
  FunctionBinding env "__compcert_i64_smulh" (Ctypes.Tfunction (Ctypes.Tcons tlong (Ctypes.Tcons tlong Ctypes.Tnil)) tlong cc_default) ∧
  FunctionBinding env "__compcert_i64_umulh" (Ctypes.Tfunction (Ctypes.Tcons tulong (Ctypes.Tcons tulong Ctypes.Tnil)) tulong cc_default) ∧
  FunctionBinding env "__builtin_fmax" (Ctypes.Tfunction (Ctypes.Tcons tdouble (Ctypes.Tcons tdouble Ctypes.Tnil)) tdouble cc_default) ∧
  FunctionBinding env "__builtin_fmin" (Ctypes.Tfunction (Ctypes.Tcons tdouble (Ctypes.Tcons tdouble Ctypes.Tnil)) tdouble cc_default) ∧
  FunctionBinding env "__builtin_fmadd" (Ctypes.Tfunction (Ctypes.Tcons tdouble (Ctypes.Tcons tdouble (Ctypes.Tcons tdouble Ctypes.Tnil))) tdouble cc_default) ∧
  FunctionBinding env "__builtin_fmsub" (Ctypes.Tfunction (Ctypes.Tcons tdouble (Ctypes.Tcons tdouble (Ctypes.Tcons tdouble Ctypes.Tnil))) tdouble cc_default) ∧
  FunctionBinding env "__builtin_fnmadd" (Ctypes.Tfunction (Ctypes.Tcons tdouble (Ctypes.Tcons tdouble (Ctypes.Tcons tdouble Ctypes.Tnil))) tdouble cc_default) ∧
  FunctionBinding env "__builtin_fnmsub" (Ctypes.Tfunction (Ctypes.Tcons tdouble (Ctypes.Tcons tdouble (Ctypes.Tcons tdouble Ctypes.Tnil))) tdouble cc_default) ∧
  FunctionBinding env "__builtin_read16_reversed" (Ctypes.Tfunction (Ctypes.Tcons (tptr tushort) Ctypes.Tnil) tushort cc_default) ∧
  FunctionBinding env "__builtin_read32_reversed" (Ctypes.Tfunction (Ctypes.Tcons (tptr tuint) Ctypes.Tnil) tuint cc_default) ∧
  FunctionBinding env "__builtin_write16_reversed" (Ctypes.Tfunction (Ctypes.Tcons (tptr tushort) (Ctypes.Tcons tushort Ctypes.Tnil)) tvoid cc_default) ∧
  FunctionBinding env "__builtin_write32_reversed" (Ctypes.Tfunction (Ctypes.Tcons (tptr tuint) (Ctypes.Tcons tuint Ctypes.Tnil)) tvoid cc_default) ∧
  FunctionBinding env "__builtin_debug" (Ctypes.Tfunction (Ctypes.Tcons tint Ctypes.Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false }) ∧
  FunctionBinding env "malloc" (Ctypes.Tfunction (Ctypes.Tcons tulong Ctypes.Tnil) (tptr tvoid) cc_default) ∧
  FunctionBinding env "free" (Ctypes.Tfunction (Ctypes.Tcons (tptr tvoid) Ctypes.Tnil) tvoid cc_default) ∧
  VariableBinding env "seed" tint ∧
  ("seed", ((Gvar AST.v_seed : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) ∈ env.genv ∧
  InternalBinding env "main" (Ctypes.Tfunction Ctypes.Tnil tint cc_default) ∧
  ("main", ((Gfun (Ctypes.fundef.Internal AST.f_main) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) ∈ env.genv
end Facts
end ClightPlus.Modules.Coverage
