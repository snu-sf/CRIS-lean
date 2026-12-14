module
public import ClightPlus.ProgramProof.ClightPlusModularCertification
public import ClightPlus.ProgramProof.ClightPlusModuleResources
public import ClightPlus.Modules.Coverage.Proofs
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Assemblies.Coverage
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode ModuleTemplate ModularCertification Ctypes Clightdefs
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option smartUnfolding false
set_option allowUnsafeReducibility true in
attribute [local reducible]
  Ctypes.Linker_program Ctypes.Linker_fundef Ctypes.Linker_types
  Linker_prog Linker_def Linker_fundef Linker_vardef Linker_varinit
def sources : Coqlib.nlist Clight.program := Coqlib.nlist.nbase ClightPlus.Modules.Coverage.AST.prog
def composites : List composite_definition := []
def prog : Clight.program := Clightdefs.mkprogram composites
  [(ClightPlus.Modules.Coverage.AST.___builtin_ais_annot, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_ais_annot" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) (Tcons (tptr tschar) Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false }))),
   (ClightPlus.Modules.Coverage.AST.___builtin_bswap64, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_bswap64" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong Tnil) tulong cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_bswap, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_bswap" (signature.mk (ClightPlus.Tint :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tuint Tnil) tuint cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_bswap32, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_bswap32" (signature.mk (ClightPlus.Tint :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tuint Tnil) tuint cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_bswap16, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_bswap16" (signature.mk (ClightPlus.Tint :: []) ClightPlus.Tint16unsigned cc_default)) (Tcons tushort Tnil) tushort cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_clz, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_clz" (signature.mk (ClightPlus.Tint :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tuint Tnil) tint cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_clzl, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_clzl" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tulong Tnil) tint cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_clzll, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_clzll" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tulong Tnil) tint cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_ctz, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_ctz" (signature.mk (ClightPlus.Tint :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tuint Tnil) tint cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_ctzl, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_ctzl" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tulong Tnil) tint cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_ctzll, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_ctzll" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tulong Tnil) tint cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_fabs, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fabs" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble Tnil) tdouble cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_fabsf, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fabsf" (signature.mk (ClightPlus.Tsingle :: []) (ClightPlus.Tret ClightPlus.Tsingle) cc_default)) (Tcons tfloat Tnil) tfloat cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_fsqrt, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fsqrt" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble Tnil) tdouble cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_sqrt, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_sqrt" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble Tnil) tdouble cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_memcpy_aligned, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_memcpy_aligned" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])))) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) (Tcons (tptr tvoid) (Tcons tulong (Tcons tulong Tnil)))) tvoid cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_sel, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_sel" (signature.mk (ClightPlus.Tint :: []) ClightPlus.Tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) (Tcons tbool Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false }))),
   (ClightPlus.Modules.Coverage.AST.___builtin_annot, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_annot" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) (Tcons (tptr tschar) Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false }))),
   (ClightPlus.Modules.Coverage.AST.___builtin_annot_intval, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_annot_intval" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons (tptr tschar) (Tcons tint Tnil)) tint cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_membar, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_membar" (signature.mk [] ClightPlus.Tvoid cc_default)) Tnil tvoid cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_va_start, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_va_start" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) Tnil) tvoid cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_va_arg, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_va_arg" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) (Tcons tuint Tnil)) tvoid cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_va_copy, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_va_copy" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) (Tcons (tptr tvoid) Tnil)) tvoid cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_va_end, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_va_end" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) Tnil) tvoid cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_va_int32, (Gfun (Ctypes.fundef.External (EF_external "__compcert_va_int32" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons (tptr tvoid) Tnil) tuint cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_va_int64, (Gfun (Ctypes.fundef.External (EF_external "__compcert_va_int64" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons (tptr tvoid) Tnil) tulong cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_va_float64, (Gfun (Ctypes.fundef.External (EF_external "__compcert_va_float64" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons (tptr tvoid) Tnil) tdouble cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_va_composite, (Gfun (Ctypes.fundef.External (EF_external "__compcert_va_composite" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons (tptr tvoid) (Tcons tulong Tnil)) (tptr tvoid) cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_unreachable, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_unreachable" (signature.mk [] ClightPlus.Tvoid cc_default)) Tnil tvoid cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_expect, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_expect" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_i64_dtos, (Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_dtos" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tdouble Tnil) tlong cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_i64_dtou, (Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_dtou" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tdouble Tnil) tulong cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_i64_stod, (Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_stod" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tlong Tnil) tdouble cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_i64_utod, (Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_utod" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tulong Tnil) tdouble cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_i64_stof, (Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_stof" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tsingle) cc_default)) (Tcons tlong Tnil) tfloat cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_i64_utof, (Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_utof" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tsingle) cc_default)) (Tcons tulong Tnil) tfloat cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_i64_sdiv, (Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_sdiv" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_i64_udiv, (Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_udiv" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong (Tcons tulong Tnil)) tulong cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_i64_smod, (Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_smod" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_i64_umod, (Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_umod" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong (Tcons tulong Tnil)) tulong cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_i64_shl, (Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_shl" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tint Tnil)) tlong cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_i64_shr, (Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_shr" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong (Tcons tint Tnil)) tulong cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_i64_sar, (Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_sar" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tint Tnil)) tlong cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_i64_smulh, (Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_smulh" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong cc_default))),
   (ClightPlus.Modules.Coverage.AST.___compcert_i64_umulh, (Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_umulh" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong (Tcons tulong Tnil)) tulong cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_fmax, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fmax" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: [])) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble Tnil)) tdouble cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_fmin, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fmin" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: [])) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble Tnil)) tdouble cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_fmadd, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fmadd" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: []))) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_fmsub, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fmsub" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: []))) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_fnmadd, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fnmadd" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: []))) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_fnmsub, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fnmsub" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: []))) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_read16_reversed, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_read16_reversed" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tint16unsigned cc_default)) (Tcons (tptr tushort) Tnil) tushort cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_read32_reversed, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_read32_reversed" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons (tptr tuint) Tnil) tuint cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_write16_reversed, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_write16_reversed" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) ClightPlus.Tvoid cc_default)) (Tcons (tptr tushort) (Tcons tushort Tnil)) tvoid cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_write32_reversed, (Gfun (Ctypes.fundef.External (EF_builtin "__builtin_write32_reversed" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) ClightPlus.Tvoid cc_default)) (Tcons (tptr tuint) (Tcons tuint Tnil)) tvoid cc_default))),
   (ClightPlus.Modules.Coverage.AST.___builtin_debug, (Gfun (Ctypes.fundef.External (EF_external "__builtin_debug" (signature.mk (ClightPlus.Tint :: []) ClightPlus.Tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) (Tcons tint Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false }))),
   (ClightPlus.Modules.Coverage.AST._malloc, (Gfun (Ctypes.fundef.External EF_malloc (Tcons tulong Tnil) (tptr tvoid) cc_default))),
   (ClightPlus.Modules.Coverage.AST._free, (Gfun (Ctypes.fundef.External EF_free (Tcons (tptr tvoid) Tnil) tvoid cc_default))),
   (ClightPlus.Modules.Coverage.AST._seed, (Gvar ClightPlus.Modules.Coverage.AST.v_seed)),
   (ClightPlus.Modules.Coverage.AST._main, (Gfun (Ctypes.fundef.Internal ClightPlus.Modules.Coverage.AST.f_main)))]
  (ClightPlus.Modules.Coverage.AST.public_idents) ClightPlus.Modules.Coverage.AST._main
  (by simp [wf_composites, composites, build_composite_env, add_composite_definitions])
theorem linked : link_list sources = some prog := by with_unfolding_all rfl
def env : Environment := .ofProgram prog
theorem genv_eq : get_genv prog =
  [("__builtin_ais_annot", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_ais_annot" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) (Tcons (tptr tschar) Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_bswap64", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_bswap64" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong Tnil) tulong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_bswap", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_bswap" (signature.mk (ClightPlus.Tint :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tuint Tnil) tuint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_bswap32", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_bswap32" (signature.mk (ClightPlus.Tint :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tuint Tnil) tuint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_bswap16", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_bswap16" (signature.mk (ClightPlus.Tint :: []) ClightPlus.Tint16unsigned cc_default)) (Tcons tushort Tnil) tushort cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_clz", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_clz" (signature.mk (ClightPlus.Tint :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tuint Tnil) tint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_clzl", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_clzl" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tulong Tnil) tint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_clzll", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_clzll" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tulong Tnil) tint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_ctz", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_ctz" (signature.mk (ClightPlus.Tint :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tuint Tnil) tint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_ctzl", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_ctzl" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tulong Tnil) tint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_ctzll", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_ctzll" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tulong Tnil) tint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_fabs", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fabs" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble Tnil) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_fabsf", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fabsf" (signature.mk (ClightPlus.Tsingle :: []) (ClightPlus.Tret ClightPlus.Tsingle) cc_default)) (Tcons tfloat Tnil) tfloat cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_fsqrt", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fsqrt" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble Tnil) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_sqrt", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_sqrt" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble Tnil) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_memcpy_aligned", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_memcpy_aligned" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])))) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) (Tcons (tptr tvoid) (Tcons tulong (Tcons tulong Tnil)))) tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_sel", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_sel" (signature.mk (ClightPlus.Tint :: []) ClightPlus.Tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) (Tcons tbool Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_annot", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_annot" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) (Tcons (tptr tschar) Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_annot_intval", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_annot_intval" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons (tptr tschar) (Tcons tint Tnil)) tint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_membar", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_membar" (signature.mk [] ClightPlus.Tvoid cc_default)) Tnil tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_va_start", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_va_start" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) Tnil) tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_va_arg", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_va_arg" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) (Tcons tuint Tnil)) tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_va_copy", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_va_copy" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) (Tcons (tptr tvoid) Tnil)) tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_va_end", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_va_end" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) Tnil) tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_va_int32", (((Gfun (Ctypes.fundef.External (EF_external "__compcert_va_int32" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons (tptr tvoid) Tnil) tuint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_va_int64", (((Gfun (Ctypes.fundef.External (EF_external "__compcert_va_int64" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons (tptr tvoid) Tnil) tulong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_va_float64", (((Gfun (Ctypes.fundef.External (EF_external "__compcert_va_float64" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons (tptr tvoid) Tnil) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_va_composite", (((Gfun (Ctypes.fundef.External (EF_external "__compcert_va_composite" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons (tptr tvoid) (Tcons tulong Tnil)) (tptr tvoid) cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_unreachable", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_unreachable" (signature.mk [] ClightPlus.Tvoid cc_default)) Tnil tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_expect", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_expect" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_i64_dtos", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_dtos" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tdouble Tnil) tlong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_i64_dtou", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_dtou" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tdouble Tnil) tulong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_i64_stod", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_stod" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tlong Tnil) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_i64_utod", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_utod" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tulong Tnil) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_i64_stof", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_stof" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tsingle) cc_default)) (Tcons tlong Tnil) tfloat cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_i64_utof", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_utof" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tsingle) cc_default)) (Tcons tulong Tnil) tfloat cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_i64_sdiv", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_sdiv" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_i64_udiv", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_udiv" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong (Tcons tulong Tnil)) tulong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_i64_smod", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_smod" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_i64_umod", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_umod" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong (Tcons tulong Tnil)) tulong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_i64_shl", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_shl" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tint Tnil)) tlong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_i64_shr", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_shr" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong (Tcons tint Tnil)) tulong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_i64_sar", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_sar" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tint Tnil)) tlong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_i64_smulh", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_smulh" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__compcert_i64_umulh", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_umulh" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong (Tcons tulong Tnil)) tulong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_fmax", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fmax" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: [])) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble Tnil)) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_fmin", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fmin" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: [])) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble Tnil)) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_fmadd", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fmadd" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: []))) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_fmsub", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fmsub" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: []))) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_fnmadd", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fnmadd" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: []))) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_fnmsub", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fnmsub" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: []))) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_read16_reversed", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_read16_reversed" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tint16unsigned cc_default)) (Tcons (tptr tushort) Tnil) tushort cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_read32_reversed", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_read32_reversed" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons (tptr tuint) Tnil) tuint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_write16_reversed", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_write16_reversed" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) ClightPlus.Tvoid cc_default)) (Tcons (tptr tushort) (Tcons tushort Tnil)) tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_write32_reversed", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_write32_reversed" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) ClightPlus.Tvoid cc_default)) (Tcons (tptr tuint) (Tcons tuint Tnil)) tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("__builtin_debug", (((Gfun (Ctypes.fundef.External (EF_external "__builtin_debug" (signature.mk (ClightPlus.Tint :: []) ClightPlus.Tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) (Tcons tint Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("malloc", (((Gfun (Ctypes.fundef.External EF_malloc (Tcons tulong Tnil) (tptr tvoid) cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("free", (((Gfun (Ctypes.fundef.External EF_free (Tcons (tptr tvoid) Tnil) tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("seed", (((Gvar ClightPlus.Modules.Coverage.AST.v_seed) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})),
   ("main", (((Gfun (Ctypes.fundef.Internal ClightPlus.Modules.Coverage.AST.f_main)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0}))] := by
  simp [get_genv, prog, Clightdefs.mkprogram, ClightPlus.Modules.Coverage.AST.___builtin_ais_annot, ClightPlus.Modules.Coverage.AST.___builtin_bswap64, ClightPlus.Modules.Coverage.AST.___builtin_bswap, ClightPlus.Modules.Coverage.AST.___builtin_bswap32, ClightPlus.Modules.Coverage.AST.___builtin_bswap16, ClightPlus.Modules.Coverage.AST.___builtin_clz, ClightPlus.Modules.Coverage.AST.___builtin_clzl, ClightPlus.Modules.Coverage.AST.___builtin_clzll, ClightPlus.Modules.Coverage.AST.___builtin_ctz, ClightPlus.Modules.Coverage.AST.___builtin_ctzl, ClightPlus.Modules.Coverage.AST.___builtin_ctzll, ClightPlus.Modules.Coverage.AST.___builtin_fabs, ClightPlus.Modules.Coverage.AST.___builtin_fabsf, ClightPlus.Modules.Coverage.AST.___builtin_fsqrt, ClightPlus.Modules.Coverage.AST.___builtin_sqrt, ClightPlus.Modules.Coverage.AST.___builtin_memcpy_aligned, ClightPlus.Modules.Coverage.AST.___builtin_sel, ClightPlus.Modules.Coverage.AST.___builtin_annot, ClightPlus.Modules.Coverage.AST.___builtin_annot_intval, ClightPlus.Modules.Coverage.AST.___builtin_membar, ClightPlus.Modules.Coverage.AST.___builtin_va_start, ClightPlus.Modules.Coverage.AST.___builtin_va_arg, ClightPlus.Modules.Coverage.AST.___builtin_va_copy, ClightPlus.Modules.Coverage.AST.___builtin_va_end, ClightPlus.Modules.Coverage.AST.___compcert_va_int32, ClightPlus.Modules.Coverage.AST.___compcert_va_int64, ClightPlus.Modules.Coverage.AST.___compcert_va_float64, ClightPlus.Modules.Coverage.AST.___compcert_va_composite, ClightPlus.Modules.Coverage.AST.___builtin_unreachable, ClightPlus.Modules.Coverage.AST.___builtin_expect, ClightPlus.Modules.Coverage.AST.___compcert_i64_dtos, ClightPlus.Modules.Coverage.AST.___compcert_i64_dtou, ClightPlus.Modules.Coverage.AST.___compcert_i64_stod, ClightPlus.Modules.Coverage.AST.___compcert_i64_utod, ClightPlus.Modules.Coverage.AST.___compcert_i64_stof, ClightPlus.Modules.Coverage.AST.___compcert_i64_utof, ClightPlus.Modules.Coverage.AST.___compcert_i64_sdiv, ClightPlus.Modules.Coverage.AST.___compcert_i64_udiv, ClightPlus.Modules.Coverage.AST.___compcert_i64_smod, ClightPlus.Modules.Coverage.AST.___compcert_i64_umod, ClightPlus.Modules.Coverage.AST.___compcert_i64_shl, ClightPlus.Modules.Coverage.AST.___compcert_i64_shr, ClightPlus.Modules.Coverage.AST.___compcert_i64_sar, ClightPlus.Modules.Coverage.AST.___compcert_i64_smulh, ClightPlus.Modules.Coverage.AST.___compcert_i64_umulh, ClightPlus.Modules.Coverage.AST.___builtin_fmax, ClightPlus.Modules.Coverage.AST.___builtin_fmin, ClightPlus.Modules.Coverage.AST.___builtin_fmadd, ClightPlus.Modules.Coverage.AST.___builtin_fmsub, ClightPlus.Modules.Coverage.AST.___builtin_fnmadd, ClightPlus.Modules.Coverage.AST.___builtin_fnmsub, ClightPlus.Modules.Coverage.AST.___builtin_read16_reversed, ClightPlus.Modules.Coverage.AST.___builtin_read32_reversed, ClightPlus.Modules.Coverage.AST.___builtin_write16_reversed, ClightPlus.Modules.Coverage.AST.___builtin_write32_reversed, ClightPlus.Modules.Coverage.AST.___builtin_debug, ClightPlus.Modules.Coverage.AST._malloc, ClightPlus.Modules.Coverage.AST._free, ClightPlus.Modules.Coverage.AST._seed, ClightPlus.Modules.Coverage.AST._main, Clightdefs.string_of_ident_of_string]
theorem wf : GEnv.wf (get_genv prog) := by
  unfold GEnv.wf
  rw [genv_eq]
  decide +kernel
theorem types : type_cond (get_genv prog) := by
  unfold type_cond get_genv
  rw [List.forall_iff_forall_mem]
  intro st IN
  obtain ⟨⟨id, gd⟩, _, rfl⟩ := List.mem_map.mp IN
  simp only [Any.upcast_downcast, ne_eq, Option.some_ne_none, not_false_eq_true]
theorem init : mem_init_cond (get_genv prog) (get_genv prog) := by
  refine ⟨types, ?_⟩
  intro name v IN
  unfold get_genv at IN
  obtain ⟨⟨id, gd⟩, IN, EQ⟩ := List.mem_map.mp IN
  have CAST := congrArg (fun x : String × Any.t.{0} =>
    Any.downcast (T := globdef Clight.fundef Ctypes.type) x.2) EQ
  simp only [Any.upcast_downcast, Option.some.injEq] at CAST
  subst gd
  simp only [prog, Clightdefs.mkprogram, List.mem_cons, List.not_mem_nil] at IN
  rcases IN with IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN | IN
  all_goals cases IN
  all_goals simp [ClightPlus.Modules.Coverage.AST.v_seed, Genv.init_data_list_aligned,
    init_data_list_size, init_data_size, Ptrofs.max_unsigned, Ptrofs.wordsize,
    wordMaxUnsigned, wordModulus, Archi.ptr64]
  all_goals decide +kernel
theorem def_0 : env.genv[0]? = some ("__builtin_ais_annot", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_ais_annot" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) (Tcons (tptr tschar) Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_0 : (CEnv.load_genvenv env.genv).id2blk "__builtin_ais_annot" = some 0 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_1 : env.genv[1]? = some ("__builtin_bswap64", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_bswap64" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong Tnil) tulong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_1 : (CEnv.load_genvenv env.genv).id2blk "__builtin_bswap64" = some 1 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_2 : env.genv[2]? = some ("__builtin_bswap", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_bswap" (signature.mk (ClightPlus.Tint :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tuint Tnil) tuint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_2 : (CEnv.load_genvenv env.genv).id2blk "__builtin_bswap" = some 2 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_3 : env.genv[3]? = some ("__builtin_bswap32", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_bswap32" (signature.mk (ClightPlus.Tint :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tuint Tnil) tuint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_3 : (CEnv.load_genvenv env.genv).id2blk "__builtin_bswap32" = some 3 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_4 : env.genv[4]? = some ("__builtin_bswap16", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_bswap16" (signature.mk (ClightPlus.Tint :: []) ClightPlus.Tint16unsigned cc_default)) (Tcons tushort Tnil) tushort cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_4 : (CEnv.load_genvenv env.genv).id2blk "__builtin_bswap16" = some 4 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_5 : env.genv[5]? = some ("__builtin_clz", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_clz" (signature.mk (ClightPlus.Tint :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tuint Tnil) tint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_5 : (CEnv.load_genvenv env.genv).id2blk "__builtin_clz" = some 5 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_6 : env.genv[6]? = some ("__builtin_clzl", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_clzl" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tulong Tnil) tint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_6 : (CEnv.load_genvenv env.genv).id2blk "__builtin_clzl" = some 6 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_7 : env.genv[7]? = some ("__builtin_clzll", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_clzll" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tulong Tnil) tint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_7 : (CEnv.load_genvenv env.genv).id2blk "__builtin_clzll" = some 7 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_8 : env.genv[8]? = some ("__builtin_ctz", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_ctz" (signature.mk (ClightPlus.Tint :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tuint Tnil) tint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_8 : (CEnv.load_genvenv env.genv).id2blk "__builtin_ctz" = some 8 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_9 : env.genv[9]? = some ("__builtin_ctzl", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_ctzl" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tulong Tnil) tint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_9 : (CEnv.load_genvenv env.genv).id2blk "__builtin_ctzl" = some 9 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_10 : env.genv[10]? = some ("__builtin_ctzll", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_ctzll" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tulong Tnil) tint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_10 : (CEnv.load_genvenv env.genv).id2blk "__builtin_ctzll" = some 10 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_11 : env.genv[11]? = some ("__builtin_fabs", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fabs" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble Tnil) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_11 : (CEnv.load_genvenv env.genv).id2blk "__builtin_fabs" = some 11 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_12 : env.genv[12]? = some ("__builtin_fabsf", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fabsf" (signature.mk (ClightPlus.Tsingle :: []) (ClightPlus.Tret ClightPlus.Tsingle) cc_default)) (Tcons tfloat Tnil) tfloat cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_12 : (CEnv.load_genvenv env.genv).id2blk "__builtin_fabsf" = some 12 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_13 : env.genv[13]? = some ("__builtin_fsqrt", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fsqrt" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble Tnil) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_13 : (CEnv.load_genvenv env.genv).id2blk "__builtin_fsqrt" = some 13 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_14 : env.genv[14]? = some ("__builtin_sqrt", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_sqrt" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble Tnil) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_14 : (CEnv.load_genvenv env.genv).id2blk "__builtin_sqrt" = some 14 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_15 : env.genv[15]? = some ("__builtin_memcpy_aligned", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_memcpy_aligned" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])))) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) (Tcons (tptr tvoid) (Tcons tulong (Tcons tulong Tnil)))) tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_15 : (CEnv.load_genvenv env.genv).id2blk "__builtin_memcpy_aligned" = some 15 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_16 : env.genv[16]? = some ("__builtin_sel", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_sel" (signature.mk (ClightPlus.Tint :: []) ClightPlus.Tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) (Tcons tbool Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_16 : (CEnv.load_genvenv env.genv).id2blk "__builtin_sel" = some 16 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_17 : env.genv[17]? = some ("__builtin_annot", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_annot" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) (Tcons (tptr tschar) Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_17 : (CEnv.load_genvenv env.genv).id2blk "__builtin_annot" = some 17 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_18 : env.genv[18]? = some ("__builtin_annot_intval", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_annot_intval" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons (tptr tschar) (Tcons tint Tnil)) tint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_18 : (CEnv.load_genvenv env.genv).id2blk "__builtin_annot_intval" = some 18 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_19 : env.genv[19]? = some ("__builtin_membar", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_membar" (signature.mk [] ClightPlus.Tvoid cc_default)) Tnil tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_19 : (CEnv.load_genvenv env.genv).id2blk "__builtin_membar" = some 19 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_20 : env.genv[20]? = some ("__builtin_va_start", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_va_start" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) Tnil) tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_20 : (CEnv.load_genvenv env.genv).id2blk "__builtin_va_start" = some 20 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_21 : env.genv[21]? = some ("__builtin_va_arg", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_va_arg" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) (Tcons tuint Tnil)) tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_21 : (CEnv.load_genvenv env.genv).id2blk "__builtin_va_arg" = some 21 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_22 : env.genv[22]? = some ("__builtin_va_copy", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_va_copy" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) (Tcons (tptr tvoid) Tnil)) tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_22 : (CEnv.load_genvenv env.genv).id2blk "__builtin_va_copy" = some 22 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_23 : env.genv[23]? = some ("__builtin_va_end", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_va_end" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) Tnil) tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_23 : (CEnv.load_genvenv env.genv).id2blk "__builtin_va_end" = some 23 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_24 : env.genv[24]? = some ("__compcert_va_int32", (((Gfun (Ctypes.fundef.External (EF_external "__compcert_va_int32" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons (tptr tvoid) Tnil) tuint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_24 : (CEnv.load_genvenv env.genv).id2blk "__compcert_va_int32" = some 24 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_25 : env.genv[25]? = some ("__compcert_va_int64", (((Gfun (Ctypes.fundef.External (EF_external "__compcert_va_int64" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons (tptr tvoid) Tnil) tulong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_25 : (CEnv.load_genvenv env.genv).id2blk "__compcert_va_int64" = some 25 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_26 : env.genv[26]? = some ("__compcert_va_float64", (((Gfun (Ctypes.fundef.External (EF_external "__compcert_va_float64" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons (tptr tvoid) Tnil) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_26 : (CEnv.load_genvenv env.genv).id2blk "__compcert_va_float64" = some 26 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_27 : env.genv[27]? = some ("__compcert_va_composite", (((Gfun (Ctypes.fundef.External (EF_external "__compcert_va_composite" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons (tptr tvoid) (Tcons tulong Tnil)) (tptr tvoid) cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_27 : (CEnv.load_genvenv env.genv).id2blk "__compcert_va_composite" = some 27 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_28 : env.genv[28]? = some ("__builtin_unreachable", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_unreachable" (signature.mk [] ClightPlus.Tvoid cc_default)) Tnil tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_28 : (CEnv.load_genvenv env.genv).id2blk "__builtin_unreachable" = some 28 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_29 : env.genv[29]? = some ("__builtin_expect", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_expect" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_29 : (CEnv.load_genvenv env.genv).id2blk "__builtin_expect" = some 29 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_30 : env.genv[30]? = some ("__compcert_i64_dtos", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_dtos" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tdouble Tnil) tlong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_30 : (CEnv.load_genvenv env.genv).id2blk "__compcert_i64_dtos" = some 30 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_31 : env.genv[31]? = some ("__compcert_i64_dtou", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_dtou" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tdouble Tnil) tulong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_31 : (CEnv.load_genvenv env.genv).id2blk "__compcert_i64_dtou" = some 31 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_32 : env.genv[32]? = some ("__compcert_i64_stod", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_stod" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tlong Tnil) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_32 : (CEnv.load_genvenv env.genv).id2blk "__compcert_i64_stod" = some 32 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_33 : env.genv[33]? = some ("__compcert_i64_utod", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_utod" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tulong Tnil) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_33 : (CEnv.load_genvenv env.genv).id2blk "__compcert_i64_utod" = some 33 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_34 : env.genv[34]? = some ("__compcert_i64_stof", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_stof" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tsingle) cc_default)) (Tcons tlong Tnil) tfloat cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_34 : (CEnv.load_genvenv env.genv).id2blk "__compcert_i64_stof" = some 34 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_35 : env.genv[35]? = some ("__compcert_i64_utof", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_utof" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tsingle) cc_default)) (Tcons tulong Tnil) tfloat cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_35 : (CEnv.load_genvenv env.genv).id2blk "__compcert_i64_utof" = some 35 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_36 : env.genv[36]? = some ("__compcert_i64_sdiv", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_sdiv" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_36 : (CEnv.load_genvenv env.genv).id2blk "__compcert_i64_sdiv" = some 36 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_37 : env.genv[37]? = some ("__compcert_i64_udiv", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_udiv" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong (Tcons tulong Tnil)) tulong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_37 : (CEnv.load_genvenv env.genv).id2blk "__compcert_i64_udiv" = some 37 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_38 : env.genv[38]? = some ("__compcert_i64_smod", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_smod" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_38 : (CEnv.load_genvenv env.genv).id2blk "__compcert_i64_smod" = some 38 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_39 : env.genv[39]? = some ("__compcert_i64_umod", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_umod" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong (Tcons tulong Tnil)) tulong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_39 : (CEnv.load_genvenv env.genv).id2blk "__compcert_i64_umod" = some 39 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_40 : env.genv[40]? = some ("__compcert_i64_shl", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_shl" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tint Tnil)) tlong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_40 : (CEnv.load_genvenv env.genv).id2blk "__compcert_i64_shl" = some 40 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_41 : env.genv[41]? = some ("__compcert_i64_shr", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_shr" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong (Tcons tint Tnil)) tulong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_41 : (CEnv.load_genvenv env.genv).id2blk "__compcert_i64_shr" = some 41 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_42 : env.genv[42]? = some ("__compcert_i64_sar", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_sar" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tint Tnil)) tlong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_42 : (CEnv.load_genvenv env.genv).id2blk "__compcert_i64_sar" = some 42 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_43 : env.genv[43]? = some ("__compcert_i64_smulh", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_smulh" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_43 : (CEnv.load_genvenv env.genv).id2blk "__compcert_i64_smulh" = some 43 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_44 : env.genv[44]? = some ("__compcert_i64_umulh", (((Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_umulh" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong (Tcons tulong Tnil)) tulong cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_44 : (CEnv.load_genvenv env.genv).id2blk "__compcert_i64_umulh" = some 44 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_45 : env.genv[45]? = some ("__builtin_fmax", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fmax" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: [])) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble Tnil)) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_45 : (CEnv.load_genvenv env.genv).id2blk "__builtin_fmax" = some 45 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_46 : env.genv[46]? = some ("__builtin_fmin", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fmin" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: [])) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble Tnil)) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_46 : (CEnv.load_genvenv env.genv).id2blk "__builtin_fmin" = some 46 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_47 : env.genv[47]? = some ("__builtin_fmadd", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fmadd" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: []))) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_47 : (CEnv.load_genvenv env.genv).id2blk "__builtin_fmadd" = some 47 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_48 : env.genv[48]? = some ("__builtin_fmsub", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fmsub" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: []))) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_48 : (CEnv.load_genvenv env.genv).id2blk "__builtin_fmsub" = some 48 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_49 : env.genv[49]? = some ("__builtin_fnmadd", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fnmadd" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: []))) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_49 : (CEnv.load_genvenv env.genv).id2blk "__builtin_fnmadd" = some 49 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_50 : env.genv[50]? = some ("__builtin_fnmsub", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fnmsub" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: []))) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_50 : (CEnv.load_genvenv env.genv).id2blk "__builtin_fnmsub" = some 50 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_51 : env.genv[51]? = some ("__builtin_read16_reversed", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_read16_reversed" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tint16unsigned cc_default)) (Tcons (tptr tushort) Tnil) tushort cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_51 : (CEnv.load_genvenv env.genv).id2blk "__builtin_read16_reversed" = some 51 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_52 : env.genv[52]? = some ("__builtin_read32_reversed", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_read32_reversed" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons (tptr tuint) Tnil) tuint cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_52 : (CEnv.load_genvenv env.genv).id2blk "__builtin_read32_reversed" = some 52 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_53 : env.genv[53]? = some ("__builtin_write16_reversed", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_write16_reversed" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) ClightPlus.Tvoid cc_default)) (Tcons (tptr tushort) (Tcons tushort Tnil)) tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_53 : (CEnv.load_genvenv env.genv).id2blk "__builtin_write16_reversed" = some 53 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_54 : env.genv[54]? = some ("__builtin_write32_reversed", (((Gfun (Ctypes.fundef.External (EF_builtin "__builtin_write32_reversed" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) ClightPlus.Tvoid cc_default)) (Tcons (tptr tuint) (Tcons tuint Tnil)) tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_54 : (CEnv.load_genvenv env.genv).id2blk "__builtin_write32_reversed" = some 54 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_55 : env.genv[55]? = some ("__builtin_debug", (((Gfun (Ctypes.fundef.External (EF_external "__builtin_debug" (signature.mk (ClightPlus.Tint :: []) ClightPlus.Tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) (Tcons tint Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_55 : (CEnv.load_genvenv env.genv).id2blk "__builtin_debug" = some 55 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_56 : env.genv[56]? = some ("malloc", (((Gfun (Ctypes.fundef.External EF_malloc (Tcons tulong Tnil) (tptr tvoid) cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_56 : (CEnv.load_genvenv env.genv).id2blk "malloc" = some 56 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_57 : env.genv[57]? = some ("free", (((Gfun (Ctypes.fundef.External EF_free (Tcons (tptr tvoid) Tnil) tvoid cc_default)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_57 : (CEnv.load_genvenv env.genv).id2blk "free" = some 57 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_58 : env.genv[58]? = some ("seed", (((Gvar ClightPlus.Modules.Coverage.AST.v_seed) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_58 : (CEnv.load_genvenv env.genv).id2blk "seed" = some 58 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem def_59 : env.genv[59]? = some ("main", (((Gfun (Ctypes.fundef.Internal ClightPlus.Modules.Coverage.AST.f_main)) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  change (get_genv prog)[_]? = _
  rw [genv_eq]
  rfl
theorem id_59 : (CEnv.load_genvenv env.genv).id2blk "main" = some 59 := by
  change (CEnv.load_genvenv (get_genv prog)).id2blk _ = _
  simp [genv_eq, CEnv.load_genvenv, find_idx_red]
theorem requirements_m0 : ClightPlus.Modules.Coverage.Facts.Requirements env := by
  exact ⟨wf,
    (LinkLib.get_ce_link_list_incl sources ClightPlus.Modules.Coverage.AST.prog prog (rfl) linked),
    (LinkLib.get_public_link_list_incl sources ClightPlus.Modules.Coverage.AST.prog prog (rfl) linked),
    ⟨0, (Ctypes.fundef.External (EF_builtin "__builtin_ais_annot" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) (Tcons (tptr tschar) Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false }), id_0, def_0, rfl⟩,
    ⟨1, (Ctypes.fundef.External (EF_builtin "__builtin_bswap64" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong Tnil) tulong cc_default), id_1, def_1, rfl⟩,
    ⟨2, (Ctypes.fundef.External (EF_builtin "__builtin_bswap" (signature.mk (ClightPlus.Tint :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tuint Tnil) tuint cc_default), id_2, def_2, rfl⟩,
    ⟨3, (Ctypes.fundef.External (EF_builtin "__builtin_bswap32" (signature.mk (ClightPlus.Tint :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tuint Tnil) tuint cc_default), id_3, def_3, rfl⟩,
    ⟨4, (Ctypes.fundef.External (EF_builtin "__builtin_bswap16" (signature.mk (ClightPlus.Tint :: []) ClightPlus.Tint16unsigned cc_default)) (Tcons tushort Tnil) tushort cc_default), id_4, def_4, rfl⟩,
    ⟨5, (Ctypes.fundef.External (EF_builtin "__builtin_clz" (signature.mk (ClightPlus.Tint :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tuint Tnil) tint cc_default), id_5, def_5, rfl⟩,
    ⟨6, (Ctypes.fundef.External (EF_builtin "__builtin_clzl" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tulong Tnil) tint cc_default), id_6, def_6, rfl⟩,
    ⟨7, (Ctypes.fundef.External (EF_builtin "__builtin_clzll" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tulong Tnil) tint cc_default), id_7, def_7, rfl⟩,
    ⟨8, (Ctypes.fundef.External (EF_builtin "__builtin_ctz" (signature.mk (ClightPlus.Tint :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tuint Tnil) tint cc_default), id_8, def_8, rfl⟩,
    ⟨9, (Ctypes.fundef.External (EF_builtin "__builtin_ctzl" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tulong Tnil) tint cc_default), id_9, def_9, rfl⟩,
    ⟨10, (Ctypes.fundef.External (EF_builtin "__builtin_ctzll" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons tulong Tnil) tint cc_default), id_10, def_10, rfl⟩,
    ⟨11, (Ctypes.fundef.External (EF_builtin "__builtin_fabs" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble Tnil) tdouble cc_default), id_11, def_11, rfl⟩,
    ⟨12, (Ctypes.fundef.External (EF_builtin "__builtin_fabsf" (signature.mk (ClightPlus.Tsingle :: []) (ClightPlus.Tret ClightPlus.Tsingle) cc_default)) (Tcons tfloat Tnil) tfloat cc_default), id_12, def_12, rfl⟩,
    ⟨13, (Ctypes.fundef.External (EF_builtin "__builtin_fsqrt" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble Tnil) tdouble cc_default), id_13, def_13, rfl⟩,
    ⟨14, (Ctypes.fundef.External (EF_builtin "__builtin_sqrt" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble Tnil) tdouble cc_default), id_14, def_14, rfl⟩,
    ⟨15, (Ctypes.fundef.External (EF_builtin "__builtin_memcpy_aligned" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])))) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) (Tcons (tptr tvoid) (Tcons tulong (Tcons tulong Tnil)))) tvoid cc_default), id_15, def_15, rfl⟩,
    ⟨16, (Ctypes.fundef.External (EF_builtin "__builtin_sel" (signature.mk (ClightPlus.Tint :: []) ClightPlus.Tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) (Tcons tbool Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false }), id_16, def_16, rfl⟩,
    ⟨17, (Ctypes.fundef.External (EF_builtin "__builtin_annot" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) (Tcons (tptr tschar) Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false }), id_17, def_17, rfl⟩,
    ⟨18, (Ctypes.fundef.External (EF_builtin "__builtin_annot_intval" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons (tptr tschar) (Tcons tint Tnil)) tint cc_default), id_18, def_18, rfl⟩,
    ⟨19, (Ctypes.fundef.External (EF_builtin "__builtin_membar" (signature.mk [] ClightPlus.Tvoid cc_default)) Tnil tvoid cc_default), id_19, def_19, rfl⟩,
    ⟨20, (Ctypes.fundef.External (EF_builtin "__builtin_va_start" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) Tnil) tvoid cc_default), id_20, def_20, rfl⟩,
    ⟨21, (Ctypes.fundef.External (EF_builtin "__builtin_va_arg" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) (Tcons tuint Tnil)) tvoid cc_default), id_21, def_21, rfl⟩,
    ⟨22, (Ctypes.fundef.External (EF_builtin "__builtin_va_copy" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) (Tcons (tptr tvoid) Tnil)) tvoid cc_default), id_22, def_22, rfl⟩,
    ⟨23, (Ctypes.fundef.External (EF_builtin "__builtin_va_end" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tvoid cc_default)) (Tcons (tptr tvoid) Tnil) tvoid cc_default), id_23, def_23, rfl⟩,
    ⟨24, (Ctypes.fundef.External (EF_external "__compcert_va_int32" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons (tptr tvoid) Tnil) tuint cc_default), id_24, def_24, rfl⟩,
    ⟨25, (Ctypes.fundef.External (EF_external "__compcert_va_int64" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons (tptr tvoid) Tnil) tulong cc_default), id_25, def_25, rfl⟩,
    ⟨26, (Ctypes.fundef.External (EF_external "__compcert_va_float64" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons (tptr tvoid) Tnil) tdouble cc_default), id_26, def_26, rfl⟩,
    ⟨27, (Ctypes.fundef.External (EF_external "__compcert_va_composite" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons (tptr tvoid) (Tcons tulong Tnil)) (tptr tvoid) cc_default), id_27, def_27, rfl⟩,
    ⟨28, (Ctypes.fundef.External (EF_builtin "__builtin_unreachable" (signature.mk [] ClightPlus.Tvoid cc_default)) Tnil tvoid cc_default), id_28, def_28, rfl⟩,
    ⟨29, (Ctypes.fundef.External (EF_builtin "__builtin_expect" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong cc_default), id_29, def_29, rfl⟩,
    ⟨30, (Ctypes.fundef.External (EF_runtime "__compcert_i64_dtos" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tdouble Tnil) tlong cc_default), id_30, def_30, rfl⟩,
    ⟨31, (Ctypes.fundef.External (EF_runtime "__compcert_i64_dtou" (signature.mk (ClightPlus.Tfloat :: []) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tdouble Tnil) tulong cc_default), id_31, def_31, rfl⟩,
    ⟨32, (Ctypes.fundef.External (EF_runtime "__compcert_i64_stod" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tlong Tnil) tdouble cc_default), id_32, def_32, rfl⟩,
    ⟨33, (Ctypes.fundef.External (EF_runtime "__compcert_i64_utod" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tulong Tnil) tdouble cc_default), id_33, def_33, rfl⟩,
    ⟨34, (Ctypes.fundef.External (EF_runtime "__compcert_i64_stof" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tsingle) cc_default)) (Tcons tlong Tnil) tfloat cc_default), id_34, def_34, rfl⟩,
    ⟨35, (Ctypes.fundef.External (EF_runtime "__compcert_i64_utof" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tsingle) cc_default)) (Tcons tulong Tnil) tfloat cc_default), id_35, def_35, rfl⟩,
    ⟨36, (Ctypes.fundef.External (EF_runtime "__compcert_i64_sdiv" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong cc_default), id_36, def_36, rfl⟩,
    ⟨37, (Ctypes.fundef.External (EF_runtime "__compcert_i64_udiv" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong (Tcons tulong Tnil)) tulong cc_default), id_37, def_37, rfl⟩,
    ⟨38, (Ctypes.fundef.External (EF_runtime "__compcert_i64_smod" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong cc_default), id_38, def_38, rfl⟩,
    ⟨39, (Ctypes.fundef.External (EF_runtime "__compcert_i64_umod" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong (Tcons tulong Tnil)) tulong cc_default), id_39, def_39, rfl⟩,
    ⟨40, (Ctypes.fundef.External (EF_runtime "__compcert_i64_shl" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tint Tnil)) tlong cc_default), id_40, def_40, rfl⟩,
    ⟨41, (Ctypes.fundef.External (EF_runtime "__compcert_i64_shr" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong (Tcons tint Tnil)) tulong cc_default), id_41, def_41, rfl⟩,
    ⟨42, (Ctypes.fundef.External (EF_runtime "__compcert_i64_sar" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tint Tnil)) tlong cc_default), id_42, def_42, rfl⟩,
    ⟨43, (Ctypes.fundef.External (EF_runtime "__compcert_i64_smulh" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong cc_default), id_43, def_43, rfl⟩,
    ⟨44, (Ctypes.fundef.External (EF_runtime "__compcert_i64_umulh" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tlong :: [])) (ClightPlus.Tret ClightPlus.Tlong) cc_default)) (Tcons tulong (Tcons tulong Tnil)) tulong cc_default), id_44, def_44, rfl⟩,
    ⟨45, (Ctypes.fundef.External (EF_builtin "__builtin_fmax" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: [])) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble Tnil)) tdouble cc_default), id_45, def_45, rfl⟩,
    ⟨46, (Ctypes.fundef.External (EF_builtin "__builtin_fmin" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: [])) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble Tnil)) tdouble cc_default), id_46, def_46, rfl⟩,
    ⟨47, (Ctypes.fundef.External (EF_builtin "__builtin_fmadd" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: []))) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble cc_default), id_47, def_47, rfl⟩,
    ⟨48, (Ctypes.fundef.External (EF_builtin "__builtin_fmsub" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: []))) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble cc_default), id_48, def_48, rfl⟩,
    ⟨49, (Ctypes.fundef.External (EF_builtin "__builtin_fnmadd" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: []))) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble cc_default), id_49, def_49, rfl⟩,
    ⟨50, (Ctypes.fundef.External (EF_builtin "__builtin_fnmsub" (signature.mk (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: (ClightPlus.Tfloat :: []))) (ClightPlus.Tret ClightPlus.Tfloat) cc_default)) (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble cc_default), id_50, def_50, rfl⟩,
    ⟨51, (Ctypes.fundef.External (EF_builtin "__builtin_read16_reversed" (signature.mk (ClightPlus.Tlong :: []) ClightPlus.Tint16unsigned cc_default)) (Tcons (tptr tushort) Tnil) tushort cc_default), id_51, def_51, rfl⟩,
    ⟨52, (Ctypes.fundef.External (EF_builtin "__builtin_read32_reversed" (signature.mk (ClightPlus.Tlong :: []) (ClightPlus.Tret ClightPlus.Tint) cc_default)) (Tcons (tptr tuint) Tnil) tuint cc_default), id_52, def_52, rfl⟩,
    ⟨53, (Ctypes.fundef.External (EF_builtin "__builtin_write16_reversed" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) ClightPlus.Tvoid cc_default)) (Tcons (tptr tushort) (Tcons tushort Tnil)) tvoid cc_default), id_53, def_53, rfl⟩,
    ⟨54, (Ctypes.fundef.External (EF_builtin "__builtin_write32_reversed" (signature.mk (ClightPlus.Tlong :: (ClightPlus.Tint :: [])) ClightPlus.Tvoid cc_default)) (Tcons (tptr tuint) (Tcons tuint Tnil)) tvoid cc_default), id_54, def_54, rfl⟩,
    ⟨55, (Ctypes.fundef.External (EF_external "__builtin_debug" (signature.mk (ClightPlus.Tint :: []) ClightPlus.Tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false })) (Tcons tint Tnil) tvoid { cc_vararg := (some 1), cc_unproto := false, cc_structret := false }), id_55, def_55, rfl⟩,
    ⟨56, (Ctypes.fundef.External EF_malloc (Tcons tulong Tnil) (tptr tvoid) cc_default), id_56, def_56, rfl⟩,
    ⟨57, (Ctypes.fundef.External EF_free (Tcons (tptr tvoid) Tnil) tvoid cc_default), id_57, def_57, rfl⟩,
    ⟨58, ClightPlus.Modules.Coverage.AST.v_seed, id_58, def_58, rfl⟩,
    List.mem_of_getElem? def_58,
    ⟨59, ClightPlus.Modules.Coverage.AST.f_main, id_59, def_59, rfl⟩,
    List.mem_of_getElem? def_59⟩
theorem main_symbol : Clightdefs.string_of_ident prog.prog_main = "main" := by
  simp [prog, Clightdefs.mkprogram, ClightPlus.Modules.Coverage.AST._main, Clightdefs.string_of_ident_of_string]
theorem main_type : Clight.type_of_function ClightPlus.Modules.Coverage.AST.f_main = Ctypes.Tfunction Ctypes.Tnil Ctypes.type_int32s cc_default := rfl
theorem input (args : Startup.arguments) : InitI.main_input prog args (get_genv prog) = some .Legacy := by
  apply InitI.main_input_legacy prog args (get_genv prog) 59 ClightPlus.Modules.Coverage.AST.f_main
  · exact id_59
  · exact def_59
  · exact main_type
end ClightPlus.Assemblies.Coverage
