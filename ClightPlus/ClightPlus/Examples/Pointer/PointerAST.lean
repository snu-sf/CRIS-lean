module
public import ClightPlus.CompCert.Clightdefs
@[expose] public section
namespace ClightPlus.Pointer.AST
open Ctypes Cop Clight Clightdefs
set_option linter.style.nameCheck false
local notation "mksignature" => signature.mk
-- Direct translation of the pinned normalized PointerAST.v, including all externals.
def ___builtin_ais_annot : ident := Clightdefs.ident_of_string "__builtin_ais_annot"
def ___builtin_annot : ident := Clightdefs.ident_of_string "__builtin_annot"
def ___builtin_annot_intval : ident := Clightdefs.ident_of_string "__builtin_annot_intval"
def ___builtin_bswap : ident := Clightdefs.ident_of_string "__builtin_bswap"
def ___builtin_bswap16 : ident := Clightdefs.ident_of_string "__builtin_bswap16"
def ___builtin_bswap32 : ident := Clightdefs.ident_of_string "__builtin_bswap32"
def ___builtin_bswap64 : ident := Clightdefs.ident_of_string "__builtin_bswap64"
def ___builtin_clz : ident := Clightdefs.ident_of_string "__builtin_clz"
def ___builtin_clzl : ident := Clightdefs.ident_of_string "__builtin_clzl"
def ___builtin_clzll : ident := Clightdefs.ident_of_string "__builtin_clzll"
def ___builtin_ctz : ident := Clightdefs.ident_of_string "__builtin_ctz"
def ___builtin_ctzl : ident := Clightdefs.ident_of_string "__builtin_ctzl"
def ___builtin_ctzll : ident := Clightdefs.ident_of_string "__builtin_ctzll"
def ___builtin_debug : ident := Clightdefs.ident_of_string "__builtin_debug"
def ___builtin_expect : ident := Clightdefs.ident_of_string "__builtin_expect"
def ___builtin_fabs : ident := Clightdefs.ident_of_string "__builtin_fabs"
def ___builtin_fabsf : ident := Clightdefs.ident_of_string "__builtin_fabsf"
def ___builtin_fmadd : ident := Clightdefs.ident_of_string "__builtin_fmadd"
def ___builtin_fmax : ident := Clightdefs.ident_of_string "__builtin_fmax"
def ___builtin_fmin : ident := Clightdefs.ident_of_string "__builtin_fmin"
def ___builtin_fmsub : ident := Clightdefs.ident_of_string "__builtin_fmsub"
def ___builtin_fnmadd : ident := Clightdefs.ident_of_string "__builtin_fnmadd"
def ___builtin_fnmsub : ident := Clightdefs.ident_of_string "__builtin_fnmsub"
def ___builtin_fsqrt : ident := Clightdefs.ident_of_string "__builtin_fsqrt"
def ___builtin_membar : ident := Clightdefs.ident_of_string "__builtin_membar"
def ___builtin_memcpy_aligned : ident := Clightdefs.ident_of_string "__builtin_memcpy_aligned"
def ___builtin_read16_reversed : ident := Clightdefs.ident_of_string "__builtin_read16_reversed"
def ___builtin_read32_reversed : ident := Clightdefs.ident_of_string "__builtin_read32_reversed"
def ___builtin_sel : ident := Clightdefs.ident_of_string "__builtin_sel"
def ___builtin_sqrt : ident := Clightdefs.ident_of_string "__builtin_sqrt"
def ___builtin_unreachable : ident := Clightdefs.ident_of_string "__builtin_unreachable"
def ___builtin_va_arg : ident := Clightdefs.ident_of_string "__builtin_va_arg"
def ___builtin_va_copy : ident := Clightdefs.ident_of_string "__builtin_va_copy"
def ___builtin_va_end : ident := Clightdefs.ident_of_string "__builtin_va_end"
def ___builtin_va_start : ident := Clightdefs.ident_of_string "__builtin_va_start"
def ___builtin_write16_reversed : ident := Clightdefs.ident_of_string "__builtin_write16_reversed"
def ___builtin_write32_reversed : ident := Clightdefs.ident_of_string "__builtin_write32_reversed"
def ___compcert_i64_dtos : ident := Clightdefs.ident_of_string "__compcert_i64_dtos"
def ___compcert_i64_dtou : ident := Clightdefs.ident_of_string "__compcert_i64_dtou"
def ___compcert_i64_sar : ident := Clightdefs.ident_of_string "__compcert_i64_sar"
def ___compcert_i64_sdiv : ident := Clightdefs.ident_of_string "__compcert_i64_sdiv"
def ___compcert_i64_shl : ident := Clightdefs.ident_of_string "__compcert_i64_shl"
def ___compcert_i64_shr : ident := Clightdefs.ident_of_string "__compcert_i64_shr"
def ___compcert_i64_smod : ident := Clightdefs.ident_of_string "__compcert_i64_smod"
def ___compcert_i64_smulh : ident := Clightdefs.ident_of_string "__compcert_i64_smulh"
def ___compcert_i64_stod : ident := Clightdefs.ident_of_string "__compcert_i64_stod"
def ___compcert_i64_stof : ident := Clightdefs.ident_of_string "__compcert_i64_stof"
def ___compcert_i64_udiv : ident := Clightdefs.ident_of_string "__compcert_i64_udiv"
def ___compcert_i64_umod : ident := Clightdefs.ident_of_string "__compcert_i64_umod"
def ___compcert_i64_umulh : ident := Clightdefs.ident_of_string "__compcert_i64_umulh"
def ___compcert_i64_utod : ident := Clightdefs.ident_of_string "__compcert_i64_utod"
def ___compcert_i64_utof : ident := Clightdefs.ident_of_string "__compcert_i64_utof"
def ___compcert_va_composite : ident := Clightdefs.ident_of_string "__compcert_va_composite"
def ___compcert_va_float64 : ident := Clightdefs.ident_of_string "__compcert_va_float64"
def ___compcert_va_int32 : ident := Clightdefs.ident_of_string "__compcert_va_int32"
def ___compcert_va_int64 : ident := Clightdefs.ident_of_string "__compcert_va_int64"

def _bump : ident := ident_of_string "bump"
def _main : ident := ident_of_string "main"
def _p : ident := ident_of_string "p"
def _value : ident := ident_of_string "value"
def _t'1 : ident := 128
def f_bump : Clight.function := {
  fn_return := tvoid,
  fn_callconv := cc_default,
  fn_params := ((_p, (tptr tint)) :: []),
  fn_vars := [],
  fn_temps := ((_t'1, tint) :: []),
  fn_body :=
(Ssequence
  (Sset _t'1 (Ederef (Etempvar _p (tptr tint)) tint))
  (Sassign (Ederef (Etempvar _p (tptr tint)) tint)
    (Ebinop Oadd (Etempvar _t'1 tint) (Econst_int (Int.repr 1) tint) tint)))
}

def f_main : Clight.function := {
  fn_return := tint,
  fn_callconv := cc_default,
  fn_params := [],
  fn_vars := ((_value, tint) :: []),
  fn_temps := ((_t'1, tint) :: []),
  fn_body :=
(Ssequence
  (Ssequence
    (Sassign (Evar _value tint) (Econst_int (Int.repr 0) tint))
    (Ssequence
      (Scall none
        (Evar _bump (Tfunction (Tcons (tptr tint) Tnil) tvoid cc_default))
        ((Eaddrof (Evar _value tint) (tptr tint)) :: []))
      (Ssequence
        (Sset _t'1 (Evar _value tint))
        (Sreturn (some (Etempvar _t'1 tint))))))
  (Sreturn (some (Econst_int (Int.repr 0) tint))))
}


def composites : List composite_definition := []
def global_definitions : List (ident × globdef Clight.fundef Ctypes.type) :=
((___builtin_ais_annot,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_ais_annot"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.rettype.Tvoid
                     { cc_vararg := some 1, cc_unproto := false, cc_structret := false }))
     (Tcons (tptr tschar) Tnil) tvoid
     { cc_vararg := some 1, cc_unproto := false, cc_structret := false })) ::
 (___builtin_bswap64,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_bswap64"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tlong cc_default))
     (Tcons tulong Tnil) tulong cc_default)) ::
 (___builtin_bswap,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_bswap"
                   (mksignature (ClightPlus.typ.Tint :: []) ClightPlus.typ.Tint cc_default))
     (Tcons tuint Tnil) tuint cc_default)) ::
 (___builtin_bswap32,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_bswap32"
                   (mksignature (ClightPlus.typ.Tint :: []) ClightPlus.typ.Tint cc_default))
     (Tcons tuint Tnil) tuint cc_default)) ::
 (___builtin_bswap16,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_bswap16"
                   (mksignature (ClightPlus.typ.Tint :: []) ClightPlus.rettype.Tint16unsigned
                     cc_default)) (Tcons tushort Tnil) tushort cc_default)) ::
 (___builtin_clz,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_clz"
                   (mksignature (ClightPlus.typ.Tint :: []) ClightPlus.typ.Tint cc_default))
     (Tcons tuint Tnil) tint cc_default)) ::
 (___builtin_clzl,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_clzl"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tint cc_default))
     (Tcons tulong Tnil) tint cc_default)) ::
 (___builtin_clzll,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_clzll"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tint cc_default))
     (Tcons tulong Tnil) tint cc_default)) ::
 (___builtin_ctz,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_ctz"
                   (mksignature (ClightPlus.typ.Tint :: []) ClightPlus.typ.Tint cc_default))
     (Tcons tuint Tnil) tint cc_default)) ::
 (___builtin_ctzl,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_ctzl"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tint cc_default))
     (Tcons tulong Tnil) tint cc_default)) ::
 (___builtin_ctzll,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_ctzll"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tint cc_default))
     (Tcons tulong Tnil) tint cc_default)) ::
 (___builtin_fabs,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fabs"
                   (mksignature (ClightPlus.typ.Tfloat :: []) ClightPlus.typ.Tfloat cc_default))
     (Tcons tdouble Tnil) tdouble cc_default)) ::
 (___builtin_fabsf,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fabsf"
                   (mksignature (ClightPlus.typ.Tsingle :: []) ClightPlus.typ.Tsingle cc_default))
     (Tcons tfloat Tnil) tfloat cc_default)) ::
 (___builtin_fsqrt,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fsqrt"
                   (mksignature (ClightPlus.typ.Tfloat :: []) ClightPlus.typ.Tfloat cc_default))
     (Tcons tdouble Tnil) tdouble cc_default)) ::
 (___builtin_sqrt,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_sqrt"
                   (mksignature (ClightPlus.typ.Tfloat :: []) ClightPlus.typ.Tfloat cc_default))
     (Tcons tdouble Tnil) tdouble cc_default)) ::
 (___builtin_memcpy_aligned,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_memcpy_aligned"
                   (mksignature
                     (ClightPlus.typ.Tlong :: ClightPlus.typ.Tlong :: ClightPlus.typ.Tlong :: ClightPlus.typ.Tlong ::
                      []) ClightPlus.rettype.Tvoid cc_default))
     (Tcons (tptr tvoid)
       (Tcons (tptr tvoid) (Tcons tulong (Tcons tulong Tnil)))) tvoid
     cc_default)) ::
 (___builtin_sel,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_sel"
                   (mksignature (ClightPlus.typ.Tint :: []) ClightPlus.rettype.Tvoid
                     { cc_vararg := some 1, cc_unproto := false, cc_structret := false }))
     (Tcons tbool Tnil) tvoid
     { cc_vararg := some 1, cc_unproto := false, cc_structret := false })) ::
 (___builtin_annot,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_annot"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.rettype.Tvoid
                     { cc_vararg := some 1, cc_unproto := false, cc_structret := false }))
     (Tcons (tptr tschar) Tnil) tvoid
     { cc_vararg := some 1, cc_unproto := false, cc_structret := false })) ::
 (___builtin_annot_intval,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_annot_intval"
                   (mksignature (ClightPlus.typ.Tlong :: ClightPlus.typ.Tint :: []) ClightPlus.typ.Tint
                     cc_default)) (Tcons (tptr tschar) (Tcons tint Tnil))
     tint cc_default)) ::
 (___builtin_membar,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_membar"
                   (mksignature [] ClightPlus.rettype.Tvoid cc_default)) Tnil tvoid
     cc_default)) ::
 (___builtin_va_start,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_va_start"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.rettype.Tvoid cc_default))
     (Tcons (tptr tvoid) Tnil) tvoid cc_default)) ::
 (___builtin_va_arg,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_va_arg"
                   (mksignature (ClightPlus.typ.Tlong :: ClightPlus.typ.Tint :: []) ClightPlus.rettype.Tvoid
                     cc_default)) (Tcons (tptr tvoid) (Tcons tuint Tnil))
     tvoid cc_default)) ::
 (___builtin_va_copy,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_va_copy"
                   (mksignature (ClightPlus.typ.Tlong :: ClightPlus.typ.Tlong :: []) ClightPlus.rettype.Tvoid
                     cc_default))
     (Tcons (tptr tvoid) (Tcons (tptr tvoid) Tnil)) tvoid cc_default)) ::
 (___builtin_va_end,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_va_end"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.rettype.Tvoid cc_default))
     (Tcons (tptr tvoid) Tnil) tvoid cc_default)) ::
 (___compcert_va_int32,
   Gfun (Ctypes.fundef.External (EF_external "__compcert_va_int32"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tint cc_default))
     (Tcons (tptr tvoid) Tnil) tuint cc_default)) ::
 (___compcert_va_int64,
   Gfun (Ctypes.fundef.External (EF_external "__compcert_va_int64"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tlong cc_default))
     (Tcons (tptr tvoid) Tnil) tulong cc_default)) ::
 (___compcert_va_float64,
   Gfun (Ctypes.fundef.External (EF_external "__compcert_va_float64"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tfloat cc_default))
     (Tcons (tptr tvoid) Tnil) tdouble cc_default)) ::
 (___compcert_va_composite,
   Gfun (Ctypes.fundef.External (EF_external "__compcert_va_composite"
                   (mksignature (ClightPlus.typ.Tlong :: ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tlong
                     cc_default)) (Tcons (tptr tvoid) (Tcons tulong Tnil))
     (tptr tvoid) cc_default)) ::
 (___builtin_unreachable,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_unreachable"
                   (mksignature [] ClightPlus.rettype.Tvoid cc_default)) Tnil tvoid
     cc_default)) ::
 (___builtin_expect,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_expect"
                   (mksignature (ClightPlus.typ.Tlong :: ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tlong
                     cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong
     cc_default)) ::
 (___compcert_i64_dtos,
   Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_dtos"
                   (mksignature (ClightPlus.typ.Tfloat :: []) ClightPlus.typ.Tlong cc_default))
     (Tcons tdouble Tnil) tlong cc_default)) ::
 (___compcert_i64_dtou,
   Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_dtou"
                   (mksignature (ClightPlus.typ.Tfloat :: []) ClightPlus.typ.Tlong cc_default))
     (Tcons tdouble Tnil) tulong cc_default)) ::
 (___compcert_i64_stod,
   Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_stod"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tfloat cc_default))
     (Tcons tlong Tnil) tdouble cc_default)) ::
 (___compcert_i64_utod,
   Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_utod"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tfloat cc_default))
     (Tcons tulong Tnil) tdouble cc_default)) ::
 (___compcert_i64_stof,
   Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_stof"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tsingle cc_default))
     (Tcons tlong Tnil) tfloat cc_default)) ::
 (___compcert_i64_utof,
   Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_utof"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tsingle cc_default))
     (Tcons tulong Tnil) tfloat cc_default)) ::
 (___compcert_i64_sdiv,
   Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_sdiv"
                   (mksignature (ClightPlus.typ.Tlong :: ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tlong
                     cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong
     cc_default)) ::
 (___compcert_i64_udiv,
   Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_udiv"
                   (mksignature (ClightPlus.typ.Tlong :: ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tlong
                     cc_default)) (Tcons tulong (Tcons tulong Tnil)) tulong
     cc_default)) ::
 (___compcert_i64_smod,
   Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_smod"
                   (mksignature (ClightPlus.typ.Tlong :: ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tlong
                     cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong
     cc_default)) ::
 (___compcert_i64_umod,
   Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_umod"
                   (mksignature (ClightPlus.typ.Tlong :: ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tlong
                     cc_default)) (Tcons tulong (Tcons tulong Tnil)) tulong
     cc_default)) ::
 (___compcert_i64_shl,
   Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_shl"
                   (mksignature (ClightPlus.typ.Tlong :: ClightPlus.typ.Tint :: []) ClightPlus.typ.Tlong
                     cc_default)) (Tcons tlong (Tcons tint Tnil)) tlong
     cc_default)) ::
 (___compcert_i64_shr,
   Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_shr"
                   (mksignature (ClightPlus.typ.Tlong :: ClightPlus.typ.Tint :: []) ClightPlus.typ.Tlong
                     cc_default)) (Tcons tulong (Tcons tint Tnil)) tulong
     cc_default)) ::
 (___compcert_i64_sar,
   Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_sar"
                   (mksignature (ClightPlus.typ.Tlong :: ClightPlus.typ.Tint :: []) ClightPlus.typ.Tlong
                     cc_default)) (Tcons tlong (Tcons tint Tnil)) tlong
     cc_default)) ::
 (___compcert_i64_smulh,
   Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_smulh"
                   (mksignature (ClightPlus.typ.Tlong :: ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tlong
                     cc_default)) (Tcons tlong (Tcons tlong Tnil)) tlong
     cc_default)) ::
 (___compcert_i64_umulh,
   Gfun (Ctypes.fundef.External (EF_runtime "__compcert_i64_umulh"
                   (mksignature (ClightPlus.typ.Tlong :: ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tlong
                     cc_default)) (Tcons tulong (Tcons tulong Tnil)) tulong
     cc_default)) ::
 (___builtin_fmax,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fmax"
                   (mksignature (ClightPlus.typ.Tfloat :: ClightPlus.typ.Tfloat :: []) ClightPlus.typ.Tfloat
                     cc_default)) (Tcons tdouble (Tcons tdouble Tnil))
     tdouble cc_default)) ::
 (___builtin_fmin,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fmin"
                   (mksignature (ClightPlus.typ.Tfloat :: ClightPlus.typ.Tfloat :: []) ClightPlus.typ.Tfloat
                     cc_default)) (Tcons tdouble (Tcons tdouble Tnil))
     tdouble cc_default)) ::
 (___builtin_fmadd,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fmadd"
                   (mksignature
                     (ClightPlus.typ.Tfloat :: ClightPlus.typ.Tfloat :: ClightPlus.typ.Tfloat :: [])
                     ClightPlus.typ.Tfloat cc_default))
     (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble
     cc_default)) ::
 (___builtin_fmsub,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fmsub"
                   (mksignature
                     (ClightPlus.typ.Tfloat :: ClightPlus.typ.Tfloat :: ClightPlus.typ.Tfloat :: [])
                     ClightPlus.typ.Tfloat cc_default))
     (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble
     cc_default)) ::
 (___builtin_fnmadd,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fnmadd"
                   (mksignature
                     (ClightPlus.typ.Tfloat :: ClightPlus.typ.Tfloat :: ClightPlus.typ.Tfloat :: [])
                     ClightPlus.typ.Tfloat cc_default))
     (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble
     cc_default)) ::
 (___builtin_fnmsub,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_fnmsub"
                   (mksignature
                     (ClightPlus.typ.Tfloat :: ClightPlus.typ.Tfloat :: ClightPlus.typ.Tfloat :: [])
                     ClightPlus.typ.Tfloat cc_default))
     (Tcons tdouble (Tcons tdouble (Tcons tdouble Tnil))) tdouble
     cc_default)) ::
 (___builtin_read16_reversed,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_read16_reversed"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.rettype.Tint16unsigned
                     cc_default)) (Tcons (tptr tushort) Tnil) tushort
     cc_default)) ::
 (___builtin_read32_reversed,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_read32_reversed"
                   (mksignature (ClightPlus.typ.Tlong :: []) ClightPlus.typ.Tint cc_default))
     (Tcons (tptr tuint) Tnil) tuint cc_default)) ::
 (___builtin_write16_reversed,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_write16_reversed"
                   (mksignature (ClightPlus.typ.Tlong :: ClightPlus.typ.Tint :: []) ClightPlus.rettype.Tvoid
                     cc_default)) (Tcons (tptr tushort) (Tcons tushort Tnil))
     tvoid cc_default)) ::
 (___builtin_write32_reversed,
   Gfun (Ctypes.fundef.External (EF_builtin "__builtin_write32_reversed"
                   (mksignature (ClightPlus.typ.Tlong :: ClightPlus.typ.Tint :: []) ClightPlus.rettype.Tvoid
                     cc_default)) (Tcons (tptr tuint) (Tcons tuint Tnil))
     tvoid cc_default)) ::
 (___builtin_debug,
   Gfun (Ctypes.fundef.External (EF_external "__builtin_debug"
                   (mksignature (ClightPlus.typ.Tint :: []) ClightPlus.rettype.Tvoid
                     { cc_vararg := some 1, cc_unproto := false, cc_structret := false }))
     (Tcons tint Tnil) tvoid
     { cc_vararg := some 1, cc_unproto := false, cc_structret := false })) ::
 (_bump, Gfun (Ctypes.fundef.Internal f_bump)) ::
 (_main, Gfun (Ctypes.fundef.Internal f_main)) :: [])
def public_idents : List ident :=
(_main :: ___builtin_debug ::
 ___builtin_write32_reversed :: ___builtin_write16_reversed ::
 ___builtin_read32_reversed :: ___builtin_read16_reversed ::
 ___builtin_fnmsub :: ___builtin_fnmadd :: ___builtin_fmsub ::
 ___builtin_fmadd :: ___builtin_fmin :: ___builtin_fmax ::
 ___compcert_i64_umulh :: ___compcert_i64_smulh :: ___compcert_i64_sar ::
 ___compcert_i64_shr :: ___compcert_i64_shl :: ___compcert_i64_umod ::
 ___compcert_i64_smod :: ___compcert_i64_udiv :: ___compcert_i64_sdiv ::
 ___compcert_i64_utof :: ___compcert_i64_stof :: ___compcert_i64_utod ::
 ___compcert_i64_stod :: ___compcert_i64_dtou :: ___compcert_i64_dtos ::
 ___builtin_expect :: ___builtin_unreachable :: ___compcert_va_composite ::
 ___compcert_va_float64 :: ___compcert_va_int64 :: ___compcert_va_int32 ::
 ___builtin_va_end :: ___builtin_va_copy :: ___builtin_va_arg ::
 ___builtin_va_start :: ___builtin_membar :: ___builtin_annot_intval ::
 ___builtin_annot :: ___builtin_sel :: ___builtin_memcpy_aligned ::
 ___builtin_sqrt :: ___builtin_fsqrt :: ___builtin_fabsf ::
 ___builtin_fabs :: ___builtin_ctzll :: ___builtin_ctzl :: ___builtin_ctz ::
 ___builtin_clzll :: ___builtin_clzl :: ___builtin_clz ::
 ___builtin_bswap16 :: ___builtin_bswap32 :: ___builtin_bswap ::
 ___builtin_bswap64 :: ___builtin_ais_annot :: [])


def prog : Clight.program :=
  Clightdefs.mkprogram composites global_definitions public_idents _main (by simp [Clightdefs.wf_composites, composites, Ctypes.build_composite_env,
      Ctypes.add_composite_definitions])
theorem pointer_defs : prog.prog_defs = global_definitions := by rfl
end ClightPlus.Pointer.AST
