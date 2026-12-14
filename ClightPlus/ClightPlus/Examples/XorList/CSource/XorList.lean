/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Clightdefs
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Generated Clight AST for the xor-list implementation

Lean port of examples/xorlist/csource/xorlist.v.
-/

namespace ClightPlus.XorList.xorlist

open Ctypes Cop Clight Clightdefs

set_option linter.style.nameCheck false

local notation "mksignature" => signature.mk

namespace Info
  @[rocq_alias xorlist.Info.version]
  def version := "3.9"
  @[rocq_alias xorlist.Info.build_number]
  def build_number := ""
  @[rocq_alias xorlist.Info.build_tag]
  def build_tag := ""
  @[rocq_alias xorlist.Info.build_branch]
  def build_branch := ""
  @[rocq_alias xorlist.Info.arch]
  def arch := "x86"
  @[rocq_alias xorlist.Info.model]
  def model := "64"
  @[rocq_alias xorlist.Info.abi]
  def abi := "standard"
  @[rocq_alias xorlist.Info.bitsize]
  def bitsize : _root_.Int := 64
  @[rocq_alias xorlist.Info.big_endian]
  def big_endian := false
  @[rocq_alias xorlist.Info.source_file]
  def source_file := "xorlist.c"
  @[rocq_alias xorlist.Info.normalized]
  def normalized := false
end Info

@[rocq_alias xorlist.__Node]
def __Node : ident := Clightdefs.ident_of_string "_Node"
@[rocq_alias xorlist.___builtin_ais_annot]
def ___builtin_ais_annot : ident := Clightdefs.ident_of_string "__builtin_ais_annot"
@[rocq_alias xorlist.___builtin_annot]
def ___builtin_annot : ident := Clightdefs.ident_of_string "__builtin_annot"
@[rocq_alias xorlist.___builtin_annot_intval]
def ___builtin_annot_intval : ident := Clightdefs.ident_of_string "__builtin_annot_intval"
@[rocq_alias xorlist.___builtin_bswap]
def ___builtin_bswap : ident := Clightdefs.ident_of_string "__builtin_bswap"
@[rocq_alias xorlist.___builtin_bswap16]
def ___builtin_bswap16 : ident := Clightdefs.ident_of_string "__builtin_bswap16"
@[rocq_alias xorlist.___builtin_bswap32]
def ___builtin_bswap32 : ident := Clightdefs.ident_of_string "__builtin_bswap32"
@[rocq_alias xorlist.___builtin_bswap64]
def ___builtin_bswap64 : ident := Clightdefs.ident_of_string "__builtin_bswap64"
@[rocq_alias xorlist.___builtin_clz]
def ___builtin_clz : ident := Clightdefs.ident_of_string "__builtin_clz"
@[rocq_alias xorlist.___builtin_clzl]
def ___builtin_clzl : ident := Clightdefs.ident_of_string "__builtin_clzl"
@[rocq_alias xorlist.___builtin_clzll]
def ___builtin_clzll : ident := Clightdefs.ident_of_string "__builtin_clzll"
@[rocq_alias xorlist.___builtin_ctz]
def ___builtin_ctz : ident := Clightdefs.ident_of_string "__builtin_ctz"
@[rocq_alias xorlist.___builtin_ctzl]
def ___builtin_ctzl : ident := Clightdefs.ident_of_string "__builtin_ctzl"
@[rocq_alias xorlist.___builtin_ctzll]
def ___builtin_ctzll : ident := Clightdefs.ident_of_string "__builtin_ctzll"
@[rocq_alias xorlist.___builtin_debug]
def ___builtin_debug : ident := Clightdefs.ident_of_string "__builtin_debug"
@[rocq_alias xorlist.___builtin_expect]
def ___builtin_expect : ident := Clightdefs.ident_of_string "__builtin_expect"
@[rocq_alias xorlist.___builtin_fabs]
def ___builtin_fabs : ident := Clightdefs.ident_of_string "__builtin_fabs"
@[rocq_alias xorlist.___builtin_fabsf]
def ___builtin_fabsf : ident := Clightdefs.ident_of_string "__builtin_fabsf"
@[rocq_alias xorlist.___builtin_fmadd]
def ___builtin_fmadd : ident := Clightdefs.ident_of_string "__builtin_fmadd"
@[rocq_alias xorlist.___builtin_fmax]
def ___builtin_fmax : ident := Clightdefs.ident_of_string "__builtin_fmax"
@[rocq_alias xorlist.___builtin_fmin]
def ___builtin_fmin : ident := Clightdefs.ident_of_string "__builtin_fmin"
@[rocq_alias xorlist.___builtin_fmsub]
def ___builtin_fmsub : ident := Clightdefs.ident_of_string "__builtin_fmsub"
@[rocq_alias xorlist.___builtin_fnmadd]
def ___builtin_fnmadd : ident := Clightdefs.ident_of_string "__builtin_fnmadd"
@[rocq_alias xorlist.___builtin_fnmsub]
def ___builtin_fnmsub : ident := Clightdefs.ident_of_string "__builtin_fnmsub"
@[rocq_alias xorlist.___builtin_fsqrt]
def ___builtin_fsqrt : ident := Clightdefs.ident_of_string "__builtin_fsqrt"
@[rocq_alias xorlist.___builtin_membar]
def ___builtin_membar : ident := Clightdefs.ident_of_string "__builtin_membar"
@[rocq_alias xorlist.___builtin_memcpy_aligned]
def ___builtin_memcpy_aligned : ident := Clightdefs.ident_of_string "__builtin_memcpy_aligned"
@[rocq_alias xorlist.___builtin_read16_reversed]
def ___builtin_read16_reversed : ident := Clightdefs.ident_of_string "__builtin_read16_reversed"
@[rocq_alias xorlist.___builtin_read32_reversed]
def ___builtin_read32_reversed : ident := Clightdefs.ident_of_string "__builtin_read32_reversed"
@[rocq_alias xorlist.___builtin_sel]
def ___builtin_sel : ident := Clightdefs.ident_of_string "__builtin_sel"
@[rocq_alias xorlist.___builtin_sqrt]
def ___builtin_sqrt : ident := Clightdefs.ident_of_string "__builtin_sqrt"
@[rocq_alias xorlist.___builtin_unreachable]
def ___builtin_unreachable : ident := Clightdefs.ident_of_string "__builtin_unreachable"
@[rocq_alias xorlist.___builtin_va_arg]
def ___builtin_va_arg : ident := Clightdefs.ident_of_string "__builtin_va_arg"
@[rocq_alias xorlist.___builtin_va_copy]
def ___builtin_va_copy : ident := Clightdefs.ident_of_string "__builtin_va_copy"
@[rocq_alias xorlist.___builtin_va_end]
def ___builtin_va_end : ident := Clightdefs.ident_of_string "__builtin_va_end"
@[rocq_alias xorlist.___builtin_va_start]
def ___builtin_va_start : ident := Clightdefs.ident_of_string "__builtin_va_start"
@[rocq_alias xorlist.___builtin_write16_reversed]
def ___builtin_write16_reversed : ident := Clightdefs.ident_of_string "__builtin_write16_reversed"
@[rocq_alias xorlist.___builtin_write32_reversed]
def ___builtin_write32_reversed : ident := Clightdefs.ident_of_string "__builtin_write32_reversed"
@[rocq_alias xorlist.___compcert_i64_dtos]
def ___compcert_i64_dtos : ident := Clightdefs.ident_of_string "__compcert_i64_dtos"
@[rocq_alias xorlist.___compcert_i64_dtou]
def ___compcert_i64_dtou : ident := Clightdefs.ident_of_string "__compcert_i64_dtou"
@[rocq_alias xorlist.___compcert_i64_sar]
def ___compcert_i64_sar : ident := Clightdefs.ident_of_string "__compcert_i64_sar"
@[rocq_alias xorlist.___compcert_i64_sdiv]
def ___compcert_i64_sdiv : ident := Clightdefs.ident_of_string "__compcert_i64_sdiv"
@[rocq_alias xorlist.___compcert_i64_shl]
def ___compcert_i64_shl : ident := Clightdefs.ident_of_string "__compcert_i64_shl"
@[rocq_alias xorlist.___compcert_i64_shr]
def ___compcert_i64_shr : ident := Clightdefs.ident_of_string "__compcert_i64_shr"
@[rocq_alias xorlist.___compcert_i64_smod]
def ___compcert_i64_smod : ident := Clightdefs.ident_of_string "__compcert_i64_smod"
@[rocq_alias xorlist.___compcert_i64_smulh]
def ___compcert_i64_smulh : ident := Clightdefs.ident_of_string "__compcert_i64_smulh"
@[rocq_alias xorlist.___compcert_i64_stod]
def ___compcert_i64_stod : ident := Clightdefs.ident_of_string "__compcert_i64_stod"
@[rocq_alias xorlist.___compcert_i64_stof]
def ___compcert_i64_stof : ident := Clightdefs.ident_of_string "__compcert_i64_stof"
@[rocq_alias xorlist.___compcert_i64_udiv]
def ___compcert_i64_udiv : ident := Clightdefs.ident_of_string "__compcert_i64_udiv"
@[rocq_alias xorlist.___compcert_i64_umod]
def ___compcert_i64_umod : ident := Clightdefs.ident_of_string "__compcert_i64_umod"
@[rocq_alias xorlist.___compcert_i64_umulh]
def ___compcert_i64_umulh : ident := Clightdefs.ident_of_string "__compcert_i64_umulh"
@[rocq_alias xorlist.___compcert_i64_utod]
def ___compcert_i64_utod : ident := Clightdefs.ident_of_string "__compcert_i64_utod"
@[rocq_alias xorlist.___compcert_i64_utof]
def ___compcert_i64_utof : ident := Clightdefs.ident_of_string "__compcert_i64_utof"
@[rocq_alias xorlist.___compcert_va_composite]
def ___compcert_va_composite : ident := Clightdefs.ident_of_string "__compcert_va_composite"
@[rocq_alias xorlist.___compcert_va_float64]
def ___compcert_va_float64 : ident := Clightdefs.ident_of_string "__compcert_va_float64"
@[rocq_alias xorlist.___compcert_va_int32]
def ___compcert_va_int32 : ident := Clightdefs.ident_of_string "__compcert_va_int32"
@[rocq_alias xorlist.___compcert_va_int64]
def ___compcert_va_int64 : ident := Clightdefs.ident_of_string "__compcert_va_int64"
@[rocq_alias xorlist._add_hd]
def _add_hd : ident := Clightdefs.ident_of_string "add_hd"
@[rocq_alias xorlist._add_tl]
def _add_tl : ident := Clightdefs.ident_of_string "add_tl"
@[rocq_alias xorlist._delete_hd]
def _delete_hd : ident := Clightdefs.ident_of_string "delete_hd"
@[rocq_alias xorlist._delete_tl]
def _delete_tl : ident := Clightdefs.ident_of_string "delete_tl"
@[rocq_alias xorlist._entry]
def _entry : ident := Clightdefs.ident_of_string "entry"
@[rocq_alias xorlist._free]
def _free : ident := Clightdefs.ident_of_string "free"
@[rocq_alias xorlist._hd]
def _hd : ident := Clightdefs.ident_of_string "hd"
@[rocq_alias xorlist._hd_handler]
def _hd_handler : ident := Clightdefs.ident_of_string "hd_handler"
@[rocq_alias xorlist._hd_new]
def _hd_new : ident := Clightdefs.ident_of_string "hd_new"
@[rocq_alias xorlist._hd_old]
def _hd_old : ident := Clightdefs.ident_of_string "hd_old"
@[rocq_alias xorlist._item]
def _item : ident := Clightdefs.ident_of_string "item"
@[rocq_alias xorlist._link]
def _link : ident := Clightdefs.ident_of_string "link"
@[rocq_alias xorlist._main]
def _main : ident := Clightdefs.ident_of_string "main"
@[rocq_alias xorlist._malloc]
def _malloc : ident := Clightdefs.ident_of_string "malloc"
@[rocq_alias xorlist._tl]
def _tl : ident := Clightdefs.ident_of_string "tl"
@[rocq_alias xorlist._tl_handler]
def _tl_handler : ident := Clightdefs.ident_of_string "tl_handler"
@[rocq_alias xorlist._tl_new]
def _tl_new : ident := Clightdefs.ident_of_string "tl_new"
@[rocq_alias xorlist._tl_old]
def _tl_old : ident := Clightdefs.ident_of_string "tl_old"
@[rocq_alias xorlist._t'1]
def _t'1 : ident := 128
@[rocq_alias xorlist._t'2]
def _t'2 : ident := 129
@[rocq_alias xorlist._t'3]
def _t'3 : ident := 130

@[rocq_alias xorlist.f_add_hd]
def f_add_hd : Clight.function := {
  fn_return := tvoid,
  fn_callconv := cc_default,
  fn_params := ((_hd_handler, (tptr (tptr (Tstruct __Node noattr)))) ::
                (_tl_handler, (tptr (tptr (Tstruct __Node noattr)))) ::
                (_item, tlong) :: []),
  fn_vars := [],
  fn_temps := ((_entry, (tptr (Tstruct __Node noattr))) ::
               (_hd, (tptr (Tstruct __Node noattr))) ::
               (_tl, (tptr (Tstruct __Node noattr))) ::
               (_t'3, (tptr (Tstruct __Node noattr))) ::
               (_t'2, (tptr (Tstruct __Node noattr))) ::
               (_t'1, (tptr tvoid)) :: []),
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (some _t'1)
      (Evar _malloc (Tfunction (Tcons tulong Tnil) (tptr tvoid) cc_default))
      ((Esizeof (Tstruct __Node noattr) tulong) :: []))
    (Sset _entry
      (Ecast (Etempvar _t'1 (tptr tvoid)) (tptr (Tstruct __Node noattr)))))
  (Ssequence
    (Sset _hd
      (Ederef (Etempvar _hd_handler (tptr (tptr (Tstruct __Node noattr))))
        (tptr (Tstruct __Node noattr))))
    (Ssequence
      (Sset _tl
        (Ederef (Etempvar _tl_handler (tptr (tptr (Tstruct __Node noattr))))
          (tptr (Tstruct __Node noattr))))
      (Ssequence
        (Sassign
          (Efield
            (Ederef (Etempvar _entry (tptr (Tstruct __Node noattr)))
              (Tstruct __Node noattr)) _item tlong) (Etempvar _item tlong))
        (Sifthenelse (Ebinop Oeq
                       (Etempvar _hd (tptr (Tstruct __Node noattr)))
                       (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                       tint)
          (Ssequence
            (Sassign
              (Efield
                (Ederef (Etempvar _entry (tptr (Tstruct __Node noattr)))
                  (Tstruct __Node noattr)) _link tlong)
              (Econst_int (Int.repr 0) tint))
            (Ssequence
              (Sassign
                (Ederef
                  (Etempvar _hd_handler (tptr (tptr (Tstruct __Node noattr))))
                  (tptr (Tstruct __Node noattr)))
                (Etempvar _entry (tptr (Tstruct __Node noattr))))
              (Sassign
                (Ederef
                  (Etempvar _tl_handler (tptr (tptr (Tstruct __Node noattr))))
                  (tptr (Tstruct __Node noattr)))
                (Etempvar _entry (tptr (Tstruct __Node noattr))))))
          (Ssequence
            (Ssequence
              (Sbuiltin (some _t'2) EF_capture (Tcons (tptr tvoid) Tnil)
                ((Etempvar _hd (tptr (Tstruct __Node noattr))) :: []))
              (Sassign
                (Efield
                  (Ederef (Etempvar _entry (tptr (Tstruct __Node noattr)))
                    (Tstruct __Node noattr)) _link tlong)
                (Etempvar _t'2 tlong)))
            (Ssequence
              (Ssequence
                (Sbuiltin (some _t'3) EF_capture (Tcons (tptr tvoid) Tnil)
                  ((Etempvar _entry (tptr (Tstruct __Node noattr))) :: []))
                (Sassign
                  (Efield
                    (Ederef (Etempvar _hd (tptr (Tstruct __Node noattr)))
                      (Tstruct __Node noattr)) _link tlong)
                  (Ebinop Oxor
                    (Efield
                      (Ederef (Etempvar _hd (tptr (Tstruct __Node noattr)))
                        (Tstruct __Node noattr)) _link tlong)
                    (Etempvar _t'3 tlong) tlong)))
              (Sassign
                (Ederef
                  (Etempvar _hd_handler (tptr (tptr (Tstruct __Node noattr))))
                  (tptr (Tstruct __Node noattr)))
                (Etempvar _entry (tptr (Tstruct __Node noattr)))))))))))
}

@[rocq_alias xorlist.f_add_tl]
def f_add_tl : Clight.function := {
  fn_return := tvoid,
  fn_callconv := cc_default,
  fn_params := ((_hd_handler, (tptr (tptr (Tstruct __Node noattr)))) ::
                (_tl_handler, (tptr (tptr (Tstruct __Node noattr)))) ::
                (_item, tlong) :: []),
  fn_vars := [],
  fn_temps := ((_entry, (tptr (Tstruct __Node noattr))) ::
               (_hd, (tptr (Tstruct __Node noattr))) ::
               (_tl, (tptr (Tstruct __Node noattr))) ::
               (_t'3, (tptr (Tstruct __Node noattr))) ::
               (_t'2, (tptr (Tstruct __Node noattr))) ::
               (_t'1, (tptr tvoid)) :: []),
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (some _t'1)
      (Evar _malloc (Tfunction (Tcons tulong Tnil) (tptr tvoid) cc_default))
      ((Esizeof (Tstruct __Node noattr) tulong) :: []))
    (Sset _entry
      (Ecast (Etempvar _t'1 (tptr tvoid)) (tptr (Tstruct __Node noattr)))))
  (Ssequence
    (Sset _hd
      (Ederef (Etempvar _hd_handler (tptr (tptr (Tstruct __Node noattr))))
        (tptr (Tstruct __Node noattr))))
    (Ssequence
      (Sset _tl
        (Ederef (Etempvar _tl_handler (tptr (tptr (Tstruct __Node noattr))))
          (tptr (Tstruct __Node noattr))))
      (Ssequence
        (Sassign
          (Efield
            (Ederef (Etempvar _entry (tptr (Tstruct __Node noattr)))
              (Tstruct __Node noattr)) _item tlong) (Etempvar _item tlong))
        (Sifthenelse (Ebinop Oeq
                       (Etempvar _tl (tptr (Tstruct __Node noattr)))
                       (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                       tint)
          (Ssequence
            (Sassign
              (Efield
                (Ederef (Etempvar _entry (tptr (Tstruct __Node noattr)))
                  (Tstruct __Node noattr)) _link tlong)
              (Econst_int (Int.repr 0) tint))
            (Ssequence
              (Sassign
                (Ederef
                  (Etempvar _hd_handler (tptr (tptr (Tstruct __Node noattr))))
                  (tptr (Tstruct __Node noattr)))
                (Etempvar _entry (tptr (Tstruct __Node noattr))))
              (Sassign
                (Ederef
                  (Etempvar _tl_handler (tptr (tptr (Tstruct __Node noattr))))
                  (tptr (Tstruct __Node noattr)))
                (Etempvar _entry (tptr (Tstruct __Node noattr))))))
          (Ssequence
            (Ssequence
              (Sbuiltin (some _t'2) EF_capture (Tcons (tptr tvoid) Tnil)
                ((Etempvar _tl (tptr (Tstruct __Node noattr))) :: []))
              (Sassign
                (Efield
                  (Ederef (Etempvar _entry (tptr (Tstruct __Node noattr)))
                    (Tstruct __Node noattr)) _link tlong)
                (Etempvar _t'2 tlong)))
            (Ssequence
              (Ssequence
                (Sbuiltin (some _t'3) EF_capture (Tcons (tptr tvoid) Tnil)
                  ((Etempvar _entry (tptr (Tstruct __Node noattr))) :: []))
                (Sassign
                  (Efield
                    (Ederef (Etempvar _tl (tptr (Tstruct __Node noattr)))
                      (Tstruct __Node noattr)) _link tlong)
                  (Ebinop Oxor
                    (Efield
                      (Ederef (Etempvar _tl (tptr (Tstruct __Node noattr)))
                        (Tstruct __Node noattr)) _link tlong)
                    (Etempvar _t'3 tlong) tlong)))
              (Sassign
                (Ederef
                  (Etempvar _tl_handler (tptr (tptr (Tstruct __Node noattr))))
                  (tptr (Tstruct __Node noattr)))
                (Etempvar _entry (tptr (Tstruct __Node noattr)))))))))))
}

@[rocq_alias xorlist.f_delete_hd]
def f_delete_hd : Clight.function := {
  fn_return := tlong,
  fn_callconv := cc_default,
  fn_params := ((_hd_handler, (tptr (tptr (Tstruct __Node noattr)))) ::
                (_tl_handler, (tptr (tptr (Tstruct __Node noattr)))) :: []),
  fn_vars := [],
  fn_temps := ((_item, tlong) :: (_hd_old, (tptr (Tstruct __Node noattr))) ::
               (_hd_new, (tptr (Tstruct __Node noattr))) :: (_link, tlong) ::
               (_t'1, (tptr (Tstruct __Node noattr))) :: []),
  fn_body :=
(Ssequence
  (Sset _item (Ecast (Econst_int (Int.repr 0) tint) tlong))
  (Ssequence
    (Sset _hd_old
      (Ederef (Etempvar _hd_handler (tptr (tptr (Tstruct __Node noattr))))
        (tptr (Tstruct __Node noattr))))
    (Ssequence
      (Sifthenelse (Ebinop binary_operation.One
                     (Etempvar _hd_old (tptr (Tstruct __Node noattr)))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Ssequence
          (Sset _item
            (Efield
              (Ederef (Etempvar _hd_old (tptr (Tstruct __Node noattr)))
                (Tstruct __Node noattr)) _item tlong))
          (Ssequence
            (Sset _hd_new
              (Ecast
                (Efield
                  (Ederef (Etempvar _hd_old (tptr (Tstruct __Node noattr)))
                    (Tstruct __Node noattr)) _link tlong)
                (tptr (Tstruct __Node noattr))))
            (Ssequence
              (Sassign
                (Ederef
                  (Etempvar _hd_handler (tptr (tptr (Tstruct __Node noattr))))
                  (tptr (Tstruct __Node noattr)))
                (Etempvar _hd_new (tptr (Tstruct __Node noattr))))
              (Ssequence
                (Sifthenelse (Ebinop Oeq
                               (Etempvar _hd_new (tptr (Tstruct __Node noattr)))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign
                    (Ederef
                      (Etempvar _tl_handler (tptr (tptr (Tstruct __Node noattr))))
                      (tptr (Tstruct __Node noattr)))
                    (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
                  (Ssequence
                    (Sset _link
                      (Efield
                        (Ederef
                          (Etempvar _hd_new (tptr (Tstruct __Node noattr)))
                          (Tstruct __Node noattr)) _link tlong))
                    (Ssequence
                      (Sbuiltin (some _t'1) EF_capture
                        (Tcons (tptr tvoid) Tnil)
                        ((Etempvar _hd_old (tptr (Tstruct __Node noattr))) ::
                         []))
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _hd_new (tptr (Tstruct __Node noattr)))
                            (Tstruct __Node noattr)) _link tlong)
                        (Ebinop Oxor (Etempvar _link tlong)
                          (Etempvar _t'1 tlong) tlong)))))
                (Scall none
                  (Evar _free (Tfunction (Tcons (tptr tvoid) Tnil) tvoid
                                cc_default))
                  ((Etempvar _hd_old (tptr (Tstruct __Node noattr))) :: []))))))
        Sskip)
      (Sreturn (some (Etempvar _item tlong))))))
}

@[rocq_alias xorlist.f_delete_tl]
def f_delete_tl : Clight.function := {
  fn_return := tlong,
  fn_callconv := cc_default,
  fn_params := ((_hd_handler, (tptr (tptr (Tstruct __Node noattr)))) ::
                (_tl_handler, (tptr (tptr (Tstruct __Node noattr)))) :: []),
  fn_vars := [],
  fn_temps := ((_item, tlong) :: (_tl_old, (tptr (Tstruct __Node noattr))) ::
               (_tl_new, (tptr (Tstruct __Node noattr))) :: (_link, tlong) ::
               (_t'1, (tptr (Tstruct __Node noattr))) :: []),
  fn_body :=
(Ssequence
  (Sset _item (Ecast (Econst_int (Int.repr 0) tint) tlong))
  (Ssequence
    (Sset _tl_old
      (Ederef (Etempvar _tl_handler (tptr (tptr (Tstruct __Node noattr))))
        (tptr (Tstruct __Node noattr))))
    (Ssequence
      (Sifthenelse (Ebinop binary_operation.One
                     (Etempvar _tl_old (tptr (Tstruct __Node noattr)))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Ssequence
          (Sset _item
            (Efield
              (Ederef (Etempvar _tl_old (tptr (Tstruct __Node noattr)))
                (Tstruct __Node noattr)) _item tlong))
          (Ssequence
            (Sset _tl_new
              (Ecast
                (Efield
                  (Ederef (Etempvar _tl_old (tptr (Tstruct __Node noattr)))
                    (Tstruct __Node noattr)) _link tlong)
                (tptr (Tstruct __Node noattr))))
            (Ssequence
              (Sassign
                (Ederef
                  (Etempvar _tl_handler (tptr (tptr (Tstruct __Node noattr))))
                  (tptr (Tstruct __Node noattr)))
                (Etempvar _tl_new (tptr (Tstruct __Node noattr))))
              (Ssequence
                (Sifthenelse (Ebinop Oeq
                               (Etempvar _tl_new (tptr (Tstruct __Node noattr)))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign
                    (Ederef
                      (Etempvar _hd_handler (tptr (tptr (Tstruct __Node noattr))))
                      (tptr (Tstruct __Node noattr)))
                    (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
                  (Ssequence
                    (Sset _link
                      (Efield
                        (Ederef
                          (Etempvar _tl_new (tptr (Tstruct __Node noattr)))
                          (Tstruct __Node noattr)) _link tlong))
                    (Ssequence
                      (Sbuiltin (some _t'1) EF_capture
                        (Tcons (tptr tvoid) Tnil)
                        ((Etempvar _tl_old (tptr (Tstruct __Node noattr))) ::
                         []))
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _tl_new (tptr (Tstruct __Node noattr)))
                            (Tstruct __Node noattr)) _link tlong)
                        (Ebinop Oxor (Etempvar _link tlong)
                          (Etempvar _t'1 tlong) tlong)))))
                (Scall none
                  (Evar _free (Tfunction (Tcons (tptr tvoid) Tnil) tvoid
                                cc_default))
                  ((Etempvar _tl_old (tptr (Tstruct __Node noattr))) :: []))))))
        Sskip)
      (Sreturn (some (Etempvar _item tlong))))))
}

@[rocq_alias xorlist.composites]
def composites : List composite_definition :=
(Composite __Node Struct ((_item, tlong) :: (_link, tlong) :: []) noattr ::
 [])

@[rocq_alias xorlist.global_definitions]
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
 (_malloc,
   Gfun (Ctypes.fundef.External EF_malloc (Tcons tulong Tnil) (tptr tvoid) cc_default)) ::
 (_free, Gfun (Ctypes.fundef.External EF_free (Tcons (tptr tvoid) Tnil) tvoid cc_default)) ::
 (_add_hd, Gfun (Ctypes.fundef.Internal f_add_hd)) :: (_add_tl, Gfun (Ctypes.fundef.Internal f_add_tl)) ::
 (_delete_hd, Gfun (Ctypes.fundef.Internal f_delete_hd)) ::
 (_delete_tl, Gfun (Ctypes.fundef.Internal f_delete_tl)) :: [])

@[rocq_alias xorlist.public_idents]
def public_idents : List ident :=
(_delete_tl :: _delete_hd :: _add_tl :: _add_hd :: _free :: _malloc ::
 ___builtin_debug :: ___builtin_write32_reversed ::
 ___builtin_write16_reversed :: ___builtin_read32_reversed ::
 ___builtin_read16_reversed :: ___builtin_fnmsub :: ___builtin_fnmadd ::
 ___builtin_fmsub :: ___builtin_fmadd :: ___builtin_fmin ::
 ___builtin_fmax :: ___compcert_i64_umulh :: ___compcert_i64_smulh ::
 ___compcert_i64_sar :: ___compcert_i64_shr :: ___compcert_i64_shl ::
 ___compcert_i64_umod :: ___compcert_i64_smod :: ___compcert_i64_udiv ::
 ___compcert_i64_sdiv :: ___compcert_i64_utof :: ___compcert_i64_stof ::
 ___compcert_i64_utod :: ___compcert_i64_stod :: ___compcert_i64_dtou ::
 ___compcert_i64_dtos :: ___builtin_expect :: ___builtin_unreachable ::
 ___compcert_va_composite :: ___compcert_va_float64 ::
 ___compcert_va_int64 :: ___compcert_va_int32 :: ___builtin_va_end ::
 ___builtin_va_copy :: ___builtin_va_arg :: ___builtin_va_start ::
 ___builtin_membar :: ___builtin_annot_intval :: ___builtin_annot ::
 ___builtin_sel :: ___builtin_memcpy_aligned :: ___builtin_sqrt ::
 ___builtin_fsqrt :: ___builtin_fabsf :: ___builtin_fabs ::
 ___builtin_ctzll :: ___builtin_ctzl :: ___builtin_ctz :: ___builtin_clzll ::
 ___builtin_clzl :: ___builtin_clz :: ___builtin_bswap16 ::
 ___builtin_bswap32 :: ___builtin_bswap :: ___builtin_bswap64 ::
 ___builtin_ais_annot :: [])

@[rocq_alias xorlist.prog]
def prog : Clight.program :=
  Clightdefs.mkprogram composites global_definitions public_idents _main (by
    simp [Clightdefs.wf_composites, composites, Ctypes.build_composite_env,
      Ctypes.add_composite_definitions, Ctypes.composite_of_def,
      Ctypes.complete_members, Ctypes.complete_type, Clightdefs.tlong,
      PTree.gempty])



end ClightPlus.XorList.xorlist
