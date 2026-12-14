/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusFailureMode
public import ClightPlus.Compiler.ClightPlusSkel
public import ClightPlus.CompCert.Clight
public import ClightPlus.CompCert.Clightdefs
public import ClightPlus.CompCert.Errors
public import ClightPlus.Mem.ClightPlusMemHeader
public meta import ClightPlus.Compiler.ClightPlusCompat
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Executable Clight expression semantics

Lean port of `compiler/ClightPlusExprgen.v`.
-/

namespace ClightPlus

open CRIS itreeS Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

@[rocq_alias cp_env]
abbrev cp_env := alist ident (block × Ctypes.type)

@[rocq_alias cp_tenv]
abbrev cp_tenv := alist ident val

@[rocq_alias cp_cenv]
abbrev cp_cenv := alist ident Ctypes.composite

@[rocq_alias valid_ident]
def valid_ident (id : ident) : Bool :=
  decide (id = Clightdefs.ident_of_string (Clightdefs.string_of_ident id))

@[rocq_alias sizeof]
def sizeof (ce : cp_cenv) : Ctypes.type → _root_.Int
  | Ctypes.Tint Ctypes.I16 _ _ => 2
  | Ctypes.Tint Ctypes.I32 _ _ => 4
  | Ctypes.Tint _ _ _ => 1
  | Ctypes.Tlong _ _ => 8
  | Ctypes.Tfloat Ctypes.F32 _ => 4
  | Ctypes.Tfloat Ctypes.F64 _ => 8
  | Ctypes.Tpointer _ _ => if Archi.ptr64 then 8 else 4
  | Ctypes.Tarray t' n _ => sizeof ce t' * max 0 n
  | Ctypes.Tstruct id _ | Ctypes.Tunion id _ =>
      match alist_find id ce with
      | some co => co.co_sizeof
      | none => 0
  | _ => 1

@[rocq_alias alignof]
def alignof (ce : cp_cenv) (ty : Ctypes.type) : _root_.Int :=
  Ctypes.align_attr (Ctypes.attr_of_type ty)
    (match ty with
    | Ctypes.Tint Ctypes.I16 _ _ => 2
    | Ctypes.Tlong _ _ => Archi.align_int64
    | Ctypes.Tint Ctypes.I32 _ _ | Ctypes.Tfloat Ctypes.F32 _ => 4
    | Ctypes.Tfloat Ctypes.F64 _ => Archi.align_float64
    | Ctypes.Tpointer _ _ => if Archi.ptr64 then 8 else 4
    | Ctypes.Tarray t' _ _ => alignof ce t'
    | Ctypes.Tstruct id _ | Ctypes.Tunion id _ =>
        match alist_find id ce with
        | some co => co.co_alignof
        | none => 1
    | _ => 1)
termination_by ty

@[rocq_alias alignof_blockcopy]
def alignof_blockcopy (ce : cp_cenv) : Ctypes.type → _root_.Int
  | Ctypes.Tint Ctypes.I16 _ _ => 2
  | Ctypes.Tint Ctypes.I32 _ _ => 4
  | Ctypes.Tlong _ _ => 8
  | Ctypes.Tfloat Ctypes.F32 _ => 4
  | Ctypes.Tfloat Ctypes.F64 _ => 8
  | Ctypes.Tpointer _ _ => if Archi.ptr64 then 8 else 4
  | Ctypes.Tarray t' _ _ => alignof_blockcopy ce t'
  | Ctypes.Tstruct id _ | Ctypes.Tunion id _ =>
      match alist_find id ce with
      | some co => min 8 co.co_alignof
      | none => 1
  | _ => 1

@[rocq_alias field_offset_rec]
def field_offset_rec (ce : cp_cenv) (id : ident) :
    Ctypes.members → _root_.Int → Errors.res _root_.Int
  | [], _ => Errors.Error [Errors.MSG "Unknown field ", Errors.CTX id]
  | (id', t) :: fld', pos =>
      if id = id' then Errors.OK (Coqlib.align pos (alignof ce t))
      else field_offset_rec ce id fld' (Coqlib.align pos (alignof ce t) + sizeof ce t)

@[rocq_alias field_offset]
def field_offset (ce : cp_cenv) (id : ident) (fld : Ctypes.members) :
    Errors.res _root_.Int :=
  field_offset_rec ce id fld 0

@[rocq_alias set_opttemp_alist]
def set_opttemp_alist (optid : Option ident) (v : val) (le : cp_tenv) : cp_tenv :=
  match optid with
  | some id => alist_add id v le
  | none => le

@[rocq_alias create_undef_temps]
def create_undef_temps : List (ident × Ctypes.type) → cp_tenv
  | [] => []
  | p :: temps' => (p.1, Vundef) :: create_undef_temps temps'

@[rocq_alias bind_parameter_temps]
def bind_parameter_temps :
    List (ident × Ctypes.type) → List val → cp_tenv → Option cp_tenv
  | [], [], le => some le
  | p :: xl, v :: vl, le => bind_parameter_temps xl vl (alist_add p.1 v le)
  | _, _, _ => none

@[rocq_alias block_of_binding]
def block_of_binding (ce : cp_cenv) (id_b_ty : ident × (block × Ctypes.type)) :
    block × _root_.Int :=
  (id_b_ty.2.1, sizeof ce id_b_ty.2.2)

@[rocq_alias blocks_of_env]
def blocks_of_env (ce : cp_cenv) (le : cp_env) : List (block × _root_.Int) :=
  le.map (block_of_binding ce)

section Clight

variable {eff : CRIS.iEvent.{0}}
variable [callE.{0} -< eff] [coreE.{0} -< eff]

variable (genv : CRIS.GEnv.t.{0}) (ce : cp_cenv)

@[rocq_alias divide_c]
def divide_c (n m : _root_.Int) : Bool :=
  let x := m / n
  decide (x * n = m)

def assign_loc_c_mode (mode : FailureMode.t) (ty : Ctypes.type) (vp v : val) : itree eff Unit :=
  match Ctypes.access_mode ty with
  | Ctypes.By_value chunk => FailureMode.ccall mode MemName.store (chunk, vp, v)
  | Ctypes.By_copy =>
      let sz := sizeof ce ty
      let al := alignof_blockcopy ce ty
      FailureMode.ccall mode MemName.memcpy (al, sz, [vp, v]) ;;; Ret ()
  | _ => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias assign_loc_c]
def assign_loc_c := legacy_eta% (assign_loc_c_mode (mode := .U) (eff := eff))

legacy_u_equations assign_loc_c via assign_loc_c_mode

def deref_loc_c_mode (mode : FailureMode.t) (ty : Ctypes.type) (vp : val) : itree eff val :=
  match Ctypes.access_mode ty with
  | Ctypes.By_value chunk => FailureMode.ccall mode MemName.load (chunk, vp)
  | Ctypes.By_reference | Ctypes.By_copy => Ret vp
  | _ => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias deref_loc_c]
def deref_loc_c := legacy_eta% (deref_loc_c_mode (mode := .U) (eff := eff))

legacy_u_equations deref_loc_c via deref_loc_c_mode

variable (e : cp_env) (le : cp_tenv)

def _eval_lvalue_c_mode (mode : FailureMode.t) (_eval_expr_c : Clight.expr → itree eff val)
    (a : Clight.expr) : itree eff val :=
  match a with
  | Clight.Evar id ty =>
      if !valid_ident id then FailureMode.fail mode
      else
        match alist_find id e with
        | some (l, ty') => if ty = ty' then Ret (Vptr l Ptrofs.zero) else FailureMode.fail mode
        | none =>
            match (CEnv.load_genvenv genv).id2blk (Clightdefs.string_of_ident id) with
            | some i => Ret (Vptr (Pos.of_succ_nat i) Ptrofs.zero)
            | none => FailureMode.fail mode
  | Clight.Ederef a _ =>
      v <- _eval_expr_c a ;;
      if is_ptr_val v then Ret v else FailureMode.fail mode
  | Clight.Efield a i _ =>
      v <- _eval_expr_c a ;;
      if !is_ptr_val v then FailureMode.fail mode
      else
        match Clight.typeof a with
        | Ctypes.Tstruct id _ =>
            co <- (FailureMode.unwrap mode (alist_find id ce)) ;;
            match field_offset ce i co.co_members with
            | Errors.OK delta =>
                if Archi.ptr64 then Ret (Val.addl v (Vptrofs (Ptrofs.repr delta)))
                else Ret (Val.add v (Vptrofs (Ptrofs.repr delta)))
            | Errors.Error _ => FailureMode.fail mode
        | Ctypes.Tunion id _ => (FailureMode.unwrap mode (alist_find id ce)) ;;; Ret v
        | _ => FailureMode.fail mode
  | _ => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias _eval_lvalue_c]
def _eval_lvalue_c := legacy_eta% (_eval_lvalue_c_mode (mode := .U) (eff := eff))

legacy_u_equations _eval_lvalue_c via _eval_lvalue_c_mode

def bool_val_c_body_mode (mode : FailureMode.t) (v : val) (cls : Cop.classify_bool_cases) : itree eff Bool :=
  match cls with
  | Cop.bool_case_i =>
      match v with
      | Vint n => Ret (!(Int.eq n Int.zero))
      | Vptr _ _ => if Archi.ptr64 then FailureMode.fail mode else FailureMode.ccall mode MemName.non_null v
      | _ => FailureMode.fail mode
  | Cop.bool_case_l =>
      match v with
      | Vlong n => Ret (!(Int64.eq n Int64.zero))
      | Vptr _ _ => if !Archi.ptr64 then FailureMode.fail mode else FailureMode.ccall mode MemName.non_null v
      | _ => FailureMode.fail mode
  | Cop.bool_case_f =>
      match v with
      | Vfloat f => Ret (!(Float.cmp Ceq f Float.zero))
      | _ => FailureMode.fail mode
  | Cop.bool_case_s =>
      match v with
      | Vsingle f => Ret (!(Float32.cmp Ceq f Float32.zero))
      | _ => FailureMode.fail mode
  | Cop.bool_default => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias bool_val_c_body]
def bool_val_c_body := legacy_eta% (bool_val_c_body_mode (mode := .U) (eff := eff))

legacy_u_equations bool_val_c_body via bool_val_c_body_mode

def bool_val_c_mode (mode : FailureMode.t) (v : val) (ty : Ctypes.type) : itree eff Bool :=
  (bool_val_c_body_mode (mode := mode)) v (Cop.classify_bool ty)

/-- Legacy U interface. -/
@[rocq_alias bool_val_c]
def bool_val_c := legacy_eta% (bool_val_c_mode (mode := .U) (eff := eff))

legacy_u_equations bool_val_c via bool_val_c_mode

def unary_op_c_mode (mode : FailureMode.t) (op : Cop.unary_operation) (v : val) (ty : Ctypes.type) : itree eff val :=
  match op with
  | Cop.Onotbool =>
      b <- (bool_val_c_mode (mode := mode)) v ty ;;
      Ret (Val.of_bool (!b))
  | Cop.Onotint => (FailureMode.unwrap mode (Cop.sem_notint v ty))
  | Cop.Oneg => (FailureMode.unwrap mode (Cop.sem_neg v ty))
  | Cop.Oabsfloat => (FailureMode.unwrap mode (Cop.sem_absfloat v ty))

/-- Legacy U interface. -/
@[rocq_alias unary_op_c]
def unary_op_c := legacy_eta% (unary_op_c_mode (mode := .U) (eff := eff))

legacy_u_equations unary_op_c via unary_op_c_mode

def cast_to_ptr_mode (mode : FailureMode.t) (v : val) : itree eff val :=
  match v with
  | Vptr _ _ => Ret v
  | Vint _ => if Archi.ptr64 then FailureMode.fail mode else Ret v
  | Vlong _ => if Archi.ptr64 then Ret v else FailureMode.fail mode
  | _ => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias cast_to_ptr]
def cast_to_ptr := legacy_eta% (cast_to_ptr_mode (mode := .U) (eff := eff))

legacy_u_equations cast_to_ptr via cast_to_ptr_mode

def sem_cast_c_body_mode (mode : FailureMode.t) (v : val) (cls : Cop.classify_cast_cases) : itree eff val :=
  match cls with
  | Cop.cast_case_pointer2int | Cop.cast_case_pointer => (cast_to_ptr_mode (mode := mode)) v
  | Cop.cast_case_i2i sz2 si2 =>
      match v with
      | Vint i => Ret (Vint (Cop.cast_int_int sz2 si2 i))
      | _ => FailureMode.fail mode
  | Cop.cast_case_f2f => match v with | Vfloat f => Ret (Vfloat f) | _ => FailureMode.fail mode
  | Cop.cast_case_s2s => match v with | Vsingle f => Ret (Vsingle f) | _ => FailureMode.fail mode
  | Cop.cast_case_f2s =>
      match v with | Vfloat f => Ret (Vsingle (Float.to_single f)) | _ => FailureMode.fail mode
  | Cop.cast_case_s2f =>
      match v with | Vsingle f => Ret (Vfloat (Float.of_single f)) | _ => FailureMode.fail mode
  | Cop.cast_case_i2f si1 =>
      match v with | Vint i => Ret (Vfloat (Cop.cast_int_float si1 i)) | _ => FailureMode.fail mode
  | Cop.cast_case_i2s si1 =>
      match v with | Vint i => Ret (Vsingle (Cop.cast_int_single si1 i)) | _ => FailureMode.fail mode
  | Cop.cast_case_f2i sz2 si2 =>
      match v with
      | Vfloat f =>
          i <- (FailureMode.unwrap mode (Cop.cast_float_int si2 f)) ;;
          Ret (Vint (Cop.cast_int_int sz2 si2 i))
      | _ => FailureMode.fail mode
  | Cop.cast_case_s2i sz2 si2 =>
      match v with
      | Vsingle f =>
          i <- (FailureMode.unwrap mode (Cop.cast_single_int si2 f)) ;;
          Ret (Vint (Cop.cast_int_int sz2 si2 i))
      | _ => FailureMode.fail mode
  | Cop.cast_case_l2l => match v with | Vlong n => Ret (Vlong n) | _ => FailureMode.fail mode
  | Cop.cast_case_i2l si =>
      match v with | Vint n => Ret (Vlong (Cop.cast_int_long si n)) | _ => FailureMode.fail mode
  | Cop.cast_case_l2i sz si =>
      match v with
      | Vlong n => Ret (Vint (Cop.cast_int_int sz si (Int.repr (Int64.unsigned n))))
      | _ => FailureMode.fail mode
  | Cop.cast_case_l2f si1 =>
      match v with | Vlong i => Ret (Vfloat (Cop.cast_long_float si1 i)) | _ => FailureMode.fail mode
  | Cop.cast_case_l2s si1 =>
      match v with | Vlong i => Ret (Vsingle (Cop.cast_long_single si1 i)) | _ => FailureMode.fail mode
  | Cop.cast_case_f2l si2 =>
      match v with
      | Vfloat f => i <- (FailureMode.unwrap mode (Cop.cast_float_long si2 f)) ;; Ret (Vlong i)
      | _ => FailureMode.fail mode
  | Cop.cast_case_s2l si2 =>
      match v with
      | Vsingle f => i <- (FailureMode.unwrap mode (Cop.cast_single_long si2 f)) ;; Ret (Vlong i)
      | _ => FailureMode.fail mode
  | Cop.cast_case_i2bool =>
      match v with
      | Vint n => Ret (Vint (if Int.eq n Int.zero then Int.zero else Int.one))
      | Vptr _ _ =>
          if Archi.ptr64 then FailureMode.fail mode
          else b <- FailureMode.ccall mode MemName.non_null v ;; if b then Ret Vone else FailureMode.fail mode
      | _ => FailureMode.fail mode
  | Cop.cast_case_l2bool =>
      match v with
      | Vlong n => Ret (Vint (if Int64.eq n Int64.zero then Int.zero else Int.one))
      | Vptr _ _ =>
          if !Archi.ptr64 then FailureMode.fail mode
          else b <- FailureMode.ccall mode MemName.non_null v ;; if b then Ret Vone else FailureMode.fail mode
      | _ => FailureMode.fail mode
  | Cop.cast_case_f2bool =>
      match v with
      | Vfloat f => Ret (Vint (if Float.cmp Ceq f Float.zero then Int.zero else Int.one))
      | _ => FailureMode.fail mode
  | Cop.cast_case_s2bool =>
      match v with
      | Vsingle f => Ret (Vint (if Float32.cmp Ceq f Float32.zero then Int.zero else Int.one))
      | _ => FailureMode.fail mode
  | Cop.cast_case_struct id1 id2 | Cop.cast_case_union id1 id2 =>
      match v with
      | Vptr _ _ => if id1 = id2 then Ret v else FailureMode.fail mode
      | _ => FailureMode.fail mode
  | Cop.cast_case_void => Ret v
  | Cop.cast_case_default => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias sem_cast_c_body]
def sem_cast_c_body := legacy_eta% (sem_cast_c_body_mode (mode := .U) (eff := eff))

legacy_u_equations sem_cast_c_body via sem_cast_c_body_mode

def sem_cast_c_mode (mode : FailureMode.t) (v : val) (t1 t2 : Ctypes.type) : itree eff val :=
  (sem_cast_c_body_mode (mode := mode)) v (Cop.classify_cast t1 t2)

/-- Legacy U interface. -/
@[rocq_alias sem_cast_c]
def sem_cast_c := legacy_eta% (sem_cast_c_mode (mode := .U) (eff := eff))

legacy_u_equations sem_cast_c via sem_cast_c_mode

def sem_binarith_c_body_mode (mode : FailureMode.t)
    (sem_int : Ctypes.signedness → int → int → Option val)
    (sem_long : Ctypes.signedness → int64 → int64 → Option val)
    (sem_float : float → float → Option val)
    (sem_single : float32 → float32 → Option val)
    (cls : Cop.binarith_cases) (v1' v2' : val) : itree eff val :=
  match cls, v1', v2' with
  | Cop.bin_case_i sg, Vint n1, Vint n2 => (FailureMode.unwrap mode (sem_int sg n1 n2))
  | Cop.bin_case_l sg, Vlong n1, Vlong n2 => (FailureMode.unwrap mode (sem_long sg n1 n2))
  | Cop.bin_case_f, Vfloat n1, Vfloat n2 => (FailureMode.unwrap mode (sem_float n1 n2))
  | Cop.bin_case_s, Vsingle n1, Vsingle n2 => (FailureMode.unwrap mode (sem_single n1 n2))
  | _, _, _ => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias sem_binarith_c_body]
def sem_binarith_c_body := legacy_eta% (sem_binarith_c_body_mode (mode := .U) (eff := eff))

legacy_u_equations sem_binarith_c_body via sem_binarith_c_body_mode

def sem_binarith_c_mode (mode : FailureMode.t)
    (sem_int : Ctypes.signedness → int → int → Option val)
    (sem_long : Ctypes.signedness → int64 → int64 → Option val)
    (sem_float : float → float → Option val)
    (sem_single : float32 → float32 → Option val)
    (v1 : val) (t1 : Ctypes.type) (v2 : val) (t2 : Ctypes.type) : itree eff val :=
  let c := Cop.classify_binarith t1 t2
  let t := Cop.binarith_type c
  v1' <- (sem_cast_c_mode (mode := mode)) v1 t1 t ;;
  v2' <- (sem_cast_c_mode (mode := mode)) v2 t2 t ;;
  (sem_binarith_c_body_mode (mode := mode)) sem_int sem_long sem_float sem_single c v1' v2'

/-- Legacy U interface. -/
@[rocq_alias sem_binarith_c]
def sem_binarith_c := legacy_eta% (sem_binarith_c_mode (mode := .U) (eff := eff))

legacy_u_equations sem_binarith_c via sem_binarith_c_mode

def sem_add_ptr_int_c_mode (mode : FailureMode.t) (cenv : cp_cenv) (ty : Ctypes.type) (si : Ctypes.signedness)
    (v1 v2 : val) : itree eff val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if Archi.ptr64 then FailureMode.fail mode
      else Ret (Vint (Int.add n1 (Int.mul (Int.repr (sizeof cenv ty)) n2)))
  | Vlong n1, Vint n2 =>
      let n3 := Cop.cast_int_long si n2
      if !Archi.ptr64 then FailureMode.fail mode
      else Ret (Vlong (Int64.add n1 (Int64.mul (Int64.repr (sizeof cenv ty)) n3)))
  | Vptr b1 ofs1, Vint n2 =>
      let n3 := Cop.ptrofs_of_int si n2
      Ret (Vptr b1 (Ptrofs.add ofs1 (Ptrofs.mul (Ptrofs.repr (sizeof cenv ty)) n3)))
  | _, _ => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias sem_add_ptr_int_c]
def sem_add_ptr_int_c := legacy_eta% (sem_add_ptr_int_c_mode (mode := .U) (eff := eff))

legacy_u_equations sem_add_ptr_int_c via sem_add_ptr_int_c_mode

def sem_add_ptr_long_c_mode (mode : FailureMode.t) (cenv : cp_cenv) (ty : Ctypes.type) (v1 v2 : val) :
    itree eff val :=
  match v1, v2 with
  | Vint n1, Vlong n2 =>
      let n3 := Int.repr (Int64.unsigned n2)
      if Archi.ptr64 then FailureMode.fail mode
      else Ret (Vint (Int.add n1 (Int.mul (Int.repr (sizeof cenv ty)) n3)))
  | Vlong n1, Vlong n2 =>
      if !Archi.ptr64 then FailureMode.fail mode
      else Ret (Vlong (Int64.add n1 (Int64.mul (Int64.repr (sizeof cenv ty)) n2)))
  | Vptr b1 ofs1, Vlong n2 =>
      let n3 := Ptrofs.of_int64 n2
      Ret (Vptr b1 (Ptrofs.add ofs1 (Ptrofs.mul (Ptrofs.repr (sizeof cenv ty)) n3)))
  | _, _ => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias sem_add_ptr_long_c]
def sem_add_ptr_long_c := legacy_eta% (sem_add_ptr_long_c_mode (mode := .U) (eff := eff))

legacy_u_equations sem_add_ptr_long_c via sem_add_ptr_long_c_mode

def sem_add_c_body_mode (mode : FailureMode.t) (cenv : cp_cenv) (v1 : val) (t1 : Ctypes.type)
    (v2 : val) (t2 : Ctypes.type) (cls : Cop.classify_add_cases) : itree eff val :=
  match cls with
  | Cop.add_case_pi ty si => (sem_add_ptr_int_c_mode (mode := mode)) cenv ty si v1 v2
  | Cop.add_case_pl ty => (sem_add_ptr_long_c_mode (mode := mode)) cenv ty v1 v2
  | Cop.add_case_ip si ty => (sem_add_ptr_int_c_mode (mode := mode)) cenv ty si v2 v1
  | Cop.add_case_lp ty => (sem_add_ptr_long_c_mode (mode := mode)) cenv ty v2 v1
  | Cop.add_default =>
      (sem_binarith_c_mode (mode := mode))
        (fun _ n1 n2 => some (Vint (Int.add n1 n2)))
        (fun _ n1 n2 => some (Vlong (Int64.add n1 n2)))
        (fun n1 n2 => some (Vfloat (Float.add n1 n2)))
        (fun n1 n2 => some (Vsingle (Float32.add n1 n2))) v1 t1 v2 t2

/-- Legacy U interface. -/
@[rocq_alias sem_add_c_body]
def sem_add_c_body := legacy_eta% (sem_add_c_body_mode (mode := .U) (eff := eff))

legacy_u_equations sem_add_c_body via sem_add_c_body_mode

def sem_add_c_mode (mode : FailureMode.t) (cenv : cp_cenv) (v1 : val) (t1 : Ctypes.type)
    (v2 : val) (t2 : Ctypes.type) : itree eff val :=
  (sem_add_c_body_mode (mode := mode)) cenv v1 t1 v2 t2 (Cop.classify_add t1 t2)

/-- Legacy U interface. -/
@[rocq_alias sem_add_c]
def sem_add_c := legacy_eta% (sem_add_c_mode (mode := .U) (eff := eff))

legacy_u_equations sem_add_c via sem_add_c_mode

def sem_sub_c_body_mode (mode : FailureMode.t) (cenv : cp_cenv) (v1 : val) (t1 : Ctypes.type)
    (v2 : val) (t2 : Ctypes.type) (cls : Cop.classify_sub_cases) : itree eff val :=
  match cls with
  | Cop.sub_case_pi ty si =>
      match v1, v2 with
      | Vint n1, Vint n2 =>
          if Archi.ptr64 then FailureMode.fail mode
          else Ret (Vint (Int.sub n1 (Int.mul (Int.repr (sizeof cenv ty)) n2)))
      | Vlong n1, Vint n2 =>
          let n3 := Cop.cast_int_long si n2
          if !Archi.ptr64 then FailureMode.fail mode
          else Ret (Vlong (Int64.sub n1 (Int64.mul (Int64.repr (sizeof cenv ty)) n3)))
      | Vptr b1 ofs1, Vint n2 =>
          let n3 := Cop.ptrofs_of_int si n2
          Ret (Vptr b1 (Ptrofs.sub ofs1 (Ptrofs.mul (Ptrofs.repr (sizeof cenv ty)) n3)))
      | _, _ => FailureMode.fail mode
  | Cop.sub_case_pp ty => FailureMode.ccall mode MemName.sub_ptr (sizeof cenv ty, v1, v2)
  | Cop.sub_case_pl ty =>
      match v1, v2 with
      | Vint n1, Vlong n2 =>
          let n3 := Int.repr (Int64.unsigned n2)
          if Archi.ptr64 then FailureMode.fail mode
          else Ret (Vint (Int.sub n1 (Int.mul (Int.repr (sizeof cenv ty)) n3)))
      | Vlong n1, Vlong n2 =>
          if !Archi.ptr64 then FailureMode.fail mode
          else Ret (Vlong (Int64.sub n1 (Int64.mul (Int64.repr (sizeof cenv ty)) n2)))
      | Vptr b1 ofs1, Vlong n2 =>
          let n3 := Ptrofs.of_int64 n2
          Ret (Vptr b1 (Ptrofs.sub ofs1 (Ptrofs.mul (Ptrofs.repr (sizeof cenv ty)) n3)))
      | _, _ => FailureMode.fail mode
  | Cop.sub_default =>
      (sem_binarith_c_mode (mode := mode))
        (fun _ n1 n2 => some (Vint (Int.sub n1 n2)))
        (fun _ n1 n2 => some (Vlong (Int64.sub n1 n2)))
        (fun n1 n2 => some (Vfloat (Float.sub n1 n2)))
        (fun n1 n2 => some (Vsingle (Float32.sub n1 n2))) v1 t1 v2 t2

/-- Legacy U interface. -/
@[rocq_alias sem_sub_c_body]
def sem_sub_c_body := legacy_eta% (sem_sub_c_body_mode (mode := .U) (eff := eff))

legacy_u_equations sem_sub_c_body via sem_sub_c_body_mode

def sem_sub_c_mode (mode : FailureMode.t) (cenv : cp_cenv) (v1 : val) (t1 : Ctypes.type)
    (v2 : val) (t2 : Ctypes.type) : itree eff val :=
  (sem_sub_c_body_mode (mode := mode)) cenv v1 t1 v2 t2 (Cop.classify_sub t1 t2)

/-- Legacy U interface. -/
@[rocq_alias sem_sub_c]
def sem_sub_c := legacy_eta% (sem_sub_c_mode (mode := .U) (eff := eff))

legacy_u_equations sem_sub_c via sem_sub_c_mode

@[rocq_alias sem_mul_c_int]
def sem_mul_c_int (_ : Ctypes.signedness) (n1 n2 : int) : Option val :=
  some (Vint (Int.mul n1 n2))

@[rocq_alias sem_mul_c_long]
def sem_mul_c_long (_ : Ctypes.signedness) (n1 n2 : int64) : Option val :=
  some (Vlong (Int64.mul n1 n2))

@[rocq_alias sem_mul_c_float]
def sem_mul_c_float (n1 n2 : float) : Option val := some (Vfloat (Float.mul n1 n2))

@[rocq_alias sem_mul_c_float32]
def sem_mul_c_float32 (n1 n2 : float32) : Option val :=
  some (Vsingle (Float32.mul n1 n2))

def sem_mul_c_mode (mode : FailureMode.t) (v1 : val) (t1 : Ctypes.type) (v2 : val) (t2 : Ctypes.type) :
    itree eff val :=
  (sem_binarith_c_mode (mode := mode)) sem_mul_c_int sem_mul_c_long sem_mul_c_float sem_mul_c_float32
    v1 t1 v2 t2

/-- Legacy U interface. -/
@[rocq_alias sem_mul_c]
def sem_mul_c := legacy_eta% (sem_mul_c_mode (mode := .U) (eff := eff))

legacy_u_equations sem_mul_c via sem_mul_c_mode

@[rocq_alias sem_div_c_int]
def sem_div_c_int (sg : Ctypes.signedness) (n1 n2 : int) : Option val :=
  match sg with
  | Ctypes.Signed =>
      if Int.eq n2 Int.zero ||
          (Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone) then none
      else some (Vint (Int.divs n1 n2))
  | Ctypes.Unsigned => if Int.eq n2 Int.zero then none else some (Vint (Int.divu n1 n2))

@[rocq_alias sem_div_c_long]
def sem_div_c_long (sg : Ctypes.signedness) (n1 n2 : int64) : Option val :=
  match sg with
  | Ctypes.Signed =>
      if Int64.eq n2 Int64.zero ||
          (Int64.eq n1 (Int64.repr Int64.min_signed) && Int64.eq n2 Int64.mone) then none
      else some (Vlong (Int64.divs n1 n2))
  | Ctypes.Unsigned =>
      if Int64.eq n2 Int64.zero then none else some (Vlong (Int64.divu n1 n2))

@[rocq_alias sem_div_c_float]
def sem_div_c_float (n1 n2 : float) : Option val := some (Vfloat (Float.div n1 n2))

@[rocq_alias sem_div_c_float32]
def sem_div_c_float32 (n1 n2 : float32) : Option val :=
  some (Vsingle (Float32.div n1 n2))

def sem_div_c_mode (mode : FailureMode.t) (v1 : val) (t1 : Ctypes.type) (v2 : val) (t2 : Ctypes.type) :
    itree eff val :=
  (sem_binarith_c_mode (mode := mode)) sem_div_c_int sem_div_c_long sem_div_c_float sem_div_c_float32
    v1 t1 v2 t2

/-- Legacy U interface. -/
@[rocq_alias sem_div_c]
def sem_div_c := legacy_eta% (sem_div_c_mode (mode := .U) (eff := eff))

legacy_u_equations sem_div_c via sem_div_c_mode

@[rocq_alias sem_mod_c_int]
def sem_mod_c_int (sg : Ctypes.signedness) (n1 n2 : int) : Option val :=
  match sg with
  | Ctypes.Signed =>
      if Int.eq n2 Int.zero ||
          (Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone) then none
      else some (Vint (Int.mods n1 n2))
  | Ctypes.Unsigned => if Int.eq n2 Int.zero then none else some (Vint (Int.modu n1 n2))

@[rocq_alias sem_mod_c_long]
def sem_mod_c_long (sg : Ctypes.signedness) (n1 n2 : int64) : Option val :=
  match sg with
  | Ctypes.Signed =>
      if Int64.eq n2 Int64.zero ||
          (Int64.eq n1 (Int64.repr Int64.min_signed) && Int64.eq n2 Int64.mone) then none
      else some (Vlong (Int64.mods n1 n2))
  | Ctypes.Unsigned =>
      if Int64.eq n2 Int64.zero then none else some (Vlong (Int64.modu n1 n2))

@[rocq_alias sem_mod_c_float]
def sem_mod_c_float (_ _ : float) : Option val := none

@[rocq_alias sem_mod_c_float32]
def sem_mod_c_float32 (_ _ : float32) : Option val := none

def sem_mod_c_mode (mode : FailureMode.t) (v1 : val) (t1 : Ctypes.type) (v2 : val) (t2 : Ctypes.type) :
    itree eff val :=
  (sem_binarith_c_mode (mode := mode)) sem_mod_c_int sem_mod_c_long sem_mod_c_float sem_mod_c_float32
    v1 t1 v2 t2

/-- Legacy U interface. -/
@[rocq_alias sem_mod_c]
def sem_mod_c := legacy_eta% (sem_mod_c_mode (mode := .U) (eff := eff))

legacy_u_equations sem_mod_c via sem_mod_c_mode

@[rocq_alias sem_and_c_int]
def sem_and_c_int (_ : Ctypes.signedness) (n1 n2 : int) : Option val :=
  some (Vint (Int.and n1 n2))

@[rocq_alias sem_and_c_long]
def sem_and_c_long (_ : Ctypes.signedness) (n1 n2 : int64) : Option val :=
  some (Vlong (Int64.and n1 n2))

@[rocq_alias sem_and_c_float]
def sem_and_c_float (_ _ : float) : Option val := none

@[rocq_alias sem_and_c_float32]
def sem_and_c_float32 (_ _ : float32) : Option val := none

def sem_and_c_mode (mode : FailureMode.t) (v1 : val) (t1 : Ctypes.type) (v2 : val) (t2 : Ctypes.type) :
    itree eff val :=
  (sem_binarith_c_mode (mode := mode)) sem_and_c_int sem_and_c_long sem_and_c_float sem_and_c_float32
    v1 t1 v2 t2

/-- Legacy U interface. -/
@[rocq_alias sem_and_c]
def sem_and_c := legacy_eta% (sem_and_c_mode (mode := .U) (eff := eff))

legacy_u_equations sem_and_c via sem_and_c_mode

@[rocq_alias sem_or_c_int]
def sem_or_c_int (_ : Ctypes.signedness) (n1 n2 : int) : Option val :=
  some (Vint (Int.or n1 n2))

@[rocq_alias sem_or_c_long]
def sem_or_c_long (_ : Ctypes.signedness) (n1 n2 : int64) : Option val :=
  some (Vlong (Int64.or n1 n2))

@[rocq_alias sem_or_c_float]
def sem_or_c_float (_ _ : float) : Option val := none

@[rocq_alias sem_or_c_float32]
def sem_or_c_float32 (_ _ : float32) : Option val := none

def sem_or_c_mode (mode : FailureMode.t) (v1 : val) (t1 : Ctypes.type) (v2 : val) (t2 : Ctypes.type) :
    itree eff val :=
  (sem_binarith_c_mode (mode := mode)) sem_or_c_int sem_or_c_long sem_or_c_float sem_or_c_float32
    v1 t1 v2 t2

/-- Legacy U interface. -/
@[rocq_alias sem_or_c]
def sem_or_c := legacy_eta% (sem_or_c_mode (mode := .U) (eff := eff))

legacy_u_equations sem_or_c via sem_or_c_mode

@[rocq_alias sem_xor_c_int]
def sem_xor_c_int (_ : Ctypes.signedness) (n1 n2 : int) : Option val :=
  some (Vint (Int.xor n1 n2))

@[rocq_alias sem_xor_c_long]
def sem_xor_c_long (_ : Ctypes.signedness) (n1 n2 : int64) : Option val :=
  some (Vlong (Int64.xor n1 n2))

@[rocq_alias sem_xor_c_float]
def sem_xor_c_float (_ _ : float) : Option val := none

@[rocq_alias sem_xor_c_float32]
def sem_xor_c_float32 (_ _ : float32) : Option val := none

def sem_xor_c_mode (mode : FailureMode.t) (v1 : val) (t1 : Ctypes.type) (v2 : val) (t2 : Ctypes.type) :
    itree eff val :=
  (sem_binarith_c_mode (mode := mode)) sem_xor_c_int sem_xor_c_long sem_xor_c_float sem_xor_c_float32
    v1 t1 v2 t2

/-- Legacy U interface. -/
@[rocq_alias sem_xor_c]
def sem_xor_c := legacy_eta% (sem_xor_c_mode (mode := .U) (eff := eff))

legacy_u_equations sem_xor_c via sem_xor_c_mode

def sem_cmp_c_body_mode (mode : FailureMode.t) (c : comparison) (v1 : val) (t1 : Ctypes.type)
    (v2 : val) (t2 : Ctypes.type) (cls : Cop.classify_cmp_cases) : itree eff val :=
  match cls with
  | Cop.cmp_case_pp =>
      b <- FailureMode.ccall mode MemName.cmp_ptr (c, v1, v2) ;;
      Ret (Val.of_bool b)
  | Cop.cmp_case_pi si =>
      match v2 with
      | Vint n2 =>
          let v2' := Vptrofs (Cop.ptrofs_of_int si n2)
          b <- FailureMode.ccall mode MemName.cmp_ptr (c, v1, v2') ;;
          Ret (Val.of_bool b)
      | Vptr _ _ =>
          if Archi.ptr64 then FailureMode.fail mode
          else b <- FailureMode.ccall mode MemName.cmp_ptr (c, v1, v2) ;; Ret (Val.of_bool b)
      | _ => FailureMode.fail mode
  | Cop.cmp_case_ip si =>
      match v1 with
      | Vint n1 =>
          let v1' := Vptrofs (Cop.ptrofs_of_int si n1)
          b <- FailureMode.ccall mode MemName.cmp_ptr (c, v1', v2) ;;
          Ret (Val.of_bool b)
      | Vptr _ _ =>
          if Archi.ptr64 then FailureMode.fail mode
          else b <- FailureMode.ccall mode MemName.cmp_ptr (c, v1, v2) ;; Ret (Val.of_bool b)
      | _ => FailureMode.fail mode
  | Cop.cmp_case_pl =>
      match v2 with
      | Vlong n2 =>
          let v2' := Vptrofs (Ptrofs.of_int64 n2)
          b <- FailureMode.ccall mode MemName.cmp_ptr (c, v1, v2') ;;
          Ret (Val.of_bool b)
      | Vptr _ _ =>
          if !Archi.ptr64 then FailureMode.fail mode
          else b <- FailureMode.ccall mode MemName.cmp_ptr (c, v1, v2) ;; Ret (Val.of_bool b)
      | _ => FailureMode.fail mode
  | Cop.cmp_case_lp =>
      match v1 with
      | Vlong n1 =>
          let v1' := Vptrofs (Ptrofs.of_int64 n1)
          b <- FailureMode.ccall mode MemName.cmp_ptr (c, v1', v2) ;;
          Ret (Val.of_bool b)
      | Vptr _ _ =>
          if !Archi.ptr64 then FailureMode.fail mode
          else b <- FailureMode.ccall mode MemName.cmp_ptr (c, v1, v2) ;; Ret (Val.of_bool b)
      | _ => FailureMode.fail mode
  | Cop.cmp_default =>
      (sem_binarith_c_mode (mode := mode))
        (fun sg n1 n2 => some (Val.of_bool
          (match sg with
          | Ctypes.Signed => Int.cmp c n1 n2
          | Ctypes.Unsigned => Int.cmpu c n1 n2)))
        (fun sg n1 n2 => some (Val.of_bool
          (match sg with
          | Ctypes.Signed => Int64.cmp c n1 n2
          | Ctypes.Unsigned => Int64.cmpu c n1 n2)))
        (fun n1 n2 => some (Val.of_bool (Float.cmp c n1 n2)))
        (fun n1 n2 => some (Val.of_bool (Float32.cmp c n1 n2))) v1 t1 v2 t2

/-- Legacy U interface. -/
@[rocq_alias sem_cmp_c_body]
def sem_cmp_c_body := legacy_eta% (sem_cmp_c_body_mode (mode := .U) (eff := eff))

legacy_u_equations sem_cmp_c_body via sem_cmp_c_body_mode

def sem_cmp_c_mode (mode : FailureMode.t) (c : comparison) (v1 : val) (t1 : Ctypes.type)
    (v2 : val) (t2 : Ctypes.type) : itree eff val :=
  (sem_cmp_c_body_mode (mode := mode)) c v1 t1 v2 t2 (Cop.classify_cmp t1 t2)

/-- Legacy U interface. -/
@[rocq_alias sem_cmp_c]
def sem_cmp_c := legacy_eta% (sem_cmp_c_mode (mode := .U) (eff := eff))

legacy_u_equations sem_cmp_c via sem_cmp_c_mode

def binary_op_c_mode (mode : FailureMode.t) (cenv : cp_cenv) (op : Cop.binary_operation)
    (v1 : val) (t1 : Ctypes.type) (v2 : val) (t2 : Ctypes.type) : itree eff val :=
  match op with
  | Cop.Oadd => (sem_add_c_mode (mode := mode)) cenv v1 t1 v2 t2
  | Cop.Osub => (sem_sub_c_mode (mode := mode)) cenv v1 t1 v2 t2
  | Cop.Omul => (sem_mul_c_mode (mode := mode)) v1 t1 v2 t2
  | Cop.Odiv => (sem_div_c_mode (mode := mode)) v1 t1 v2 t2
  | Cop.Omod => (sem_mod_c_mode (mode := mode)) v1 t1 v2 t2
  | Cop.Oand => (sem_and_c_mode (mode := mode)) v1 t1 v2 t2
  | Cop.Oor => (sem_or_c_mode (mode := mode)) v1 t1 v2 t2
  | Cop.Oxor => (sem_xor_c_mode (mode := mode)) v1 t1 v2 t2
  | Cop.Oshl => (FailureMode.unwrap mode (Cop.sem_shl v1 t1 v2 t2))
  | Cop.Oshr => (FailureMode.unwrap mode (Cop.sem_shr v1 t1 v2 t2))
  | Cop.Oeq => (sem_cmp_c_mode (mode := mode)) Ceq v1 t1 v2 t2
  | Cop.One => (sem_cmp_c_mode (mode := mode)) Cne v1 t1 v2 t2
  | Cop.Olt => (sem_cmp_c_mode (mode := mode)) Clt v1 t1 v2 t2
  | Cop.Ogt => (sem_cmp_c_mode (mode := mode)) Cgt v1 t1 v2 t2
  | Cop.Ole => (sem_cmp_c_mode (mode := mode)) Cle v1 t1 v2 t2
  | Cop.Oge => (sem_cmp_c_mode (mode := mode)) Cge v1 t1 v2 t2

/-- Legacy U interface. -/
@[rocq_alias binary_op_c]
def binary_op_c := legacy_eta% (binary_op_c_mode (mode := .U) (eff := eff))

legacy_u_equations binary_op_c via binary_op_c_mode

/-- Syntax-directed expression evaluation. Expanding the lvalue helper exposes
its subexpression calls to Lean's structural termination checker. -/
def eval_expr_c_mode (mode : FailureMode.t) (expr : Clight.expr) : itree eff val :=
  match expr with
  | Clight.Econst_int i _ => Ret (Vint i)
  | Clight.Econst_float f _ => Ret (Vfloat f)
  | Clight.Econst_single f _ => Ret (Vsingle f)
  | Clight.Econst_long i _ => Ret (Vlong i)
  | Clight.Etempvar id _ => (FailureMode.unwrap mode (alist_find id le))
  | Clight.Eaddrof a _ =>
      (inline_recursion% (_eval_lvalue_c_mode (mode := mode)) genv ce e
        (eval_expr_c_mode (mode := mode)) a)
  | Clight.Eunop op a _ =>
      v <- (eval_expr_c_mode (mode := mode)) a ;;
      (unary_op_c_mode (mode := mode)) op v (Clight.typeof a)
  | Clight.Ebinop op a1 a2 _ =>
      v1 <- (eval_expr_c_mode (mode := mode)) a1 ;;
      v2 <- (eval_expr_c_mode (mode := mode)) a2 ;;
      (binary_op_c_mode (mode := mode)) ce op v1 (Clight.typeof a1) v2 (Clight.typeof a2)
  | Clight.Ecast a ty =>
      v <- (eval_expr_c_mode (mode := mode)) a ;;
      (sem_cast_c_mode (mode := mode)) v (Clight.typeof a) ty
  | Clight.Esizeof ty1 _ => Ret (Vptrofs (Ptrofs.repr (sizeof ce ty1)))
  | Clight.Ealignof ty1 _ => Ret (Vptrofs (Ptrofs.repr (alignof ce ty1)))
  | a =>
      vp <- (inline_recursion% (_eval_lvalue_c_mode (mode := mode)) genv ce e
        (eval_expr_c_mode (mode := mode)) a) ;;
      v <- (deref_loc_c_mode (mode := mode)) (Clight.typeof a) vp ;;
      Ret v

termination_by structural expr

/-- Legacy U interface. -/
@[rocq_alias eval_expr_c]
def eval_expr_c := legacy_eta% (eval_expr_c_mode (mode := .U) (eff := eff))

legacy_u_equations eval_expr_c via eval_expr_c_mode

def eval_lvalue_c_mode (mode : FailureMode.t) (a : Clight.expr) : itree eff val :=
  (_eval_lvalue_c_mode (mode := mode)) genv ce e ((eval_expr_c_mode (mode := mode)) genv ce e le) a

/-- Legacy U interface. -/
@[rocq_alias eval_lvalue_c]
def eval_lvalue_c := legacy_eta% (eval_lvalue_c_mode (mode := .U) (eff := eff))

legacy_u_equations eval_lvalue_c via eval_lvalue_c_mode

def eval_exprlist_c_mode (mode : FailureMode.t) : List Clight.expr → Ctypes.typelist → itree eff (List val)
  | [], Ctypes.Tnil => Ret []
  | e1 :: es', Ctypes.Tcons ty ts' =>
      v1 <- (eval_expr_c_mode (mode := mode)) genv ce e le e1 ;;
      vs <- (eval_exprlist_c_mode (mode := mode)) es' ts' ;;
      v1' <- (sem_cast_c_mode (mode := mode)) v1 (Clight.typeof e1) ty ;;
      Ret (v1' :: vs)
  | _, _ => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias eval_exprlist_c]
def eval_exprlist_c := legacy_eta% (eval_exprlist_c_mode (mode := .U) (eff := eff))

legacy_u_equations eval_exprlist_c via eval_exprlist_c_mode

theorem eval_expr_c_unfold_syntax {eff : CRIS.iEvent.{0}}
    [callE.{0} -< eff] [coreE.{0} -< eff]
    (genv : CRIS.GEnv.t.{0}) (ce : cp_cenv) (e : cp_env) (le : cp_tenv)
    (a : Clight.expr) :
    eval_expr_c (eff := eff) genv ce e le a =
      match a with
      | Clight.Econst_int i _ => Ret (Vint i)
      | Clight.Econst_float f _ => Ret (Vfloat f)
      | Clight.Econst_single f _ => Ret (Vsingle f)
      | Clight.Econst_long i _ => Ret (Vlong i)
      | Clight.Etempvar id _ => ((alist_find id le)?)
      | Clight.Eaddrof a _ => eval_lvalue_c genv ce e le a
      | Clight.Eunop op a _ =>
          v <- eval_expr_c genv ce e le a ;;
          unary_op_c op v (Clight.typeof a)
      | Clight.Ebinop op a1 a2 _ =>
          v1 <- eval_expr_c genv ce e le a1 ;;
          v2 <- eval_expr_c genv ce e le a2 ;;
          binary_op_c ce op v1 (Clight.typeof a1) v2 (Clight.typeof a2)
      | Clight.Ecast a ty =>
          v <- eval_expr_c genv ce e le a ;;
          sem_cast_c v (Clight.typeof a) ty
      | Clight.Esizeof ty1 _ => Ret (Vptrofs (Ptrofs.repr (sizeof ce ty1)))
      | Clight.Ealignof ty1 _ => Ret (Vptrofs (Ptrofs.repr (alignof ce ty1)))
      | a =>
          vp <- eval_lvalue_c genv ce e le a ;;
          v <- deref_loc_c (Clight.typeof a) vp ;;
          Ret v := by
  set_option smartUnfolding false in
    cases a <;> rw [eval_expr_c.eq_def] <;> rfl

/-- Constructor equations keep syntax-directed proof steps local. -/
theorem eval_expr_c_const_int (i : int) (ty : Ctypes.type) :
    eval_expr_c (eff := eff) genv ce e le (Clight.Econst_int i ty) = Ret (Vint i) := by
  rw [eval_expr_c_unfold_syntax]

theorem eval_expr_c_tempvar (id : ident) (ty : Ctypes.type) :
    eval_expr_c (eff := eff) genv ce e le (Clight.Etempvar id ty) = unwrapU (alist_find id le) := by
  rw [eval_expr_c_unfold_syntax]

theorem eval_expr_c_binop (op : Cop.binary_operation) (a b : Clight.expr) (ty : Ctypes.type) :
    eval_expr_c (eff := eff) genv ce e le (Clight.Ebinop op a b ty) =
      (v1 <- eval_expr_c genv ce e le a ;;
       v2 <- eval_expr_c genv ce e le b ;;
       binary_op_c ce op v1 (Clight.typeof a) v2 (Clight.typeof b)) := by
  rw [eval_expr_c_unfold_syntax]

theorem eval_expr_c_cast (a : Clight.expr) (ty : Ctypes.type) :
    eval_expr_c (eff := eff) genv ce e le (Clight.Ecast a ty) =
      (v <- eval_expr_c genv ce e le a ;;
       sem_cast_c v (Clight.typeof a) ty) := by
  rw [eval_expr_c_unfold_syntax]

end Clight

end

end ClightPlus
