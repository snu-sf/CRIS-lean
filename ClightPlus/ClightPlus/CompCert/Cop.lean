/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Ctypes
public import ClightPlus.CompCert.IntPtrRel
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # CompCert C operators -/

namespace ClightPlus.Cop

open Ctypes

@[rocq_alias Cop.unary_operation]
inductive unary_operation : Type where
  | Onotbool
  | Onotint
  | Oneg
  | Oabsfloat
  deriving DecidableEq, Repr

export unary_operation (Onotbool Onotint Oneg Oabsfloat)

@[rocq_alias Cop.binary_operation]
inductive binary_operation : Type where
  | Oadd
  | Osub
  | Omul
  | Odiv
  | Omod
  | Oand
  | Oor
  | Oxor
  | Oshl
  | Oshr
  | Oeq
  | One
  | Olt
  | Ogt
  | Ole
  | Oge
  deriving DecidableEq, Repr

export binary_operation
  (Oadd Osub Omul Odiv Omod Oand Oor Oxor Oshl Oshr Oeq One Olt Ogt Ole Oge)

@[rocq_alias Cop.incr_or_decr]
inductive incr_or_decr : Type where
  | Incr
  | Decr
  deriving DecidableEq, Repr

export incr_or_decr (Incr Decr)

@[rocq_alias Cop.classify_cast_cases]
inductive classify_cast_cases : Type where
  | cast_case_pointer2int
  | cast_case_pointer
  | cast_case_i2i (sz2 : intsize) (si2 : signedness)
  | cast_case_f2f
  | cast_case_s2s
  | cast_case_f2s
  | cast_case_s2f
  | cast_case_i2f (si1 : signedness)
  | cast_case_i2s (si1 : signedness)
  | cast_case_f2i (sz2 : intsize) (si2 : signedness)
  | cast_case_s2i (sz2 : intsize) (si2 : signedness)
  | cast_case_l2l
  | cast_case_i2l (si1 : signedness)
  | cast_case_l2i (sz2 : intsize) (si2 : signedness)
  | cast_case_l2f (si1 : signedness)
  | cast_case_l2s (si1 : signedness)
  | cast_case_f2l (si2 : signedness)
  | cast_case_s2l (si2 : signedness)
  | cast_case_i2bool
  | cast_case_l2bool
  | cast_case_f2bool
  | cast_case_s2bool
  | cast_case_struct (id1 id2 : ClightPlus.ident)
  | cast_case_union (id1 id2 : ClightPlus.ident)
  | cast_case_void
  | cast_case_default
  deriving DecidableEq, Repr

export classify_cast_cases
  (cast_case_pointer2int cast_case_pointer cast_case_i2i cast_case_f2f cast_case_s2s
    cast_case_f2s cast_case_s2f cast_case_i2f cast_case_i2s cast_case_f2i cast_case_s2i
    cast_case_l2l cast_case_i2l cast_case_l2i cast_case_l2f cast_case_l2s cast_case_f2l
    cast_case_s2l cast_case_i2bool cast_case_l2bool cast_case_f2bool cast_case_s2bool
    cast_case_struct cast_case_union cast_case_void cast_case_default)

@[rocq_alias Cop.classify_cast]
def classify_cast : type → type → classify_cast_cases
  | _, Ctypes.Tvoid => cast_case_void
  | Ctypes.Tint _ _ _, Ctypes.Tint IBool _ _ => cast_case_i2bool
  | Ctypes.Tlong _ _, Ctypes.Tint IBool _ _ => cast_case_l2bool
  | Ctypes.Tfloat F64 _, Ctypes.Tint IBool _ _ => cast_case_f2bool
  | Ctypes.Tfloat F32 _, Ctypes.Tint IBool _ _ => cast_case_s2bool
  | Ctypes.Tpointer _ _, Ctypes.Tint IBool _ _
  | Ctypes.Tarray _ _ _, Ctypes.Tint IBool _ _
  | Ctypes.Tfunction _ _ _, Ctypes.Tint IBool _ _ =>
      if Archi.ptr64 then cast_case_l2bool else cast_case_i2bool
  | Ctypes.Tint _ _ _, Ctypes.Tint sz2 si2 _ =>
      if Archi.ptr64 then cast_case_i2i sz2 si2
      else if sz2 = I32 then cast_case_pointer
      else cast_case_i2i sz2 si2
  | Ctypes.Tlong _ _, Ctypes.Tint sz2 si2 _ => cast_case_l2i sz2 si2
  | Ctypes.Tfloat F64 _, Ctypes.Tint sz2 si2 _ => cast_case_f2i sz2 si2
  | Ctypes.Tfloat F32 _, Ctypes.Tint sz2 si2 _ => cast_case_s2i sz2 si2
  | Ctypes.Tpointer _ _, Ctypes.Tint sz2 si2 _
  | Ctypes.Tarray _ _ _, Ctypes.Tint sz2 si2 _
  | Ctypes.Tfunction _ _ _, Ctypes.Tint sz2 si2 _ =>
      if Archi.ptr64 then cast_case_l2i sz2 si2
      else if sz2 = I32 then cast_case_pointer2int
      else cast_case_i2i sz2 si2
  | Ctypes.Tlong _ _, Ctypes.Tlong _ _ => if Archi.ptr64 then cast_case_pointer else cast_case_l2l
  | Ctypes.Tint _ si1 _, Ctypes.Tlong _ _ => cast_case_i2l si1
  | Ctypes.Tfloat F64 _, Ctypes.Tlong si2 _ => cast_case_f2l si2
  | Ctypes.Tfloat F32 _, Ctypes.Tlong si2 _ => cast_case_s2l si2
  | Ctypes.Tpointer _ _, Ctypes.Tlong si2 _
  | Ctypes.Tarray _ _ _, Ctypes.Tlong si2 _
  | Ctypes.Tfunction _ _ _, Ctypes.Tlong si2 _ =>
      if Archi.ptr64 then cast_case_pointer2int else cast_case_i2l si2
  | Ctypes.Tint _ si1 _, Ctypes.Tfloat F64 _ => cast_case_i2f si1
  | Ctypes.Tint _ si1 _, Ctypes.Tfloat F32 _ => cast_case_i2s si1
  | Ctypes.Tlong si1 _, Ctypes.Tfloat F64 _ => cast_case_l2f si1
  | Ctypes.Tlong si1 _, Ctypes.Tfloat F32 _ => cast_case_l2s si1
  | Ctypes.Tfloat F64 _, Ctypes.Tfloat F64 _ => cast_case_f2f
  | Ctypes.Tfloat F32 _, Ctypes.Tfloat F32 _ => cast_case_s2s
  | Ctypes.Tfloat F32 _, Ctypes.Tfloat F64 _ => cast_case_s2f
  | Ctypes.Tfloat F64 _, Ctypes.Tfloat F32 _ => cast_case_f2s
  | Ctypes.Tint _ si _, Ctypes.Tpointer _ _ =>
      if Archi.ptr64 then cast_case_i2l si else cast_case_pointer
  | Ctypes.Tlong _ _, Ctypes.Tpointer _ _ =>
      if Archi.ptr64 then cast_case_pointer else cast_case_l2i I32 Unsigned
  | Ctypes.Tpointer _ _, Ctypes.Tpointer _ _
  | Ctypes.Tarray _ _ _, Ctypes.Tpointer _ _
  | Ctypes.Tfunction _ _ _, Ctypes.Tpointer _ _ => cast_case_pointer
  | Ctypes.Tstruct id1 _, Ctypes.Tstruct id2 _ => cast_case_struct id1 id2
  | Ctypes.Tunion id1 _, Ctypes.Tunion id2 _ => cast_case_union id1 id2
  | _, _ => cast_case_default

@[rocq_alias Cop.cast_int_int]
def cast_int_int : intsize → signedness → int → int
  | I8, Signed, i => Int.sign_ext 8 i
  | I8, Unsigned, i => Int.zero_ext 8 i
  | I16, Signed, i => Int.sign_ext 16 i
  | I16, Unsigned, i => Int.zero_ext 16 i
  | I32, _, i => i
  | IBool, _, i => if Int.eq i Int.zero then Int.zero else Int.one

@[rocq_alias Cop.cast_int_float]
def cast_int_float : signedness → int → float
  | Signed, i => Float.of_int i
  | Unsigned, i => Float.of_intu i

@[rocq_alias Cop.cast_float_int]
def cast_float_int : signedness → float → Option int
  | Signed, f => Float.to_int f
  | Unsigned, f => Float.to_intu f

@[rocq_alias Cop.cast_int_single]
def cast_int_single : signedness → int → float32
  | Signed, i => Float32.of_int i
  | Unsigned, i => Float32.of_intu i

@[rocq_alias Cop.cast_single_int]
def cast_single_int : signedness → float32 → Option int
  | Signed, f => Float32.to_int f
  | Unsigned, f => Float32.to_intu f

@[rocq_alias Cop.cast_int_long]
def cast_int_long : signedness → int → int64
  | Signed, i => Int64.repr (Int.signed i)
  | Unsigned, i => Int64.repr (Int.unsigned i)

@[rocq_alias Cop.cast_long_float]
def cast_long_float : signedness → int64 → float
  | Signed, i => Float.of_long i
  | Unsigned, i => Float.of_longu i

@[rocq_alias Cop.cast_long_single]
def cast_long_single : signedness → int64 → float32
  | Signed, i => Float32.of_long i
  | Unsigned, i => Float32.of_longu i

@[rocq_alias Cop.cast_float_long]
def cast_float_long : signedness → float → Option int64
  | Signed, f => Float.to_long f
  | Unsigned, f => Float.to_longu f

@[rocq_alias Cop.cast_single_long]
def cast_single_long : signedness → float32 → Option int64
  | Signed, f => Float32.to_long f
  | Unsigned, f => Float32.to_longu f

@[rocq_alias Cop.sem_cast]
def sem_cast (v : val) (t1 t2 : type) (m : mem) : Option val :=
  match classify_cast t1 t2 with
  | cast_case_pointer | cast_case_pointer2int =>
      match v with
      | Vptr _ _ => some v
      | Vint _ => if Archi.ptr64 then none else some v
      | Vlong _ => if Archi.ptr64 then some v else none
      | _ => none
  | cast_case_i2i sz2 si2 =>
      match v with
      | Vint i => some (Vint (cast_int_int sz2 si2 i))
      | _ => none
  | cast_case_f2f =>
      match v with
      | Vfloat f => some (Vfloat f)
      | _ => none
  | cast_case_s2s =>
      match v with
      | Vsingle f => some (Vsingle f)
      | _ => none
  | cast_case_s2f =>
      match v with
      | Vsingle f => some (Vfloat (Float.of_single f))
      | _ => none
  | cast_case_f2s =>
      match v with
      | Vfloat f => some (Vsingle (Float.to_single f))
      | _ => none
  | cast_case_i2f si1 =>
      match v with
      | Vint i => some (Vfloat (cast_int_float si1 i))
      | _ => none
  | cast_case_i2s si1 =>
      match v with
      | Vint i => some (Vsingle (cast_int_single si1 i))
      | _ => none
  | cast_case_f2i sz2 si2 =>
      match v with
      | Vfloat f =>
          match cast_float_int si2 f with
          | some i => some (Vint (cast_int_int sz2 si2 i))
          | none => none
      | _ => none
  | cast_case_s2i sz2 si2 =>
      match v with
      | Vsingle f =>
          match cast_single_int si2 f with
          | some i => some (Vint (cast_int_int sz2 si2 i))
          | none => none
      | _ => none
  | cast_case_i2bool =>
      match v with
      | Vint n => some (Vint (if Int.eq n Int.zero then Int.zero else Int.one))
      | Vptr b ofs =>
          if Archi.ptr64 then none
          else if Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) then some Vone
          else none
      | _ => none
  | cast_case_l2bool =>
      match v with
      | Vlong n => some (Vint (if Int64.eq n Int64.zero then Int.zero else Int.one))
      | Vptr b ofs =>
          if !Archi.ptr64 then none
          else if Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) then some Vone
          else none
      | _ => none
  | cast_case_f2bool =>
      match v with
      | Vfloat f => some (Vint (if Float.cmp Ceq f Float.zero then Int.zero else Int.one))
      | _ => none
  | cast_case_s2bool =>
      match v with
      | Vsingle f =>
          some (Vint (if Float32.cmp Ceq f Float32.zero then Int.zero else Int.one))
      | _ => none
  | cast_case_l2l =>
      match v with
      | Vlong n => some (Vlong n)
      | _ => none
  | cast_case_i2l si =>
      match v with
      | Vint n => some (Vlong (cast_int_long si n))
      | _ => none
  | cast_case_l2i sz si =>
      match v with
      | Vlong n => some (Vint (cast_int_int sz si (Int.repr (Int64.unsigned n))))
      | _ => none
  | cast_case_l2f si1 =>
      match v with
      | Vlong i => some (Vfloat (cast_long_float si1 i))
      | _ => none
  | cast_case_l2s si1 =>
      match v with
      | Vlong i => some (Vsingle (cast_long_single si1 i))
      | _ => none
  | cast_case_f2l si2 =>
      match v with
      | Vfloat f =>
          match cast_float_long si2 f with
          | some i => some (Vlong i)
          | none => none
      | _ => none
  | cast_case_s2l si2 =>
      match v with
      | Vsingle f =>
          match cast_single_long si2 f with
          | some i => some (Vlong i)
          | none => none
      | _ => none
  | cast_case_struct id1 id2 | cast_case_union id1 id2 =>
      match v with
      | Vptr _ _ => if id1 = id2 then some v else none
      | _ => none
  | cast_case_void => some v
  | cast_case_default => none

@[rocq_alias Cop.classify_bool_cases]
inductive classify_bool_cases : Type where
  | bool_case_i
  | bool_case_l
  | bool_case_f
  | bool_case_s
  | bool_default
  deriving DecidableEq, Repr

export classify_bool_cases (bool_case_i bool_case_l bool_case_f bool_case_s bool_default)

@[rocq_alias Cop.classify_bool]
def classify_bool (ty : type) : classify_bool_cases :=
  match typeconv ty with
  | Ctypes.Tint _ _ _ => bool_case_i
  | Ctypes.Tpointer _ _ => if Archi.ptr64 then bool_case_l else bool_case_i
  | Ctypes.Tfloat F64 _ => bool_case_f
  | Ctypes.Tfloat F32 _ => bool_case_s
  | Ctypes.Tlong _ _ => bool_case_l
  | _ => bool_default

@[rocq_alias Cop.bool_val]
def bool_val (v : val) (t : type) (m : mem) : Option Bool :=
  match classify_bool t with
  | bool_case_i =>
      match v with
      | Vint n => some (!(Int.eq n Int.zero))
      | Vptr b ofs =>
          if Archi.ptr64 then none
          else if Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) then some true
          else none
      | _ => none
  | bool_case_l =>
      match v with
      | Vlong n => some (!(Int64.eq n Int64.zero))
      | Vptr b ofs =>
          if !Archi.ptr64 then none
          else if Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) then some true
          else none
      | _ => none
  | bool_case_f =>
      match v with
      | Vfloat f => some (!(Float.cmp Ceq f Float.zero))
      | _ => none
  | bool_case_s =>
      match v with
      | Vsingle f => some (!(Float32.cmp Ceq f Float32.zero))
      | _ => none
  | bool_default => none

@[rocq_alias Cop.sem_notbool]
def sem_notbool (v : val) (ty : type) (m : mem) : Option val :=
  (bool_val v ty m).map (fun b => Val.of_bool (!b))

@[rocq_alias Cop.classify_neg_cases]
inductive classify_neg_cases : Type where
  | neg_case_i (s : signedness)
  | neg_case_f
  | neg_case_s
  | neg_case_l (s : signedness)
  | neg_default
  deriving DecidableEq, Repr

export classify_neg_cases (neg_case_i neg_case_f neg_case_s neg_case_l neg_default)

@[rocq_alias Cop.classify_neg]
def classify_neg : type → classify_neg_cases
  | Ctypes.Tint I32 Unsigned _ => neg_case_i Unsigned
  | Ctypes.Tint _ _ _ => neg_case_i Signed
  | Ctypes.Tfloat F64 _ => neg_case_f
  | Ctypes.Tfloat F32 _ => neg_case_s
  | Ctypes.Tlong si _ => neg_case_l si
  | _ => neg_default

@[rocq_alias Cop.sem_neg]
def sem_neg (v : val) (ty : type) : Option val :=
  match classify_neg ty, v with
  | neg_case_i _, Vint n => some (Vint (Int.neg n))
  | neg_case_f, Vfloat f => some (Vfloat (Float.neg f))
  | neg_case_s, Vsingle f => some (Vsingle (Float32.neg f))
  | neg_case_l _, Vlong n => some (Vlong (Int64.neg n))
  | _, _ => none

@[rocq_alias Cop.sem_absfloat]
def sem_absfloat (v : val) (ty : type) : Option val :=
  match classify_neg ty, v with
  | neg_case_i sg, Vint n => some (Vfloat (Float.abs (cast_int_float sg n)))
  | neg_case_f, Vfloat f => some (Vfloat (Float.abs f))
  | neg_case_s, Vsingle f => some (Vfloat (Float.abs (Float.of_single f)))
  | neg_case_l sg, Vlong n => some (Vfloat (Float.abs (cast_long_float sg n)))
  | _, _ => none

@[rocq_alias Cop.classify_notint_cases]
inductive classify_notint_cases : Type where
  | notint_case_i (s : signedness)
  | notint_case_l (s : signedness)
  | notint_default
  deriving DecidableEq, Repr

export classify_notint_cases (notint_case_i notint_case_l notint_default)

@[rocq_alias Cop.classify_notint]
def classify_notint : type → classify_notint_cases
  | Ctypes.Tint I32 Unsigned _ => notint_case_i Unsigned
  | Ctypes.Tint _ _ _ => notint_case_i Signed
  | Ctypes.Tlong si _ => notint_case_l si
  | _ => notint_default

@[rocq_alias Cop.sem_notint]
def sem_notint (v : val) (ty : type) : Option val :=
  match classify_notint ty, v with
  | notint_case_i _, Vint n => some (Vint (Int.not n))
  | notint_case_l _, Vlong n => some (Vlong (Int64.not n))
  | _, _ => none

@[rocq_alias Cop.binarith_cases]
inductive binarith_cases : Type where
  | bin_case_i (s : signedness)
  | bin_case_l (s : signedness)
  | bin_case_f
  | bin_case_s
  | bin_default
  deriving DecidableEq, Repr

export binarith_cases (bin_case_i bin_case_l bin_case_f bin_case_s bin_default)

@[rocq_alias Cop.classify_binarith]
def classify_binarith : type → type → binarith_cases
  | Ctypes.Tint I32 Unsigned _, Ctypes.Tint _ _ _ => bin_case_i Unsigned
  | Ctypes.Tint _ _ _, Ctypes.Tint I32 Unsigned _ => bin_case_i Unsigned
  | Ctypes.Tint _ _ _, Ctypes.Tint _ _ _ => bin_case_i Signed
  | Ctypes.Tlong Signed _, Ctypes.Tlong Signed _ => bin_case_l Signed
  | Ctypes.Tlong _ _, Ctypes.Tlong _ _ => bin_case_l Unsigned
  | Ctypes.Tlong sg _, Ctypes.Tint _ _ _ => bin_case_l sg
  | Ctypes.Tint _ _ _, Ctypes.Tlong sg _ => bin_case_l sg
  | Ctypes.Tfloat F32 _, Ctypes.Tfloat F32 _ => bin_case_s
  | Ctypes.Tfloat _ _, Ctypes.Tfloat _ _ => bin_case_f
  | Ctypes.Tfloat F64 _, Ctypes.Tint _ _ _
  | Ctypes.Tfloat F64 _, Ctypes.Tlong _ _
  | Ctypes.Tint _ _ _, Ctypes.Tfloat F64 _
  | Ctypes.Tlong _ _, Ctypes.Tfloat F64 _ => bin_case_f
  | Ctypes.Tfloat F32 _, Ctypes.Tint _ _ _
  | Ctypes.Tfloat F32 _, Ctypes.Tlong _ _
  | Ctypes.Tint _ _ _, Ctypes.Tfloat F32 _
  | Ctypes.Tlong _ _, Ctypes.Tfloat F32 _ => bin_case_s
  | _, _ => bin_default

@[rocq_alias Cop.binarith_type]
def binarith_type : binarith_cases → type
  | bin_case_i sg => Ctypes.Tint I32 sg noattr
  | bin_case_l sg => Ctypes.Tlong sg noattr
  | bin_case_f => Ctypes.Tfloat F64 noattr
  | bin_case_s => Ctypes.Tfloat F32 noattr
  | bin_default => Ctypes.Tvoid

@[rocq_alias Cop.sem_binarith]
def sem_binarith
    (sem_int : signedness → int → int → Option val)
    (sem_long : signedness → int64 → int64 → Option val)
    (sem_float : float → float → Option val)
    (sem_single : float32 → float32 → Option val)
    (v1 : val) (t1 : type) (v2 : val) (t2 : type) (m : mem) : Option val :=
  let c := classify_binarith t1 t2
  let t := binarith_type c
  match sem_cast v1 t1 t m with
  | none => none
  | some v1' =>
      match sem_cast v2 t2 t m with
      | none => none
      | some v2' =>
          match c, v1', v2' with
          | bin_case_i sg, Vint n1, Vint n2 => sem_int sg n1 n2
          | bin_case_l sg, Vlong n1, Vlong n2 => sem_long sg n1 n2
          | bin_case_f, Vfloat n1, Vfloat n2 => sem_float n1 n2
          | bin_case_s, Vsingle n1, Vsingle n2 => sem_single n1 n2
          | _, _, _ => none

@[rocq_alias Cop.classify_add_cases]
inductive classify_add_cases : Type where
  | add_case_pi (ty : type) (si : signedness)
  | add_case_pl (ty : type)
  | add_case_ip (si : signedness) (ty : type)
  | add_case_lp (ty : type)
  | add_default
  deriving DecidableEq, Repr

export classify_add_cases (add_case_pi add_case_pl add_case_ip add_case_lp add_default)

@[rocq_alias Cop.classify_add]
def classify_add (ty1 ty2 : type) : classify_add_cases :=
  match typeconv ty1, typeconv ty2 with
  | Ctypes.Tpointer ty _, Ctypes.Tint _ si _ => add_case_pi ty si
  | Ctypes.Tpointer ty _, Ctypes.Tlong _ _ => add_case_pl ty
  | Ctypes.Tint _ si _, Ctypes.Tpointer ty _ => add_case_ip si ty
  | Ctypes.Tlong _ _, Ctypes.Tpointer ty _ => add_case_lp ty
  | _, _ => add_default

@[rocq_alias Cop.ptrofs_of_int]
def ptrofs_of_int : signedness → int → ptrofs
  | Signed, n => Ptrofs.of_ints n
  | Unsigned, n => Ptrofs.of_intu n

@[rocq_alias Cop.sem_add_ptr_int]
def sem_add_ptr_int (cenv : composite_env) (ty : type) (si : signedness)
    (v1 v2 : val) : Option val :=
  match v1, v2 with
  | Vptr b1 ofs1, Vint n2 =>
      let n2 := ptrofs_of_int si n2
      some (Vptr b1
        (Ptrofs.add ofs1 (Ptrofs.mul (Ptrofs.repr (Ctypes.sizeof cenv ty)) n2)))
  | Vint n1, Vint n2 =>
      if Archi.ptr64 then none
      else some (Vint (Int.add n1 (Int.mul (Int.repr (Ctypes.sizeof cenv ty)) n2)))
  | Vlong n1, Vint n2 =>
      let n2 := cast_int_long si n2
      if Archi.ptr64 then
        some (Vlong (Int64.add n1
          (Int64.mul (Int64.repr (Ctypes.sizeof cenv ty)) n2)))
      else none
  | _, _ => none

@[rocq_alias Cop.sem_add_ptr_long]
def sem_add_ptr_long (cenv : composite_env) (ty : type) (v1 v2 : val) :
    Option val :=
  match v1, v2 with
  | Vptr b1 ofs1, Vlong n2 =>
      let n2 := Ptrofs.of_int64 n2
      some (Vptr b1
        (Ptrofs.add ofs1 (Ptrofs.mul (Ptrofs.repr (Ctypes.sizeof cenv ty)) n2)))
  | Vint n1, Vlong n2 =>
      let n2 := Int.repr (Int64.unsigned n2)
      if Archi.ptr64 then none
      else some (Vint (Int.add n1 (Int.mul (Int.repr (Ctypes.sizeof cenv ty)) n2)))
  | Vlong n1, Vlong n2 =>
      if Archi.ptr64 then
        some (Vlong (Int64.add n1
          (Int64.mul (Int64.repr (Ctypes.sizeof cenv ty)) n2)))
      else none
  | _, _ => none

@[rocq_alias Cop.sem_add]
def sem_add (cenv : composite_env) (v1 : val) (t1 : type)
    (v2 : val) (t2 : type) (m : mem) : Option val :=
  match classify_add t1 t2 with
  | add_case_pi ty si => sem_add_ptr_int cenv ty si v1 v2
  | add_case_pl ty => sem_add_ptr_long cenv ty v1 v2
  | add_case_ip si ty => sem_add_ptr_int cenv ty si v2 v1
  | add_case_lp ty => sem_add_ptr_long cenv ty v2 v1
  | add_default =>
      sem_binarith
        (fun _ n1 n2 => some (Vint (Int.add n1 n2)))
        (fun _ n1 n2 => some (Vlong (Int64.add n1 n2)))
        (fun n1 n2 => some (Vfloat (Float.add n1 n2)))
        (fun n1 n2 => some (Vsingle (Float32.add n1 n2)))
        v1 t1 v2 t2 m

@[rocq_alias Cop.classify_sub_cases]
inductive classify_sub_cases : Type where
  | sub_case_pi (ty : type) (si : signedness)
  | sub_case_pp (ty : type)
  | sub_case_pl (ty : type)
  | sub_default
  deriving DecidableEq, Repr

export classify_sub_cases (sub_case_pi sub_case_pp sub_case_pl sub_default)

@[rocq_alias Cop.classify_sub]
def classify_sub (ty1 ty2 : type) : classify_sub_cases :=
  match typeconv ty1, typeconv ty2 with
  | Ctypes.Tpointer ty _, Ctypes.Tint _ si _ => sub_case_pi ty si
  | Ctypes.Tpointer ty _, Ctypes.Tpointer _ _ => sub_case_pp ty
  | Ctypes.Tpointer ty _, Ctypes.Tlong _ _ => sub_case_pl ty
  | _, _ => sub_default

@[rocq_alias Cop.classify_shift_cases]
inductive classify_shift_cases : Type where
  | shift_case_ii (s : signedness)
  | shift_case_ll (s : signedness)
  | shift_case_il (s : signedness)
  | shift_case_li (s : signedness)
  | shift_default
  deriving DecidableEq, Repr

export classify_shift_cases
  (shift_case_ii shift_case_ll shift_case_il shift_case_li shift_default)

@[rocq_alias Cop.classify_shift]
def classify_shift (ty1 ty2 : type) : classify_shift_cases :=
  match typeconv ty1, typeconv ty2 with
  | Ctypes.Tint I32 Unsigned _, Ctypes.Tint _ _ _ => shift_case_ii Unsigned
  | Ctypes.Tint _ _ _, Ctypes.Tint _ _ _ => shift_case_ii Signed
  | Ctypes.Tint I32 Unsigned _, Ctypes.Tlong _ _ => shift_case_il Unsigned
  | Ctypes.Tint _ _ _, Ctypes.Tlong _ _ => shift_case_il Signed
  | Ctypes.Tlong s _, Ctypes.Tint _ _ _ => shift_case_li s
  | Ctypes.Tlong s _, Ctypes.Tlong _ _ => shift_case_ll s
  | _, _ => shift_default

@[rocq_alias Cop.sem_shift]
def sem_shift
    (sem_int : signedness → int → int → int)
    (sem_long : signedness → int64 → int64 → int64)
    (v1 : val) (t1 : type) (v2 : val) (t2 : type) : Option val :=
  match classify_shift t1 t2, v1, v2 with
  | shift_case_ii sg, Vint n1, Vint n2 =>
      if Int.ltu n2 Int.iwordsize then some (Vint (sem_int sg n1 n2)) else none
  | shift_case_il sg, Vint n1, Vlong n2 =>
      if Int64.ltu n2 (Int64.repr 32) then some (Vint (sem_int sg n1 (Int64.loword n2)))
      else none
  | shift_case_li sg, Vlong n1, Vint n2 =>
      if Int.ltu n2 Int64.iwordsize' then
        some (Vlong (sem_long sg n1 (Int64.repr (Int.unsigned n2))))
      else none
  | shift_case_ll sg, Vlong n1, Vlong n2 =>
      if Int64.ltu n2 Int64.iwordsize then some (Vlong (sem_long sg n1 n2)) else none
  | _, _, _ => none

@[rocq_alias Cop.sem_shl]
def sem_shl (v1 : val) (t1 : type) (v2 : val) (t2 : type) : Option val :=
  sem_shift (fun _ n1 n2 => Int.shl n1 n2) (fun _ n1 n2 => Int64.shl n1 n2)
    v1 t1 v2 t2

@[rocq_alias Cop.sem_shr]
def sem_shr (v1 : val) (t1 : type) (v2 : val) (t2 : type) : Option val :=
  sem_shift
    (fun sg n1 n2 => match sg with | Signed => Int.shr n1 n2 | Unsigned => Int.shru n1 n2)
    (fun sg n1 n2 => match sg with | Signed => Int64.shr n1 n2 | Unsigned => Int64.shru n1 n2)
    v1 t1 v2 t2

@[rocq_alias Cop.classify_cmp_cases]
inductive classify_cmp_cases : Type where
  | cmp_case_pp
  | cmp_case_pi (si : signedness)
  | cmp_case_ip (si : signedness)
  | cmp_case_pl
  | cmp_case_lp
  | cmp_default
  deriving DecidableEq, Repr

export classify_cmp_cases
  (cmp_case_pp cmp_case_pi cmp_case_ip cmp_case_pl cmp_case_lp cmp_default)

@[rocq_alias Cop.classify_cmp]
def classify_cmp (ty1 ty2 : type) : classify_cmp_cases :=
  match typeconv ty1, typeconv ty2 with
  | Ctypes.Tpointer _ _, Ctypes.Tpointer _ _ => cmp_case_pp
  | Ctypes.Tpointer _ _, Ctypes.Tint _ si _ => cmp_case_pi si
  | Ctypes.Tint _ si _, Ctypes.Tpointer _ _ => cmp_case_ip si
  | Ctypes.Tpointer _ _, Ctypes.Tlong _ _ => cmp_case_pl
  | Ctypes.Tlong _ _, Ctypes.Tpointer _ _ => cmp_case_lp
  | _, _ => cmp_default

@[rocq_alias Cop.classify_fun_cases]
inductive classify_fun_cases : Type where
  | fun_case_f (targs : typelist) (tres : type) (cc : calling_convention)
  | fun_default
  deriving DecidableEq, Repr

export classify_fun_cases (fun_case_f fun_default)

@[rocq_alias Cop.classify_fun]
def classify_fun : type → classify_fun_cases
  | Ctypes.Tfunction args res cc => fun_case_f args res cc
  | Ctypes.Tpointer (Ctypes.Tfunction args res cc) _ => fun_case_f args res cc
  | _ => fun_default

@[rocq_alias Cop.classify_switch_cases]
inductive classify_switch_cases : Type where
  | switch_case_i
  | switch_case_l
  | switch_default
  deriving DecidableEq, Repr

export classify_switch_cases (switch_case_i switch_case_l switch_default)

@[rocq_alias Cop.classify_switch]
def classify_switch : type → classify_switch_cases
  | Ctypes.Tint .. => switch_case_i
  | Ctypes.Tlong .. => switch_case_l
  | _ => switch_default

@[rocq_alias Cop.sem_switch_arg]
def sem_switch_arg (v : val) (ty : type) : Option _root_.Int :=
  match classify_switch ty with
  | switch_case_i => match v with | Vint n => some (Int.unsigned n) | _ => none
  | switch_case_l => match v with | Vlong n => some (Int64.unsigned n) | _ => none
  | switch_default => none

@[rocq_alias Cop._sem_ptr_sub]
def _sem_ptr_sub : val → val → Option ptrofs
  | Vint n1, Vint n2 =>
      if !Archi.ptr64 then some (Ptrofs.of_int (Int.sub n1 n2)) else none
  | Vlong n1, Vlong n2 =>
      if Archi.ptr64 then some (Ptrofs.of_int64 (Int64.sub n1 n2)) else none
  | Vptr b1 ofs1, Vptr b2 ofs2 =>
      if b1 = b2 then some (Ptrofs.sub ofs1 ofs2) else none
  | _, _ => none

@[rocq_alias Cop._sem_ptr_sub_join]
def _sem_ptr_sub_join (v1 v2 : val) (m : mem) : Option ptrofs :=
  match _sem_ptr_sub (to_ptr_val m v1) (to_ptr_val m v2),
      _sem_ptr_sub (to_int_val m v1) (to_int_val m v2) with
  | some n1, some n2 => if Ptrofs.eq n1 n2 then some n1 else none
  | some n1, none => some n1
  | none, some n2 => some n2
  | none, none => none

@[rocq_alias Cop._sem_ptr_sub_join_common]
def _sem_ptr_sub_join_common : val → val → mem → Option ptrofs
  | v1@(Vint _), v2@(Vint _), _
  | v1@(Vlong _), v2@(Vlong _), _
  | v1@(Vptr _ _), v2@(Vptr _ _), _ => _sem_ptr_sub v1 v2
  | v1@(Vptr _ _), v2@(Vint _), m
  | v1@(Vint _), v2@(Vptr _ _), m
  | v1@(Vptr _ _), v2@(Vlong _), m
  | v1@(Vlong _), v2@(Vptr _ _), m => _sem_ptr_sub_join v1 v2 m
  | _, _, _ => none

@[rocq_alias Cop.sem_sub]
def sem_sub (cenv : composite_env) (v1 : val) (t1 : type)
    (v2 : val) (t2 : type) (m : mem) : Option val :=
  match classify_sub t1 t2 with
  | sub_case_pi ty si =>
      match v1, v2 with
      | Vptr b1 ofs1, Vint n2 =>
          let n2 := ptrofs_of_int si n2
          some (Vptr b1
            (Ptrofs.sub ofs1 (Ptrofs.mul (Ptrofs.repr (Ctypes.sizeof cenv ty)) n2)))
      | Vint n1, Vint n2 =>
          if Archi.ptr64 then none
          else some (Vint (Int.sub n1 (Int.mul (Int.repr (Ctypes.sizeof cenv ty)) n2)))
      | Vlong n1, Vint n2 =>
          let n2 := cast_int_long si n2
          if Archi.ptr64 then
            some (Vlong (Int64.sub n1
              (Int64.mul (Int64.repr (Ctypes.sizeof cenv ty)) n2)))
          else none
      | _, _ => none
  | sub_case_pl ty =>
      match v1, v2 with
      | Vptr b1 ofs1, Vlong n2 =>
          let n2 := Ptrofs.of_int64 n2
          some (Vptr b1
            (Ptrofs.sub ofs1 (Ptrofs.mul (Ptrofs.repr (Ctypes.sizeof cenv ty)) n2)))
      | Vint n1, Vlong n2 =>
          let n2 := Int.repr (Int64.unsigned n2)
          if Archi.ptr64 then none
          else some (Vint (Int.sub n1 (Int.mul (Int.repr (Ctypes.sizeof cenv ty)) n2)))
      | Vlong n1, Vlong n2 =>
          if Archi.ptr64 then
            some (Vlong (Int64.sub n1
              (Int64.mul (Int64.repr (Ctypes.sizeof cenv ty)) n2)))
          else none
      | _, _ => none
  | sub_case_pp ty =>
      match _sem_ptr_sub_join_common v1 v2 m with
      | some n =>
          let sz := Ctypes.sizeof cenv ty
          if 0 < sz ∧ sz ≤ Ptrofs.max_signed then
            some (Vptrofs (Ptrofs.divs n (Ptrofs.repr sz)))
          else none
      | none => none
  | sub_default =>
      sem_binarith
        (fun _ n1 n2 => some (Vint (Int.sub n1 n2)))
        (fun _ n1 n2 => some (Vlong (Int64.sub n1 n2)))
        (fun n1 n2 => some (Vfloat (Float.sub n1 n2)))
        (fun n1 n2 => some (Vsingle (Float32.sub n1 n2)))
        v1 t1 v2 t2 m

@[rocq_alias Cop.sem_mul]
def sem_mul (v1 : val) (t1 : type) (v2 : val) (t2 : type) (m : mem) :
    Option val :=
  sem_binarith
    (fun _ n1 n2 => some (Vint (Int.mul n1 n2)))
    (fun _ n1 n2 => some (Vlong (Int64.mul n1 n2)))
    (fun n1 n2 => some (Vfloat (Float.mul n1 n2)))
    (fun n1 n2 => some (Vsingle (Float32.mul n1 n2)))
    v1 t1 v2 t2 m

@[rocq_alias Cop.sem_div]
def sem_div (v1 : val) (t1 : type) (v2 : val) (t2 : type) (m : mem) :
    Option val :=
  sem_binarith
    (fun sg n1 n2 =>
      match sg with
      | Signed =>
          if Int.eq n2 Int.zero ||
              (Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone) then none
          else some (Vint (Int.divs n1 n2))
      | Unsigned =>
          if Int.eq n2 Int.zero then none else some (Vint (Int.divu n1 n2)))
    (fun sg n1 n2 =>
      match sg with
      | Signed =>
          if Int64.eq n2 Int64.zero ||
              (Int64.eq n1 (Int64.repr Int64.min_signed) && Int64.eq n2 Int64.mone) then none
          else some (Vlong (Int64.divs n1 n2))
      | Unsigned =>
          if Int64.eq n2 Int64.zero then none else some (Vlong (Int64.divu n1 n2)))
    (fun n1 n2 => some (Vfloat (Float.div n1 n2)))
    (fun n1 n2 => some (Vsingle (Float32.div n1 n2)))
    v1 t1 v2 t2 m

@[rocq_alias Cop.sem_mod]
def sem_mod (v1 : val) (t1 : type) (v2 : val) (t2 : type) (m : mem) :
    Option val :=
  sem_binarith
    (fun sg n1 n2 =>
      match sg with
      | Signed =>
          if Int.eq n2 Int.zero ||
              (Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone) then none
          else some (Vint (Int.mods n1 n2))
      | Unsigned =>
          if Int.eq n2 Int.zero then none else some (Vint (Int.modu n1 n2)))
    (fun sg n1 n2 =>
      match sg with
      | Signed =>
          if Int64.eq n2 Int64.zero ||
              (Int64.eq n1 (Int64.repr Int64.min_signed) && Int64.eq n2 Int64.mone) then none
          else some (Vlong (Int64.mods n1 n2))
      | Unsigned =>
          if Int64.eq n2 Int64.zero then none else some (Vlong (Int64.modu n1 n2)))
    (fun _ _ => none)
    (fun _ _ => none)
    v1 t1 v2 t2 m

@[rocq_alias Cop.sem_and]
def sem_and (v1 : val) (t1 : type) (v2 : val) (t2 : type) (m : mem) :
    Option val :=
  sem_binarith
    (fun _ n1 n2 => some (Vint (Int.and n1 n2)))
    (fun _ n1 n2 => some (Vlong (Int64.and n1 n2)))
    (fun _ _ => none)
    (fun _ _ => none)
    v1 t1 v2 t2 m

@[rocq_alias Cop.sem_or]
def sem_or (v1 : val) (t1 : type) (v2 : val) (t2 : type) (m : mem) :
    Option val :=
  sem_binarith
    (fun _ n1 n2 => some (Vint (Int.or n1 n2)))
    (fun _ n1 n2 => some (Vlong (Int64.or n1 n2)))
    (fun _ _ => none)
    (fun _ _ => none)
    v1 t1 v2 t2 m

@[rocq_alias Cop.sem_xor]
def sem_xor (v1 : val) (t1 : type) (v2 : val) (t2 : type) (m : mem) :
    Option val :=
  sem_binarith
    (fun _ n1 n2 => some (Vint (Int.xor n1 n2)))
    (fun _ n1 n2 => some (Vlong (Int64.xor n1 n2)))
    (fun _ _ => none)
    (fun _ _ => none)
    v1 t1 v2 t2 m

@[rocq_alias Cop.cmp_ptr]
def cmp_ptr (m : mem) (c : comparison) (v1 v2 : val) : Option val :=
  Option.map Val.of_bool
    (if Archi.ptr64 then cmplu_join_common m c v1 v2
     else cmpu_join_common m c v1 v2)

@[rocq_alias Cop.sem_cmp]
def sem_cmp (c : comparison) (v1 : val) (t1 : type)
    (v2 : val) (t2 : type) (m : mem) : Option val :=
  match classify_cmp t1 t2 with
  | cmp_case_pp => cmp_ptr m c v1 v2
  | cmp_case_pi si =>
      match v2 with
      | Vint n2 => cmp_ptr m c v1 (Vptrofs (ptrofs_of_int si n2))
      | Vptr _ _ => if Archi.ptr64 then none else cmp_ptr m c v1 v2
      | _ => none
  | cmp_case_ip si =>
      match v1 with
      | Vint n1 => cmp_ptr m c (Vptrofs (ptrofs_of_int si n1)) v2
      | Vptr _ _ => if Archi.ptr64 then none else cmp_ptr m c v1 v2
      | _ => none
  | cmp_case_pl =>
      match v2 with
      | Vlong n2 => cmp_ptr m c v1 (Vptrofs (Ptrofs.of_int64 n2))
      | Vptr _ _ => if Archi.ptr64 then cmp_ptr m c v1 v2 else none
      | _ => none
  | cmp_case_lp =>
      match v1 with
      | Vlong n1 => cmp_ptr m c (Vptrofs (Ptrofs.of_int64 n1)) v2
      | Vptr _ _ => if Archi.ptr64 then cmp_ptr m c v1 v2 else none
      | _ => none
  | cmp_default =>
      sem_binarith
        (fun sg n1 n2 => some (Val.of_bool
          (match sg with
          | Signed => Int.cmp c n1 n2
          | Unsigned => Int.cmpu c n1 n2)))
        (fun sg n1 n2 => some (Val.of_bool
          (match sg with
          | Signed => Int64.cmp c n1 n2
          | Unsigned => Int64.cmpu c n1 n2)))
        (fun n1 n2 => some (Val.of_bool (Float.cmp c n1 n2)))
        (fun n1 n2 => some (Val.of_bool (Float32.cmp c n1 n2)))
        v1 t1 v2 t2 m

@[rocq_alias Cop.sem_unary_operation]
def sem_unary_operation
    (op : unary_operation) (v : val) (ty : type) (m : mem) : Option val :=
  match op with
  | Onotbool => sem_notbool v ty m
  | Onotint => sem_notint v ty
  | Oneg => sem_neg v ty
  | Oabsfloat => sem_absfloat v ty

@[rocq_alias Cop.sem_binary_operation]
def sem_binary_operation (cenv : composite_env) (op : binary_operation)
    (v1 : val) (t1 : type) (v2 : val) (t2 : type) (m : mem) : Option val :=
  match op with
  | Oadd => sem_add cenv v1 t1 v2 t2 m
  | Osub => sem_sub cenv v1 t1 v2 t2 m
  | Omul => sem_mul v1 t1 v2 t2 m
  | Omod => sem_mod v1 t1 v2 t2 m
  | Odiv => sem_div v1 t1 v2 t2 m
  | Oand => sem_and v1 t1 v2 t2 m
  | Oor => sem_or v1 t1 v2 t2 m
  | Oxor => sem_xor v1 t1 v2 t2 m
  | Oshl => sem_shl v1 t1 v2 t2
  | Oshr => sem_shr v1 t1 v2 t2
  | Oeq => sem_cmp Ceq v1 t1 v2 t2 m
  | One => sem_cmp Cne v1 t1 v2 t2 m
  | Olt => sem_cmp Clt v1 t1 v2 t2 m
  | Ogt => sem_cmp Cgt v1 t1 v2 t2 m
  | Ole => sem_cmp Cle v1 t1 v2 t2 m
  | Oge => sem_cmp Cge v1 t1 v2 t2 m

/-! ## Values obtained by casting to a given type -/

@[rocq_alias Cop.val_casted]
inductive val_casted : val → Ctypes.type → Prop where
  | val_casted_int (sz : intsize) (si : signedness) (attr : Ctypes.attr)
      (n : int) (CAST : cast_int_int sz si n = n) :
      val_casted (Vint n) (Ctypes.Tint sz si attr)
  | val_casted_float (attr : Ctypes.attr) (n : float) :
      val_casted (Vfloat n) (Ctypes.Tfloat F64 attr)
  | val_casted_single (attr : Ctypes.attr) (n : float32) :
      val_casted (Vsingle n) (Ctypes.Tfloat F32 attr)
  | val_casted_long (si : signedness) (attr : Ctypes.attr) (n : int64) :
      val_casted (Vlong n) (Ctypes.Tlong si attr)
  | val_casted_ptr_ptr (b : block) (ofs : ptrofs) (ty : Ctypes.type)
      (attr : Ctypes.attr) :
      val_casted (Vptr b ofs) (Ctypes.Tpointer ty attr)
  | val_casted_int_ptr (n : int) (ty : Ctypes.type) (attr : Ctypes.attr)
      (PTR64 : Archi.ptr64 = false) :
      val_casted (Vint n) (Ctypes.Tpointer ty attr)
  | val_casted_ptr_int (b : block) (ofs : ptrofs) (si : signedness)
      (attr : Ctypes.attr) (PTR64 : Archi.ptr64 = false) :
      val_casted (Vptr b ofs) (Ctypes.Tint I32 si attr)
  | val_casted_long_ptr (n : int64) (ty : Ctypes.type) (attr : Ctypes.attr)
      (PTR64 : Archi.ptr64 = true) :
      val_casted (Vlong n) (Ctypes.Tpointer ty attr)
  | val_casted_ptr_long (b : block) (ofs : ptrofs) (si : signedness)
      (attr : Ctypes.attr) (PTR64 : Archi.ptr64 = true) :
      val_casted (Vptr b ofs) (Ctypes.Tlong si attr)
  | val_casted_struct (id : ident) (attr : Ctypes.attr)
      (b : block) (ofs : ptrofs) :
      val_casted (Vptr b ofs) (Ctypes.Tstruct id attr)
  | val_casted_union (id : ident) (attr : Ctypes.attr)
      (b : block) (ofs : ptrofs) :
      val_casted (Vptr b ofs) (Ctypes.Tunion id attr)
  | val_casted_void (v : val) : val_casted v Ctypes.Tvoid

export val_casted
  (val_casted_int val_casted_float val_casted_single val_casted_long
    val_casted_ptr_ptr val_casted_int_ptr val_casted_ptr_int
    val_casted_long_ptr val_casted_ptr_long val_casted_struct
    val_casted_union val_casted_void)

@[rocq_alias Cop.cast_int_int_idem]
theorem cast_int_int_idem (sz : intsize) (sg : signedness) (i : int) :
    cast_int_int sz sg (cast_int_int sz sg i) = cast_int_int sz sg i := by
  cases sz with
  | I8 =>
      cases sg with
      | Signed => exact Int.sign_ext_idem 8 i (by omega)
      | Unsigned => exact Int.zero_ext_idem 8 i (by omega)
  | I16 =>
      cases sg with
      | Signed => exact Int.sign_ext_idem 16 i (by omega)
      | Unsigned => exact Int.zero_ext_idem 16 i (by omega)
  | I32 => rfl
  | IBool =>
      cases sg <;> simp only [cast_int_int]
      all_goals
        have HONE : Int.eq Int.one Int.zero = false := by
          cases heq : Int.eq Int.one Int.zero with
          | false => rfl
          | true =>
              exact False.elim (Int.one_not_zero
                (Int.same_if_eq Int.one Int.zero heq))
        by_cases hzero : Int.eq i Int.zero = true
        · simp only [hzero, if_true, Int.eq_true]
        · have hfalse : Int.eq i Int.zero = false := by
            exact Bool.eq_false_of_not_eq_true hzero
          simp only [hfalse, Bool.false_eq_true, if_false, HONE]

private theorem cast_int_bool_value (sg : signedness) (b : Bool) :
    cast_int_int IBool sg (if b then Int.zero else Int.one) =
      (if b then Int.zero else Int.one) := by
  have HONE : Int.eq Int.one Int.zero = false := by
    cases heq : Int.eq Int.one Int.zero with
    | false => rfl
    | true =>
        exact False.elim (Int.one_not_zero
          (Int.same_if_eq Int.one Int.zero heq))
  cases sg <;> cases b <;>
    simp only [cast_int_int, Bool.false_eq_true, if_false, if_true,
      Int.eq_true, HONE]

private theorem val_casted_cast_int (sz : intsize) (si : signedness)
    (attr : Ctypes.attr) (n : int) :
    val_casted (Vint (cast_int_int sz si n))
      (Ctypes.Tint sz si attr) := by
  exact val_casted_int sz si attr (cast_int_int sz si n)
    (cast_int_int_idem sz si n)

private theorem val_casted_bool_value (si : signedness)
    (attr : Ctypes.attr) (b : Bool) :
    val_casted (Vint (if b then Int.zero else Int.one))
      (Ctypes.Tint IBool si attr) := by
  exact val_casted_int IBool si attr
    (if b then Int.zero else Int.one) (cast_int_bool_value si b)

@[rocq_alias Cop.cast_val_is_casted]
theorem cast_val_is_casted (v : val) (ty ty' : Ctypes.type)
    (v' : val) (m : mem) (CAST : sem_cast v ty ty' m = some v') :
    val_casted v' ty' := by
  cases ty'
  case Tvoid =>
    simp only [sem_cast, classify_cast, Option.some.injEq] at CAST
    subst v'
    exact val_casted_void v
  case Tint sz si attr =>
    cases ty with
    | Tvoid =>
        simp [sem_cast, classify_cast] at CAST
    | Tint sz1 si1 attr1 =>
        cases sz with
        | IBool =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            case Vint n =>
              subst v'
              exact val_casted_bool_value si attr (Int.eq n Int.zero)
        | I8 =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            case Vint n =>
              subst v'
              exact val_casted_cast_int I8 si attr n
        | I16 =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            case Vint n =>
              subst v'
              exact val_casted_cast_int I16 si attr n
        | I32 =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            case Vint n =>
              subst v'
              exact val_casted_cast_int I32 si attr n
    | Tlong si1 attr1 =>
        cases sz with
        | IBool =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            · rename_i n
              subst v'
              exact val_casted_bool_value si attr
                (Int64.eq n Int64.zero)
            · rename_i b ofs
              cases valid : Mem.weak_valid_pointer m b
                  (Ptrofs.unsigned ofs) <;> simp [valid] at CAST
              subst v'
              simpa only [if_false] using!
                val_casted_bool_value si attr false
        | I8 =>
            cases v <;> simp [sem_cast, classify_cast] at CAST
            case Vlong n =>
              subst v'
              exact val_casted_cast_int I8 si attr
                (Int.repr (Int64.unsigned n))
        | I16 =>
            cases v <;> simp [sem_cast, classify_cast] at CAST
            case Vlong n =>
              subst v'
              exact val_casted_cast_int I16 si attr
                (Int.repr (Int64.unsigned n))
        | I32 =>
            cases v <;> simp [sem_cast, classify_cast] at CAST
            case Vlong n =>
              subst v'
              exact val_casted_cast_int I32 si attr
                (Int.repr (Int64.unsigned n))
    | Tfloat fs attr1 =>
        cases sz with
        | IBool =>
            cases fs with
            | F32 =>
                cases v <;> simp [sem_cast, classify_cast] at CAST
                case Vsingle f =>
                  subst v'
                  exact val_casted_bool_value si attr
                    (Float32.cmp Ceq f Float32.zero)
            | F64 =>
                cases v <;> simp [sem_cast, classify_cast] at CAST
                case Vfloat f =>
                  subst v'
                  exact val_casted_bool_value si attr
                    (Float.cmp Ceq f Float.zero)
        | I8 =>
            cases fs with
            | F32 =>
                cases v <;> simp [sem_cast, classify_cast] at CAST
                case Vsingle f =>
                  cases conv : cast_single_int si f with
                  | none => simp [conv] at CAST
                  | some n =>
                      simp [conv] at CAST
                      subst v'
                      exact val_casted_cast_int I8 si attr n
            | F64 =>
                cases v <;> simp [sem_cast, classify_cast] at CAST
                case Vfloat f =>
                  cases conv : cast_float_int si f with
                  | none => simp [conv] at CAST
                  | some n =>
                      simp [conv] at CAST
                      subst v'
                      exact val_casted_cast_int I8 si attr n
        | I16 =>
            cases fs with
            | F32 =>
                cases v <;> simp [sem_cast, classify_cast] at CAST
                case Vsingle f =>
                  cases conv : cast_single_int si f with
                  | none => simp [conv] at CAST
                  | some n =>
                      simp [conv] at CAST
                      subst v'
                      exact val_casted_cast_int I16 si attr n
            | F64 =>
                cases v <;> simp [sem_cast, classify_cast] at CAST
                case Vfloat f =>
                  cases conv : cast_float_int si f with
                  | none => simp [conv] at CAST
                  | some n =>
                      simp [conv] at CAST
                      subst v'
                      exact val_casted_cast_int I16 si attr n
        | I32 =>
            cases fs with
            | F32 =>
                cases v <;> simp [sem_cast, classify_cast] at CAST
                case Vsingle f =>
                  cases conv : cast_single_int si f with
                  | none => simp [conv] at CAST
                  | some n =>
                      simp [conv] at CAST
                      subst v'
                      exact val_casted_cast_int I32 si attr n
            | F64 =>
                cases v <;> simp [sem_cast, classify_cast] at CAST
                case Vfloat f =>
                  cases conv : cast_float_int si f with
                  | none => simp [conv] at CAST
                  | some n =>
                      simp [conv] at CAST
                      subst v'
                      exact val_casted_cast_int I32 si attr n
    | Tpointer ty1 attr1 =>
        cases sz with
        | IBool =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            · rename_i n
              subst v'
              exact val_casted_bool_value si attr
                (Int64.eq n Int64.zero)
            · rename_i b ofs
              cases valid : Mem.weak_valid_pointer m b
                  (Ptrofs.unsigned ofs) <;> simp [valid] at CAST
              subst v'
              simpa only [if_false] using!
                val_casted_bool_value si attr false
        | I8 =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            case Vlong n =>
              subst v'
              exact val_casted_cast_int I8 si attr
                (Int.repr (Int64.unsigned n))
        | I16 =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            case Vlong n =>
              subst v'
              exact val_casted_cast_int I16 si attr
                (Int.repr (Int64.unsigned n))
        | I32 =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            case Vlong n =>
              subst v'
              exact val_casted_cast_int I32 si attr
                (Int.repr (Int64.unsigned n))
    | Tarray ty1 n attr1 =>
        cases sz with
        | IBool =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            · rename_i n
              subst v'
              exact val_casted_bool_value si attr
                (Int64.eq n Int64.zero)
            · rename_i b ofs
              cases valid : Mem.weak_valid_pointer m b
                  (Ptrofs.unsigned ofs) <;> simp [valid] at CAST
              subst v'
              simpa only [if_false] using!
                val_casted_bool_value si attr false
        | I8 =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            case Vlong n =>
              subst v'
              exact val_casted_cast_int I8 si attr
                (Int.repr (Int64.unsigned n))
        | I16 =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            case Vlong n =>
              subst v'
              exact val_casted_cast_int I16 si attr
                (Int.repr (Int64.unsigned n))
        | I32 =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            case Vlong n =>
              subst v'
              exact val_casted_cast_int I32 si attr
                (Int.repr (Int64.unsigned n))
    | Tfunction args res cc =>
        cases sz with
        | IBool =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            · rename_i n
              subst v'
              exact val_casted_bool_value si attr
                (Int64.eq n Int64.zero)
            · rename_i b ofs
              cases valid : Mem.weak_valid_pointer m b
                  (Ptrofs.unsigned ofs) <;> simp [valid] at CAST
              subst v'
              simpa only [if_false] using!
                val_casted_bool_value si attr false
        | I8 =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            case Vlong n =>
              subst v'
              exact val_casted_cast_int I8 si attr
                (Int.repr (Int64.unsigned n))
        | I16 =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            case Vlong n =>
              subst v'
              exact val_casted_cast_int I16 si attr
                (Int.repr (Int64.unsigned n))
        | I32 =>
            cases v <;>
              simp [sem_cast, classify_cast, Archi.ptr64] at CAST
            case Vlong n =>
              subst v'
              exact val_casted_cast_int I32 si attr
                (Int.repr (Int64.unsigned n))
    | Tstruct id attr1 =>
        simp [sem_cast, classify_cast] at CAST
    | Tunion id attr1 =>
        simp [sem_cast, classify_cast] at CAST
  case Tlong si attr =>
    cases ty with
    | Tvoid => simp [sem_cast, classify_cast] at CAST
    | Tint sz1 si1 attr1 =>
        cases v <;> simp [sem_cast, classify_cast] at CAST
        case Vint n =>
          subst v'
          exact val_casted_long si attr (cast_int_long si1 n)
    | Tlong si1 attr1 =>
        cases v <;>
          simp [sem_cast, classify_cast, Archi.ptr64] at CAST
        · rename_i n
          subst v'
          exact val_casted_long si attr n
        · rename_i b ofs
          subst v'
          exact val_casted_ptr_long b ofs si attr (by
            simp only [Archi.ptr64])
    | Tfloat fs attr1 =>
        cases fs with
        | F32 =>
            cases v <;> simp [sem_cast, classify_cast] at CAST
            case Vsingle f =>
              cases conv : cast_single_long si f with
              | none => simp [conv] at CAST
              | some n =>
                  simp [conv] at CAST
                  subst v'
                  exact val_casted_long si attr n
        | F64 =>
            cases v <;> simp [sem_cast, classify_cast] at CAST
            case Vfloat f =>
              cases conv : cast_float_long si f with
              | none => simp [conv] at CAST
              | some n =>
                  simp [conv] at CAST
                  subst v'
                  exact val_casted_long si attr n
    | Tpointer ty1 attr1 =>
        cases v <;>
          simp [sem_cast, classify_cast, Archi.ptr64] at CAST
        · rename_i n
          subst v'
          exact val_casted_long si attr n
        · rename_i b ofs
          subst v'
          exact val_casted_ptr_long b ofs si attr (by
            simp only [Archi.ptr64])
    | Tarray ty1 n attr1 =>
        cases v <;>
          simp [sem_cast, classify_cast, Archi.ptr64] at CAST
        · rename_i n
          subst v'
          exact val_casted_long si attr n
        · rename_i b ofs
          subst v'
          exact val_casted_ptr_long b ofs si attr (by
            simp only [Archi.ptr64])
    | Tfunction args res cc =>
        cases v <;>
          simp [sem_cast, classify_cast, Archi.ptr64] at CAST
        · rename_i n
          subst v'
          exact val_casted_long si attr n
        · rename_i b ofs
          subst v'
          exact val_casted_ptr_long b ofs si attr (by
            simp only [Archi.ptr64])
    | Tstruct id attr1 => simp [sem_cast, classify_cast] at CAST
    | Tunion id attr1 => simp [sem_cast, classify_cast] at CAST
  case Tfloat fs attr =>
    cases fs with
    | F32 =>
        cases ty with
        | Tvoid => simp [sem_cast, classify_cast] at CAST
        | Tint sz1 si1 attr1 =>
            cases v <;> simp [sem_cast, classify_cast] at CAST
            case Vint n =>
              subst v'
              exact val_casted_single attr (cast_int_single si1 n)
        | Tlong si1 attr1 =>
            cases v <;> simp [sem_cast, classify_cast] at CAST
            case Vlong n =>
              subst v'
              exact val_casted_single attr (cast_long_single si1 n)
        | Tfloat fs1 attr1 =>
            cases fs1 with
            | F32 =>
                cases v <;> simp [sem_cast, classify_cast] at CAST
                case Vsingle f =>
                  subst v'
                  exact val_casted_single attr f
            | F64 =>
                cases v <;> simp [sem_cast, classify_cast] at CAST
                case Vfloat f =>
                  subst v'
                  exact val_casted_single attr (Float.to_single f)
        | Tpointer ty1 attr1 => simp [sem_cast, classify_cast] at CAST
        | Tarray ty1 n attr1 => simp [sem_cast, classify_cast] at CAST
        | Tfunction args res cc => simp [sem_cast, classify_cast] at CAST
        | Tstruct id attr1 => simp [sem_cast, classify_cast] at CAST
        | Tunion id attr1 => simp [sem_cast, classify_cast] at CAST
    | F64 =>
        cases ty with
        | Tvoid => simp [sem_cast, classify_cast] at CAST
        | Tint sz1 si1 attr1 =>
            cases v <;> simp [sem_cast, classify_cast] at CAST
            case Vint n =>
              subst v'
              exact val_casted_float attr (cast_int_float si1 n)
        | Tlong si1 attr1 =>
            cases v <;> simp [sem_cast, classify_cast] at CAST
            case Vlong n =>
              subst v'
              exact val_casted_float attr (cast_long_float si1 n)
        | Tfloat fs1 attr1 =>
            cases fs1 with
            | F32 =>
                cases v <;> simp [sem_cast, classify_cast] at CAST
                case Vsingle f =>
                  subst v'
                  exact val_casted_float attr (Float.of_single f)
            | F64 =>
                cases v <;> simp [sem_cast, classify_cast] at CAST
                case Vfloat f =>
                  subst v'
                  exact val_casted_float attr f
        | Tpointer ty1 attr1 => simp [sem_cast, classify_cast] at CAST
        | Tarray ty1 n attr1 => simp [sem_cast, classify_cast] at CAST
        | Tfunction args res cc => simp [sem_cast, classify_cast] at CAST
        | Tstruct id attr1 => simp [sem_cast, classify_cast] at CAST
        | Tunion id attr1 => simp [sem_cast, classify_cast] at CAST
  case Tpointer ty2 attr =>
    cases ty with
    | Tvoid => simp [sem_cast, classify_cast] at CAST
    | Tint sz1 si1 attr1 =>
        cases v <;>
          simp [sem_cast, classify_cast, Archi.ptr64] at CAST
        case Vint n =>
          subst v'
          exact val_casted_long_ptr (cast_int_long si1 n) ty2 attr (by
            simp only [Archi.ptr64])
    | Tlong si1 attr1 =>
        cases v <;>
          simp [sem_cast, classify_cast, Archi.ptr64] at CAST
        · rename_i n
          subst v'
          exact val_casted_long_ptr n ty2 attr (by
            simp only [Archi.ptr64])
        · rename_i b ofs
          subst v'
          exact val_casted_ptr_ptr b ofs ty2 attr
    | Tfloat fs attr1 => simp [sem_cast, classify_cast] at CAST
    | Tpointer ty1 attr1 =>
        cases v <;>
          simp [sem_cast, classify_cast, Archi.ptr64] at CAST
        · rename_i n
          subst v'
          exact val_casted_long_ptr n ty2 attr (by
            simp only [Archi.ptr64])
        · rename_i b ofs
          subst v'
          exact val_casted_ptr_ptr b ofs ty2 attr
    | Tarray ty1 n attr1 =>
        cases v <;>
          simp [sem_cast, classify_cast, Archi.ptr64] at CAST
        · rename_i n
          subst v'
          exact val_casted_long_ptr n ty2 attr (by
            simp only [Archi.ptr64])
        · rename_i b ofs
          subst v'
          exact val_casted_ptr_ptr b ofs ty2 attr
    | Tfunction args res cc =>
        cases v <;>
          simp [sem_cast, classify_cast, Archi.ptr64] at CAST
        · rename_i n
          subst v'
          exact val_casted_long_ptr n ty2 attr (by
            simp only [Archi.ptr64])
        · rename_i b ofs
          subst v'
          exact val_casted_ptr_ptr b ofs ty2 attr
    | Tstruct id attr1 => simp [sem_cast, classify_cast] at CAST
    | Tunion id attr1 => simp [sem_cast, classify_cast] at CAST
  case Tarray ty2 n attr =>
    simp [sem_cast, classify_cast] at CAST
  case Tfunction args2 res2 cc2 =>
    simp [sem_cast, classify_cast] at CAST
  case Tstruct id2 attr =>
    cases ty with
    | Tvoid => simp [sem_cast, classify_cast] at CAST
    | Tint sz si attr1 => simp [sem_cast, classify_cast] at CAST
    | Tlong si attr1 => simp [sem_cast, classify_cast] at CAST
    | Tfloat fs attr1 => simp [sem_cast, classify_cast] at CAST
    | Tpointer ty attr1 => simp [sem_cast, classify_cast] at CAST
    | Tarray ty n attr1 => simp [sem_cast, classify_cast] at CAST
    | Tfunction args res cc => simp [sem_cast, classify_cast] at CAST
    | Tstruct id1 attr1 =>
        cases v <;> simp [sem_cast, classify_cast] at CAST
        case Vptr b ofs =>
          rcases CAST with ⟨heq, heqv⟩
          subst id1
          subst v'
          exact val_casted_struct id2 attr b ofs
    | Tunion id attr1 => simp [sem_cast, classify_cast] at CAST
  case Tunion id2 attr =>
    cases ty with
    | Tvoid => simp [sem_cast, classify_cast] at CAST
    | Tint sz si attr1 => simp [sem_cast, classify_cast] at CAST
    | Tlong si attr1 => simp [sem_cast, classify_cast] at CAST
    | Tfloat fs attr1 => simp [sem_cast, classify_cast] at CAST
    | Tpointer ty attr1 => simp [sem_cast, classify_cast] at CAST
    | Tarray ty n attr1 => simp [sem_cast, classify_cast] at CAST
    | Tfunction args res cc => simp [sem_cast, classify_cast] at CAST
    | Tstruct id attr1 => simp [sem_cast, classify_cast] at CAST
    | Tunion id1 attr1 =>
        cases v <;> simp [sem_cast, classify_cast] at CAST
        case Vptr b ofs =>
          rcases CAST with ⟨heq, heqv⟩
          subst id1
          subst v'
          exact val_casted_union id2 attr b ofs

end ClightPlus.Cop
