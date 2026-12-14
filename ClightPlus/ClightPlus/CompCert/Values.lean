/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.AST
public import ClightPlus.CompCert.Floats
public import ClightPlus.CompCert.Integers
public import Iris.Std.Positives
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # CompCert values

Dependency slice of `CompCert-intptr/common/Values.v` needed by the ClightPlus
memory signature header.
-/

namespace ClightPlus

@[rocq_alias block]
def block : Type := Pos

@[reducible, rocq_alias eq_block]
def eq_block : DecidableEq block := by
  change DecidableEq Pos
  infer_instance

attribute [instance] eq_block

@[rocq_alias val]
inductive val : Type where
  | Vundef
  | Vint (i : int)
  | Vlong (i : int64)
  | Vfloat (f : float)
  | Vsingle (f : float32)
  | Vptr (b : block) (ofs : ptrofs)
  deriving DecidableEq

export val (Vundef Vint Vlong Vfloat Vsingle Vptr)

@[rocq_alias Vzero]
def Vzero : val := Vint Int.zero

@[rocq_alias Vone]
def Vone : val := Vint Int.one

@[rocq_alias Vmone]
def Vmone : val := Vint Int.mone

@[rocq_alias Vtrue]
def Vtrue : val := Vint Int.one

@[rocq_alias Vfalse]
def Vfalse : val := Vint Int.zero

@[rocq_alias Vnullptr]
def Vnullptr : val := if Archi.ptr64 then Vlong Int64.zero else Vint Int.zero

@[rocq_alias Vptrofs]
def Vptrofs (n : ptrofs) : val :=
  if Archi.ptr64 then Vlong (Ptrofs.to_int64 n) else Vint (Ptrofs.to_int n)

@[rocq_alias is_ptr_val]
def is_ptr_val : val → Bool
  | Vint _ => !Archi.ptr64
  | Vlong _ => Archi.ptr64
  | Vptr _ _ => true
  | _ => false

@[rocq_alias is_int_value]
def is_int_value : val → Prop
  | Vlong _ => if Archi.ptr64 then True else False
  | Vint _ => if !Archi.ptr64 then False else True
  | _ => False

namespace Val

@[rocq_alias Val.maketotal]
def maketotal : Option val → val
  | some v => v
  | none => Vundef

@[rocq_alias Val.of_bool]
def of_bool (b : Bool) : val := if b then Vtrue else Vfalse

@[rocq_alias Val.eq]
opaque eq : DecidableEq val := inferInstance

@[rocq_alias Val.has_type]
def has_type : val → typ → Prop
  | Vundef, _ => True
  | Vint _, Tint => True
  | Vlong _, Tlong => True
  | Vfloat _, Tfloat => True
  | Vsingle _, Tsingle => True
  | Vptr _ _, Tint => Archi.ptr64 = false
  | Vptr _ _, Tlong => Archi.ptr64 = true
  | Vint _, Tany32 => True
  | Vsingle _, Tany32 => True
  | Vptr _ _, Tany32 => Archi.ptr64 = false
  | _, Tany64 => True
  | _, _ => False

@[rocq_alias Val.has_type_list]
def has_type_list : List val → List typ → Prop
  | [], [] => True
  | v :: vs, t :: ts => has_type v t ∧ has_type_list vs ts
  | _, _ => False

@[rocq_alias Val.has_opttype]
def has_opttype (v : val) : Option typ → Prop
  | none => v = Vundef
  | some t => has_type v t

@[rocq_alias Val.has_rettype]
def has_rettype (v : val) : rettype → Prop
  | Tret t => has_type v t
  | Tint8signed =>
      match v with
      | Vint n => n = Int.sign_ext 8 n
      | Vundef => True
      | _ => False
  | Tint8unsigned =>
      match v with
      | Vint n => n = Int.zero_ext 8 n
      | Vundef => True
      | _ => False
  | Tint16signed =>
      match v with
      | Vint n => n = Int.sign_ext 16 n
      | Vundef => True
      | _ => False
  | Tint16unsigned =>
      match v with
      | Vint n => n = Int.zero_ext 16 n
      | Vundef => True
      | _ => False
  | Tvoid => v = Vundef

@[rocq_alias Val.has_proj_rettype]
theorem has_proj_rettype (v : val) (r : rettype)
    (TYPE : has_rettype v r) : has_type v (proj_rettype r) := by
  cases r with
  | Tret t => exact TYPE
  | Tint8signed =>
      cases v with
      | Vundef => trivial
      | Vint n => trivial
      | Vlong n => exact TYPE.elim
      | Vfloat f => exact TYPE.elim
      | Vsingle f => exact TYPE.elim
      | Vptr b ofs => exact TYPE.elim
  | Tint8unsigned =>
      cases v with
      | Vundef => trivial
      | Vint n => trivial
      | Vlong n => exact TYPE.elim
      | Vfloat f => exact TYPE.elim
      | Vsingle f => exact TYPE.elim
      | Vptr b ofs => exact TYPE.elim
  | Tint16signed =>
      cases v with
      | Vundef => trivial
      | Vint n => trivial
      | Vlong n => exact TYPE.elim
      | Vfloat f => exact TYPE.elim
      | Vsingle f => exact TYPE.elim
      | Vptr b ofs => exact TYPE.elim
  | Tint16unsigned =>
      cases v with
      | Vundef => trivial
      | Vint n => trivial
      | Vlong n => exact TYPE.elim
      | Vfloat f => exact TYPE.elim
      | Vsingle f => exact TYPE.elim
      | Vptr b ofs => exact TYPE.elim
  | Tvoid =>
      subst v
      trivial

@[rocq_alias Val.bool_of_val]
inductive bool_of_val : val → Bool → Prop where
  | bool_of_val_int (n : int) :
      bool_of_val (Vint n) (!(Int.eq n Int.zero))

export bool_of_val (bool_of_val_int)

@[rocq_alias Val.longofwords]
def longofwords : val → val → val
  | Vint n1, Vint n2 => Vlong (Int64.ofwords n1 n2)
  | _, _ => Vundef

@[rocq_alias Val.loword]
def loword : val → val
  | Vlong n => Vint (Int64.loword n)
  | _ => Vundef

@[rocq_alias Val.hiword]
def hiword : val → val
  | Vlong n => Vint (Int64.hiword n)
  | _ => Vundef

@[rocq_alias Val.neg]
def neg : val → val
  | Vint n => Vint (Int.neg n)
  | _ => Vundef

@[rocq_alias Val.negf]
def negf : val → val
  | Vfloat f => Vfloat (Float.neg f)
  | _ => Vundef

@[rocq_alias Val.absf]
def absf : val → val
  | Vfloat f => Vfloat (Float.abs f)
  | _ => Vundef

@[rocq_alias Val.negfs]
def negfs : val → val
  | Vsingle f => Vsingle (Float32.neg f)
  | _ => Vundef

@[rocq_alias Val.absfs]
def absfs : val → val
  | Vsingle f => Vsingle (Float32.abs f)
  | _ => Vundef

@[rocq_alias Val.intoffloat]
def intoffloat : val → Option val
  | Vfloat f => Option.map Vint (Float.to_int f)
  | _ => none

@[rocq_alias Val.intuoffloat]
def intuoffloat : val → Option val
  | Vfloat f => Option.map Vint (Float.to_intu f)
  | _ => none

@[rocq_alias Val.floatofint]
def floatofint : val → Option val
  | Vint n => some (Vfloat (Float.of_int n))
  | _ => none

@[rocq_alias Val.floatofintu]
def floatofintu : val → Option val
  | Vint n => some (Vfloat (Float.of_intu n))
  | _ => none

@[rocq_alias Val.intofsingle]
def intofsingle : val → Option val
  | Vsingle f => Option.map Vint (Float32.to_int f)
  | _ => none

@[rocq_alias Val.intuofsingle]
def intuofsingle : val → Option val
  | Vsingle f => Option.map Vint (Float32.to_intu f)
  | _ => none

@[rocq_alias Val.singleofint]
def singleofint : val → Option val
  | Vint n => some (Vsingle (Float32.of_int n))
  | _ => none

@[rocq_alias Val.singleofintu]
def singleofintu : val → Option val
  | Vint n => some (Vsingle (Float32.of_intu n))
  | _ => none

@[rocq_alias Val.negint]
def negint : val → val
  | Vint n => Vint (Int.neg n)
  | _ => Vundef

@[rocq_alias Val.notint]
def notint : val → val
  | Vint n => Vint (Int.not n)
  | _ => Vundef

@[rocq_alias Val.boolval]
def boolval : val → val
  | Vint n => of_bool (!(Int.eq n Int.zero))
  | Vptr _ _ => Vtrue
  | _ => Vundef

@[rocq_alias Val.notbool]
def notbool : val → val
  | Vint n => of_bool (Int.eq n Int.zero)
  | Vptr _ _ => Vfalse
  | _ => Vundef

@[rocq_alias Val.zero_ext]
def zero_ext (nbits : _root_.Int) : val → val
  | Vint n => Vint (Int.zero_ext nbits n)
  | _ => Vundef

@[rocq_alias Val.sign_ext]
def sign_ext (nbits : _root_.Int) : val → val
  | Vint n => Vint (Int.sign_ext nbits n)
  | _ => Vundef

@[rocq_alias Val.singleoffloat]
def singleoffloat : val → val
  | Vfloat f => Vsingle (Float.to_single f)
  | _ => Vundef

@[rocq_alias Val.floatofsingle]
def floatofsingle : val → val
  | Vsingle f => Vfloat (Float.of_single f)
  | _ => Vundef

@[rocq_alias Val.Vptr_has_type]
theorem Vptr_has_type (b : block) (ofs : ptrofs) : has_type (Vptr b ofs) Tptr := by
  simp [Tptr, Archi.ptr64, has_type]

@[rocq_alias Val.Vnullptr_has_type]
theorem Vnullptr_has_type : has_type Vnullptr Tptr := by
  simp [Vnullptr, Tptr, Archi.ptr64, has_type]

@[rocq_alias Val.has_subtype]
theorem has_subtype (ty1 ty2 : typ) (v : val)
    (Hsub : subtype ty1 ty2 = true)
    (Htype : has_type v ty1) :
    has_type v ty2 := by
  cases hptr : Archi.ptr64 <;>
    cases ty1 <;>
    cases ty2 <;>
    cases v <;>
    simp_all [subtype, has_type]

@[rocq_alias Val.has_subtype_list]
theorem has_subtype_list (tyl1 tyl2 : List typ) (vl : List val)
    (Hsub : subtype_list tyl1 tyl2 = true)
    (Htype : has_type_list vl tyl1) :
    has_type_list vl tyl2 := by
  induction tyl1 generalizing tyl2 vl with
  | nil =>
      cases tyl2 with
      | nil =>
          cases vl <;> exact Htype
      | cons ty2 tyl2 =>
          simp [subtype_list] at Hsub
  | cons ty1 tyl1 ih =>
      cases tyl2 with
      | nil => simp [subtype_list] at Hsub
      | cons ty2 tyl2 =>
          cases vl with
          | nil => exact Htype.elim
          | cons v vl =>
              have Hparts := Bool.and_eq_true_iff.mp Hsub
              exact ⟨has_subtype ty1 ty2 v Hparts.1 Htype.1,
                ih tyl2 vl Hparts.2 Htype.2⟩

@[rocq_alias Val.negl]
def negl : val → val
  | Vlong n => Vlong (Int64.neg n)
  | _ => Vundef

@[rocq_alias Val.notl]
def notl : val → val
  | Vlong n => Vlong (Int64.not n)
  | _ => Vundef

@[rocq_alias Val.longofint]
def longofint : val → val
  | Vint n => Vlong (Int64.repr (Int.signed n))
  | _ => Vundef

@[rocq_alias Val.longofintu]
def longofintu : val → val
  | Vint n => Vlong (Int64.repr (Int.unsigned n))
  | _ => Vundef

@[rocq_alias Val.longoffloat]
def longoffloat : val → Option val
  | Vfloat f => Option.map Vlong (Float.to_long f)
  | _ => none

@[rocq_alias Val.longuoffloat]
def longuoffloat : val → Option val
  | Vfloat f => Option.map Vlong (Float.to_longu f)
  | _ => none

@[rocq_alias Val.longofsingle]
def longofsingle : val → Option val
  | Vsingle f => Option.map Vlong (Float32.to_long f)
  | _ => none

@[rocq_alias Val.longuofsingle]
def longuofsingle : val → Option val
  | Vsingle f => Option.map Vlong (Float32.to_longu f)
  | _ => none

@[rocq_alias Val.floatoflong]
def floatoflong : val → Option val
  | Vlong n => some (Vfloat (Float.of_long n))
  | _ => none

@[rocq_alias Val.floatoflongu]
def floatoflongu : val → Option val
  | Vlong n => some (Vfloat (Float.of_longu n))
  | _ => none

@[rocq_alias Val.singleoflong]
def singleoflong : val → Option val
  | Vlong n => some (Vsingle (Float32.of_long n))
  | _ => none

@[rocq_alias Val.singleoflongu]
def singleoflongu : val → Option val
  | Vlong n => some (Vsingle (Float32.of_longu n))
  | _ => none

@[rocq_alias Val.addl]
def addl : val → val → val
  | Vlong n1, Vlong n2 => Vlong (Int64.add n1 n2)
  | Vptr b1 ofs1, Vlong n2 =>
      if Archi.ptr64 then Vptr b1 (Ptrofs.add ofs1 (Ptrofs.of_int64 n2)) else Vundef
  | Vlong n1, Vptr b2 ofs2 =>
      if Archi.ptr64 then Vptr b2 (Ptrofs.add ofs2 (Ptrofs.of_int64 n1)) else Vundef
  | _, _ => Vundef

@[rocq_alias Val.addl_commut]
theorem addl_commut (x y : val) : addl x y = addl y x := by
  cases x <;> cases y <;>
    simp [addl, Archi.ptr64, Int64.add_commut]

@[rocq_alias Val.addl_assoc]
theorem addl_assoc (x y z : val) : addl (addl x y) z = addl x (addl y z) := by
  have of_add (a b : Int64.int) :
      Ptrofs.of_int64 (Int64.add a b) =
        Ptrofs.add (Ptrofs.of_int64 a) (Ptrofs.of_int64 b) := by
    apply word_ext
    simp [Ptrofs.of_int64, Ptrofs.repr, Int64.add, Ptrofs.add, wordAdd,
      Int64.unsigned, Int64.intval, wordRepr, Ptrofs.wordsize, Archi.ptr64,
      wordModulus, _root_.Int.add_emod]
  have add_permut (a b c : Ptrofs.int) :
      Ptrofs.add a (Ptrofs.add b c) =
        Ptrofs.add b (Ptrofs.add a c) := by
    calc
      Ptrofs.add a (Ptrofs.add b c) =
          Ptrofs.add (Ptrofs.add a b) c := (Ptrofs.add_assoc a b c).symm
      _ = Ptrofs.add (Ptrofs.add b a) c := by
        rw [Ptrofs.add_commut a b]
      _ = Ptrofs.add b (Ptrofs.add a c) := Ptrofs.add_assoc b a c
  cases x <;> cases y <;> cases z <;>
    simp [addl, Archi.ptr64, Int64.add_assoc, Ptrofs.add_assoc,
      Ptrofs.add_commut, of_add]
  all_goals apply add_permut

@[rocq_alias Val.addl_permut]
theorem addl_permut (x y z : val) :
    addl x (addl y z) = addl y (addl x z) := by
  rw [addl_commut y z, ← addl_assoc]
  exact addl_commut _ _

@[rocq_alias Val.addl_permut_4]
theorem addl_permut_4 (x y z t : val) :
    addl (addl x y) (addl z t) = addl (addl x z) (addl y t) := by
  rw [addl_permut, addl_assoc, addl_permut]
  exact (addl_assoc _ _ _).symm

@[rocq_alias Val.add]
def add : val → val → val
  | Vint n1, Vint n2 => Vint (Int.add n1 n2)
  | Vptr b1 ofs1, Vint n2 =>
      if Archi.ptr64 then Vundef else Vptr b1 (Ptrofs.add ofs1 (Ptrofs.of_int n2))
  | Vint n1, Vptr b2 ofs2 =>
      if Archi.ptr64 then Vundef else Vptr b2 (Ptrofs.add ofs2 (Ptrofs.of_int n1))
  | _, _ => Vundef

@[rocq_alias Val.sub]
def sub : val → val → val
  | Vint n1, Vint n2 => Vint (Int.sub n1 n2)
  | Vptr b1 ofs1, Vint n2 =>
      if Archi.ptr64 then Vundef else Vptr b1 (Ptrofs.sub ofs1 (Ptrofs.of_int n2))
  | _, _ => Vundef

@[rocq_alias Val.psub]
def psub : val → val → val
  | Vint n1, Vint n2 =>
      if Archi.ptr64 then Vundef else Vint (Int.sub n1 n2)
  | Vptr b1 ofs1, Vptr b2 ofs2 =>
      if Archi.ptr64 then Vundef
      else if b1 = b2 then Vint (Ptrofs.to_int (Ptrofs.sub ofs1 ofs2))
      else Vundef
  | _, _ => Vundef

@[rocq_alias Val.mul]
def mul : val → val → val
  | Vint n1, Vint n2 => Vint (Int.mul n1 n2)
  | _, _ => Vundef

@[rocq_alias Val.mulhs]
def mulhs : val → val → val
  | Vint n1, Vint n2 => Vint (Int.mulhs n1 n2)
  | _, _ => Vundef

@[rocq_alias Val.mulhu]
def mulhu : val → val → val
  | Vint n1, Vint n2 => Vint (Int.mulhu n1 n2)
  | _, _ => Vundef

@[rocq_alias Val.divs]
def divs : val → val → Option val
  | Vint n1, Vint n2 =>
      if Int.eq n2 Int.zero ||
          (Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone)
      then none else some (Vint (Int.divs n1 n2))
  | _, _ => none

@[rocq_alias Val.mods]
def mods : val → val → Option val
  | Vint n1, Vint n2 =>
      if Int.eq n2 Int.zero ||
          (Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone)
      then none else some (Vint (Int.mods n1 n2))
  | _, _ => none

@[rocq_alias Val.divu]
def divu : val → val → Option val
  | Vint n1, Vint n2 =>
      if Int.eq n2 Int.zero then none else some (Vint (Int.divu n1 n2))
  | _, _ => none

@[rocq_alias Val.modu]
def modu : val → val → Option val
  | Vint n1, Vint n2 =>
      if Int.eq n2 Int.zero then none else some (Vint (Int.modu n1 n2))
  | _, _ => none

@[rocq_alias Val.sub_overflow]
def sub_overflow : val → val → val
  | Vint n1, Vint n2 => Vint (Int.sub_overflow n1 n2 Int.zero)
  | _, _ => Vundef

@[rocq_alias Val.negative]
def negative : val → val
  | Vint n => Vint (Int.negative n)
  | _ => Vundef

@[rocq_alias Val.and]
def and : val → val → val
  | Vint n1, Vint n2 => Vint (Int.and n1 n2)
  | _, _ => Vundef

@[rocq_alias Val.or]
def or : val → val → val
  | Vint n1, Vint n2 => Vint (Int.or n1 n2)
  | _, _ => Vundef

@[rocq_alias Val.and_commut]
theorem and_commut (x y : val) : and x y = and y x := by
  cases x <;> cases y <;> simp [and, Int.and_commut]

@[rocq_alias Val.and_assoc]
theorem and_assoc (x y z : val) : and (and x y) z = and x (and y z) := by
  cases x <;> cases y <;> cases z <;> simp [and, Int.and_assoc]

@[rocq_alias Val.or_commut]
theorem or_commut (x y : val) : or x y = or y x := by
  cases x <;> cases y <;> simp [or, Int.or_commut]

@[rocq_alias Val.or_assoc]
theorem or_assoc (x y z : val) : or (or x y) z = or x (or y z) := by
  cases x <;> cases y <;> cases z <;> simp [or, Int.or_assoc]

@[rocq_alias Val.zero_ext_and]
theorem zero_ext_and (n : _root_.Int) (v : val) (HN : 0 ≤ n) :
    zero_ext n v = and v (Vint (Int.repr (two_p n - 1))) := by
  cases v <;> simp [zero_ext, and, Int.zero_ext_and, HN]

@[rocq_alias Val.xor]
def xor : val → val → val
  | Vint n1, Vint n2 => Vint (Int.xor n1 n2)
  | _, _ => Vundef

@[rocq_alias Val.xor_commut]
theorem xor_commut (x y : val) : xor x y = xor y x := by
  cases x <;> cases y <;> simp [xor, Int.xor_commut]

@[rocq_alias Val.xor_assoc]
theorem xor_assoc (x y z : val) : xor (xor x y) z = xor x (xor y z) := by
  cases x <;> cases y <;> cases z <;> simp [xor, Int.xor_assoc]

@[rocq_alias Val.not_xor]
theorem not_xor (x : val) : notint x = xor x (Vint Int.mone) := by
  cases x with
  | Vint n =>
      unfold notint xor Int.not wordNot Int.xor Int.mone Int.repr
      rfl
  | Vundef => rfl
  | Vlong n => rfl
  | Vfloat f => rfl
  | Vsingle f => rfl
  | Vptr b ofs => rfl

@[rocq_alias Val.shl]
def shl : val → val → val
  | Vint n1, Vint n2 =>
      if Int.ltu n2 Int.iwordsize then Vint (Int.shl n1 n2) else Vundef
  | _, _ => Vundef

@[rocq_alias Val.shr]
def shr : val → val → val
  | Vint n1, Vint n2 =>
      if Int.ltu n2 Int.iwordsize then Vint (Int.shr n1 n2) else Vundef
  | _, _ => Vundef

@[rocq_alias Val.shrx]
def shrx : val → val → Option val
  | Vint n1, Vint n2 =>
      if Int.ltu n2 (Int.repr 31) then some (Vint (Int.shrx n1 n2)) else none
  | _, _ => none

@[rocq_alias Val.shru]
def shru : val → val → val
  | Vint n1, Vint n2 =>
      if Int.ltu n2 Int.iwordsize then Vint (Int.shru n1 n2) else Vundef
  | _, _ => Vundef

@[rocq_alias Val.rol]
def rol : val → val → val
  | Vint n1, Vint n2 => Vint (Int.rol n1 n2)
  | _, _ => Vundef

@[rocq_alias Val.rolm]
def rolm : val → int → int → val
  | Vint n, amount, mask => Vint (Int.rolm n amount mask)
  | _, _, _ => Vundef

@[rocq_alias Val.ror]
def ror : val → val → val
  | Vint n1, Vint n2 => Vint (Int.ror n1 n2)
  | _, _ => Vundef

@[rocq_alias Val.rolm_zero]
theorem rolm_zero (x : val) (m : int) :
    rolm x Int.zero m = and x (Vint m) := by
  cases x with
  | Vint n =>
      simp only [rolm, and]
      rw [Int.rolm_zero]
  | Vlong n => rfl
  | Vfloat f => rfl
  | Vsingle f => rfl
  | Vptr b ofs => rfl
  | Vundef => rfl

@[rocq_alias Val.addf]
def addf : val → val → val
  | Vfloat f1, Vfloat f2 => Vfloat (Float.add f1 f2)
  | _, _ => Vundef

@[rocq_alias Val.subf]
def subf : val → val → val
  | Vfloat f1, Vfloat f2 => Vfloat (Float.sub f1 f2)
  | _, _ => Vundef

@[rocq_alias Val.mulf]
def mulf : val → val → val
  | Vfloat f1, Vfloat f2 => Vfloat (Float.mul f1 f2)
  | _, _ => Vundef

@[rocq_alias Val.divf]
def divf : val → val → val
  | Vfloat f1, Vfloat f2 => Vfloat (Float.div f1 f2)
  | _, _ => Vundef

@[rocq_alias Val.floatofwords]
def floatofwords : val → val → val
  | Vint n1, Vint n2 => Vfloat (Float.from_words n1 n2)
  | _, _ => Vundef

@[rocq_alias Val.addfs]
def addfs : val → val → val
  | Vsingle f1, Vsingle f2 => Vsingle (Float32.add f1 f2)
  | _, _ => Vundef

@[rocq_alias Val.subfs]
def subfs : val → val → val
  | Vsingle f1, Vsingle f2 => Vsingle (Float32.sub f1 f2)
  | _, _ => Vundef

@[rocq_alias Val.mulfs]
def mulfs : val → val → val
  | Vsingle f1, Vsingle f2 => Vsingle (Float32.mul f1 f2)
  | _, _ => Vundef

@[rocq_alias Val.divfs]
def divfs : val → val → val
  | Vsingle f1, Vsingle f2 => Vsingle (Float32.div f1 f2)
  | _, _ => Vundef

@[rocq_alias Val.subl]
def subl : val → val → val
  | Vlong n1, Vlong n2 => Vlong (Int64.sub n1 n2)
  | Vptr b1 ofs1, Vlong n2 =>
      if Archi.ptr64 then Vptr b1 (Ptrofs.sub ofs1 (Ptrofs.of_int64 n2)) else Vundef
  | _, _ => Vundef

@[rocq_alias Val.psubl]
def psubl : val → val → val
  | Vlong n1, Vlong n2 =>
      if Archi.ptr64 then Vlong (Int64.sub n1 n2) else Vundef
  | Vptr b1 ofs1, Vptr b2 ofs2 =>
      if !Archi.ptr64 then Vundef
      else if b1 = b2 then Vlong (Ptrofs.to_int64 (Ptrofs.sub ofs1 ofs2))
      else Vundef
  | _, _ => Vundef

@[rocq_alias Val.mull]
def mull : val → val → val
  | Vlong n1, Vlong n2 => Vlong (Int64.mul n1 n2)
  | _, _ => Vundef

@[rocq_alias Val.mull_commut]
theorem mull_commut (x y : val) : mull x y = mull y x := by
  cases x <;> cases y <;> simp [mull, Int64.mul_commut]

@[rocq_alias Val.mull_assoc]
theorem mull_assoc (x y z : val) :
    mull (mull x y) z = mull x (mull y z) := by
  cases x <;> cases y <;> cases z <;> simp [mull, Int64.mul_assoc]

@[rocq_alias Val.mull_addl_distr_l]
theorem mull_addl_distr_l (x y z : val) :
    mull (addl x y) z = addl (mull x z) (mull y z) := by
  cases x <;> cases y <;> cases z <;>
    simp [mull, addl, Archi.ptr64, Int64.mul_add_distr_l]

@[rocq_alias Val.mull_addl_distr_r]
theorem mull_addl_distr_r (x y z : val) :
    mull x (addl y z) = addl (mull x y) (mull x z) := by
  cases x <;> cases y <;> cases z <;>
    simp [mull, addl, Archi.ptr64, Int64.mul_add_distr_r]

@[rocq_alias Val.mullhs]
def mullhs : val → val → val
  | Vlong n1, Vlong n2 => Vlong (Int64.mulhs n1 n2)
  | _, _ => Vundef

@[rocq_alias Val.mullhu]
def mullhu : val → val → val
  | Vlong n1, Vlong n2 => Vlong (Int64.mulhu n1 n2)
  | _, _ => Vundef

@[rocq_alias Val.divls]
def divls : val → val → Option val
  | Vlong n1, Vlong n2 =>
      if Int64.eq n2 Int64.zero ||
          (Int64.eq n1 (Int64.repr Int64.min_signed) && Int64.eq n2 Int64.mone)
      then none else some (Vlong (Int64.divs n1 n2))
  | _, _ => none

@[rocq_alias Val.modls]
def modls : val → val → Option val
  | Vlong n1, Vlong n2 =>
      if Int64.eq n2 Int64.zero ||
          (Int64.eq n1 (Int64.repr Int64.min_signed) && Int64.eq n2 Int64.mone)
      then none else some (Vlong (Int64.mods n1 n2))
  | _, _ => none

@[rocq_alias Val.divlu]
def divlu : val → val → Option val
  | Vlong n1, Vlong n2 =>
      if Int64.eq n2 Int64.zero then none else some (Vlong (Int64.divu n1 n2))
  | _, _ => none

@[rocq_alias Val.modlu]
def modlu : val → val → Option val
  | Vlong n1, Vlong n2 =>
      if Int64.eq n2 Int64.zero then none else some (Vlong (Int64.modu n1 n2))
  | _, _ => none

@[rocq_alias Val.subl_overflow]
def subl_overflow : val → val → val
  | Vlong n1, Vlong n2 =>
      Vint (Int.repr (Int64.unsigned (Int64.sub_overflow n1 n2 Int64.zero)))
  | _, _ => Vundef

@[rocq_alias Val.negativel]
def negativel : val → val
  | Vlong n => Vint (Int.repr (Int64.unsigned (Int64.negative n)))
  | _ => Vundef

@[rocq_alias Val.andl]
def andl : val → val → val
  | Vlong n1, Vlong n2 => Vlong (Int64.and n1 n2)
  | _, _ => Vundef

@[rocq_alias Val.orl]
def orl : val → val → val
  | Vlong n1, Vlong n2 => Vlong (Int64.or n1 n2)
  | _, _ => Vundef

@[rocq_alias Val.xorl]
def xorl : val → val → val
  | Vlong n1, Vlong n2 => Vlong (Int64.xor n1 n2)
  | _, _ => Vundef

@[rocq_alias Val.andl_commut]
theorem andl_commut (x y : val) : andl x y = andl y x := by
  cases x <;> cases y <;> simp [andl, Int64.and_commut]

@[rocq_alias Val.andl_assoc]
theorem andl_assoc (x y z : val) :
    andl (andl x y) z = andl x (andl y z) := by
  cases x <;> cases y <;> cases z <;> simp [andl, Int64.and_assoc]

@[rocq_alias Val.orl_commut]
theorem orl_commut (x y : val) : orl x y = orl y x := by
  cases x <;> cases y <;> simp [orl, Int64.or_commut]

@[rocq_alias Val.orl_assoc]
theorem orl_assoc (x y z : val) :
    orl (orl x y) z = orl x (orl y z) := by
  cases x <;> cases y <;> cases z <;> simp [orl, Int64.or_assoc]

@[rocq_alias Val.xorl_commut]
theorem xorl_commut (x y : val) : xorl x y = xorl y x := by
  cases x <;> cases y <;> simp [xorl, Int64.xor_commut]

@[rocq_alias Val.xorl_assoc]
theorem xorl_assoc (x y z : val) :
    xorl (xorl x y) z = xorl x (xorl y z) := by
  cases x <;> cases y <;> cases z <;> simp [xorl, Int64.xor_assoc]

@[rocq_alias Val.shll]
def shll : val → val → val
  | Vlong n1, Vint n2 =>
      if Int.ltu n2 Int64.iwordsize' then Vlong (Int64.shl' n1 n2) else Vundef
  | _, _ => Vundef

@[rocq_alias Val.shrl]
def shrl : val → val → val
  | Vlong n1, Vint n2 =>
      if Int.ltu n2 Int64.iwordsize' then Vlong (Int64.shr' n1 n2) else Vundef
  | _, _ => Vundef

@[rocq_alias Val.shrlu]
def shrlu : val → val → val
  | Vlong n1, Vint n2 =>
      if Int.ltu n2 Int64.iwordsize' then Vlong (Int64.shru' n1 n2) else Vundef
  | _, _ => Vundef

@[rocq_alias Val.shrxl]
def shrxl : val → val → Option val
  | Vlong n1, Vint n2 =>
      if Int.ltu n2 (Int.repr 63) then some (Vlong (Int64.shrx' n1 n2)) else none
  | _, _ => none

@[rocq_alias Val.roll]
def roll : val → val → val
  | Vlong n1, Vint n2 =>
      Vlong (Int64.rol n1 (Int64.repr (Int.unsigned n2)))
  | _, _ => Vundef

@[rocq_alias Val.rorl]
def rorl : val → val → val
  | Vlong n1, Vint n2 =>
      Vlong (Int64.ror n1 (Int64.repr (Int.unsigned n2)))
  | _, _ => Vundef

@[rocq_alias Val.rolml]
def rolml : val → int → int64 → val
  | Vlong n, amount, mask =>
      Vlong (Int64.rolm n (Int64.repr (Int.unsigned amount)) mask)
  | _, _, _ => Vundef

@[rocq_alias Val.zero_ext_l]
def zero_ext_l (nbits : _root_.Int) : val → val
  | Vlong n => Vlong (Int64.zero_ext nbits n)
  | _ => Vundef

@[rocq_alias Val.sign_ext_l]
def sign_ext_l (nbits : _root_.Int) : val → val
  | Vlong n => Vlong (Int64.sign_ext nbits n)
  | _ => Vundef

@[rocq_alias Val.subl_addl_opp]
theorem subl_addl_opp (x : val) (y : int64) :
    subl x (Vlong y) = addl x (Vlong (Int64.neg y)) := by
  cases x with
  | Vundef => rfl
  | Vint i => rfl
  | Vlong x =>
      simp only [subl, addl, val.Vlong.injEq]
      apply word_ext
      simp only [Int64.sub, Int64.add, Int64.neg,
        wordSub, wordAdd, wordNeg, wordRepr]
      calc
        (x.intval - y.intval) % wordModulus 64 =
            (-y.intval + x.intval) % wordModulus 64 := by
              apply congrArg (fun z : _root_.Int => z % wordModulus 64)
              omega
        _ = ((-y.intval) % wordModulus 64 + x.intval) %
            wordModulus 64 := (Int.emod_add_emod _ _ _).symm
        _ = (x.intval + (-y.intval) % wordModulus 64) %
            wordModulus 64 := by
              apply congrArg (fun z : _root_.Int => z % wordModulus 64)
              omega
  | Vfloat f => rfl
  | Vsingle f => rfl
  | Vptr b ofs =>
      have Hy : y.intval % wordModulus 64 = y.intval := by
        simpa [wordModulus] using
          Int.emod_eq_of_lt y.intrange.1 y.intrange.2
      simp only [subl, addl, Archi.ptr64, if_true, val.Vptr.injEq, true_and]
      apply word_ext
      simp only [Ptrofs.sub, Ptrofs.add, Ptrofs.of_int64, Int64.neg,
        wordSub, wordAdd, wordNeg, Ptrofs.repr, wordRepr,
        Ptrofs.wordsize, Archi.ptr64, if_true, Int64.unsigned, Int64.intval]
      rw [Hy]
      calc
        (ofs.intval - y.intval) % wordModulus 64 =
            (-y.intval + ofs.intval) % wordModulus 64 := by
              apply congrArg (fun z : _root_.Int => z % wordModulus 64)
              omega
        _ = ((-y.intval) % wordModulus 64 + ofs.intval) %
            wordModulus 64 := (Int.emod_add_emod _ _ _).symm
        _ = (ofs.intval + (-y.intval) % wordModulus 64) %
            wordModulus 64 := by
              apply congrArg (fun z : _root_.Int => z % wordModulus 64)
              omega
        _ = (ofs.intval + ((-y.intval) % wordModulus 64) %
            wordModulus 64) % wordModulus 64 := by rw [Int.emod_emod]

@[rocq_alias Val.subl_addl_l]
theorem subl_addl_l (v1 v2 : val) (i : int64) :
    subl (addl v1 (Vlong i)) v2 = addl (subl v1 v2) (Vlong i) := by
  cases v1 <;> cases v2 <;>
    simp [subl, addl, Archi.ptr64, Int64.sub_add_l, Ptrofs.sub_add_l]

@[rocq_alias Val.subl_addl_r]
theorem subl_addl_r (v1 v2 : val) (i : int64) :
    subl v1 (addl v2 (Vlong i)) =
      addl (subl v1 v2) (Vlong (Int64.neg i)) := by
  have HPTR : Archi.ptr64 = true := by simp [Archi.ptr64]
  have OFADD (a b : int64) :
      Ptrofs.of_int64 (Int64.add a b) =
        Ptrofs.add (Ptrofs.of_int64 a) (Ptrofs.of_int64 b) := by
    apply Ptrofs.agree64_of_int_eq
    exact Ptrofs.agree64_add HPTR _ _ _ _
      (Ptrofs.agree64_of_int HPTR a) (Ptrofs.agree64_of_int HPTR b)
  have OFNEG (a : int64) :
      Ptrofs.of_int64 (Int64.neg a) = Ptrofs.neg (Ptrofs.of_int64 a) := by
    apply Ptrofs.agree64_of_int_eq
    exact Ptrofs.agree64_neg HPTR _ _ (Ptrofs.agree64_of_int HPTR a)
  cases v1 <;> cases v2 <;>
    simp [subl, addl, Archi.ptr64, Int64.add_commut, Int64.sub_add_r,
      Ptrofs.sub_add_r, OFADD, OFNEG]

@[rocq_alias Val.cmp_bool]
def cmp_bool (c : comparison) : val → val → Option Bool
  | Vint n1, Vint n2 => some (Int.cmp c n1 n2)
  | _, _ => none

@[rocq_alias Val.cmp_different_blocks]
def cmp_different_blocks : comparison → Option Bool
  | Ceq => some false
  | Cne => some true
  | _ => none

def valWeakValidPtr (valid_ptr : block → _root_.Int → Bool)
    (b : block) (ofs : _root_.Int) : Bool :=
  valid_ptr b ofs || valid_ptr b (ofs - 1)

@[rocq_alias Val.cmpu_bool]
def cmpu_bool (valid_ptr : block → _root_.Int → Bool) (c : comparison) :
    val → val → Option Bool
  | Vint n1, Vint n2 => some (Int.cmpu c n1 n2)
  | Vint n1, Vptr b2 ofs2 =>
      if Archi.ptr64 then none
      else if Int.eq n1 Int.zero && valWeakValidPtr valid_ptr b2 (Ptrofs.unsigned ofs2)
      then cmp_different_blocks c else none
  | Vptr b1 ofs1, Vptr b2 ofs2 =>
      if Archi.ptr64 then none
      else if b1 = b2 then
        if valWeakValidPtr valid_ptr b1 (Ptrofs.unsigned ofs1) &&
            valWeakValidPtr valid_ptr b2 (Ptrofs.unsigned ofs2)
        then some (Ptrofs.cmpu c ofs1 ofs2) else none
      else if valid_ptr b1 (Ptrofs.unsigned ofs1) && valid_ptr b2 (Ptrofs.unsigned ofs2)
      then cmp_different_blocks c else none
  | Vptr b1 ofs1, Vint n2 =>
      if Archi.ptr64 then none
      else if Int.eq n2 Int.zero && valWeakValidPtr valid_ptr b1 (Ptrofs.unsigned ofs1)
      then cmp_different_blocks c else none
  | _, _ => none

@[rocq_alias Val.cmpf_bool]
def cmpf_bool (c : comparison) : val → val → Option Bool
  | Vfloat f1, Vfloat f2 => some (Float.cmp c f1 f2)
  | _, _ => none

@[rocq_alias Val.cmpfs_bool]
def cmpfs_bool (c : comparison) : val → val → Option Bool
  | Vsingle f1, Vsingle f2 => some (Float32.cmp c f1 f2)
  | _, _ => none

@[rocq_alias Val.cmpl_bool]
def cmpl_bool (c : comparison) : val → val → Option Bool
  | Vlong n1, Vlong n2 => some (Int64.cmp c n1 n2)
  | _, _ => none

@[rocq_alias Val.cmplu_bool]
def cmplu_bool (valid_ptr : block → _root_.Int → Bool) (c : comparison) :
    val → val → Option Bool
  | Vlong n1, Vlong n2 => some (Int64.cmpu c n1 n2)
  | Vlong n1, Vptr b2 ofs2 =>
      if !Archi.ptr64 then none
      else if Int64.eq n1 Int64.zero && valWeakValidPtr valid_ptr b2 (Ptrofs.unsigned ofs2)
      then cmp_different_blocks c else none
  | Vptr b1 ofs1, Vptr b2 ofs2 =>
      if !Archi.ptr64 then none
      else if b1 = b2 then
        if valWeakValidPtr valid_ptr b1 (Ptrofs.unsigned ofs1) &&
            valWeakValidPtr valid_ptr b2 (Ptrofs.unsigned ofs2)
        then some (Ptrofs.cmpu c ofs1 ofs2) else none
      else if valid_ptr b1 (Ptrofs.unsigned ofs1) && valid_ptr b2 (Ptrofs.unsigned ofs2)
      then cmp_different_blocks c else none
  | Vptr b1 ofs1, Vlong n2 =>
      if !Archi.ptr64 then none
      else if Int64.eq n2 Int64.zero && valWeakValidPtr valid_ptr b1 (Ptrofs.unsigned ofs1)
      then cmp_different_blocks c else none
  | _, _ => none

@[rocq_alias Val.maskzero_bool]
def maskzero_bool : val → int → Option Bool
  | Vint n, mask => some (Int.eq (Int.and n mask) Int.zero)
  | _, _ => none

@[rocq_alias Val.of_optbool]
def of_optbool : Option Bool → val
  | some true => Vtrue
  | some false => Vfalse
  | none => Vundef

@[rocq_alias Val.bool_of_val_of_bool]
theorem bool_of_val_of_bool (b1 b2 : Bool)
    (H : bool_of_val (of_bool b1) b2) : b1 = b2 := by
  cases b1 with
  | false =>
      cases H
      simp only [Int.eq_true, Bool.not_true]
  | true =>
      cases H
      have HONE : Int.eq Int.one Int.zero = false := by
        apply Int.eq_false
        exact Int.one_not_zero
      simp only [HONE, Bool.not_false]

@[rocq_alias Val.bool_of_val_of_optbool]
theorem bool_of_val_of_optbool (ob : Option Bool) (b : Bool)
    (H : bool_of_val (of_optbool ob) b) : ob = some b := by
  cases ob with
  | none => cases H
  | some b0 =>
      cases b0 with
      | false =>
          cases H
          simp only [Int.eq_true, Bool.not_true]
      | true =>
          cases H
          have HONE : Int.eq Int.one Int.zero = false := by
            apply Int.eq_false
            exact Int.one_not_zero
          simp only [HONE, Bool.not_false]

@[rocq_alias Val.cmpu]
def cmpu (valid_ptr : block → _root_.Int → Bool) (c : comparison)
    (v1 v2 : val) : val :=
  of_optbool (cmpu_bool valid_ptr c v1 v2)

@[rocq_alias Val.cmp]
def cmp (c : comparison) (v1 v2 : val) : val :=
  of_optbool (cmp_bool c v1 v2)

@[rocq_alias Val.cmpf]
def cmpf (c : comparison) (v1 v2 : val) : val :=
  of_optbool (cmpf_bool c v1 v2)

@[rocq_alias Val.cmpfs]
def cmpfs (c : comparison) (v1 v2 : val) : val :=
  of_optbool (cmpfs_bool c v1 v2)

@[rocq_alias Val.cmpl]
def cmpl (c : comparison) (v1 v2 : val) : Option val :=
  Option.map of_bool (cmpl_bool c v1 v2)

@[rocq_alias Val.cmplu]
def cmplu (valid_ptr : block → _root_.Int → Bool) (c : comparison)
    (v1 v2 : val) : Option val :=
  Option.map of_bool (cmplu_bool valid_ptr c v1 v2)

@[rocq_alias Val.negate_cmp_bool]
theorem negate_cmp_bool (c : comparison) (x y : val) :
    cmp_bool (negate_comparison c) x y =
      Option.map (!·) (cmp_bool c x y) := by
  cases x <;> cases y <;> simp [cmp_bool, Int.negate_cmp]

@[rocq_alias Val.negate_cmpu_bool]
theorem negate_cmpu_bool (valid_ptr : block → _root_.Int → Bool)
    (c : comparison) (x y : val) :
    cmpu_bool valid_ptr (negate_comparison c) x y =
      Option.map (!·) (cmpu_bool valid_ptr c x y) := by
  cases c <;> cases x <;> cases y <;>
    simp [cmpu_bool, Archi.ptr64, cmp_different_blocks,
      Int.negate_cmpu, Ptrofs.negate_cmpu]

@[rocq_alias Val.negate_cmpl_bool]
theorem negate_cmpl_bool (c : comparison) (x y : val) :
    cmpl_bool (negate_comparison c) x y =
      Option.map (!·) (cmpl_bool c x y) := by
  cases x <;> cases y <;> simp [cmpl_bool, Int64.negate_cmp]

@[rocq_alias Val.negate_cmplu_bool]
theorem negate_cmplu_bool (valid_ptr : block → _root_.Int → Bool)
    (c : comparison) (x y : val) :
    cmplu_bool valid_ptr (negate_comparison c) x y =
      Option.map (!·) (cmplu_bool valid_ptr c x y) := by
  have HDIFF (d : comparison) :
      cmp_different_blocks (negate_comparison d) =
        Option.map (!·) (cmp_different_blocks d) := by
    cases d <;> rfl
  cases x <;> cases y <;>
    simp [cmplu_bool, Archi.ptr64, HDIFF,
      Int64.negate_cmpu, Ptrofs.negate_cmpu]
  · split <;> simp_all
  · split <;> simp_all
  · split
    · split <;> rfl
    · split <;> rfl

@[rocq_alias Val.not_of_optbool]
theorem not_of_optbool (ob : Option Bool) :
    of_optbool (Option.map (!·) ob) = notbool (of_optbool ob) := by
  cases ob with
  | none => rfl
  | some b =>
      cases b with
      | false =>
          simp only [Option.map, Bool.not_false, of_optbool, Vtrue,
            Vfalse, notbool, of_bool]
          rw [Int.eq_true]
          rfl
      | true =>
          have HONE : Int.eq Int.one Int.zero = false := by
            cases H : Int.eq Int.one Int.zero with
            | false => rfl
            | true =>
                have HEQ := Int.same_if_eq Int.one Int.zero H
                exact False.elim (Int.one_not_zero HEQ)
          simp only [Option.map, Bool.not_true, of_optbool, Vtrue,
            Vfalse, notbool, of_bool, HONE, Bool.false_eq_true, if_false]

@[rocq_alias Val.negate_cmp]
theorem negate_cmp (c : comparison) (x y : val) :
    cmp (negate_comparison c) x y = notbool (cmp c x y) := by
  unfold cmp
  rw [negate_cmp_bool]
  exact not_of_optbool _

@[rocq_alias Val.negate_cmpu]
theorem negate_cmpu (valid_ptr : block → _root_.Int → Bool)
    (c : comparison) (x y : val) :
    cmpu valid_ptr (negate_comparison c) x y =
      notbool (cmpu valid_ptr c x y) := by
  unfold cmpu
  rw [negate_cmpu_bool]
  exact not_of_optbool _

@[rocq_alias Val.swap_cmp_bool]
theorem swap_cmp_bool (c : comparison) (x y : val) :
    cmp_bool (swap_comparison c) x y = cmp_bool c y x := by
  cases x <;> cases y <;> simp [cmp_bool, Int.swap_cmp]

@[rocq_alias Val.swap_cmpu_bool]
theorem swap_cmpu_bool (valid_ptr : block → _root_.Int → Bool)
    (c : comparison) (x y : val) :
    cmpu_bool valid_ptr (swap_comparison c) x y =
      cmpu_bool valid_ptr c y x := by
  cases c <;> cases x <;> cases y <;>
    simp [cmpu_bool, Archi.ptr64, cmp_different_blocks,
      Int.swap_cmpu, Ptrofs.swap_cmpu, eq_comm, Bool.and_comm]

@[rocq_alias Val.swap_cmpl_bool]
theorem swap_cmpl_bool (c : comparison) (x y : val) :
    cmpl_bool (swap_comparison c) x y = cmpl_bool c y x := by
  cases x <;> cases y <;> simp [cmpl_bool, Int64.swap_cmp]

@[rocq_alias Val.swap_cmplu_bool]
theorem swap_cmplu_bool (valid_ptr : block → _root_.Int → Bool)
    (c : comparison) (x y : val) :
    cmplu_bool valid_ptr (swap_comparison c) x y =
      cmplu_bool valid_ptr c y x := by
  have HDIFF (d : comparison) :
      cmp_different_blocks (swap_comparison d) =
        cmp_different_blocks d := by
    cases d <;> rfl
  cases x <;> cases y <;>
    simp [cmplu_bool, Archi.ptr64, HDIFF,
      Int64.swap_cmpu, Ptrofs.swap_cmpu, Bool.and_comm]
  · rename_i b1 ofs1 b2 ofs2
    by_cases HEQ : b1 = b2
    · subst b2
      simp
    · have HNE : ¬b2 = b1 := by
        intro H
        exact HEQ H.symm
      simp [HEQ, HNE]

@[rocq_alias Val.offset_ptr]
def offset_ptr : val → ptrofs → val
  | Vptr b ofs, delta => Vptr b (Ptrofs.add ofs delta)
  | _, _ => Vundef

@[rocq_alias Val.normalize]
def normalize (v : val) (ty : typ) : val :=
  match v, ty with
  | Vundef, _ => Vundef
  | v@(Vint _), Tint => v
  | v@(Vlong _), Tlong => v
  | v@(Vfloat _), Tfloat => v
  | v@(Vsingle _), Tsingle => v
  | v@(Vptr _ _), Tint | v@(Vptr _ _), Tany32 =>
      if Archi.ptr64 then Vundef else v
  | v@(Vptr _ _), Tlong => if Archi.ptr64 then v else Vundef
  | v@(Vint _), Tany32 | v@(Vsingle _), Tany32 => v
  | v, Tany64 => v
  | _, _ => Vundef

@[rocq_alias Val.normalize_type]
theorem normalize_type (v : val) (ty : typ) :
    has_type (normalize v ty) ty := by
  cases v <;> cases ty <;>
    simp only [normalize, has_type, Archi.ptr64, ↓reduceIte]

@[rocq_alias Val.normalize_idem]
theorem normalize_idem (v : val) (ty : typ) (TYPE : has_type v ty) :
    normalize v ty = v := by
  cases v <;> cases ty <;>
    simp_all [has_type, normalize, Archi.ptr64]

@[rocq_alias Val.select]
def select (cmp : Option Bool) (v1 v2 : val) (ty : typ) : val :=
  match cmp with
  | some b => normalize (if b then v1 else v2) ty
  | none => Vundef

@[rocq_alias Val.load_result]
def load_result : memory_chunk → val → val
  | Mint8signed, Vint n => Vint (Int.sign_ext 8 n)
  | Mint8unsigned, Vint n => Vint (Int.zero_ext 8 n)
  | Mint16signed, Vint n => Vint (Int.sign_ext 16 n)
  | Mint16unsigned, Vint n => Vint (Int.zero_ext 16 n)
  | Mint32, Vint n => Vint n
  | Mint32, Vptr b ofs => if Archi.ptr64 then Vundef else Vptr b ofs
  | Mint64, Vlong n => Vlong n
  | Mint64, Vptr b ofs => if Archi.ptr64 then Vptr b ofs else Vundef
  | Mfloat32, Vsingle f => Vsingle f
  | Mfloat64, Vfloat f => Vfloat f
  | Many32, v@(Vint _) => v
  | Many32, v@(Vsingle _) => v
  | Many32, v@(Vptr _ _) => if Archi.ptr64 then Vundef else v
  | Many64, v => v
  | _, _ => Vundef

@[rocq_alias Val.load_result_rettype]
theorem load_result_rettype (chunk : memory_chunk) (v : val) :
    has_rettype (load_result chunk v) (rettype_of_chunk chunk) := by
  cases chunk with
  | Mint8signed =>
      cases v with
      | Vint n => exact (Int.sign_ext_idem 8 n (by omega)).symm
      | Vundef => trivial
      | Vlong n => trivial
      | Vfloat f => trivial
      | Vsingle f => trivial
      | Vptr b ofs => trivial
  | Mint8unsigned =>
      cases v with
      | Vint n => exact (Int.zero_ext_idem 8 n (by omega)).symm
      | Vundef => trivial
      | Vlong n => trivial
      | Vfloat f => trivial
      | Vsingle f => trivial
      | Vptr b ofs => trivial
  | Mint16signed =>
      cases v with
      | Vint n => exact (Int.sign_ext_idem 16 n (by omega)).symm
      | Vundef => trivial
      | Vlong n => trivial
      | Vfloat f => trivial
      | Vsingle f => trivial
      | Vptr b ofs => trivial
  | Mint16unsigned =>
      cases v with
      | Vint n => exact (Int.zero_ext_idem 16 n (by omega)).symm
      | Vundef => trivial
      | Vlong n => trivial
      | Vfloat f => trivial
      | Vsingle f => trivial
      | Vptr b ofs => trivial
  | Mint32 =>
      cases v with
      | Vptr b ofs =>
          cases H : Archi.ptr64 <;>
            simp [load_result, rettype_of_chunk, has_rettype, has_type, H]
      | Vundef => trivial
      | Vint n => trivial
      | Vlong n => trivial
      | Vfloat f => trivial
      | Vsingle f => trivial
  | Mint64 =>
      cases v with
      | Vptr b ofs =>
          cases H : Archi.ptr64 <;>
            simp [load_result, rettype_of_chunk, has_rettype, has_type, H]
      | Vundef => trivial
      | Vint n => trivial
      | Vlong n => trivial
      | Vfloat f => trivial
      | Vsingle f => trivial
  | Mfloat32 =>
      cases v <;> trivial
  | Mfloat64 =>
      cases v <;> trivial
  | Many32 =>
      cases v with
      | Vptr b ofs =>
          cases H : Archi.ptr64 <;>
            simp [load_result, rettype_of_chunk, has_rettype, has_type, H]
      | Vundef => trivial
      | Vint n => trivial
      | Vlong n => trivial
      | Vfloat f => trivial
      | Vsingle f => trivial
  | Many64 =>
      cases v <;> trivial

@[rocq_alias Val.load_result_type]
theorem load_result_type (chunk : memory_chunk) (v : val) :
    has_type (load_result chunk v) (type_of_chunk chunk) := by
  rw [← proj_rettype_of_chunk]
  exact has_proj_rettype _ _ (load_result_rettype chunk v)

@[rocq_alias Val.load_result_same]
theorem load_result_same (v : val) (ty : typ) (H : has_type v ty) :
    load_result (chunk_of_type ty) v = v := by
  cases hptr : Archi.ptr64 <;>
    cases v <;>
    cases ty <;>
    simp_all [has_type, load_result, chunk_of_type]

@[rocq_alias Val.add_commut]
theorem add_commut (x y : val) : add x y = add y x := by
  cases x <;> cases y <;> simp [add, Int.add_commut]

@[rocq_alias Val.add_assoc]
theorem add_assoc (x y z : val) : add (add x y) z = add x (add y z) := by
  cases HARCH : Archi.ptr64
  · have of_int_add (a b : Int.int) :
        Ptrofs.of_int (Int.add a b) =
          Ptrofs.add (Ptrofs.of_int a) (Ptrofs.of_int b) := by
      apply Ptrofs.agree32_of_int_eq
      exact Ptrofs.agree32_add HARCH _ _ _ _
        (Ptrofs.agree32_of_int HARCH a)
        (Ptrofs.agree32_of_int HARCH b)
    cases x <;> cases y <;> cases z <;>
      simp [add, HARCH, Int.add_assoc, of_int_add,
        Ptrofs.add_assoc]
    all_goals
      exact congrArg (Ptrofs.add _) (Ptrofs.add_commut _ _)
  · cases x <;> cases y <;> cases z <;>
      simp [add, HARCH, Int.add_assoc]

@[rocq_alias Val.add_permut]
theorem add_permut (x y z : val) : add x (add y z) = add y (add x z) := by
  calc
    add x (add y z) = add x (add z y) :=
      congrArg (add x) (add_commut y z)
    _ = add (add x z) y := (add_assoc x z y).symm
    _ = add y (add x z) := add_commut _ _

@[rocq_alias Val.add_permut_4]
theorem add_permut_4 (x y z t : val) :
    add (add x y) (add z t) = add (add x z) (add y t) := by
  calc
    add (add x y) (add z t) = add x (add y (add z t)) :=
      add_assoc x y (add z t)
    _ = add x (add z (add y t)) :=
      congrArg (add x) (add_permut y z t)
    _ = add (add x z) (add y t) :=
      (add_assoc x z (add y t)).symm

@[rocq_alias Val.sub_zero_r]
theorem sub_zero_r (x : val) : sub Vzero x = neg x := by
  unfold Vzero
  cases x <;> simp [sub, neg, Int.sub_zero_r]

@[rocq_alias Val.sub_add_opp]
theorem sub_add_opp (x : val) (y : Int.int) :
    sub x (Vint y) = add x (Vint (Int.neg y)) := by
  cases HARCH : Archi.ptr64
  · have HNEG :
        Ptrofs.of_int (Int.neg y) = Ptrofs.neg (Ptrofs.of_int y) := by
      apply Ptrofs.agree32_of_int_eq
      exact Ptrofs.agree32_neg HARCH _ _
        (Ptrofs.agree32_of_int HARCH y)
    cases x <;>
      simp [sub, add, HARCH, Int.sub_add_opp, Ptrofs.sub_add_opp, HNEG]
  · cases x <;> simp [sub, add, HARCH, Int.sub_add_opp]

@[rocq_alias Val.sub_opp_add]
theorem sub_opp_add (x : val) (y : Int.int) :
    sub x (Vint (Int.neg y)) = add x (Vint y) := by
  rw [sub_add_opp, Int.neg_involutive]

@[rocq_alias Val.sub_add_l]
theorem sub_add_l (v1 v2 : val) (i : Int.int) :
    sub (add v1 (Vint i)) v2 = add (sub v1 v2) (Vint i) := by
  cases HARCH : Archi.ptr64 <;> cases v1 <;> cases v2 <;>
    simp [sub, add, HARCH, Int.sub_add_l, Ptrofs.sub_add_l]

@[rocq_alias Val.psub_add_l]
theorem psub_add_l (v1 v2 : val) (i : Int.int) :
    psub (add v1 (Vint i)) v2 = add (psub v1 v2) (Vint i) := by
  cases HARCH : Archi.ptr64
  · have HTOADD (a : Ptrofs.int) (b : Int.int) :
        Ptrofs.to_int (Ptrofs.add a (Ptrofs.of_int b)) =
          Int.add (Ptrofs.to_int a) b := by
      apply Ptrofs.agree32_to_int_eq
      exact Ptrofs.agree32_add HARCH _ _ _ _
        (Ptrofs.agree32_to_int HARCH a)
        (Ptrofs.agree32_of_int HARCH b)
    cases v1 <;> cases v2 <;>
      simp [psub, add, HARCH, Int.sub_add_l, Ptrofs.sub_add_l]
    next b1 ofs1 b2 ofs2 =>
      by_cases HEQ : b1 = b2 <;> simp [HEQ, HTOADD]
  · cases v1 <;> cases v2 <;> simp [psub, add, HARCH]

@[rocq_alias Val.sub_add_r]
theorem sub_add_r (v1 v2 : val) (i : Int.int) :
    sub v1 (add v2 (Vint i)) =
      add (sub v1 v2) (Vint (Int.neg i)) := by
  cases HARCH : Archi.ptr64
  · have HADD (a b : Int.int) :
        Ptrofs.of_int (Int.add a b) =
          Ptrofs.add (Ptrofs.of_int a) (Ptrofs.of_int b) := by
      apply Ptrofs.agree32_of_int_eq
      exact Ptrofs.agree32_add HARCH _ _ _ _
        (Ptrofs.agree32_of_int HARCH a)
        (Ptrofs.agree32_of_int HARCH b)
    have HNEG :
        Ptrofs.of_int (Int.neg i) = Ptrofs.neg (Ptrofs.of_int i) := by
      apply Ptrofs.agree32_of_int_eq
      exact Ptrofs.agree32_neg HARCH _ _
        (Ptrofs.agree32_of_int HARCH i)
    cases v1 <;> cases v2 <;>
      simp [sub, add, HARCH, Int.add_commut, Int.sub_add_r,
        HADD, HNEG, Ptrofs.add_commut, Ptrofs.sub_add_r]
  · cases v1 <;> cases v2 <;>
      simp [sub, add, HARCH, Int.add_commut, Int.sub_add_r]

@[rocq_alias Val.psub_add_r]
theorem psub_add_r (v1 v2 : val) (i : Int.int) :
    psub v1 (add v2 (Vint i)) =
      add (psub v1 v2) (Vint (Int.neg i)) := by
  cases HARCH : Archi.ptr64
  · have HTOADD (a : Ptrofs.int) (b : Int.int) :
        Ptrofs.to_int (Ptrofs.add a (Ptrofs.of_int b)) =
          Int.add (Ptrofs.to_int a) b := by
      apply Ptrofs.agree32_to_int_eq
      exact Ptrofs.agree32_add HARCH _ _ _ _
        (Ptrofs.agree32_to_int HARCH a)
        (Ptrofs.agree32_of_int HARCH b)
    have HNEG :
        Ptrofs.of_int (Int.neg i) = Ptrofs.neg (Ptrofs.of_int i) := by
      apply Ptrofs.agree32_of_int_eq
      exact Ptrofs.agree32_neg HARCH _ _
        (Ptrofs.agree32_of_int HARCH i)
    have HTOSUBADD (a b : Ptrofs.int) :
        Ptrofs.to_int
            (Ptrofs.sub a (Ptrofs.add b (Ptrofs.of_int i))) =
          Int.add (Ptrofs.to_int (Ptrofs.sub a b)) (Int.neg i) := by
      calc
        Ptrofs.to_int
            (Ptrofs.sub a (Ptrofs.add b (Ptrofs.of_int i))) =
          Ptrofs.to_int
            (Ptrofs.add (Ptrofs.sub a b)
              (Ptrofs.neg (Ptrofs.of_int i))) := by
                congr 1
                rw [Ptrofs.add_commut, Ptrofs.sub_add_r]
        _ = Ptrofs.to_int
            (Ptrofs.add (Ptrofs.sub a b)
              (Ptrofs.of_int (Int.neg i))) := by rw [HNEG]
        _ = Int.add (Ptrofs.to_int (Ptrofs.sub a b)) (Int.neg i) :=
          HTOADD _ _
    cases v1 <;> cases v2 <;>
      simp [psub, add, HARCH, Int.add_commut, Int.sub_add_r]
    next b1 ofs1 b2 ofs2 =>
      by_cases HEQ : b1 = b2 <;> simp [HEQ, HTOSUBADD]
  · cases v1 <;> cases v2 <;> simp [psub, add, HARCH]

@[rocq_alias Val.mul_commut]
theorem mul_commut (x y : val) : mul x y = mul y x := by
  cases x <;> cases y <;> simp [mul, Int.mul_commut]

@[rocq_alias Val.mul_assoc]
theorem mul_assoc (x y z : val) : mul (mul x y) z = mul x (mul y z) := by
  cases x <;> cases y <;> cases z <;> simp [mul]
  exact Int.mul_assoc _ _ _

@[rocq_alias Val.mul_add_distr_l]
theorem mul_add_distr_l (x y z : val) :
    mul (add x y) z = add (mul x z) (mul y z) := by
  cases HARCH : Archi.ptr64 <;> cases x <;> cases y <;> cases z <;>
    simp [mul, add, HARCH, Int.mul_add_distr_l]

@[rocq_alias Val.mul_add_distr_r]
theorem mul_add_distr_r (x y z : val) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  cases HARCH : Archi.ptr64 <;> cases x <;> cases y <;> cases z <;>
    simp [mul, add, HARCH, Int.mul_add_distr_r]

@[rocq_alias Val.mul_pow2]
theorem mul_pow2 (x : val) (n logn : Int.int)
    (H : Int.is_power2 n = some logn) :
    mul x (Vint n) = shl x (Vint logn) := by
  cases x with
  | Vint i =>
      simp only [mul, shl]
      rw [Int.is_power2_range n logn H]
      simp only [if_true, val.Vint.injEq]
      exact Int.mul_pow2 i n logn H
  | Vundef => rfl
  | Vlong i => rfl
  | Vfloat f => rfl
  | Vsingle f => rfl
  | Vptr b ofs => rfl

@[rocq_alias Val.shl_mul]
theorem shl_mul (x y : val) : mul x (shl Vone y) = shl x y := by
  cases x with
  | Vint n1 =>
      cases y with
      | Vint n2 =>
          cases HLT : Int.ltu n2 Int.iwordsize with
          | false =>
              simp only [Vone, shl, HLT, Bool.false_eq_true, if_false,
                mul]
          | true =>
              simp only [Vone, shl, HLT, if_true, mul, val.Vint.injEq]
              exact (Int.shl_mul n1 n2).symm
      | Vundef => rfl
      | Vlong n2 => rfl
      | Vfloat f2 => rfl
      | Vsingle f2 => rfl
      | Vptr b2 ofs2 => rfl
  | Vundef => cases y <;> rfl
  | Vlong n1 => cases y <;> rfl
  | Vfloat f1 => cases y <;> rfl
  | Vsingle f1 => cases y <;> rfl
  | Vptr b1 ofs1 => cases y <;> rfl

@[rocq_alias Val.mods_divs]
theorem mods_divs (x y z : val) (H : mods x y = some z) :
    ∃ v, divs x y = some v ∧ z = sub x (mul v y) := by
  cases x with
  | Vundef => cases y <;> simp [mods] at H
  | Vlong i => cases y <;> simp [mods] at H
  | Vfloat f => cases y <;> simp [mods] at H
  | Vsingle f => cases y <;> simp [mods] at H
  | Vptr b ofs => cases y <;> simp [mods] at H
  | Vint i =>
      cases y with
      | Vundef => simp [mods] at H
      | Vlong i0 => simp [mods] at H
      | Vfloat f => simp [mods] at H
      | Vsingle f => simp [mods] at H
      | Vptr b ofs => simp [mods] at H
      | Vint i0 =>
          simp only [mods] at H
          split at H
          · contradiction
          · rename_i HVALID
            cases H
            refine ⟨Vint (Int.divs i i0), ?_, ?_⟩
            · simp [divs, HVALID]
            · simp [sub, mul, Int.mods_divs]

@[rocq_alias Val.divs_pow2]
theorem divs_pow2 (x : val) (n logn : Int.int) (y : val)
    (H : Int.is_power2 n = some logn)
    (H0 : Int.ltu logn (Int.repr 31) = true)
    (H1 : divs x (Vint n) = some y) :
    shrx x (Vint logn) = some y := by
  cases x with
  | Vundef => simp [divs] at H1
  | Vlong i => simp [divs] at H1
  | Vfloat f => simp [divs] at H1
  | Vsingle f => simp [divs] at H1
  | Vptr b ofs => simp [divs] at H1
  | Vint i =>
      simp only [divs] at H1
      split at H1
      · contradiction
      · cases H1
        simp only [shrx, H0, if_true]
        rw [← Int.divs_pow2 i n logn H]

@[rocq_alias Val.divs_one]
theorem divs_one (s : Int.int) :
    divs (Vint s) (Vint Int.one) = some (Vint s) := by
  have E0 : Int.eq Int.one Int.zero = false :=
    Int.eq_false _ _ Int.one_not_zero
  have ENM : Int.eq Int.one Int.mone = false := by
    apply Int.eq_false
    intro H
    have HS := congrArg Int.signed H
    rw [Int.signed_one (by decide), Int.signed_mone] at HS
    omega
  simp [divs, E0, ENM, Int.divs_one s (by decide)]

@[rocq_alias Val.divu_pow2]
theorem divu_pow2 (x : val) (n logn : Int.int) (y : val)
    (H : Int.is_power2 n = some logn)
    (H0 : divu x (Vint n) = some y) :
    shru x (Vint logn) = y := by
  cases x with
  | Vundef => simp [divu] at H0
  | Vlong i => simp [divu] at H0
  | Vfloat f => simp [divu] at H0
  | Vsingle f => simp [divu] at H0
  | Vptr b ofs => simp [divu] at H0
  | Vint i =>
      simp only [divu] at H0
      split at H0
      · contradiction
      · cases H0
        simp only [shru, Int.is_power2_range n logn H, if_true,
          val.Vint.injEq]
        exact (Int.divu_pow2 i n logn H).symm

@[rocq_alias Val.divu_one]
theorem divu_one (s : Int.int) :
    divu (Vint s) (Vint Int.one) = some (Vint s) := by
  have E0 : Int.eq Int.one Int.zero = false :=
    Int.eq_false _ _ Int.one_not_zero
  simp [divu, E0, Int.divu_one]

@[rocq_alias Val.modu_pow2]
theorem modu_pow2 (x : val) (n logn : Int.int) (y : val)
    (H : Int.is_power2 n = some logn)
    (H0 : modu x (Vint n) = some y) :
    Val.and x (Vint (Int.sub n Int.one)) = y := by
  cases x with
  | Vundef => simp [modu] at H0
  | Vlong i => simp [modu] at H0
  | Vfloat f => simp [modu] at H0
  | Vsingle f => simp [modu] at H0
  | Vptr b ofs => simp [modu] at H0
  | Vint i =>
      simp only [modu] at H0
      split at H0
      · contradiction
      · cases H0
        simp only [Val.and, val.Vint.injEq]
        exact (Int.modu_and i n logn H).symm

@[rocq_alias Val.shrx_shr]
theorem shrx_shr (x y z : val) (H : shrx x y = some z) :
    ∃ p q,
      x = Vint p ∧ y = Vint q ∧
        z = shr
          (if Int.lt p Int.zero then
            add x (Vint (Int.sub (Int.shl Int.one q) Int.one))
          else x)
          (Vint q) := by
  cases x with
  | Vundef => cases y <;> simp [shrx] at H
  | Vlong i => cases y <;> simp [shrx] at H
  | Vfloat f => cases y <;> simp [shrx] at H
  | Vsingle f => cases y <;> simp [shrx] at H
  | Vptr b ofs => cases y <;> simp [shrx] at H
  | Vint p =>
      cases y with
      | Vundef => simp [shrx] at H
      | Vlong i => simp [shrx] at H
      | Vfloat f => simp [shrx] at H
      | Vsingle f => simp [shrx] at H
      | Vptr b ofs => simp [shrx] at H
      | Vint q =>
          simp only [shrx] at H
          split at H
          next HLT =>
            cases H
            have HR := Int.ltu_inv q (Int.repr 31) HLT
            have H31 : Int.unsigned (Int.repr 31) = 31 := by
              apply Int.unsigned_repr
              constructor <;> decide
            rw [H31] at HR
            have HIWORD : Int.unsigned Int.iwordsize = 32 := by
              unfold Int.iwordsize
              apply Int.unsigned_repr
              constructor <;> decide
            have HLT32 : Int.ltu q Int.iwordsize = true := by
              unfold Int.ltu wordLtu
              apply decide_eq_true
              change Int.unsigned q < Int.unsigned Int.iwordsize
              rw [HIWORD]
              omega
            refine ⟨p, q, rfl, rfl, ?_⟩
            rw [Int.shrx_shr p q HLT]
            cases HNEG : Int.lt p Int.zero with
            | false =>
                change Vint (Int.shr p q) =
                  shr (Vint p) (Vint q)
                simp only [shr, HLT32, if_true]
            | true =>
                change
                  Vint
                    (Int.shr
                      (Int.add p
                        (Int.sub (Int.shl Int.one q) Int.one)) q) =
                    shr
                      (add (Vint p)
                        (Vint (Int.sub (Int.shl Int.one q) Int.one)))
                      (Vint q)
                simp only [add, shr, HLT32, if_true]
          next HLT => contradiction

@[rocq_alias Val.shrxl_shrl_2]
theorem shrxl_shrl_2 (n : Int.int) (x z : val)
    (H : shrxl x (Vint n) = some z) :
    z =
      if Int.eq n Int.zero then x
      else
        shrl
          (addl x
            (shrlu (shrl x (Vint (Int.repr 63)))
              (Vint (Int.sub (Int.repr 64) n))))
          (Vint n) := by
  cases x with
  | Vundef => simp [shrxl] at H
  | Vint i => simp [shrxl] at H
  | Vfloat f => simp [shrxl] at H
  | Vsingle f => simp [shrxl] at H
  | Vptr b ofs => simp [shrxl] at H
  | Vlong i =>
      simp only [shrxl] at H
      split at H
      next HLT =>
        cases H
        have HR := Int.ltu_inv n (Int.repr 63) HLT
        have H63 : Int.unsigned (Int.repr 63) = 63 := by
          apply Int.unsigned_repr
          constructor <;> decide
        rw [H63] at HR
        have HIWORD : Int.unsigned Int64.iwordsize' = 64 := by
          unfold Int64.iwordsize'
          apply Int.unsigned_repr
          constructor <;> decide
        have HLT64 (q : Int.int) (HQ : Int.unsigned q < 64) :
            Int.ltu q Int64.iwordsize' = true := by
          unfold Int.ltu wordLtu
          apply decide_eq_true
          change Int.unsigned q < Int.unsigned Int64.iwordsize'
          rw [HIWORD]
          exact HQ
        cases HEQ : Int.eq n Int.zero with
        | true =>
            have HNZ : n = Int.zero := Int.same_if_eq n Int.zero HEQ
            subst n
            simp only [Int.eq_true, if_true, Int64.shrx'_zero]
        | false =>
            have HNE : n ≠ Int.zero := by
              intro HNZ
              subst n
              rw [Int.eq_true] at HEQ
              contradiction
            have HUNZERO : Int.unsigned n ≠ 0 := by
              intro HZERO
              apply HNE
              calc
                n = Int.repr (Int.unsigned n) := (Int.repr_unsigned n).symm
                _ = Int.repr 0 := by rw [HZERO]
                _ = Int.zero := rfl
            have HCOUNT :
                Int.unsigned (Int.sub (Int.repr 64) n) =
                  64 - Int.unsigned n := by
              have HR' : 0 ≤ n.intval ∧ n.intval < 63 := by
                simpa [Int.unsigned, Int.intval] using HR
              unfold Int.sub wordSub Int.repr Int.unsigned Int.intval
              simp only [wordRepr]
              have H64 : (64 : _root_.Int) % wordModulus 32 = 64 := by
                apply _root_.Int.emod_eq_of_lt (by omega)
                decide
              rw [H64]
              apply _root_.Int.emod_eq_of_lt
              · omega
              · have HM32 : (64 : _root_.Int) < wordModulus 32 := by
                  decide
                omega
            have HN64 : Int.ltu n Int64.iwordsize' = true :=
              HLT64 n (by omega)
            have H6364 :
                Int.ltu (Int.repr 63) Int64.iwordsize' = true := by
              apply HLT64
              rw [H63]
              omega
            have HSUB64 :
                Int.ltu (Int.sub (Int.repr 64) n) Int64.iwordsize' =
                  true := by
              apply HLT64
              rw [HCOUNT]
              omega
            simp only [HEQ, Bool.false_eq_true, if_false]
            simp only [shrl, shrlu, addl, H6364, HSUB64, HN64, if_true]
            exact congrArg Vlong (Int64.shrx'_shr_2 i n HLT)
      next HLT => contradiction

@[rocq_alias Val.divls_pow2]
theorem divls_pow2 (x : val) (n : Int64.int) (logn : Int.int)
    (y : val) (H : Int64.is_power2' n = some logn)
    (H0 : Int.ltu logn (Int.repr 63) = true)
    (H1 : divls x (Vlong n) = some y) :
    shrxl x (Vint logn) = some y := by
  cases x with
  | Vundef => simp [divls] at H1
  | Vint i => simp [divls] at H1
  | Vfloat f => simp [divls] at H1
  | Vsingle f => simp [divls] at H1
  | Vptr b ofs => simp [divls] at H1
  | Vlong i =>
      simp only [divls] at H1
      split at H1
      · contradiction
      · cases H1
        have HC := Int64.is_power2'_correct n logn H
        have HEQ : Int64.shrx' i logn = Int64.divs i n := by
          unfold Int64.shrx'
          rw [Int64.shl'_mul_two_p, ← HC, Int64.mul_commut,
            Int64.mul_one, Int64.repr_unsigned]
        simp only [shrxl, H0, if_true]
        rw [HEQ]

@[rocq_alias Val.divlu_pow2]
theorem divlu_pow2 (x : val) (n : Int64.int) (logn : Int.int)
    (y : val) (H : Int64.is_power2' n = some logn)
    (H0 : divlu x (Vlong n) = some y) :
    shrlu x (Vint logn) = y := by
  cases x with
  | Vundef => simp [divlu] at H0
  | Vint i => simp [divlu] at H0
  | Vfloat f => simp [divlu] at H0
  | Vsingle f => simp [divlu] at H0
  | Vptr b ofs => simp [divlu] at H0
  | Vlong i =>
      simp only [divlu] at H0
      split at H0
      · contradiction
      · cases H0
        have HRANGE := Int64.is_power2'_range n logn H
        simp only [shrlu, HRANGE, if_true, val.Vlong.injEq]
        exact (Int64.divu_pow2' i n logn H).symm

@[rocq_alias Val.modlu_pow2]
theorem modlu_pow2 (x : val) (n logn : Int64.int) (y : val)
    (H : Int64.is_power2 n = some logn)
    (H0 : modlu x (Vlong n) = some y) :
    andl x (Vlong (Int64.sub n Int64.one)) = y := by
  cases x with
  | Vundef => simp [modlu] at H0
  | Vint i => simp [modlu] at H0
  | Vfloat f => simp [modlu] at H0
  | Vsingle f => simp [modlu] at H0
  | Vptr b ofs => simp [modlu] at H0
  | Vlong i =>
      simp only [modlu] at H0
      split at H0
      · contradiction
      · cases H0
        simp only [andl, val.Vlong.injEq]
        exact (Int64.modu_and i n logn H).symm

@[rocq_alias Val.lessdef]
inductive lessdef : val → val → Prop where
  | lessdef_refl (v : val) : lessdef v v
  | lessdef_undef (v : val) : lessdef Vundef v

export lessdef (lessdef_refl lessdef_undef)

@[rocq_alias Val.lessdef_same]
theorem lessdef_same (v1 v2 : val) (EQ : v1 = v2) : lessdef v1 v2 := by
  subst v2
  exact lessdef_refl v1

@[rocq_alias Val.lessdef_trans]
theorem lessdef_trans (v1 v2 v3 : val)
    (LD12 : lessdef v1 v2) (LD23 : lessdef v2 v3) : lessdef v1 v3 := by
  cases LD12 with
  | lessdef_refl _ => exact LD23
  | lessdef_undef _ => exact lessdef_undef v3

@[rocq_alias Val.lessdef_normalize]
theorem lessdef_normalize (v : val) (ty : typ) :
    lessdef (normalize v ty) v := by
  cases v <;> cases ty <;> simp [normalize, Archi.ptr64] <;>
    first
    | exact lessdef_refl _
    | exact lessdef_undef _

@[rocq_alias Val.normalize_lessdef]
theorem normalize_lessdef (v v' : val) (ty : typ)
    (LESS : lessdef v v') :
    lessdef (normalize v ty) (normalize v' ty) := by
  cases LESS with
  | lessdef_refl _ => exact lessdef_refl _
  | lessdef_undef _ =>
      cases ty <;> exact lessdef_undef _

@[rocq_alias Val.select_lessdef]
theorem select_lessdef (ob ob' : Option Bool) (v1 v1' v2 v2' : val)
    (ty : typ) (COND : ob = none ∨ ob = ob')
    (LESS1 : lessdef v1 v1') (LESS2 : lessdef v2 v2') :
    lessdef (select ob v1 v2 ty) (select ob' v1' v2' ty) := by
  rcases COND with NONE | SAME
  · subst ob
    exact lessdef_undef _
  · subst ob'
    cases ob with
    | none => exact lessdef_refl Vundef
    | some b =>
        cases b with
        | false => exact normalize_lessdef v2 v2' ty LESS2
        | true => exact normalize_lessdef v1 v1' ty LESS1

@[rocq_alias Val.lessdef_list]
inductive lessdef_list : List val → List val → Prop where
  | lessdef_list_nil : lessdef_list [] []
  | lessdef_list_cons (v1 v2 : val) (vl1 vl2 : List val)
      (V : lessdef v1 v2) (VL : lessdef_list vl1 vl2) :
      lessdef_list (v1 :: vl1) (v2 :: vl2)

export lessdef_list (lessdef_list_nil lessdef_list_cons)

@[rocq_alias Val.lessdef_list_inv]
theorem lessdef_list_inv (vl1 vl2 : List val)
    (LESSDEF : lessdef_list vl1 vl2) :
    vl1 = vl2 ∨ Vundef ∈ vl1 := by
  induction LESSDEF with
  | lessdef_list_nil =>
      exact Or.inl rfl
  | lessdef_list_cons v1 v2 vl1 vl2 HEAD TAIL IH =>
      cases HEAD with
      | lessdef_refl _ =>
          rcases IH with EQ | UNDEF
          · subst vl2
            exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ UNDEF)
      | lessdef_undef _ =>
          exact Or.inr List.mem_cons_self

@[rocq_alias Val.lessdef_list_trans]
theorem lessdef_list_trans (vl1 vl2 : List val)
    (LESSDEF12 : lessdef_list vl1 vl2)
    (vl3 : List val) (LESSDEF23 : lessdef_list vl2 vl3) :
    lessdef_list vl1 vl3 := by
  induction LESSDEF12 generalizing vl3 with
  | lessdef_list_nil =>
      cases LESSDEF23
      exact lessdef_list_nil
  | lessdef_list_cons v1 v2 vl1 vl2 HEAD12 TAIL12 IH =>
      cases LESSDEF23 with
      | lessdef_list_cons _ v3 _ vl3 HEAD23 TAIL23 =>
          exact lessdef_list_cons v1 v3 vl1 vl3
            (lessdef_trans v1 v2 v3 HEAD12 HEAD23)
            (IH vl3 TAIL23)

@[rocq_alias Val.load_result_lessdef]
theorem load_result_lessdef (chunk : memory_chunk) (v1 v2 : val)
    (LESSDEF : lessdef v1 v2) :
    lessdef (load_result chunk v1) (load_result chunk v2) := by
  cases LESSDEF with
  | lessdef_refl _ => exact lessdef_refl (load_result chunk v1)
  | lessdef_undef _ =>
      cases chunk <;> exact lessdef_undef (load_result _ v2)

@[rocq_alias Val.zero_ext_lessdef]
theorem zero_ext_lessdef (n : Int) (v1 v2 : val)
    (LESSDEF : lessdef v1 v2) :
    lessdef (zero_ext n v1) (zero_ext n v2) := by
  cases LESSDEF with
  | lessdef_refl _ => exact lessdef_refl (zero_ext n v1)
  | lessdef_undef _ => exact lessdef_undef (zero_ext n v2)

@[rocq_alias Val.sign_ext_lessdef]
theorem sign_ext_lessdef (n : Int) (v1 v2 : val)
    (LESSDEF : lessdef v1 v2) :
    lessdef (sign_ext n v1) (sign_ext n v2) := by
  cases LESSDEF with
  | lessdef_refl _ => exact lessdef_refl (sign_ext n v1)
  | lessdef_undef _ => exact lessdef_undef (sign_ext n v2)

@[rocq_alias Val.singleoffloat_lessdef]
theorem singleoffloat_lessdef (v1 v2 : val)
    (LESSDEF : lessdef v1 v2) :
    lessdef (singleoffloat v1) (singleoffloat v2) := by
  cases LESSDEF with
  | lessdef_refl _ => exact lessdef_refl (singleoffloat v1)
  | lessdef_undef _ => exact lessdef_undef (singleoffloat v2)

@[rocq_alias Val.add_lessdef]
theorem add_lessdef (v1 v1' v2 v2' : val)
    (LESSDEF1 : lessdef v1 v1') (LESSDEF2 : lessdef v2 v2') :
    lessdef (add v1 v2) (add v1' v2') := by
  cases LESSDEF1 with
  | lessdef_refl _ =>
      cases LESSDEF2 with
      | lessdef_refl _ => exact lessdef_refl (add v1 v2)
      | lessdef_undef _ =>
          cases v1 <;> exact lessdef_undef (add _ v2')
  | lessdef_undef _ =>
      exact lessdef_undef (add v1' v2')

@[rocq_alias Val.addl_lessdef]
theorem addl_lessdef (v1 v1' v2 v2' : val)
    (LESSDEF1 : lessdef v1 v1') (LESSDEF2 : lessdef v2 v2') :
    lessdef (addl v1 v2) (addl v1' v2') := by
  cases LESSDEF1 with
  | lessdef_refl _ =>
      cases LESSDEF2 with
      | lessdef_refl _ => exact lessdef_refl (addl v1 v2)
      | lessdef_undef _ =>
          cases v1 <;> exact lessdef_undef (addl _ v2')
  | lessdef_undef _ =>
      exact lessdef_undef (addl v1' v2')

set_option linter.unusedVariables false in
@[rocq_alias Val.cmpu_bool_lessdef]
theorem cmpu_bool_lessdef
    (valid_ptr valid_ptr' : block → _root_.Int → Bool)
    (c : comparison) (v1 v1' v2 v2' : val) (b : Bool)
    (MONO : ∀ b ofs, valid_ptr b ofs = true → valid_ptr' b ofs = true)
    (LESS1 : lessdef v1 v1') (LESS2 : lessdef v2 v2')
    (CMP : cmpu_bool valid_ptr c v1 v2 = some b) :
    cmpu_bool valid_ptr' c v1' v2' = some b := by
  cases LESS1 with
  | lessdef_undef _ =>
      cases v2 <;> simp [cmpu_bool] at CMP
  | lessdef_refl _ =>
      cases LESS2 with
      | lessdef_undef _ =>
          cases v1 <;> simp [cmpu_bool] at CMP
      | lessdef_refl _ =>
          cases v1 <;> cases v2 <;>
            simp [cmpu_bool, Archi.ptr64] at CMP ⊢
          exact CMP

@[rocq_alias Val.cmplu_bool_lessdef]
theorem cmplu_bool_lessdef
    (valid_ptr valid_ptr' : block → _root_.Int → Bool)
    (c : comparison) (v1 v1' v2 v2' : val) (b : Bool)
    (MONO : ∀ b ofs, valid_ptr b ofs = true → valid_ptr' b ofs = true)
    (LESS1 : lessdef v1 v1') (LESS2 : lessdef v2 v2')
    (CMP : cmplu_bool valid_ptr c v1 v2 = some b) :
    cmplu_bool valid_ptr' c v1' v2' = some b := by
  have WEAK : ∀ bl ofs,
      valWeakValidPtr valid_ptr bl ofs = true →
        valWeakValidPtr valid_ptr' bl ofs = true := by
    intro bl ofs H
    unfold valWeakValidPtr at H ⊢
    cases A : valid_ptr bl ofs with
    | false =>
        have B : valid_ptr bl (ofs - 1) = true := by
          simpa only [A, Bool.false_or] using H
        rw [MONO bl (ofs - 1) B, Bool.or_true]
    | true =>
        rw [MONO bl ofs A, Bool.true_or]
  cases LESS1 with
  | lessdef_undef _ =>
      cases v2 <;> simp [cmplu_bool] at CMP
  | lessdef_refl _ =>
      cases LESS2 with
      | lessdef_undef _ =>
          cases v1 <;> simp [cmplu_bool] at CMP
      | lessdef_refl _ =>
          cases v1 <;> cases v2 <;>
            simp [cmplu_bool, Archi.ptr64] at CMP ⊢
          case Vlong.Vptr =>
            exact ⟨⟨CMP.1.1, WEAK _ _ CMP.1.2⟩, CMP.2⟩
          case Vptr.Vlong =>
            exact ⟨⟨CMP.1.1, WEAK _ _ CMP.1.2⟩, CMP.2⟩
          case Vptr.Vptr b1 ofs1 b2 ofs2 =>
            by_cases SAME : b1 = b2
            · subst b2
              simp at CMP ⊢
              exact ⟨⟨WEAK _ _ CMP.1.1, WEAK _ _ CMP.1.2⟩, CMP.2⟩
            · simp only [SAME, if_false] at CMP ⊢
              by_cases COND :
                  valid_ptr b1 (Ptrofs.unsigned ofs1) = true ∧
                    valid_ptr b2 (Ptrofs.unsigned ofs2) = true
              · rw [if_pos COND] at CMP
                rw [if_pos ⟨MONO _ _ COND.1, MONO _ _ COND.2⟩]
                exact CMP
              · rw [if_neg COND] at CMP
                cases CMP
          case Vlong.Vlong => exact CMP

@[rocq_alias Val.of_optbool_lessdef]
theorem of_optbool_lessdef (ob ob' : Option Bool)
    (MONO : ∀ b, ob = some b → ob' = some b) :
    lessdef (of_optbool ob) (of_optbool ob') := by
  cases ob with
  | none => exact lessdef_undef _
  | some b =>
      have TARGET := MONO b rfl
      rw [TARGET]
      exact lessdef_refl _

@[rocq_alias Val.longofwords_lessdef]
theorem longofwords_lessdef (v1 v2 v1' v2' : val)
    (LESSDEF1 : lessdef v1 v1') (LESSDEF2 : lessdef v2 v2') :
    lessdef (longofwords v1 v2) (longofwords v1' v2') := by
  cases LESSDEF1 with
  | lessdef_refl _ =>
      cases LESSDEF2 with
      | lessdef_refl _ => exact lessdef_refl (longofwords v1 v2)
      | lessdef_undef _ =>
          cases v1 <;> exact lessdef_undef (longofwords _ v2')
  | lessdef_undef _ =>
      exact lessdef_undef (longofwords v1' v2')

@[rocq_alias Val.loword_lessdef]
theorem loword_lessdef (v v' : val) (LESSDEF : lessdef v v') :
    lessdef (loword v) (loword v') := by
  cases LESSDEF with
  | lessdef_refl _ => exact lessdef_refl (loword v)
  | lessdef_undef _ => exact lessdef_undef (loword v')

@[rocq_alias Val.hiword_lessdef]
theorem hiword_lessdef (v v' : val) (LESSDEF : lessdef v v') :
    lessdef (hiword v) (hiword v') := by
  cases LESSDEF with
  | lessdef_refl _ => exact lessdef_refl (hiword v)
  | lessdef_undef _ => exact lessdef_undef (hiword v')

@[rocq_alias Val.meminj]
abbrev meminj := block → Option (block × _root_.Int)

@[rocq_alias Val.inject]
inductive inject (mi : meminj) : val → val → Prop where
  | inject_int (i : int) : inject mi (Vint i) (Vint i)
  | inject_long (i : int64) : inject mi (Vlong i) (Vlong i)
  | inject_float (f : float) : inject mi (Vfloat f) (Vfloat f)
  | inject_single (f : float32) : inject mi (Vsingle f) (Vsingle f)
  | inject_ptr (b1 : block) (ofs1 : ptrofs) (b2 : block) (ofs2 : ptrofs)
      (delta : _root_.Int)
      (INJ : mi b1 = some (b2, delta))
      (OFS : ofs2 = Ptrofs.add ofs1 (Ptrofs.repr delta)) :
      inject mi (Vptr b1 ofs1) (Vptr b2 ofs2)
  | val_inject_undef (v : val) : inject mi Vundef v

export inject
  (inject_int inject_long inject_float inject_single inject_ptr val_inject_undef)

@[rocq_alias Val.inject_list]
inductive inject_list (mi : meminj) : List val → List val → Prop where
  | inject_list_nil : inject_list mi [] []
  | inject_list_cons (v v' : val) (vl vl' : List val)
      (V : inject mi v v') (VL : inject_list mi vl vl') :
      inject_list mi (v :: vl) (v' :: vl')

export inject_list (inject_list_nil inject_list_cons)

@[rocq_alias Val.inject_ptrofs]
theorem inject_ptrofs (mi : meminj) (i : ptrofs) :
    inject mi (Vptrofs i) (Vptrofs i) := by
  unfold Vptrofs
  cases HARCH : Archi.ptr64 with
  | false => exact inject_int (Ptrofs.to_int i)
  | true => exact inject_long (Ptrofs.to_int64 i)

@[rocq_alias Val.load_result_inject]
theorem load_result_inject (f : meminj) (chunk : memory_chunk)
    (v1 v2 : val) (INJECT : inject f v1 v2) :
    inject f (load_result chunk v1) (load_result chunk v2) := by
  cases INJECT with
  | inject_int i =>
      cases chunk with
      | Mint8signed => exact inject_int _
      | Mint8unsigned => exact inject_int _
      | Mint16signed => exact inject_int _
      | Mint16unsigned => exact inject_int _
      | Mint32 => exact inject_int _
      | Mint64 => exact val_inject_undef _
      | Mfloat32 => exact val_inject_undef _
      | Mfloat64 => exact val_inject_undef _
      | Many32 => exact inject_int _
      | Many64 => exact inject_int _
  | inject_long i =>
      cases chunk with
      | Mint8signed => exact val_inject_undef _
      | Mint8unsigned => exact val_inject_undef _
      | Mint16signed => exact val_inject_undef _
      | Mint16unsigned => exact val_inject_undef _
      | Mint32 => exact val_inject_undef _
      | Mint64 => exact inject_long _
      | Mfloat32 => exact val_inject_undef _
      | Mfloat64 => exact val_inject_undef _
      | Many32 => exact val_inject_undef _
      | Many64 => exact inject_long _
  | inject_float x =>
      cases chunk with
      | Mint8signed => exact val_inject_undef _
      | Mint8unsigned => exact val_inject_undef _
      | Mint16signed => exact val_inject_undef _
      | Mint16unsigned => exact val_inject_undef _
      | Mint32 => exact val_inject_undef _
      | Mint64 => exact val_inject_undef _
      | Mfloat32 => exact val_inject_undef _
      | Mfloat64 => exact inject_float _
      | Many32 => exact val_inject_undef _
      | Many64 => exact inject_float _
  | inject_single x =>
      cases chunk with
      | Mint8signed => exact val_inject_undef _
      | Mint8unsigned => exact val_inject_undef _
      | Mint16signed => exact val_inject_undef _
      | Mint16unsigned => exact val_inject_undef _
      | Mint32 => exact val_inject_undef _
      | Mint64 => exact val_inject_undef _
      | Mfloat32 => exact inject_single _
      | Mfloat64 => exact val_inject_undef _
      | Many32 => exact inject_single _
      | Many64 => exact inject_single _
  | inject_ptr b1 ofs1 b2 ofs2 delta MAP OFS =>
      have PTR_INJECT : inject f (Vptr b1 ofs1) (Vptr b2 ofs2) :=
        inject_ptr b1 ofs1 b2 ofs2 delta MAP OFS
      cases chunk with
      | Mint8signed => exact val_inject_undef _
      | Mint8unsigned => exact val_inject_undef _
      | Mint16signed => exact val_inject_undef _
      | Mint16unsigned => exact val_inject_undef _
      | Mint32 =>
          cases HARCH : Archi.ptr64 with
          | false =>
              simp only [load_result, HARCH, Bool.false_eq_true, if_false]
              exact PTR_INJECT
          | true =>
              simp only [load_result, HARCH]
              exact val_inject_undef _
      | Mint64 =>
          cases HARCH : Archi.ptr64 with
          | false =>
              simp only [load_result, HARCH, Bool.false_eq_true, if_false]
              exact val_inject_undef _
          | true =>
              simp only [load_result, HARCH]
              exact PTR_INJECT
      | Mfloat32 => exact val_inject_undef _
      | Mfloat64 => exact val_inject_undef _
      | Many32 =>
          cases HARCH : Archi.ptr64 with
          | false =>
              simp only [load_result, HARCH, Bool.false_eq_true, if_false]
              exact PTR_INJECT
          | true =>
              simp only [load_result, HARCH]
              exact val_inject_undef _
      | Many64 => exact PTR_INJECT
  | val_inject_undef v2 =>
      cases chunk <;> exact val_inject_undef _

@[rocq_alias Val.add_inject]
theorem add_inject (f : meminj) (v1 v1' v2 v2' : val)
    (INJECT1 : inject f v1 v1') (INJECT2 : inject f v2 v2') :
    inject f (add v1 v2) (add v1' v2') := by
  cases HARCH : Archi.ptr64 with
  | true =>
      cases INJECT1 <;> cases INJECT2 <;> simp only [add, HARCH] <;>
        first | exact inject_int _ | exact val_inject_undef _
  | false =>
      cases INJECT1 <;> cases INJECT2 <;>
        simp only [add, HARCH, Bool.false_eq_true, if_false]
      all_goals try exact inject_int _
      all_goals try exact val_inject_undef _
      all_goals apply inject_ptr <;> try assumption
      all_goals simp only [*, Ptrofs.add_assoc]
      all_goals exact congrArg (Ptrofs.add _) (Ptrofs.add_commut _ _)

@[rocq_alias Val.sub_inject]
theorem sub_inject (f : meminj) (v1 v1' v2 v2' : val)
    (INJECT1 : inject f v1 v1') (INJECT2 : inject f v2 v2') :
    inject f (sub v1 v2) (sub v1' v2') := by
  cases HARCH : Archi.ptr64 with
  | true =>
      cases INJECT1 <;> cases INJECT2 <;> simp only [sub, HARCH] <;>
        first | exact inject_int _ | exact val_inject_undef _
  | false =>
      cases INJECT1 <;> cases INJECT2 <;>
        simp only [sub, HARCH, Bool.false_eq_true, if_false]
      all_goals try exact inject_int _
      all_goals try exact val_inject_undef _
      all_goals apply inject_ptr <;> try assumption
      all_goals simp only [*]
      all_goals exact Ptrofs.sub_add_l _ _ _

@[rocq_alias Val.psub_inject]
theorem psub_inject (f : meminj) (v1 v1' v2 v2' : val)
    (INJECT1 : inject f v1 v1') (INJECT2 : inject f v2 v2') :
    inject f (psub v1 v2) (psub v1' v2') := by
  cases HARCH : Archi.ptr64 with
  | true =>
      cases INJECT1 <;> cases INJECT2 <;> simp only [psub, HARCH] <;>
        exact val_inject_undef _
  | false =>
      cases INJECT1 <;> cases INJECT2 <;>
        simp only [psub, HARCH, Bool.false_eq_true, if_false]
      all_goals try exact inject_int _
      all_goals try exact val_inject_undef _
      case inject_ptr.inject_ptr b1 ofs1 b1' ofs1' delta1 MAP1 OFS1
          b2 ofs2 b2' ofs2' delta2 MAP2 OFS2 =>
        by_cases SAME : b1 = b2
        · subst b2
          rw [MAP1] at MAP2
          cases Option.some.inj MAP2
          simp only [if_pos rfl]
          rw [OFS1, OFS2, Ptrofs.sub_shifted]
          exact inject_int _
        · simp only [SAME, if_false]
          exact val_inject_undef _

@[rocq_alias Val.addl_inject]
theorem addl_inject (f : meminj) (v1 v1' v2 v2' : val)
    (INJECT1 : inject f v1 v1') (INJECT2 : inject f v2 v2') :
    inject f (addl v1 v2) (addl v1' v2') := by
  cases HARCH : Archi.ptr64 with
  | false =>
      cases INJECT1 <;> cases INJECT2 <;>
        simp only [addl, HARCH, Bool.false_eq_true, if_false] <;>
        first | exact inject_long _ | exact val_inject_undef _
  | true =>
      cases INJECT1 <;> cases INJECT2 <;> simp only [addl, HARCH]
      all_goals try exact inject_long _
      all_goals try exact val_inject_undef _
      all_goals apply inject_ptr <;> try assumption
      all_goals simp only [*, Ptrofs.add_assoc]
      all_goals exact congrArg (Ptrofs.add _) (Ptrofs.add_commut _ _)

@[rocq_alias Val.subl_inject]
theorem subl_inject (f : meminj) (v1 v1' v2 v2' : val)
    (INJECT1 : inject f v1 v1') (INJECT2 : inject f v2 v2') :
    inject f (subl v1 v2) (subl v1' v2') := by
  cases HARCH : Archi.ptr64 with
  | false =>
      cases INJECT1 <;> cases INJECT2 <;>
        simp only [subl, HARCH, Bool.false_eq_true, if_false] <;>
        first | exact inject_long _ | exact val_inject_undef _
  | true =>
      cases INJECT1 <;> cases INJECT2 <;> simp only [subl, HARCH]
      all_goals try exact inject_long _
      all_goals try exact val_inject_undef _
      all_goals apply inject_ptr <;> try assumption
      all_goals simp only [*]
      all_goals exact Ptrofs.sub_add_l _ _ _

@[rocq_alias Val.psubl_inject]
theorem psubl_inject (f : meminj) (v1 v1' v2 v2' : val)
    (INJECT1 : inject f v1 v1') (INJECT2 : inject f v2 v2') :
    inject f (psubl v1 v2) (psubl v1' v2') := by
  cases HARCH : Archi.ptr64 with
  | false =>
      cases INJECT1 <;> cases INJECT2 <;>
        simp only [psubl, HARCH, Bool.false_eq_true, if_false,
          Bool.not_false, if_true] <;> exact val_inject_undef _
  | true =>
      cases INJECT1 <;> cases INJECT2 <;>
        simp only [psubl, HARCH, Bool.not_true, Bool.false_eq_true, if_false]
      all_goals try exact inject_long _
      all_goals try exact val_inject_undef _
      case inject_ptr.inject_ptr b1 ofs1 b1' ofs1' delta1 MAP1 OFS1
          b2 ofs2 b2' ofs2' delta2 MAP2 OFS2 =>
        by_cases SAME : b1 = b2
        · subst b2
          rw [MAP1] at MAP2
          cases Option.some.inj MAP2
          simp only [if_pos rfl]
          rw [OFS1, OFS2, Ptrofs.sub_shifted]
          exact inject_long _
        · simp only [SAME, if_false]
          exact val_inject_undef _

@[rocq_alias Val.offset_ptr_inject]
theorem offset_ptr_inject (f : meminj) (v v' : val) (ofs : ptrofs)
    (INJECT : inject f v v') :
    inject f (offset_ptr v ofs) (offset_ptr v' ofs) := by
  cases INJECT with
  | inject_ptr b1 ofs1 b2 ofs2 delta MAP OFFSET =>
      apply inject_ptr b1 (Ptrofs.add ofs1 ofs) b2
        (Ptrofs.add ofs2 ofs) delta MAP
      rw [OFFSET, Ptrofs.add_assoc, Ptrofs.add_assoc]
      exact congrArg (Ptrofs.add ofs1) (Ptrofs.add_commut _ _)
  | inject_int => exact val_inject_undef _
  | inject_long => exact val_inject_undef _
  | inject_float => exact val_inject_undef _
  | inject_single => exact val_inject_undef _
  | val_inject_undef => exact val_inject_undef _

@[rocq_alias Val.longofwords_inject]
theorem longofwords_inject (f : meminj) (v1 v2 v1' v2' : val)
    (INJECT1 : inject f v1 v1') (INJECT2 : inject f v2 v2') :
    inject f (longofwords v1 v2) (longofwords v1' v2') := by
  cases INJECT1 <;> cases INJECT2 <;>
    simp [longofwords] <;> constructor

@[rocq_alias Val.loword_inject]
theorem loword_inject (f : meminj) (v v' : val)
    (INJECT : inject f v v') : inject f (loword v) (loword v') := by
  cases INJECT <;> simp [loword] <;> constructor

@[rocq_alias Val.hiword_inject]
theorem hiword_inject (f : meminj) (v v' : val)
    (INJECT : inject f v v') : inject f (hiword v) (hiword v') := by
  cases INJECT <;> simp [hiword] <;> constructor

@[rocq_alias Val.normalize_inject]
theorem normalize_inject (f : meminj) (v v' : val) (ty : typ)
    (INJECT : inject f v v') :
    inject f (normalize v ty) (normalize v' ty) := by
  cases INJECT with
  | inject_int i =>
      cases ty <;> simp only [normalize] <;> constructor
  | inject_long i =>
      cases ty <;> simp only [normalize] <;> constructor
  | inject_float x =>
      cases ty <;> simp only [normalize] <;> constructor
  | inject_single x =>
      cases ty <;> simp only [normalize] <;> constructor
  | inject_ptr b1 ofs1 b2 ofs2 delta MAP OFFSET =>
      cases ty <;> simp only [normalize]
      all_goals try split
      all_goals first
        | exact inject_ptr b1 ofs1 b2 ofs2 delta MAP OFFSET
        | exact val_inject_undef _
  | val_inject_undef v' =>
      cases ty <;> simp only [normalize] <;> exact val_inject_undef _

@[rocq_alias Val.select_inject]
theorem select_inject (f : meminj) (ob ob' : Option Bool)
    (v1 v1' v2 v2' : val) (ty : typ)
    (COND : ob = none ∨ ob = ob')
    (INJECT1 : inject f v1 v1') (INJECT2 : inject f v2 v2') :
    inject f (select ob v1 v2 ty) (select ob' v1' v2' ty) := by
  rcases COND with NONE | SAME
  · subst ob
    exact val_inject_undef _
  · subst ob'
    cases ob with
    | none => exact val_inject_undef _
    | some b =>
        cases b with
        | false => exact normalize_inject f v2 v2' ty INJECT2
        | true => exact normalize_inject f v1 v1' ty INJECT1

@[rocq_alias Val.cmp_bool_inject]
theorem cmp_bool_inject (f : meminj) (c : comparison)
    (v1 v2 v1' v2' : val) (b : Bool)
    (INJECT1 : inject f v1 v1') (INJECT2 : inject f v2 v2')
    (CMP : cmp_bool c v1 v2 = some b) :
    cmp_bool c v1' v2' = some b := by
  cases INJECT1 <;> cases INJECT2 <;> simp only [cmp_bool] at CMP ⊢
  all_goals cases CMP
  rfl

private theorem cmpu_different_to_same (c : comparison)
    (x y : ptrofs) (b : Bool) (NE : Ptrofs.unsigned x ≠ Ptrofs.unsigned y)
    (CMP : cmp_different_blocks c = some b) :
    some (Ptrofs.cmpu c x y) = some b := by
  have NE' : x.intval ≠ y.intval := by
    exact NE
  cases c <;>
    simp [cmp_different_blocks, Ptrofs.cmpu, wordCmpu, wordEq, NE'] at CMP ⊢
  all_goals cases CMP
  all_goals rfl

private theorem bool_and_true_left (a b : Bool) (H : (a && b) = true) :
    a = true := by
  cases a <;> simp_all

private theorem bool_and_true_right (a b : Bool) (H : (a && b) = true) :
    b = true := by
  cases a <;> cases b <;> simp_all

private theorem bool_and_true_intro (a b : Bool)
    (HA : a = true) (HB : b = true) : (a && b) = true := by
  rw [HA, HB]
  rfl

@[rocq_alias Val.cmpu_bool_inject]
theorem cmpu_bool_inject (f : meminj)
    (valid_ptr1 valid_ptr2 : block → _root_.Int → Bool)
    (valid_ptr_inj : ∀ b1 ofs b2 delta, f b1 = some (b2, delta) →
      valid_ptr1 b1 (Ptrofs.unsigned ofs) = true →
      valid_ptr2 b2 (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true)
    (weak_valid_ptr_inj : ∀ b1 ofs b2 delta, f b1 = some (b2, delta) →
      valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs) = true →
      valWeakValidPtr valid_ptr2 b2
        (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true)
    (weak_valid_ptr_no_overflow : ∀ b1 ofs b2 delta,
      f b1 = some (b2, delta) →
      valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs) = true →
      0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ∧
      Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤
        Ptrofs.max_unsigned)
    (valid_different_ptrs_inj : ∀ b1 ofs1 b2 ofs2 b1' delta1 b2' delta2,
      b1 ≠ b2 → valid_ptr1 b1 (Ptrofs.unsigned ofs1) = true →
      valid_ptr1 b2 (Ptrofs.unsigned ofs2) = true →
      f b1 = some (b1', delta1) → f b2 = some (b2', delta2) →
      b1' ≠ b2' ∨
        Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta1)) ≠
          Ptrofs.unsigned (Ptrofs.add ofs2 (Ptrofs.repr delta2)))
    (c : comparison) (v1 v2 v1' v2' : val) (b : Bool)
    (INJ1 : inject f v1 v1') (INJ2 : inject f v2 v2')
    (CMP : cmpu_bool valid_ptr1 c v1 v2 = some b) :
    cmpu_bool valid_ptr2 c v1' v2' = some b := by
  cases HARCH : Archi.ptr64 with
  | true =>
      cases INJ1 <;> cases INJ2 <;> simp only [cmpu_bool, HARCH] at CMP ⊢
      all_goals cases CMP
      rfl
  | false =>
      cases INJ1 <;> cases INJ2 <;>
        simp only [cmpu_bool, HARCH, Bool.false_eq_true, if_false] at CMP ⊢
      all_goals try cases CMP
      case false.inject_int.inject_int.refl => rfl
      case false.inject_int.inject_ptr i b1 ofs1 b2 ofs2 delta MAP OFS =>
        by_cases CONDITION :
            ((Int.eq i Int.zero &&
              valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs1)) = true)
        · have INT_ZERO := bool_and_true_left _ _ CONDITION
          have SOURCE_WEAK := bool_and_true_right _ _ CONDITION
          have TARGET_WEAK :=
            weak_valid_ptr_inj b1 ofs1 b2 delta MAP SOURCE_WEAK
          rw [← OFS] at TARGET_WEAK
          have TARGET_CONDITION :
              ((Int.eq i Int.zero &&
                valWeakValidPtr valid_ptr2 b2 (Ptrofs.unsigned ofs2)) = true) :=
            bool_and_true_intro _ _ INT_ZERO TARGET_WEAK
          rw [if_pos CONDITION] at CMP
          rw [if_pos TARGET_CONDITION]
          exact CMP
        · rw [if_neg CONDITION] at CMP
          cases CMP
      case false.inject_ptr.inject_int b1 ofs1 b2 ofs2 delta MAP OFS i =>
        by_cases CONDITION :
            ((Int.eq i Int.zero &&
              valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs1)) = true)
        · have INT_ZERO := bool_and_true_left _ _ CONDITION
          have SOURCE_WEAK := bool_and_true_right _ _ CONDITION
          have TARGET_WEAK :=
            weak_valid_ptr_inj b1 ofs1 b2 delta MAP SOURCE_WEAK
          rw [← OFS] at TARGET_WEAK
          have TARGET_CONDITION :
              ((Int.eq i Int.zero &&
                valWeakValidPtr valid_ptr2 b2 (Ptrofs.unsigned ofs2)) = true) :=
            bool_and_true_intro _ _ INT_ZERO TARGET_WEAK
          rw [if_pos CONDITION] at CMP
          rw [if_pos TARGET_CONDITION]
          exact CMP
        · rw [if_neg CONDITION] at CMP
          cases CMP
      case false.inject_ptr.inject_ptr b1 ofs1 tb1 tofs1 delta1 MAP1 OFS1
          b2 ofs2 tb2 tofs2 delta2 MAP2 OFS2 =>
        by_cases SAME : b1 = b2
        · subst b2
          rw [MAP1] at MAP2
          cases Option.some.inj MAP2
          by_cases WEAK1 :
              valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs1) = true
          · by_cases WEAK2 :
                valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs2) = true
            · have TWEAK1 :=
                weak_valid_ptr_inj b1 ofs1 tb1 delta1 MAP1 WEAK1
              have TWEAK2 :=
                weak_valid_ptr_inj b1 ofs2 tb1 delta1 MAP1 WEAK2
              rw [← OFS1] at TWEAK1
              rw [← OFS2] at TWEAK2
              have SOURCE_CONDITION :
                  ((valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs1) &&
                    valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs2)) = true) :=
                bool_and_true_intro _ _ WEAK1 WEAK2
              have TARGET_CONDITION :
                  ((valWeakValidPtr valid_ptr2 tb1 (Ptrofs.unsigned tofs1) &&
                    valWeakValidPtr valid_ptr2 tb1 (Ptrofs.unsigned tofs2)) = true) :=
                bool_and_true_intro _ _ TWEAK1 TWEAK2
              rw [if_pos rfl, if_pos SOURCE_CONDITION] at CMP
              rw [if_pos rfl, if_pos TARGET_CONDITION]
              rw [OFS1, OFS2]
              rw [Ptrofs.translate_cmpu c ofs1 ofs2 (Ptrofs.repr delta1)
                (weak_valid_ptr_no_overflow b1 ofs1 tb1 delta1 MAP1 WEAK1)
                (weak_valid_ptr_no_overflow b1 ofs2 tb1 delta1 MAP1 WEAK2)]
              exact CMP
            · have SOURCE_FALSE :
                  ¬((valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs1) &&
                    valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs2)) = true) := by
                intro BOTH
                exact WEAK2 (bool_and_true_right _ _ BOTH)
              rw [if_pos rfl, if_neg SOURCE_FALSE] at CMP
              cases CMP
          · have SOURCE_FALSE :
                ¬((valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs1) &&
                  valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs2)) = true) := by
              intro BOTH
              exact WEAK1 (bool_and_true_left _ _ BOTH)
            rw [if_pos rfl, if_neg SOURCE_FALSE] at CMP
            cases CMP
        · rw [if_neg SAME] at CMP
          by_cases VALID1 : valid_ptr1 b1 (Ptrofs.unsigned ofs1) = true
          · by_cases VALID2 : valid_ptr1 b2 (Ptrofs.unsigned ofs2) = true
            · have TVALID1 := valid_ptr_inj b1 ofs1 tb1 delta1 MAP1 VALID1
              have TVALID2 := valid_ptr_inj b2 ofs2 tb2 delta2 MAP2 VALID2
              rw [← OFS1] at TVALID1
              rw [← OFS2] at TVALID2
              have SOURCE_CONDITION :
                  ((valid_ptr1 b1 (Ptrofs.unsigned ofs1) &&
                    valid_ptr1 b2 (Ptrofs.unsigned ofs2)) = true) :=
                bool_and_true_intro _ _ VALID1 VALID2
              rw [if_pos SOURCE_CONDITION] at CMP
              by_cases TARGET_SAME : tb1 = tb2
              · subst tb2
                have SOURCE_WEAK1 :
                    valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs1) = true := by
                  simp [valWeakValidPtr, VALID1]
                have SOURCE_WEAK2 :
                    valWeakValidPtr valid_ptr1 b2 (Ptrofs.unsigned ofs2) = true := by
                  simp [valWeakValidPtr, VALID2]
                have TWEAK1 :=
                  weak_valid_ptr_inj b1 ofs1 tb1 delta1 MAP1 SOURCE_WEAK1
                have TWEAK2 :=
                  weak_valid_ptr_inj b2 ofs2 tb1 delta2 MAP2 SOURCE_WEAK2
                rw [← OFS1] at TWEAK1
                rw [← OFS2] at TWEAK2
                have TARGET_CONDITION :
                    ((valWeakValidPtr valid_ptr2 tb1 (Ptrofs.unsigned tofs1) &&
                      valWeakValidPtr valid_ptr2 tb1
                        (Ptrofs.unsigned tofs2)) = true) :=
                  bool_and_true_intro _ _ TWEAK1 TWEAK2
                rw [if_pos rfl, if_pos TARGET_CONDITION]
                rcases valid_different_ptrs_inj b1 ofs1 b2 ofs2 tb1 delta1
                    tb1 delta2 SAME VALID1 VALID2 MAP1 MAP2 with
                  CONTRADICTION | OFFSETS
                · exact (CONTRADICTION rfl).elim
                · exact cmpu_different_to_same c tofs1 tofs2 b
                    (by simpa only [OFS1, OFS2] using OFFSETS) CMP
              · have TARGET_CONDITION :
                    ((valid_ptr2 tb1 (Ptrofs.unsigned tofs1) &&
                      valid_ptr2 tb2 (Ptrofs.unsigned tofs2)) = true) :=
                  bool_and_true_intro _ _ TVALID1 TVALID2
                rw [if_neg TARGET_SAME, if_pos TARGET_CONDITION]
                exact CMP
            · have SOURCE_FALSE :
                  ¬((valid_ptr1 b1 (Ptrofs.unsigned ofs1) &&
                    valid_ptr1 b2 (Ptrofs.unsigned ofs2)) = true) := by
                intro BOTH
                exact VALID2 (bool_and_true_right _ _ BOTH)
              rw [if_neg SOURCE_FALSE] at CMP
              cases CMP
          · have SOURCE_FALSE :
                ¬((valid_ptr1 b1 (Ptrofs.unsigned ofs1) &&
                  valid_ptr1 b2 (Ptrofs.unsigned ofs2)) = true) := by
              intro BOTH
              exact VALID1 (bool_and_true_left _ _ BOTH)
            rw [if_neg SOURCE_FALSE] at CMP
            cases CMP

@[rocq_alias Val.cmplu_bool_inject]
theorem cmplu_bool_inject (f : meminj)
    (valid_ptr1 valid_ptr2 : block → _root_.Int → Bool)
    (valid_ptr_inj : ∀ b1 ofs b2 delta, f b1 = some (b2, delta) →
      valid_ptr1 b1 (Ptrofs.unsigned ofs) = true →
      valid_ptr2 b2 (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true)
    (weak_valid_ptr_inj : ∀ b1 ofs b2 delta, f b1 = some (b2, delta) →
      valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs) = true →
      valWeakValidPtr valid_ptr2 b2
        (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true)
    (weak_valid_ptr_no_overflow : ∀ b1 ofs b2 delta,
      f b1 = some (b2, delta) →
      valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs) = true →
      0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ∧
      Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤
        Ptrofs.max_unsigned)
    (valid_different_ptrs_inj : ∀ b1 ofs1 b2 ofs2 b1' delta1 b2' delta2,
      b1 ≠ b2 → valid_ptr1 b1 (Ptrofs.unsigned ofs1) = true →
      valid_ptr1 b2 (Ptrofs.unsigned ofs2) = true →
      f b1 = some (b1', delta1) → f b2 = some (b2', delta2) →
      b1' ≠ b2' ∨
        Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta1)) ≠
          Ptrofs.unsigned (Ptrofs.add ofs2 (Ptrofs.repr delta2)))
    (c : comparison) (v1 v2 v1' v2' : val) (b : Bool)
    (INJ1 : inject f v1 v1') (INJ2 : inject f v2 v2')
    (CMP : cmplu_bool valid_ptr1 c v1 v2 = some b) :
    cmplu_bool valid_ptr2 c v1' v2' = some b := by
  cases HARCH : Archi.ptr64 with
  | false =>
      cases INJ1 <;> cases INJ2 <;>
        simp only [cmplu_bool, HARCH, Bool.false_eq_true, if_false] at CMP ⊢
      all_goals cases CMP
      rfl
  | true =>
      cases INJ1 <;> cases INJ2 <;> simp only [cmplu_bool, HARCH] at CMP ⊢
      all_goals try cases CMP
      case true.inject_long.inject_long.refl => rfl
      case true.inject_long.inject_ptr i b1 ofs1 b2 ofs2 delta MAP OFS =>
        by_cases CONDITION :
            ((Int64.eq i Int64.zero &&
              valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs1)) = true)
        · have INT_ZERO := bool_and_true_left _ _ CONDITION
          have SOURCE_WEAK := bool_and_true_right _ _ CONDITION
          have TARGET_WEAK :=
            weak_valid_ptr_inj b1 ofs1 b2 delta MAP SOURCE_WEAK
          rw [← OFS] at TARGET_WEAK
          have TARGET_CONDITION :
              ((Int64.eq i Int64.zero &&
                valWeakValidPtr valid_ptr2 b2 (Ptrofs.unsigned ofs2)) = true) :=
            bool_and_true_intro _ _ INT_ZERO TARGET_WEAK
          rw [if_pos CONDITION] at CMP
          rw [if_pos TARGET_CONDITION]
          exact CMP
        · rw [if_neg CONDITION] at CMP
          cases CMP
      case true.inject_ptr.inject_long b1 ofs1 b2 ofs2 delta MAP OFS i =>
        by_cases CONDITION :
            ((Int64.eq i Int64.zero &&
              valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs1)) = true)
        · have INT_ZERO := bool_and_true_left _ _ CONDITION
          have SOURCE_WEAK := bool_and_true_right _ _ CONDITION
          have TARGET_WEAK :=
            weak_valid_ptr_inj b1 ofs1 b2 delta MAP SOURCE_WEAK
          rw [← OFS] at TARGET_WEAK
          have TARGET_CONDITION :
              ((Int64.eq i Int64.zero &&
                valWeakValidPtr valid_ptr2 b2 (Ptrofs.unsigned ofs2)) = true) :=
            bool_and_true_intro _ _ INT_ZERO TARGET_WEAK
          rw [if_pos CONDITION] at CMP
          rw [if_pos TARGET_CONDITION]
          exact CMP
        · rw [if_neg CONDITION] at CMP
          cases CMP
      case true.inject_ptr.inject_ptr b1 ofs1 tb1 tofs1 delta1 MAP1 OFS1
          b2 ofs2 tb2 tofs2 delta2 MAP2 OFS2 =>
        by_cases SAME : b1 = b2
        · subst b2
          rw [MAP1] at MAP2
          cases Option.some.inj MAP2
          by_cases WEAK1 :
              valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs1) = true
          · by_cases WEAK2 :
                valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs2) = true
            · have TWEAK1 :=
                weak_valid_ptr_inj b1 ofs1 tb1 delta1 MAP1 WEAK1
              have TWEAK2 :=
                weak_valid_ptr_inj b1 ofs2 tb1 delta1 MAP1 WEAK2
              rw [← OFS1] at TWEAK1
              rw [← OFS2] at TWEAK2
              have SOURCE_CONDITION :
                  ((valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs1) &&
                    valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs2)) = true) :=
                bool_and_true_intro _ _ WEAK1 WEAK2
              have TARGET_CONDITION :
                  ((valWeakValidPtr valid_ptr2 tb1 (Ptrofs.unsigned tofs1) &&
                    valWeakValidPtr valid_ptr2 tb1 (Ptrofs.unsigned tofs2)) = true) :=
                bool_and_true_intro _ _ TWEAK1 TWEAK2
              rw [if_pos rfl, if_pos SOURCE_CONDITION] at CMP
              rw [if_pos rfl, if_pos TARGET_CONDITION]
              rw [OFS1, OFS2]
              rw [Ptrofs.translate_cmpu c ofs1 ofs2 (Ptrofs.repr delta1)
                (weak_valid_ptr_no_overflow b1 ofs1 tb1 delta1 MAP1 WEAK1)
                (weak_valid_ptr_no_overflow b1 ofs2 tb1 delta1 MAP1 WEAK2)]
              exact CMP
            · have SOURCE_FALSE :
                  ¬((valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs1) &&
                    valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs2)) = true) := by
                intro BOTH
                exact WEAK2 (bool_and_true_right _ _ BOTH)
              rw [if_pos rfl, if_neg SOURCE_FALSE] at CMP
              cases CMP
          · have SOURCE_FALSE :
                ¬((valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs1) &&
                  valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs2)) = true) := by
              intro BOTH
              exact WEAK1 (bool_and_true_left _ _ BOTH)
            rw [if_pos rfl, if_neg SOURCE_FALSE] at CMP
            cases CMP
        · rw [if_neg SAME] at CMP
          by_cases VALID1 : valid_ptr1 b1 (Ptrofs.unsigned ofs1) = true
          · by_cases VALID2 : valid_ptr1 b2 (Ptrofs.unsigned ofs2) = true
            · have TVALID1 := valid_ptr_inj b1 ofs1 tb1 delta1 MAP1 VALID1
              have TVALID2 := valid_ptr_inj b2 ofs2 tb2 delta2 MAP2 VALID2
              rw [← OFS1] at TVALID1
              rw [← OFS2] at TVALID2
              have SOURCE_CONDITION :
                  ((valid_ptr1 b1 (Ptrofs.unsigned ofs1) &&
                    valid_ptr1 b2 (Ptrofs.unsigned ofs2)) = true) :=
                bool_and_true_intro _ _ VALID1 VALID2
              rw [if_pos SOURCE_CONDITION] at CMP
              by_cases TARGET_SAME : tb1 = tb2
              · subst tb2
                have SOURCE_WEAK1 :
                    valWeakValidPtr valid_ptr1 b1 (Ptrofs.unsigned ofs1) = true := by
                  simp [valWeakValidPtr, VALID1]
                have SOURCE_WEAK2 :
                    valWeakValidPtr valid_ptr1 b2 (Ptrofs.unsigned ofs2) = true := by
                  simp [valWeakValidPtr, VALID2]
                have TWEAK1 :=
                  weak_valid_ptr_inj b1 ofs1 tb1 delta1 MAP1 SOURCE_WEAK1
                have TWEAK2 :=
                  weak_valid_ptr_inj b2 ofs2 tb1 delta2 MAP2 SOURCE_WEAK2
                rw [← OFS1] at TWEAK1
                rw [← OFS2] at TWEAK2
                have TARGET_CONDITION :
                    ((valWeakValidPtr valid_ptr2 tb1 (Ptrofs.unsigned tofs1) &&
                      valWeakValidPtr valid_ptr2 tb1
                        (Ptrofs.unsigned tofs2)) = true) :=
                  bool_and_true_intro _ _ TWEAK1 TWEAK2
                rw [if_pos rfl, if_pos TARGET_CONDITION]
                rcases valid_different_ptrs_inj b1 ofs1 b2 ofs2 tb1 delta1
                    tb1 delta2 SAME VALID1 VALID2 MAP1 MAP2 with
                  CONTRADICTION | OFFSETS
                · exact (CONTRADICTION rfl).elim
                · exact cmpu_different_to_same c tofs1 tofs2 b
                    (by simpa only [OFS1, OFS2] using OFFSETS) CMP
              · have TARGET_CONDITION :
                    ((valid_ptr2 tb1 (Ptrofs.unsigned tofs1) &&
                      valid_ptr2 tb2 (Ptrofs.unsigned tofs2)) = true) :=
                  bool_and_true_intro _ _ TVALID1 TVALID2
                rw [if_neg TARGET_SAME, if_pos TARGET_CONDITION]
                exact CMP
            · have SOURCE_FALSE :
                  ¬((valid_ptr1 b1 (Ptrofs.unsigned ofs1) &&
                    valid_ptr1 b2 (Ptrofs.unsigned ofs2)) = true) := by
                intro BOTH
                exact VALID2 (bool_and_true_right _ _ BOTH)
              rw [if_neg SOURCE_FALSE] at CMP
              cases CMP
          · have SOURCE_FALSE :
                ¬((valid_ptr1 b1 (Ptrofs.unsigned ofs1) &&
                  valid_ptr1 b2 (Ptrofs.unsigned ofs2)) = true) := by
              intro BOTH
              exact VALID1 (bool_and_true_left _ _ BOTH)
            rw [if_neg SOURCE_FALSE] at CMP
            cases CMP

@[rocq_alias Val.inject_id]
def inject_id : meminj := fun b => some (b, 0)

@[rocq_alias Val.val_inject_id]
theorem val_inject_id (v1 v2 : val) :
    inject inject_id v1 v2 ↔ lessdef v1 v2 := by
  constructor
  · intro INJECT
    cases INJECT with
    | inject_int i => exact lessdef_refl (Vint i)
    | inject_long i => exact lessdef_refl (Vlong i)
    | inject_float f => exact lessdef_refl (Vfloat f)
    | inject_single f => exact lessdef_refl (Vsingle f)
    | inject_ptr b1 ofs1 b2 ofs2 delta MAP OFS =>
        change some (b1, (0 : Int)) = some (b2, delta) at MAP
        have HPAIR : (b1, (0 : Int)) = (b2, delta) :=
          Option.some.inj MAP
        have HB : b1 = b2 := congrArg Prod.fst HPAIR
        have HDELTA : (0 : Int) = delta := congrArg Prod.snd HPAIR
        cases HB
        cases HDELTA
        have HOFS : ofs2 = ofs1 := by
          rw [OFS]
          change Ptrofs.add ofs1 Ptrofs.zero = ofs1
          exact Ptrofs.add_zero ofs1
        rw [HOFS]
        exact lessdef_refl (Vptr b1 ofs1)
    | val_inject_undef _ => exact lessdef_undef v2
  · intro LESSDEF
    cases LESSDEF with
    | lessdef_refl _ =>
        cases v1 with
        | Vundef => exact val_inject_undef Vundef
        | Vint i => exact inject_int i
        | Vlong i => exact inject_long i
        | Vfloat f => exact inject_float f
        | Vsingle f => exact inject_single f
        | Vptr b ofs =>
            apply inject_ptr b ofs b ofs 0
            · rfl
            · change ofs = Ptrofs.add ofs Ptrofs.zero
              exact (Ptrofs.add_zero ofs).symm
    | lessdef_undef _ => exact val_inject_undef v2

end Val

abbrev meminj := Val.meminj

@[rocq_alias inject_incr]
def inject_incr (f1 f2 : meminj) : Prop :=
  ∀ b b' delta, f1 b = some (b', delta) → f2 b = some (b', delta)

@[rocq_alias inject_incr_refl]
theorem inject_incr_refl (f : meminj) : inject_incr f f := by
  intro b b' delta INJECT
  exact INJECT

@[rocq_alias inject_incr_trans]
theorem inject_incr_trans (f1 f2 f3 : meminj)
    (INCR12 : inject_incr f1 f2) (INCR23 : inject_incr f2 f3) :
    inject_incr f1 f3 := by
  intro b b' delta INJECT
  exact INCR23 b b' delta (INCR12 b b' delta INJECT)

@[rocq_alias val_inject_incr]
theorem val_inject_incr (f1 f2 : meminj) (v v' : val)
    (INCR : inject_incr f1 f2) (INJECT : Val.inject f1 v v') :
    Val.inject f2 v v' := by
  cases INJECT with
  | inject_int i => exact Val.inject_int i
  | inject_long i => exact Val.inject_long i
  | inject_float x => exact Val.inject_float x
  | inject_single x => exact Val.inject_single x
  | inject_ptr b1 ofs1 b2 ofs2 delta MAP OFS =>
      exact Val.inject_ptr b1 ofs1 b2 ofs2 delta
        (INCR b1 b2 delta MAP) OFS
  | val_inject_undef v' => exact Val.val_inject_undef v'

@[rocq_alias val_inject_list_incr]
theorem val_inject_list_incr (f1 f2 : meminj)
    (vl vl' : List val) (INCR : inject_incr f1 f2)
    (INJECT : Val.inject_list f1 vl vl') :
    Val.inject_list f2 vl vl' := by
  induction INJECT with
  | inject_list_nil => exact Val.inject_list_nil
  | inject_list_cons v v' vl vl' HEAD TAIL IH =>
      exact Val.inject_list_cons v v' vl vl'
        (val_inject_incr f1 f2 v v' INCR HEAD) IH

@[rocq_alias val_inject_lessdef]
theorem val_inject_lessdef (v1 v2 : val) :
    Val.lessdef v1 v2 ↔
      Val.inject (fun b => some (b, (0 : Int))) v1 v2 := by
  change Val.lessdef v1 v2 ↔ Val.inject Val.inject_id v1 v2
  exact (Val.val_inject_id v1 v2).symm

@[rocq_alias val_inject_list_lessdef]
theorem val_inject_list_lessdef (vl1 vl2 : List val) :
    Val.lessdef_list vl1 vl2 ↔
      Val.inject_list (fun b => some (b, (0 : Int))) vl1 vl2 := by
  constructor
  · intro LESSDEF
    induction LESSDEF with
    | lessdef_list_nil => exact Val.inject_list_nil
    | lessdef_list_cons v1 v2 vl1 vl2 HEAD TAIL IH =>
        exact Val.inject_list_cons v1 v2 vl1 vl2
          ((val_inject_lessdef v1 v2).1 HEAD) IH
  · intro INJECT
    induction INJECT with
    | inject_list_nil => exact Val.lessdef_list_nil
    | inject_list_cons v1 v2 vl1 vl2 HEAD TAIL IH =>
        exact Val.lessdef_list_cons v1 v2 vl1 vl2
          ((val_inject_lessdef v1 v2).2 HEAD) IH

@[rocq_alias inject_id]
def inject_id : meminj := Val.inject_id

@[rocq_alias val_inject_id]
theorem val_inject_id (v1 v2 : val) :
    Val.inject inject_id v1 v2 ↔ Val.lessdef v1 v2 := by
  change Val.inject Val.inject_id v1 v2 ↔ Val.lessdef v1 v2
  exact Val.val_inject_id v1 v2

@[rocq_alias compose_meminj]
def compose_meminj (f f' : meminj) : meminj := fun b =>
  match f b with
  | none => none
  | some (b', delta) =>
      match f' b' with
      | none => none
      | some (b'', delta') => some (b'', delta + delta')

@[rocq_alias val_inject_compose]
theorem val_inject_compose (f f' : meminj) (v1 v2 v3 : val)
    (INJECT12 : Val.inject f v1 v2)
    (INJECT23 : Val.inject f' v2 v3) :
    Val.inject (compose_meminj f f') v1 v3 := by
  cases INJECT12 with
  | inject_int i =>
      cases INJECT23
      exact Val.inject_int i
  | inject_long i =>
      cases INJECT23
      exact Val.inject_long i
  | inject_float x =>
      cases INJECT23
      exact Val.inject_float x
  | inject_single x =>
      cases INJECT23
      exact Val.inject_single x
  | inject_ptr b1 ofs1 b2 ofs2 delta MAP12 OFS12 =>
      cases INJECT23 with
      | inject_ptr _ _ b3 ofs3 delta' MAP23 OFS23 =>
          apply Val.inject_ptr b1 ofs1 b3 ofs3 (delta + delta')
          · simp only [compose_meminj, MAP12, MAP23]
          · rw [OFS23, OFS12, Ptrofs.add_assoc]
            congr 1
            rw [Ptrofs.add_unsigned]
            apply Ptrofs.eqm_samerepr
            exact (Ptrofs.eqm_unsigned_repr delta).symm.add
              (Ptrofs.eqm_unsigned_repr delta').symm
  | val_inject_undef v2 =>
      exact Val.val_inject_undef v3

end ClightPlus
