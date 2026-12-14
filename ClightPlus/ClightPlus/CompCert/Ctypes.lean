/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.AST
public import ClightPlus.CompCert.Coqlib
public import ClightPlus.CompCert.Errors
public import ClightPlus.CompCert.Linking
public import ClightPlus.CompCert.Maps
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # CompCert C types

The syntax and conversion layer of `CompCert-intptr/cfrontend/Ctypes.v`.
-/

namespace ClightPlus.Ctypes

@[rocq_alias Ctypes.signedness]
inductive signedness : Type where
  | Signed
  | Unsigned
  deriving DecidableEq, Repr

export signedness (Signed Unsigned)

@[rocq_alias Ctypes.intsize]
inductive intsize : Type where
  | I8
  | I16
  | I32
  | IBool
  deriving DecidableEq, Repr

export intsize (I8 I16 I32 IBool)

@[rocq_alias Ctypes.floatsize]
inductive floatsize : Type where
  | F32
  | F64
  deriving DecidableEq, Repr

export floatsize (F32 F64)

@[rocq_alias Ctypes.attr]
structure attr : Type where
  attr_volatile : Bool
  attr_alignas : Option Nat
  deriving DecidableEq, Repr

@[rocq_alias Ctypes.noattr]
def noattr : attr := ⟨false, none⟩

mutual
  @[rocq_alias Ctypes.type]
  inductive type : Type where
    | Tvoid
    | Tint (sz : intsize) (si : signedness) (a : attr)
    | Tlong (si : signedness) (a : attr)
    | Tfloat (sz : floatsize) (a : attr)
    | Tpointer (elt : type) (a : attr)
    | Tarray (elt : type) (sz : _root_.Int) (a : attr)
    | Tfunction (args : typelist) (res : type) (cc : ClightPlus.calling_convention)
    | Tstruct (id : ClightPlus.ident) (a : attr)
    | Tunion (id : ClightPlus.ident) (a : attr)
    deriving DecidableEq, Repr

  @[rocq_alias Ctypes.typelist]
  inductive typelist : Type where
    | Tnil
    | Tcons (ty : type) (tys : typelist)
    deriving DecidableEq, Repr
end

export type (Tvoid Tint Tlong Tfloat Tpointer Tarray Tfunction Tstruct Tunion)
export typelist (Tnil Tcons)

@[rocq_alias Ctypes.intsize_eq]
def intsize_eq : DecidableEq intsize := inferInstance

@[rocq_alias Ctypes.type_eq]
opaque type_eq : DecidableEq type := inferInstance

@[rocq_alias Ctypes.typelist_eq]
opaque typelist_eq : DecidableEq typelist := inferInstance

@[rocq_alias Ctypes.attr_of_type]
def attr_of_type : type → attr
  | Tvoid | Tfunction .. => noattr
  | Tint _ _ a | Tlong _ a | Tfloat _ a | Tpointer _ a | Tarray _ _ a
  | Tstruct _ a | Tunion _ a => a

@[rocq_alias Ctypes.change_attributes]
def change_attributes (f : attr → attr) : type → type
  | Tvoid => Tvoid
  | Tint sz si a => Tint sz si (f a)
  | Tlong si a => Tlong si (f a)
  | Tfloat sz a => Tfloat sz (f a)
  | Tpointer elt a => Tpointer elt (f a)
  | Tarray elt sz a => Tarray elt sz (f a)
  | Tfunction args res cc => Tfunction args res cc
  | Tstruct id a => Tstruct id (f a)
  | Tunion id a => Tunion id (f a)

@[rocq_alias Ctypes.remove_attributes]
def remove_attributes (ty : type) : type :=
  change_attributes (fun _ => noattr) ty

@[rocq_alias Ctypes.attr_union]
def attr_union (a1 a2 : attr) : attr where
  attr_volatile := a1.attr_volatile || a2.attr_volatile
  attr_alignas :=
    match a1.attr_alignas, a2.attr_alignas with
    | none, al | al, none => al
    | some n1, some n2 => some (max n1 n2)

@[rocq_alias Ctypes.merge_attributes]
def merge_attributes (ty : type) (a : attr) : type :=
  change_attributes (attr_union a) ty

@[rocq_alias Ctypes.struct_or_union]
inductive struct_or_union : Type where
  | Struct
  | Union
  deriving DecidableEq, Repr

export struct_or_union (Struct Union)

@[rocq_alias Ctypes.members]
abbrev members := List (ClightPlus.ident × type)

@[rocq_alias Ctypes.composite_definition]
inductive composite_definition : Type where
  | Composite (id : ClightPlus.ident) (su : struct_or_union) (m : members) (a : attr)
  deriving DecidableEq, Repr

export composite_definition (Composite)

@[rocq_alias Ctypes.name_composite_def]
def name_composite_def : composite_definition → ClightPlus.ident
  | Composite id _ _ _ => id

@[rocq_alias Ctypes.composite_def_eq]
opaque composite_def_eq : DecidableEq composite_definition := inferInstance

@[rocq_alias Ctypes.composite]
structure composite : Type where
  co_su : struct_or_union
  co_members : members
  co_attr : attr
  co_sizeof : _root_.Int
  co_alignof : _root_.Int
  co_rank : Nat
  co_sizeof_pos : co_sizeof ≥ 0
  co_alignof_two_p : ∃ n : Nat, co_alignof = (2 : _root_.Int) ^ n
  co_sizeof_alignof : co_alignof ∣ co_sizeof

@[rocq_alias Ctypes.composite_env]
abbrev composite_env := ClightPlus.PTree.t composite

@[rocq_alias Ctypes.type_int32s]
def type_int32s : type := Tint I32 Signed noattr

@[rocq_alias Ctypes.type_bool]
def type_bool : type := Tint IBool Signed noattr

@[rocq_alias Ctypes.typeconv]
def typeconv : type → type
  | Tint I8 _ _ | Tint I16 _ _ | Tint IBool _ _ => Tint I32 Signed noattr
  | Tarray t _ _ => Tpointer t noattr
  | ty@(Tfunction _ _ _) => Tpointer ty noattr
  | ty => remove_attributes ty

@[rocq_alias Ctypes.default_argument_conversion]
def default_argument_conversion : type → type
  | Tint I8 _ _ | Tint I16 _ _ | Tint IBool _ _ => Tint I32 Signed noattr
  | Tfloat _ _ => Tfloat F64 noattr
  | Tarray t _ _ => Tpointer t noattr
  | ty@(Tfunction _ _ _) => Tpointer ty noattr
  | ty => remove_attributes ty

@[rocq_alias Ctypes.align_attr]
def align_attr (a : attr) (al : _root_.Int) : _root_.Int :=
  match a.attr_alignas with
  | some l => (2 : _root_.Int) ^ l
  | none => al

@[rocq_alias Ctypes.mode]
inductive mode : Type where
  | By_value (chunk : ClightPlus.memory_chunk)
  | By_reference
  | By_copy
  | By_nothing
  deriving DecidableEq, Repr

export mode (By_value By_reference By_copy By_nothing)

@[rocq_alias Ctypes.access_mode]
def access_mode : type → mode
  | Tint I8 Signed _ => By_value ClightPlus.Mint8signed
  | Tint I8 Unsigned _ => By_value ClightPlus.Mint8unsigned
  | Tint I16 Signed _ => By_value ClightPlus.Mint16signed
  | Tint I16 Unsigned _ => By_value ClightPlus.Mint16unsigned
  | Tint I32 _ _ => By_value ClightPlus.Mint32
  | Tint IBool _ _ => By_value ClightPlus.Mint8unsigned
  | Tlong _ _ => By_value ClightPlus.Mint64
  | Tfloat F32 _ => By_value ClightPlus.Mfloat32
  | Tfloat F64 _ => By_value ClightPlus.Mfloat64
  | Tvoid => By_nothing
  | Tpointer _ _ => By_value ClightPlus.Mptr
  | Tarray _ _ _ | Tfunction _ _ _ => By_reference
  | Tstruct _ _ | Tunion _ _ => By_copy

@[rocq_alias Ctypes.type_of_params]
def type_of_params : List (ClightPlus.ident × type) → typelist
  | [] => Tnil
  | (_, ty) :: rem => Tcons ty (type_of_params rem)

@[rocq_alias Ctypes.typ_of_type]
def typ_of_type : type → ClightPlus.typ
  | Tvoid | Tint .. => ClightPlus.Tint
  | Tlong .. => ClightPlus.Tlong
  | Tfloat F32 _ => ClightPlus.Tsingle
  | Tfloat F64 _ => ClightPlus.Tfloat
  | Tpointer .. | Tarray .. | Tfunction .. | Tstruct .. | Tunion .. => ClightPlus.Tptr

@[rocq_alias Ctypes.rettype_of_type]
def rettype_of_type : type → ClightPlus.rettype
  | Tvoid => ClightPlus.Tvoid
  | Tint I32 _ _ => ClightPlus.Tint
  | Tint I8 Signed _ => ClightPlus.Tint8signed
  | Tint I8 Unsigned _ => ClightPlus.Tint8unsigned
  | Tint I16 Signed _ => ClightPlus.Tint16signed
  | Tint I16 Unsigned _ => ClightPlus.Tint16unsigned
  | Tint IBool _ _ => ClightPlus.Tint8unsigned
  | Tlong .. => ClightPlus.Tlong
  | Tfloat F32 _ => ClightPlus.Tsingle
  | Tfloat F64 _ => ClightPlus.Tfloat
  | Tpointer .. => ClightPlus.Tptr
  | Tarray .. | Tfunction .. | Tstruct .. | Tunion .. => ClightPlus.Tvoid

@[rocq_alias Ctypes.typlist_of_typelist]
def typlist_of_typelist : typelist → List ClightPlus.typ
  | Tnil => []
  | Tcons hd tl => typ_of_type hd :: typlist_of_typelist tl

@[rocq_alias Ctypes.signature_of_type]
def signature_of_type (args : typelist) (res : type)
    (cc : ClightPlus.calling_convention) : ClightPlus.signature :=
  ⟨typlist_of_typelist args, rettype_of_type res, cc⟩

/-! ## Composite-environment construction -/

@[rocq_alias Ctypes.complete_type]
def complete_type (env : composite_env) : type → Bool
  | Tvoid => false
  | Tint .. | Tlong .. | Tfloat .. | Tpointer .. => true
  | Tarray t' _ _ => complete_type env t'
  | Tfunction .. => false
  | Tstruct id _ | Tunion id _ => (PTree.get id env).isSome

@[rocq_alias Ctypes.complete_or_function_type]
def complete_or_function_type (env : composite_env) (t : type) : Bool :=
  match t with
  | Tfunction .. => true
  | _ => complete_type env t

@[rocq_alias Ctypes.alignof]
def alignof (env : composite_env) (t : type) : _root_.Int :=
  align_attr (attr_of_type t)
    (match t with
    | Tvoid => 1
    | Tint I8 _ _ => 1
    | Tint I16 _ _ => 2
    | Tint I32 _ _ => 4
    | Tint IBool _ _ => 1
    | Tlong _ _ => ClightPlus.Archi.align_int64
    | Tfloat F32 _ => 4
    | Tfloat F64 _ => ClightPlus.Archi.align_float64
    | Tpointer _ _ => if ClightPlus.Archi.ptr64 then 8 else 4
    | Tarray t' _ _ => alignof env t'
    | Tfunction .. => 1
    | Tstruct id _ | Tunion id _ =>
        match PTree.get id env with | some co => co.co_alignof | none => 1)
termination_by t

@[rocq_alias Ctypes.sizeof]
def sizeof (env : composite_env) : type → _root_.Int
  | Tvoid => 1
  | Tint I8 _ _ => 1
  | Tint I16 _ _ => 2
  | Tint I32 _ _ => 4
  | Tint IBool _ _ => 1
  | Tlong _ _ => 8
  | Tfloat F32 _ => 4
  | Tfloat F64 _ => 8
  | Tpointer _ _ => if ClightPlus.Archi.ptr64 then 8 else 4
  | Tarray t' n _ => sizeof env t' * max 0 n
  | Tfunction .. => 1
  | Tstruct id _ | Tunion id _ =>
      match PTree.get id env with | some co => co.co_sizeof | none => 0

@[rocq_alias Ctypes.field_offset_rec]
def field_offset_rec (env : composite_env) (id : ClightPlus.ident) :
    members → _root_.Int → Errors.res _root_.Int
  | [], _ => Errors.Error [Errors.MSG "Unknown field ", Errors.CTX id]
  | (id', t) :: fld', pos =>
      if id = id' then Errors.OK (Coqlib.align pos (alignof env t))
      else
        field_offset_rec env id fld'
          (Coqlib.align pos (alignof env t) + sizeof env t)

@[rocq_alias Ctypes.field_offset]
def field_offset (env : composite_env) (id : ClightPlus.ident)
    (fld : members) : Errors.res _root_.Int :=
  field_offset_rec env id fld 0

@[rocq_alias Ctypes.alignof_blockcopy]
def alignof_blockcopy (env : composite_env) : type → _root_.Int
  | Tvoid => 1
  | Tint I8 _ _ => 1
  | Tint I16 _ _ => 2
  | Tint I32 _ _ => 4
  | Tint IBool _ _ => 1
  | Tlong _ _ => 8
  | Tfloat F32 _ => 4
  | Tfloat F64 _ => 8
  | Tpointer _ _ => if ClightPlus.Archi.ptr64 then 8 else 4
  | Tarray t' _ _ => alignof_blockcopy env t'
  | Tfunction .. => 1
  | Tstruct id _ | Tunion id _ =>
      match PTree.get id env with
      | some co => min 8 co.co_alignof
      | none => 1

@[rocq_alias Ctypes.alignof_blockcopy_1248]
theorem alignof_blockcopy_1248 (env : composite_env) (ty : type) :
    let a := alignof_blockcopy env ty
    a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8 := by
  have X (co : composite) :
      let a := min 8 co.co_alignof
      a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8 := by
    rcases co.co_alignof_two_p with ⟨n, hn⟩
    rw [hn]
    cases n with
    | zero => simp
    | succ n =>
        cases n with
        | zero => decide
        | succ n =>
            cases n with
            | zero => decide
            | succ n =>
                right
                right
                right
                apply min_eq_left
                have HPOS : (0 : _root_.Int) < 2 ^ n :=
                  _root_.Int.pow_pos (by omega)
                have HONE : (1 : _root_.Int) ≤ 2 ^ n := by omega
                simp only [pow_succ]
                omega
  cases ty with
  | Tvoid => simp [alignof_blockcopy]
  | Tint sz si a => cases sz <;> simp [alignof_blockcopy]
  | Tlong si a => simp [alignof_blockcopy]
  | Tfloat sz a => cases sz <;> simp [alignof_blockcopy]
  | Tpointer ty a => simp [alignof_blockcopy, Archi.ptr64]
  | Tarray ty n a =>
      simpa only [alignof_blockcopy] using alignof_blockcopy_1248 env ty
  | Tfunction args res cc => simp [alignof_blockcopy]
  | Tstruct id a =>
      simp only [alignof_blockcopy]
      cases HGET : PTree.get id env with
      | none => simp
      | some co => exact X co
  | Tunion id a =>
      simp only [alignof_blockcopy]
      cases HGET : PTree.get id env with
      | none => simp
      | some co => exact X co

@[rocq_alias Ctypes.alignof_blockcopy_pos]
theorem alignof_blockcopy_pos (env : composite_env) (ty : type) :
    0 < alignof_blockcopy env ty := by
  rcases alignof_blockcopy_1248 env ty with H | H | H | H <;>
    rw [H] <;> omega

@[rocq_alias Ctypes.sizeof_alignof_blockcopy_compat]
theorem sizeof_alignof_blockcopy_compat (env : composite_env) (ty : type) :
    alignof_blockcopy env ty ∣ sizeof env ty := by
  have X (co : composite) : min 8 co.co_alignof ∣ co.co_sizeof := by
    apply dvd_trans (b := co.co_alignof)
    · rcases co.co_alignof_two_p with ⟨n, hn⟩
      rw [hn]
      cases n with
      | zero => decide
      | succ n =>
          cases n with
          | zero => decide
          | succ n =>
              cases n with
              | zero => decide
              | succ n =>
                  rw [min_eq_left]
                  · refine ⟨2 ^ n, ?_⟩
                    simp only [pow_succ]
                    omega
                  · have HPOS : (0 : _root_.Int) < 2 ^ n :=
                      _root_.Int.pow_pos (by omega)
                    have HONE : (1 : _root_.Int) ≤ 2 ^ n := by omega
                    simp only [pow_succ]
                    omega
    · exact co.co_sizeof_alignof
  cases ty with
  | Tvoid => exact dvd_refl 1
  | Tint sz si a => cases sz <;> exact dvd_refl _
  | Tlong si a => exact dvd_refl 8
  | Tfloat sz a => cases sz <;> exact dvd_refl _
  | Tpointer ty a => simp [alignof_blockcopy, sizeof, Archi.ptr64]
  | Tarray ty n a =>
      simp only [alignof_blockcopy, sizeof]
      exact dvd_mul_of_dvd_left (sizeof_alignof_blockcopy_compat env ty)
        (max 0 n)
  | Tfunction args res cc => exact dvd_refl 1
  | Tstruct id a =>
      simp only [alignof_blockcopy, sizeof]
      cases HGET : PTree.get id env with
      | none => exact dvd_zero 1
      | some co => exact X co
  | Tunion id a =>
      simp only [alignof_blockcopy, sizeof]
      cases HGET : PTree.get id env with
      | none => exact dvd_zero 1
      | some co => exact X co

@[rocq_alias Ctypes.align_attr_two_p]
theorem align_attr_two_p (al : _root_.Int) (a : attr)
    (H : ∃ n : Nat, al = (2 : _root_.Int) ^ n) :
    ∃ n : Nat, align_attr a al = (2 : _root_.Int) ^ n := by
  rcases a with ⟨vol, ala⟩
  cases ala with
  | none => simpa [align_attr] using H
  | some n => exact ⟨n, by simp [align_attr]⟩

@[rocq_alias Ctypes.alignof_two_p]
theorem alignof_two_p (env : composite_env) (t : type) :
    ∃ n : Nat, alignof env t = (2 : _root_.Int) ^ n := by
  cases t with
  | Tvoid => simpa [alignof] using! align_attr_two_p 1 noattr ⟨0, by simp⟩
  | Tint sz si a =>
      cases sz with
      | I8 => simpa [alignof] using! align_attr_two_p 1 a ⟨0, by simp⟩
      | I16 => simpa [alignof] using! align_attr_two_p 2 a ⟨1, by decide⟩
      | I32 => simpa [alignof] using! align_attr_two_p 4 a ⟨2, by decide⟩
      | IBool => simpa [alignof] using! align_attr_two_p 1 a ⟨0, by simp⟩
  | Tlong si a =>
      simpa [alignof] using! align_attr_two_p 8 a ⟨3, by decide⟩
  | Tfloat sz a =>
      cases sz with
      | F32 => simpa [alignof] using! align_attr_two_p 4 a ⟨2, by decide⟩
      | F64 => simpa [alignof] using! align_attr_two_p 8 a ⟨3, by decide⟩
  | Tpointer elt a =>
      cases h : ClightPlus.Archi.ptr64 with
      | false =>
          simpa [alignof, h] using! align_attr_two_p 4 a ⟨2, by decide⟩
      | true =>
          simpa [alignof, h] using! align_attr_two_p 8 a ⟨3, by decide⟩
  | Tarray elt sz a =>
      simpa [alignof] using!
        align_attr_two_p (alignof env elt) a (alignof_two_p env elt)
  | Tfunction args res cc => exact ⟨0, by simp [alignof, align_attr, attr_of_type, noattr]⟩
  | Tstruct id a =>
      simp only [alignof]
      apply align_attr_two_p
      cases h : PTree.get id env with
      | none => exact ⟨0, by simp⟩
      | some co => exact co.co_alignof_two_p
  | Tunion id a =>
      simp only [alignof]
      apply align_attr_two_p
      cases h : PTree.get id env with
      | none => exact ⟨0, by simp⟩
      | some co => exact co.co_alignof_two_p
termination_by t

@[rocq_alias Ctypes.alignof_pos]
theorem alignof_pos (env : composite_env) (t : type) : 0 < alignof env t := by
  rcases alignof_two_p env t with ⟨n, hn⟩
  rw [hn]
  exact _root_.Int.pow_pos (by decide)

@[rocq_alias Ctypes.sizeof_pos]
theorem sizeof_pos (env : composite_env) (t : type) : 0 ≤ sizeof env t := by
  cases t with
  | Tvoid => simp [sizeof]
  | Tint sz => cases sz <;> simp [sizeof]
  | Tlong => simp [sizeof]
  | Tfloat sz => cases sz <;> simp [sizeof]
  | Tpointer => simp [sizeof, ClightPlus.Archi.ptr64]
  | Tarray elt n a =>
      simp only [sizeof]
      exact _root_.Int.mul_nonneg (sizeof_pos env elt) (le_max_left 0 n)
  | Tfunction => simp [sizeof]
  | Tstruct id =>
      simp only [sizeof]
      cases h : PTree.get id env with
      | none => simp
      | some co => exact co.co_sizeof_pos
  | Tunion id =>
      simp only [sizeof]
      cases h : PTree.get id env with
      | none => simp
      | some co => exact co.co_sizeof_pos
termination_by t

@[rocq_alias Ctypes.alignof_composite]
def alignof_composite (env : composite_env) : members → _root_.Int
  | [] => 1
  | (_, t) :: m' => max (alignof env t) (alignof_composite env m')

@[rocq_alias Ctypes.sizeof_struct]
def sizeof_struct (env : composite_env) : _root_.Int → members → _root_.Int
  | cur, [] => cur
  | cur, (_, t) :: m' =>
      sizeof_struct env (Coqlib.align cur (alignof env t) + sizeof env t) m'

@[rocq_alias Ctypes.sizeof_union]
def sizeof_union (env : composite_env) : members → _root_.Int
  | [] => 0
  | (_, t) :: m' => max (sizeof env t) (sizeof_union env m')

@[rocq_alias Ctypes.alignof_composite_two_p]
theorem alignof_composite_two_p (env : composite_env) (m : members) :
    ∃ n : Nat, alignof_composite env m = (2 : _root_.Int) ^ n := by
  induction m with
  | nil => exact ⟨0, by simp [alignof_composite]⟩
  | cons hd m ih =>
      rcases hd with ⟨id, t⟩
      rcases alignof_two_p env t with ⟨n, hn⟩
      rcases ih with ⟨n', hn'⟩
      by_cases hle : alignof env t ≤ alignof_composite env m
      · refine ⟨n', ?_⟩
        rw [alignof_composite, max_eq_right hle]
        exact hn'
      · have hge : alignof_composite env m ≤ alignof env t := le_of_not_ge hle
        refine ⟨n, ?_⟩
        rw [alignof_composite, max_eq_left hge]
        exact hn

@[rocq_alias Ctypes.alignof_composite_pos]
theorem alignof_composite_pos (env : composite_env) (m : members) (a : attr) :
    0 < align_attr a (alignof_composite env m) := by
  rcases align_attr_two_p _ a (alignof_composite_two_p env m) with ⟨n, hn⟩
  rw [hn]
  exact _root_.Int.pow_pos (by decide)

theorem align_nonneg (n amount : _root_.Int) (HN : 0 ≤ n) (HA : 0 < amount) :
    0 ≤ Coqlib.align n amount := by
  unfold Coqlib.align
  have hnum : 0 ≤ n + amount - 1 := by omega
  exact _root_.Int.mul_nonneg (_root_.Int.ediv_nonneg hnum (by omega)) (by omega)

@[rocq_alias Ctypes.align_divides]
theorem align_divides (n amount : _root_.Int) (HA : 0 < amount) :
    amount ∣ Coqlib.align n amount := by
  refine ⟨(n + amount - 1) / amount, ?_⟩
  simp [Coqlib.align, mul_comm]

theorem sizeof_struct_nonneg (env : composite_env) (cur : _root_.Int) (m : members)
    (HCUR : 0 ≤ cur) : 0 ≤ sizeof_struct env cur m := by
  induction m generalizing cur with
  | nil => simpa [sizeof_struct]
  | cons hd m ih =>
      rcases hd with ⟨id, t⟩
      apply ih
      exact _root_.Int.add_nonneg
        (align_nonneg cur (alignof env t) HCUR (alignof_pos env t))
        (sizeof_pos env t)

@[rocq_alias Ctypes.sizeof_union_pos]
theorem sizeof_union_pos (env : composite_env) (m : members) :
    0 ≤ sizeof_union env m := by
  induction m with
  | nil => simp [sizeof_union]
  | cons hd m ih =>
      rcases hd with ⟨id, t⟩
      simp only [sizeof_union]
      exact le_max_of_le_left (sizeof_pos env t)

@[rocq_alias Ctypes.sizeof_composite]
def sizeof_composite (env : composite_env) (su : struct_or_union) (m : members) :
    _root_.Int :=
  match su with
  | Struct => sizeof_struct env 0 m
  | Union => sizeof_union env m

@[rocq_alias Ctypes.sizeof_composite_pos]
theorem sizeof_composite_pos (env : composite_env) (su : struct_or_union) (m : members) :
    0 ≤ sizeof_composite env su m := by
  cases su with
  | Struct => exact sizeof_struct_nonneg env 0 m (by omega)
  | Union => exact sizeof_union_pos env m

@[rocq_alias Ctypes.rank_type]
def rank_type (ce : composite_env) : type → Nat
  | Tarray t' _ _ => rank_type ce t' + 1
  | Tstruct id _ | Tunion id _ =>
      match PTree.get id ce with | none => 0 | some co => co.co_rank + 1
  | _ => 0

@[rocq_alias Ctypes.rank_members]
def rank_members (ce : composite_env) : members → Nat
  | [] => 0
  | (_, t) :: m => max (rank_type ce t) (rank_members ce m)

@[rocq_alias Ctypes.complete_members]
def complete_members (env : composite_env) : members → Bool
  | [] => true
  | (_, t) :: m' => complete_type env t && complete_members env m'

@[rocq_alias Ctypes.composite_of_def]
def composite_of_def (env : composite_env) (id : ClightPlus.ident)
    (su : struct_or_union) (m : members) (a : attr) : Errors.res composite :=
  match PTree.get id env with
  | some _ => Errors.Error [Errors.MSG "Multiple definitions of struct or union ", Errors.CTX id]
  | none =>
      if complete_members env m then
        let al := align_attr a (alignof_composite env m)
        Errors.OK
          { co_su := su
            co_members := m
            co_attr := a
            co_sizeof := Coqlib.align (sizeof_composite env su m) al
            co_alignof := al
            co_rank := rank_members env m
            co_sizeof_pos := align_nonneg _ _ (sizeof_composite_pos env su m)
              (alignof_composite_pos env m a)
            co_alignof_two_p := align_attr_two_p _ a (alignof_composite_two_p env m)
            co_sizeof_alignof := align_divides _ _ (alignof_composite_pos env m a) }
      else
        Errors.Error [Errors.MSG "Incomplete struct or union ", Errors.CTX id]

@[rocq_alias Ctypes.add_composite_definitions]
def add_composite_definitions (env : composite_env) :
    List composite_definition → Errors.res composite_env
  | [] => Errors.OK env
  | Composite id su m a :: defs =>
      match composite_of_def env id su m a with
      | Errors.Error msg => Errors.Error msg
      | Errors.OK co => add_composite_definitions (PTree.set id co env) defs

@[rocq_alias Ctypes.build_composite_env]
def build_composite_env (defs : List composite_definition) : Errors.res composite_env :=
  add_composite_definitions (PTree.empty composite) defs

@[rocq_alias Ctypes.alignof_stable]
theorem alignof_stable (env env' : composite_env)
    (EXTENDS : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co)
    (t : type) (H : complete_type env t = true) :
    alignof env' t = alignof env t := by
  cases t with
  | Tarray t n a =>
      simp only [complete_type] at H
      simp only [alignof]
      rw [alignof_stable env env' EXTENDS t H]
  | Tstruct id a =>
      cases E : PTree.get id env with
      | none => simp [complete_type, E] at H
      | some co =>
          have E' := EXTENDS id co E
          simp [alignof, E, E']
  | Tunion id a =>
      cases E : PTree.get id env with
      | none => simp [complete_type, E] at H
      | some co =>
          have E' := EXTENDS id co E
          simp [alignof, E, E']
  | Tint sz si a => cases sz <;> simp [alignof]
  | Tfloat sz a => cases sz <;> simp [alignof]
  | _ => simp [complete_type, alignof] at H ⊢
termination_by t

@[rocq_alias Ctypes.sizeof_stable]
theorem sizeof_stable (env env' : composite_env)
    (EXTENDS : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co)
    (t : type) (H : complete_type env t = true) :
    sizeof env' t = sizeof env t := by
  cases t with
  | Tarray t n a =>
      simp only [complete_type] at H
      simp only [sizeof]
      rw [sizeof_stable env env' EXTENDS t H]
  | Tstruct id a =>
      cases E : PTree.get id env with
      | none => simp [complete_type, E] at H
      | some co =>
          have E' := EXTENDS id co E
          simp [sizeof, E, E']
  | Tunion id a =>
      cases E : PTree.get id env with
      | none => simp [complete_type, E] at H
      | some co =>
          have E' := EXTENDS id co E
          simp [sizeof, E, E']
  | Tint sz si a => cases sz <;> simp [sizeof]
  | Tfloat sz a => cases sz <;> simp [sizeof]
  | _ => simp [complete_type, sizeof] at H ⊢
termination_by t

@[rocq_alias Ctypes.complete_type_stable]
theorem complete_type_stable (env env' : composite_env)
    (EXTENDS : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co)
    (t : type) (H : complete_type env t = true) :
    complete_type env' t = true := by
  cases t with
  | Tarray t n a => exact complete_type_stable env env' EXTENDS t H
  | Tstruct id a =>
      cases E : PTree.get id env with
      | none => simp [complete_type, E] at H
      | some co =>
          have E' := EXTENDS id co E
          simp [complete_type, E']
  | Tunion id a =>
      cases E : PTree.get id env with
      | none => simp [complete_type, E] at H
      | some co =>
          have E' := EXTENDS id co E
          simp [complete_type, E']
  | _ => exact H
termination_by t

@[rocq_alias Ctypes.rank_type_stable]
theorem rank_type_stable (env env' : composite_env)
    (EXTENDS : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co)
    (t : type) (H : complete_type env t = true) :
    rank_type env' t = rank_type env t := by
  cases t with
  | Tarray t n a =>
      simp only [complete_type] at H
      simp only [rank_type]
      rw [rank_type_stable env env' EXTENDS t H]
  | Tstruct id a =>
      cases E : PTree.get id env with
      | none => simp [complete_type, E] at H
      | some co =>
          have E' := EXTENDS id co E
          simp [rank_type, E, E']
  | Tunion id a =>
      cases E : PTree.get id env with
      | none => simp [complete_type, E] at H
      | some co =>
          have E' := EXTENDS id co E
          simp [rank_type, E, E']
  | _ => rfl
termination_by t

@[rocq_alias Ctypes.alignof_composite_stable]
theorem alignof_composite_stable (env env' : composite_env)
    (EXTENDS : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co)
    (m : members) (H : complete_members env m = true) :
    alignof_composite env' m = alignof_composite env m := by
  induction m with
  | nil => rfl
  | cons hd m ih =>
      rcases hd with ⟨id, t⟩
      simp only [complete_members, Bool.and_eq_true] at H
      simp only [alignof_composite]
      rw [alignof_stable env env' EXTENDS t H.1, ih H.2]

@[rocq_alias Ctypes.sizeof_struct_stable]
theorem sizeof_struct_stable (env env' : composite_env)
    (EXTENDS : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co)
    (m : members) (pos : _root_.Int)
    (H : complete_members env m = true) :
    sizeof_struct env' pos m = sizeof_struct env pos m := by
  induction m generalizing pos with
  | nil => rfl
  | cons hd m ih =>
      rcases hd with ⟨id, t⟩
      simp only [complete_members, Bool.and_eq_true] at H
      simp only [sizeof_struct]
      rw [alignof_stable env env' EXTENDS t H.1,
        sizeof_stable env env' EXTENDS t H.1]
      exact ih _ H.2

@[rocq_alias Ctypes.sizeof_union_stable]
theorem sizeof_union_stable (env env' : composite_env)
    (EXTENDS : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co)
    (m : members) (H : complete_members env m = true) :
    sizeof_union env' m = sizeof_union env m := by
  induction m with
  | nil => rfl
  | cons hd m ih =>
      rcases hd with ⟨id, t⟩
      simp only [complete_members, Bool.and_eq_true] at H
      simp only [sizeof_union]
      rw [sizeof_stable env env' EXTENDS t H.1, ih H.2]

@[rocq_alias Ctypes.sizeof_composite_stable]
theorem sizeof_composite_stable (env env' : composite_env)
    (EXTENDS : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co)
    (su : struct_or_union) (m : members)
    (H : complete_members env m = true) :
    sizeof_composite env' su m = sizeof_composite env su m := by
  cases su with
  | Struct => exact sizeof_struct_stable env env' EXTENDS m 0 H
  | Union => exact sizeof_union_stable env env' EXTENDS m H

@[rocq_alias Ctypes.complete_members_stable]
theorem complete_members_stable (env env' : composite_env)
    (EXTENDS : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co)
    (m : members) (H : complete_members env m = true) :
    complete_members env' m = true := by
  induction m with
  | nil => rfl
  | cons hd m ih =>
      rcases hd with ⟨id, t⟩
      simp only [complete_members, Bool.and_eq_true] at H ⊢
      exact ⟨complete_type_stable env env' EXTENDS t H.1, ih H.2⟩

@[rocq_alias Ctypes.rank_members_stable]
theorem rank_members_stable (env env' : composite_env)
    (EXTENDS : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co)
    (m : members) (H : complete_members env m = true) :
    rank_members env' m = rank_members env m := by
  induction m with
  | nil => rfl
  | cons hd m ih =>
      rcases hd with ⟨id, t⟩
      simp only [complete_members, Bool.and_eq_true] at H
      simp only [rank_members]
      rw [rank_type_stable env env' EXTENDS t H.1, ih H.2]

@[rocq_alias Ctypes.add_composite_definitions_incr]
theorem add_composite_definitions_incr (id : ClightPlus.ident)
    (co : composite) (defs : List composite_definition)
    (env1 env2 : composite_env)
    (Hadd : add_composite_definitions env1 defs = Errors.OK env2)
    (Hget : PTree.get id env1 = some co) :
    PTree.get id env2 = some co := by
  induction defs generalizing env1 with
  | nil =>
      simp [add_composite_definitions] at Hadd
      subst env2
      exact Hget
  | cons d defs ih =>
      rcases d with ⟨id', su, m, a⟩
      simp only [add_composite_definitions] at Hadd
      cases E : composite_of_def env1 id' su m a with
      | Error msg => simp [E] at Hadd
      | OK co' =>
          rw [E] at Hadd
          apply ih (PTree.set id' co' env1) Hadd
          rw [PTree.gso]
          · exact Hget
          · intro Heq
            subst id'
            unfold composite_of_def at E
            rw [Hget] at E
            contradiction

@[rocq_alias Ctypes.composite_consistent]
structure composite_consistent (env : composite_env) (co : composite) : Prop where
  co_consistent_complete : complete_members env co.co_members = true
  co_consistent_alignof :
    co.co_alignof = align_attr co.co_attr (alignof_composite env co.co_members)
  co_consistent_sizeof :
    co.co_sizeof = Coqlib.align
      (sizeof_composite env co.co_su co.co_members) co.co_alignof
  co_consistent_rank : co.co_rank = rank_members env co.co_members

@[rocq_alias Ctypes.composite_env_consistent]
def composite_env_consistent (env : composite_env) : Prop :=
  ∀ id co, PTree.get id env = some co → composite_consistent env co

@[rocq_alias Ctypes.composite_consistent_stable]
theorem composite_consistent_stable (env env' : composite_env)
    (EXTENDS : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co)
    (co : composite) (H : composite_consistent env co) :
    composite_consistent env' co := by
  rcases H with ⟨HC, HA, HS, HR⟩
  constructor
  · exact complete_members_stable env env' EXTENDS _ HC
  · rw [HA, alignof_composite_stable env env' EXTENDS _ HC]
  · rw [HS, sizeof_composite_stable env env' EXTENDS _ _ HC]
  · rw [HR, rank_members_stable env env' EXTENDS _ HC]

@[rocq_alias Ctypes.composite_of_def_consistent]
theorem composite_of_def_consistent (env : composite_env)
    (id : ClightPlus.ident) (su : struct_or_union) (m : members) (a : attr)
    (co : composite) (H : composite_of_def env id su m a = Errors.OK co) :
    composite_consistent env co := by
  unfold composite_of_def at H
  cases E : PTree.get id env with
  | some old => simp [E] at H
  | none =>
      rw [E] at H
      cases C : complete_members env m <;> simp [C] at H
      subst co
      exact ⟨C, rfl, rfl, rfl⟩

@[rocq_alias Ctypes.build_composite_env_consistent]
theorem build_composite_env_consistent (defs : List composite_definition)
    (env : composite_env) (Hbuild : build_composite_env defs = Errors.OK env) :
    composite_env_consistent env := by
  have REC : ∀ (defs : List composite_definition) (env0 env : composite_env),
      add_composite_definitions env0 defs = Errors.OK env →
      composite_env_consistent env0 → composite_env_consistent env := by
    intro defs
    induction defs with
    | nil =>
        intro env0 env Hadd Hcons
        simp [add_composite_definitions] at Hadd
        subst env
        exact Hcons
    | cons d defs ih =>
        rcases d with ⟨id, su, m, a⟩
        intro env0 env Hadd Hcons
        simp only [add_composite_definitions] at Hadd
        cases E : composite_of_def env0 id su m a with
        | Error msg => simp [E] at Hadd
        | OK co =>
            rw [E] at Hadd
            apply ih (PTree.set id co env0) env Hadd
            intro id' co' Hget
            have Eempty : PTree.get id env0 = none := by
              unfold composite_of_def at E
              cases Eget : PTree.get id env0 with
              | none => rfl
              | some old => simp [Eget] at E
            have EXTENDS : ∀ id' co', PTree.get id' env0 = some co' →
                PTree.get id' (PTree.set id co env0) = some co' := by
              intro id' co' Hold
              rw [PTree.gso]
              · exact Hold
              · intro Heq
                subst id'
                rw [Eempty] at Hold
                contradiction
            rw [PTree.gsspec] at Hget
            by_cases Hid : id' = id
            · rw [if_pos Hid] at Hget
              subst id'
              have Hco : co' = co := Option.some.inj Hget |>.symm
              subst co'
              exact composite_consistent_stable env0 _ EXTENDS co
                (composite_of_def_consistent env0 id su m a co E)
            · rw [if_neg Hid] at Hget
              exact composite_consistent_stable env0 _ EXTENDS co'
                (Hcons id' co' Hget)
  apply REC defs (PTree.empty composite) env Hbuild
  intro id co Hget
  rw [PTree.gempty] at Hget
  contradiction

@[rocq_alias Ctypes.build_composite_env_charact]
theorem build_composite_env_charact (id : ClightPlus.ident)
    (su : struct_or_union) (m : members) (a : attr)
    (defs : List composite_definition) (env : composite_env)
    (Hbuild : build_composite_env defs = Errors.OK env)
    (Hin : Composite id su m a ∈ defs) :
    ∃ co, PTree.get id env = some co ∧ co.co_members = m ∧
      co.co_attr = a ∧ co.co_su = su := by
  have REC : ∀ (defs : List composite_definition) (env0 : composite_env),
      add_composite_definitions env0 defs = Errors.OK env →
      Composite id su m a ∈ defs →
      ∃ co, PTree.get id env = some co ∧ co.co_members = m ∧
        co.co_attr = a ∧ co.co_su = su := by
    intro defs
    induction defs with
    | nil => simp
    | cons d defs ih =>
        rcases d with ⟨id', su', m', a'⟩
        intro env0 Hbuild Hin
        simp only [add_composite_definitions] at Hbuild
        cases E : composite_of_def env0 id' su' m' a' with
        | Error msg => simp [E] at Hbuild
        | OK co =>
            rw [E] at Hbuild
            simp only [List.mem_cons] at Hin
            rcases Hin with Heq | Hin
            · cases Heq
              refine ⟨co,
                add_composite_definitions_incr id co defs
                  (PTree.set id co env0) env Hbuild (PTree.gss id co env0), ?_⟩
              unfold composite_of_def at E
              cases Eget : PTree.get id env0 with
              | some old => simp [Eget] at E
              | none =>
                  rw [Eget] at E
                  cases C : complete_members env0 m <;> simp [C] at E
                  subst co
                  exact ⟨rfl, rfl, rfl⟩
            · exact ih (PTree.set id' co env0) Hbuild Hin
  exact REC defs (PTree.empty composite) Hbuild Hin

@[rocq_alias Ctypes.build_composite_env_domain]
theorem build_composite_env_domain (env : composite_env)
    (defs : List composite_definition) (id : ClightPlus.ident) (co : composite)
    (Hbuild : build_composite_env defs = Errors.OK env)
    (Hget : PTree.get id env = some co) :
    Composite id co.co_su co.co_members co.co_attr ∈ defs := by
  have REC : ∀ (l : List composite_definition) (env0 env' : composite_env),
      add_composite_definitions env0 l = Errors.OK env' →
      PTree.get id env' = some co →
      PTree.get id env0 = some co ∨
        Composite id co.co_su co.co_members co.co_attr ∈ l := by
    intro l
    induction l with
    | nil =>
        intro env0 env' Hadd Hget'
        simp [add_composite_definitions] at Hadd
        subst env'
        exact Or.inl Hget'
    | cons d l ih =>
        rcases d with ⟨id', su, m, a⟩
        intro env0 env' Hadd Hget'
        simp only [add_composite_definitions] at Hadd
        cases E : composite_of_def env0 id' su m a with
        | Error msg => simp [E] at Hadd
        | OK co' =>
            rw [E] at Hadd
            rcases ih (PTree.set id' co' env0) env' Hadd Hget' with Hold | Hin
            · rw [PTree.gsspec] at Hold
              by_cases Hid : id = id'
              · rw [if_pos Hid] at Hold
                subst id'
                have Hco : co' = co := Option.some.inj Hold
                subst co'
                unfold composite_of_def at E
                cases Eget : PTree.get id env0 with
                | some old => simp [Eget] at E
                | none =>
                    rw [Eget] at E
                    cases C : complete_members env0 m <;> simp [C] at E
                    cases E
                    exact Or.inr (by simp)
              · rw [if_neg Hid] at Hold
                exact Or.inl Hold
            · exact Or.inr (List.mem_cons_of_mem _ Hin)
  unfold build_composite_env at Hbuild
  rcases REC defs (PTree.empty composite) env Hbuild Hget with Hempty | Hin
  · rw [PTree.gempty] at Hempty
    contradiction
  · exact Hin

@[rocq_alias Ctypes.fundef]
inductive fundef (F : Type) : Type where
  | Internal (f : F)
  | External (ef : ClightPlus.external_function) (args : typelist) (res : type)
      (cc : ClightPlus.calling_convention)

@[rocq_alias Ctypes.program]
structure program (F : Type) : Type where
  prog_defs : List (ClightPlus.ident × ClightPlus.globdef (fundef F) type)
  prog_public : List ClightPlus.ident
  prog_main : ClightPlus.ident
  prog_types : List composite_definition
  prog_comp_env : composite_env
  prog_comp_env_eq : build_composite_env prog_types = Errors.OK prog_comp_env

@[rocq_alias Ctypes.program_of_program]
def program_of_program {F : Type} (p : program F) :
    ClightPlus.program (fundef F) type where
  prog_defs := p.prog_defs
  prog_public := p.prog_public
  prog_main := p.prog_main

instance instCoeCtypesProgramASTProgram {F : Type} :
    Coe (program F) (ClightPlus.program (fundef F) type) where
  coe := program_of_program

/-! ## Separate compilation and linking -/

@[rocq_alias Ctypes.Linker_types]
def Linker_types : ClightPlus.Linker type where
  link := fun t1 t2 => if t1 = t2 then some t1 else none
  linkorder := Eq
  linkorder_refl := by simp
  linkorder_trans := by intro _ _ _; exact Eq.trans
  link_linkorder := by
    intro x y z H
    by_cases Heq : x = y
    · subst y
      simp at H
      subst z
      exact ⟨rfl, rfl⟩
    · simp [Heq] at H

attribute [instance] Linker_types

@[rocq_alias Ctypes.check_compat_composite]
def check_compat_composite (l : List composite_definition)
    (cd : composite_definition) : Bool :=
  l.all fun cd' =>
    if name_composite_def cd' = name_composite_def cd then
      decide (cd = cd')
    else true

@[rocq_alias Ctypes.filter_redefs]
def filter_redefs (l1 l2 : List composite_definition) :
    List composite_definition :=
  let names1 := l1.map name_composite_def
  l2.filter fun cd => decide (name_composite_def cd ∉ names1)

@[rocq_alias Ctypes.link_composite_defs]
def link_composite_defs (l1 l2 : List composite_definition) :
    Option (List composite_definition) :=
  if l1.all (check_compat_composite l2) then
    some (l1 ++ filter_redefs l1 l2)
  else none

@[rocq_alias Ctypes.link_composite_def_inv]
theorem link_composite_def_inv (l1 l2 l : List composite_definition)
    (Hlink : link_composite_defs l1 l2 = some l) :
    (∀ cd1 cd2, cd1 ∈ l1 → cd2 ∈ l2 →
      name_composite_def cd2 = name_composite_def cd1 → cd2 = cd1) ∧
    l = l1 ++ filter_redefs l1 l2 ∧
    (∀ x, x ∈ l ↔ x ∈ l1 ∨ x ∈ l2) := by
  unfold link_composite_defs at Hlink
  split at Hlink
  · rename_i Hall
    have Hleq : l = l1 ++ filter_redefs l1 l2 :=
      (Option.some.inj Hlink).symm
    have Hunique : ∀ cd1 cd2, cd1 ∈ l1 → cd2 ∈ l2 →
        name_composite_def cd2 = name_composite_def cd1 → cd2 = cd1 := by
      intro cd1 cd2 Hin1 Hin2 Hname
      have HC1 := (List.all_eq_true.mp Hall) cd1 Hin1
      unfold check_compat_composite at HC1
      have HC2 := (List.all_eq_true.mp HC1) cd2 Hin2
      simp [Hname] at HC2
      exact HC2.symm
    refine ⟨Hunique, Hleq, ?_⟩
    intro x
    subst l
    constructor
    · intro Hin
      rcases List.mem_append.mp Hin with Hin | Hin
      · exact Or.inl Hin
      · exact Or.inr (List.mem_of_mem_filter Hin)
    · rintro (Hin | Hin)
      · exact List.mem_append_left _ Hin
      · by_cases Hname : name_composite_def x ∈ l1.map name_composite_def
        · rcases List.mem_map.mp Hname with ⟨y, Hy, Heq⟩
          have Hxy := Hunique y x Hy Hin Heq.symm
          subst y
          exact List.mem_append_left _ Hy
        · apply List.mem_append_right l1
          exact List.mem_filter.mpr ⟨Hin, by simp [Hname]⟩
  · simp at Hlink

@[rocq_alias Ctypes.Linker_composite_defs]
def Linker_composite_defs : ClightPlus.Linker (List composite_definition) where
  link := link_composite_defs
  linkorder := List.Subset
  linkorder_refl := fun _ _ h => h
  linkorder_trans := by
    intro _ _ _ H12 H23 _ Hin
    exact H23 (H12 Hin)
  link_linkorder := by
    intro l1 l2 l H
    have HI := link_composite_def_inv l1 l2 l H
    constructor <;> intro x Hx
    · exact (HI.2.2 x).mpr (Or.inl Hx)
    · exact (HI.2.2 x).mpr (Or.inr Hx)

attribute [instance] Linker_composite_defs

@[rocq_alias Ctypes.add_composite_definitions_append]
theorem add_composite_definitions_append
    (l1 l2 : List composite_definition) (env env'' : composite_env) :
    add_composite_definitions env (l1 ++ l2) = Errors.OK env'' ↔
      ∃ env', add_composite_definitions env l1 = Errors.OK env' ∧
        add_composite_definitions env' l2 = Errors.OK env'' := by
  induction l1 generalizing env with
  | nil =>
      simp [add_composite_definitions]
  | cons d l1 ih =>
      rcases d with ⟨id, su, m, a⟩
      simp only [List.cons_append, add_composite_definitions]
      cases E : composite_of_def env id su m a with
      | Error msg => simp [E]
      | OK co =>
          simpa using ih (PTree.set id co env)

@[rocq_alias Ctypes.composite_eq]
theorem composite_eq
    (su1 : struct_or_union) (m1 : members) (a1 : attr)
    (sz1 al1 : _root_.Int) (r1 : Nat)
    (pos1 : sz1 ≥ 0) (al2p1 : ∃ n : Nat, al1 = (2 : _root_.Int) ^ n)
    (szal1 : al1 ∣ sz1)
    (su2 : struct_or_union) (m2 : members) (a2 : attr)
    (sz2 al2 : _root_.Int) (r2 : Nat)
    (pos2 : sz2 ≥ 0) (al2p2 : ∃ n : Nat, al2 = (2 : _root_.Int) ^ n)
    (szal2 : al2 ∣ sz2)
    (Hsu : su1 = su2) (Hm : m1 = m2) (Ha : a1 = a2)
    (Hsz : sz1 = sz2) (Hal : al1 = al2) (Hr : r1 = r2) :
    composite.mk su1 m1 a1 sz1 al1 r1 pos1 al2p1 szal1 =
      composite.mk su2 m2 a2 sz2 al2 r2 pos2 al2p2 szal2 := by
  subst su2
  subst m2
  subst a2
  subst sz2
  subst al2
  subst r2
  rfl

@[rocq_alias Ctypes.composite_of_def_eq]
theorem composite_of_def_eq (env : composite_env) (id : ClightPlus.ident)
    (co : composite) (Hcons : composite_consistent env co)
    (Hnone : PTree.get id env = none) :
    composite_of_def env id co.co_su co.co_members co.co_attr = Errors.OK co := by
  rcases co with ⟨su, m, a, sz, al, rk, Hpos, Hpow, Hdiv⟩
  rcases Hcons with ⟨HC, HA, HS, HR⟩
  simp only [composite.co_su, composite.co_members, composite.co_attr,
    composite.co_sizeof, composite.co_alignof, composite.co_rank] at HA HS HR ⊢
  unfold composite_of_def
  rw [Hnone, HC]
  simp only [if_true]
  subst al
  subst sz
  subst rk
  rfl

@[rocq_alias Ctypes.composite_consistent_unique]
theorem composite_consistent_unique (env : composite_env)
    (co1 co2 : composite)
    (Hcons1 : composite_consistent env co1)
    (Hcons2 : composite_consistent env co2)
    (Hsu : co1.co_su = co2.co_su)
    (Hm : co1.co_members = co2.co_members)
    (Ha : co1.co_attr = co2.co_attr) : co1 = co2 := by
  rcases co1 with ⟨su1, m1, a1, sz1, al1, rk1, Hpos1, Hpow1, Hdiv1⟩
  rcases co2 with ⟨su2, m2, a2, sz2, al2, rk2, Hpos2, Hpow2, Hdiv2⟩
  simp only [composite.co_su, composite.co_members, composite.co_attr,
    composite.co_sizeof, composite.co_alignof, composite.co_rank] at *
  subst su2
  subst m2
  subst a2
  rcases Hcons1 with ⟨HC1, HA1, HS1, HR1⟩
  rcases Hcons2 with ⟨HC2, HA2, HS2, HR2⟩
  simp only [composite.co_su, composite.co_members, composite.co_attr,
    composite.co_sizeof, composite.co_alignof, composite.co_rank] at HC1 HA1 HS1 HR1 HC2 HA2 HS2 HR2
  have Hal : al1 = al2 := HA1.trans HA2.symm
  have Hsz : sz1 = sz2 := by rw [HS1, HS2, Hal]
  have Hrk : rk1 = rk2 := HR1.trans HR2.symm
  exact composite_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl Hsz Hal Hrk

@[rocq_alias Ctypes.composite_of_def_stable]
theorem composite_of_def_stable (env env' : composite_env)
    (EXTENDS : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co)
    (id : ClightPlus.ident) (su : struct_or_union) (m : members) (a : attr)
    (co : composite) (Hnone : PTree.get id env' = none)
    (Hdef : composite_of_def env id su m a = Errors.OK co) :
    composite_of_def env' id su m a = Errors.OK co := by
  have Hcons := composite_of_def_consistent env id su m a co Hdef
  have Hfields : co.co_su = su ∧ co.co_members = m ∧ co.co_attr = a := by
    unfold composite_of_def at Hdef
    cases E : PTree.get id env with
    | some old => simp [E] at Hdef
    | none =>
        rw [E] at Hdef
        cases C : complete_members env m <;> simp [C] at Hdef
        cases Hdef
        exact ⟨rfl, rfl, rfl⟩
  rw [← Hfields.1, ← Hfields.2.1, ← Hfields.2.2]
  exact composite_of_def_eq env' id co
    (composite_consistent_stable env env' EXTENDS co Hcons) Hnone

private theorem composite_of_def_fields (env : composite_env)
    (id : ClightPlus.ident) (su : struct_or_union) (m : members) (a : attr)
    (co : composite) (H : composite_of_def env id su m a = Errors.OK co) :
    PTree.get id env = none ∧ co.co_su = su ∧ co.co_members = m ∧
      co.co_attr = a := by
  unfold composite_of_def at H
  cases E : PTree.get id env with
  | some old => simp [E] at H
  | none =>
      rw [E] at H
      cases C : complete_members env m <;> simp [C] at H
      cases H
      exact ⟨rfl, rfl, rfl, rfl⟩

private theorem build_composite_env_not_name
    (defs : List composite_definition) (env : composite_env)
    (Hbuild : build_composite_env defs = Errors.OK env)
    (id : ClightPlus.ident)
    (Hnot : id ∉ defs.map name_composite_def) : PTree.get id env = none := by
  cases E : PTree.get id env with
  | none => rfl
  | some co =>
      have Hin := build_composite_env_domain env defs id co Hbuild E
      exact (Hnot (List.mem_map.mpr ⟨_, Hin, rfl⟩)).elim

@[rocq_alias Ctypes.link_add_composite_definitions]
opaque link_add_composite_definitions
    (l0 : List composite_definition) (env0 : composite_env)
    (Hbuild0 : build_composite_env l0 = Errors.OK env0)
    (l : List composite_definition) (env1 env1' env2 : composite_env)
    (Hadd : add_composite_definitions env1 l = Errors.OK env1')
    (AGREE1 : ∀ id co, PTree.get id env1 = some co →
      PTree.get id env2 = some co)
    (AGREE0 : ∀ id co, PTree.get id env0 = some co →
      PTree.get id env2 = some co)
    (AGREE2 : ∀ id, PTree.get id env2 =
      if id ∈ l0.map name_composite_def then PTree.get id env0
      else PTree.get id env1)
    (UNIQUE : ∀ cd1 cd2, cd1 ∈ l0 → cd2 ∈ l →
      name_composite_def cd2 = name_composite_def cd1 → cd2 = cd1) :
    { env2' : composite_env //
      add_composite_definitions env2 (filter_redefs l0 l) = Errors.OK env2' ∧
      (∀ id co, PTree.get id env1' = some co →
        PTree.get id env2' = some co) ∧
      (∀ id co, PTree.get id env0 = some co →
        PTree.get id env2' = some co) } := by
  induction l generalizing env1 env2 with
  | nil =>
      simp [add_composite_definitions] at Hadd
      subst env1'
      exact ⟨env2, by simp [filter_redefs, add_composite_definitions], AGREE1, AGREE0⟩
  | cons d l ih =>
      rcases d with ⟨id, su, m, a⟩
      simp only [add_composite_definitions] at Hadd
      cases E : composite_of_def env1 id su m a with
      | Error msg => simp [E] at Hadd
      | OK co =>
          rw [E] at Hadd
          have Hfields := composite_of_def_fields env1 id su m a co E
          by_cases Hname : id ∈ l0.map name_composite_def
          · have AGREE1' : ∀ id' co',
                PTree.get id' (PTree.set id co env1) = some co' →
                PTree.get id' env2 = some co' := by
              intro id' co' Hget
              rw [PTree.gsspec] at Hget
              by_cases Hid : id' = id
              · rw [if_pos Hid] at Hget
                subst id'
                have Hco : co = co' := Option.some.inj Hget
                subst co'
                rcases List.mem_map.mp Hname with ⟨cd0, Hin0, Hcdname⟩
                have Hcd : Composite id su m a = cd0 :=
                  UNIQUE cd0 (Composite id su m a) Hin0 (by simp)
                    Hcdname.symm
                subst cd0
                obtain ⟨co0, Hget0, Hm0, Ha0, Hsu0⟩ :=
                  build_composite_env_charact id su m a l0 env0
                    Hbuild0 Hin0
                have Hcons0 := composite_consistent_stable env0 env2 AGREE0 co0
                  (build_composite_env_consistent l0 env0 Hbuild0 id co0 Hget0)
                have Hcons := composite_consistent_stable env1 env2 AGREE1 co
                  (composite_of_def_consistent env1 id su m a co E)
                have Hsame : co0 = co := composite_consistent_unique env2 co0 co
                  Hcons0 Hcons (Hsu0.trans Hfields.2.1.symm)
                  (Hm0.trans Hfields.2.2.1.symm)
                  (Ha0.trans Hfields.2.2.2.symm)
                rw [← Hsame]
                exact AGREE0 id co0 Hget0
              · rw [if_neg Hid] at Hget
                exact AGREE1 id' co' Hget
            have AGREE2' : ∀ id', PTree.get id' env2 =
                if id' ∈ l0.map name_composite_def then PTree.get id' env0
                else PTree.get id' (PTree.set id co env1) := by
              intro id'
              rw [AGREE2 id']
              by_cases Hin : id' ∈ l0.map name_composite_def
              · simp [Hin]
              · have Hne : id' ≠ id := by
                  intro Heq
                  subst id'
                  exact Hin Hname
                simp [Hin, PTree.gso id' id co env1 Hne]
            obtain ⟨env2', Hadd2, Hinc1, Hinc0⟩ :=
              ih (PTree.set id co env1) env2 Hadd AGREE1' AGREE0
                AGREE2' (by
                  intro cd1 cd2 Hin1 Hin2 Hnames
                  exact UNIQUE cd1 cd2 Hin1 (List.mem_cons_of_mem _ Hin2) Hnames)
            refine ⟨env2', ?_, Hinc1, Hinc0⟩
            have Hfilter : filter_redefs l0 (Composite id su m a :: l) =
                filter_redefs l0 l := by
              have Hpred : ¬(∀ cd ∈ l0,
                  name_composite_def cd ≠ id) := by
                intro Hall
                rcases List.mem_map.mp Hname with ⟨cd, Hin, Heq⟩
                exact Hall cd Hin Heq
              unfold filter_redefs
              apply List.filter_cons_of_neg
              simp only [Bool.not_eq_true, decide_eq_false_iff_not]
              intro Hnot
              exact Hnot (by simpa using! Hname)
            rw [Hfilter]
            exact Hadd2
          · have Hnone2 : PTree.get id env2 = none := by
              rw [AGREE2 id, if_neg Hname]
              exact Hfields.1
            have E2 : composite_of_def env2 id su m a = Errors.OK co :=
              composite_of_def_stable env1 env2 AGREE1 id su m a co Hnone2 E
            have AGREE1' : ∀ id' co',
                PTree.get id' (PTree.set id co env1) = some co' →
                PTree.get id' (PTree.set id co env2) = some co' := by
              intro id' co' Hget
              rw [PTree.gsspec] at Hget ⊢
              by_cases Hid : id' = id
              · simp [Hid] at Hget ⊢
                exact Hget
              · simp [Hid] at Hget ⊢
                exact AGREE1 id' co' Hget
            have Hnone0 := build_composite_env_not_name l0 env0 Hbuild0 id Hname
            have AGREE0' : ∀ id' co', PTree.get id' env0 = some co' →
                PTree.get id' (PTree.set id co env2) = some co' := by
              intro id' co' Hget
              rw [PTree.gsspec]
              by_cases Hid : id' = id
              · subst id'
                rw [Hnone0] at Hget
                contradiction
              · rw [if_neg Hid]
                exact AGREE0 id' co' Hget
            have AGREE2' : ∀ id', PTree.get id' (PTree.set id co env2) =
                if id' ∈ l0.map name_composite_def then PTree.get id' env0
                else PTree.get id' (PTree.set id co env1) := by
              intro id'
              rw [PTree.gsspec, PTree.gsspec]
              by_cases Hid : id' = id
              · subst id'
                simp [Hname]
              · rw [if_neg Hid, if_neg Hid]
                exact AGREE2 id'
            obtain ⟨env2', Hadd2, Hinc1, Hinc0⟩ :=
              ih (PTree.set id co env1) (PTree.set id co env2) Hadd
                AGREE1' AGREE0' AGREE2' (by
                  intro cd1 cd2 Hin1 Hin2 Hnames
                  exact UNIQUE cd1 cd2 Hin1 (List.mem_cons_of_mem _ Hin2) Hnames)
            refine ⟨env2', ?_, Hinc1, Hinc0⟩
            have Hfilter : filter_redefs l0 (Composite id su m a :: l) =
                Composite id su m a :: filter_redefs l0 l := by
              have Hpred : ∀ cd ∈ l0,
                  name_composite_def cd ≠ id := by
                intro cd Hin Heq
                exact Hname (List.mem_map.mpr ⟨cd, Hin, Heq⟩)
              unfold filter_redefs
              apply List.filter_cons_of_pos
              simp only [decide_eq_true_eq]
              intro Hin
              exact Hname (by simpa using! Hin)
            rw [Hfilter]
            simp only [add_composite_definitions]
            rw [E2]
            exact Hadd2

@[rocq_alias Ctypes.link_build_composite_env]
opaque link_build_composite_env
    (l1 l2 l : List composite_definition) (env1 env2 : composite_env)
    (Hbuild1 : build_composite_env l1 = Errors.OK env1)
    (Hbuild2 : build_composite_env l2 = Errors.OK env2)
    (Hlink : ClightPlus.link l1 l2 = some l) :
    { env : composite_env //
      build_composite_env l = Errors.OK env ∧
      (∀ id co, PTree.get id env1 = some co → PTree.get id env = some co) ∧
      (∀ id co, PTree.get id env2 = some co → PTree.get id env = some co) } := by
  change link_composite_defs l1 l2 = some l at Hlink
  rcases link_composite_def_inv l1 l2 l Hlink with ⟨Hunique, Hl, _⟩
  have HagreeEmpty : ∀ id co,
      PTree.get id (PTree.empty composite) = some co →
      PTree.get id env1 = some co := by
    intro id co Hget
    rw [PTree.gempty] at Hget
    contradiction
  have HagreeChoice : ∀ id, PTree.get id env1 =
      if id ∈ l1.map name_composite_def then PTree.get id env1
      else PTree.get id (PTree.empty composite) := by
    intro id
    by_cases Hin : id ∈ l1.map name_composite_def
    · simp [Hin]
    · have Hnone := build_composite_env_not_name l1 env1 Hbuild1 id Hin
      simp [Hin, Hnone, PTree.gempty]
  obtain ⟨env, Hadd, Hinc2, Hinc1⟩ :=
    link_add_composite_definitions l1 env1 Hbuild1 l2
      (PTree.empty composite) env2 env1 Hbuild2 HagreeEmpty
      (fun _ _ h => h) HagreeChoice Hunique
  refine ⟨env, ?_, Hinc1, Hinc2⟩
  rw [Hl]
  unfold build_composite_env
  exact (add_composite_definitions_append l1 (filter_redefs l1 l2)
    (PTree.empty composite) env).2 ⟨env1, Hbuild1, Hadd⟩

@[rocq_alias Ctypes.link_fundef]
def link_fundef {F : Type} (fd1 fd2 : fundef F) : Option (fundef F) :=
  match fd1, fd2 with
  | fundef.Internal _, fundef.Internal _ => none
  | fundef.External ef1 targs1 tres1 cc1,
      fundef.External ef2 targs2 tres2 cc2 =>
      if ef1 = ef2 ∧ targs1 = targs2 ∧ tres1 = tres2 ∧ cc1 = cc2 then
        some (fundef.External ef1 targs1 tres1 cc1)
      else none
  | fundef.Internal f, fundef.External (EF_external _ _) _ _ _ =>
      some (fundef.Internal f)
  | fundef.Internal _, fundef.External _ _ _ _ => none
  | fundef.External (EF_external _ _) _ _ _, fundef.Internal f =>
      some (fundef.Internal f)
  | fundef.External _ _ _ _, fundef.Internal _ => none

@[rocq_alias Ctypes.linkorder_fundef]
inductive linkorder_fundef {F : Type} : fundef F → fundef F → Prop where
  | linkorder_fundef_refl (fd : fundef F) : linkorder_fundef fd fd
  | linkorder_fundef_ext_int (f : F) (id : String) (sg : signature)
      (targs : typelist) (tres : type) (cc : calling_convention) :
      linkorder_fundef (fundef.External (EF_external id sg) targs tres cc)
        (fundef.Internal f)

export linkorder_fundef (linkorder_fundef_refl linkorder_fundef_ext_int)

@[rocq_alias Ctypes.Linker_fundef]
def Linker_fundef (F : Type) : ClightPlus.Linker (fundef F) where
  link := link_fundef
  linkorder := linkorder_fundef
  linkorder_refl := linkorder_fundef_refl
  linkorder_trans := by
    intro x y z Hxy Hyz
    cases Hxy <;> cases Hyz <;> constructor
  link_linkorder := by
    intro x y z H
    cases x with
    | Internal f1 =>
        cases y with
        | Internal f2 => simp [link_fundef] at H
        | External ef args res cc =>
            cases ef <;> simp [link_fundef] at H
            case EF_external id sg =>
              subst z
              exact ⟨linkorder_fundef_refl _,
                linkorder_fundef_ext_int f1 id sg args res cc⟩
    | External ef1 args1 res1 cc1 =>
        cases y with
        | Internal f2 =>
            cases ef1 <;> simp [link_fundef] at H
            case EF_external id sg =>
              subst z
              exact ⟨linkorder_fundef_ext_int f2 id sg args1 res1 cc1,
                linkorder_fundef_refl _⟩
        | External ef2 args2 res2 cc2 =>
            by_cases Heq : ef1 = ef2 ∧ args1 = args2 ∧ res1 = res2 ∧ cc1 = cc2
            · rcases Heq with ⟨rfl, rfl, rfl, rfl⟩
              simp [link_fundef] at H
              subst z
              exact ⟨linkorder_fundef_refl _, linkorder_fundef_refl _⟩
            · simp [link_fundef, Heq] at H

attribute [instance] Linker_fundef

@[rocq_alias Ctypes.link_fundef_either]
theorem link_fundef_either (F : Type) (f1 f2 f : fundef F)
    (H : ClightPlus.link f1 f2 = some f) : f = f1 ∨ f = f2 := by
  change link_fundef f1 f2 = some f at H
  cases f1 with
  | Internal fn1 =>
      cases f2 with
      | Internal fn2 => simp [link_fundef] at H
      | External ef args res cc =>
          cases ef <;> simp [link_fundef] at H
          subst f
          exact Or.inl rfl
  | External ef1 args1 res1 cc1 =>
      cases f2 with
      | Internal fn2 =>
          cases ef1 <;> simp [link_fundef] at H
          subst f
          exact Or.inr rfl
      | External ef2 args2 res2 cc2 =>
          by_cases Heq : ef1 = ef2 ∧ args1 = args2 ∧ res1 = res2 ∧ cc1 = cc2
          · rcases Heq with ⟨rfl, rfl, rfl, rfl⟩
            simp [link_fundef] at H
            subst f
            exact Or.inl rfl
          · simp [link_fundef, Heq] at H

@[rocq_alias Ctypes.lift_option]
def lift_option {A : Type} (opt : Option A) :
    { x // opt = some x } ⊕ PLift (opt = none) :=
  match opt with
  | some x => Sum.inl ⟨x, rfl⟩
  | none => Sum.inr ⟨rfl⟩

@[rocq_alias Ctypes.link_program]
def link_program {F : Type} (p1 p2 : program F) : Option (program F) :=
  match ClightPlus.link (program_of_program p1) (program_of_program p2) with
  | none => none
  | some p =>
      match ClightPlus.link p1.prog_types p2.prog_types with
      | none => none
      | some typs =>
          match Henv : build_composite_env typs with
          | Errors.Error _ => none
          | Errors.OK env =>
              some
                { prog_defs := p.prog_defs
                  prog_public := p.prog_public
                  prog_main := p.prog_main
                  prog_types := typs
                  prog_comp_env := env
                  prog_comp_env_eq := Henv }

@[rocq_alias Ctypes.linkorder_program]
def linkorder_program {F : Type} (p1 p2 : program F) : Prop :=
  ClightPlus.linkorder (program_of_program p1) (program_of_program p2) ∧
  ∀ id co, PTree.get id p1.prog_comp_env = some co →
    PTree.get id p2.prog_comp_env = some co

@[rocq_alias Ctypes.Linker_program]
def Linker_program (F : Type) : ClightPlus.Linker (program F) where
  link := link_program
  linkorder := linkorder_program
  linkorder_refl := by
    intro p
    exact ⟨ClightPlus.linkorder_refl _, fun _ _ h => h⟩
  linkorder_trans := by
    intro p1 p2 p3 H12 H23
    exact ⟨ClightPlus.linkorder_trans _ _ _ H12.1 H23.1,
      fun id co h => H23.2 id co (H12.2 id co h)⟩
  link_linkorder := by
    intro p1 p2 p H
    unfold link_program at H
    split at H
    next => contradiction
    next past Hast =>
      split at H
      next => contradiction
      next typs Htypes =>
        split at H
        next => contradiction
        next env Henv =>
          simp only [Option.some.injEq] at H
          subst p
          have HA := ClightPlus.link_linkorder _ _ _ Hast
          obtain ⟨env', Henv', Hinc1, Hinc2⟩ :=
            link_build_composite_env p1.prog_types p2.prog_types typs
              p1.prog_comp_env p2.prog_comp_env p1.prog_comp_env_eq
              p2.prog_comp_env_eq Htypes
          rw [Henv] at Henv'
          cases Henv'
          exact ⟨⟨HA.1, Hinc1⟩, ⟨HA.2, Hinc2⟩⟩

attribute [instance] Linker_program

/- Preserve the `Global Opaque` boundaries from `Ctypes.v`.  The composite-list
linker is intentionally absent: Rocq does not seal that instance here. -/
set_option allowUnsafeReducibility true in
attribute [irreducible] Linker_types Linker_fundef Linker_program

end ClightPlus.Ctypes
