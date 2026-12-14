/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Cop
public import ClightPlus.CompCert.Globalenvs
public import ClightPlus.CompCert.Smallstep
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # The Clight abstract syntax -/

namespace ClightPlus.Clight

open Ctypes Cop

@[rocq_alias Clight.expr]
inductive expr : Type where
  | Econst_int (i : ClightPlus.int) (ty : Ctypes.type)
  | Econst_float (f : ClightPlus.float) (ty : Ctypes.type)
  | Econst_single (f : ClightPlus.float32) (ty : Ctypes.type)
  | Econst_long (i : ClightPlus.int64) (ty : Ctypes.type)
  | Evar (id : ClightPlus.ident) (ty : Ctypes.type)
  | Etempvar (id : ClightPlus.ident) (ty : Ctypes.type)
  | Ederef (e : expr) (ty : Ctypes.type)
  | Eaddrof (e : expr) (ty : Ctypes.type)
  | Eunop (op : unary_operation) (e : expr) (ty : Ctypes.type)
  | Ebinop (op : binary_operation) (e1 e2 : expr) (ty : Ctypes.type)
  | Ecast (e : expr) (ty : Ctypes.type)
  | Efield (e : expr) (id : ClightPlus.ident) (ty : Ctypes.type)
  | Esizeof (ty szty : Ctypes.type)
  | Ealignof (ty alty : Ctypes.type)
  deriving DecidableEq

export expr
  (Econst_int Econst_float Econst_single Econst_long Evar Etempvar Ederef Eaddrof Eunop Ebinop
    Ecast Efield Esizeof Ealignof)

@[rocq_alias Clight.typeof]
def typeof : expr → Ctypes.type
  | Econst_int _ ty | Econst_float _ ty | Econst_single _ ty | Econst_long _ ty
  | Evar _ ty | Etempvar _ ty | Ederef _ ty | Eaddrof _ ty | Eunop _ _ ty
  | Ebinop _ _ _ ty | Ecast _ ty | Efield _ _ ty | Esizeof _ ty | Ealignof _ ty => ty

@[rocq_alias Clight.label]
abbrev label := ClightPlus.ident

mutual
  @[rocq_alias Clight.statement]
  inductive statement : Type where
    | Sskip
    | Sassign (lhs rhs : expr)
    | Sset (id : ClightPlus.ident) (rhs : expr)
    | Scall (dst : Option ClightPlus.ident) (fn : expr) (args : List expr)
    | Sbuiltin (dst : Option ClightPlus.ident) (ef : ClightPlus.external_function)
        (tyargs : Ctypes.typelist) (args : List expr)
    | Ssequence (s1 s2 : statement)
    | Sifthenelse (e : expr) (s1 s2 : statement)
    | Sloop (s1 s2 : statement)
    | Sbreak
    | Scontinue
    | Sreturn (e : Option expr)
    | Sswitch (e : expr) (cases : labeled_statements)
    | Slabel (lbl : label) (s : statement)
    | Sgoto (lbl : label)
    deriving DecidableEq

  @[rocq_alias Clight.labeled_statements]
  inductive labeled_statements : Type where
    | LSnil
    | LScons (key : Option _root_.Int) (s : statement) (cases : labeled_statements)
    deriving DecidableEq
end

export statement
  (Sskip Sassign Sset Scall Sbuiltin Ssequence Sifthenelse Sloop Sbreak Scontinue Sreturn
    Sswitch Slabel Sgoto)
export labeled_statements (LSnil LScons)

@[rocq_alias Clight.Swhile]
def Swhile (e : expr) (s : statement) : statement :=
  Sloop (Ssequence (Sifthenelse e Sskip Sbreak) s) Sskip

@[rocq_alias Clight.Sdowhile]
def Sdowhile (s : statement) (e : expr) : statement :=
  Sloop s (Sifthenelse e Sskip Sbreak)

@[rocq_alias Clight.Sfor]
def Sfor (s1 : statement) (e2 : expr) (s3 s4 : statement) : statement :=
  Ssequence s1 (Sloop (Ssequence (Sifthenelse e2 Sskip Sbreak) s3) s4)

@[rocq_alias Clight.function]
structure function : Type where
  fn_return : Ctypes.type
  fn_callconv : ClightPlus.calling_convention
  fn_params : List (ClightPlus.ident × Ctypes.type)
  fn_vars : List (ClightPlus.ident × Ctypes.type)
  fn_temps : List (ClightPlus.ident × Ctypes.type)
  fn_body : statement
  deriving DecidableEq

@[rocq_alias Clight.var_names]
def var_names (vars : List (ClightPlus.ident × Ctypes.type)) : List ClightPlus.ident :=
  vars.map Prod.fst

@[rocq_alias Clight.fundef]
abbrev fundef := Ctypes.fundef function

@[rocq_alias Clight.program]
abbrev program := Ctypes.program function

@[rocq_alias Clight.genv]
structure genv : Type where
  genv_genv : Genv.t fundef Ctypes.type
  genv_cenv : Ctypes.composite_env

instance : Coe genv (Genv.t fundef Ctypes.type) where
  coe := genv.genv_genv

@[rocq_alias Clight.globalenv]
def globalenv (p : program) : genv where
  genv_genv := Genv.globalenv (Ctypes.program_of_program p)
  genv_cenv := p.prog_comp_env

@[rocq_alias Clight.type_of_function]
def type_of_function (f : function) : Ctypes.type :=
  Ctypes.Tfunction (Ctypes.type_of_params f.fn_params) f.fn_return f.fn_callconv

@[rocq_alias Clight.type_of_fundef]
def type_of_fundef : fundef → Ctypes.type
  | Ctypes.fundef.Internal fd => type_of_function fd
  | Ctypes.fundef.External _ args res cc => Ctypes.Tfunction args res cc

/-! ## Operational-semantics support used by ClightPlus -/

@[rocq_alias Clight.env]
abbrev env := ClightPlus.PTree.t (ClightPlus.block × Ctypes.type)

@[rocq_alias Clight.empty_env]
def empty_env : env := PTree.empty (ClightPlus.block × Ctypes.type)

@[rocq_alias Clight.temp_env]
abbrev temp_env := ClightPlus.PTree.t ClightPlus.val

@[rocq_alias Clight.deref_loc]
inductive deref_loc (ty : Ctypes.type) (m : mem) (vp : val) : val → Prop where
  | deref_loc_value (chunk : memory_chunk) (v : val)
      (MODE : Ctypes.access_mode ty = Ctypes.By_value chunk)
      (LOAD : Mem.loadv chunk m vp = some v) :
      deref_loc ty m vp v
  | deref_loc_reference
      (MODE : Ctypes.access_mode ty = Ctypes.By_reference) :
      deref_loc ty m vp vp
  | deref_loc_copy
      (MODE : Ctypes.access_mode ty = Ctypes.By_copy) :
      deref_loc ty m vp vp

export deref_loc (deref_loc_value deref_loc_reference deref_loc_copy)

@[rocq_alias Clight.assign_loc]
inductive assign_loc (ce : composite_env) (ty : Ctypes.type)
    (m : mem) (vp : val) : val → mem → Prop where
  | assign_loc_value (v : val) (chunk : memory_chunk) (m' : mem)
      (MODE : Ctypes.access_mode ty = Ctypes.By_value chunk)
      (STORE : Mem.storev chunk m vp v = some m') :
      assign_loc ce ty m vp v m'
  | assign_loc_copy (b : block) (ofs : ptrofs) (b' : block)
      (ofs' : ptrofs) (bytes : List memval) (m' : mem) (vp' : val)
      (TOPTR1 : Mem.to_ptr vp m = some (Vptr b ofs))
      (TOPTR2 : Mem.to_ptr vp' m = some (Vptr b' ofs'))
      (SZ : Ctypes.sizeof ce ty > 0)
      (MODE : Ctypes.access_mode ty = Ctypes.By_copy)
      (ALIGNED_SRC : Ctypes.sizeof ce ty > 0 →
        Ctypes.alignof_blockcopy ce ty ∣ Ptrofs.unsigned ofs')
      (ALIGNED_DST : Ctypes.sizeof ce ty > 0 →
        Ctypes.alignof_blockcopy ce ty ∣ Ptrofs.unsigned ofs)
      (DISJOINT : b' ≠ b ∨
        Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs ∨
        Ptrofs.unsigned ofs' + Ctypes.sizeof ce ty ≤ Ptrofs.unsigned ofs ∨
        Ptrofs.unsigned ofs + Ctypes.sizeof ce ty ≤ Ptrofs.unsigned ofs')
      (LOAD : Mem.loadbytes m b' (Ptrofs.unsigned ofs')
        (Ctypes.sizeof ce ty) = some bytes)
      (STORE : Mem.storebytes m b (Ptrofs.unsigned ofs) bytes = some m') :
      assign_loc ce ty m vp vp' m'
  | assing_loc_copy_zero (vp' : val)
      (SZ : Ctypes.sizeof ce ty = 0)
      (MODE : Ctypes.access_mode ty = Ctypes.By_copy) :
      assign_loc ce ty m vp vp' m

export assign_loc
  (assign_loc_value assign_loc_copy assing_loc_copy_zero)

@[rocq_alias Clight.alloc_variables]
inductive alloc_variables (ge : genv) : env → mem →
    List (ClightPlus.ident × Ctypes.type) → env → mem → Prop where
  | alloc_variables_nil (e : env) (m : mem) :
      alloc_variables ge e m [] e m
  | alloc_variables_cons
      (e : env) (m : mem) (id : ClightPlus.ident) (ty : Ctypes.type)
      (vars : List (ClightPlus.ident × Ctypes.type))
      (m1 : mem) (b1 : block) (m2 : mem) (e2 : env)
      (ALLOC : Mem.alloc m 0 (Ctypes.sizeof ge.genv_cenv ty) = (m1, b1))
      (REST : alloc_variables ge (PTree.set id (b1, ty) e) m1 vars e2 m2) :
      alloc_variables ge e m ((id, ty) :: vars) e2 m2

export alloc_variables (alloc_variables_nil alloc_variables_cons)

@[rocq_alias Clight.create_undef_temps]
def create_undef_temps : List (ClightPlus.ident × Ctypes.type) → temp_env
  | [] => PTree.empty ClightPlus.val
  | (id, _) :: temps' => PTree.set id Vundef (create_undef_temps temps')

@[rocq_alias Clight.bind_parameter_temps]
def bind_parameter_temps :
    List (ClightPlus.ident × Ctypes.type) → List ClightPlus.val →
      temp_env → Option temp_env
  | [], [], le => some le
  | (id, _) :: xl, v :: vl, le =>
      bind_parameter_temps xl vl (PTree.set id v le)
  | _, _, _ => none

@[rocq_alias Clight.function_entry2]
inductive function_entry2 (ge : genv) (f : function) (vargs : List val)
    (m : mem) (e : env) (le : temp_env) (m' : mem) : Prop where
  | function_entry2_intro
      (NOREPET_VARS : (var_names f.fn_vars).Nodup)
      (NOREPET_PARAMS : (var_names f.fn_params).Nodup)
      (DISJOINT : (var_names f.fn_params).Disjoint (var_names f.fn_temps))
      (ALLOC : alloc_variables ge empty_env m f.fn_vars e m')
      (BIND : bind_parameter_temps f.fn_params vargs
        (create_undef_temps f.fn_temps) = some le) :
      function_entry2 ge f vargs m e le m'

export function_entry2 (function_entry2_intro)

@[rocq_alias Clight.block_of_binding]
def block_of_binding (ge : genv)
    (id_b_ty : ClightPlus.ident × (ClightPlus.block × Ctypes.type)) :
    (ClightPlus.block × _root_.Int) × _root_.Int :=
  ((id_b_ty.2.1, 0), Ctypes.sizeof ge.genv_cenv id_b_ty.2.2)

@[rocq_alias Clight.blocks_of_env]
def blocks_of_env (ge : genv) (e : env) :
    List ((ClightPlus.block × _root_.Int) × _root_.Int) :=
  (PTree.elements e).map (block_of_binding ge)

@[rocq_alias Clight.set_opttemp]
def set_opttemp (optid : Option ClightPlus.ident) (v : ClightPlus.val)
    (le : temp_env) : temp_env :=
  match optid with
  | none => le
  | some id => PTree.set id v le

@[rocq_alias Clight.select_switch_default]
def select_switch_default : labeled_statements → labeled_statements
  | sl@LSnil => sl
  | sl@(LScons none _ _) => sl
  | LScons (some _) _ sl' => select_switch_default sl'

@[rocq_alias Clight.select_switch_case]
def select_switch_case (n : _root_.Int) : labeled_statements → Option labeled_statements
  | LSnil => none
  | LScons none _ sl' => select_switch_case n sl'
  | sl@(LScons (some c) _ sl') =>
      if c = n then some sl else select_switch_case n sl'

@[rocq_alias Clight.select_switch]
def select_switch (n : _root_.Int) (sl : labeled_statements) : labeled_statements :=
  match select_switch_case n sl with
  | some sl' => sl'
  | none => select_switch_default sl

@[rocq_alias Clight.seq_of_labeled_statement]
def seq_of_labeled_statement : labeled_statements → statement
  | LSnil => Sskip
  | LScons _ s sl' => Ssequence s (seq_of_labeled_statement sl')

/-! ## Evaluation of expressions -/

mutual

  /-- Evaluation of a Clight expression in r-value position. -/
  @[rocq_alias Clight.eval_expr]
  inductive eval_expr (ge : genv) (e : env) (le : temp_env) (m : mem) :
      expr → val → Prop where
    | eval_Econst_int (i : ClightPlus.int) (ty : Ctypes.type) :
        eval_expr ge e le m (Econst_int i ty) (Vint i)
    | eval_Econst_float (f : ClightPlus.float) (ty : Ctypes.type) :
        eval_expr ge e le m (Econst_float f ty) (Vfloat f)
    | eval_Econst_single (f : ClightPlus.float32) (ty : Ctypes.type) :
        eval_expr ge e le m (Econst_single f ty) (Vsingle f)
    | eval_Econst_long (i : ClightPlus.int64) (ty : Ctypes.type) :
        eval_expr ge e le m (Econst_long i ty) (Vlong i)
    | eval_Etempvar (id : ClightPlus.ident) (ty : Ctypes.type) (v : val)
        (GET : PTree.get id le = some v) :
        eval_expr ge e le m (Etempvar id ty) v
    | eval_Eaddrof (a : expr) (ty : Ctypes.type) (v : val)
        (EVAL : eval_lvalue ge e le m a v) :
        eval_expr ge e le m (Eaddrof a ty) v
    | eval_Eunop (op : unary_operation) (a : expr) (ty : Ctypes.type)
        (v1 v : val)
        (EVAL : eval_expr ge e le m a v1)
        (SEM : Cop.sem_unary_operation op v1 (typeof a) m = some v) :
        eval_expr ge e le m (Eunop op a ty) v
    | eval_Ebinop (op : binary_operation) (a1 a2 : expr) (ty : Ctypes.type)
        (v1 v2 v : val)
        (EVAL1 : eval_expr ge e le m a1 v1)
        (EVAL2 : eval_expr ge e le m a2 v2)
        (SEM : Cop.sem_binary_operation ge.genv_cenv op
          v1 (typeof a1) v2 (typeof a2) m = some v) :
        eval_expr ge e le m (Ebinop op a1 a2 ty) v
    | eval_Ecast (a : expr) (ty : Ctypes.type) (v1 v : val)
        (EVAL : eval_expr ge e le m a v1)
        (SEM : Cop.sem_cast v1 (typeof a) ty m = some v) :
        eval_expr ge e le m (Ecast a ty) v
    | eval_Esizeof (ty1 ty : Ctypes.type) :
        eval_expr ge e le m (Esizeof ty1 ty)
          (Vptrofs (Ptrofs.repr (Ctypes.sizeof ge.genv_cenv ty1)))
    | eval_Ealignof (ty1 ty : Ctypes.type) :
        eval_expr ge e le m (Ealignof ty1 ty)
          (Vptrofs (Ptrofs.repr (Ctypes.alignof ge.genv_cenv ty1)))
    | eval_Elvalue (a : expr) (v lv : val)
        (EVAL : eval_lvalue ge e le m a lv)
        (DEREF : deref_loc (typeof a) m lv v) :
        eval_expr ge e le m a v

  /-- Evaluation of a Clight expression in l-value position. -/
  @[rocq_alias Clight.eval_lvalue]
  inductive eval_lvalue (ge : genv) (e : env) (le : temp_env) (m : mem) :
      expr → val → Prop where
    | eval_Evar_local (id : ClightPlus.ident) (l : block) (ty : Ctypes.type)
        (GET : PTree.get id e = some (l, ty)) :
        eval_lvalue ge e le m (Evar id ty) (Vptr l Ptrofs.zero)
    | eval_Evar_global (id : ClightPlus.ident) (l : block) (ty : Ctypes.type)
        (NONE : PTree.get id e = none)
        (FIND : Genv.find_symbol ge.genv_genv id = some l) :
        eval_lvalue ge e le m (Evar id ty) (Vptr l Ptrofs.zero)
    | eval_Ederef (a : expr) (ty : Ctypes.type) (v : val)
        (EVAL : eval_expr ge e le m a v)
        (PTR : is_ptr_val v = true) :
        eval_lvalue ge e le m (Ederef a ty) v
    | eval_Efield_struct (a : expr) (i : ClightPlus.ident) (ty : Ctypes.type)
        (id : ClightPlus.ident) (co : Ctypes.composite) (att : Ctypes.attr)
        (delta : _root_.Int) (v v' : val)
        (EVAL : eval_expr ge e le m a v)
        (PTR : is_ptr_val v = true)
        (TYPE : typeof a = Ctypes.Tstruct id att)
        (COMP : PTree.get id ge.genv_cenv = some co)
        (FIELD : Ctypes.field_offset ge.genv_cenv i co.co_members = Errors.OK delta)
        (VALUE : v' = if Archi.ptr64 then
          Val.addl v (Vptrofs (Ptrofs.repr delta))
          else Val.add v (Vptrofs (Ptrofs.repr delta))) :
        eval_lvalue ge e le m (Efield a i ty) v'
    | eval_Efield_union (a : expr) (i : ClightPlus.ident) (ty : Ctypes.type)
        (id : ClightPlus.ident) (co : Ctypes.composite) (att : Ctypes.attr)
        (v : val)
        (EVAL : eval_expr ge e le m a v)
        (PTR : is_ptr_val v = true)
        (TYPE : typeof a = Ctypes.Tunion id att)
        (COMP : PTree.get id ge.genv_cenv = some co) :
        eval_lvalue ge e le m (Efield a i ty) v

end

export eval_expr
  (eval_Econst_int eval_Econst_float eval_Econst_single eval_Econst_long
    eval_Etempvar eval_Eaddrof eval_Eunop eval_Ebinop eval_Ecast eval_Esizeof
    eval_Ealignof eval_Elvalue)
export eval_lvalue
  (eval_Evar_local eval_Evar_global eval_Ederef eval_Efield_struct
    eval_Efield_union)

@[rocq_alias Clight.eval_expr_lvalue_ind]
theorem eval_expr_lvalue_ind {ge : genv} {e : env} {le : temp_env}
    {m : mem} (P Q : expr → val → Prop)
    (Hconst_int : ∀ i ty,
      P (Econst_int i ty) (Vint i))
    (Hconst_float : ∀ f ty,
      P (Econst_float f ty) (Vfloat f))
    (Hconst_single : ∀ f ty,
      P (Econst_single f ty) (Vsingle f))
    (Hconst_long : ∀ i ty,
      P (Econst_long i ty) (Vlong i))
    (Htempvar : ∀ id ty v,
      PTree.get id le = some v → P (Etempvar id ty) v)
    (Haddrof : ∀ a ty v,
      eval_lvalue ge e le m a v → Q a v → P (Eaddrof a ty) v)
    (Hunop : ∀ op a ty v1 v,
      eval_expr ge e le m a v1 →
      Cop.sem_unary_operation op v1 (typeof a) m = some v →
      P a v1 → P (Eunop op a ty) v)
    (Hbinop : ∀ op a1 a2 ty v1 v2 v,
      eval_expr ge e le m a1 v1 →
      eval_expr ge e le m a2 v2 →
      Cop.sem_binary_operation ge.genv_cenv op
        v1 (typeof a1) v2 (typeof a2) m = some v →
      P a1 v1 → P a2 v2 → P (Ebinop op a1 a2 ty) v)
    (Hcast : ∀ a ty v1 v,
      eval_expr ge e le m a v1 →
      Cop.sem_cast v1 (typeof a) ty m = some v →
      P a v1 → P (Ecast a ty) v)
    (Hsizeof : ∀ ty1 ty,
      P (Esizeof ty1 ty)
        (Vptrofs (Ptrofs.repr (Ctypes.sizeof ge.genv_cenv ty1))))
    (Halignof : ∀ ty1 ty,
      P (Ealignof ty1 ty)
        (Vptrofs (Ptrofs.repr (Ctypes.alignof ge.genv_cenv ty1))))
    (Hlvalue : ∀ a v lv,
      eval_lvalue ge e le m a lv →
      deref_loc (typeof a) m lv v →
      Q a lv → P a v)
    (Hvar_local : ∀ id l ty,
      PTree.get id e = some (l, ty) →
      Q (Evar id ty) (Vptr l Ptrofs.zero))
    (Hvar_global : ∀ id l ty,
      PTree.get id e = none →
      Genv.find_symbol ge.genv_genv id = some l →
      Q (Evar id ty) (Vptr l Ptrofs.zero))
    (Hderef : ∀ a ty v,
      eval_expr ge e le m a v → is_ptr_val v = true →
      P a v → Q (Ederef a ty) v)
    (Hfield_struct : ∀ a i ty id co att delta v v',
      eval_expr ge e le m a v →
      is_ptr_val v = true →
      typeof a = Ctypes.Tstruct id att →
      PTree.get id ge.genv_cenv = some co →
      Ctypes.field_offset ge.genv_cenv i co.co_members = Errors.OK delta →
      v' = (if Archi.ptr64 then
        Val.addl v (Vptrofs (Ptrofs.repr delta))
      else Val.add v (Vptrofs (Ptrofs.repr delta))) →
      P a v → Q (Efield a i ty) v')
    (Hfield_union : ∀ a i ty id co att v,
      eval_expr ge e le m a v →
      is_ptr_val v = true →
      typeof a = Ctypes.Tunion id att →
      PTree.get id ge.genv_cenv = some co →
      P a v → Q (Efield a i ty) v) :
    (∀ a v, eval_expr ge e le m a v → P a v) ∧
      (∀ a v, eval_lvalue ge e le m a v → Q a v) := by
  constructor
  · intro a v EVAL
    exact eval_expr.rec
      (motive_1 := fun a v _ => P a v)
      (motive_2 := fun a v _ => Q a v)
      Hconst_int Hconst_float Hconst_single Hconst_long Htempvar
      Haddrof Hunop Hbinop Hcast Hsizeof Halignof Hlvalue
      Hvar_local Hvar_global Hderef Hfield_struct Hfield_union EVAL
  · intro a v EVAL
    exact eval_lvalue.rec
      (motive_1 := fun a v _ => P a v)
      (motive_2 := fun a v _ => Q a v)
      Hconst_int Hconst_float Hconst_single Hconst_long Htempvar
      Haddrof Hunop Hbinop Hcast Hsizeof Halignof Hlvalue
      Hvar_local Hvar_global Hderef Hfield_struct Hfield_union EVAL

@[rocq_alias Clight.eval_exprlist]
inductive eval_exprlist (ge : genv) (e : env) (le : temp_env) (m : mem) :
    List expr → Ctypes.typelist → List val → Prop where
  | eval_Enil : eval_exprlist ge e le m [] Ctypes.Tnil []
  | eval_Econs (a : expr) (bl : List expr) (ty : Ctypes.type)
      (tyl : Ctypes.typelist) (v1 v2 : val) (vl : List val)
      (EVAL : eval_expr ge e le m a v1)
      (CAST : Cop.sem_cast v1 (typeof a) ty m = some v2)
      (TAIL : eval_exprlist ge e le m bl tyl vl) :
      eval_exprlist ge e le m (a :: bl) (Ctypes.Tcons ty tyl) (v2 :: vl)

export eval_exprlist (eval_Enil eval_Econs)

@[rocq_alias Clight.cont]
inductive cont : Type where
  | Kstop
  | Kseq (s : statement) (k : cont)
  | Kloop1 (s1 s2 : statement) (k : cont)
  | Kloop2 (s1 s2 : statement) (k : cont)
  | Kswitch (k : cont)
  | Kcall (optid : Option ClightPlus.ident) (f : function)
      (e : env) (le : temp_env) (k : cont)

export cont (Kstop Kseq Kloop1 Kloop2 Kswitch Kcall)

@[rocq_alias Clight.call_cont]
def call_cont : cont → cont
  | Kseq _ k | Kloop1 _ _ k | Kloop2 _ _ k | Kswitch k => call_cont k
  | k => k

@[rocq_alias Clight.is_call_cont]
def is_call_cont : cont → Prop
  | Kstop | Kcall .. => True
  | _ => False

@[rocq_alias Clight.state]
inductive state : Type where
  | State (f : function) (s : statement) (k : cont)
      (e : env) (le : temp_env) (m : mem)
  | Callstate (fd : fundef) (args : List val) (k : cont) (m : mem)
  | Returnstate (res : val) (k : cont) (m : mem)

export state (State Callstate Returnstate)

mutual
  @[rocq_alias Clight.find_label]
  def find_label (lbl : label) (s : statement) (k : cont) : Option (statement × cont) :=
    match s with
    | Ssequence s1 s2 =>
        match find_label lbl s1 (Kseq s2 k) with
        | some sk => some sk
        | none => find_label lbl s2 k
    | Sifthenelse _ s1 s2 =>
        match find_label lbl s1 k with
        | some sk => some sk
        | none => find_label lbl s2 k
    | Sloop s1 s2 =>
        match find_label lbl s1 (Kloop1 s1 s2 k) with
        | some sk => some sk
        | none => find_label lbl s2 (Kloop2 s1 s2 k)
    | Sswitch _ sl => find_label_ls lbl sl (Kswitch k)
    | Slabel lbl' s' =>
        if lbl = lbl' then some (s', k) else find_label lbl s' k
    | _ => none

  @[rocq_alias Clight.find_label_ls]
  def find_label_ls (lbl : label) (sl : labeled_statements) (k : cont) :
      Option (statement × cont) :=
    match sl with
    | LSnil => none
    | LScons _ s sl' =>
        match find_label lbl s (Kseq (seq_of_labeled_statement sl') k) with
        | some sk => some sk
        | none => find_label_ls lbl sl' k
end

/-! ## Transition semantics for statements and functions -/

@[rocq_alias Clight.step]
inductive step (ge : genv)
    (function_entry : function → List val → mem → env → temp_env → mem → Prop) :
    state → trace → state → Prop where
  | step_assign
      (f : function) (a1 a2 : expr) (k : cont) (e : env) (le : temp_env)
      (m : mem) (lv v2 v : val) (m' : mem)
      (EVAL_LVALUE : eval_lvalue ge e le m a1 lv)
      (EVAL_EXPR : eval_expr ge e le m a2 v2)
      (CAST : Cop.sem_cast v2 (typeof a2) (typeof a1) m = some v)
      (ASSIGN : assign_loc ge.genv_cenv (typeof a1) m lv v m') :
      step ge function_entry (State f (Sassign a1 a2) k e le m) E0
        (State f Sskip k e le m')
  | step_set
      (f : function) (id : ident) (a : expr) (k : cont) (e : env)
      (le : temp_env) (m : mem) (v : val)
      (EVAL : eval_expr ge e le m a v) :
      step ge function_entry (State f (Sset id a) k e le m) E0
        (State f Sskip k e (PTree.set id v le) m)
  | step_call
      (f : function) (optid : Option ident) (a : expr) (al : List expr)
      (k : cont) (e : env) (le : temp_env) (m : mem)
      (tyargs : Ctypes.typelist) (tyres : Ctypes.type)
      (cconv : calling_convention) (vf : val) (vargs : List val) (fd : fundef)
      (CLASSIFY : Cop.classify_fun (typeof a) = Cop.fun_case_f tyargs tyres cconv)
      (EVAL : eval_expr ge e le m a vf)
      (EVAL_ARGS : eval_exprlist ge e le m al tyargs vargs)
      (FIND : Genv.find_funct ge.genv_genv vf = some fd)
      (TYPE : type_of_fundef fd = Ctypes.Tfunction tyargs tyres cconv) :
      step ge function_entry (State f (Scall optid a al) k e le m) E0
        (Callstate fd vargs (Kcall optid f e le k) m)
  | step_builtin
      (f : function) (optid : Option ident) (ef : external_function)
      (tyargs : Ctypes.typelist) (al : List expr) (k : cont) (e : env)
      (le : temp_env) (m : mem) (vargs : List val) (t : trace)
      (vres : val) (m' : mem)
      (EVAL_ARGS : eval_exprlist ge e le m al tyargs vargs)
      (EXTCALL : external_call ef (Genv.to_senv ge.genv_genv) vargs m t vres m') :
      step ge function_entry (State f (Sbuiltin optid ef tyargs al) k e le m) t
        (State f Sskip k e (set_opttemp optid vres le) m')
  | step_seq
      (f : function) (s1 s2 : statement) (k : cont) (e : env)
      (le : temp_env) (m : mem) :
      step ge function_entry (State f (Ssequence s1 s2) k e le m) E0
        (State f s1 (Kseq s2 k) e le m)
  | step_skip_seq
      (f : function) (s : statement) (k : cont) (e : env)
      (le : temp_env) (m : mem) :
      step ge function_entry (State f Sskip (Kseq s k) e le m) E0
        (State f s k e le m)
  | step_continue_seq
      (f : function) (s : statement) (k : cont) (e : env)
      (le : temp_env) (m : mem) :
      step ge function_entry (State f Scontinue (Kseq s k) e le m) E0
        (State f Scontinue k e le m)
  | step_break_seq
      (f : function) (s : statement) (k : cont) (e : env)
      (le : temp_env) (m : mem) :
      step ge function_entry (State f Sbreak (Kseq s k) e le m) E0
        (State f Sbreak k e le m)
  | step_ifthenelse
      (f : function) (a : expr) (s1 s2 : statement) (k : cont)
      (e : env) (le : temp_env) (m : mem) (v1 : val) (b : Bool)
      (EVAL : eval_expr ge e le m a v1)
      (BOOL : Cop.bool_val v1 (typeof a) m = some b) :
      step ge function_entry (State f (Sifthenelse a s1 s2) k e le m) E0
        (State f (if b then s1 else s2) k e le m)
  | step_loop
      (f : function) (s1 s2 : statement) (k : cont) (e : env)
      (le : temp_env) (m : mem) :
      step ge function_entry (State f (Sloop s1 s2) k e le m) E0
        (State f s1 (Kloop1 s1 s2 k) e le m)
  | step_skip_or_continue_loop1
      (f : function) (s1 s2 : statement) (k : cont) (e : env)
      (le : temp_env) (m : mem) (x : statement)
      (SKIP_OR_CONTINUE : x = Sskip ∨ x = Scontinue) :
      step ge function_entry (State f x (Kloop1 s1 s2 k) e le m) E0
        (State f s2 (Kloop2 s1 s2 k) e le m)
  | step_break_loop1
      (f : function) (s1 s2 : statement) (k : cont) (e : env)
      (le : temp_env) (m : mem) :
      step ge function_entry (State f Sbreak (Kloop1 s1 s2 k) e le m) E0
        (State f Sskip k e le m)
  | step_skip_loop2
      (f : function) (s1 s2 : statement) (k : cont) (e : env)
      (le : temp_env) (m : mem) :
      step ge function_entry (State f Sskip (Kloop2 s1 s2 k) e le m) E0
        (State f (Sloop s1 s2) k e le m)
  | step_break_loop2
      (f : function) (s1 s2 : statement) (k : cont) (e : env)
      (le : temp_env) (m : mem) :
      step ge function_entry (State f Sbreak (Kloop2 s1 s2 k) e le m) E0
        (State f Sskip k e le m)
  | step_return_0
      (f : function) (k : cont) (e : env) (le : temp_env)
      (m m' : mem)
      (FREE : Mem.free_list m (blocks_of_env ge e) = some m') :
      step ge function_entry (State f (Sreturn none) k e le m) E0
        (Returnstate Vundef (call_cont k) m')
  | step_return_1
      (f : function) (a : expr) (k : cont) (e : env) (le : temp_env)
      (m : mem) (v v' : val) (m' : mem)
      (EVAL : eval_expr ge e le m a v)
      (CAST : Cop.sem_cast v (typeof a) f.fn_return m = some v')
      (FREE : Mem.free_list m (blocks_of_env ge e) = some m') :
      step ge function_entry (State f (Sreturn (some a)) k e le m) E0
        (Returnstate v' (call_cont k) m')
  | step_skip_call
      (f : function) (k : cont) (e : env) (le : temp_env)
      (m m' : mem) (CALL_CONT : is_call_cont k)
      (FREE : Mem.free_list m (blocks_of_env ge e) = some m') :
      step ge function_entry (State f Sskip k e le m) E0
        (Returnstate Vundef k m')
  | step_switch
      (f : function) (a : expr) (sl : labeled_statements) (k : cont)
      (e : env) (le : temp_env) (m : mem) (v : val) (n : _root_.Int)
      (EVAL : eval_expr ge e le m a v)
      (SWITCH : Cop.sem_switch_arg v (typeof a) = some n) :
      step ge function_entry (State f (Sswitch a sl) k e le m) E0
        (State f (seq_of_labeled_statement (select_switch n sl))
          (Kswitch k) e le m)
  | step_skip_break_switch
      (f : function) (x : statement) (k : cont) (e : env)
      (le : temp_env) (m : mem) (SKIP_OR_BREAK : x = Sskip ∨ x = Sbreak) :
      step ge function_entry (State f x (Kswitch k) e le m) E0
        (State f Sskip k e le m)
  | step_continue_switch
      (f : function) (k : cont) (e : env) (le : temp_env) (m : mem) :
      step ge function_entry (State f Scontinue (Kswitch k) e le m) E0
        (State f Scontinue k e le m)
  | step_label
      (f : function) (lbl : label) (s : statement) (k : cont)
      (e : env) (le : temp_env) (m : mem) :
      step ge function_entry (State f (Slabel lbl s) k e le m) E0
        (State f s k e le m)
  | step_goto
      (f : function) (lbl : label) (k : cont) (e : env)
      (le : temp_env) (m : mem) (s' : statement) (k' : cont)
      (FIND : find_label lbl f.fn_body (call_cont k) = some (s', k')) :
      step ge function_entry (State f (Sgoto lbl) k e le m) E0
        (State f s' k' e le m)
  | step_internal_function
      (f : function) (vargs : List val) (k : cont) (m : mem)
      (e : env) (le : temp_env) (m1 : mem)
      (ENTRY : function_entry f vargs m e le m1) :
      step ge function_entry (Callstate (Ctypes.fundef.Internal f) vargs k m) E0
        (State f f.fn_body k e le m1)
  | step_external_function
      (ef : external_function) (targs : Ctypes.typelist)
      (tres : Ctypes.type) (cconv : calling_convention) (vargs : List val)
      (k : cont) (m : mem) (vres : val) (t : trace) (m' : mem)
      (EXTCALL : external_call ef (Genv.to_senv ge.genv_genv) vargs m t vres m') :
      step ge function_entry
        (Callstate (Ctypes.fundef.External ef targs tres cconv) vargs k m) t
        (Returnstate vres k m')
  | step_returnstate
      (v : val) (optid : Option ident) (f : function) (e : env)
      (le : temp_env) (k : cont) (m : mem) :
      step ge function_entry (Returnstate v (Kcall optid f e le k) m) E0
        (State f Sskip k e (set_opttemp optid v le) m)

export step
  (step_assign step_set step_call step_builtin step_seq step_skip_seq
    step_continue_seq step_break_seq step_ifthenelse step_loop
    step_skip_or_continue_loop1 step_break_loop1 step_skip_loop2 step_break_loop2
    step_return_0 step_return_1 step_skip_call step_switch step_skip_break_switch
    step_continue_switch step_label step_goto step_internal_function
    step_external_function step_returnstate)

/-! ## Whole-program semantics -/

@[rocq_alias Clight.initial_state]
inductive initial_state (p : program) : state → Prop where
  | initial_state_intro (b : block) (f : fundef) (m0 : mem)
      (INIT : Genv.init_mem (Ctypes.program_of_program p) = some m0)
      (SYMBOL : Genv.find_symbol
        (Genv.globalenv (Ctypes.program_of_program p)) p.prog_main = some b)
      (FUNCT : Genv.find_funct_ptr
        (Genv.globalenv (Ctypes.program_of_program p)) b = some f)
      (TYPE : type_of_fundef f =
        Ctypes.Tfunction Ctypes.Tnil Ctypes.type_int32s cc_default) :
      initial_state p (Callstate f [] Kstop m0)

export initial_state (initial_state_intro)

@[rocq_alias Clight.glob_capture]
inductive glob_capture (p : program) : state → state → Prop where
  | glob_capture_intro (f : fundef) (m : mem) (pbs : List block) (m' : mem)
      (NONSTATIC : Genv.non_static_glob
        (Genv.globalenv (Ctypes.program_of_program p))
        (Genv.globalenv (Ctypes.program_of_program p)).genv_public = pbs)
      (CAPTURE : Genv.capture_init_mem m pbs m') :
      glob_capture p (Callstate f [] Kstop m) (Callstate f [] Kstop m')

export glob_capture (glob_capture_intro)

@[rocq_alias Clight.final_state]
inductive final_state : state → ClightPlus.int → Prop where
  | final_state_intro (r : ClightPlus.int) (m : mem) :
      final_state (Returnstate (Vint r) Kstop m) r

export final_state (final_state_intro)

@[rocq_alias Clight.state_mem]
def state_mem : state → mem
  | State _ _ _ _ _ m => m
  | Callstate _ _ _ m => m
  | Returnstate _ _ m => m

@[rocq_alias Clight.concrete_snapshot]
def concrete_snapshot (ge : Senv.t) (st : state) (id : ident) : Option _root_.Int :=
  if ge.public_symbol id then
    match ge.find_symbol id with
    | some b => PTree.get b (state_mem st).mem_concrete
    | none => none
  else
    none

@[rocq_alias Clight.step2]
def step2 (ge : genv) : state → trace → state → Prop :=
  step ge (function_entry2 ge)

@[rocq_alias Clight.is_external]
def is_external (ge : genv) : state → Prop
  | State _ (Sbuiltin _ ef _ _) _ _ _ _ => is_external_ef ef
  | Callstate (Ctypes.fundef.External ef _ _ _) _ _ _ => is_external_ef ef
  | _ => False

@[rocq_alias Clight.semantics2]
def semantics2 (p : program) : Smallstep.semantics :=
  let ge := globalenv p
  {
    state := state
    genvtype := genv
    step := step2
    initial_state := initial_state p
    initial_capture := glob_capture p
    initial_pimap := concrete_snapshot
      (Genv.to_senv (Genv.globalenv (Ctypes.program_of_program p)))
    final_state := final_state
    is_external := is_external
    globalenv := ge
    symbolenv := Genv.to_senv ge.genv_genv
  }

end ClightPlus.Clight
