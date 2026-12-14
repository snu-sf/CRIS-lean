/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Archi
public import ClightPlus.CompCert.Errors
public import ClightPlus.CompCert.Floats
public import ClightPlus.CompCert.Integers
public import ClightPlus.CompCert.Maps
public import Iris.Std.Positives
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # CompCert common AST data

Dependency slice of `CompCert-intptr/common/AST.v` needed by ClightPlus.
-/

namespace ClightPlus

@[rocq_alias ident]
abbrev ident := Pos

@[reducible, rocq_alias ident_eq]
def ident_eq : DecidableEq ident := inferInstance

@[rocq_alias typ]
inductive typ : Type where
  | Tint
  | Tfloat
  | Tlong
  | Tsingle
  | Tany32
  | Tany64
  deriving DecidableEq, Repr

export typ (Tint Tfloat Tlong Tsingle Tany32 Tany64)

@[rocq_alias typ_eq]
opaque typ_eq : DecidableEq typ := inferInstance

@[rocq_alias list_typ_eq]
def list_typ_eq : DecidableEq (List typ) := by
  letI : DecidableEq typ := typ_eq
  infer_instance

@[rocq_alias Tptr]
def Tptr : typ := if Archi.ptr64 then Tlong else Tint

@[rocq_alias typesize]
def typesize : typ → _root_.Int
  | Tint => 4
  | Tfloat => 8
  | Tlong => 8
  | Tsingle => 4
  | Tany32 => 4
  | Tany64 => 8

@[rocq_alias typesize_pos]
theorem typesize_pos (ty : typ) : typesize ty > 0 := by
  cases ty <;> decide

@[rocq_alias typesize_Tptr]
theorem typesize_Tptr : typesize Tptr = if Archi.ptr64 then 8 else 4 := by
  simp [Tptr, Archi.ptr64, typesize]

@[rocq_alias subtype]
def subtype : typ → typ → Bool
  | Tint, Tint => true
  | Tlong, Tlong => true
  | Tfloat, Tfloat => true
  | Tsingle, Tsingle => true
  | Tint, Tany32 => true
  | Tsingle, Tany32 => true
  | Tany32, Tany32 => true
  | _, Tany64 => true
  | _, _ => false

@[rocq_alias subtype_list]
def subtype_list : List typ → List typ → Bool
  | [], [] => true
  | ty1 :: tys1, ty2 :: tys2 => subtype ty1 ty2 && subtype_list tys1 tys2
  | _, _ => false

@[rocq_alias rettype]
inductive rettype : Type where
  | Tret (t : typ)
  | Tint8signed
  | Tint8unsigned
  | Tint16signed
  | Tint16unsigned
  | Tvoid
  deriving DecidableEq, Repr

export rettype (Tret Tint8signed Tint8unsigned Tint16signed Tint16unsigned Tvoid)

instance instCoeTypRettype : Coe typ rettype where
  coe := Tret

@[rocq_alias rettype_eq]
opaque rettype_eq : DecidableEq rettype := inferInstance

@[rocq_alias proj_rettype]
def proj_rettype : rettype → typ
  | Tret t => t
  | Tint8signed | Tint8unsigned | Tint16signed | Tint16unsigned | Tvoid => Tint

@[rocq_alias calling_convention]
structure calling_convention : Type where
  cc_vararg : Option _root_.Int
  cc_unproto : Bool
  cc_structret : Bool
  deriving DecidableEq, Repr

@[rocq_alias cc_default]
def cc_default : calling_convention where
  cc_vararg := none
  cc_unproto := false
  cc_structret := false

@[rocq_alias calling_convention_eq]
opaque calling_convention_eq : DecidableEq calling_convention := inferInstance

@[rocq_alias signature]
structure signature : Type where
  sig_args : List typ
  sig_res : rettype
  sig_cc : calling_convention
  deriving DecidableEq, Repr

@[rocq_alias proj_sig_res]
def proj_sig_res (s : signature) : typ := proj_rettype s.sig_res

@[rocq_alias signature_eq]
opaque signature_eq : DecidableEq signature := inferInstance

@[rocq_alias signature_main]
def signature_main : signature where
  sig_args := []
  sig_res := Tint
  sig_cc := cc_default

@[rocq_alias memory_chunk]
inductive memory_chunk : Type where
  | Mint8signed
  | Mint8unsigned
  | Mint16signed
  | Mint16unsigned
  | Mint32
  | Mint64
  | Mfloat32
  | Mfloat64
  | Many32
  | Many64
  deriving DecidableEq, Repr

export memory_chunk
  (Mint8signed Mint8unsigned Mint16signed Mint16unsigned Mint32 Mint64 Mfloat32 Mfloat64
    Many32 Many64)

@[rocq_alias chunk_eq]
opaque chunk_eq : DecidableEq memory_chunk := inferInstance

@[rocq_alias Mptr]
def Mptr : memory_chunk := if Archi.ptr64 then Mint64 else Mint32

@[rocq_alias type_of_chunk]
def type_of_chunk : memory_chunk → typ
  | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned | Mint32 => Tint
  | Mint64 => Tlong
  | Mfloat32 => Tsingle
  | Mfloat64 => Tfloat
  | Many32 => Tany32
  | Many64 => Tany64

@[rocq_alias type_of_Mptr]
theorem type_of_Mptr : type_of_chunk Mptr = Tptr := by
  simp [Mptr, Tptr, Archi.ptr64, type_of_chunk]

@[rocq_alias rettype_of_chunk]
def rettype_of_chunk : memory_chunk → rettype
  | Mint8signed => Tint8signed
  | Mint8unsigned => Tint8unsigned
  | Mint16signed => Tint16signed
  | Mint16unsigned => Tint16unsigned
  | Mint32 => Tint
  | Mint64 => Tlong
  | Mfloat32 => Tsingle
  | Mfloat64 => Tfloat
  | Many32 => Tany32
  | Many64 => Tany64

@[rocq_alias proj_rettype_of_chunk]
theorem proj_rettype_of_chunk (chunk : memory_chunk) :
    proj_rettype (rettype_of_chunk chunk) = type_of_chunk chunk := by
  cases chunk <;> rfl

@[rocq_alias chunk_of_type]
def chunk_of_type : typ → memory_chunk
  | Tint => Mint32
  | Tfloat => Mfloat64
  | Tlong => Mint64
  | Tsingle => Mfloat32
  | Tany32 => Many32
  | Tany64 => Many64

@[rocq_alias chunk_of_Tptr]
theorem chunk_of_Tptr : chunk_of_type Tptr = Mptr := by
  simp [Mptr, Tptr, Archi.ptr64, chunk_of_type]

@[rocq_alias init_data]
inductive init_data : Type where
  | Init_int8 (i : int)
  | Init_int16 (i : int)
  | Init_int32 (i : int)
  | Init_int64 (i : int64)
  | Init_float32 (f : float32)
  | Init_float64 (f : float)
  | Init_space (n : _root_.Int)
  | Init_addrof (symb : ident) (ofs : ptrofs)

export init_data
  (Init_int8 Init_int16 Init_int32 Init_int64 Init_float32 Init_float64 Init_space Init_addrof)

@[rocq_alias init_data_size]
def init_data_size : init_data → _root_.Int
  | Init_int8 _ => 1
  | Init_int16 _ => 2
  | Init_int32 _ => 4
  | Init_int64 _ => 8
  | Init_float32 _ => 4
  | Init_float64 _ => 8
  | Init_space n => max n 0
  | Init_addrof _ _ => if Archi.ptr64 then 8 else 4

@[rocq_alias init_data_list_size]
def init_data_list_size : List init_data → _root_.Int
  | [] => 0
  | i :: il => init_data_size i + init_data_list_size il

@[rocq_alias init_data_size_pos]
theorem init_data_size_pos (i : init_data) : init_data_size i ≥ 0 := by
  cases i <;> simp [init_data_size, Archi.ptr64]

@[rocq_alias init_data_list_size_pos]
theorem init_data_list_size_pos (il : List init_data) : init_data_list_size il ≥ 0 := by
  induction il with
  | nil => simp [init_data_list_size]
  | cons i il ih =>
      simp only [init_data_list_size]
      have hi := init_data_size_pos i
      omega

@[rocq_alias globvar]
structure globvar (V : Type) : Type where
  gvar_info : V
  gvar_init : List init_data
  gvar_readonly : Bool
  gvar_volatile : Bool

@[rocq_alias mkglobvar]
abbrev mkglobvar {V : Type} (info : V) (init : List init_data)
    (readonly volatile : Bool) : globvar V :=
  globvar.mk info init readonly volatile

@[rocq_alias globdef]
inductive globdef (F V : Type) : Type where
  | Gfun (f : F)
  | Gvar (v : globvar V)

export globdef (Gfun Gvar)

@[rocq_alias program]
structure program (F V : Type) : Type where
  prog_defs : List (ident × globdef F V)
  prog_public : List ident
  prog_main : ident

@[rocq_alias mkprogram]
abbrev mkprogram {F V : Type} (defs : List (ident × globdef F V))
    («public» : List ident) (main : ident) : program F V :=
  program.mk defs «public» main

@[rocq_alias prog_defs_names]
def prog_defs_names {F V : Type} (p : program F V) : List ident :=
  p.prog_defs.map Prod.fst

@[rocq_alias prog_defmap]
def prog_defmap {F V : Type} (p : program F V) : PTree.t (globdef F V) :=
  PTree_Properties.of_list p.prog_defs

@[rocq_alias in_prog_defmap]
theorem in_prog_defmap {F V : Type} (p : program F V)
    (id : ident) (g : globdef F V)
    (GET : PTree.get id (prog_defmap p) = some g) :
    (id, g) ∈ p.prog_defs := by
  exact PTree_Properties.in_of_list p.prog_defs id g GET

@[rocq_alias prog_defmap_dom]
theorem prog_defmap_dom {F V : Type} (p : program F V) (id : ident)
    (MEMBER : id ∈ prog_defs_names p) :
    ∃ g, PTree.get id (prog_defmap p) = some g := by
  exact PTree_Properties.of_list_dom p.prog_defs id MEMBER

@[rocq_alias prog_defmap_unique]
theorem prog_defmap_unique {F V : Type} (p : program F V)
    (defs1 : List (ident × globdef F V)) (id : ident)
    (g : globdef F V) (defs2 : List (ident × globdef F V))
    (DEFS : p.prog_defs = defs1 ++ (id, g) :: defs2)
    (NOT_IN : id ∉ defs2.map Prod.fst) :
    PTree.get id (prog_defmap p) = some g := by
  unfold prog_defmap
  rw [DEFS]
  exact PTree_Properties.of_list_unique id g defs1 defs2 NOT_IN

@[rocq_alias prog_defmap_norepet]
theorem prog_defmap_norepet {F V : Type} (p : program F V)
    (id : ident) (g : globdef F V)
    (NODUP : (prog_defs_names p).Nodup)
    (MEMBER : (id, g) ∈ p.prog_defs) :
    PTree.get id (prog_defmap p) = some g := by
  exact PTree_Properties.of_list_norepet p.prog_defs id g NODUP MEMBER

@[rocq_alias transform_program_globdef]
def transform_program_globdef {A B V : Type} (transf : A → B) :
    ident × globdef A V → ident × globdef B V
  | (id, Gfun f) => (id, Gfun (transf f))
  | (id, Gvar v) => (id, Gvar v)

@[rocq_alias transform_program]
def transform_program {A B V : Type} (transf : A → B)
    (p : program A V) : program B V :=
  ⟨p.prog_defs.map (transform_program_globdef transf),
    p.prog_public, p.prog_main⟩

@[rocq_alias transf_globvar]
def transf_globvar {V W : Type} (transf_var : ident → V → Errors.res W)
    (i : ident) (g : globvar V) : Errors.res (globvar W) :=
  match transf_var i g.gvar_info with
  | Errors.Error msg => Errors.Error msg
  | Errors.OK info' =>
      Errors.OK ⟨info', g.gvar_init, g.gvar_readonly, g.gvar_volatile⟩

@[rocq_alias transf_globdefs]
def transf_globdefs {A B V W : Type}
    (transf_fun : ident → A → Errors.res B)
    (transf_var : ident → V → Errors.res W) :
    List (ident × globdef A V) → Errors.res (List (ident × globdef B W))
  | [] => Errors.OK []
  | (id, Gfun f) :: l =>
      match transf_fun id f with
      | Errors.Error msg =>
          Errors.Error
            (Errors.MSG "In function " :: Errors.CTX id ::
              Errors.MSG ": " :: msg)
      | Errors.OK tf =>
          match transf_globdefs transf_fun transf_var l with
          | Errors.Error msg => Errors.Error msg
          | Errors.OK tl => Errors.OK ((id, Gfun tf) :: tl)
  | (id, Gvar v) :: l =>
      match transf_globvar transf_var id v with
      | Errors.Error msg =>
          Errors.Error
            (Errors.MSG "In variable " :: Errors.CTX id ::
              Errors.MSG ": " :: msg)
      | Errors.OK tv =>
          match transf_globdefs transf_fun transf_var l with
          | Errors.Error msg => Errors.Error msg
          | Errors.OK tl => Errors.OK ((id, Gvar tv) :: tl)

@[rocq_alias transform_partial_program2]
def transform_partial_program2 {A B V W : Type}
    (transf_fun : ident → A → Errors.res B)
    (transf_var : ident → V → Errors.res W)
    (p : program A V) : Errors.res (program B W) :=
  match transf_globdefs transf_fun transf_var p.prog_defs with
  | Errors.Error msg => Errors.Error msg
  | Errors.OK gl => Errors.OK ⟨gl, p.prog_public, p.prog_main⟩

@[rocq_alias transform_partial_program]
def transform_partial_program {A B V : Type}
    (transf_fun : A → Errors.res B) (p : program A V) :
    Errors.res (program B V) :=
  transform_partial_program2 (fun _ f => transf_fun f)
    (fun _ v => Errors.OK v) p

@[rocq_alias transform_program_partial_program]
theorem transform_program_partial_program
    (A B V : Type) (transf_fun : A → B) (p : program A V) :
    transform_partial_program (fun f => Errors.OK (transf_fun f)) p =
      Errors.OK (transform_program transf_fun p) := by
  have defs : ∀ l : List (ident × globdef A V),
      transf_globdefs (fun _ f => Errors.OK (transf_fun f))
          (fun _ v => Errors.OK v) l =
        Errors.OK (l.map (transform_program_globdef transf_fun)) := by
    intro l
    induction l with
    | nil => rfl
    | cons hd l ih =>
        rcases hd with ⟨id, gd⟩
        cases gd with
        | Gfun f =>
            simp only [transf_globdefs, ih, List.map_cons,
              transform_program_globdef]
        | Gvar v =>
            rcases v with ⟨info, init, ro, vo⟩
            simp only [transf_globdefs, transf_globvar, ih,
              List.map_cons, transform_program_globdef]
  unfold transform_partial_program transform_partial_program2
  rw [defs]
  rfl

/-! ## External functions -/

@[rocq_alias external_function]
inductive external_function : Type where
  | EF_external (name : String) (sg : signature)
  | EF_builtin (name : String) (sg : signature)
  | EF_runtime (name : String) (sg : signature)
  | EF_vload (chunk : memory_chunk)
  | EF_vstore (chunk : memory_chunk)
  | EF_malloc
  | EF_free
  | EF_memcpy (sz : _root_.Int) (al : _root_.Int)
  | EF_annot (kind : Pos) (text : String) (targs : List typ)
  | EF_annot_val (kind : Pos) (text : String) (targ : typ)
  | EF_inline_asm (text : String) (sg : signature) (clobbers : List String)
  | EF_debug (kind : Pos) (text : ident) (targs : List typ)
  | EF_capture
  deriving DecidableEq, Repr

export external_function
  (EF_external EF_builtin EF_runtime EF_vload EF_vstore EF_malloc EF_free EF_memcpy EF_annot
    EF_annot_val EF_inline_asm EF_debug EF_capture)

@[rocq_alias ef_sig]
def ef_sig : external_function → signature
  | EF_external _ sg | EF_builtin _ sg | EF_runtime _ sg | EF_inline_asm _ sg _ => sg
  | EF_vload chunk => ⟨[Tptr], rettype_of_chunk chunk, cc_default⟩
  | EF_vstore chunk => ⟨[Tptr, type_of_chunk chunk], Tvoid, cc_default⟩
  | EF_malloc => ⟨[Tptr], Tptr, cc_default⟩
  | EF_free => ⟨[Tptr], Tvoid, cc_default⟩
  | EF_memcpy _ _ => ⟨[Tptr, Tptr], Tvoid, cc_default⟩
  | EF_annot _ _ targs => ⟨targs, Tvoid, cc_default⟩
  | EF_annot_val _ _ targ => ⟨[targ], targ, cc_default⟩
  | EF_debug _ _ targs => ⟨targs, Tvoid, cc_default⟩
  | EF_capture => ⟨[Tptr], if Archi.ptr64 then Tlong else Tint, cc_default⟩

@[rocq_alias ef_inline]
def ef_inline : external_function → Bool
  | EF_external .. | EF_runtime .. | EF_malloc | EF_free | EF_capture => false
  | EF_builtin .. | EF_vload .. | EF_vstore .. | EF_memcpy .. | EF_annot ..
  | EF_annot_val .. | EF_inline_asm .. | EF_debug .. => true

@[rocq_alias ef_reloads]
def ef_reloads : external_function → Bool
  | EF_annot .. | EF_debug .. => false
  | _ => true

@[rocq_alias external_function_eq]
opaque external_function_eq : DecidableEq external_function := inferInstance

@[rocq_alias fundef]
inductive fundef (F : Type) : Type where
  | Internal (f : F)
  | External (ef : external_function)

export fundef (Internal External)

@[rocq_alias transf_fundef]
def transf_fundef {A B : Type} (transf : A → B) : fundef A → fundef B
  | Internal f => Internal (transf f)
  | External ef => External ef

@[rocq_alias transf_partial_fundef]
def transf_partial_fundef {A B : Type} (transf_partial : A → Errors.res B) :
    fundef A → Errors.res (fundef B)
  | Internal f =>
      match transf_partial f with
      | Errors.OK f' => Errors.OK (Internal f')
      | Errors.Error msg => Errors.Error msg
  | External ef => Errors.OK (External ef)

/-! ## Register pairs -/

@[rocq_alias rpair]
inductive rpair (A : Type) : Type where
  | One (r : A)
  | Twolong (rhi rlo : A)

export rpair (One Twolong)

@[rocq_alias typ_rpair]
def typ_rpair {A : Type} (typ_of : A → typ) : rpair A → typ
  | One r => typ_of r
  | Twolong _ _ => Tlong

@[rocq_alias map_rpair]
def map_rpair {A B : Type} (f : A → B) : rpair A → rpair B
  | One r => One (f r)
  | Twolong rhi rlo => Twolong (f rhi) (f rlo)

@[rocq_alias regs_of_rpair]
def regs_of_rpair {A : Type} : rpair A → List A
  | One r => [r]
  | Twolong rhi rlo => [rhi, rlo]

@[rocq_alias regs_of_rpairs]
def regs_of_rpairs {A : Type} : List (rpair A) → List A
  | [] => []
  | p :: l => regs_of_rpair p ++ regs_of_rpairs l

@[rocq_alias in_regs_of_rpairs]
theorem in_regs_of_rpairs {A : Type} (x : A) (p : rpair A)
    (H : x ∈ regs_of_rpair p) (l : List (rpair A)) (HP : p ∈ l) :
    x ∈ regs_of_rpairs l := by
  induction l with
  | nil =>
      simp at HP
  | cons a l IH =>
      simp only [List.mem_cons] at HP
      simp only [regs_of_rpairs, List.mem_append]
      rcases HP with rfl | HP
      · exact Or.inl H
      · exact Or.inr (IH HP)

@[rocq_alias in_regs_of_rpairs_inv]
theorem in_regs_of_rpairs_inv {A : Type} (x : A)
    (l : List (rpair A)) (H : x ∈ regs_of_rpairs l) :
    ∃ p, p ∈ l ∧ x ∈ regs_of_rpair p := by
  induction l with
  | nil =>
      simp [regs_of_rpairs] at H
  | cons a l IH =>
      simp only [regs_of_rpairs, List.mem_append] at H
      rcases H with H | H
      · exact ⟨a, by simp, H⟩
      · rcases IH H with ⟨p, HP, HX⟩
        exact ⟨p, by simp [HP], HX⟩

@[rocq_alias forall_rpair]
def forall_rpair {A : Type} (P : A → Prop) : rpair A → Prop
  | One r => P r
  | Twolong rhi rlo => P rhi ∧ P rlo

/-! ## Arguments and results to builtin functions -/

@[rocq_alias builtin_arg]
inductive builtin_arg (A : Type) : Type where
  | BA (x : A)
  | BA_int (n : int)
  | BA_long (n : int64)
  | BA_float (f : float)
  | BA_single (f : float32)
  | BA_loadstack (chunk : memory_chunk) (ofs : ptrofs)
  | BA_addrstack (ofs : ptrofs)
  | BA_loadglobal (chunk : memory_chunk) (id : ident) (ofs : ptrofs)
  | BA_addrglobal (id : ident) (ofs : ptrofs)
  | BA_splitlong (hi lo : builtin_arg A)
  | BA_addptr (a1 a2 : builtin_arg A)
  deriving DecidableEq

export builtin_arg
  (BA BA_int BA_long BA_float BA_single BA_loadstack BA_addrstack
    BA_loadglobal BA_addrglobal BA_splitlong BA_addptr)

@[rocq_alias builtin_res]
inductive builtin_res (A : Type) : Type where
  | BR (x : A)
  | BR_none
  | BR_splitlong (hi lo : builtin_res A)
  deriving DecidableEq

export builtin_res (BR BR_none BR_splitlong)

@[rocq_alias globals_of_builtin_arg]
def globals_of_builtin_arg {A : Type} : builtin_arg A → List ident
  | BA_loadglobal _ id _ => [id]
  | BA_addrglobal id _ => [id]
  | BA_splitlong hi lo =>
      globals_of_builtin_arg hi ++ globals_of_builtin_arg lo
  | BA_addptr a1 a2 =>
      globals_of_builtin_arg a1 ++ globals_of_builtin_arg a2
  | _ => []

@[rocq_alias globals_of_builtin_args]
def globals_of_builtin_args {A : Type} (al : List (builtin_arg A)) : List ident :=
  al.foldr (fun a l => globals_of_builtin_arg a ++ l) []

@[rocq_alias params_of_builtin_arg]
def params_of_builtin_arg {A : Type} : builtin_arg A → List A
  | BA x => [x]
  | BA_splitlong hi lo => params_of_builtin_arg hi ++ params_of_builtin_arg lo
  | BA_addptr a1 a2 => params_of_builtin_arg a1 ++ params_of_builtin_arg a2
  | _ => []

@[rocq_alias params_of_builtin_args]
def params_of_builtin_args {A : Type} (al : List (builtin_arg A)) : List A :=
  al.foldr (fun a l => params_of_builtin_arg a ++ l) []

@[rocq_alias params_of_builtin_res]
def params_of_builtin_res {A : Type} : builtin_res A → List A
  | BR x => [x]
  | BR_none => []
  | BR_splitlong hi lo => params_of_builtin_res hi ++ params_of_builtin_res lo

@[rocq_alias map_builtin_arg]
def map_builtin_arg {A B : Type} (f : A → B) : builtin_arg A → builtin_arg B
  | BA x => BA (f x)
  | BA_int n => BA_int n
  | BA_long n => BA_long n
  | BA_float n => BA_float n
  | BA_single n => BA_single n
  | BA_loadstack chunk ofs => BA_loadstack chunk ofs
  | BA_addrstack ofs => BA_addrstack ofs
  | BA_loadglobal chunk id ofs => BA_loadglobal chunk id ofs
  | BA_addrglobal id ofs => BA_addrglobal id ofs
  | BA_splitlong hi lo =>
      BA_splitlong (map_builtin_arg f hi) (map_builtin_arg f lo)
  | BA_addptr a1 a2 =>
      BA_addptr (map_builtin_arg f a1) (map_builtin_arg f a2)

@[rocq_alias map_builtin_res]
def map_builtin_res {A B : Type} (f : A → B) : builtin_res A → builtin_res B
  | BR x => BR (f x)
  | BR_none => BR_none
  | BR_splitlong hi lo =>
      BR_splitlong (map_builtin_res f hi) (map_builtin_res f lo)

@[rocq_alias builtin_arg_constraint]
inductive builtin_arg_constraint : Type where
  | OK_default
  | OK_const
  | OK_addrstack
  | OK_addressing
  | OK_all

export builtin_arg_constraint
  (OK_default OK_const OK_addrstack OK_addressing OK_all)

end ClightPlus
