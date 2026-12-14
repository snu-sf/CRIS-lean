/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusExprgen
public import ClightPlus.CompilerProof.ClightPlusMatchEnv
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # ClightPlus source/target local-environment simulation

Lean port of `compiler_proof/ClightPlusLenvSim.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Std

set_option linter.unusedVariables false

noncomputable section

@[rocq_alias match_update_le]
theorem match_update_le (le : cp_tenv) (tle : Clight.temp_env)
    (o : Option ident) (v : val) (MLE : match_tenv le tle) :
    match_tenv (set_opttemp_alist o v le)
      (Clight.set_opttemp o v tle) := by
  cases o with
  | none =>
      simpa only [set_opttemp_alist, Clight.set_opttemp] using MLE
  | some id =>
      simp only [set_opttemp_alist, Clight.set_opttemp]
      rcases MLE with ⟨HMLE⟩
      constructor
      intro i sv Hfind
      by_cases H : i = id
      · subst i
        rw [alist_add_find_eq] at Hfind
        injection Hfind with Hsv
        subst sv
        exact PTree.gss id v tle
      · rw [alist_add_find_neq i id le v H] at Hfind
        rw [PTree.gso i id v tle H]
        exact HMLE i sv Hfind

@[rocq_alias bind_parameter_temps_exists_if_same_length]
theorem bind_parameter_temps_exists_if_same_length
    (params : List (ident × Ctypes.type)) (args : List val)
    (tle0 : cp_tenv) (LEN : params.length = args.length) :
    ∃ tle, bind_parameter_temps params args tle0 = some tle := by
  induction params generalizing args tle0 with
  | nil =>
      cases args with
      | nil => exact ⟨tle0, rfl⟩
      | cons _ _ => simp at LEN
  | cons param params IH =>
      cases args with
      | nil => simp at LEN
      | cons v args =>
          rcases param with ⟨id, ty⟩
          simp only [List.length_cons, Nat.succ.injEq] at LEN
          change ∃ tle,
            bind_parameter_temps params args
              (alist_add id v tle0) = some tle
          exact IH args (alist_add id v tle0) LEN

@[rocq_alias bind_parameter_temps_exists_if_same_length']
theorem bind_parameter_temps_exists_if_same_length'
    (params : List (ident × Ctypes.type)) (args : List val)
    (tle0 : Clight.temp_env) (LEN : params.length = args.length) :
    ∃ tle, Clight.bind_parameter_temps params args tle0 = some tle := by
  induction params generalizing args tle0 with
  | nil =>
      cases args with
      | nil => exact ⟨tle0, rfl⟩
      | cons _ _ => simp at LEN
  | cons param params IH =>
      cases args with
      | nil => simp at LEN
      | cons v args =>
          rcases param with ⟨id, ty⟩
          simp only [List.length_cons, Nat.succ.injEq] at LEN
          change ∃ tle,
            Clight.bind_parameter_temps params args
              (PTree.set id v tle0) = some tle
          exact IH args (PTree.set id v tle0) LEN

@[rocq_alias bind_parameter_temps_exists]
theorem bind_parameter_temps_exists (base : cp_tenv)
    (params : List (ident × Ctypes.type)) (sle : cp_tenv)
    (rvs : List val) (tle0 : Clight.temp_env)
    (BIND_SRC : bind_parameter_temps params rvs base = some sle) :
    ∃ tle, Clight.bind_parameter_temps params rvs tle0 = some tle := by
  have LEN : params.length = rvs.length := by
    induction params generalizing rvs base with
    | nil =>
        cases rvs with
        | nil => rfl
        | cons _ _ => simp [bind_parameter_temps] at BIND_SRC
    | cons param params IH =>
        cases rvs with
        | nil => simp [bind_parameter_temps] at BIND_SRC
        | cons v rvs =>
            rcases param with ⟨id, ty⟩
            simp only [List.length_cons]
            apply congrArg Nat.succ
            apply IH (rvs := rvs) (base := alist_add id v base)
            exact BIND_SRC
  exact bind_parameter_temps_exists_if_same_length'
    params rvs tle0 LEN

@[rocq_alias match_bind_parameter_temps]
theorem match_bind_parameter_temps
    (params : List (ident × Ctypes.type)) (sle : cp_tenv)
    (rvs : List val) (sbase : cp_tenv) (tbase : Clight.temp_env)
    (BIND_SRC : bind_parameter_temps params rvs sbase = some sle)
    (MLE : match_tenv sbase tbase) :
    ∃ tle,
      Clight.bind_parameter_temps params rvs tbase = some tle ∧
      match_tenv sle tle := by
  rcases bind_parameter_temps_exists sbase params sle rvs tbase
      BIND_SRC with ⟨tle, BIND_TGT⟩
  refine ⟨tle, BIND_TGT, ?_⟩
  induction params generalizing rvs sbase sle tbase tle with
  | nil =>
      cases rvs with
      | nil =>
          simp only [bind_parameter_temps] at BIND_SRC
          injection BIND_SRC with Hsle
          subst sle
          simp only [Clight.bind_parameter_temps] at BIND_TGT
          injection BIND_TGT with Htle
          subst tle
          exact MLE
      | cons _ _ => simp [bind_parameter_temps] at BIND_SRC
  | cons param params IH =>
      cases rvs with
      | nil => simp [bind_parameter_temps] at BIND_SRC
      | cons v rvs =>
          rcases param with ⟨id, ty⟩
          change bind_parameter_temps params rvs
            (alist_add id v sbase) = some sle at BIND_SRC
          change Clight.bind_parameter_temps params rvs
            (PTree.set id v tbase) = some tle at BIND_TGT
          apply IH (rvs := rvs)
            (sbase := alist_add id v sbase) (sle := sle)
            (tbase := PTree.set id v tbase) (tle := tle)
          · exact BIND_SRC
          · simpa only [set_opttemp_alist, Clight.set_opttemp] using
              match_update_le sbase tbase (some id) v MLE
          · exact BIND_TGT

@[rocq_alias match_create_undef_temps]
theorem match_create_undef_temps (l : List (ident × Ctypes.type)) :
    match_tenv (create_undef_temps l) (Clight.create_undef_temps l) := by
  induction l with
  | nil =>
      constructor
      intro id sv Hfind
      simp [create_undef_temps, alist_find] at Hfind
  | cons temp l IH =>
      rcases temp with ⟨id, ty⟩
      simp only [create_undef_temps, Clight.create_undef_temps]
      rcases IH with ⟨HML⟩
      constructor
      intro i sv Hfind
      by_cases H : i = id
      · subst i
        simp [alist_find] at Hfind
        subst sv
        exact PTree.gss id Vundef (Clight.create_undef_temps l)
      · simp [alist_find, H] at Hfind
        rw [PTree.gso i id Vundef (Clight.create_undef_temps l) H]
        exact HML i sv Hfind

@[rocq_alias match_sizeof]
theorem match_sizeof (ty : Ctypes.type) (ce : cp_cenv)
    (tce : Ctypes.composite_env) (MCE : match_cenv ce tce) :
    Ctypes.sizeof tce ty = ClightPlus.sizeof ce ty := by
  have Hlookup (i : ident) :
      PTree.get i tce = alist_find i ce := by
    cases Hfind : alist_find i ce with
    | none => exact cenv_match_none ce tce i MCE Hfind
    | some co => exact cenv_match_some ce tce co i MCE Hfind
  cases ty with
  | Tvoid => rfl
  | Tint sz si a => cases sz <;> rfl
  | Tlong si a => rfl
  | Tfloat sz a => cases sz <;> rfl
  | Tpointer elt a => rfl
  | Tarray elt sz a =>
      simp only [Ctypes.sizeof, ClightPlus.sizeof]
      rw [match_sizeof elt ce tce MCE]
  | Tfunction args res cc => rfl
  | Tstruct id a =>
      simp only [Ctypes.sizeof, ClightPlus.sizeof]
      rw [Hlookup id]
      rfl
  | Tunion id a =>
      simp only [Ctypes.sizeof, ClightPlus.sizeof]
      rw [Hlookup id]
      rfl
termination_by ty

@[rocq_alias match_alignof_blockcopy]
theorem match_alignof_blockcopy (ty : Ctypes.type) (ce : cp_cenv)
    (tce : Ctypes.composite_env) (MCE : match_cenv ce tce) :
    Ctypes.alignof_blockcopy tce ty =
      ClightPlus.alignof_blockcopy ce ty := by
  have Hlookup (i : ident) :
      PTree.get i tce = alist_find i ce := by
    cases Hfind : alist_find i ce with
    | none => exact cenv_match_none ce tce i MCE Hfind
    | some co => exact cenv_match_some ce tce co i MCE Hfind
  cases ty with
  | Tvoid => rfl
  | Tint sz si a => cases sz <;> rfl
  | Tlong si a => rfl
  | Tfloat sz a => cases sz <;> rfl
  | Tpointer elt a => rfl
  | Tarray elt sz a =>
      simp only [Ctypes.alignof_blockcopy,
        ClightPlus.alignof_blockcopy]
      exact match_alignof_blockcopy elt ce tce MCE
  | Tfunction args res cc => rfl
  | Tstruct id a =>
      simp only [Ctypes.alignof_blockcopy,
        ClightPlus.alignof_blockcopy]
      rw [Hlookup id]
      rfl
  | Tunion id a =>
      simp only [Ctypes.alignof_blockcopy,
        ClightPlus.alignof_blockcopy]
      rw [Hlookup id]
      rfl
termination_by ty

@[rocq_alias match_alignof]
theorem match_alignof (ty : Ctypes.type) (ce : cp_cenv)
    (tce : Ctypes.composite_env) (MCE : match_cenv ce tce) :
    Ctypes.alignof tce ty = ClightPlus.alignof ce ty := by
  have Hlookup (i : ident) :
      PTree.get i tce = alist_find i ce := by
    cases Hfind : alist_find i ce with
    | none => exact cenv_match_none ce tce i MCE Hfind
    | some co => exact cenv_match_some ce tce co i MCE Hfind
  cases ty with
  | Tvoid =>
      simp only [Ctypes.alignof, ClightPlus.alignof,
        Ctypes.attr_of_type]
  | Tint sz si a =>
      cases sz <;>
        simp only [Ctypes.alignof, ClightPlus.alignof,
          Ctypes.attr_of_type]
  | Tlong si a =>
      simp only [Ctypes.alignof, ClightPlus.alignof,
        Ctypes.attr_of_type]
  | Tfloat sz a =>
      cases sz <;>
        simp only [Ctypes.alignof, ClightPlus.alignof,
          Ctypes.attr_of_type]
  | Tpointer elt a =>
      simp only [Ctypes.alignof, ClightPlus.alignof,
        Ctypes.attr_of_type]
  | Tarray elt sz a =>
      simp only [Ctypes.alignof, ClightPlus.alignof,
        Ctypes.attr_of_type]
      rw [match_alignof elt ce tce MCE]
  | Tfunction args res cc =>
      simp only [Ctypes.alignof, ClightPlus.alignof,
        Ctypes.attr_of_type]
  | Tstruct id a =>
      simp only [Ctypes.alignof, ClightPlus.alignof,
        Ctypes.attr_of_type]
      rw [Hlookup id]
      rfl
  | Tunion id a =>
      simp only [Ctypes.alignof, ClightPlus.alignof,
        Ctypes.attr_of_type]
      rw [Hlookup id]
      rfl
termination_by ty

@[rocq_alias match_field_offset]
theorem match_field_offset (prog_ge : Clight.genv)
    (tce : Ctypes.composite_env) (ce : cp_cenv) (i : ident)
    (ms : Ctypes.members) (EQ : prog_ge.genv_cenv = tce)
    (MCE : match_cenv ce tce) :
    Ctypes.field_offset prog_ge.genv_cenv i ms = field_offset ce i ms := by
  rw [EQ]
  unfold Ctypes.field_offset ClightPlus.field_offset
  have AUX : ∀ d,
      Ctypes.field_offset_rec tce i ms d =
        ClightPlus.field_offset_rec ce i ms d := by
    induction ms with
    | nil =>
        intro d
        rfl
    | cons field ms IH =>
        rcases field with ⟨id, ty⟩
        intro d
        simp only [Ctypes.field_offset_rec,
          ClightPlus.field_offset_rec]
        by_cases H : i = id
        · simp only [if_pos H]
          rw [match_alignof ty ce tce MCE]
        · simp only [if_neg H]
          rw [match_alignof ty ce tce MCE,
            match_sizeof ty ce tce MCE]
          exact IH _
  exact AUX 0

@[rocq_alias match_block_of_binding]
theorem match_block_of_binding (tce : Ctypes.composite_env) (ce : cp_cenv)
    (ge : Clight.genv) (EQ1 : tce = ge.genv_cenv)
    (MCE : match_cenv ce tce) :
    Clight.block_of_binding ge =
      map_fst (fun b : block => (b, (0 : _root_.Int))) ∘
        block_of_binding ce := by
  funext binding
  rcases binding with ⟨id, b, ty⟩
  change
    ((b, (0 : _root_.Int)), Ctypes.sizeof ge.genv_cenv ty) =
      ((b, (0 : _root_.Int)), ClightPlus.sizeof ce ty)
  congr 2
  rw [← EQ1]
  exact match_sizeof ty ce tce MCE

@[rocq_alias match_update_e]
theorem match_update_e (e : cp_env) (te : Clight.env) (i : ident)
    (blk : block) (t : Ctypes.type) (MLE : match_env e te) :
    match_env (alist_add i (blk, t) e) (PTree.set i (blk, t) te) := by
  rcases MLE with ⟨ENVWF, ME⟩
  have get_of_list_eq_find
      (l : List (ident × (block × Ctypes.type)))
      (NODUP : (l.map Prod.fst).Nodup) (k : ident) :
      PTree.get k (PTree_Properties.of_list l) = alist_find k l := by
    cases Hfind : alist_find k l with
    | none =>
        cases Hget : PTree.get k (PTree_Properties.of_list l) with
        | none => rfl
        | some binding =>
            have Hmem :=
              PTree_Properties.in_of_list l k binding Hget
            exact False.elim
              (alist_find_none k l Hfind binding Hmem)
    | some binding =>
        exact PTree_Properties.of_list_norepet l k binding NODUP
          (alist_find_some k l binding Hfind)
  have ENVWF' :
      ((alist_add i (blk, t) e).map Prod.fst).Nodup :=
    alist_add_nodup e i (blk, t) ENVWF
  constructor
  · exact ENVWF'
  · intro k
    by_cases H : k = i
    · subst k
      rw [PTree.gss]
      rw [get_of_list_eq_find (alist_add i (blk, t) e) ENVWF' i]
      rw [alist_add_find_eq]
    · rw [PTree.gso k i (blk, t) te H]
      rw [ME k]
      rw [get_of_list_eq_find e ENVWF k]
      rw [get_of_list_eq_find (alist_add i (blk, t) e) ENVWF' k]
      rw [alist_add_find_neq k i e (blk, t) H]

end

end ClightPlus
