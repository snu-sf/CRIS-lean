/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusgen
public import ClightPlus.CompilerProof.ClightPlusMatchEnv
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # ClightPlus initialization correctness

Lean port of `compiler_proof/ClightPlusInitProof.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Std
open Ctypes Clight
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

@[rocq_alias chk_ident]
def chk_ident (name : ident) : Bool :=
  decide (name = Clightdefs.ident_of_string (Clightdefs.string_of_ident name))

@[rocq_alias chk_init_data]
def chk_init_data : init_data → Bool
  | Init_addrof symb _ => chk_ident symb
  | _ => true

@[rocq_alias chk_gd]
def chk_gd : globdef Clight.fundef Ctypes.type → Bool
  | Gvar v => v.gvar_init.all chk_init_data
  | _ => true

@[rocq_alias chk_public]
def chk_public («public» : List ident) : Errors.res Unit :=
  if «public».all chk_ident then Errors.OK ()
  else Errors.Error
    [Errors.MSG "There's non-regular public identifier in the program"]

@[rocq_alias chk_genv]
def chk_genv (defs : List (ident × globdef Clight.fundef Ctypes.type)) :
    Errors.res Unit :=
  if (defs.map Prod.fst).all chk_ident then
    if (defs.map Prod.fst).Nodup then
      if (defs.map Prod.snd).all chk_gd then Errors.OK ()
      else Errors.Error
        [Errors.MSG
          "One of the initial data of the program is a reference of non-regular identifier"]
    else Errors.Error [Errors.MSG "There's duplication in global identifiers"]
  else Errors.Error
    [Errors.MSG "There's non-regular global identifier in the program"]

@[rocq_alias chk_prog]
def chk_prog (prog : Clight.program) : Errors.res Unit :=
  if chk_ident prog.prog_main then
    match chk_genv prog.prog_defs with
    | Errors.OK _ =>
        match chk_public prog.prog_public with
        | Errors.OK _ => Errors.OK ()
        | Errors.Error msgs => Errors.Error msgs
    | Errors.Error msgs => Errors.Error msgs
  else Errors.Error [Errors.MSG "Name of entry point is not regular"]

@[rocq_alias type_cond]
def type_cond (sk : GEnv.t.{0}) : Prop :=
  List.Forall
    (fun st => Any.downcast
      (T := globdef Clight.fundef Ctypes.type) st.2 ≠ none) sk

@[rocq_alias align_cond]
def align_cond (sk sk' : GEnv.t.{0}) : Prop :=
  ∀ s v,
    (s, (Gvar (F := Clight.fundef) (V := Ctypes.type) v)↑) ∈ sk →
    Genv.init_data_list_aligned 0 v.gvar_init ∧
    (0 < init_data_list_size v.gvar_init ∧
      init_data_list_size v.gvar_init ≤ Ptrofs.max_unsigned) ∧
    ∀ symb ofs, Init_addrof symb ofs ∈ v.gvar_init →
      ∃ idx, (CEnv.load_genvenv sk').id2blk
        (Clightdefs.string_of_ident symb) = some idx

@[rocq_alias init_data_list_aligned_dec]
def init_data_list_aligned_dec (il : List init_data) (p : _root_.Int) :
    Decidable (Genv.init_data_list_aligned p il) := by
  induction il generalizing p with
  | nil => exact isTrue trivial
  | cons i il ih =>
      unfold Genv.init_data_list_aligned
      exact instDecidableAnd

@[rocq_alias addr_find_dec]
def addr_find_dec (sk : CEnv.t) (il : List init_data) : Decidable
    (∀ symb ofs, Init_addrof symb ofs ∈ il →
      ∃ idx, sk.id2blk (Clightdefs.string_of_ident symb) = some idx) := by
  induction il with
  | nil =>
      exact isTrue (by
        intro symb ofs H
        simp at H)
  | cons i il ih =>
      cases ih with
      | isFalse Htail =>
          exact isFalse (by
            intro H
            apply Htail
            intro symb ofs Hin
            exact H symb ofs (List.mem_cons_of_mem i Hin))
      | isTrue Htail =>
          cases i with
          | Init_addrof symb ofs =>
              cases Hfind : sk.id2blk
                  (Clightdefs.string_of_ident symb) with
              | none =>
                  exact isFalse (by
                    intro H
                    obtain ⟨idx, Hidx⟩ := H symb ofs (by simp)
                    rw [Hfind] at Hidx
                    contradiction)
              | some idx =>
                  exact isTrue (by
                    intro symb' ofs' Hin
                    simp only [List.mem_cons] at Hin
                    rcases Hin with Heq | Hin
                    · injection Heq with Hsymb Hofs
                      subst symb'
                      exact ⟨idx, Hfind⟩
                    · exact Htail symb' ofs' Hin)
          | Init_int8 n =>
              exact isTrue (by
                intro symb ofs Hin
                simp only [List.mem_cons] at Hin
                rcases Hin with Heq | Hin
                · cases Heq
                · exact Htail symb ofs Hin)
          | Init_int16 n =>
              exact isTrue (by
                intro symb ofs Hin
                simp only [List.mem_cons] at Hin
                rcases Hin with Heq | Hin
                · cases Heq
                · exact Htail symb ofs Hin)
          | Init_int32 n =>
              exact isTrue (by
                intro symb ofs Hin
                simp only [List.mem_cons] at Hin
                rcases Hin with Heq | Hin
                · cases Heq
                · exact Htail symb ofs Hin)
          | Init_int64 n =>
              exact isTrue (by
                intro symb ofs Hin
                simp only [List.mem_cons] at Hin
                rcases Hin with Heq | Hin
                · cases Heq
                · exact Htail symb ofs Hin)
          | Init_float32 n =>
              exact isTrue (by
                intro symb ofs Hin
                simp only [List.mem_cons] at Hin
                rcases Hin with Heq | Hin
                · cases Heq
                · exact Htail symb ofs Hin)
          | Init_float64 n =>
              exact isTrue (by
                intro symb ofs Hin
                simp only [List.mem_cons] at Hin
                rcases Hin with Heq | Hin
                · cases Heq
                · exact Htail symb ofs Hin)
          | Init_space n =>
              exact isTrue (by
                intro symb ofs Hin
                simp only [List.mem_cons] at Hin
                rcases Hin with Heq | Hin
                · cases Heq
                · exact Htail symb ofs Hin)

@[rocq_alias type_cond_dec]
def type_cond_dec (sk : GEnv.t.{0}) : Decidable (type_cond sk) := by
  unfold type_cond
  induction sk with
  | nil =>
      exact isTrue trivial
  | cons st sk ih =>
      rw [List.forall_cons]
      exact instDecidableAnd

@[rocq_alias mem_init_cond]
def mem_init_cond (sk sk' : GEnv.t.{0}) : Prop :=
  type_cond sk ∧ align_cond sk sk'

private def align_cond_dec_aux (sk sk' : GEnv.t.{0})
    (TC : type_cond sk) : Decidable (align_cond sk sk') := by
  induction sk generalizing sk' with
  | nil =>
      exact isTrue (by
        intro s v H
        simp at H)
  | cons st sk ih =>
      rcases st with ⟨s, t⟩
      have TCparts :
          Any.downcast (T := globdef Clight.fundef Ctypes.type) t ≠ none ∧
            type_cond sk := by
        simpa only [type_cond, List.forall_cons] using TC
      cases Hdown : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) t with
      | none => exact (TCparts.1 Hdown).elim
      | some gd =>
          cases htail : ih sk' TCparts.2 with
          | isFalse Htail =>
              exact isFalse (by
                intro H
                apply Htail
                intro s' v Hin
                exact H s' v (List.mem_cons_of_mem (s, t) Hin))
          | isTrue Htail =>
              cases gd with
              | Gfun f =>
                  exact isTrue (by
                    intro s' v Hin
                    rcases List.mem_cons.mp Hin with Heq | Hin
                    · have HeqAny :
                          ((Gvar (F := Clight.fundef) (V := Ctypes.type) v)↑) = t :=
                        congrArg Prod.snd Heq
                      have Hd : Any.downcast
                          (T := globdef Clight.fundef Ctypes.type) t =
                            some (Gvar v) := by
                        rw [← HeqAny, Any.upcast_downcast]
                      rw [Hdown] at Hd
                      cases Hd
                    · exact Htail s' v Hin)
              | Gvar v =>
                  have Hup :
                      ((Gvar (F := Clight.fundef) (V := Ctypes.type) v)↑) = t :=
                    Any.downcast_upcast (Gvar v) t Hdown
                  have Hhead :
                      (s, (Gvar (F := Clight.fundef) (V := Ctypes.type) v)↑) ∈
                        (s, t) :: sk := by
                    exact List.mem_cons.mpr (Or.inl (Prod.ext rfl Hup))
                  have HEAD : ∀ H : align_cond ((s, t) :: sk) sk',
                      Genv.init_data_list_aligned 0 v.gvar_init ∧
                      (0 < init_data_list_size v.gvar_init ∧
                        init_data_list_size v.gvar_init ≤ Ptrofs.max_unsigned) ∧
                      ∀ symb ofs, Init_addrof symb ofs ∈ v.gvar_init →
                        ∃ idx, (CEnv.load_genvenv sk').id2blk
                          (Clightdefs.string_of_ident symb) = some idx := by
                    intro H
                    exact H s v Hhead
                  cases init_data_list_aligned_dec v.gvar_init 0 with
                  | isFalse Haligned =>
                      exact isFalse (fun H => Haligned (HEAD H).1)
                  | isTrue Haligned =>
                      by_cases Hpos : 0 < init_data_list_size v.gvar_init
                      · by_cases Hmax :
                            init_data_list_size v.gvar_init ≤ Ptrofs.max_unsigned
                        · cases addr_find_dec (CEnv.load_genvenv sk') v.gvar_init with
                          | isFalse Haddr =>
                              exact isFalse (fun H => Haddr (HEAD H).2.2)
                          | isTrue Haddr =>
                              exact isTrue (by
                                intro s' v' Hin
                                rcases List.mem_cons.mp Hin with Heq | Hin
                                · have HeqAny :
                                      ((Gvar (F := Clight.fundef)
                                        (V := Ctypes.type) v')↑) = t :=
                                    congrArg Prod.snd Heq
                                  have Hd : Any.downcast
                                      (T := globdef Clight.fundef Ctypes.type) t =
                                        some (Gvar v') := by
                                    rw [← HeqAny, Any.upcast_downcast]
                                  rw [Hdown] at Hd
                                  injection Hd with Hd
                                  injection Hd with Hv
                                  subst v'
                                  exact ⟨Haligned, ⟨Hpos, Hmax⟩, Haddr⟩
                                · exact Htail s' v' Hin)
                        · exact isFalse (fun H => Hmax (HEAD H).2.1.2)
                      · exact isFalse (fun H => Hpos (HEAD H).2.1.1)

@[rocq_alias mem_init_cond_dec]
opaque mem_init_cond_dec (sk sk' : GEnv.t.{0}) :
    Decidable (mem_init_cond sk sk') := by
  cases type_cond_dec sk with
  | isFalse Htype =>
      exact isFalse (fun H => Htype H.1)
  | isTrue Htype =>
      cases align_cond_dec_aux sk sk' Htype with
      | isFalse Halign => exact isFalse (fun H => Halign H.2)
      | isTrue Halign => exact isTrue ⟨Htype, Halign⟩

@[rocq_alias align_cond_prog]
def align_cond_prog
    (defs defs' : alist String (globdef Clight.fundef Ctypes.type)) : Prop :=
  ∀ s v, (s, Gvar v) ∈ defs →
    Genv.init_data_list_aligned 0 v.gvar_init ∧
    (0 < init_data_list_size v.gvar_init ∧
      init_data_list_size v.gvar_init ≤ Ptrofs.max_unsigned) ∧
    ∀ symb ofs, Init_addrof symb ofs ∈ v.gvar_init →
      ∃ x, find_idx
        (fun p : String × globdef Clight.fundef Ctypes.type =>
          decide (Clightdefs.string_of_ident symb = p.1)) defs' = some x

@[rocq_alias find_idx_in]
theorem find_idx_in {A : Type u} (defs : List (String × A)) (id : String) :
    (∃ x, (id, x) ∈ defs) ↔
      ∃ x, find_idx (fun p : String × A => decide (id = p.1)) defs = some x := by
  induction defs with
  | nil => simp [find_idx, _find_idx]
  | cons hd defs ih =>
      rcases hd with ⟨id', v⟩
      rw [find_idx_red]
      by_cases Heq : id = id'
      · subst id'
        simp
      · simp only [Heq, decide_false, List.mem_cons,
          Prod.mk.injEq, false_and, false_or]
        cases Hfind : find_idx
            (fun p : String × A => decide (id = p.1)) defs with
        | none =>
            have Hnone : ¬∃ x, find_idx
                (fun p : String × A => decide (id = p.1)) defs = some x := by
              simp [Hfind]
            simpa [Hnone] using ih
        | some result =>
            rcases result with ⟨n, pair⟩
            have Hsome : ∃ x, find_idx
                (fun p : String × A => decide (id = p.1)) defs = some x :=
              ⟨(n, pair), Hfind⟩
            constructor
            · intro H
              exact ⟨(n + 1, pair), by simp⟩
            · intro _
              exact ih.mpr Hsome

@[rocq_alias align_cond_prog_align_cond]
theorem align_cond_prog_align_cond
    (defs : alist String (globdef Clight.fundef Ctypes.type))
    (ND : (defs.map Prod.fst).Nodup)
    (CHK : align_cond_prog defs defs) :
    mem_init_cond (defs.map (map_snd Any.upcast))
      (defs.map (map_snd Any.upcast)) := by
  constructor
  · unfold type_cond
    clear ND CHK
    induction defs with
    | nil => trivial
    | cons hd defs ih =>
        rw [List.map_cons, List.forall_cons]
        rcases hd with ⟨s, gd⟩
        constructor
        · simp [map_snd, Any.upcast_downcast]
        · exact ih
  · intro s v IN
    obtain ⟨⟨s', gd⟩, Hmem, Heq⟩ := List.mem_map.mp IN
    have Hs : s' = s := by
      exact congrArg Prod.fst Heq
    subst s'
    have Hgd : gd = Gvar v := by
      have Hany := congrArg Prod.snd Heq
      have Hdown := congrArg
        (Any.downcast (T := globdef Clight.fundef Ctypes.type)) Hany
      simpa only [map_snd, Any.upcast_downcast, Option.some.injEq] using Hdown
    subst gd
    have Hcond := CHK s v Hmem
    refine ⟨Hcond.1, Hcond.2.1, ?_⟩
    intro symb ofs Hin
    obtain ⟨x, Hfind⟩ := Hcond.2.2 symb ofs Hin
    have Hsource : ∃ gd,
        (Clightdefs.string_of_ident symb, gd) ∈ defs :=
      (find_idx_in defs (Clightdefs.string_of_ident symb)).mpr ⟨x, Hfind⟩
    obtain ⟨gd, Hgdmem⟩ := Hsource
    have Hmapped :
        (Clightdefs.string_of_ident symb, gd↑) ∈
          defs.map (map_snd Any.upcast) :=
      List.mem_map.mpr ⟨(Clightdefs.string_of_ident symb, gd), Hgdmem, rfl⟩
    obtain ⟨⟨idx, pair⟩, HmappedFind⟩ :=
      (find_idx_in (A := Any.t.{0}) (defs.map (map_snd Any.upcast))
        (Clightdefs.string_of_ident symb)).mp ⟨gd↑, Hmapped⟩
    refine ⟨idx, ?_⟩
    unfold CEnv.load_genvenv
    simp [HmappedFind]

@[rocq_alias addr_find_prog_dec]
def addr_find_prog_dec
    (defs' : List (String × globdef Clight.fundef Ctypes.type))
    (il : List init_data) : Decidable
    (∀ symb ofs, Init_addrof symb ofs ∈ il →
      ∃ x, find_idx
        (fun p : String × globdef Clight.fundef Ctypes.type =>
          decide (Clightdefs.string_of_ident symb = p.1)) defs' = some x) := by
  induction il with
  | nil =>
      exact isTrue (by
        intro symb ofs H
        simp at H)
  | cons i il ih =>
      cases ih with
      | isFalse Htail =>
          exact isFalse (by
            intro H
            apply Htail
            intro symb ofs Hin
            exact H symb ofs (List.mem_cons_of_mem i Hin))
      | isTrue Htail =>
          cases i with
          | Init_addrof symb ofs =>
              cases Hfind : find_idx
                  (fun p : String × globdef Clight.fundef Ctypes.type =>
                    decide (Clightdefs.string_of_ident symb = p.1)) defs' with
              | none =>
                  exact isFalse (by
                    intro H
                    obtain ⟨x, Hx⟩ := H symb ofs (by simp)
                    rw [Hfind] at Hx
                    contradiction)
              | some x =>
                  exact isTrue (by
                    intro symb' ofs' Hin
                    rcases List.mem_cons.mp Hin with Heq | Hin
                    · injection Heq with Hsymb Hofs
                      subst symb'
                      exact ⟨x, Hfind⟩
                    · exact Htail symb' ofs' Hin)
          | Init_int8 n =>
              exact isTrue (by
                intro symb ofs Hin
                rcases List.mem_cons.mp Hin with Heq | Hin
                · cases Heq
                · exact Htail symb ofs Hin)
          | Init_int16 n =>
              exact isTrue (by
                intro symb ofs Hin
                rcases List.mem_cons.mp Hin with Heq | Hin
                · cases Heq
                · exact Htail symb ofs Hin)
          | Init_int32 n =>
              exact isTrue (by
                intro symb ofs Hin
                rcases List.mem_cons.mp Hin with Heq | Hin
                · cases Heq
                · exact Htail symb ofs Hin)
          | Init_int64 n =>
              exact isTrue (by
                intro symb ofs Hin
                rcases List.mem_cons.mp Hin with Heq | Hin
                · cases Heq
                · exact Htail symb ofs Hin)
          | Init_float32 n =>
              exact isTrue (by
                intro symb ofs Hin
                rcases List.mem_cons.mp Hin with Heq | Hin
                · cases Heq
                · exact Htail symb ofs Hin)
          | Init_float64 n =>
              exact isTrue (by
                intro symb ofs Hin
                rcases List.mem_cons.mp Hin with Heq | Hin
                · cases Heq
                · exact Htail symb ofs Hin)
          | Init_space n =>
              exact isTrue (by
                intro symb ofs Hin
                rcases List.mem_cons.mp Hin with Heq | Hin
                · cases Heq
                · exact Htail symb ofs Hin)

@[rocq_alias align_cond_prog_dec]
def align_cond_prog_dec
    (defs defs' : alist String (globdef Clight.fundef Ctypes.type)) :
    Decidable (align_cond_prog defs defs') := by
  induction defs with
  | nil =>
      exact isTrue (by
        intro s v H
        simp at H)
  | cons hd defs ih =>
      rcases hd with ⟨s, gd⟩
      cases ih with
      | isFalse Htail =>
          exact isFalse (by
            intro H
            apply Htail
            intro s' v Hin
            exact H s' v (List.mem_cons_of_mem (s, gd) Hin))
      | isTrue Htail =>
          cases gd with
          | Gfun f =>
              exact isTrue (by
                intro s' v Hin
                rcases List.mem_cons.mp Hin with Heq | Hin
                · cases Heq
                · exact Htail s' v Hin)
          | Gvar v =>
              have Hhead : (s, Gvar v) ∈ (s, Gvar v) :: defs := by simp
              have HEAD : ∀ H : align_cond_prog ((s, Gvar v) :: defs) defs',
                  Genv.init_data_list_aligned 0 v.gvar_init ∧
                  (0 < init_data_list_size v.gvar_init ∧
                    init_data_list_size v.gvar_init ≤ Ptrofs.max_unsigned) ∧
                  ∀ symb ofs, Init_addrof symb ofs ∈ v.gvar_init →
                    ∃ x, find_idx
                      (fun p : String × globdef Clight.fundef Ctypes.type =>
                        decide (Clightdefs.string_of_ident symb = p.1)) defs' =
                          some x := by
                intro H
                exact H s v Hhead
              cases init_data_list_aligned_dec v.gvar_init 0 with
              | isFalse Haligned =>
                  exact isFalse (fun H => Haligned (HEAD H).1)
              | isTrue Haligned =>
                  by_cases Hpos : 0 < init_data_list_size v.gvar_init
                  · by_cases Hmax :
                        init_data_list_size v.gvar_init ≤ Ptrofs.max_unsigned
                    · cases addr_find_prog_dec defs' v.gvar_init with
                      | isFalse Haddr =>
                          exact isFalse (fun H => Haddr (HEAD H).2.2)
                      | isTrue Haddr =>
                          exact isTrue (by
                            intro s' v' Hin
                            rcases List.mem_cons.mp Hin with Heq | Hin
                            · injection Heq with Hs Hv
                              injection Hv with Hv
                              subst v'
                              exact ⟨Haligned, ⟨Hpos, Hmax⟩, Haddr⟩
                            · exact Htail s' v' Hin)
                    · exact isFalse (fun H => Hmax (HEAD H).2.1.2)
                  · exact isFalse (fun H => Hpos (HEAD H).2.1.1)

private theorem chk_ident_regular (id : ident) (H : chk_ident id = true) :
    id = Clightdefs.ident_of_string (Clightdefs.string_of_ident id) := by
  exact of_decide_eq_true H

@[rocq_alias chk_genv_wf]
theorem chk_genv_wf (prog : Clight.program)
    (WF : chk_genv prog.prog_defs = Errors.OK ()) :
    GEnv.wf (get_genv prog) := by
  have Hall : (prog.prog_defs.map Prod.fst).all chk_ident = true := by
    cases H : (prog.prog_defs.map Prod.fst).all chk_ident with
    | false => simp [chk_genv, H] at WF
    | true => rfl
  have Hnod : (prog.prog_defs.map Prod.fst).Nodup := by
    by_contra H
    simp [chk_genv, Hall, H] at WF
  unfold GEnv.wf get_genv
  simp only [List.map_map]
  have AUX : ∀ defs : List (ident × globdef Clight.fundef Ctypes.type),
      (defs.map Prod.fst).all chk_ident = true →
      (defs.map Prod.fst).Nodup →
      (defs.map (fun x => Clightdefs.string_of_ident x.1)).Nodup := by
    intro defs Hreg Hnd
    induction defs with
    | nil => exact List.nodup_nil
    | cons hd defs ih =>
        rcases hd with ⟨id, gd⟩
        simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at Hreg
        rw [List.map_cons, List.nodup_cons] at Hnd
        rw [List.map_cons, List.nodup_cons]
        constructor
        · intro Hin
          obtain ⟨⟨id', gd'⟩, Hmem, Hstr⟩ := List.mem_map.mp Hin
          have Hid'mem : id' ∈ defs.map Prod.fst :=
            List.mem_map.mpr ⟨(id', gd'), Hmem, rfl⟩
          have Hreg' : chk_ident id' = true :=
            (List.all_eq_true.mp Hreg.2) id' Hid'mem
          have Hid : id = id' := by
            calc
              id = Clightdefs.ident_of_string
                    (Clightdefs.string_of_ident id) :=
                chk_ident_regular id Hreg.1
              _ = Clightdefs.ident_of_string
                    (Clightdefs.string_of_ident id') := by rw [Hstr]
              _ = id' := (chk_ident_regular id' Hreg').symm
          exact Hnd.1 (Hid ▸ Hid'mem)
        · exact ih Hreg.2 Hnd.2
  exact AUX prog.prog_defs Hall Hnod

private def advance_block (b : block) : Nat → block
  | 0 => b
  | n + 1 => (advance_block b n).succ

private theorem advance_block_succ (b : block) (n : Nat) :
    advance_block b (n + 1) = advance_block b.succ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (advance_block b (n + 1)).succ =
        (advance_block b.succ n).succ
      exact congrArg Pos.succ ih

private theorem advance_block_one (n : Nat) :
    advance_block Pos.xH n = Pos.of_succ_nat n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [advance_block, Pos.of_succ_nat, Pos.ofNat, ih] <;> rfl

private theorem toNat_ofNat (n : Nat) : (Pos.ofNat n).toNat = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Pos.ofNat, Pos.succ_toNat, ih]

private theorem pred_toNat_of_succ_nat (n : Nat) :
    Nat.pred (Pos.of_succ_nat n).toNat = n := by
  change Nat.pred (Pos.ofNat n).toNat = n
  rw [toNat_ofNat]
  rfl

private theorem of_succ_nat_pred_toNat (b : block) :
    Pos.of_succ_nat (Nat.pred b.toNat) = b := by
  apply Pos.Pos_toNat_inj
  rw [toNat_ofNat]
  exact Nat.succ_pred_eq_of_pos (Pos.Pos_toNat_pos b)

private theorem add_globals_find_symbol_not_mem {F V : Type}
    (ge : Genv.t F V) (gl : List (ident × globdef F V)) (id : ident)
    (Hnot : id ∉ gl.map Prod.fst) :
    Genv.find_symbol (Genv.add_globals ge gl) id =
      Genv.find_symbol ge id := by
  induction gl generalizing ge with
  | nil => rfl
  | cons hd gl ih =>
      rcases hd with ⟨id', gd⟩
      simp only [List.map_cons, List.mem_cons, not_or] at Hnot
      change Genv.find_symbol (Genv.add_globals (Genv.add_global ge (id', gd)) gl) id = _
      rw [ih (Genv.add_global ge (id', gd)) Hnot.2]
      unfold Genv.find_symbol Genv.add_global
      exact PTree.gso id id' ge.genv_next ge.genv_symb Hnot.1

private theorem add_globals_find_symbol_getElem {F V : Type}
    (ge : Genv.t F V) (gl : List (ident × globdef F V))
    (n : Nat) (id : ident) (gd : globdef F V)
    (ND : (gl.map Prod.fst).Nodup)
    (GET : gl[n]? = some (id, gd)) :
    Genv.find_symbol (Genv.add_globals ge gl) id =
      some (advance_block ge.genv_next n) := by
  induction gl generalizing ge n with
  | nil => simp at GET
  | cons hd gl ih =>
      rcases hd with ⟨id', gd'⟩
      rw [List.map_cons, List.nodup_cons] at ND
      cases n with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at GET
          rcases GET with ⟨Hid, Hgd⟩
          subst id
          subst gd
          change Genv.find_symbol
              (Genv.add_globals (Genv.add_global ge (id', gd')) gl) id' = _
          rw [add_globals_find_symbol_not_mem]
          · exact PTree.gss id' ge.genv_next ge.genv_symb
          · exact ND.1
      | succ n =>
          simp only [List.getElem?_cons_succ] at GET
          change Genv.find_symbol
              (Genv.add_globals (Genv.add_global ge (id', gd')) gl) id = _
          rw [ih (Genv.add_global ge (id', gd')) n ND.2 GET]
          exact congrArg some (advance_block_succ ge.genv_next n).symm

private theorem add_globals_find_def_lt {F V : Type}
    (ge : Genv.t F V) (gl : List (ident × globdef F V)) (b : block)
    (LT : Plt b ge.genv_next) :
    Genv.find_def (Genv.add_globals ge gl) b = Genv.find_def ge b := by
  induction gl generalizing ge with
  | nil => rfl
  | cons hd gl ih =>
      change Genv.find_def (Genv.add_globals (Genv.add_global ge hd) gl) b = _
      rw [ih (Genv.add_global ge hd) (Plt_trans_succ LT)]
      unfold Genv.find_def Genv.add_global
      apply PTree.gso
      intro Heq
      subst b
      exact Plt_strict ge.genv_next LT

private theorem add_globals_find_def_getElem {F V : Type}
    (ge : Genv.t F V) (gl : List (ident × globdef F V))
    (n : Nat) (id : ident) (gd : globdef F V)
    (GET : gl[n]? = some (id, gd)) :
    Genv.find_def (Genv.add_globals ge gl)
      (advance_block ge.genv_next n) = some gd := by
  induction gl generalizing ge n with
  | nil => simp at GET
  | cons hd gl ih =>
      rcases hd with ⟨id', gd'⟩
      cases n with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at GET
          rcases GET with ⟨Hid, Hgd⟩
          subst id
          subst gd
          change Genv.find_def
              (Genv.add_globals (Genv.add_global ge (id', gd')) gl)
                ge.genv_next = some gd'
          rw [add_globals_find_def_lt _ _ _ (Plt_succ ge.genv_next)]
          exact PTree.gss ge.genv_next gd' ge.genv_defs
      | succ n =>
          simp only [List.getElem?_cons_succ] at GET
          change Genv.find_def
              (Genv.add_globals (Genv.add_global ge (id', gd')) gl)
                (advance_block ge.genv_next (n + 1)) = some gd
          rw [advance_block_succ]
          exact ih (Genv.add_global ge (id', gd')) n GET

private theorem add_globals_find_symbol_inv {F V : Type}
    (ge : Genv.t F V) (gl : List (ident × globdef F V))
    (id : ident) (b : block)
    (FIND : Genv.find_symbol (Genv.add_globals ge gl) id = some b) :
    (∃ n gd, gl[n]? = some (id, gd) ∧ b = advance_block ge.genv_next n) ∨
      Genv.find_symbol ge id = some b := by
  induction gl generalizing ge with
  | nil => exact Or.inr FIND
  | cons hd gl ih =>
      rcases hd with ⟨id', gd'⟩
      change Genv.find_symbol
          (Genv.add_globals (Genv.add_global ge (id', gd')) gl) id = some b at FIND
      rcases ih (Genv.add_global ge (id', gd')) FIND with
          ⟨n, gd, GET, Hb⟩ | HOLD
      · exact Or.inl ⟨n + 1, gd, by simpa using GET,
          by simpa only [advance_block_succ] using! Hb⟩
      · unfold Genv.find_symbol Genv.add_global at HOLD
        rw [PTree.gsspec] at HOLD
        by_cases Heq : id = id'
        · rw [if_pos Heq] at HOLD
          subst id'
          have Hb' : b = ge.genv_next := (Option.some.inj HOLD).symm
          exact Or.inl ⟨0, gd', by simp, by simpa [advance_block] using Hb'⟩
        · rw [if_neg Heq] at HOLD
          exact Or.inr HOLD

@[rocq_alias def_equiv_match_genv]
theorem def_equiv_match_genv (prog : Clight.program)
    (WF : chk_genv prog.prog_defs = Errors.OK ()) :
    match_genv (get_genv prog) (Genv.globalenv prog) := by
  have GWF : GEnv.wf (get_genv prog) := chk_genv_wf prog WF
  have Hall : (prog.prog_defs.map Prod.fst).all chk_ident = true := by
    cases H : (prog.prog_defs.map Prod.fst).all chk_ident with
    | false => simp [chk_genv, H] at WF
    | true => rfl
  have Hnod : (prog.prog_defs.map Prod.fst).Nodup := by
    by_contra H
    simp [chk_genv, Hall, H] at WF
  apply match_genv.match_genv_intro GWF
  · intro str idx Hsrc
    have CWF := CEnv.load_genvenv_wf (get_genv prog) GWF
    have Hblk := (CWF str idx).mp Hsrc
    unfold CEnv.load_genvenv at Hblk
    simp only at Hblk
    cases Hget : prog.prog_defs[idx]? with
    | none => simp [get_genv, Hget] at Hblk
    | some pair =>
        rcases pair with ⟨id, gd⟩
        have Hstr : Clightdefs.string_of_ident id = str := by
          simpa [get_genv, Hget] using Hblk
        have Hidmem : id ∈ prog.prog_defs.map Prod.fst := by
          apply List.mem_map.mpr
          exact ⟨(id, gd), List.mem_iff_getElem?.mpr ⟨idx, Hget⟩, rfl⟩
        have Hreg := chk_ident_regular id
          ((List.all_eq_true.mp Hall) id Hidmem)
        subst str
        rw [← Hreg]
        have Hsym := add_globals_find_symbol_getElem
          (Genv.empty_genv prog.prog_public) prog.prog_defs idx id gd Hnod Hget
        simpa only [Genv.globalenv, Ctypes.program_of_program,
          Genv.empty_genv, advance_block_one] using! Hsym
  · intro s n gd Hsrc
    cases Hget : prog.prog_defs[n]? with
    | none => simp [get_genv, Hget] at Hsrc
    | some pair =>
        rcases pair with ⟨id, gd'⟩
        have Hmapped : (get_genv prog)[n]? =
            some (Clightdefs.string_of_ident id, gd'↑) := by
          simp [get_genv, Hget]
        rw [Hmapped] at Hsrc
        have Hpair := Option.some.inj Hsrc
        have Hs := congrArg Prod.fst Hpair
        have Hany := congrArg Prod.snd Hpair
        have Hgd : gd' = gd := by
          have Hdown := congrArg
            (Any.downcast (T := globdef Clight.fundef Ctypes.type)) Hany
          simpa only [Any.upcast_downcast, Option.some.injEq] using Hdown
        subst gd
        have Hdef := add_globals_find_def_getElem
          (Genv.empty_genv prog.prog_public) prog.prog_defs n id gd' Hget
        simpa only [Genv.globalenv, Ctypes.program_of_program,
          Genv.empty_genv, advance_block_one] using Hdef
  · intro id b Hfind
    have CWF := CEnv.load_genvenv_wf (get_genv prog) GWF
    unfold Genv.globalenv at Hfind
    rcases add_globals_find_symbol_inv
        (Genv.empty_genv prog.prog_public) prog.prog_defs id b Hfind with
      ⟨n, gd, Hget, Hb⟩ | Hempty
    · change b = advance_block Pos.xH n at Hb
      rw [advance_block_one] at Hb
      have Hidx : Nat.pred b.toNat = n := by
        rw [Hb, pred_toNat_of_succ_nat]
      rw [Hidx]
      apply (CWF (Clightdefs.string_of_ident id) n).mpr
      unfold CEnv.load_genvenv
      simp [get_genv, Hget]
    · unfold Genv.find_symbol Genv.empty_genv at Hempty
      rw [PTree.gempty] at Hempty
      contradiction

private theorem store_init_data_iff
    (m : mem) (sgenv : GEnv.t.{0})
    (tgenv : Genv.t Clight.fundef Ctypes.type) (p : _root_.Int)
    (b : block) (i : init_data) (WF : chk_init_data i = true)
    (MGE : match_genv sgenv tgenv) :
    MemI.store_init_data sgenv m b p i = none ↔
      Genv.store_init_data tgenv m b p i = none := by
  cases i with
  | Init_int8 n => rfl
  | Init_int16 n => rfl
  | Init_int32 n => rfl
  | Init_int64 n => rfl
  | Init_float32 n => rfl
  | Init_float64 n => rfl
  | Init_space n => rfl
  | Init_addrof symb ofs =>
      simp only [MemI.store_init_data, Genv.store_init_data]
      cases MGE with
      | match_genv_intro WFSK HMGE ELEM MGE_REV =>
          cases HS : (CEnv.load_genvenv sgenv).id2blk
              (Clightdefs.string_of_ident symb) with
          | none =>
              cases HT : Genv.find_symbol tgenv symb with
              | none => rfl
              | some bt =>
                  have Hrev := MGE_REV symb bt HT
                  rw [HS] at Hrev
                  contradiction
          | some idx =>
              have Hreg : symb = Clightdefs.ident_of_string
                  (Clightdefs.string_of_ident symb) :=
                chk_ident_regular symb WF
              have Hforward := HMGE
                (Clightdefs.string_of_ident symb) idx HS
              rw [← Hreg] at Hforward
              rw [Hforward]

private theorem store_init_data_same
    (m m' m'' : mem) (sgenv : GEnv.t.{0})
    (tgenv : Genv.t Clight.fundef Ctypes.type) (p : _root_.Int)
    (b : block) (i : init_data) (MGE : match_genv sgenv tgenv)
    (SM : MemI.store_init_data sgenv m b p i = some m')
    (TM : Genv.store_init_data tgenv m b p i = some m'') : m' = m'' := by
  cases i with
  | Init_int8 n => exact Option.some.inj (SM.symm.trans TM)
  | Init_int16 n => exact Option.some.inj (SM.symm.trans TM)
  | Init_int32 n => exact Option.some.inj (SM.symm.trans TM)
  | Init_int64 n => exact Option.some.inj (SM.symm.trans TM)
  | Init_float32 n => exact Option.some.inj (SM.symm.trans TM)
  | Init_float64 n => exact Option.some.inj (SM.symm.trans TM)
  | Init_space n => exact Option.some.inj (SM.symm.trans TM)
  | Init_addrof symb ofs =>
      simp only [MemI.store_init_data] at SM
      simp only [Genv.store_init_data] at TM
      cases HS : (CEnv.load_genvenv sgenv).id2blk
          (Clightdefs.string_of_ident symb) with
      | none => simp [HS] at SM
      | some idx =>
          cases HT : Genv.find_symbol tgenv symb with
          | none => simp [HT] at TM
          | some bt =>
              simp only [HS] at SM
              simp only [HT] at TM
              change Mem.store Mptr m b p
                (Vptr (Pos.of_succ_nat idx) ofs) = some m' at SM
              change Mem.store Mptr m b p (Vptr bt ofs) = some m'' at TM
              cases MGE with
              | match_genv_intro WFSK HMGE ELEM MGE_REV =>
                  have Hrev := MGE_REV symb bt HT
                  rw [HS] at Hrev
                  injection Hrev with Hidx
                  have Hbt : Pos.of_succ_nat idx = bt := by
                    rw [Hidx]
                    exact of_succ_nat_pred_toNat bt
                  rw [Hbt] at SM
                  exact Option.some.inj (SM.symm.trans TM)

@[rocq_alias store_init_data_list_iff]
theorem store_init_data_list_iff
    (m : mem) (sgenv : GEnv.t.{0})
    (tgenv : Genv.t Clight.fundef Ctypes.type) (p : _root_.Int)
    (b : block) (l : List init_data)
    (WF : l.all chk_init_data = true) (MGE : match_genv sgenv tgenv) :
    MemI.store_init_data_list sgenv m b p l = none ↔
      Genv.store_init_data_list tgenv m b p l = none := by
  induction l generalizing m p with
  | nil => rfl
  | cons i l ih =>
      have Hwf : chk_init_data i = true ∧ l.all chk_init_data = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using WF
      cases HS : MemI.store_init_data sgenv m b p i with
      | none =>
          have HT := (store_init_data_iff m sgenv tgenv p b i Hwf.1 MGE).mp HS
          simp [MemI.store_init_data_list, Genv.store_init_data_list, HS, HT]
      | some ms =>
          cases HT : Genv.store_init_data tgenv m b p i with
          | none =>
              have HS' :=
                (store_init_data_iff m sgenv tgenv p b i Hwf.1 MGE).mpr HT
              rw [HS] at HS'
              contradiction
          | some mt =>
              have Hmt := store_init_data_same m ms mt sgenv tgenv p b i
                MGE HS HT
              subst mt
              simpa [MemI.store_init_data_list, Genv.store_init_data_list,
                HS, HT] using ih ms (p + init_data_size i) Hwf.2

@[rocq_alias store_init_data_list_same]
theorem store_init_data_list_same
    (m m' m'' : mem) (sgenv : GEnv.t.{0})
    (tgenv : Genv.t Clight.fundef Ctypes.type) (p : _root_.Int)
    (b : block) (l : List init_data) (MGE : match_genv sgenv tgenv)
    (SM : MemI.store_init_data_list sgenv m b p l = some m')
    (TM : Genv.store_init_data_list tgenv m b p l = some m'') :
    m' = m'' := by
  induction l generalizing m m' m'' p with
  | nil =>
      simp [MemI.store_init_data_list, Genv.store_init_data_list] at SM TM
      subst m'
      exact TM
  | cons i l ih =>
      cases HS : MemI.store_init_data sgenv m b p i with
      | none =>
          simp [MemI.store_init_data_list, HS] at SM
      | some ms =>
          cases HT : Genv.store_init_data tgenv m b p i with
          | none =>
              simp [Genv.store_init_data_list, HT] at TM
          | some mt =>
              have Hmt := store_init_data_same m ms mt sgenv tgenv p b i
                MGE HS HT
              subst mt
              simp [MemI.store_init_data_list, HS] at SM
              simp [Genv.store_init_data_list, HT] at TM
              exact ih ms m' m'' (p + init_data_size i) SM TM

private theorem alloc_global_iff
    (m : mem) (sgenv : GEnv.t.{0})
    (tgenv : Genv.t Clight.fundef Ctypes.type) (id : ident)
    (gd : globdef Clight.fundef Ctypes.type) (WF : chk_gd gd = true)
    (MGE : match_genv sgenv tgenv) :
    MemI.alloc_global sgenv m gd = none ↔
      Genv.alloc_global tgenv m (id, gd) = none := by
  cases gd with
  | Gfun f => rfl
  | Gvar v =>
      simp only [MemI.alloc_global, Genv.alloc_global]
      generalize Halloc : Mem.alloc m 0
        (init_data_list_size v.gvar_init) = mb
      rcases mb with ⟨m1, b⟩
      cases Hzeros : store_zeros m1 b 0
          (init_data_list_size v.gvar_init) with
      | none => simp
      | some m2 =>
          have HWF : v.gvar_init.all chk_init_data = true := by
            simpa only [chk_gd] using WF
          cases HS : MemI.store_init_data_list sgenv m2 b 0
              v.gvar_init with
          | none =>
              have HT := (store_init_data_list_iff m2 sgenv tgenv 0 b
                v.gvar_init HWF MGE).mp HS
              simp [HS, HT]
          | some ms =>
              cases HT : Genv.store_init_data_list tgenv m2 b 0
                  v.gvar_init with
              | none =>
                  have HS' := (store_init_data_list_iff m2 sgenv tgenv 0 b
                    v.gvar_init HWF MGE).mpr HT
                  rw [HS] at HS'
                  contradiction
              | some mt =>
                  have Hmt := store_init_data_list_same m2 ms mt sgenv tgenv
                    0 b v.gvar_init MGE HS HT
                  subst mt
                  simp [HS, HT]

private theorem alloc_global_same
    (m m' m'' : mem) (sgenv : GEnv.t.{0})
    (tgenv : Genv.t Clight.fundef Ctypes.type) (id : ident)
    (gd : globdef Clight.fundef Ctypes.type) (MGE : match_genv sgenv tgenv)
    (SM : MemI.alloc_global sgenv m gd = some m')
    (TM : Genv.alloc_global tgenv m (id, gd) = some m'') : m' = m'' := by
  cases gd with
  | Gfun f => exact Option.some.inj (SM.symm.trans TM)
  | Gvar v =>
      simp only [MemI.alloc_global] at SM
      simp only [Genv.alloc_global] at TM
      generalize Halloc : Mem.alloc m 0
        (init_data_list_size v.gvar_init) = mb at SM TM
      rcases mb with ⟨m1, b⟩
      cases Hzeros : store_zeros m1 b 0
          (init_data_list_size v.gvar_init) with
      | none => simp [Hzeros] at SM
      | some m2 =>
          cases HS : MemI.store_init_data_list sgenv m2 b 0
              v.gvar_init with
          | none => simp [Hzeros, HS] at SM
          | some ms =>
              cases HT : Genv.store_init_data_list tgenv m2 b 0
                  v.gvar_init with
              | none => simp [Hzeros, HT] at TM
              | some mt =>
                  have Hmt := store_init_data_list_same m2 ms mt sgenv tgenv
                    0 b v.gvar_init MGE HS HT
                  subst mt
                  simp [Hzeros, HS] at SM
                  simp [Hzeros, HT] at TM
                  exact Option.some.inj (SM.symm.trans TM)

private theorem alloc_globals_iff
    (m : mem) (sgenv : GEnv.t.{0})
    (tgenv : Genv.t Clight.fundef Ctypes.type)
    (defs : List (ident × globdef Clight.fundef Ctypes.type))
    (WF : (defs.map Prod.snd).all chk_gd = true)
    (MGE : match_genv sgenv tgenv) :
    MemI.alloc_globals sgenv m
        (defs.map fun (id, gd) =>
          (Clightdefs.string_of_ident id, gd↑)) = none ↔
      Genv.alloc_globals tgenv m defs = none := by
  induction defs generalizing m with
  | nil => rfl
  | cons hd defs ih =>
      rcases hd with ⟨id, gd⟩
      have HWF : chk_gd gd = true ∧ (defs.map Prod.snd).all chk_gd = true := by
        simpa only [List.map_cons, List.all_cons, Bool.and_eq_true] using WF
      simp only [List.map_cons, MemI.alloc_globals, Any.upcast_downcast,
        Genv.alloc_globals]
      cases HS : MemI.alloc_global sgenv m gd with
      | none =>
          have HT := (alloc_global_iff m sgenv tgenv id gd HWF.1 MGE).mp HS
          simp [HT]
      | some ms =>
          cases HT : Genv.alloc_global tgenv m (id, gd) with
          | none =>
              have HS' := (alloc_global_iff m sgenv tgenv id gd HWF.1 MGE).mpr HT
              rw [HS] at HS'
              contradiction
          | some mt =>
              have Hmt := alloc_global_same m ms mt sgenv tgenv id gd MGE HS HT
              subst mt
              simpa [HS, HT] using ih ms HWF.2

private theorem alloc_globals_same
    (m m' m'' : mem) (sgenv : GEnv.t.{0})
    (tgenv : Genv.t Clight.fundef Ctypes.type)
    (defs : List (ident × globdef Clight.fundef Ctypes.type))
    (WF : (defs.map Prod.snd).all chk_gd = true)
    (MGE : match_genv sgenv tgenv)
    (SM : MemI.alloc_globals sgenv m
      (defs.map fun (id, gd) =>
        (Clightdefs.string_of_ident id, gd↑)) = some m')
    (TM : Genv.alloc_globals tgenv m defs = some m'') : m' = m'' := by
  induction defs generalizing m m' m'' with
  | nil =>
      simp [MemI.alloc_globals, Genv.alloc_globals] at SM TM
      subst m'
      exact TM
  | cons hd defs ih =>
      rcases hd with ⟨id, gd⟩
      have HWF : chk_gd gd = true ∧ (defs.map Prod.snd).all chk_gd = true := by
        simpa only [List.map_cons, List.all_cons, Bool.and_eq_true] using WF
      simp only [List.map_cons, MemI.alloc_globals, Any.upcast_downcast] at SM
      simp only [Genv.alloc_globals] at TM
      cases HS : MemI.alloc_global sgenv m gd with
      | none => simp [HS] at SM
      | some ms =>
          cases HT : Genv.alloc_global tgenv m (id, gd) with
          | none => simp [HT] at TM
          | some mt =>
              have Hmt := alloc_global_same m ms mt sgenv tgenv id gd MGE HS HT
              subst mt
              simp [HS] at SM
              simp [HT] at TM
              exact ih ms m' m'' HWF.2 SM TM

@[rocq_alias load_mem_init_mem_iff]
theorem load_mem_init_mem_iff
    (m : mem) (sgenv : GEnv.t.{0})
    (tgenv : Genv.t Clight.fundef Ctypes.type) (p : Clight.program)
    (WF : (p.prog_defs.map Prod.snd).all chk_gd = true)
    (MGE : match_genv sgenv tgenv) :
    MemI.alloc_globals sgenv m (get_genv p) = none ↔
      Genv.alloc_globals tgenv m p.prog_defs = none := by
  simpa only [get_genv] using
    alloc_globals_iff m sgenv tgenv p.prog_defs WF MGE

@[rocq_alias load_mem_init_mem_same]
theorem load_mem_init_mem_same
    (m m' m'' : mem) (sgenv : GEnv.t.{0})
    (tgenv : Genv.t Clight.fundef Ctypes.type) (p : Clight.program)
    (WF : (p.prog_defs.map Prod.snd).all chk_gd = true)
    (MGE : match_genv sgenv tgenv)
    (SM : MemI.alloc_globals sgenv m (get_genv p) = some m')
    (TM : Genv.alloc_globals tgenv m p.prog_defs = some m'') : m' = m'' := by
  exact alloc_globals_same m m' m'' sgenv tgenv p.prog_defs WF MGE
    (by simpa only [get_genv] using SM) TM

private theorem store_aligned_of_some
    (chunk : memory_chunk) (m m' : mem) (b : block)
    (p : _root_.Int) (v : val)
    (STORE : Mem.store chunk m b p v = some m') : align_chunk chunk ∣ p := by
  unfold Mem.store at STORE
  split at STORE
  · exact (by assumption : Mem.valid_access m chunk b p Writable).2
  · contradiction

private theorem store_init_data_aligned
    (genv : GEnv.t.{0}) (m m' : mem) (b : block)
    (p : _root_.Int) (i : init_data)
    (STORE : MemI.store_init_data genv m b p i = some m') :
    Genv.init_data_alignment i ∣ p := by
  cases i with
  | Init_int8 n =>
      exact store_aligned_of_some Mint8unsigned m m' b p (Vint n) STORE
  | Init_int16 n =>
      exact store_aligned_of_some Mint16unsigned m m' b p (Vint n) STORE
  | Init_int32 n =>
      exact store_aligned_of_some Mint32 m m' b p (Vint n) STORE
  | Init_int64 n =>
      exact store_aligned_of_some Mint64 m m' b p (Vlong n) STORE
  | Init_float32 n =>
      exact store_aligned_of_some Mfloat32 m m' b p (Vsingle n) STORE
  | Init_float64 n =>
      exact store_aligned_of_some Mfloat64 m m' b p (Vfloat n) STORE
  | Init_space n => simp [Genv.init_data_alignment]
  | Init_addrof symb ofs =>
      simp only [MemI.store_init_data] at STORE
      cases Hfind : (CEnv.load_genvenv genv).id2blk
          (Clightdefs.string_of_ident symb) with
      | none => simp [Hfind] at STORE
      | some idx =>
          simp only [Hfind] at STORE
          simpa only [Genv.init_data_alignment, align_chunk_Mptr] using
            store_aligned_of_some Mptr m m' b p
              (Vptr (Pos.of_succ_nat idx) ofs) STORE

@[rocq_alias store_init_data_list_aligned]
theorem store_init_data_list_aligned
    (genv : GEnv.t.{0}) (m : mem) (b : block) (p : _root_.Int)
    (il : List init_data) (m' : mem)
    (STORE : MemI.store_init_data_list genv m b p il = some m') :
    Genv.init_data_list_aligned p il := by
  induction il generalizing m p with
  | nil => trivial
  | cons i il ih =>
      simp only [MemI.store_init_data_list] at STORE
      cases Hstore : MemI.store_init_data genv m b p i with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore, Option.bind_some] at STORE
          constructor
          · exact store_init_data_aligned genv m m1 b p i Hstore
          · exact ih m1 (p + init_data_size i) STORE

@[rocq_alias store_init_data_list_free_idents]
theorem store_init_data_list_free_idents
    (genv : GEnv.t.{0}) (m : mem) (b : block) (p : _root_.Int)
    (il : List init_data) (m' : mem)
    (STORE : MemI.store_init_data_list genv m b p il = some m') :
    ∀ symb ofs, Init_addrof symb ofs ∈ il →
      ∃ idx, (CEnv.load_genvenv genv).id2blk
        (Clightdefs.string_of_ident symb) = some idx := by
  induction il generalizing m p with
  | nil => simp
  | cons i il ih =>
      simp only [MemI.store_init_data_list] at STORE
      cases Hstore : MemI.store_init_data genv m b p i with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore, Option.bind_some] at STORE
          intro symb ofs Hin
          simp only [List.mem_cons] at Hin
          rcases Hin with Heq | Hin
          · subst i
            simp only [MemI.store_init_data] at Hstore
            cases Hfind : (CEnv.load_genvenv genv).id2blk
                (Clightdefs.string_of_ident symb) with
            | none => simp [Hfind] at Hstore
            | some idx => exact ⟨idx, rfl⟩
          · exact ih m1 (p + init_data_size i) STORE symb ofs Hin

private theorem store_init_data_perm_1
    (genv : GEnv.t.{0}) (m m' : mem) (b : block) (p : _root_.Int)
    (i : init_data) (STORE : MemI.store_init_data genv m b p i = some m')
    (b' : block) (q : _root_.Int) (k : perm_kind) (prm : permission)
    (PERM : Mem.perm m b' q k prm) : Mem.perm m' b' q k prm := by
  cases i with
  | Init_int8 n =>
      exact Mem.perm_store_1 Mint8unsigned m b p (Vint n) m' STORE
        b' q k prm PERM
  | Init_int16 n =>
      exact Mem.perm_store_1 Mint16unsigned m b p (Vint n) m' STORE
        b' q k prm PERM
  | Init_int32 n =>
      exact Mem.perm_store_1 Mint32 m b p (Vint n) m' STORE
        b' q k prm PERM
  | Init_int64 n =>
      exact Mem.perm_store_1 Mint64 m b p (Vlong n) m' STORE
        b' q k prm PERM
  | Init_float32 n =>
      exact Mem.perm_store_1 Mfloat32 m b p (Vsingle n) m' STORE
        b' q k prm PERM
  | Init_float64 n =>
      exact Mem.perm_store_1 Mfloat64 m b p (Vfloat n) m' STORE
        b' q k prm PERM
  | Init_space n =>
      simp only [MemI.store_init_data, Option.some.injEq] at STORE
      subst m'
      exact PERM
  | Init_addrof symb ofs =>
      simp only [MemI.store_init_data] at STORE
      cases Hfind : (CEnv.load_genvenv genv).id2blk
          (Clightdefs.string_of_ident symb) with
      | none => simp [Hfind] at STORE
      | some idx =>
          simp only [Hfind] at STORE
          exact Mem.perm_store_1 Mptr m b p
            (Vptr (Pos.of_succ_nat idx) ofs) m' STORE b' q k prm PERM

private theorem store_init_data_exists
    (genv : GEnv.t.{0}) (m : mem) (b : block) (p : _root_.Int)
    (i : init_data)
    (PERM : Mem.range_perm m b p (p + init_data_size i) Cur Writable)
    (ALIGN : Genv.init_data_alignment i ∣ p)
    (ADDR : ∀ symb ofs, i = Init_addrof symb ofs →
      ∃ idx, (CEnv.load_genvenv genv).id2blk
        (Clightdefs.string_of_ident symb) = some idx) :
    ∃ m', MemI.store_init_data genv m b p i = some m' := by
  have DFL (chunk : memory_chunk) (v : val)
      (HSIZE : init_data_size i = size_chunk chunk)
      (HALIGN : Genv.init_data_alignment i = align_chunk chunk) :
      ∃ m', Mem.store chunk m b p v = some m' := by
    have Hvalid : Mem.valid_access m chunk b p Writable := by
      constructor
      · rw [← HSIZE]
        exact PERM
      · rw [← HALIGN]
        exact ALIGN
    obtain ⟨m', Hstore⟩ := Mem.valid_access_store m chunk b p v Hvalid
    exact ⟨m', Hstore⟩
  cases i with
  | Init_int8 n =>
      simpa only [MemI.store_init_data] using
        DFL Mint8unsigned (Vint n) rfl rfl
  | Init_int16 n =>
      simpa only [MemI.store_init_data] using
        DFL Mint16unsigned (Vint n) rfl rfl
  | Init_int32 n =>
      simpa only [MemI.store_init_data] using DFL Mint32 (Vint n) rfl rfl
  | Init_int64 n =>
      simpa only [MemI.store_init_data] using DFL Mint64 (Vlong n) rfl rfl
  | Init_float32 n =>
      simpa only [MemI.store_init_data] using
        DFL Mfloat32 (Vsingle n) rfl rfl
  | Init_float64 n =>
      simpa only [MemI.store_init_data] using
        DFL Mfloat64 (Vfloat n) rfl rfl
  | Init_space n => exact ⟨m, rfl⟩
  | Init_addrof symb ofs =>
      obtain ⟨idx, Hfind⟩ := ADDR symb ofs rfl
      simpa only [MemI.store_init_data, Hfind] using
        DFL Mptr (Vptr (Pos.of_succ_nat idx) ofs)
          (by simpa only [init_data_size] using size_chunk_Mptr.symm)
          (by simpa only [Genv.init_data_alignment] using align_chunk_Mptr.symm)

@[rocq_alias store_init_data_list_exists]
theorem store_init_data_list_exists
    (genv : GEnv.t.{0}) (m : mem) (b : block) (p : _root_.Int)
    (il : List init_data)
    (PERM : Mem.range_perm m b p (p + init_data_list_size il) Cur Writable)
    (ALIGN : Genv.init_data_list_aligned p il)
    (ADDR : ∀ symb ofs, Init_addrof symb ofs ∈ il →
      ∃ idx, (CEnv.load_genvenv genv).id2blk
        (Clightdefs.string_of_ident symb) = some idx) :
    ∃ m', MemI.store_init_data_list genv m b p il = some m' := by
  induction il generalizing m p with
  | nil => exact ⟨m, rfl⟩
  | cons i il ih =>
      rcases ALIGN with ⟨Halign, Haligns⟩
      have Hhead : Mem.range_perm m b p (p + init_data_size i) Cur Writable := by
        intro ofs Hlo Hhi
        apply PERM ofs Hlo
        have Htail := init_data_list_size_pos il
        simp only [init_data_list_size] at PERM ⊢
        omega
      have Haddr : ∀ symb ofs, i = Init_addrof symb ofs →
          ∃ idx, (CEnv.load_genvenv genv).id2blk
            (Clightdefs.string_of_ident symb) = some idx := by
        intro symb ofs Heq
        apply ADDR symb ofs
        exact Heq ▸ List.mem_cons_self
      obtain ⟨m1, Hstore⟩ :=
        store_init_data_exists genv m b p i Hhead Halign Haddr
      have Htail : Mem.range_perm m1 b (p + init_data_size i)
          ((p + init_data_size i) + init_data_list_size il) Cur Writable := by
        intro ofs Hlo Hhi
        apply store_init_data_perm_1 genv m m1 b p i Hstore
        apply PERM ofs
        · have Hsize := init_data_size_pos i
          omega
        · simpa only [init_data_list_size, add_assoc] using Hhi
      have HaddrTail : ∀ symb ofs, Init_addrof symb ofs ∈ il →
          ∃ idx, (CEnv.load_genvenv genv).id2blk
            (Clightdefs.string_of_ident symb) = some idx := by
        intro symb ofs Hin
        exact ADDR symb ofs (List.mem_cons_of_mem i Hin)
      obtain ⟨m2, Hrec⟩ := ih m1 (p + init_data_size i)
        Htail Haligns HaddrTail
      refine ⟨m2, ?_⟩
      simp only [MemI.store_init_data_list, Hstore, Option.bind_some, Hrec]

private theorem store_init_data_list_perm_1
    (genv : GEnv.t.{0}) (m m' : mem) (b : block) (p : _root_.Int)
    (il : List init_data)
    (STORE : MemI.store_init_data_list genv m b p il = some m')
    (b' : block) (q : _root_.Int) (k : perm_kind) (prm : permission)
    (PERM : Mem.perm m b' q k prm) : Mem.perm m' b' q k prm := by
  induction il generalizing m p with
  | nil =>
      simp only [MemI.store_init_data_list, Option.some.injEq] at STORE
      subst m'
      exact PERM
  | cons i il ih =>
      simp only [MemI.store_init_data_list] at STORE
      cases Hstore : MemI.store_init_data genv m b p i with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore, Option.bind_some] at STORE
          exact ih m1 (p + init_data_size i) STORE
            (store_init_data_perm_1 genv m m1 b p i Hstore b' q k prm PERM)

@[rocq_alias alloc_global_exists]
theorem alloc_global_exists (genv : GEnv.t.{0}) :
    ∀ (m : mem) (idg : globdef Clight.fundef Ctypes.type),
      (match idg with
       | Gfun _ => True
       | Gvar v =>
           Genv.init_data_list_aligned 0 v.gvar_init ∧
           ∀ symb ofs, Init_addrof symb ofs ∈ v.gvar_init →
             ∃ idx, (CEnv.load_genvenv genv).id2blk
               (Clightdefs.string_of_ident symb) = some idx) →
      ∃ m', MemI.alloc_global genv m idg = some m' := by
  intro m idg COND
  cases idg with
  | Gfun f =>
      rcases Halloc : Mem.alloc m 0 1 with ⟨m1, b⟩
      have HR : Mem.range_perm m1 b 0 1 Cur Freeable := by
        intro ofs Hlo Hhi
        exact Mem.perm_alloc_2 m 0 1 m1 b Halloc ofs Cur ⟨Hlo, Hhi⟩
      simp only [MemI.alloc_global]
      rw [Halloc]
      refine ⟨Mem.dropPermMem m1 b 0 1 Nonempty HR, ?_⟩
      unfold Mem.drop_perm
      simp [HR]
  | Gvar v =>
      rcases COND with ⟨ALIGN, ADDR⟩
      rcases Halloc : Mem.alloc m 0 (init_data_list_size v.gvar_init) with
        ⟨m1, b⟩
      have P1 : Mem.range_perm m1 b 0
          (init_data_list_size v.gvar_init) Cur Freeable := by
        intro ofs Hlo Hhi
        exact Mem.perm_alloc_2 m 0 (init_data_list_size v.gvar_init)
          m1 b Halloc ofs Cur ⟨Hlo, Hhi⟩
      have P1W : Mem.range_perm m1 b 0
          (0 + init_data_list_size v.gvar_init) Cur Writable := by
        apply Mem.range_perm_implies m1 b 0
          (0 + init_data_list_size v.gvar_init) Cur Freeable Writable
        · simpa only [zero_add] using P1
        · exact perm_F_any Writable
      obtain ⟨m2, Hzeros⟩ := Genv.store_zeros_exists m1 b 0
        (init_data_list_size v.gvar_init) P1W
      have P2 : Mem.range_perm m2 b 0
          (init_data_list_size v.gvar_init) Cur Freeable := by
        intro ofs Hlo Hhi
        exact (Genv.store_zeros_perm Cur Freeable b ofs m1 b 0
          (init_data_list_size v.gvar_init) m2 Hzeros).mp (P1 ofs Hlo Hhi)
      have P2W : Mem.range_perm m2 b 0
          (0 + init_data_list_size v.gvar_init) Cur Writable := by
        apply Mem.range_perm_implies m2 b 0
          (0 + init_data_list_size v.gvar_init) Cur Freeable Writable
        · simpa only [zero_add] using P2
        · exact perm_F_any Writable
      obtain ⟨m3, Hinit⟩ := store_init_data_list_exists genv m2 b 0
        v.gvar_init P2W ALIGN ADDR
      have P3 : Mem.range_perm m3 b 0
          (init_data_list_size v.gvar_init) Cur Freeable := by
        intro ofs Hlo Hhi
        exact store_init_data_list_perm_1 genv m2 m3 b 0 v.gvar_init
          Hinit b ofs Cur Freeable (P2 ofs Hlo Hhi)
      simp only [MemI.alloc_global]
      rw [Halloc]
      simp only [Hzeros, Option.bind_some, Hinit]
      refine ⟨Mem.dropPermMem m3 b 0 (init_data_list_size v.gvar_init)
        (Genv.perm_globvar v) P3, ?_⟩
      unfold Mem.drop_perm
      simp [P3]

private theorem downcast_global_condition
    (genv : GEnv.t.{0}) (t : Any.t.{0})
    (gd : globdef Clight.fundef Ctypes.type)
    (Hdown : Any.downcast (T := globdef Clight.fundef Ctypes.type) t = some gd)
    (COND : ∀ (v : globvar Ctypes.type),
      Any.downcast (T := globdef Clight.fundef Ctypes.type) t = some (Gvar v) →
        Genv.init_data_list_aligned 0 v.gvar_init ∧
        ∀ symb ofs, Init_addrof symb ofs ∈ v.gvar_init →
          ∃ idx, (CEnv.load_genvenv genv).id2blk
            (Clightdefs.string_of_ident symb) = some idx) :
    match gd with
    | Gfun _ => True
    | Gvar v =>
        Genv.init_data_list_aligned 0 v.gvar_init ∧
        ∀ symb ofs, Init_addrof symb ofs ∈ v.gvar_init →
          ∃ idx, (CEnv.load_genvenv genv).id2blk
            (Clightdefs.string_of_ident symb) = some idx := by
  cases gd with
  | Gfun f => trivial
  | Gvar v => exact COND v Hdown

private theorem alloc_globals_source_exists
    (genv current : GEnv.t.{0}) (m : mem)
    (COND : ∀ id v,
      (id, (Gvar (F := Clight.fundef) (V := Ctypes.type) v)↑) ∈ current →
        Genv.init_data_list_aligned 0 v.gvar_init ∧
        ∀ symb ofs, Init_addrof symb ofs ∈ v.gvar_init →
          ∃ idx, (CEnv.load_genvenv genv).id2blk
            (Clightdefs.string_of_ident symb) = some idx) :
    ∃ m', MemI.alloc_globals genv m current = some m' := by
  induction current generalizing m with
  | nil => exact ⟨m, rfl⟩
  | cons hd current ih =>
      rcases hd with ⟨id, t⟩
      cases Hdown : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) t with
      | none =>
          rcases Halloc : Mem.alloc m 0 0 with ⟨m1, b⟩
          have Hcond : ∀ id v,
              (id, (Gvar (F := Clight.fundef) (V := Ctypes.type) v)↑) ∈ current →
                Genv.init_data_list_aligned 0 v.gvar_init ∧
                ∀ symb ofs, Init_addrof symb ofs ∈ v.gvar_init →
                  ∃ idx, (CEnv.load_genvenv genv).id2blk
                    (Clightdefs.string_of_ident symb) = some idx := by
            intro id' v Hin
            exact COND id' v (List.mem_cons_of_mem (id, t) Hin)
          obtain ⟨m2, Hrec⟩ := ih m1 Hcond
          refine ⟨m2, ?_⟩
          simp only [MemI.alloc_globals, Hdown, Halloc, Hrec]
      | some gd =>
          have Hcond : ∀ id v,
              (id, (Gvar (F := Clight.fundef) (V := Ctypes.type) v)↑) ∈ current →
                Genv.init_data_list_aligned 0 v.gvar_init ∧
                ∀ symb ofs, Init_addrof symb ofs ∈ v.gvar_init →
                  ∃ idx, (CEnv.load_genvenv genv).id2blk
                    (Clightdefs.string_of_ident symb) = some idx := by
            intro id' v Hin
            exact COND id' v (List.mem_cons_of_mem (id, t) Hin)
          cases gd with
          | Gfun f =>
              obtain ⟨m1, Halloc⟩ :=
                alloc_global_exists genv m (Gfun f) (by trivial)
              obtain ⟨m2, Hrec⟩ := ih m1 Hcond
              refine ⟨m2, ?_⟩
              simp only [MemI.alloc_globals, Hdown, Halloc, Option.bind_some, Hrec]
          | Gvar v =>
              have Hdownv : Any.downcast
                  (T := globdef Clight.fundef Ctypes.type) t = some (Gvar v) := Hdown
              have Hup := Any.downcast_upcast (Gvar v) t Hdownv
              have Hv := COND id v (List.mem_cons.mpr
                (Or.inl (congrArg (fun x => (id, x)) Hup)))
              obtain ⟨m1, Halloc⟩ := alloc_global_exists genv m (Gvar v) Hv
              obtain ⟨m2, Hrec⟩ := ih m1 Hcond
              refine ⟨m2, ?_⟩
              simp only [MemI.alloc_globals, Hdown, Halloc, Option.bind_some, Hrec]

@[rocq_alias load_mem_exists]
theorem load_mem_exists (genv : GEnv.t.{0})
    (COND : ∀ id v,
      (id, (Gvar (F := Clight.fundef) (V := Ctypes.type) v)↑) ∈ genv →
        Genv.init_data_list_aligned 0 v.gvar_init ∧
        ∀ symb ofs, Init_addrof symb ofs ∈ v.gvar_init →
          ∃ idx, (CEnv.load_genvenv genv).id2blk
            (Clightdefs.string_of_ident symb) = some idx) :
    ∃ m, MemI.load_mem genv = some m := by
  unfold MemI.load_mem
  exact alloc_globals_source_exists genv genv Mem.empty COND

private theorem alloc_globals_source_inversion
    (genv current : GEnv.t.{0}) (m m' : mem)
    (SUCC : MemI.alloc_globals genv m current = some m') :
    ∀ id v,
      (id, (Gvar (F := Clight.fundef) (V := Ctypes.type) v)↑) ∈ current →
        Genv.init_data_list_aligned 0 v.gvar_init ∧
        ∀ symb ofs, Init_addrof symb ofs ∈ v.gvar_init →
          ∃ idx, (CEnv.load_genvenv genv).id2blk
            (Clightdefs.string_of_ident symb) = some idx := by
  induction current generalizing m m' with
  | nil => simp
  | cons hd current ih =>
      rcases hd with ⟨name, t⟩
      intro id v Hin
      simp only [List.mem_cons] at Hin
      cases Hdown : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) t with
      | none =>
          simp only [MemI.alloc_globals, Hdown] at SUCC
          rcases Halloc : Mem.alloc m 0 0 with ⟨m1, b⟩
          simp only [Halloc] at SUCC
          rcases Hin with Heq | Hin
          · injection Heq with _ Ht
            have Hsome : Any.downcast
                (T := globdef Clight.fundef Ctypes.type) t = some (Gvar v) := by
              rw [← Ht]
              exact Any.upcast_downcast (Gvar v)
            rw [Hdown] at Hsome
            contradiction
          · exact ih m1 m' SUCC id v Hin
      | some gd =>
          simp only [MemI.alloc_globals, Hdown] at SUCC
          cases Halloc : MemI.alloc_global genv m gd with
          | none => simp [Halloc] at SUCC
          | some m1 =>
              simp only [Halloc, Option.bind_some] at SUCC
              rcases Hin with Heq | Hin
              · injection Heq with _ Ht
                have Hsome : Any.downcast
                    (T := globdef Clight.fundef Ctypes.type) t = some (Gvar v) := by
                  rw [← Ht]
                  exact Any.upcast_downcast (Gvar v)
                rw [Hdown] at Hsome
                injection Hsome with Hgd
                subst gd
                simp only [MemI.alloc_global] at Halloc
                generalize Hmemalloc : Mem.alloc m 0
                  (init_data_list_size v.gvar_init) = mb at Halloc
                rcases mb with ⟨ma, b⟩
                cases Hzeros : store_zeros ma b 0
                    (init_data_list_size v.gvar_init) with
                | none => simp [Hzeros] at Halloc
                | some mz =>
                    cases Hinit : MemI.store_init_data_list genv mz b 0
                        v.gvar_init with
                    | none => simp [Hzeros, Hinit] at Halloc
                    | some mi =>
                        exact ⟨store_init_data_list_aligned genv mz b 0
                          v.gvar_init mi Hinit,
                          store_init_data_list_free_idents genv mz b 0
                            v.gvar_init mi Hinit⟩
              · exact ih m1 m' SUCC id v Hin

@[rocq_alias load_mem_inversion]
theorem load_mem_inversion (genv : GEnv.t.{0}) (m : mem)
    (SUCC : MemI.load_mem genv = some m) :
    ∀ id v,
      (id, (Gvar (F := Clight.fundef) (V := Ctypes.type) v)↑) ∈ genv →
        Genv.init_data_list_aligned 0 v.gvar_init ∧
        ∀ symb ofs, Init_addrof symb ofs ∈ v.gvar_init →
          ∃ idx, (CEnv.load_genvenv genv).id2blk
            (Clightdefs.string_of_ident symb) = some idx := by
  unfold MemI.load_mem at SUCC
  exact alloc_globals_source_inversion genv genv Mem.empty m SUCC

@[rocq_alias get_ce_match]
theorem get_ce_match (prog : Clight.program) :
    match_cenv (get_ce prog) (Clight.globalenv prog).genv_cenv := by
  apply match_cenv.match_cenv_intro
  intro i co
  change (i, co) ∈ PTree.elements prog.prog_comp_env ↔
    alist_find i (PTree.elements prog.prog_comp_env) = some co
  constructor
  · intro Hin
    exact alist_find_some_iff i (PTree.elements prog.prog_comp_env) co
      (PTree.elements_keys_norepet prog.prog_comp_env) Hin
  · intro Hfind
    exact alist_find_some i (PTree.elements prog.prog_comp_env) co Hfind

theorem get_fnsems_find_inv_mode (mode : FailureMode.t) {«Σ» : GRA.{1}} (key : fname)
    (defs : List (ident × globdef Clight.fundef Ctypes.type)) :
    (∃ ident f,
      key = fname.funid (Clightdefs.string_of_ident ident) ∧
      (ident, Gfun (Ctypes.fundef.Internal f)) ∈ defs) ∨
    (∀ publics ce genv,
      PartialMap.get? (get_fnsems_mode mode («Σ» := «Σ») ce genv publics defs) key = none) := by
  induction defs with
  | nil =>
      right
      intro publics ce genv
      simp [get_fnsems_mode, Iris.Std.lookup_empty]
  | cons hd defs ih =>
      rcases hd with ⟨ident, gd⟩
      rcases ih with Hin | Hnone
      · left
        obtain ⟨ident', f, Hkey, Hmem⟩ := Hin
        exact ⟨ident', f, Hkey, List.mem_cons_of_mem (ident, gd) Hmem⟩
      · cases gd with
        | Gvar v =>
            right
            intro publics ce genv
            simpa only [get_fnsems_mode] using Hnone publics ce genv
        | Gfun fd =>
            cases fd with
            | External ef args res cc =>
                right
                intro publics ce genv
                simpa only [get_fnsems_mode] using Hnone publics ce genv
            | Internal f =>
                cases key with
                | entry =>
                    right
                    intro publics ce genv
                    simp only [get_fnsems_mode]
                    rw [Iris.Std.lookup_insert_ne]
                    · exact Hnone publics ce genv
                    · intro Heq
                      cases Heq
                | funid fn =>
                    by_cases Heq : Clightdefs.string_of_ident ident = fn
                    · left
                      subst fn
                      exact ⟨ident, f, rfl, List.mem_cons_self⟩
                    · right
                      intro publics ce genv
                      simp only [get_fnsems_mode]
                      rw [Iris.Std.lookup_insert_ne]
                      · exact Hnone publics ce genv
                      · intro Hfn
                        injection Hfn with Hstr
                        exact Heq Hstr

theorem get_fnsems_find_mode (mode : FailureMode.t) {«Σ» : GRA.{1}}
    (ident : ident) (f : Clight.function)
    (defs : List (ClightPlus.ident × globdef Clight.fundef Ctypes.type))
    (publics : List String) (ce : cp_cenv) (genv : GEnv.t.{0})
    (NOD : (defs.map Prod.fst).Nodup)
    (CHK : (defs.map Prod.fst).all chk_ident = true)
    (IN : (ident, Gfun (Ctypes.fundef.Internal f)) ∈ defs) :
    PartialMap.get? (get_fnsems_mode mode («Σ» := «Σ») ce genv publics defs)
        (fname.funid (Clightdefs.string_of_ident ident)) =
      some (some
        (msk_real (msk_scp [] msk_true),
          (none,
            FailureMode.cfun mode (E := crisE.{0} «Σ») (fntyp (List val) val)
              (Variadic.interp_function genv ce publics f mode)))) := by
  induction defs with
  | nil => simp at IN
  | cons hd defs ih =>
      rcases hd with ⟨id, gd⟩
      rw [List.map_cons, List.nodup_cons] at NOD
      have HCHK : chk_ident id = true ∧
          (defs.map Prod.fst).all chk_ident = true := by
        simpa only [List.map_cons, List.all_cons, Bool.and_eq_true] using CHK
      simp only [List.mem_cons] at IN
      rcases IN with Heq | Hin
      · cases Heq
        simp only [get_fnsems_mode, Iris.Std.lookup_insert]
      · have IH := ih NOD.2 HCHK.2 Hin
        cases gd with
        | Gvar v => simpa only [get_fnsems_mode] using IH
        | Gfun fd =>
            cases fd with
            | External ef args res cc => simpa only [get_fnsems_mode] using IH
            | Internal f' =>
                have Hidmem : ident ∈ defs.map Prod.fst :=
                  List.mem_map_of_mem (f := Prod.fst) Hin
                have HidentChk : chk_ident ident = true :=
                  (List.all_eq_true.mp HCHK.2) ident Hidmem
                have Hne : fname.funid (Clightdefs.string_of_ident id) ≠
                    fname.funid (Clightdefs.string_of_ident ident) := by
                  intro Hfn
                  injection Hfn with Hstr
                  have Hid : id = ident := by
                    calc
                      id = Clightdefs.ident_of_string
                          (Clightdefs.string_of_ident id) :=
                        chk_ident_regular id HCHK.1
                      _ = Clightdefs.ident_of_string
                          (Clightdefs.string_of_ident ident) := by rw [Hstr]
                      _ = ident := (chk_ident_regular ident HidentChk).symm
                  apply NOD.1
                  rw [Hid]
                  exact Hidmem
                simp only [get_fnsems_mode]
                rw [Iris.Std.lookup_insert_ne Hne]
                exact IH

set_option smartUnfolding false in
@[rocq_alias get_fnsems_find_inv]
theorem get_fnsems_find_inv {«Σ» : GRA.{1}} (key : fname)
    (defs : List (ident × globdef Clight.fundef Ctypes.type)) :
    (∃ ident f,
      key = fname.funid (Clightdefs.string_of_ident ident) ∧
      (ident, Gfun (Ctypes.fundef.Internal f)) ∈ defs) ∨
    (∀ publics ce genv,
      PartialMap.get? (get_fnsems («Σ» := «Σ») ce genv publics defs) key = none) := by
  exact get_fnsems_find_inv_mode .U key defs

set_option smartUnfolding false in
@[rocq_alias get_fnsems_find]
theorem get_fnsems_find {«Σ» : GRA.{1}}
    (ident : ident) (f : Clight.function)
    (defs : List (ClightPlus.ident × globdef Clight.fundef Ctypes.type))
    (publics : List String) (ce : cp_cenv) (genv : GEnv.t.{0})
    (NOD : (defs.map Prod.fst).Nodup)
    (CHK : (defs.map Prod.fst).all chk_ident = true)
    (IN : (ident, Gfun (Ctypes.fundef.Internal f)) ∈ defs) :
    PartialMap.get? (get_fnsems («Σ» := «Σ») ce genv publics defs)
        (fname.funid (Clightdefs.string_of_ident ident)) =
      some (some
        (msk_real (msk_scp [] msk_true),
          (none,
            cfunU (E := crisE.{0} «Σ») (fntyp (List val) val)
              (Variadic.interp_function genv ce publics f .U)))) := by
  exact get_fnsems_find_mode .U ident f defs publics ce genv NOD CHK IN

@[rocq_alias funsem_filter]
def funsem_filter
    (gdef : ident × globdef Clight.fundef Ctypes.type) : Bool :=
  match gdef with
  | (_, Gfun (Ctypes.fundef.Internal _)) => true
  | (_, Gvar _) => false
  | _ => false

@[rocq_alias get_fs]
def get_fs
    (defs : List (ident × globdef Clight.fundef Ctypes.type)) : List String :=
  let sk := defs.filter funsem_filter
  sk.map (Clightdefs.string_of_ident ∘ Prod.fst)

private theorem get_fs_cons_internal (id : ident) (f : Clight.function)
    (l : List (ident × globdef Clight.fundef Ctypes.type)) :
    get_fs ((id, Gfun (Ctypes.fundef.Internal f)) :: l) =
      Clightdefs.string_of_ident id :: get_fs l := by
  unfold get_fs
  simp only [List.filter_cons, funsem_filter]
  rw [if_pos True.intro]
  rfl

@[rocq_alias get_fs_internal]
theorem get_fs_internal
    (l : List (ident × globdef Clight.fundef Ctypes.type)) (a : String)
    (CHK : (l.map Prod.fst).all chk_ident = true) :
    a ∈ get_fs l ↔
      ∃ f, (Clightdefs.ident_of_string a,
        Gfun (Ctypes.fundef.Internal f)) ∈ l := by
  induction l with
  | nil => simp [get_fs]
  | cons hd l ih =>
      rcases hd with ⟨id, gd⟩
      have HCHK : chk_ident id = true ∧
          (l.map Prod.fst).all chk_ident = true := by
        simpa only [List.map_cons, List.all_cons, Bool.and_eq_true] using CHK
      cases gd with
      | Gvar v =>
          change a ∈ get_fs l ↔
            ∃ f, (Clightdefs.ident_of_string a,
              Gfun (Ctypes.fundef.Internal f)) ∈
                (id, Gvar v) :: l
          constructor
          · intro Hin
            obtain ⟨f, Hin⟩ := (ih HCHK.2).mp Hin
            exact Exists.intro f (List.mem_cons_of_mem _ Hin)
          · rintro ⟨f, Hin⟩
            rw [List.mem_cons] at Hin
            rcases Hin with Heq | Hin
            · injection Heq with _ Hgd
              cases Hgd
            · exact (ih HCHK.2).mpr ⟨f, Hin⟩
      | Gfun fd =>
          cases fd with
          | External ef args res cc =>
              change a ∈ get_fs l ↔
                ∃ f, (Clightdefs.ident_of_string a,
                  Gfun (Ctypes.fundef.Internal f)) ∈
                    (id, Gfun (Ctypes.fundef.External ef args res cc)) :: l
              constructor
              · intro Hin
                obtain ⟨f, Hin⟩ := (ih HCHK.2).mp Hin
                exact Exists.intro f (List.mem_cons_of_mem _ Hin)
              · rintro ⟨f, Hin⟩
                rw [List.mem_cons] at Hin
                rcases Hin with Heq | Hin
                · injection Heq with _ Hgd
                  cases Hgd
                · exact (ih HCHK.2).mpr ⟨f, Hin⟩
          | Internal f =>
              have Hreg :
                  id = Clightdefs.ident_of_string
                    (Clightdefs.string_of_ident id) :=
                chk_ident_regular id HCHK.1
              have Hiff :
                  Clightdefs.ident_of_string a = id ↔
                    a = Clightdefs.string_of_ident id := by
                constructor
                · intro Heq
                  apply Clightdefs.ident_of_string_injective
                  exact Heq.trans Hreg
                · intro Heq
                  rw [Heq]
                  exact Hreg.symm
              simp only [get_fs, List.filter_cons, funsem_filter,
                List.mem_cons]
              rw [if_pos True.intro]
              simp only [List.map_cons, Function.comp_apply, List.mem_cons]
              have IH :
                  a ∈ List.map (Clightdefs.string_of_ident ∘ Prod.fst)
                      (List.filter funsem_filter l) ↔
                    ∃ f, (Clightdefs.ident_of_string a,
                      Gfun (Ctypes.fundef.Internal f)) ∈ l := by
                simpa only [get_fs] using ih HCHK.2
              rw [IH]
              constructor
              · intro Hin
                rcases Hin with Heq | Hin
                · have Hpair :
                      (Clightdefs.ident_of_string a,
                        Gfun (V := Ctypes.type) (Ctypes.fundef.Internal f)) =
                      (id, Gfun (V := Ctypes.type)
                        (Ctypes.fundef.Internal f)) :=
                    Prod.ext (Hiff.mpr Heq) rfl
                  exact Exists.intro f (Or.inl Hpair)
                · obtain ⟨f', Hin⟩ := Hin
                  exact Exists.intro f' (Or.inr Hin)
              · rintro ⟨f', Hin⟩
                rcases Hin with Hin | Hin
                · injection Hin with Hid Hf
                  exact Or.inl (Hiff.mp Hid)
                · exact Or.inr (Exists.intro f' Hin)

@[rocq_alias get_fnsems_find_in]
theorem get_fnsems_find_in {«Σ» : GRA.{1}}
    (fn : String) (fd : Option (fnsem_type.{0} «Σ»))
    (defs : List (ident × globdef Clight.fundef Ctypes.type))
    (publics : List String) (ce : cp_cenv) (genv : GEnv.t.{0})
    (FIND : PartialMap.get?
      (get_fnsems («Σ» := «Σ») ce genv publics defs) (fname.funid fn) =
        some fd) :
    fn ∈ get_fs defs := by
  induction defs with
  | nil =>
      simp only [get_fnsems, Iris.Std.lookup_empty] at FIND
      contradiction
  | cons hd defs ih =>
      rcases hd with ⟨id, gd⟩
      cases gd with
      | Gvar v =>
          change fn ∈ get_fs defs
          apply ih
          simpa only [get_fnsems] using FIND
      | Gfun fdef =>
          cases fdef with
          | External ef args res cc =>
              change fn ∈ get_fs defs
              apply ih
              simpa only [get_fnsems] using FIND
          | Internal f =>
              rw [get_fs_cons_internal]
              by_cases Heq : Clightdefs.string_of_ident id = fn
              · exact List.mem_cons.mpr (Or.inl Heq.symm)
              · apply List.mem_cons_of_mem
                apply ih
                have Hne : fname.funid (Clightdefs.string_of_ident id) ≠
                    fname.funid fn := by
                  intro Hfn
                  injection Hfn with Hstr
                  exact Heq Hstr
                simpa only [get_fnsems, Iris.Std.lookup_insert_ne Hne] using FIND

@[rocq_alias get_fnsems_get_fs]
theorem get_fnsems_get_fs {«Σ» : GRA.{1}}
    (l : List (ident × globdef Clight.fundef Ctypes.type))
    (ce : cp_cenv) (genv : GEnv.t.{0}) («public» : List String) :
    Iris.Std.FinMapDom.dom
        (get_fnsems («Σ» := «Σ») ce genv «public» l) =
      fun key => key ∈ (get_fs l).map fname.funid := by
  induction l with
  | nil =>
      rw [get_fnsems, Iris.Std.dom_empty]
      funext key
      apply propext
      simp [get_fs]
  | cons hd l ih =>
      rcases hd with ⟨id, gd⟩
      cases gd with
      | Gvar v =>
          change Iris.Std.FinMapDom.dom
              (get_fnsems («Σ» := «Σ») ce genv «public» l) =
            fun key => key ∈ (get_fs l).map fname.funid
          exact ih
      | Gfun fdef =>
          cases fdef with
          | External ef args res cc =>
              change Iris.Std.FinMapDom.dom
                  (get_fnsems («Σ» := «Σ») ce genv «public» l) =
                fun key => key ∈ (get_fs l).map fname.funid
              exact ih
          | Internal f =>
              simp only [get_fnsems]
              rw [Iris.Std.dom_insert, get_fs_cons_internal,
                List.map_cons, ih]
              funext key
              apply propext
              simp only [List.mem_cons]
              constructor
              · rintro (Heq | Hin)
                · exact Or.inl Heq.symm
                · exact Or.inr Hin
              · rintro (Heq | Hin)
                · exact Or.inl Heq.symm
                · exact Or.inr Hin

end

end ClightPlus
