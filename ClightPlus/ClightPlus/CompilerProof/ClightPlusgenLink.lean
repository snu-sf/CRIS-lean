/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompilerProof.ClightPlusStateSim
public import ClightPlus.CompilerProof.ClightPlusInitProof
public import ClightPlus.ProofMode.CProofMode
public import ClightPlus.ProofMode.ClightInit
public import ClightPlus.Mem.ClightPlusMemI
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Separate-compilation linking for Clight+ generation

Lean port of `compiler_proof/ClightPlusgenLink.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Std
open Ctypes Clight
open Lean Elab Tactic Meta
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace nlist_scope

declare_syntax_cat nlistElems
syntax term : nlistElems
syntax term ";" nlistElems : nlistElems
scoped syntax:max "$[" nlistElems "]" : term

macro_rules
  | `($[ $x:term ]) => `(Coqlib.nbase $x)
  | `($[ $x:term ; $xs:nlistElems ]) =>
      `(Coqlib.ncons $x $[ $xs ])

end nlist_scope

open scoped nlist_scope

@[rocq_alias nlist2list]
def nlist2list {A : Type} : Coqlib.nlist A → List A
  | .nbase a => [a]
  | .ncons a tail => a :: nlist2list tail

@[rocq_alias unfold_link_list]
theorem unfold_link_list {A : Type} [Linker A] (srcs : Coqlib.nlist A) :
    link_list srcs =
      match srcs with
      | $[a] => some a
      | .ncons a tail =>
          match link_list tail with
          | some b => link a b
          | none => none := by
  cases srcs with
  | nbase => rfl
  | ncons a tail =>
      simp only [link_list]
      cases link_list tail <;> rfl

set_option allowUnsafeReducibility true in
attribute [local reducible]
  Ctypes.Linker_program Ctypes.Linker_fundef Ctypes.Linker_types
  Linker_prog Linker_def Linker_fundef Linker_vardef Linker_varinit

private theorem clight_link_ast
    {F : Type} (src1 src2 srcall : Ctypes.program F)
    (CLINK : link src1 src2 = some srcall) :
    ∃ p,
      link (Ctypes.program_of_program src1)
          (Ctypes.program_of_program src2) = some p ∧
      srcall.prog_defs = p.prog_defs ∧
      srcall.prog_public = p.prog_public ∧
      srcall.prog_main = p.prog_main := by
  change Ctypes.link_program src1 src2 = some srcall at CLINK
  unfold Ctypes.link_program at CLINK
  split at CLINK
  next => contradiction
  next p HAST =>
    split at CLINK
    next => contradiction
    next types HTYPES =>
      split at CLINK
      next => contradiction
      next env HENV =>
        simp only [Option.some.injEq] at CLINK
        subst srcall
        exact ⟨p, HAST, rfl, rfl, rfl⟩

private theorem link_varinit_either
    (i1 i2 i : List init_data) (H : link i1 i2 = some i) :
    i = i1 ∨ i = i2 := by
  change link_varinit i1 i2 = some i at H
  cases C1 : classify_init i1 <;>
    cases C2 : classify_init i2 <;>
    simp_all [link_varinit]

private theorem link_vardef_either
    (v1 v2 v : globvar Ctypes.type) (H : link v1 v2 = some v) :
    v = v1 ∨ v = v2 := by
  rcases v1 with ⟨info1, init1, ro1, vo1⟩
  rcases v2 with ⟨info2, init2, ro2, vo2⟩
  change link_vardef _ _ = some v at H
  unfold link_vardef at H
  cases Hinfo : link info1 info2 with
  | none => simp [Hinfo] at H
  | some info =>
      have Hinfo' : info1 = info2 ∧ info = info1 := by
        change (if info1 = info2 then some info1 else none) = some info at Hinfo
        by_cases Heq : info1 = info2 <;> simp_all
      rcases Hinfo' with ⟨rfl, rfl⟩
      cases Hinit : link init1 init2 with
      | none => simp [Hinfo, Hinit] at H
      | some init =>
          by_cases Hflags : ro1 = ro2 ∧ vo1 = vo2
          · rcases Hflags with ⟨rfl, rfl⟩
            simp [Hinfo, Hinit] at H
            subst v
            rcases link_varinit_either init1 init2 init Hinit with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          · simp [Hinfo, Hinit, Hflags] at H

private theorem chk_public_eq_ok_iff (ids : List ident) :
    chk_public ids = Errors.OK () ↔ ids.all chk_ident = true := by
  unfold chk_public
  constructor
  · intro H
    split at H
    next Hall => exact Hall
    next => contradiction
  · intro Hall
    rw [ite_eq_left Hall]

private theorem chk_genv_eq_ok_iff
    (defs : List (ident × globdef Clight.fundef Ctypes.type)) :
    chk_genv defs = Errors.OK () ↔
      (defs.map Prod.fst).all chk_ident = true ∧
      (defs.map Prod.fst).Nodup ∧
      (defs.map Prod.snd).all chk_gd = true := by
  constructor
  · intro H
    unfold chk_genv at H
    split at H
    next Hident =>
      split at H
      next Hnodup =>
        split at H
        next Hgd => exact ⟨Hident, Hnodup, Hgd⟩
        next => contradiction
      next => contradiction
    next => contradiction
  · rintro ⟨Hident, Hnodup, Hgd⟩
    unfold chk_genv
    rw [ite_eq_left Hident, ite_eq_left Hnodup, ite_eq_left Hgd]

private theorem chk_prog_eq_ok_iff (prog : Clight.program) :
    chk_prog prog = Errors.OK () ↔
      chk_ident prog.prog_main = true ∧
      (prog.prog_defs.map Prod.fst).all chk_ident = true ∧
      (prog.prog_defs.map Prod.fst).Nodup ∧
      (prog.prog_defs.map Prod.snd).all chk_gd = true ∧
      prog.prog_public.all chk_ident = true := by
  constructor
  · intro H
    unfold chk_prog at H
    split at H
    next Hmain =>
      split at H
      next u Hgenv =>
        split at H
        next v Hpublic =>
          have HG := (chk_genv_eq_ok_iff prog.prog_defs).mp Hgenv
          have HP := (chk_public_eq_ok_iff prog.prog_public).mp Hpublic
          exact ⟨Hmain, HG.1, HG.2.1, HG.2.2, HP⟩
        next => contradiction
      next => contradiction
    next => contradiction
  · rintro ⟨Hmain, Hident, Hnodup, Hgd, Hpublic⟩
    have HG : chk_genv prog.prog_defs = Errors.OK () :=
      (chk_genv_eq_ok_iff prog.prog_defs).mpr ⟨Hident, Hnodup, Hgd⟩
    have HP : chk_public prog.prog_public = Errors.OK () :=
      (chk_public_eq_ok_iff prog.prog_public).mpr Hpublic
    unfold chk_prog
    rw [ite_eq_left Hmain, HG, HP]

namespace LinkLib

@[rocq_alias LinkLib.link_glob]
theorem link_glob
    (g1 g2 g : globdef Clight.fundef Ctypes.type)
    (LINK : link g1 g2 = some g) :
    g = g1 ∨ g = g2 := by
  change link_def g1 g2 = some g at LINK
  cases g1 with
  | Gfun f1 =>
      cases g2 with
      | Gvar v2 => simp [link_def] at LINK
      | Gfun f2 =>
          simp [link_def] at LINK
          rcases LINK with ⟨f, Hf, rfl⟩
          rcases Ctypes.link_fundef_either _ f1 f2 f Hf with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
  | Gvar v1 =>
      cases g2 with
      | Gfun f2 => simp [link_def] at LINK
      | Gvar v2 =>
          simp [link_def] at LINK
          rcases LINK with ⟨v, Hv, rfl⟩
          rcases link_vardef_either v1 v2 v Hv with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl

private theorem linked_def_origin
    (src1 src2 srcall : Clight.program)
    (CLINK : link src1 src2 = some srcall)
    (id : ident) (gd : globdef Clight.fundef Ctypes.type)
    (IN : (id, gd) ∈ srcall.prog_defs) :
    (id, gd) ∈ src1.prog_defs ∨ (id, gd) ∈ src2.prog_defs := by
  rcases clight_link_ast src1 src2 srcall CLINK with
    ⟨p, HAST, Hdefs, _, _⟩
  change link_prog _ _ = some p at HAST
  have HP := (link_prog_inv _ _ _ HAST).2.2
  rw [Hdefs, HP] at IN
  have Hget := PTree.elements_complete _ _ _ IN
  rw [PTree.gcombine link_prog_merge (by rfl)] at Hget
  cases H1 : PTree.get id
      (prog_defmap (Ctypes.program_of_program src1)) with
  | none =>
      rw [H1] at Hget
      cases H2 : PTree.get id
          (prog_defmap (Ctypes.program_of_program src2)) with
      | none =>
          rw [H2] at Hget
          simp [link_prog_merge] at Hget
      | some gd2 =>
          rw [H2] at Hget
          simp only [link_prog_merge, Option.some.injEq] at Hget
          subst gd2
          exact Or.inr (PTree_Properties.in_of_list _ _ _ H2)
  | some gd1 =>
      rw [H1] at Hget
      cases H2 : PTree.get id
          (prog_defmap (Ctypes.program_of_program src2)) with
      | none =>
          rw [H2] at Hget
          simp only [link_prog_merge, Option.some.injEq] at Hget
          subst gd1
          exact Or.inl (PTree_Properties.in_of_list _ _ _ H1)
      | some gd2 =>
          rw [H2] at Hget
          simp only [link_prog_merge] at Hget
          rcases link_glob gd1 gd2 gd Hget with Hgd | Hgd
          · subst gd1
            exact Or.inl (PTree_Properties.in_of_list _ _ _ H1)
          · subst gd2
            exact Or.inr (PTree_Properties.in_of_list _ _ _ H2)

private theorem linked_def_key
    (src1 src2 srcall : Clight.program)
    (CLINK : link src1 src2 = some srcall) (id : ident)
    (IN : id ∈ src1.prog_defs.map Prod.fst ∨
      id ∈ src2.prog_defs.map Prod.fst) :
    id ∈ srcall.prog_defs.map Prod.fst := by
  rcases clight_link_ast src1 src2 srcall CLINK with
    ⟨p, HAST, Hdefs, _, _⟩
  change link_prog _ _ = some p at HAST
  have HI := link_prog_inv _ _ _ HAST
  have HP := HI.2.2
  have HBOTH := HI.2.1
  let merged := PTree.combine link_prog_merge
    (prog_defmap (Ctypes.program_of_program src1))
    (prog_defmap (Ctypes.program_of_program src2))
  have emit : ∀ gd, PTree.get id merged = some gd →
      id ∈ srcall.prog_defs.map Prod.fst := by
    intro gd Hget
    apply List.mem_map.mpr
    refine ⟨(id, gd), ?_, rfl⟩
    rw [Hdefs, HP]
    exact PTree.elements_correct merged id gd Hget
  rcases IN with Hleft | Hright
  · rcases PTree_Properties.of_list_dom src1.prog_defs id Hleft with
      ⟨gd1, H1⟩
    change PTree.get id
      (prog_defmap (Ctypes.program_of_program src1)) = some gd1 at H1
    cases H2 : PTree.get id
        (prog_defmap (Ctypes.program_of_program src2)) with
    | none =>
        apply emit gd1
        unfold merged
        rw [PTree.gcombine link_prog_merge (by rfl), H1, H2]
        rfl
    | some gd2 =>
        rcases HBOTH id gd1 gd2 H1 H2 with ⟨_, _, gd, Hgd⟩
        apply emit gd
        unfold merged
        rw [PTree.gcombine link_prog_merge (by rfl), H1, H2]
        exact Hgd
  · rcases PTree_Properties.of_list_dom src2.prog_defs id Hright with
      ⟨gd2, H2⟩
    change PTree.get id
      (prog_defmap (Ctypes.program_of_program src2)) = some gd2 at H2
    cases H1 : PTree.get id
        (prog_defmap (Ctypes.program_of_program src1)) with
    | none =>
        apply emit gd2
        unfold merged
        rw [PTree.gcombine link_prog_merge (by rfl), H1, H2]
        rfl
    | some gd1 =>
        rcases HBOTH id gd1 gd2 H1 H2 with ⟨_, _, gd, Hgd⟩
        apply emit gd
        unfold merged
        rw [PTree.gcombine link_prog_merge (by rfl), H1, H2]
        exact Hgd

@[rocq_alias LinkLib.link_nodup_prog]
theorem link_nodup_prog (src1 src2 srcall : Clight.program)
    (CLINK : link src1 src2 = some srcall) :
    (srcall.prog_defs.map Prod.fst).Nodup := by
  rcases clight_link_ast src1 src2 srcall CLINK with
    ⟨p, HAST, Hdefs, _, _⟩
  change link_prog _ _ = some p at HAST
  simpa [Hdefs, (link_prog_inv _ _ _ HAST).2.2] using
    PTree.elements_keys_norepet
      (PTree.combine link_prog_merge
        (prog_defmap (Ctypes.program_of_program src1))
        (prog_defmap (Ctypes.program_of_program src2)))

@[rocq_alias LinkLib.link_list_nodup_prog]
theorem link_list_nodup_prog (srcs : Coqlib.nlist Clight.program)
    (srcall : Clight.program)
    (ND : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).Nodup) (nlist2list srcs))
    (CLINK : link_list srcs = some srcall) :
    (srcall.prog_defs.map Prod.fst).Nodup := by
  cases srcs with
  | nbase p =>
      have HND : (p.prog_defs.map Prod.fst).Nodup := by
        simpa only [nlist2list, List.Forall] using ND
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      exact ND
  | ncons p tail =>
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          exact link_nodup_prog p pTail srcall CLINK

@[rocq_alias LinkLib.link_chk_ident_prog]
theorem link_chk_ident_prog (src1 src2 srcall : Clight.program)
    (CHK1 : (src1.prog_defs.map Prod.fst).all chk_ident = true)
    (CHK2 : (src2.prog_defs.map Prod.fst).all chk_ident = true)
    (CLINK : link src1 src2 = some srcall) :
    (srcall.prog_defs.map Prod.fst).all chk_ident = true := by
  apply List.all_eq_true.mpr
  intro id HID
  rcases List.mem_map.mp HID with ⟨⟨id', gd⟩, HDEF, HID'⟩
  simp only at HID'
  subst id'
  rcases linked_def_origin src1 src2 srcall CLINK id gd HDEF with
    HLEFT | HRIGHT
  · exact (List.all_eq_true.mp CHK1) id
      (List.mem_map.mpr ⟨(id, gd), HLEFT, rfl⟩)
  · exact (List.all_eq_true.mp CHK2) id
      (List.mem_map.mpr ⟨(id, gd), HRIGHT, rfl⟩)

@[rocq_alias LinkLib.link_list_chk_ident_prog]
theorem link_list_chk_ident_prog (srcs : Coqlib.nlist Clight.program)
    (srcall : Clight.program)
    (CHK : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).all chk_ident = true)
      (nlist2list srcs))
    (CLINK : link_list srcs = some srcall) :
    (srcall.prog_defs.map Prod.fst).all chk_ident = true := by
  induction srcs generalizing srcall with
  | nbase p =>
      have HP : (p.prog_defs.map Prod.fst).all chk_ident = true := by
        simpa only [nlist2list, List.Forall] using CHK
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      exact HP
  | ncons p tail IH =>
      have HC :
          (p.prog_defs.map Prod.fst).all chk_ident = true ∧
          List.Forall
            (fun q => (q.prog_defs.map Prod.fst).all chk_ident = true)
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using CHK
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          exact link_chk_ident_prog p pTail srcall HC.1
            (IH pTail HC.2 Htail) CLINK

@[rocq_alias LinkLib.link_chk_ident_prog_main]
theorem link_chk_ident_prog_main (src1 src2 srcall : Clight.program)
    (CHK1 : chk_ident src1.prog_main = true)
    (CHK2 : chk_ident src2.prog_main = true)
    (CLINK : link src1 src2 = some srcall) :
    chk_ident srcall.prog_main = true := by
  rcases clight_link_ast src1 src2 srcall CLINK with
    ⟨p, HAST, _, _, Hmain⟩
  change link_prog _ _ = some p at HAST
  rw [Hmain, (link_prog_inv _ _ _ HAST).2.2]
  exact CHK1

@[rocq_alias LinkLib.link_list_chk_ident_prog_main]
theorem link_list_chk_ident_prog_main
    (srcs : Coqlib.nlist Clight.program) (srcall : Clight.program)
    (CHK : List.Forall (fun p => chk_ident p.prog_main = true)
      (nlist2list srcs))
    (CLINK : link_list srcs = some srcall) :
    chk_ident srcall.prog_main = true := by
  induction srcs generalizing srcall with
  | nbase p =>
      have HP : chk_ident p.prog_main = true := by
        simpa only [nlist2list, List.Forall] using CHK
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      exact HP
  | ncons p tail IH =>
      have HC : chk_ident p.prog_main = true ∧
          List.Forall (fun q => chk_ident q.prog_main = true)
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using CHK
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          exact link_chk_ident_prog_main p pTail srcall HC.1
            (IH pTail HC.2 Htail) CLINK

@[rocq_alias LinkLib.link_chk_public_prog]
theorem link_chk_public_prog (src1 src2 srcall : Clight.program)
    (CHK1 : chk_public src1.prog_public = Errors.OK ())
    (CHK2 : chk_public src2.prog_public = Errors.OK ())
    (CLINK : link src1 src2 = some srcall) :
    chk_public srcall.prog_public = Errors.OK () := by
  have H1 := (chk_public_eq_ok_iff src1.prog_public).mp CHK1
  have H2 := (chk_public_eq_ok_iff src2.prog_public).mp CHK2
  apply (chk_public_eq_ok_iff srcall.prog_public).mpr
  rcases clight_link_ast src1 src2 srcall CLINK with
    ⟨p, HAST, _, Hpublic, _⟩
  change link_prog _ _ = some p at HAST
  rw [Hpublic, (link_prog_inv _ _ _ HAST).2.2]
  change (src1.prog_public ++ src2.prog_public).all chk_ident = true
  rw [List.all_append]
  simpa only [Bool.and_eq_true] using And.intro H1 H2

@[rocq_alias LinkLib.link_list_chk_public_prog]
theorem link_list_chk_public_prog
    (srcs : Coqlib.nlist Clight.program) (srcall : Clight.program)
    (CHK : List.Forall
      (fun p => chk_public p.prog_public = Errors.OK ())
      (nlist2list srcs))
    (CLINK : link_list srcs = some srcall) :
    chk_public srcall.prog_public = Errors.OK () := by
  induction srcs generalizing srcall with
  | nbase p =>
      have HP : chk_public p.prog_public = Errors.OK () := by
        simpa only [nlist2list, List.Forall] using CHK
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      exact HP
  | ncons p tail IH =>
      have HC : chk_public p.prog_public = Errors.OK () ∧
          List.Forall (fun q => chk_public q.prog_public = Errors.OK ())
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using CHK
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          exact link_chk_public_prog p pTail srcall HC.1
            (IH pTail HC.2 Htail) CLINK

@[rocq_alias LinkLib.link_chk_gd_prog]
theorem link_chk_gd_prog (src1 src2 srcall : Clight.program)
    (CHK1 : (src1.prog_defs.map Prod.snd).all chk_gd = true)
    (CHK2 : (src2.prog_defs.map Prod.snd).all chk_gd = true)
    (CLINK : link src1 src2 = some srcall) :
    (srcall.prog_defs.map Prod.snd).all chk_gd = true := by
  apply List.all_eq_true.mpr
  intro gd HGD
  rcases List.mem_map.mp HGD with ⟨⟨id, gd'⟩, HDEF, HGD'⟩
  simp only at HGD'
  subst gd'
  rcases linked_def_origin src1 src2 srcall CLINK id gd HDEF with
    HLEFT | HRIGHT
  · exact (List.all_eq_true.mp CHK1) gd
      (List.mem_map.mpr ⟨(id, gd), HLEFT, rfl⟩)
  · exact (List.all_eq_true.mp CHK2) gd
      (List.mem_map.mpr ⟨(id, gd), HRIGHT, rfl⟩)

@[rocq_alias LinkLib.link_list_chk_gd_prog]
theorem link_list_chk_gd_prog
    (srcs : Coqlib.nlist Clight.program) (srcall : Clight.program)
    (CHK : List.Forall
      (fun p => (p.prog_defs.map Prod.snd).all chk_gd = true)
      (nlist2list srcs))
    (CLINK : link_list srcs = some srcall) :
    (srcall.prog_defs.map Prod.snd).all chk_gd = true := by
  induction srcs generalizing srcall with
  | nbase p =>
      have HP : (p.prog_defs.map Prod.snd).all chk_gd = true := by
        simpa only [nlist2list, List.Forall] using CHK
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      exact HP
  | ncons p tail IH =>
      have HC : (p.prog_defs.map Prod.snd).all chk_gd = true ∧
          List.Forall
            (fun q => (q.prog_defs.map Prod.snd).all chk_gd = true)
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using CHK
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          exact link_chk_gd_prog p pTail srcall HC.1
            (IH pTail HC.2 Htail) CLINK

@[rocq_alias LinkLib.link_chk_prog]
theorem link_chk_prog (src1 src2 srcall : Clight.program)
    (CHK1 : chk_prog src1 = Errors.OK ())
    (CHK2 : chk_prog src2 = Errors.OK ())
    (CLINK : link src1 src2 = some srcall) :
    chk_prog srcall = Errors.OK () := by
  have H1 := (chk_prog_eq_ok_iff src1).mp CHK1
  have H2 := (chk_prog_eq_ok_iff src2).mp CHK2
  apply (chk_prog_eq_ok_iff srcall).mpr
  refine ⟨link_chk_ident_prog_main src1 src2 srcall H1.1 H2.1 CLINK,
    link_chk_ident_prog src1 src2 srcall H1.2.1 H2.2.1 CLINK,
    link_nodup_prog src1 src2 srcall CLINK,
    link_chk_gd_prog src1 src2 srcall H1.2.2.2.1 H2.2.2.2.1 CLINK, ?_⟩
  have HP := link_chk_public_prog src1 src2 srcall
    ((chk_public_eq_ok_iff src1.prog_public).mpr H1.2.2.2.2)
    ((chk_public_eq_ok_iff src2.prog_public).mpr H2.2.2.2.2) CLINK
  exact (chk_public_eq_ok_iff srcall.prog_public).mp HP

@[rocq_alias LinkLib.link_list_chk_prog]
theorem link_list_chk_prog
    (srcs : Coqlib.nlist Clight.program) (srcall : Clight.program)
    (CHK : List.Forall (fun p => chk_prog p = Errors.OK ())
      (nlist2list srcs))
    (CLINK : link_list srcs = some srcall) :
    chk_prog srcall = Errors.OK () := by
  induction srcs generalizing srcall with
  | nbase p =>
      have HP : chk_prog p = Errors.OK () := by
        simpa only [nlist2list, List.Forall] using CHK
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      exact HP
  | ncons p tail IH =>
      have HC : chk_prog p = Errors.OK () ∧
          List.Forall (fun q => chk_prog q = Errors.OK ())
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using CHK
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          exact link_chk_prog p pTail srcall HC.1
            (IH pTail HC.2 Htail) CLINK

@[rocq_alias LinkLib.link_align_cond_prog]
theorem link_align_cond_prog (src1 src2 srcall : Clight.program)
    (CHK1 : align_cond_prog
      (src1.prog_defs.map (map_fst Clightdefs.string_of_ident))
      (src1.prog_defs.map (map_fst Clightdefs.string_of_ident)))
    (CHK2 : align_cond_prog
      (src2.prog_defs.map (map_fst Clightdefs.string_of_ident))
      (src2.prog_defs.map (map_fst Clightdefs.string_of_ident)))
    (CLINK : link src1 src2 = some srcall) :
    align_cond_prog
      (srcall.prog_defs.map (map_fst Clightdefs.string_of_ident))
      (srcall.prog_defs.map (map_fst Clightdefs.string_of_ident)) := by
  intro s v HOUT
  rcases List.mem_map.mp HOUT with ⟨⟨id, gd⟩, Hraw, Hmapped⟩
  have Hid : Clightdefs.string_of_ident id = s := by
    exact congrArg Prod.fst Hmapped
  have Hgd : gd = Gvar v := by
    exact congrArg Prod.snd Hmapped
  subst gd
  rcases linked_def_origin src1 src2 srcall CLINK id (Gvar v) Hraw with
    HLEFT | HRIGHT
  · have HSRC :
        (Clightdefs.string_of_ident id, Gvar v) ∈
          src1.prog_defs.map (map_fst Clightdefs.string_of_ident) := by
      exact List.mem_map.mpr ⟨(id, Gvar v), HLEFT, rfl⟩
    rcases CHK1 _ _ HSRC with ⟨HALIGN, HSIZE, HADDR⟩
    refine ⟨HALIGN, HSIZE, ?_⟩
    intro symb ofs HINIT
    rcases HADDR symb ofs HINIT with ⟨found, HFIND⟩
    have HSYMB := (find_idx_in
      (src1.prog_defs.map (map_fst Clightdefs.string_of_ident))
      (Clightdefs.string_of_ident symb)).mpr ⟨found, HFIND⟩
    rcases HSYMB with ⟨gd', HSYMB⟩
    rcases List.mem_map.mp HSYMB with
      ⟨⟨symb', gd''⟩, HSYMBRAW, HSYMBEQ⟩
    simp only [map_fst, Prod.mk.injEq] at HSYMBEQ
    rcases HSYMBEQ with ⟨HKEY, _⟩
    have HSOURCEKEY : symb' ∈ src1.prog_defs.map Prod.fst := by
      exact List.mem_map.mpr ⟨(symb', gd''), HSYMBRAW, rfl⟩
    have HOUTKEY : symb' ∈ srcall.prog_defs.map Prod.fst := by
      exact linked_def_key src1 src2 srcall CLINK symb'
        (Or.inl HSOURCEKEY)
    rcases List.mem_map.mp HOUTKEY with
      ⟨⟨symb'', gdout⟩, HOUTRAW, HOUTEQ⟩
    change symb'' = symb' at HOUTEQ
    subst symb''
    apply (find_idx_in
      (srcall.prog_defs.map (map_fst Clightdefs.string_of_ident))
      (Clightdefs.string_of_ident symb)).mp
    refine ⟨gdout, List.mem_map.mpr ⟨(symb', gdout), HOUTRAW, ?_⟩⟩
    change (Clightdefs.string_of_ident symb', gdout) =
      (Clightdefs.string_of_ident symb, gdout)
    rw [HKEY]
  · have HSRC :
        (Clightdefs.string_of_ident id, Gvar v) ∈
          src2.prog_defs.map (map_fst Clightdefs.string_of_ident) := by
      exact List.mem_map.mpr ⟨(id, Gvar v), HRIGHT, rfl⟩
    rcases CHK2 _ _ HSRC with ⟨HALIGN, HSIZE, HADDR⟩
    refine ⟨HALIGN, HSIZE, ?_⟩
    intro symb ofs HINIT
    rcases HADDR symb ofs HINIT with ⟨found, HFIND⟩
    have HSYMB := (find_idx_in
      (src2.prog_defs.map (map_fst Clightdefs.string_of_ident))
      (Clightdefs.string_of_ident symb)).mpr ⟨found, HFIND⟩
    rcases HSYMB with ⟨gd', HSYMB⟩
    rcases List.mem_map.mp HSYMB with
      ⟨⟨symb', gd''⟩, HSYMBRAW, HSYMBEQ⟩
    simp only [map_fst, Prod.mk.injEq] at HSYMBEQ
    rcases HSYMBEQ with ⟨HKEY, _⟩
    have HSOURCEKEY : symb' ∈ src2.prog_defs.map Prod.fst := by
      exact List.mem_map.mpr ⟨(symb', gd''), HSYMBRAW, rfl⟩
    have HOUTKEY : symb' ∈ srcall.prog_defs.map Prod.fst := by
      exact linked_def_key src1 src2 srcall CLINK symb'
        (Or.inr HSOURCEKEY)
    rcases List.mem_map.mp HOUTKEY with
      ⟨⟨symb'', gdout⟩, HOUTRAW, HOUTEQ⟩
    change symb'' = symb' at HOUTEQ
    subst symb''
    apply (find_idx_in
      (srcall.prog_defs.map (map_fst Clightdefs.string_of_ident))
      (Clightdefs.string_of_ident symb)).mp
    refine ⟨gdout, List.mem_map.mpr ⟨(symb', gdout), HOUTRAW, ?_⟩⟩
    change (Clightdefs.string_of_ident symb', gdout) =
      (Clightdefs.string_of_ident symb, gdout)
    rw [HKEY]

@[rocq_alias LinkLib.link_list_align_prog]
theorem link_list_align_prog
    (srcs : Coqlib.nlist Clight.program) (srcall : Clight.program)
    (CHK : List.Forall
      (fun p => align_cond_prog
        (p.prog_defs.map (map_fst Clightdefs.string_of_ident))
        (p.prog_defs.map (map_fst Clightdefs.string_of_ident)))
      (nlist2list srcs))
    (CLINK : link_list srcs = some srcall) :
    align_cond_prog
      (srcall.prog_defs.map (map_fst Clightdefs.string_of_ident))
      (srcall.prog_defs.map (map_fst Clightdefs.string_of_ident)) := by
  induction srcs generalizing srcall with
  | nbase p =>
      have HP : align_cond_prog
          (p.prog_defs.map (map_fst Clightdefs.string_of_ident))
          (p.prog_defs.map (map_fst Clightdefs.string_of_ident)) := by
        simpa only [nlist2list, List.Forall] using CHK
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      exact HP
  | ncons p tail IH =>
      have HC : align_cond_prog
            (p.prog_defs.map (map_fst Clightdefs.string_of_ident))
            (p.prog_defs.map (map_fst Clightdefs.string_of_ident)) ∧
          List.Forall
            (fun q => align_cond_prog
              (q.prog_defs.map (map_fst Clightdefs.string_of_ident))
              (q.prog_defs.map (map_fst Clightdefs.string_of_ident)))
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using CHK
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          exact link_align_cond_prog p pTail srcall HC.1
            (IH pTail HC.2 Htail) CLINK

private theorem mem_get_fs_of_internal
    (defs : List (ident × globdef Clight.fundef Ctypes.type))
    (id : ident) (f : Clight.function)
    (H : (id, Gfun (Ctypes.fundef.Internal f)) ∈ defs) :
    Clightdefs.string_of_ident id ∈ get_fs defs := by
  unfold get_fs
  apply List.mem_map.mpr
  refine ⟨(id, Gfun (Ctypes.fundef.Internal f)), ?_, rfl⟩
  exact List.mem_filter.mpr ⟨H, rfl⟩

@[rocq_alias LinkLib.link_disjoint_prog]
theorem link_disjoint_prog (src1 src2 srcall : Clight.program)
    (l : List String)
    (CHK1 : (get_fs src1.prog_defs).Disjoint l)
    (CHK2 : (get_fs src2.prog_defs).Disjoint l)
    (CLINK : link src1 src2 = some srcall) :
    (get_fs srcall.prog_defs).Disjoint l := by
  intro s HOUT HL
  unfold get_fs at HOUT
  rcases List.mem_map.mp HOUT with ⟨⟨id, gd⟩, HFILTER, HNAME⟩
  rcases List.mem_filter.mp HFILTER with ⟨HRAW, HINTERNAL⟩
  cases gd with
  | Gvar v =>
      simp only [funsem_filter] at HINTERNAL
      exact Bool.noConfusion HINTERNAL
  | Gfun fd =>
      cases fd with
      | External ef args res cc =>
          simp only [funsem_filter] at HINTERNAL
          exact Bool.noConfusion HINTERNAL
      | Internal f =>
          change Clightdefs.string_of_ident id = s at HNAME
          subst s
          rcases linked_def_origin src1 src2 srcall CLINK id
              (Gfun (Ctypes.fundef.Internal f)) HRAW with HLEFT | HRIGHT
          · have HFS : Clightdefs.string_of_ident id ∈
                get_fs src1.prog_defs := by
              exact mem_get_fs_of_internal src1.prog_defs id f HLEFT
            exact CHK1 HFS HL
          · have HFS : Clightdefs.string_of_ident id ∈
                get_fs src2.prog_defs := by
              exact mem_get_fs_of_internal src2.prog_defs id f HRIGHT
            exact CHK2 HFS HL

@[rocq_alias LinkLib.link_list_disjoint_prog]
theorem link_list_disjoint_prog (l : List String)
    (srcs : Coqlib.nlist Clight.program) (srcall : Clight.program)
    (CHK : List.Forall (fun p => (get_fs p.prog_defs).Disjoint l)
      (nlist2list srcs))
    (CLINK : link_list srcs = some srcall) :
    (get_fs srcall.prog_defs).Disjoint l := by
  induction srcs generalizing srcall with
  | nbase p =>
      have HP : (get_fs p.prog_defs).Disjoint l := by
        simpa only [nlist2list, List.Forall] using CHK
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      exact HP
  | ncons p tail IH =>
      have HC : (get_fs p.prog_defs).Disjoint l ∧
          List.Forall (fun q => (get_fs q.prog_defs).Disjoint l)
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using CHK
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          exact link_disjoint_prog p pTail srcall l HC.1
            (IH pTail HC.2 Htail) CLINK

private theorem linked_get_fs_origin
    (src1 src2 srcall : Clight.program)
    (CLINK : link src1 src2 = some srcall) (s : String)
    (HOUT : s ∈ get_fs srcall.prog_defs) :
    s ∈ get_fs src1.prog_defs ∨ s ∈ get_fs src2.prog_defs := by
  unfold get_fs at HOUT
  rcases List.mem_map.mp HOUT with ⟨⟨id, gd⟩, HFILTER, HNAME⟩
  rcases List.mem_filter.mp HFILTER with ⟨HRAW, HINTERNAL⟩
  cases gd with
  | Gvar v =>
      simp only [funsem_filter] at HINTERNAL
      exact Bool.noConfusion HINTERNAL
  | Gfun fd =>
      cases fd with
      | External ef args res cc =>
          simp only [funsem_filter] at HINTERNAL
          exact Bool.noConfusion HINTERNAL
      | Internal f =>
          change Clightdefs.string_of_ident id = s at HNAME
          subst s
          rcases linked_def_origin src1 src2 srcall CLINK id
              (Gfun (Ctypes.fundef.Internal f)) HRAW with HLEFT | HRIGHT
          · exact Or.inl
              (mem_get_fs_of_internal src1.prog_defs id f HLEFT)
          · exact Or.inr
              (mem_get_fs_of_internal src2.prog_defs id f HRIGHT)

@[rocq_alias LinkLib.link_option_disjoint_prog]
theorem link_option_disjoint_prog (src1 src2 srcall : Clight.program)
    (l : List (Option String))
    (CHK1 : ((get_fs src1.prog_defs).map some).Disjoint l)
    (CHK2 : ((get_fs src2.prog_defs).map some).Disjoint l)
    (CLINK : link src1 src2 = some srcall) :
    ((get_fs srcall.prog_defs).map some).Disjoint l := by
  intro os HOUT HL
  rcases List.mem_map.mp HOUT with ⟨s, HFS, HSOME⟩
  change some s = os at HSOME
  subst os
  rcases linked_get_fs_origin src1 src2 srcall CLINK s HFS with
    HLEFT | HRIGHT
  · have HSRC : some s ∈ (get_fs src1.prog_defs).map some := by
      exact List.mem_map.mpr ⟨s, HLEFT, rfl⟩
    exact CHK1 HSRC HL
  · have HSRC : some s ∈ (get_fs src2.prog_defs).map some := by
      exact List.mem_map.mpr ⟨s, HRIGHT, rfl⟩
    exact CHK2 HSRC HL

@[rocq_alias LinkLib.link_list_option_disjoint_prog]
theorem link_list_option_disjoint_prog (l : List (Option String))
    (srcs : Coqlib.nlist Clight.program) (srcall : Clight.program)
    (CHK : List.Forall
      (fun p => ((get_fs p.prog_defs).map some).Disjoint l)
      (nlist2list srcs))
    (CLINK : link_list srcs = some srcall) :
    ((get_fs srcall.prog_defs).map some).Disjoint l := by
  induction srcs generalizing srcall with
  | nbase p =>
      have HP : ((get_fs p.prog_defs).map some).Disjoint l := by
        simpa only [nlist2list, List.Forall] using CHK
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      exact HP
  | ncons p tail IH =>
      have HC : ((get_fs p.prog_defs).map some).Disjoint l ∧
          List.Forall
            (fun q => ((get_fs q.prog_defs).map some).Disjoint l)
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using CHK
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          exact link_option_disjoint_prog p pTail srcall l HC.1
            (IH pTail HC.2 Htail) CLINK

@[rocq_alias LinkLib.get_ce_link_incl]
theorem get_ce_link_incl (src src1 src2 srcall : Clight.program)
    (OR : src = src1 ∨ src = src2)
    (CLINK : link src1 src2 = some srcall) :
    List.Subset (get_ce src) (get_ce srcall) := by
  have HORDERS : Ctypes.linkorder_program src1 srcall ∧
      Ctypes.linkorder_program src2 srcall := by
    exact link_linkorder src1 src2 srcall CLINK
  have HORDER : Ctypes.linkorder_program src srcall := by
    rcases OR with rfl | rfl
    · exact HORDERS.1
    · exact HORDERS.2
  intro entry HIN
  rcases entry with ⟨id, co⟩
  unfold get_ce at HIN ⊢
  apply PTree.elements_correct
  apply HORDER.2 id co
  exact PTree.elements_complete _ _ _ HIN

@[rocq_alias LinkLib.get_ce_link_list_incl]
theorem get_ce_link_list_incl
    (srcs : Coqlib.nlist Clight.program) (src srcall : Clight.program)
    (IN : Coqlib.nIn src srcs)
    (CLINK : link_list srcs = some srcall) :
    List.Subset (get_ce src) (get_ce srcall) := by
  induction srcs generalizing src srcall with
  | nbase p =>
      change p = src at IN
      subst src
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      intro entry HENTRY
      exact HENTRY
  | ncons p tail IH =>
      change p = src ∨ Coqlib.nIn src tail at IN
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          rcases IN with HEQ | HIN
          · subst src
            exact get_ce_link_incl p p pTail srcall (Or.inl rfl) CLINK
          · have HTAIL : List.Subset (get_ce src) (get_ce pTail) :=
              IH src pTail HIN Htail
            have HMERGE : List.Subset (get_ce pTail) (get_ce srcall) :=
              get_ce_link_incl pTail p pTail srcall (Or.inr rfl) CLINK
            intro entry HENTRY
            exact HMERGE (HTAIL HENTRY)

private theorem get_public_link_incl
    (src src1 src2 srcall : Clight.program)
    (OR : src = src1 ∨ src = src2)
    (CLINK : link src1 src2 = some srcall) :
    List.Subset (get_public src) (get_public srcall) := by
  rcases clight_link_ast src1 src2 srcall CLINK with
    ⟨p, HAST, _, HPUBLIC, _⟩
  change link_prog _ _ = some p at HAST
  have HSHAPE := (link_prog_inv _ _ _ HAST).2.2
  unfold get_public
  rw [HPUBLIC, HSHAPE]
  intro name HNAME
  rcases List.mem_map.mp HNAME with ⟨id, HID, rfl⟩
  apply List.mem_map.mpr
  refine ⟨id, ?_, rfl⟩
  rcases OR with rfl | rfl
  · exact List.mem_append_left _ HID
  · exact List.mem_append_right _ HID

@[rocq_alias LinkLib.get_public_link_list_incl]
theorem get_public_link_list_incl
    (srcs : Coqlib.nlist Clight.program) (src srcall : Clight.program)
    (IN : Coqlib.nIn src srcs)
    (CLINK : link_list srcs = some srcall) :
    List.Subset (get_public src) (get_public srcall) := by
  induction srcs generalizing src srcall with
  | nbase p =>
      change p = src at IN
      subst src
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      intro name HNAME
      exact HNAME
  | ncons p tail IH =>
      change p = src ∨ Coqlib.nIn src tail at IN
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          rcases IN with HEQ | HIN
          · subst src
            exact get_public_link_incl p p pTail srcall
              (Or.inl rfl) CLINK
          · have HTAIL : List.Subset (get_public src) (get_public pTail) :=
              IH src pTail HIN Htail
            have HMERGE :
                List.Subset (get_public pTail) (get_public srcall) :=
              get_public_link_incl pTail p pTail srcall
                (Or.inr rfl) CLINK
            intro name HNAME
            exact HMERGE (HTAIL HNAME)

@[rocq_alias LinkLib.link_prog_main]
theorem link_prog_main (str : ident)
    (srcs : Coqlib.nlist Clight.program) (srcall : Clight.program)
    (CHK : List.Forall (fun p => p.prog_main = str) (nlist2list srcs))
    (CLINK : link_list srcs = some srcall) :
    srcall.prog_main = str := by
  induction srcs generalizing srcall with
  | nbase p =>
      have HP : p.prog_main = str := by
        simpa only [nlist2list, List.Forall] using CHK
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      exact HP
  | ncons p tail IH =>
      have HC : p.prog_main = str ∧
          List.Forall (fun q => q.prog_main = str) (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using CHK
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          have HPTAIL : pTail.prog_main = str := IH pTail HC.2 Htail
          rcases clight_link_ast p pTail srcall CLINK with
            ⟨linked, HAST, _, _, HMAIN⟩
          change link_prog _ _ = some linked at HAST
          rw [HMAIN, (link_prog_inv _ _ _ HAST).2.2]
          exact HC.1

end LinkLib

section AUX

open LinkLib

private theorem linked_def_both
    (src1 src2 srcall : Clight.program) (id : ident)
    (gd : globdef Clight.fundef Ctypes.type)
    (ND1 : (src1.prog_defs.map Prod.fst).Nodup)
    (ND2 : (src2.prog_defs.map Prod.fst).Nodup)
    (IN1 : (id, gd) ∈ src1.prog_defs)
    (IN2 : (id, gd) ∈ src2.prog_defs)
    (CLINK : link src1 src2 = some srcall) :
    (id, gd) ∈ srcall.prog_defs := by
  rcases clight_link_ast src1 src2 srcall CLINK with
    ⟨p, HAST, HDEFS, _, _⟩
  change link_prog _ _ = some p at HAST
  have HINV := link_prog_inv _ _ _ HAST
  have HGET1 :=
    PTree_Properties.of_list_norepet src1.prog_defs id gd ND1 IN1
  have HGET2 :=
    PTree_Properties.of_list_norepet src2.prog_defs id gd ND2 IN2
  change PTree.get id
    (prog_defmap (Ctypes.program_of_program src1)) = some gd at HGET1
  change PTree.get id
    (prog_defmap (Ctypes.program_of_program src2)) = some gd at HGET2
  rcases HINV.2.1 id gd gd HGET1 HGET2 with
    ⟨_, _, gdout, HLINK⟩
  rcases link_glob gd gd gdout HLINK with HEQ | HEQ
  · subst gdout
    rw [HDEFS, HINV.2.2]
    apply PTree.elements_correct
    rw [PTree.gcombine link_prog_merge (by rfl), HGET1, HGET2]
    exact HLINK
  · subst gdout
    rw [HDEFS, HINV.2.2]
    apply PTree.elements_correct
    rw [PTree.gcombine link_prog_merge (by rfl), HGET1, HGET2]
    exact HLINK

@[rocq_alias In_both_link]
theorem In_both_link (str : String) (x : Any.t.{0})
    (src1 src2 srcall : Clight.program)
    (CHK1 : (src1.prog_defs.map Prod.fst).all chk_ident = true)
    (CHK2 : (src2.prog_defs.map Prod.fst).all chk_ident = true)
    (ND1 : (src1.prog_defs.map Prod.fst).Nodup)
    (ND2 : (src2.prog_defs.map Prod.fst).Nodup)
    (IN1 : (str, x) ∈ get_genv src1)
    (IN2 : (str, x) ∈ get_genv src2)
    (CLINK : link src1 src2 = some srcall) :
    (str, x) ∈ get_genv srcall := by
  unfold get_genv at IN1 IN2 ⊢
  rcases List.mem_map.mp IN1 with ⟨⟨id1, gd1⟩, HRAW1, HEQ1⟩
  rcases List.mem_map.mp IN2 with ⟨⟨id2, gd2⟩, HRAW2, HEQ2⟩
  change (Clightdefs.string_of_ident id1, (gd1↑ : Any.t.{0})) =
    (str, x) at HEQ1
  change (Clightdefs.string_of_ident id2, (gd2↑ : Any.t.{0})) =
    (str, x) at HEQ2
  simp only [Prod.mk.injEq] at HEQ1 HEQ2
  rcases HEQ1 with ⟨HNAME1, HANY1⟩
  rcases HEQ2 with ⟨HNAME2, HANY2⟩
  have HGD : gd1 = gd2 := by
    have HANY : (gd1↑ : Any.t.{0}) = (gd2↑ : Any.t.{0}) :=
      HANY1.trans HANY2.symm
    have HDOWN := congrArg
      (Any.downcast (T := globdef Clight.fundef Ctypes.type)) HANY
    simpa only [Any.upcast_downcast, Option.some.injEq] using HDOWN
  subst gd2
  have HMEM1 : id1 ∈ src1.prog_defs.map Prod.fst :=
    List.mem_map.mpr ⟨(id1, gd1), HRAW1, rfl⟩
  have HMEM2 : id2 ∈ src2.prog_defs.map Prod.fst :=
    List.mem_map.mpr ⟨(id2, gd1), HRAW2, rfl⟩
  have HREG1 := (List.all_eq_true.mp CHK1) id1 HMEM1
  have HREG2 := (List.all_eq_true.mp CHK2) id2 HMEM2
  simp only [chk_ident, decide_eq_true_eq] at HREG1 HREG2
  have HID : id1 = id2 := by
    calc
      id1 = Clightdefs.ident_of_string
          (Clightdefs.string_of_ident id1) := HREG1
      _ = Clightdefs.ident_of_string
          (Clightdefs.string_of_ident id2) := by
            rw [HNAME1, HNAME2]
      _ = id2 := HREG2.symm
  subst id2
  have HOUT := linked_def_both src1 src2 srcall id1 gd1
    ND1 ND2 HRAW1 HRAW2 CLINK
  apply List.mem_map.mpr
  refine ⟨(id1, gd1), HOUT, ?_⟩
  exact Prod.ext HNAME1 HANY1

private theorem linked_def_left
    (src1 src2 srcall : Clight.program) (id : ident)
    (gd : globdef Clight.fundef Ctypes.type)
    (ND1 : (src1.prog_defs.map Prod.fst).Nodup)
    (IN : (id, gd) ∈ src1.prog_defs)
    (ABSENT : id ∉ src2.prog_defs.map Prod.fst)
    (CLINK : link src1 src2 = some srcall) :
    (id, gd) ∈ srcall.prog_defs := by
  rcases clight_link_ast src1 src2 srcall CLINK with
    ⟨p, HAST, HDEFS, _, _⟩
  change link_prog _ _ = some p at HAST
  have HINV := link_prog_inv _ _ _ HAST
  have HGET1 :=
    PTree_Properties.of_list_norepet src1.prog_defs id gd ND1 IN
  change PTree.get id
    (prog_defmap (Ctypes.program_of_program src1)) = some gd at HGET1
  cases HGET2 : PTree.get id
      (prog_defmap (Ctypes.program_of_program src2)) with
  | none =>
      rw [HDEFS, HINV.2.2]
      apply PTree.elements_correct
      rw [PTree.gcombine link_prog_merge (by rfl), HGET1, HGET2]
      rfl
  | some gd2 =>
      exfalso
      apply ABSENT
      have HRAW2 := PTree_Properties.in_of_list src2.prog_defs id gd2 HGET2
      exact List.mem_map.mpr ⟨(id, gd2), HRAW2, rfl⟩

private theorem linked_def_right
    (src1 src2 srcall : Clight.program) (id : ident)
    (gd : globdef Clight.fundef Ctypes.type)
    (ND2 : (src2.prog_defs.map Prod.fst).Nodup)
    (ABSENT : id ∉ src1.prog_defs.map Prod.fst)
    (IN : (id, gd) ∈ src2.prog_defs)
    (CLINK : link src1 src2 = some srcall) :
    (id, gd) ∈ srcall.prog_defs := by
  rcases clight_link_ast src1 src2 srcall CLINK with
    ⟨p, HAST, HDEFS, _, _⟩
  change link_prog _ _ = some p at HAST
  have HINV := link_prog_inv _ _ _ HAST
  have HGET2 :=
    PTree_Properties.of_list_norepet src2.prog_defs id gd ND2 IN
  change PTree.get id
    (prog_defmap (Ctypes.program_of_program src2)) = some gd at HGET2
  cases HGET1 : PTree.get id
      (prog_defmap (Ctypes.program_of_program src1)) with
  | none =>
      rw [HDEFS, HINV.2.2]
      apply PTree.elements_correct
      rw [PTree.gcombine link_prog_merge (by rfl), HGET1, HGET2]
      rfl
  | some gd1 =>
      exfalso
      apply ABSENT
      have HRAW1 := PTree_Properties.in_of_list src1.prog_defs id gd1 HGET1
      exact List.mem_map.mpr ⟨(id, gd1), HRAW1, rfl⟩

private theorem genv_key_of_raw_key (src : Clight.program) (id : ident)
    (H : id ∈ src.prog_defs.map Prod.fst) :
    Clightdefs.string_of_ident id ∈ (get_genv src).map Prod.fst := by
  rcases List.mem_map.mp H with ⟨⟨id', gd⟩, HRAW, HID⟩
  change id' = id at HID
  subst id'
  apply List.mem_map.mpr
  refine ⟨(Clightdefs.string_of_ident id, (gd↑ : Any.t.{0})), ?_, rfl⟩
  unfold get_genv
  exact List.mem_map.mpr ⟨(id, gd), HRAW, rfl⟩

@[rocq_alias In_link_not_r]
theorem In_link_not_r (str : String) (x : Any.t.{0})
    (src1 src2 srcall : Clight.program)
    (CHK1 : (src1.prog_defs.map Prod.fst).all chk_ident = true)
    (CHK2 : (src2.prog_defs.map Prod.fst).all chk_ident = true)
    (ND1 : (src1.prog_defs.map Prod.fst).Nodup)
    (ND2 : (src2.prog_defs.map Prod.fst).Nodup)
    (IN1 : (str, x) ∈ get_genv src1)
    (IN2 : str ∉ (get_genv src2).map Prod.fst)
    (CLINK : link src1 src2 = some srcall) :
    (str, x) ∈ get_genv srcall := by
  unfold get_genv at IN1 ⊢
  rcases List.mem_map.mp IN1 with ⟨⟨id, gd⟩, HRAW, HEQ⟩
  change (Clightdefs.string_of_ident id, (gd↑ : Any.t.{0})) =
    (str, x) at HEQ
  have HABSENT : id ∉ src2.prog_defs.map Prod.fst := by
    intro HKEY
    apply IN2
    have HGENV := genv_key_of_raw_key src2 id HKEY
    have HNAME : Clightdefs.string_of_ident id = str :=
      congrArg Prod.fst HEQ
    rw [← HNAME]
    exact HGENV
  have HOUT := linked_def_left src1 src2 srcall id gd ND1 HRAW
    HABSENT CLINK
  exact List.mem_map.mpr ⟨(id, gd), HOUT, HEQ⟩

@[rocq_alias In_link_not_l]
theorem In_link_not_l (str : String) (x : Any.t.{0})
    (src1 src2 srcall : Clight.program)
    (CHK1 : (src1.prog_defs.map Prod.fst).all chk_ident = true)
    (CHK2 : (src2.prog_defs.map Prod.fst).all chk_ident = true)
    (ND1 : (src1.prog_defs.map Prod.fst).Nodup)
    (ND2 : (src2.prog_defs.map Prod.fst).Nodup)
    (IN1 : str ∉ (get_genv src1).map Prod.fst)
    (IN2 : (str, x) ∈ get_genv src2)
    (CLINK : link src1 src2 = some srcall) :
    (str, x) ∈ get_genv srcall := by
  unfold get_genv at IN2 ⊢
  rcases List.mem_map.mp IN2 with ⟨⟨id, gd⟩, HRAW, HEQ⟩
  change (Clightdefs.string_of_ident id, (gd↑ : Any.t.{0})) =
    (str, x) at HEQ
  have HABSENT : id ∉ src1.prog_defs.map Prod.fst := by
    intro HKEY
    apply IN1
    have HGENV := genv_key_of_raw_key src1 id HKEY
    have HNAME : Clightdefs.string_of_ident id = str :=
      congrArg Prod.fst HEQ
    rw [← HNAME]
    exact HGENV
  have HOUT := linked_def_right src1 src2 srcall id gd ND2 HABSENT
    HRAW CLINK
  exact List.mem_map.mpr ⟨(id, gd), HOUT, HEQ⟩

private theorem linked_key_origin
    {F : Type} (src1 src2 srcall : Ctypes.program F)
    (CLINK : link src1 src2 = some srcall) (id : ident)
    (IN : id ∈ srcall.prog_defs.map Prod.fst) :
    id ∈ src1.prog_defs.map Prod.fst ∨
      id ∈ src2.prog_defs.map Prod.fst := by
  rcases clight_link_ast src1 src2 srcall CLINK with
    ⟨p, HAST, HDEFS, _, _⟩
  change link_prog _ _ = some p at HAST
  have HSHAPE := (link_prog_inv _ _ _ HAST).2.2
  rcases List.mem_map.mp IN with ⟨⟨id', gd⟩, HRAW, HID⟩
  change id' = id at HID
  subst id'
  rw [HDEFS, HSHAPE] at HRAW
  have HGET := PTree.elements_complete _ _ _ HRAW
  rw [PTree.gcombine link_prog_merge (by rfl)] at HGET
  cases HGET1 : PTree.get id
      (prog_defmap (Ctypes.program_of_program src1)) with
  | none =>
      rw [HGET1] at HGET
      cases HGET2 : PTree.get id
          (prog_defmap (Ctypes.program_of_program src2)) with
      | none =>
          rw [HGET2] at HGET
          simp only [link_prog_merge] at HGET
          contradiction
      | some gd2 =>
          exact Or.inr (List.mem_map.mpr
            ⟨(id, gd2), PTree_Properties.in_of_list _ _ _ HGET2, rfl⟩)
  | some gd1 =>
      exact Or.inl (List.mem_map.mpr
        ⟨(id, gd1), PTree_Properties.in_of_list _ _ _ HGET1, rfl⟩)

@[rocq_alias In_both_not_link_defs]
theorem In_both_not_link_defs (ident : ident) (f : Type)
    (src1 src2 srcall : Ctypes.program f)
    (ND1 : (src1.prog_defs.map Prod.fst).Nodup)
    (ND2 : (src2.prog_defs.map Prod.fst).Nodup)
    (IN1 : ident ∉ src1.prog_defs.map Prod.fst)
    (IN2 : ident ∉ src2.prog_defs.map Prod.fst)
    (CLINK : link src1 src2 = some srcall) :
    ident ∉ srcall.prog_defs.map Prod.fst := by
  intro HOUT
  rcases linked_key_origin src1 src2 srcall CLINK ident HOUT with
    HLEFT | HRIGHT
  · exact IN1 HLEFT
  · exact IN2 HRIGHT

@[rocq_alias In_both_not_link]
theorem In_both_not_link (str : String)
    (src1 src2 srcall : Clight.program)
    (ND1 : (src1.prog_defs.map Prod.fst).Nodup)
    (ND2 : (src2.prog_defs.map Prod.fst).Nodup)
    (IN1 : str ∉ (get_genv src1).map Prod.fst)
    (IN2 : str ∉ (get_genv src2).map Prod.fst)
    (CLINK : link src1 src2 = some srcall) :
    str ∉ (get_genv srcall).map Prod.fst := by
  intro HOUT
  rcases List.mem_map.mp HOUT with ⟨⟨name, x⟩, HENTRY, HNAME⟩
  change name = str at HNAME
  unfold get_genv at HENTRY
  rcases List.mem_map.mp HENTRY with ⟨⟨id, gd⟩, HRAW, HEQ⟩
  change (Clightdefs.string_of_ident id, (gd↑ : Any.t.{0})) =
    (name, x) at HEQ
  have HSTRING : Clightdefs.string_of_ident id = str := by
    exact (congrArg Prod.fst HEQ).trans HNAME
  have HOUTKEY : id ∈ srcall.prog_defs.map Prod.fst :=
    List.mem_map.mpr ⟨(id, gd), HRAW, rfl⟩
  rcases linked_key_origin src1 src2 srcall CLINK id HOUTKEY with
    HLEFT | HRIGHT
  · have HKEY := genv_key_of_raw_key src1 id HLEFT
    rw [HSTRING] at HKEY
    exact IN1 HKEY
  · have HKEY := genv_key_of_raw_key src2 id HRIGHT
    rw [HSTRING] at HKEY
    exact IN2 HKEY

@[rocq_alias In_both_link_list_or_not]
theorem In_both_link_list_or_not (str : String) (x : Any.t.{0})
    (srcs : Coqlib.nlist Clight.program) (srcall : Clight.program)
    (CHK1 : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).Nodup) (nlist2list srcs))
    (CHK2 : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).all chk_ident = true)
      (nlist2list srcs))
    (CHK3 : List.Forall
      (fun p => (str, x) ∈ get_genv p ∨
        str ∉ (get_genv p).map Prod.fst)
      (nlist2list srcs))
    (CLINK : link_list srcs = some srcall) :
    (str, x) ∈ get_genv srcall ∨
      str ∉ (get_genv srcall).map Prod.fst := by
  induction srcs generalizing srcall with
  | nbase p =>
      have HP : (str, x) ∈ get_genv p ∨
          str ∉ (get_genv p).map Prod.fst := by
        simpa only [nlist2list, List.Forall] using CHK3
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      exact HP
  | ncons p tail IH =>
      have HND : (p.prog_defs.map Prod.fst).Nodup ∧
          List.Forall (fun q => (q.prog_defs.map Prod.fst).Nodup)
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using CHK1
      have HCHK : (p.prog_defs.map Prod.fst).all chk_ident = true ∧
          List.Forall
            (fun q => (q.prog_defs.map Prod.fst).all chk_ident = true)
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using CHK2
      have HCASE : ((str, x) ∈ get_genv p ∨
            str ∉ (get_genv p).map Prod.fst) ∧
          List.Forall
            (fun q => (str, x) ∈ get_genv q ∨
              str ∉ (get_genv q).map Prod.fst)
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using CHK3
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          have HTAILCASE := IH pTail HND.2 HCHK.2 HCASE.2 Htail
          have HTAILND := link_list_nodup_prog tail pTail HND.2 Htail
          have HTAILCHK := link_list_chk_ident_prog tail pTail HCHK.2 Htail
          rcases HCASE.1 with HHEAD | HHEAD <;>
            rcases HTAILCASE with HTAIL | HTAIL
          · exact Or.inl (In_both_link str x p pTail srcall
              HCHK.1 HTAILCHK HND.1 HTAILND HHEAD HTAIL CLINK)
          · exact Or.inl (In_link_not_r str x p pTail srcall
              HCHK.1 HTAILCHK HND.1 HTAILND HHEAD HTAIL CLINK)
          · exact Or.inl (In_link_not_l str x p pTail srcall
              HCHK.1 HTAILCHK HND.1 HTAILND HHEAD HTAIL CLINK)
          · exact Or.inr (In_both_not_link str p pTail srcall
              HND.1 HTAILND HHEAD HTAIL CLINK)

end AUX

namespace LinkLibE

open LinkLib

@[rocq_alias LinkLibE.no_dup_regular_string]
theorem no_dup_regular_string (l : List ident)
    (CHK : l.all chk_ident = true) (ND : l.Nodup) :
    (l.map Clightdefs.string_of_ident).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons id tail IH =>
      have HND : id ∉ tail ∧ tail.Nodup := List.nodup_cons.mp ND
      have HCHK : chk_ident id = true ∧ tail.all chk_ident = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using CHK
      rw [List.map_cons]
      apply List.nodup_cons.mpr
      constructor
      · intro HNAME
        rcases List.mem_map.mp HNAME with ⟨id', HID', HEQ⟩
        have HCHK' := (List.all_eq_true.mp HCHK.2) id' HID'
        have HCHKID := HCHK.1
        simp only [chk_ident, decide_eq_true_eq] at HCHK' HCHKID
        apply HND.1
        have HIDEQ : id = id' := calc
          id = Clightdefs.ident_of_string
              (Clightdefs.string_of_ident id) := HCHKID
          _ = Clightdefs.ident_of_string
              (Clightdefs.string_of_ident id') := by rw [HEQ]
          _ = id' := HCHK'.symm
        rw [HIDEQ]
        exact HID'
      · exact IH HCHK.2 HND.2

@[rocq_alias LinkLibE.link_genv_wf_prog]
theorem link_genv_wf_prog (srcall : Clight.program)
    (srcs : Coqlib.nlist Clight.program)
    (CHK1 : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).Nodup) (nlist2list srcs))
    (CHK2 : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).all chk_ident = true)
      (nlist2list srcs))
    (CLINK : link_list srcs = some srcall) :
    GEnv.wf (get_genv srcall) := by
  have HCHK := link_list_chk_ident_prog srcs srcall CHK2 CLINK
  have HND := link_list_nodup_prog srcs srcall CHK1 CLINK
  have HSTR := no_dup_regular_string
    (srcall.prog_defs.map Prod.fst) HCHK HND
  unfold GEnv.wf get_genv
  simpa only [List.map_map, Function.comp_def] using HSTR

@[rocq_alias LinkLibE.In_all_link_list]
theorem In_all_link_list (str : String) (x : Any.t.{0})
    (src : Clight.program) (srcs : Coqlib.nlist Clight.program)
    (srcall : Clight.program)
    (CHK1 : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).Nodup) (nlist2list srcs))
    (CHK2 : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).all chk_ident = true)
      (nlist2list srcs))
    (CHK3 : List.Forall
      (fun p => (str, x) ∈ get_genv p ∨
        str ∉ (get_genv p).map Prod.fst)
      (nlist2list srcs))
    (IN1 : Coqlib.nIn src srcs)
    (IN2 : (str, x) ∈ get_genv src)
    (CLINK : link_list srcs = some srcall) :
    (str, x) ∈ get_genv srcall := by
  induction srcs generalizing src srcall with
  | nbase p =>
      change p = src at IN1
      subst src
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      exact IN2
  | ncons p tail IH =>
      have HND : (p.prog_defs.map Prod.fst).Nodup ∧
          List.Forall (fun q => (q.prog_defs.map Prod.fst).Nodup)
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using CHK1
      have HCHK : (p.prog_defs.map Prod.fst).all chk_ident = true ∧
          List.Forall
            (fun q => (q.prog_defs.map Prod.fst).all chk_ident = true)
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using CHK2
      have HCASE : ((str, x) ∈ get_genv p ∨
            str ∉ (get_genv p).map Prod.fst) ∧
          List.Forall
            (fun q => (str, x) ∈ get_genv q ∨
              str ∉ (get_genv q).map Prod.fst)
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using CHK3
      change p = src ∨ Coqlib.nIn src tail at IN1
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          have HTAILND := link_list_nodup_prog tail pTail HND.2 Htail
          have HTAILCHK := link_list_chk_ident_prog tail pTail HCHK.2 Htail
          rcases IN1 with HEQ | HIN
          · subst src
            have HTAILCASE := In_both_link_list_or_not str x tail pTail
              HND.2 HCHK.2 HCASE.2 Htail
            rcases HTAILCASE with HTAIL | HTAIL
            · exact In_both_link str x p pTail srcall HCHK.1 HTAILCHK
                HND.1 HTAILND IN2 HTAIL CLINK
            · exact In_link_not_r str x p pTail srcall HCHK.1 HTAILCHK
                HND.1 HTAILND IN2 HTAIL CLINK
          · have HTAILMEM := IH src pTail HND.2 HCHK.2 HCASE.2
              HIN IN2 Htail
            rcases HCASE.1 with HHEAD | HHEAD
            · exact In_both_link str x p pTail srcall HCHK.1 HTAILCHK
                HND.1 HTAILND HHEAD HTAILMEM CLINK
            · exact In_link_not_l str x p pTail srcall HCHK.1 HTAILCHK
                HND.1 HTAILND HHEAD HTAILMEM CLINK

@[rocq_alias LinkLibE.In_internal_fun_link_defs]
theorem In_internal_fun_link_defs (src : Clight.program) (ident : ident)
    (f : Clight.function) (src1 src2 srcall : Clight.program)
    (CLINK : link src1 src2 = some srcall)
    (CHK1 : (src1.prog_defs.map Prod.fst).Nodup)
    (CHK2 : (src2.prog_defs.map Prod.fst).Nodup)
    (IN : (ident, Gfun (Ctypes.fundef.Internal f)) ∈ src.prog_defs)
    (OR : src = src1 ∨ src = src2) :
    (ident, Gfun (Ctypes.fundef.Internal f)) ∈ srcall.prog_defs := by
  have HORDERS : Ctypes.linkorder_program src1 srcall ∧
      Ctypes.linkorder_program src2 srcall :=
    link_linkorder src1 src2 srcall CLINK
  rcases OR with HEQ | HEQ
  · subst src
    have HGET := PTree_Properties.of_list_norepet src1.prog_defs ident
      (Gfun (Ctypes.fundef.Internal f)) CHK1 IN
    change PTree.get ident
      (prog_defmap (Ctypes.program_of_program src1)) =
        some (Gfun (Ctypes.fundef.Internal f)) at HGET
    rcases HORDERS.1.1.2.2 ident (Gfun (Ctypes.fundef.Internal f)) HGET with
      ⟨gdout, HOUT, HORDER, _⟩
    cases HORDER with
    | linkorder_def_fun fd1 fd2 HFD =>
        cases HFD with
        | linkorder_fundef_refl =>
            change PTree.get ident
              (PTree_Properties.of_list srcall.prog_defs) =
                some (Gfun (Ctypes.fundef.Internal f)) at HOUT
            exact PTree_Properties.in_of_list _ _ _ HOUT
  · subst src
    have HGET := PTree_Properties.of_list_norepet src2.prog_defs ident
      (Gfun (Ctypes.fundef.Internal f)) CHK2 IN
    change PTree.get ident
      (prog_defmap (Ctypes.program_of_program src2)) =
        some (Gfun (Ctypes.fundef.Internal f)) at HGET
    rcases HORDERS.2.1.2.2 ident (Gfun (Ctypes.fundef.Internal f)) HGET with
      ⟨gdout, HOUT, HORDER, _⟩
    cases HORDER with
    | linkorder_def_fun fd1 fd2 HFD =>
        cases HFD with
        | linkorder_fundef_refl =>
            change PTree.get ident
              (PTree_Properties.of_list srcall.prog_defs) =
                some (Gfun (Ctypes.fundef.Internal f)) at HOUT
            exact PTree_Properties.in_of_list _ _ _ HOUT

@[rocq_alias LinkLibE.In_internal_fun_link_defs_rev]
theorem In_internal_fun_link_defs_rev (ident : ident) (f : Clight.function)
    (src1 src2 srcall : Clight.program)
    (CLINK : link src1 src2 = some srcall)
    (IN : (ident, Gfun (Ctypes.fundef.Internal f)) ∈ srcall.prog_defs) :
    (ident, Gfun (Ctypes.fundef.Internal f)) ∈ src1.prog_defs ∨
      (ident, Gfun (Ctypes.fundef.Internal f)) ∈ src2.prog_defs := by
  exact linked_def_origin src1 src2 srcall CLINK ident
    (Gfun (Ctypes.fundef.Internal f)) IN

@[rocq_alias LinkLibE.In_internal_fun_link]
theorem In_internal_fun_link (str : String) (f : Clight.function)
    (src1 src2 src srcall : Clight.program)
    (OR : src = src1 ∨ src = src2)
    (CHK1 : (src1.prog_defs.map Prod.fst).Nodup)
    (CHK2 : (src2.prog_defs.map Prod.fst).Nodup)
    (IN2 : (str,
      ((Gfun (Ctypes.fundef.Internal f) :
        globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) ∈ get_genv src)
    (CLINK : link src1 src2 = some srcall) :
    (str,
      ((Gfun (Ctypes.fundef.Internal f) :
        globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) ∈ get_genv srcall := by
  unfold get_genv at IN2 ⊢
  rcases List.mem_map.mp IN2 with ⟨⟨id, gd⟩, HRAW, HEQ⟩
  change (Clightdefs.string_of_ident id, (gd↑ : Any.t.{0})) =
    (str, ((Gfun (Ctypes.fundef.Internal f) :
      globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) at HEQ
  simp only [Prod.mk.injEq] at HEQ
  rcases HEQ with ⟨HNAME, HANY⟩
  have HGD : gd = Gfun (Ctypes.fundef.Internal f) := by
    have HDOWN := congrArg
      (Any.downcast (T := globdef Clight.fundef Ctypes.type)) HANY
    simpa only [Any.upcast_downcast, Option.some.injEq] using HDOWN
  subst gd
  have HOUT := In_internal_fun_link_defs src id f src1 src2 srcall
    CLINK CHK1 CHK2 HRAW OR
  apply List.mem_map.mpr
  refine ⟨(id, Gfun (Ctypes.fundef.Internal f)), HOUT, ?_⟩
  exact Prod.ext HNAME rfl

@[rocq_alias LinkLibE.In_internal_fun_link_list]
theorem In_internal_fun_link_list (str : String) (f : Clight.function)
    (srcs : Coqlib.nlist Clight.program) (src srcall : Clight.program)
    (ND : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).Nodup) (nlist2list srcs))
    (IN1 : Coqlib.nIn src srcs)
    (IN2 : (str,
      ((Gfun (Ctypes.fundef.Internal f) :
        globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) ∈ get_genv src)
    (CLINK : link_list srcs = some srcall) :
    (str,
      ((Gfun (Ctypes.fundef.Internal f) :
        globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) ∈
      get_genv srcall := by
  induction srcs generalizing src srcall with
  | nbase p =>
      change p = src at IN1
      subst src
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      exact IN2
  | ncons p tail IH =>
      have HND : (p.prog_defs.map Prod.fst).Nodup ∧
          List.Forall (fun q => (q.prog_defs.map Prod.fst).Nodup)
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using ND
      change p = src ∨ Coqlib.nIn src tail at IN1
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          have HTAILND := link_list_nodup_prog tail pTail HND.2 Htail
          rcases IN1 with HEQ | HIN
          · subst src
            exact In_internal_fun_link str f p pTail p srcall
              (Or.inl rfl) HND.1 HTAILND IN2 CLINK
          · have HTAILMEM := IH src pTail HND.2 HIN IN2 Htail
            exact In_internal_fun_link str f p pTail pTail srcall
              (Or.inr rfl) HND.1 HTAILND HTAILMEM CLINK

@[rocq_alias LinkLibE.In_main_link]
theorem In_main_link (src src1 src2 srcall : Clight.program)
    (fd : Clight.function) (OR : src = src1 ∨ src = src2)
    (ND1 : (src1.prog_defs.map Prod.fst).Nodup)
    (ND2 : (src2.prog_defs.map Prod.fst).Nodup)
    (IN : (src.prog_main, Gfun (Ctypes.fundef.Internal fd)) ∈
      src.prog_defs)
    (CLINK : link src1 src2 = some srcall) :
    (srcall.prog_main, Gfun (Ctypes.fundef.Internal fd)) ∈
      srcall.prog_defs := by
  have HOUT := In_internal_fun_link_defs src src.prog_main fd
    src1 src2 srcall CLINK ND1 ND2 IN OR
  have HORDERS : Ctypes.linkorder_program src1 srcall ∧
      Ctypes.linkorder_program src2 srcall :=
    link_linkorder src1 src2 srcall CLINK
  have HMAIN : src.prog_main = srcall.prog_main := by
    rcases OR with HEQ | HEQ
    · subst src
      exact HORDERS.1.1.1
    · subst src
      exact HORDERS.2.1.1
  rw [← HMAIN]
  exact HOUT

@[rocq_alias LinkLibE.In_main_link_list]
theorem In_main_link_list (srcs : Coqlib.nlist Clight.program)
    (src srcall : Clight.program) (fd : Clight.function)
    (ND : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).Nodup) (nlist2list srcs))
    (IN1 : Coqlib.nIn src srcs)
    (IN2 : (src.prog_main, Gfun (Ctypes.fundef.Internal fd)) ∈
      src.prog_defs)
    (CLINK : link_list srcs = some srcall) :
    (srcall.prog_main, Gfun (Ctypes.fundef.Internal fd)) ∈
      srcall.prog_defs := by
  induction srcs generalizing src srcall fd with
  | nbase p =>
      change p = src at IN1
      subst src
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      exact IN2
  | ncons p tail IH =>
      have HND : (p.prog_defs.map Prod.fst).Nodup ∧
          List.Forall (fun q => (q.prog_defs.map Prod.fst).Nodup)
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using ND
      change p = src ∨ Coqlib.nIn src tail at IN1
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          have HTAILND := link_list_nodup_prog tail pTail HND.2 Htail
          rcases IN1 with HEQ | HIN
          · subst src
            exact In_main_link p p pTail srcall fd (Or.inl rfl)
              HND.1 HTAILND IN2 CLINK
          · have HTAILMAIN := IH src pTail fd HND.2 HIN IN2 Htail
            exact In_main_link pTail p pTail srcall fd (Or.inr rfl)
              HND.1 HTAILND HTAILMAIN CLINK

@[rocq_alias LinkLibE.compute_nodup]
theorem compute_nodup (l : List Clight.program)
    (CHK : List.Forall
      (fun p =>
        @decide ((p.prog_defs.map Prod.fst).Nodup)
          (Coqlib.list_norepet_dec
            (fun x y : ident => inferInstance) (p.prog_defs.map Prod.fst)) =
          true) l) :
    List.Forall (fun p => (p.prog_defs.map Prod.fst).Nodup) l := by
  induction l with
  | nil => trivial
  | cons p tail IH =>
      have HC :
          @decide ((p.prog_defs.map Prod.fst).Nodup)
              (Coqlib.list_norepet_dec
                (fun x y : ident => inferInstance)
                (p.prog_defs.map Prod.fst)) = true ∧
            List.Forall
              (fun q =>
                @decide ((q.prog_defs.map Prod.fst).Nodup)
                  (Coqlib.list_norepet_dec
                    (fun x y : ident => inferInstance)
                    (q.prog_defs.map Prod.fst)) = true)
              tail := by
        simpa only [List.forall_cons] using CHK
      rw [List.forall_cons]
      exact ⟨@of_decide_eq_true _
        (Coqlib.list_norepet_dec
          (fun x y : ident => inferInstance) (p.prog_defs.map Prod.fst))
        HC.1, IH HC.2⟩

@[rocq_alias LinkLibE.compute_in_list]
theorem compute_in_list (l : List Clight.program) (str : String)
    (x : Any.t.{0})
    (CHK : List.Forall
      (fun p =>
        (∃ n, find_idx
          (fun pair : String × Any.t.{0} => decide (str = pair.1))
          (get_genv p) = some (n, (str, x))) ∨
        find_idx
          (fun pair : String × Any.t.{0} => decide (str = pair.1))
          (get_genv p) = none) l) :
    List.Forall
      (fun p => (str, x) ∈ get_genv p ∨
        str ∉ (get_genv p).map Prod.fst) l := by
  induction l with
  | nil => trivial
  | cons p tail IH =>
      have HC :
          ((∃ n, find_idx
              (fun pair : String × Any.t.{0} => decide (str = pair.1))
              (get_genv p) = some (n, (str, x))) ∨
            find_idx
              (fun pair : String × Any.t.{0} => decide (str = pair.1))
              (get_genv p) = none) ∧
          List.Forall
            (fun q =>
              (∃ n, find_idx
                (fun pair : String × Any.t.{0} => decide (str = pair.1))
                (get_genv q) = some (n, (str, x))) ∨
              find_idx
                (fun pair : String × Any.t.{0} => decide (str = pair.1))
                (get_genv q) = none)
            tail := by
        simpa only [List.forall_cons] using CHK
      rw [List.forall_cons]
      constructor
      · rcases HC.1 with HFIND | HNONE
        · exact Or.inl (find_in (get_genv p) x str HFIND)
        · apply Or.inr
          intro HKEY
          rcases List.mem_map.mp HKEY with ⟨⟨key, value⟩, HENTRY, HEQ⟩
          change key = str at HEQ
          subst key
          have HSOME := (find_idx_in (get_genv p) str).mp
            ⟨value, HENTRY⟩
          rcases HSOME with ⟨result, HRESULT⟩
          rw [HNONE] at HRESULT
          contradiction
      · exact IH HC.2

@[rocq_alias LinkLibE.compute_disjoint]
theorem compute_disjoint (l : List String) (pl : List Clight.program)
    (CHK : List.Forall
      (fun p =>
        @decide ((get_fs p.prog_defs).Disjoint l)
          (Coqlib.list_disjoint_dec
            (fun x y : String => inferInstance) (get_fs p.prog_defs) l) =
          true) pl) :
    List.Forall (fun p => (get_fs p.prog_defs).Disjoint l) pl := by
  induction pl with
  | nil => trivial
  | cons p tail IH =>
      have HC :
          @decide ((get_fs p.prog_defs).Disjoint l)
              (Coqlib.list_disjoint_dec
                (fun x y : String => inferInstance) (get_fs p.prog_defs) l) =
              true ∧
            List.Forall
              (fun q =>
                @decide ((get_fs q.prog_defs).Disjoint l)
                  (Coqlib.list_disjoint_dec
                    (fun x y : String => inferInstance)
                    (get_fs q.prog_defs) l) = true)
              tail := by
        simpa only [List.forall_cons] using CHK
      rw [List.forall_cons]
      exact ⟨@of_decide_eq_true _
        (Coqlib.list_disjoint_dec
          (fun x y : String => inferInstance) (get_fs p.prog_defs) l)
        HC.1, IH HC.2⟩

@[rocq_alias LinkLibE.compute_align]
theorem compute_align (pl : List Clight.program)
    (CHK : List.Forall
      (fun p =>
        @decide
          (align_cond_prog
            (p.prog_defs.map (map_fst Clightdefs.string_of_ident))
            (p.prog_defs.map (map_fst Clightdefs.string_of_ident)))
          (align_cond_prog_dec
            (p.prog_defs.map (map_fst Clightdefs.string_of_ident))
            (p.prog_defs.map (map_fst Clightdefs.string_of_ident))) = true)
      pl) :
    List.Forall
      (fun p => align_cond_prog
        (p.prog_defs.map (map_fst Clightdefs.string_of_ident))
        (p.prog_defs.map (map_fst Clightdefs.string_of_ident))) pl := by
  induction pl with
  | nil => trivial
  | cons p tail IH =>
      have HC :
          @decide
              (align_cond_prog
                (p.prog_defs.map (map_fst Clightdefs.string_of_ident))
                (p.prog_defs.map (map_fst Clightdefs.string_of_ident)))
              (align_cond_prog_dec
                (p.prog_defs.map (map_fst Clightdefs.string_of_ident))
                (p.prog_defs.map (map_fst Clightdefs.string_of_ident))) =
              true ∧
            List.Forall
              (fun q =>
                @decide
                  (align_cond_prog
                    (q.prog_defs.map (map_fst Clightdefs.string_of_ident))
                    (q.prog_defs.map (map_fst Clightdefs.string_of_ident)))
                  (align_cond_prog_dec
                    (q.prog_defs.map (map_fst Clightdefs.string_of_ident))
                    (q.prog_defs.map (map_fst Clightdefs.string_of_ident))) =
                  true)
              tail := by
        simpa only [List.forall_cons] using CHK
      rw [List.forall_cons]
      constructor
      · exact @of_decide_eq_true _
          (align_cond_prog_dec
            (p.prog_defs.map (map_fst Clightdefs.string_of_ident))
            (p.prog_defs.map (map_fst Clightdefs.string_of_ident))) HC.1
      · exact IH HC.2

@[rocq_alias LinkLibE.compute_ident_in]
theorem compute_ident_in :
    ∀ (A : Type) (l : List (ident × A)) (x : A) (id : ident),
      (∃ n, find_idx
        (fun pair : ident × A => decide (id = pair.1)) l =
          some (n, (id, x))) →
      (id, x) ∈ l := by
  intro A l x id HFIND
  rcases HFIND with ⟨n, HFIND⟩
  induction l generalizing n with
  | nil =>
      rw [find_idx_red] at HFIND
      contradiction
  | cons head tail IH =>
      rcases head with ⟨id', x'⟩
      rw [find_idx_red] at HFIND
      by_cases HEQ : id = id'
      · simp only [HEQ, decide_true, ite_true, Option.some.injEq,
          Prod.mk.injEq] at HFIND
        rcases HFIND with ⟨_, _, HX⟩
        subst x'
        rw [← HEQ]
        exact List.mem_cons_self
      · simp only [HEQ, decide_false] at HFIND
        cases HTAIL : find_idx
            (fun pair : ident × A => decide (id = pair.1)) tail with
        | none =>
            rw [HTAIL] at HFIND
            contradiction
        | some result =>
            rcases result with ⟨n', pair⟩
            rcases pair with ⟨id'', x''⟩
            rw [HTAIL] at HFIND
            cases HFIND
            apply List.mem_cons_of_mem
            exact IH n' HTAIL

@[rocq_alias LinkLibE.sub_perm_filter]
theorem sub_perm_filter (A : Type) (f : A → Bool) (l : List A) :
    List.Subperm (l.filter f) l := by
  exact List.filter_sublist.subperm

@[rocq_alias LinkLibE.sub_perm_map]
theorem sub_perm_map (A B : Type) (f : A → B) (l l' : List A)
    (H : List.Subperm l l') :
    List.Subperm (l.map f) (l'.map f) := by
  rcases H with ⟨middle, HPERM, HSUB⟩
  exact ⟨middle.map f, HPERM.map f, HSUB.map f⟩

@[rocq_alias LinkLibE.Linkable]
class Linkable (nl : Coqlib.nlist Clight.program) (main_str : String) where
  prog : Clight.program
  is_linked : link_list nl = some prog
  check_nodup : List.Forall
    (fun p => (p.prog_defs.map Prod.fst).Nodup) (nlist2list nl)
  check_wf_ident : List.Forall
    (fun p => (p.prog_defs.map Prod.fst).all chk_ident = true)
    (nlist2list nl)
  check_main : List.Forall
    (fun p => p.prog_main = Clightdefs.ident_of_string main_str)
    (nlist2list nl)

@[rocq_alias LinkLibE.program_in]
def program_in (x : fname) : Coqlib.nlist Clight.program → Prop
  | .nbase a => x ∈ (get_fs a.prog_defs).map fname.funid
  | .ncons hd tl =>
      x ∈ (get_fs hd.prog_defs).map fname.funid ∨ program_in x tl

@[rocq_alias LinkLibE.compile_wf_fns]
theorem compile_wf_fns
    {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
    (sp : specmap.{0} «Σ») (prog : Clight.program)
    (genv : GEnv.t.{0}) (ce : cp_cenv) («public» : List String) :
    FinMap.map_Forall (fun _ v => is_Some v)
      (Mod.fnsems
        (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp
          (compile («Σ» := «Σ») prog genv ce «public»))) := by
  change FinMap.map_Forall (M := GMap fname) (fun _ v => is_Some v)
    (Std.ExtTreeMap.map
      (fun _ => Option.map
        (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp))
      (get_fnsems ce genv «public» prog.prog_defs))
  induction prog.prog_defs with
  | nil =>
      unfold FinMap.map_Forall PartialMap.all
      intro k v HLOOK
      change (Std.ExtTreeMap.map _ (∅ : GMap fname (Option (fnsem_type.{0} «Σ»))))[k]? = some v at HLOOK
      rw [Std.ExtTreeMap.getElem?_map] at HLOOK
      simp at HLOOK
  | cons hd defs IH =>
      rcases hd with ⟨gn, gd⟩
      cases gd with
      | Gvar v =>
          simpa only [get_fnsems] using IH
      | Gfun fd =>
          cases fd with
          | Internal f =>
              rw [get_fnsems]
              unfold FinMap.map_Forall PartialMap.all at IH ⊢
              intro k v HLOOK
              change (Std.ExtTreeMap.map _ _)[k]? = some v at HLOOK
              rw [Std.ExtTreeMap.getElem?_map] at HLOOK
              cases HSRC : (PartialMap.insert
                  (get_fnsems ce genv «public» defs)
                  (fname.funid (Clightdefs.string_of_ident gn))
                  (some (msk_real (msk_scp [] msk_true),
                    (none, cfunU (E := crisE.{0} «Σ»)
                      (fntyp (List val) val)
                      (Variadic.interp_function genv ce «public» f .U)))))[k]? with
              | none =>
                  simp only [HSRC, Option.map_none, reduceCtorEq] at HLOOK
              | some a =>
                  rw [HSRC] at HLOOK
                  simp only [Option.map_some, Option.some.injEq] at HLOOK
                  subst v
                  have HSRC' :
                      PartialMap.get? (M := GMap fname)
                        (PartialMap.insert
                          (get_fnsems ce genv «public» defs)
                          (fname.funid (Clightdefs.string_of_ident gn))
                          (some (msk_real (msk_scp [] msk_true),
                            (none, cfunU (E := crisE.{0} «Σ»)
                              (fntyp (List val) val)
                              (Variadic.interp_function genv ce «public» f .U))))) k = some a := HSRC
                  rcases (Iris.Std.lookup_insert_Some.mp HSRC') with
                    HNEW | HTAIL
                  · rcases HNEW with ⟨_, HNEW⟩
                    subst a
                    exact ⟨_, rfl⟩
                  · rcases HTAIL with ⟨_, HTAIL⟩
                    apply IH k (Option.map
                      (SMod.fnsem_to_mod
                        (Γ := Γ) (α := α) (β := β) sp) a)
                    change (Std.ExtTreeMap.map _ _)[k]? = _
                    rw [Std.ExtTreeMap.getElem?_map]
                    change Option.map _
                      (PartialMap.get? (M := GMap fname)
                        (get_fnsems ce genv «public» defs) k) = _
                    rw [HTAIL]
                    rfl
          | External ef args res cc =>
              simpa only [get_fnsems] using IH

private theorem linked_get_fs_mem (src1 src2 srcall : Clight.program)
    (ND1 : (src1.prog_defs.map Prod.fst).Nodup)
    (ND2 : (src2.prog_defs.map Prod.fst).Nodup)
    (CLINK : link src1 src2 = some srcall) (s : String)
    (HIN : s ∈ get_fs src1.prog_defs ∨ s ∈ get_fs src2.prog_defs) :
    s ∈ get_fs srcall.prog_defs := by
  rcases HIN with HIN | HIN
  · unfold get_fs at HIN
    rcases List.mem_map.mp HIN with ⟨⟨id, gd⟩, HFILTER, HNAME⟩
    rcases List.mem_filter.mp HFILTER with ⟨HRAW, HINTERNAL⟩
    cases gd with
    | Gvar v =>
        simp only [funsem_filter] at HINTERNAL
        exact Bool.noConfusion HINTERNAL
    | Gfun fd =>
        cases fd with
        | External ef args res cc =>
            simp only [funsem_filter] at HINTERNAL
            exact Bool.noConfusion HINTERNAL
        | Internal f =>
            have HNAME' : Clightdefs.string_of_ident id = s := by
              simpa only [Function.comp_apply] using HNAME
            clear HNAME
            subst s
            apply mem_get_fs_of_internal srcall.prog_defs id f
            exact In_internal_fun_link_defs src1 id f src1 src2 srcall
              CLINK ND1 ND2 HRAW (Or.inl rfl)
  · unfold get_fs at HIN
    rcases List.mem_map.mp HIN with ⟨⟨id, gd⟩, HFILTER, HNAME⟩
    rcases List.mem_filter.mp HFILTER with ⟨HRAW, HINTERNAL⟩
    cases gd with
    | Gvar v =>
        simp only [funsem_filter] at HINTERNAL
        exact Bool.noConfusion HINTERNAL
    | Gfun fd =>
        cases fd with
        | External ef args res cc =>
            simp only [funsem_filter] at HINTERNAL
            exact Bool.noConfusion HINTERNAL
        | Internal f =>
            have HNAME' : Clightdefs.string_of_ident id = s := by
              simpa only [Function.comp_apply] using HNAME
            clear HNAME
            subst s
            apply mem_get_fs_of_internal srcall.prog_defs id f
            exact In_internal_fun_link_defs src2 id f src1 src2 srcall
              CLINK ND1 ND2 HRAW (Or.inr rfl)

private theorem linked_get_fs_map_iff (src1 src2 srcall : Clight.program)
    (ND1 : (src1.prog_defs.map Prod.fst).Nodup)
    (ND2 : (src2.prog_defs.map Prod.fst).Nodup)
    (CLINK : link src1 src2 = some srcall) (x : fname) :
    x ∈ (get_fs srcall.prog_defs).map fname.funid ↔
      x ∈ (get_fs src1.prog_defs).map fname.funid ∨
      x ∈ (get_fs src2.prog_defs).map fname.funid := by
  constructor
  · intro HOUT
    rcases List.mem_map.mp HOUT with ⟨s, HS, HX⟩
    rcases linked_get_fs_origin src1 src2 srcall CLINK s HS with
      HLEFT | HRIGHT
    · exact Or.inl (List.mem_map.mpr ⟨s, HLEFT, HX⟩)
    · exact Or.inr (List.mem_map.mpr ⟨s, HRIGHT, HX⟩)
  · intro HIN
    rcases HIN with HLEFT | HRIGHT
    · rcases List.mem_map.mp HLEFT with ⟨s, HS, HX⟩
      apply List.mem_map.mpr
      exact ⟨s, linked_get_fs_mem src1 src2 srcall ND1 ND2 CLINK s
        (Or.inl HS), HX⟩
    · rcases List.mem_map.mp HRIGHT with ⟨s, HS, HX⟩
      apply List.mem_map.mpr
      exact ⟨s, linked_get_fs_mem src1 src2 srcall ND1 ND2 CLINK s
        (Or.inr HS), HX⟩

private theorem link_list_get_fs_map_iff
    (srcs : Coqlib.nlist Clight.program) (srcall : Clight.program)
    (ND : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).Nodup) (nlist2list srcs))
    (CLINK : link_list srcs = some srcall) (x : fname) :
    x ∈ (get_fs srcall.prog_defs).map fname.funid ↔ program_in x srcs := by
  induction srcs generalizing srcall with
  | nbase p =>
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      rfl
  | ncons p tail IH =>
      have HND : (p.prog_defs.map Prod.fst).Nodup ∧
          List.Forall (fun q => (q.prog_defs.map Prod.fst).Nodup)
            (nlist2list tail) := by
        simpa only [nlist2list, List.forall_cons] using ND
      simp only [link_list] at CLINK
      cases Htail : link_list tail with
      | none =>
          rw [Htail] at CLINK
          contradiction
      | some pTail =>
          rw [Htail] at CLINK
          have HTAILND := link_list_nodup_prog tail pTail HND.2 Htail
          rw [linked_get_fs_map_iff p pTail srcall HND.1 HTAILND
            CLINK x]
          rw [IH pTail HND.2 Htail]
          rfl

@[rocq_alias LinkLibE.set_unfold_program_in]
instance set_unfold_program_in
    {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
    {nl : Coqlib.nlist Clight.program} {main_str : String}
    [LINK : Linkable nl main_str]
    (x : fname) (sp : specmap.{0} «Σ») (genv : GEnv.t.{0})
    (ce : cp_cenv) («public» : List String) :
    SetUnfoldElemOf x
      (FinMapDom.dom
        (Mod.fnsems
          (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp
            (compile («Σ» := «Σ») LINK.prog genv ce «public»))))
      (program_in x nl) where
  set_unfold_elem_of := by
    have HDOM_NATIVE :
        FinMapDom.dom (M := GMap fname)
          (Std.ExtTreeMap.map
            (fun _ => Option.map
              (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp))
            (get_fnsems («Σ» := «Σ») ce genv «public»
              LINK.prog.prog_defs)) =
          FinMapDom.dom (M := GMap fname)
            (get_fnsems («Σ» := «Σ») ce genv «public»
              LINK.prog.prog_defs) := by
      funext k
      apply propext
      change ((Std.ExtTreeMap.map _ _)[k]?).isSome = true ↔
        (get_fnsems («Σ» := «Σ») ce genv «public»
          LINK.prog.prog_defs)[k]?.isSome = true
      rw [Std.ExtTreeMap.getElem?_map]
      cases (get_fnsems («Σ» := «Σ») ce genv «public»
        LINK.prog.prog_defs)[k]? <;> rfl
    have HDOM :
        FinMapDom.dom
          (Mod.fnsems
            (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp
              (compile («Σ» := «Σ») LINK.prog genv ce «public»))) =
          FinMapDom.dom
            (get_fnsems («Σ» := «Σ») ce genv «public»
              LINK.prog.prog_defs) := HDOM_NATIVE
    rw [HDOM, get_fnsems_get_fs]
    exact link_list_get_fs_map_iff nl LINK.prog LINK.check_nodup
      LINK.is_linked x

@[rocq_alias LinkLibE.set_unfold_elem_of_union_with]
instance set_unfold_elem_of_union_with
    {K : Type} [DecidableEq K] [Iris.Std.Countable K]
    [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (V : Type) (Q1 Q2 : Prop) (m1 m2 : GMap K (Option V)) (x : K)
    [H1 : SetUnfoldElemOf x (FinMapDom.dom m1) Q1]
    [H2 : SetUnfoldElemOf x (FinMapDom.dom m2) Q2] :
    SetUnfoldElemOf x (FinMapDom.dom (union_with_uwnd m1 m2))
      (Q1 ∨ Q2) where
  set_unfold_elem_of := by
    rw [dom_union_with]
    constructor
    · intro H
      rcases H with H | H
      · exact Or.inl (H1.set_unfold_elem_of.mp H)
      · exact Or.inr (H2.set_unfold_elem_of.mp H)
    · intro H
      rcases H with H | H
      · exact Or.inl (H1.set_unfold_elem_of.mpr H)
      · exact Or.inr (H2.set_unfold_elem_of.mpr H)

/- Lean counterparts of the three local `Ltac` definitions at this point in
the baseline.  Keep the decomposition structural: each application of
`Mod.add_wf` exposes one module at a time, and the concrete map obligations
are normalized only after that decomposition. -/
private theorem fnsems_ofList_map_Forall
    {«Σ» : GRA.{1}}
    (P : fname → Option (fnsem_type.{0} «Σ») → Prop)
    (l : List (fname × Option (fnsem_type.{0} «Σ»)))
    (ALL : ∀ k v, (k, v) ∈ l → P k v) :
    FinMap.map_Forall P
      (PartialMap.ofList l : fnsemmap.{0} «Σ») := by
  intro k v Hlookup
  induction l generalizing k v with
  | nil =>
      change PartialMap.get? (∅ : fnsemmap.{0} «Σ») k = some v at Hlookup
      rw [Iris.Std.lookup_empty] at Hlookup
      contradiction
  | cons hd l ih =>
      rcases hd with ⟨i, x⟩
      rw [Iris.Std.LawfulPartialMap.ofList_cons,
        Iris.Std.lookup_insert_Some] at Hlookup
      rcases Hlookup with ⟨Hik, Hx⟩ | ⟨_, Htail⟩
      · subst k
        subst v
        exact ALL i x (by simp)
      · apply ih
        · intro k' v' Hin
          exact ALL k' v' (by simp [Hin])
        · exact Htail

private theorem fnsems_elem_dom_ofList
    {«Σ» : GRA.{1}}
    (l : List (fname × Option (fnsem_type.{0} «Σ»))) (k : fname) :
    k ∈ FinMapDom.dom (PartialMap.ofList l : fnsemmap.{0} «Σ») ↔
      k ∈ l.map Prod.fst := by
  induction l with
  | nil =>
      unfold PartialMap.ofList
      simp only [List.foldr, List.map_nil, List.not_mem_nil]
      rw [Iris.Std.elem_of_dom]
      change
        (PartialMap.get? (∅ : fnsemmap.{0} «Σ») k).isSome = true ↔ False
      rw [Iris.Std.lookup_empty]
      simp only [Option.isSome_none, Bool.false_eq_true]
  | cons hd l ih =>
      rcases hd with ⟨i, x⟩
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.elem_of_dom]
      rw [Iris.Std.lookup_insert_is_Some]
      simp only [List.map_cons, List.mem_cons]
      constructor
      · rintro (rfl | ⟨_, Htail⟩)
        · exact Or.inl rfl
        · exact Or.inr (ih.mp Htail)
      · rintro (rfl | Htail)
        · exact Or.inl rfl
        · by_cases Hik : i = k
          · exact Or.inl Hik
          · exact Or.inr ⟨Hik, ih.mpr Htail⟩

private theorem map_Forall_isSome_of_is_Some
    {«Σ» : GRA.{1}}
    {m : GMap fname (Option (mod_fnsem.{0} «Σ»))}
    (H : FinMap.map_Forall (fun _ v => is_Some v) m) :
    FinMap.map_Forall (fun _ v => v.isSome = true) m := by
  intro k v Hlookup
  rcases H k v Hlookup with ⟨x, rfl⟩
  rfl

theorem memI_wf
    {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
    (genv : GEnv.t.{0}) :
    Mod.wf
      (MemI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        genv) := by
  apply Mod.mk_wf
  · unfold MemI.t SMod.to_mod Mod.fnsems SMod.fnsems
    rw [cStart_map_Forall_extTreeMap_map]
    unfold MemI.Mod MemI.fnsems
    apply fnsems_ofList_map_Forall
    intro k v H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at H
    rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H
    all_goals
      injection H with Hk Hv
      subst k
      subst v
      rfl
  · change MemI.scopes.Nodup
    unfold MemI.scopes
    prove_nodup

theorem extI_wf
    {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
    (itr_extcall :
      String × signature × List val → itree (crisE.{0} «Σ») val)
    (itr_inline :
      String × signature × List val → itree (crisE.{0} «Σ») val) :
    Mod.wf
      (ExtI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        itr_extcall itr_inline) := by
  apply Mod.mk_wf
  · unfold ExtI.t SMod.to_mod Mod.fnsems SMod.fnsems
    rw [cStart_map_Forall_extTreeMap_map]
    unfold ExtI.Mod ExtI.fnsems
    apply fnsems_ofList_map_Forall
    intro k v H
    simp only [List.mem_cons, List.not_mem_nil, or_false] at H
    rcases H with H | H
    all_goals
      injection H with Hk Hv
      subst k
      subst v
      rfl
  · change ([] : List String).Nodup
    exact List.Pairwise.nil

theorem extI_default_wf
    {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] :
    Mod.wf
      (ExtI.Default
        (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) := by
  unfold ExtI.Default
  apply extI_wf

theorem compile_wf
    {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
    (sp : specmap.{0} «Σ») (prog : Clight.program)
    (genv : GEnv.t.{0}) (ce : cp_cenv) («public» : List String) :
    Mod.wf
      (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp
        (compile («Σ» := «Σ») prog genv ce «public»)) := by
  apply Mod.mk_wf
  · apply map_Forall_isSome_of_is_Some
    apply compile_wf_fns
  · change ([] : List String).Nodup
    exact List.Pairwise.nil

/- `set_unfold` in Coq sees through `dom (list_to_map ...)` directly.  These
three instances expose the corresponding finite domains without unfolding
the (large) function bodies stored in the maps. -/
instance set_unfold_extI_fnsems
    {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
    (x : fname) :
    SetUnfoldElemOf x
      (FinMapDom.dom
        (Mod.fnsems
          (ExtI.Default
            (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))))
      (x ∈
        [fname.funid (fn_name ExtCallName.external_call),
         fname.funid (fn_name ExtCallName.inline_asm)]) where
  set_unfold_elem_of := by
    unfold ExtI.Default ExtI.t
    rw [cStart_dom_to_mod]
    unfold ExtI.Mod SMod.fnsems ExtI.fnsems
    rw [fnsems_elem_dom_ofList]
    simp only [List.map_cons, List.map_nil]

instance set_unfold_memI_fnsems
    {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
    (x : fname) (genv : GEnv.t.{0}) :
    SetUnfoldElemOf x
      (FinMapDom.dom
        (Mod.fnsems
          (MemI.t
            (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            genv)))
      (x ∈
        [fname.funid (fn_name MemName.init_mem),
         fname.funid (fn_name MemName.salloc),
         fname.funid (fn_name MemName.sfree),
         fname.funid (fn_name MemName.load),
         fname.funid (fn_name MemName.store),
         fname.funid (fn_name MemName.sub_ptr),
         fname.funid (fn_name MemName.cmp_ptr),
         fname.funid (fn_name MemName.get_valid_ptr),
         fname.funid (fn_name MemName.non_null),
         fname.funid (fn_name MemName.malloc),
         fname.funid (fn_name MemName.free),
         fname.funid (fn_name MemName.memcpy),
         fname.funid (fn_name MemName.capture)]) where
  set_unfold_elem_of := by
    unfold MemI.t
    rw [cStart_dom_to_mod]
    unfold MemI.Mod SMod.fnsems MemI.fnsems
    rw [fnsems_elem_dom_ofList]
    simp only [List.map_cons, List.map_nil]

instance set_unfold_initI_fnsems
    {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
    (x : fname) (prog : Clight.program) (genv : GEnv.t.{0}) :
    SetUnfoldElemOf x
      (FinMapDom.dom
        (Mod.fnsems
          (InitI.t
            (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            prog genv)))
      (x = fname.entry) where
  set_unfold_elem_of := by
    unfold InitI.t
    rw [cStart_dom_to_mod]
    unfold InitI.Mod SMod.fnsems
    rw [Iris.Std.dom_singleton]
    exact eq_comm

theorem clight_elem_dom_fnsems_add
    {«Σ» : GRA.{1}} (m1 m2 : Mod.t.{0} «Σ») (f : fname) :
    f ∈ FinMapDom.dom (Mod.fnsems (m1 ★ m2)) ↔
      f ∈ FinMapDom.dom (Mod.fnsems m1) ∨
      f ∈ FinMapDom.dom (Mod.fnsems m2) := by
  change
    FinMapDom.dom (Mod.fnsems (m1 ★ m2)) f ↔
      FinMapDom.dom (Mod.fnsems m1) f ∨
      FinMapDom.dom (Mod.fnsems m2) f
  rw [Mod.dom_fnsems_add]
  rfl

macro "_clight_solve_mod_disjoint" : tactic =>
  `(tactic|
    (apply Iris.Std.map_disjoint_dom_2
     intro fn Hleft Hright
     set_unfold in Hleft
     repeat rw [clight_elem_dom_fnsems_add] at Hright
     set_unfold in Hright
     simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at Hleft Hright
     try simp only [program_in] at Hright
     repeat' (rcases Hleft with Hleft | Hleft)
     all_goals
       exact (by native_decide : ¬ _) Hright))

macro "_clight_solve_scope_nodup" : tactic =>
  `(tactic|
    (dsimp only [Mod.scopes, Mod.add, InitI.t, MemI.t, ExtI.Default,
       ExtI.t, SMod.to_mod, SMod.scopes, InitI.Mod, MemI.Mod, ExtI.Mod,
       compile]
     unfold MemI.scopes
     native_decide))

public meta def clightSolveSoleWfGoal
    (goal : MVarId) : TacticM (List MVarId) := do
  let target ← goal.withContext do
    instantiateMVars (← goal.getType)
  if CRIS.cStartContainsConstDeep ``MemI.t target then
    return ← CRIS.runInitOnGoalOpaque goal
      (← `(tactic| apply memI_wf))
  if CRIS.cStartContainsConstDeep ``ExtI.Default target then
    return ← CRIS.runInitOnGoalOpaque goal
      (← `(tactic| apply extI_default_wf))
  if CRIS.cStartContainsConstDeep ``ExtI.t target then
    return ← CRIS.runInitOnGoalOpaque goal
      (← `(tactic| apply extI_wf))
  if CRIS.cStartContainsConstDeep ``compile target then
    return ← CRIS.runInitOnGoalOpaque goal
      (← `(tactic| apply compile_wf))
  let generated ← CRIS.runInitOnGoalOpaque goal
    (← `(tactic| apply Mod.mk_wf))
  match generated with
  | fnsWf :: scopesNodup :: more =>
      let fnsGoals ← CRIS.runInitOnGoalOpaque fnsWf
        (← `(tactic| _cStart_mod_nodup))
      let nodupGoals ← CRIS.runInitOnGoalOpaque scopesNodup
        (← `(tactic| (prove_nodup; _cStart_try_mod_tac)))
      return fnsGoals ++ nodupGoals ++ more
  | _ =>
      throwError "solve_sole_wf: `Mod.mk_wf` produced an unexpected goal shape"

elab "solve_sole_wf" : tactic => do
  match ← getUnsolvedGoals with
  | [] => throwError "solve_sole_wf: no goals"
  | goal :: rest =>
      let generated ← clightSolveSoleWfGoal goal
      setGoals (generated ++ rest)

public meta partial def clightWfDecomposeGoal
    (goal : MVarId) : TacticM (List MVarId) := do
  goal.withContext do
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    unless target.getAppFn.constName? == some ``Mod.wf do
      return [goal]
    let args := target.getAppArgs
    unless 1 ≤ args.size do
      return [goal]
    let md ← CRIS.cStartExposeReducibleHeadUntil [``Mod.add] args.back!
    if md.consumeMData.getAppFn.constName? == some ``Mod.add then
      let generated ← CRIS.runInitOnGoalOpaque goal
        (← `(tactic| apply Mod.add_wf))
      match generated with
      | leftWf :: rightWf :: disjoint :: scopesNodup :: more =>
          let leftGoals ← clightWfDecomposeGoal leftWf
          let rightGoals ← clightWfDecomposeGoal rightWf
          let nodupGoals ← CRIS.runInitOnGoalOpaque scopesNodup
            (← `(tactic| (prove_nodup; _cStart_try_mod_tac)))
          return leftGoals ++ rightGoals ++ [disjoint] ++ nodupGoals ++ more
      | _ =>
          throwError "wf_decompose: `Mod.add_wf` produced an unexpected goal shape"
    else
      let saved ← saveState
      try
        CRIS.runInitOnGoalOpaque goal (← `(tactic| solve_sole_wf))
      catch _ =>
        saved.restore
        return [goal]

elab "wf_decompose" : tactic => do
  match ← getUnsolvedGoals with
  | [] => throwError "wf_decompose: no goals"
  | goal :: rest =>
      let generated ← clightWfDecomposeGoal goal
      setGoals (generated ++ rest)

public meta def clightSolveWfSideGoal
    (goal : MVarId) : TacticM (List MVarId) := do
  let target ← goal.withContext do
    instantiateMVars (← goal.getType)
  if CRIS.cStartContainsConstDeep ``PartialMap.disjoint target then
    CRIS.runInitOnGoalOpaque goal
      (← `(tactic| _clight_solve_mod_disjoint))
  else
    CRIS.runInitOnGoalOpaque goal
      (← `(tactic| _clight_solve_scope_nodup))

elab "clight_solve_wf" : tactic => do
  match ← getUnsolvedGoals with
  | [] => throwError "clight_solve_wf: no goals"
  | goal :: rest =>
      let decomposed ← clightWfDecomposeGoal goal
      let mut generated : List MVarId := []
      for sideGoal in decomposed do
        generated := generated ++ (← clightSolveWfSideGoal sideGoal)
      setGoals (generated ++ rest)

@[rocq_alias LinkLibE.SolveSig]
class SolveSig {nl : Coqlib.nlist Clight.program} {main_fn : String}
    [LINK : Linkable nl main_fn] (sg : GEnv.t.{0}) : Prop where
  solve_sig : List.Subset sg (get_genv LINK.prog)

@[rocq_alias LinkLibE.SolveSig_apply]
theorem SolveSig_apply {nl : Coqlib.nlist Clight.program} {main_fn : String}
    [LINK : Linkable nl main_fn] {sg : GEnv.t.{0}}
    [SOLVE : SolveSig (nl := nl) (main_fn := main_fn) sg] :
    List.Subset sg (get_genv LINK.prog) := by
  exact SOLVE.solve_sig

@[rocq_alias LinkLibE.SolveSigIn]
class SolveSigIn {nl : Coqlib.nlist Clight.program} {main_fn : String}
    [LINK : Linkable nl main_fn] (x : String × Any.t.{0}) : Prop where
  in_proof : x ∈ get_genv LINK.prog

@[rocq_alias LinkLibE.SolveSigDecompose]
instance SolveSigDecompose
    {nl : Coqlib.nlist Clight.program} {main_fn : String}
    [LINK : Linkable nl main_fn] {t : GEnv.t.{0}} {h : String × Any.t.{0}}
    [TAIL : SolveSig (nl := nl) (main_fn := main_fn) t]
    [HEAD : SolveSigIn (nl := nl) (main_fn := main_fn) h] :
    SolveSig (nl := nl) (main_fn := main_fn) (h :: t) where
  solve_sig := by
    intro x HX
    rcases List.mem_cons.mp HX with HEQ | HX
    · subst x
      exact HEAD.in_proof
    · exact TAIL.solve_sig HX

@[rocq_alias LinkLibE.SolveSigBase]
instance SolveSigBase
    {nl : Coqlib.nlist Clight.program} {main_fn : String}
    [LINK : Linkable nl main_fn] :
    SolveSig (nl := nl) (main_fn := main_fn) [] where
  solve_sig := by
    intro x HX
    exact (List.not_mem_nil HX).elim

@[rocq_alias LinkLibE.KeyExclusive]
class KeyExclusive {nl : Coqlib.nlist Clight.program} {main_fn : String}
    [LINK : Linkable nl main_fn] (fn : String) (x : Any.t.{0}) : Prop where
  key_exclusive : List.Forall
    (fun p : Clight.program =>
      (fn, x) ∈ get_genv p ∨ fn ∉ (get_genv p).map Prod.fst)
    (nlist2list nl)

/- Coq discharges `KeyExclusive` through a `Hint Extern` followed by
`compute_in_list`.  Lean has no corresponding extensible hint database, so
the same constructor proof is exposed as a small tactic used by
`solve_side_conditions` below.  Each generated program is reduced in its own
goal, which keeps elaboration incremental. -/
macro "_clight_solve_key_exclusive" : tactic =>
  `(tactic|
    (constructor
     apply compute_in_list
     simp only [nlist2list, List.forall_cons]
     repeat' apply And.intro
     all_goals
       first
       | trivial
       | exact Or.inl ⟨_, rfl⟩
       | exact Or.inr rfl))

@[rocq_alias LinkLibE.SolveSigInAmong]
class SolveSigInAmong (fn : String) (x : Any.t.{0})
    (nl : Coqlib.nlist Clight.program) : Prop where
  solve_sig_in_among :
    ∃ p, Coqlib.nIn p nl ∧ (fn, x) ∈ get_genv p

@[rocq_alias LinkLibE.SolveSigInAmongID]
class SolveSigInAmongID (x : globdef Clight.fundef Ctypes.type)
    (nl : Coqlib.nlist Clight.program) : Prop where
  solve_sig_in_among_id :
    ∃ p, Coqlib.nIn p nl ∧ (p.prog_main, x) ∈ p.prog_defs

/- Typeclass search deliberately uses only reducible unfolding and therefore
cannot see deeply enough into CompCert-generated `prog_defs`/`get_genv`
constants.  These private bridge lemmas express the same `Get` cases as the
baseline instances, using its computational `find_idx` witnesses. -/
private theorem solveSigInAmong_find_get
    {fn : String} {x : Any.t.{0}} {p : Clight.program}
    {nl : Coqlib.nlist Clight.program}
    (FIND : ∃ n, find_idx
      (fun pair : String × Any.t.{0} => decide (fn = pair.1))
      (get_genv p) = some (n, (fn, x))) :
    SolveSigInAmong fn x (Coqlib.ncons p nl) := by
  constructor
  exact ⟨p, Or.inl rfl, find_in (get_genv p) x fn FIND⟩

private theorem solveSigInAmong_find_base
    {fn : String} {x : Any.t.{0}} {p : Clight.program}
    (FIND : ∃ n, find_idx
      (fun pair : String × Any.t.{0} => decide (fn = pair.1))
      (get_genv p) = some (n, (fn, x))) :
    SolveSigInAmong fn x (Coqlib.nbase p) := by
  constructor
  exact ⟨p, rfl, find_in (get_genv p) x fn FIND⟩

private theorem tcElemOf_mem.{u} {A : Type u} {x : A} {l : List A}
    (H : TCElemOf x l) : x ∈ l := by
  cases H with
  | here => exact List.mem_cons_self
  | further H => exact List.mem_cons.mpr (Or.inr (tcElemOf_mem H))

@[rocq_alias LinkLibE.SolveSigInAmongIDPass]
instance SolveSigInAmongIDPass
    {x : globdef Clight.fundef Ctypes.type}
    {nl : Coqlib.nlist Clight.program}
    [H : SolveSigInAmongID x nl] (p : Clight.program) :
    SolveSigInAmongID x (Coqlib.ncons p nl) where
  solve_sig_in_among_id := by
    rcases H.solve_sig_in_among_id with ⟨q, HQ, HMEM⟩
    exact ⟨q, Or.inr HQ, HMEM⟩

@[rocq_alias LinkLibE.SolveSigInAmongIDGet]
instance SolveSigInAmongIDGet
    {p : Clight.program} {x : globdef Clight.fundef Ctypes.type}
    [H : TCElemOf (p.prog_main, x) p.prog_defs]
    (nl : Coqlib.nlist Clight.program) :
    SolveSigInAmongID x (Coqlib.ncons p nl) where
  solve_sig_in_among_id := by
    exact ⟨p, Or.inl rfl, tcElemOf_mem H⟩

@[rocq_alias LinkLibE.SolveSigInAmongIDBase]
instance SolveSigInAmongIDBase
    {p : Clight.program} {x : globdef Clight.fundef Ctypes.type}
    [H : TCElemOf (p.prog_main, x) p.prog_defs] :
    SolveSigInAmongID x (Coqlib.nbase p) where
  solve_sig_in_among_id := by
    exact ⟨p, rfl, tcElemOf_mem H⟩

@[rocq_alias LinkLibE.SolveSigInAmongPass]
instance SolveSigInAmongPass
    {fn : String} {x : Any.t.{0}} {nl : Coqlib.nlist Clight.program}
    [H : SolveSigInAmong fn x nl] (p : Clight.program) :
    SolveSigInAmong fn x (Coqlib.ncons p nl) where
  solve_sig_in_among := by
    rcases H.solve_sig_in_among with ⟨q, HQ, HMEM⟩
    exact ⟨q, Or.inr HQ, HMEM⟩

@[rocq_alias LinkLibE.SolveSigInAmongGet]
instance SolveSigInAmongGet
    {fn : String} {x : Any.t.{0}} {p : Clight.program}
    [H : TCElemOf (fn, x) (get_genv p)]
    (nl : Coqlib.nlist Clight.program) :
    SolveSigInAmong fn x (Coqlib.ncons p nl) where
  solve_sig_in_among := by
    exact ⟨p, Or.inl rfl, tcElemOf_mem H⟩

@[rocq_alias LinkLibE.SolveSigInAmongBase]
instance SolveSigInAmongBase
    {fn : String} {x : Any.t.{0}} {p : Clight.program}
    [H : TCElemOf (fn, x) (get_genv p)] :
    SolveSigInAmong fn x (Coqlib.nbase p) where
  solve_sig_in_among := by
    exact ⟨p, rfl, tcElemOf_mem H⟩

@[rocq_alias LinkLibE.SolveSigIn_external]
instance SolveSigIn_external
    {nl : Coqlib.nlist Clight.program} {main_str fn : String}
    [LINK : Linkable nl main_str]
    {ef : external_function} {ts : typelist} {t : Ctypes.type}
    {cc : calling_convention}
    [KEY : KeyExclusive (nl := nl) (main_fn := main_str) fn
      (((Gfun (Ctypes.fundef.External ef ts t cc) :
        globdef Clight.fundef Ctypes.type)↑ : Any.t.{0}))]
    [AMONG : SolveSigInAmong fn
      (((Gfun (Ctypes.fundef.External ef ts t cc) :
        globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) nl] :
    SolveSigIn (nl := nl) (main_fn := main_str)
      (fn, ((Gfun (Ctypes.fundef.External ef ts t cc) :
        globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) where
  in_proof := by
    rcases AMONG.solve_sig_in_among with ⟨p, HP, HIN⟩
    exact In_all_link_list fn
      (((Gfun (Ctypes.fundef.External ef ts t cc) :
        globdef Clight.fundef Ctypes.type)↑ : Any.t.{0}))
      p nl LINK.prog LINK.check_nodup LINK.check_wf_ident
      KEY.key_exclusive HP HIN LINK.is_linked

@[rocq_alias LinkLibE.SolveSigIn_internal]
instance SolveSigIn_internal
    {nl : Coqlib.nlist Clight.program} {main_str fn : String}
    [LINK : Linkable nl main_str] {f : Clight.function}
    [AMONG : SolveSigInAmong fn
      (((Gfun (Ctypes.fundef.Internal f) :
        globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) nl] :
    SolveSigIn (nl := nl) (main_fn := main_str)
      (fn, ((Gfun (Ctypes.fundef.Internal f) :
        globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) where
  in_proof := by
    rcases AMONG.solve_sig_in_among with ⟨p, HP, HIN⟩
    exact In_internal_fun_link_list fn f nl p LINK.prog
      LINK.check_nodup HP HIN LINK.is_linked

macro "_clight_solve_sig_in_among" : tactic =>
  `(tactic|
    (repeat'
      (first
       | (apply solveSigInAmong_find_get
          exact ⟨_, rfl⟩)
       | refine @SolveSigInAmongPass _ _ _ ?_ _
       | (apply solveSigInAmong_find_base
          exact ⟨_, rfl⟩))))

macro "_clight_solve_tcelem_raw" : tactic =>
  `(tactic|
    ((repeat'
      (first
       | exact TCElemOf.here
       | apply TCElemOf.further))
     done))

macro "_clight_solve_sig_in_among_id" : tactic =>
  `(tactic|
    (repeat'
      (first
       | (refine @SolveSigInAmongIDGet _ _ ?_ _
          _clight_solve_tcelem_raw)
       | refine @SolveSigInAmongIDPass _ _ ?_ _
       | (refine @SolveSigInAmongIDBase _ _ ?_
          _clight_solve_tcelem_raw))))

macro "_clight_solve_program_member" : tactic =>
  `(tactic|
    (simp only [nlist2list]
     _clight_solve_tcelem_raw))

macro "_clight_solve_sig" : tactic =>
  `(tactic|
    (refine SolveSig_apply (SOLVE := ?_)
     repeat' refine SolveSigDecompose (TAIL := ?_) (HEAD := ?_)
     all_goals
       first
       | exact SolveSigBase
       | (refine SolveSigIn_internal (AMONG := ?_)
          _clight_solve_sig_in_among)
       | (refine SolveSigIn_external (KEY := ?_) (AMONG := ?_)
          · _clight_solve_key_exclusive
          · _clight_solve_sig_in_among)))

@[rocq_alias LinkLibE.Linkable_genv_wf]
theorem Linkable_genv_wf
    {nl : Coqlib.nlist Clight.program} {main_str : String}
    [LINK : Linkable nl main_str] : GEnv.wf (get_genv LINK.prog) := by
  exact link_genv_wf_prog LINK.prog nl LINK.check_nodup
    LINK.check_wf_ident LINK.is_linked

private theorem mem_nlist2list_nIn {A : Type} {x : A}
    (nl : Coqlib.nlist A) (H : x ∈ nlist2list nl) : Coqlib.nIn x nl := by
  induction nl with
  | nbase a =>
      change x ∈ [a] at H
      change a = x
      exact (List.mem_singleton.mp H).symm
  | ncons a tail IH =>
      change x ∈ a :: nlist2list tail at H
      change a = x ∨ Coqlib.nIn x tail
      rcases List.mem_cons.mp H with HEQ | HTAIL
      · exact Or.inl HEQ.symm
      · exact Or.inr (IH HTAIL)

@[rocq_alias LinkLibE.Linkable_get_ce_incl]
theorem Linkable_get_ce_incl
    {nl : Coqlib.nlist Clight.program} {main_str : String}
    [LINK : Linkable nl main_str] {p : Clight.program}
    [H : TCElemOf p (nlist2list nl)] :
    List.Subset (get_ce p) (get_ce LINK.prog) := by
  exact get_ce_link_list_incl nl p LINK.prog
    (mem_nlist2list_nIn nl (tcElemOf_mem H)) LINK.is_linked

@[rocq_alias LinkLibE.Linkable_get_public_incl]
theorem Linkable_get_public_incl
    {nl : Coqlib.nlist Clight.program} {main_str : String}
    [LINK : Linkable nl main_str] {p : Clight.program}
    [H : TCElemOf p (nlist2list nl)] :
    List.Subset (get_public p) (get_public LINK.prog) := by
  exact get_public_link_list_incl nl p LINK.prog
    (mem_nlist2list_nIn nl (tcElemOf_mem H)) LINK.is_linked

@[rocq_alias LinkLibE.Linkable_get_main]
theorem Linkable_get_main
    {nl : Coqlib.nlist Clight.program} {main_str : String}
    [LINK : Linkable nl main_str] :
    LINK.prog.prog_main = Clightdefs.ident_of_string main_str := by
  exact link_prog_main (Clightdefs.ident_of_string main_str) nl LINK.prog
    LINK.check_main LINK.is_linked

@[rocq_alias LinkLibE.Linkable_program_closed]
theorem Linkable_program_closed
    {nl : Coqlib.nlist Clight.program} {main_str : String}
    [LINK : Linkable nl main_str] {fd : Clight.function}
    [AMONG : SolveSigInAmongID
      (Gfun (Ctypes.fundef.Internal fd) :
        globdef Clight.fundef Ctypes.type) nl] :
    (LINK.prog.prog_main,
      Gfun (Ctypes.fundef.Internal fd)) ∈ LINK.prog.prog_defs := by
  rcases AMONG.solve_sig_in_among_id with ⟨p, HP, HIN⟩
  exact In_main_link_list nl p LINK.prog fd LINK.check_nodup HP HIN
    LINK.is_linked

end LinkLibE

export LinkLibE
  (In_all_link_list In_internal_fun_link In_internal_fun_link_defs
    In_internal_fun_link_defs_rev In_internal_fun_link_list In_main_link
    In_main_link_list KeyExclusive Linkable Linkable_genv_wf
    Linkable_get_ce_incl Linkable_get_main Linkable_get_public_incl
    Linkable_program_closed SolveSig SolveSigBase SolveSigDecompose
    SolveSigIn SolveSigInAmong SolveSigInAmongBase SolveSigInAmongGet
    SolveSigInAmongID SolveSigInAmongIDBase SolveSigInAmongIDGet
    SolveSigInAmongIDPass SolveSigInAmongPass SolveSigIn_external
    SolveSigIn_internal SolveSig_apply compile_wf_fns compute_align
    compute_disjoint compute_ident_in compute_in_list compute_nodup
    link_genv_wf_prog no_dup_regular_string program_in
    set_unfold_elem_of_union_with set_unfold_program_in sub_perm_filter
    sub_perm_map)

section LINKREFPROOF

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

@[rocq_alias mod_addl_initial_st]
theorem mod_addl_initial_st (mds : List (Mod.t.{0} «Σ»)) :
    Mod.initial_st (Mod.addL mds) =
      List.foldr union_with_uwnd ∅ (mds.map Mod.initial_st) := by
  induction mds with
  | nil => rfl
  | cons md mds IH =>
      change union_with_uwnd (Mod.initial_st md)
        (Mod.initial_st (Mod.addL mds)) =
        union_with_uwnd (Mod.initial_st md)
          (List.foldr union_with_uwnd ∅ (mds.map Mod.initial_st))
      rw [IH]

@[rocq_alias mod_addl_fnsems]
theorem mod_addl_fnsems (mds : List (Mod.t.{0} «Σ»)) :
    Mod.fnsems (Mod.addL mds) =
      List.foldr union_with_uwnd ∅ (mds.map Mod.fnsems) := by
  induction mds with
  | nil => rfl
  | cons md mds IH =>
      change union_with_uwnd (Mod.fnsems md)
        (Mod.fnsems (Mod.addL mds)) =
        union_with_uwnd (Mod.fnsems md)
          (List.foldr union_with_uwnd ∅ (mds.map Mod.fnsems))
      rw [IH]

@[rocq_alias mod_addl_scopes]
theorem mod_addl_scopes (mds : List (Mod.t.{0} «Σ»)) :
    Mod.scopes (Mod.addL mds) =
      merge_sort Iris.Std.String.le (List.flatten (mds.map Mod.scopes)) := by
  induction mds with
  | nil =>
      change ([] : List String) = merge_sort Iris.Std.String.le []
      exact List.Perm.nil_eq
        (merge_sort_Permutation Iris.Std.String.le []).symm
  | cons md mds IH =>
      change merge_sort Iris.Std.String.le
          (Mod.scopes md ++ Mod.scopes (Mod.addL mds)) =
        merge_sort Iris.Std.String.le
          (Mod.scopes md ++ List.flatten (mds.map Mod.scopes))
      rw [IH]
      apply merge_sort_string_unique
      exact List.Perm.append_left (Mod.scopes md)
        (merge_sort_Permutation Iris.Std.String.le
          (List.flatten (mds.map Mod.scopes)))

theorem compile_scopes_nil_mode (mode : FailureMode.t) (srcs : Coqlib.nlist Clight.program)
    (mds : List (Mod.t.{0} «Σ»)) (genv : GEnv.t.{0}) (ce : cp_cenv)
    («public» : List String)
    (SEPCOMP : List.Forall₂
      (fun prog md =>
        SMod.to_mod (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{0} «Σ»)
          (compile_mode mode («Σ» := «Σ») prog genv ce «public») = md)
      (nlist2list srcs) mds) :
    Mod.scopes (Mod.addL mds) = [] := by
  rw [mod_addl_scopes]
  have HFLAT : List.flatten (mds.map Mod.scopes) = [] := by
    generalize HPROGS : nlist2list srcs = progs at SEPCOMP
    clear HPROGS
    induction SEPCOMP with
    | nil => rfl
    | cons HCOMP SEPCOMP IH =>
        rename_i prog md progs mds
        have HSCOPES : Mod.scopes md = [] := by
          rw [← HCOMP]
          rfl
        change Mod.scopes md ++ List.flatten (mds.map Mod.scopes) = []
        rw [HSCOPES, IH]
        rfl
  rw [HFLAT]
  exact List.Perm.eq_nil
    (merge_sort_Permutation Iris.Std.String.le [])

set_option smartUnfolding false in
@[rocq_alias compile_scopes_nil]
theorem compile_scopes_nil (srcs : Coqlib.nlist Clight.program)
    (mds : List (Mod.t.{0} «Σ»)) (genv : GEnv.t.{0}) (ce : cp_cenv)
    («public» : List String)
    (SEPCOMP : List.Forall₂
      (fun prog md =>
        SMod.to_mod (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{0} «Σ»)
          (compile («Σ» := «Σ») prog genv ce «public») = md)
      (nlist2list srcs) mds) :
    Mod.scopes (Mod.addL mds) = [] := by
  exact compile_scopes_nil_mode (Γ := Γ) (β := β) (τ := τ) .U srcs mds genv ce «public» SEPCOMP

theorem compile_initial_st_nil_mode (mode : FailureMode.t) (srcs : Coqlib.nlist Clight.program)
    (mds : List (Mod.t.{0} «Σ»)) (genv : GEnv.t.{0}) (ce : cp_cenv)
    («public» : List String)
    (SEPCOMP : List.Forall₂
      (fun prog md =>
        SMod.to_mod (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{0} «Σ»)
          (compile_mode mode («Σ» := «Σ») prog genv ce «public») = md)
      (nlist2list srcs) mds) :
    Mod.initial_st (Mod.addL mds) = ∅ := by
  rw [mod_addl_initial_st]
  generalize HPROGS : nlist2list srcs = progs at SEPCOMP
  clear HPROGS
  induction SEPCOMP with
  | nil => rfl
  | cons HCOMP SEPCOMP IH =>
      rename_i prog md progs mds
      have HINITIAL : Mod.initial_st md = (∅ : initMap.{0}) := by
        rw [← HCOMP]
        rfl
      change union_with_uwnd (Mod.initial_st md)
          (List.foldr union_with_uwnd ∅ (mds.map Mod.initial_st)) = ∅
      rw [HINITIAL, IH]
      apply Std.ExtTreeMap.ext_getElem?_iff.mpr
      intro k
      rw [lookup_union_with_uwnd_raw]
      rw [show (∅ : initMap.{0})[k]? = none by
        exact Iris.Std.GMap.lookup_gmap_empty]

set_option smartUnfolding false in
@[rocq_alias compile_initial_st_nil]
theorem compile_initial_st_nil (srcs : Coqlib.nlist Clight.program)
    (mds : List (Mod.t.{0} «Σ»)) (genv : GEnv.t.{0}) (ce : cp_cenv)
    («public» : List String)
    (SEPCOMP : List.Forall₂
      (fun prog md =>
        SMod.to_mod (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{0} «Σ»)
          (compile («Σ» := «Σ») prog genv ce «public») = md)
      (nlist2list srcs) mds) :
    Mod.initial_st (Mod.addL mds) = ∅ := by
  exact compile_initial_st_nil_mode (Γ := Γ) (β := β) (τ := τ) .U srcs mds genv ce «public» SEPCOMP

private theorem get_fnsems_msk
    (defs : List (ident × globdef Clight.fundef Ctypes.type))
    (ce : cp_cenv) (genv : GEnv.t.{0}) («public» : List String)
    (fn : String) (x : fnsem_type.{0} «Σ»)
    (HLOOK : PartialMap.get?
      (get_fnsems («Σ» := «Σ») ce genv «public» defs)
      (fname.funid fn) = some (some x)) :
    x.1 = msk_real (msk_scp [] msk_true) := by
  induction defs with
  | nil =>
      rw [get_fnsems, Iris.Std.lookup_empty] at HLOOK
      contradiction
  | cons hd defs IH =>
      rcases hd with ⟨id, gd⟩
      cases gd with
      | Gvar v =>
          apply IH
          simpa only [get_fnsems] using HLOOK
      | Gfun fd =>
          cases fd with
          | External ef args res cc =>
              apply IH
              simpa only [get_fnsems] using HLOOK
          | Internal f =>
              by_cases HEQ : Clightdefs.string_of_ident id = fn
              · have HKEY :
                    fname.funid (Clightdefs.string_of_ident id) =
                      fname.funid fn := congrArg fname.funid HEQ
                rw [get_fnsems, HKEY, Iris.Std.lookup_insert] at HLOOK
                cases HLOOK
                rfl
              · have HKEY :
                    fname.funid (Clightdefs.string_of_ident id) ≠
                      fname.funid fn := by
                    intro H
                    injection H with HSTR
                    exact HEQ HSTR
                apply IH
                simpa only [get_fnsems,
                  Iris.Std.lookup_insert_ne HKEY] using HLOOK

private theorem compile_one_fnsems_msk
    (prog : Clight.program) (genv : GEnv.t.{0}) (ce : cp_cenv)
    («public» : List String) (fn : String) (l : emask.{0} «Σ»)
    (i : fbody.{0} «Σ»)
    (HLOOK : PartialMap.get?
      (Mod.fnsems
        (SMod.to_mod (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{0} «Σ»)
          (compile («Σ» := «Σ») prog genv ce «public»)))
      (fname.funid fn) = some (some (l, i))) :
    l = msk_real (msk_scp [] msk_true) := by
  change (Std.ExtTreeMap.map _
    (get_fnsems («Σ» := «Σ») ce genv «public»
      prog.prog_defs))[fname.funid fn]? = some (some (l, i)) at HLOOK
  rw [Std.ExtTreeMap.getElem?_map] at HLOOK
  cases HSRC : (get_fnsems («Σ» := «Σ») ce genv «public»
      prog.prog_defs)[fname.funid fn]? with
  | none =>
      simp only [HSRC, Option.map_none, reduceCtorEq] at HLOOK
  | some ox =>
      cases ox with
      | none =>
          simp only [HSRC, Option.map_some, Option.map_none,
            Option.some.injEq, reduceCtorEq] at HLOOK
      | some x =>
          rw [HSRC] at HLOOK
          simp only [Option.map_some, Option.some.injEq] at HLOOK
          have HMSK := get_fnsems_msk prog.prog_defs ce genv «public»
            fn x (by exact HSRC)
          rcases x with ⟨l0, i0⟩
          have HL : l0 = l := congrArg Prod.fst HLOOK
          rw [← HL]
          exact HMSK

@[rocq_alias compile_fnsems_msk]
theorem compile_fnsems_msk (srcs : Coqlib.nlist Clight.program)
    (mds : List (Mod.t.{0} «Σ»)) (genv : GEnv.t.{0}) (ce : cp_cenv)
    («public» : List String) (fn : String) (l : emask.{0} «Σ»)
    (i : fbody.{0} «Σ»)
    (SEPCOMP : List.Forall₂
      (fun prog md =>
        SMod.to_mod (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{0} «Σ»)
          (compile («Σ» := «Σ») prog genv ce «public») = md)
      (nlist2list srcs) mds)
    (HLOOK : PartialMap.get? (Mod.fnsems (Mod.addL mds))
      (fname.funid fn) = some (some (l, i))) :
    l = msk_real (msk_scp [] msk_true) := by
  generalize HPROGS : nlist2list srcs = progs at SEPCOMP
  clear HPROGS
  induction SEPCOMP with
  | nil =>
      change PartialMap.get? (∅ : fnsemMap.{0} «Σ»)
        (fname.funid fn) = some (some (l, i)) at HLOOK
      rw [Iris.Std.lookup_empty] at HLOOK
      contradiction
  | cons HCOMP SEPCOMP IH =>
      rename_i prog md progs mds
      change PartialMap.get?
        (union_with_uwnd (Mod.fnsems md)
          (Mod.fnsems (Mod.addL mds)))
        (fname.funid fn) = some (some (l, i)) at HLOOK
      rw [lookup_union_with_uwnd] at HLOOK
      cases HHEAD : PartialMap.get? (Mod.fnsems md)
          (fname.funid fn) with
      | none =>
          cases HTAIL : PartialMap.get? (Mod.fnsems (Mod.addL mds))
              (fname.funid fn) with
          | none =>
              rw [HHEAD, HTAIL] at HLOOK
              contradiction
          | some tail =>
              rw [HHEAD, HTAIL] at HLOOK
              cases HLOOK
              exact IH HTAIL
      | some head =>
          cases HTAIL : PartialMap.get? (Mod.fnsems (Mod.addL mds))
              (fname.funid fn) with
          | none =>
              rw [HHEAD, HTAIL] at HLOOK
              simp only [Option.some.injEq] at HLOOK
              subst head
              apply compile_one_fnsems_msk
                (Γ := Γ) (α := α) (β := β) (τ := τ)
                prog genv ce «public» fn l i
              rw [HCOMP]
              exact HHEAD
          | some tail =>
              rw [HHEAD, HTAIL] at HLOOK
              simp only [uwnd, Option.some.injEq, reduceCtorEq] at HLOOK

private theorem link_internal_internal_false
    (src1 src2 srcall : Clight.program) (id : ident)
    (f1 f2 : Clight.function)
    (ND1 : (src1.prog_defs.map Prod.fst).Nodup)
    (ND2 : (src2.prog_defs.map Prod.fst).Nodup)
    (IN1 : (id, Gfun (Ctypes.fundef.Internal f1)) ∈ src1.prog_defs)
    (IN2 : (id, Gfun (Ctypes.fundef.Internal f2)) ∈ src2.prog_defs)
    (CLINK : link src1 src2 = some srcall) : False := by
  rcases clight_link_ast src1 src2 srcall CLINK with
    ⟨p, HAST, _, _, _⟩
  change link_prog _ _ = some p at HAST
  have HINV := link_prog_inv _ _ _ HAST
  have HGET1 := PTree_Properties.of_list_norepet src1.prog_defs id
    (Gfun (Ctypes.fundef.Internal f1)) ND1 IN1
  have HGET2 := PTree_Properties.of_list_norepet src2.prog_defs id
    (Gfun (Ctypes.fundef.Internal f2)) ND2 IN2
  change PTree.get id
    (prog_defmap (Ctypes.program_of_program src1)) =
      some (Gfun (Ctypes.fundef.Internal f1)) at HGET1
  change PTree.get id
    (prog_defmap (Ctypes.program_of_program src2)) =
      some (Gfun (Ctypes.fundef.Internal f2)) at HGET2
  rcases HINV.2.1 id (Gfun (Ctypes.fundef.Internal f1))
      (Gfun (Ctypes.fundef.Internal f2)) HGET1 HGET2 with
    ⟨_, _, gdout, HLINK⟩
  change Option.map Gfun
    (Ctypes.link_fundef (Ctypes.fundef.Internal f1)
      (Ctypes.fundef.Internal f2)) = some gdout at HLINK
  simp only [Ctypes.link_fundef, Option.map_none, reduceCtorEq] at HLINK

private theorem get_fnsems_link_mode (mode : FailureMode.t)
    (src1 src2 srcall : Clight.program)
    (CHK1 : (src1.prog_defs.map Prod.fst).all chk_ident = true)
    (CHK2 : (src2.prog_defs.map Prod.fst).all chk_ident = true)
    (ND1 : (src1.prog_defs.map Prod.fst).Nodup)
    (ND2 : (src2.prog_defs.map Prod.fst).Nodup)
    (CLINK : link src1 src2 = some srcall)
    (genv : GEnv.t.{0}) (ce : cp_cenv) («public» : List String) :
    union_with_uwnd
      (get_fnsems_mode mode («Σ» := «Σ») ce genv «public» src1.prog_defs)
      (get_fnsems_mode mode («Σ» := «Σ») ce genv «public» src2.prog_defs) =
      get_fnsems_mode mode («Σ» := «Σ») ce genv «public» srcall.prog_defs := by
  have NDALL := LinkLib.link_nodup_prog src1 src2 srcall CLINK
  have CHKALL :=
    LinkLib.link_chk_ident_prog src1 src2 srcall CHK1 CHK2 CLINK
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro key
  rw [lookup_union_with_uwnd_raw]
  rcases get_fnsems_find_inv_mode mode («Σ» := «Σ») key src1.prog_defs with
    FIND1 | NONE1
  · rcases FIND1 with ⟨id1, f1, HKEY1, HIN1⟩
    rcases get_fnsems_find_inv_mode mode («Σ» := «Σ») key src2.prog_defs with
      FIND2 | NONE2
    · rcases FIND2 with ⟨id2, f2, HKEY2, HIN2⟩
      have HKEY :
          fname.funid (Clightdefs.string_of_ident id1) =
            fname.funid (Clightdefs.string_of_ident id2) :=
        HKEY1.symm.trans HKEY2
      have HSTR : Clightdefs.string_of_ident id1 =
          Clightdefs.string_of_ident id2 := by
        injection HKEY
      have HID1 : id1 ∈ src1.prog_defs.map Prod.fst :=
        List.mem_map.mpr ⟨(id1, Gfun (Ctypes.fundef.Internal f1)),
          HIN1, rfl⟩
      have HID2 : id2 ∈ src2.prog_defs.map Prod.fst :=
        List.mem_map.mpr ⟨(id2, Gfun (Ctypes.fundef.Internal f2)),
          HIN2, rfl⟩
      have HC1 := (List.all_eq_true.mp CHK1) id1 HID1
      have HC2 := (List.all_eq_true.mp CHK2) id2 HID2
      have HIDEQ : id1 = id2 := by
        calc
          id1 = Clightdefs.ident_of_string
              (Clightdefs.string_of_ident id1) :=
            of_decide_eq_true HC1
          _ = Clightdefs.ident_of_string
              (Clightdefs.string_of_ident id2) := by rw [HSTR]
          _ = id2 := (of_decide_eq_true HC2).symm
      subst id2
      exact (link_internal_internal_false src1 src2 srcall id1 f1 f2
        ND1 ND2 HIN1 HIN2 CLINK).elim
    · subst key
      have HLOOK1 := get_fnsems_find_mode mode («Σ» := «Σ») id1 f1
        src1.prog_defs «public» ce genv ND1 CHK1 HIN1
      have HOUT := In_internal_fun_link_defs src1 id1 f1
        src1 src2 srcall CLINK ND1 ND2 HIN1 (Or.inl rfl)
      have HLOOKOUT := get_fnsems_find_mode mode («Σ» := «Σ») id1 f1
        srcall.prog_defs «public» ce genv NDALL CHKALL HOUT
      have HNONE2 := NONE2 «public» ce genv
      change (get_fnsems_mode mode («Σ» := «Σ») ce genv «public»
        src1.prog_defs)[fname.funid (Clightdefs.string_of_ident id1)]? = _
        at HLOOK1
      change (get_fnsems_mode mode («Σ» := «Σ») ce genv «public»
        src2.prog_defs)[fname.funid (Clightdefs.string_of_ident id1)]? = none
        at HNONE2
      change (get_fnsems_mode mode («Σ» := «Σ») ce genv «public»
        srcall.prog_defs)[fname.funid (Clightdefs.string_of_ident id1)]? = _
        at HLOOKOUT
      rw [HLOOK1, HNONE2, HLOOKOUT]
  · rcases get_fnsems_find_inv_mode mode («Σ» := «Σ») key src2.prog_defs with
      FIND2 | NONE2
    · rcases FIND2 with ⟨id2, f2, HKEY2, HIN2⟩
      subst key
      have HLOOK2 := get_fnsems_find_mode mode («Σ» := «Σ») id2 f2
        src2.prog_defs «public» ce genv ND2 CHK2 HIN2
      have HOUT := In_internal_fun_link_defs src2 id2 f2
        src1 src2 srcall CLINK ND1 ND2 HIN2 (Or.inr rfl)
      have HLOOKOUT := get_fnsems_find_mode mode («Σ» := «Σ») id2 f2
        srcall.prog_defs «public» ce genv NDALL CHKALL HOUT
      have HNONE1 := NONE1 «public» ce genv
      change (get_fnsems_mode mode («Σ» := «Σ») ce genv «public»
        src1.prog_defs)[fname.funid (Clightdefs.string_of_ident id2)]? = none
        at HNONE1
      change (get_fnsems_mode mode («Σ» := «Σ») ce genv «public»
        src2.prog_defs)[fname.funid (Clightdefs.string_of_ident id2)]? = _
        at HLOOK2
      change (get_fnsems_mode mode («Σ» := «Σ») ce genv «public»
        srcall.prog_defs)[fname.funid (Clightdefs.string_of_ident id2)]? = _
        at HLOOKOUT
      rw [HNONE1, HLOOK2, HLOOKOUT]
    · have HNONE1' := NONE1 «public» ce genv
      have HNONE2' := NONE2 «public» ce genv
      change (get_fnsems_mode mode («Σ» := «Σ») ce genv «public»
        src1.prog_defs)[key]? = none at HNONE1'
      change (get_fnsems_mode mode («Σ» := «Σ») ce genv «public»
        src2.prog_defs)[key]? = none at HNONE2'
      rw [HNONE1', HNONE2']
      rcases get_fnsems_find_inv_mode mode («Σ» := «Σ») key srcall.prog_defs with
        FINDOUT | NONEOUT
      · rcases FINDOUT with ⟨id, f, HKEY, HIN⟩
        rcases In_internal_fun_link_defs_rev id f src1 src2 srcall
            CLINK HIN with HLEFT | HRIGHT
        · have HFOUND := get_fnsems_find_mode mode («Σ» := «Σ») id f
            src1.prog_defs «public» ce genv ND1 CHK1 HLEFT
          have HNONE := NONE1 «public» ce genv
          rw [HKEY] at HNONE
          rw [HFOUND] at HNONE
          contradiction
        · have HFOUND := get_fnsems_find_mode mode («Σ» := «Σ») id f
            src2.prog_defs «public» ce genv ND2 CHK2 HRIGHT
          have HNONE := NONE2 «public» ce genv
          rw [HKEY] at HNONE
          rw [HFOUND] at HNONE
          contradiction
      · have HNONEOUT := NONEOUT «public» ce genv
        change (get_fnsems_mode mode («Σ» := «Σ») ce genv «public»
          srcall.prog_defs)[key]? = none at HNONEOUT
        rw [HNONEOUT]

universe u_union v_union

private theorem union_with_uwnd_empty_right
    {K : Type u_union} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {A : Type v_union} (m : GMap K (Option A)) :
    union_with_uwnd m ∅ = m := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro key
  rw [lookup_union_with_uwnd_raw]
  rw [show (∅ : GMap K (Option A))[key]? = none by
    exact Iris.Std.GMap.lookup_gmap_empty]
  cases m[key]? <;> rfl

private theorem compile_two_fnsems_link_mode (mode : FailureMode.t)
    (src1 src2 srcall : Clight.program)
    (CHK1 : (src1.prog_defs.map Prod.fst).all chk_ident = true)
    (CHK2 : (src2.prog_defs.map Prod.fst).all chk_ident = true)
    (ND1 : (src1.prog_defs.map Prod.fst).Nodup)
    (ND2 : (src2.prog_defs.map Prod.fst).Nodup)
    (CLINK : link src1 src2 = some srcall)
    (genv : GEnv.t.{0}) (ce : cp_cenv) («public» : List String) :
    union_with_uwnd
      (Mod.fnsems
        (SMod.to_mod (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{0} «Σ»)
          (compile_mode mode («Σ» := «Σ») src1 genv ce «public»)))
      (Mod.fnsems
        (SMod.to_mod (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{0} «Σ»)
          (compile_mode mode («Σ» := «Σ») src2 genv ce «public»))) =
      Mod.fnsems
        (SMod.to_mod (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{0} «Σ»)
          (compile_mode mode («Σ» := «Σ») srcall genv ce «public»)) := by
  change union_with_uwnd
      (Std.ExtTreeMap.map _
        (get_fnsems_mode mode («Σ» := «Σ») ce genv «public» src1.prog_defs))
      (Std.ExtTreeMap.map _
        (get_fnsems_mode mode («Σ» := «Σ») ce genv «public» src2.prog_defs)) =
    Std.ExtTreeMap.map _
      (get_fnsems_mode mode («Σ» := «Σ») ce genv «public» srcall.prog_defs)
  rw [← union_with_uwnd_map]
  rw [get_fnsems_link_mode mode src1 src2 srcall CHK1 CHK2 ND1 ND2 CLINK]

theorem compile_fnsems_perm_mode (mode : FailureMode.t)
    (srcs : Coqlib.nlist Clight.program) (md : Mod.t.{0} «Σ»)
    (srcall : Clight.program) (genv : GEnv.t.{0}) (ce : cp_cenv)
    («public» : List String) (mds : List (Mod.t.{0} «Σ»))
    (CHK : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).all chk_ident = true)
      (nlist2list srcs))
    (ND : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).Nodup)
      (nlist2list srcs))
    (CLINK : link_list srcs = some srcall)
    (COMP :
      SMod.to_mod (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{0} «Σ»)
        (compile_mode mode («Σ» := «Σ») srcall genv ce «public») = md)
    (SEPCOMP : List.Forall₂
      (fun prog md =>
        SMod.to_mod (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{0} «Σ»)
          (compile_mode mode («Σ» := «Σ») prog genv ce «public») = md)
      (nlist2list srcs) mds) :
    Mod.fnsems (Mod.addL mds) = Mod.fnsems md := by
  induction srcs generalizing md srcall mds with
  | nbase prog =>
      simp only [nlist2list] at CHK ND SEPCOMP
      simp only [link_list, Option.some.injEq] at CLINK
      subst srcall
      cases SEPCOMP with
      | cons HCOMP SEPCOMP =>
          cases SEPCOMP
          rw [← COMP, ← HCOMP]
          change union_with_uwnd
            (Mod.fnsems
              (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{0} «Σ»)
                (compile_mode mode («Σ» := «Σ») prog genv ce «public»)))
            (∅ : fnsemMap.{0} «Σ») = _
          exact union_with_uwnd_empty_right
            (K := fname) (A := mod_fnsem.{0} «Σ») _
  | ncons prog srcs IH =>
      have HCHK :
          (prog.prog_defs.map Prod.fst).all chk_ident = true ∧
          List.Forall
            (fun p => (p.prog_defs.map Prod.fst).all chk_ident = true)
            (nlist2list srcs) := by
        simpa only [nlist2list, List.forall_cons] using CHK
      have HND :
          (prog.prog_defs.map Prod.fst).Nodup ∧
          List.Forall
            (fun p => (p.prog_defs.map Prod.fst).Nodup)
            (nlist2list srcs) := by
        simpa only [nlist2list, List.forall_cons] using ND
      cases SEPCOMP with
      | cons HCOMP SEPCOMP =>
          rename_i mdHead mdsTail
          simp only [link_list] at CLINK
          cases HTAIL : link_list srcs with
          | none =>
              rw [HTAIL] at CLINK
              contradiction
          | some tail =>
              rw [HTAIL] at CLINK
              change link prog tail = some srcall at CLINK
              have HCHKTAIL := LinkLib.link_list_chk_ident_prog
                srcs tail HCHK.2 HTAIL
              have HNDTAIL := LinkLib.link_list_nodup_prog
                srcs tail HND.2 HTAIL
              have IHTAIL :
                  Mod.fnsems (Mod.addL mdsTail) =
                    Mod.fnsems
                      (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                        (∅ : specmap.{0} «Σ»)
                        (compile_mode mode («Σ» := «Σ») tail genv ce «public»)) := by
                apply IH
                · exact HCHK.2
                · exact HND.2
                · exact HTAIL
                · rfl
                · exact SEPCOMP
              rw [← COMP, ← HCOMP]
              change union_with_uwnd
                  (Mod.fnsems
                    (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap.{0} «Σ»)
                      (compile_mode mode («Σ» := «Σ») prog genv ce «public»)))
                  (Mod.fnsems (Mod.addL mdsTail)) = _
              rw [IHTAIL]
              exact compile_two_fnsems_link_mode mode prog tail srcall
                HCHK.1 HCHKTAIL HND.1 HNDTAIL CLINK genv ce «public»

set_option smartUnfolding false in
@[rocq_alias compile_fnsems_perm]
theorem compile_fnsems_perm
    (srcs : Coqlib.nlist Clight.program) (md : Mod.t.{0} «Σ»)
    (srcall : Clight.program) (genv : GEnv.t.{0}) (ce : cp_cenv)
    («public» : List String) (mds : List (Mod.t.{0} «Σ»))
    (CHK : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).all chk_ident = true)
      (nlist2list srcs))
    (ND : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).Nodup)
      (nlist2list srcs))
    (CLINK : link_list srcs = some srcall)
    (COMP :
      SMod.to_mod (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{0} «Σ»)
        (compile («Σ» := «Σ») srcall genv ce «public») = md)
    (SEPCOMP : List.Forall₂
      (fun prog md =>
        SMod.to_mod (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{0} «Σ»)
          (compile («Σ» := «Σ») prog genv ce «public») = md)
      (nlist2list srcs) mds) :
    Mod.fnsems (Mod.addL mds) = Mod.fnsems md := by
  exact compile_fnsems_perm_mode (Γ := Γ) (β := β) (τ := τ) .U srcs md srcall genv ce «public» mds CHK ND CLINK COMP SEPCOMP

/-- Linked and separately compiled bodies are equal in either failure mode.
This equality supports both splitting U and reassembling N without a simulation assumption. -/
theorem compile_link_eq_mode (mode : FailureMode.t)
    (srcs : Coqlib.nlist Clight.program) (srcall : Clight.program)
    (genv : GEnv.t.{0}) (ce : cp_cenv) («public» : List String)
    (CHK : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).all chk_ident = true) (nlist2list srcs))
    (ND : List.Forall (fun p => (p.prog_defs.map Prod.fst).Nodup) (nlist2list srcs))
    (CLINK : link_list srcs = some srcall) :
    Mod.addL ((nlist2list srcs).map (fun p =>
      SMod.to_mod (Γ := Γ) (β := β) (∅ : specmap.{0} «Σ»)
        (compile_mode mode p genv ce «public»))) =
    SMod.to_mod (Γ := Γ) (β := β) (∅ : specmap.{0} «Σ»)
      (compile_mode mode srcall genv ce «public») := by
  have SEP : List.Forall₂
      (fun p md => SMod.to_mod (Γ := Γ) (β := β) (∅ : specmap.{0} «Σ»)
        (compile_mode mode p genv ce «public») = md)
      (nlist2list srcs) ((nlist2list srcs).map (fun p =>
        SMod.to_mod (Γ := Γ) (β := β) (∅ : specmap.{0} «Σ»)
          (compile_mode mode p genv ce «public»))) := by
    generalize nlist2list srcs = ps
    induction ps with
    | nil => exact .nil
    | cons p ps ih => exact .cons rfl ih
  apply Mod.t_eq
  · exact compile_scopes_nil_mode mode srcs _ genv ce «public» SEP
  · exact compile_fnsems_perm_mode mode srcs _ srcall genv ce «public» _
      CHK ND CLINK rfl SEP
  · exact compile_initial_st_nil_mode mode srcs _ genv ce «public» SEP

namespace ClightPlusgenLink

@[rocq_alias ClightPlusgenLink.Ist]
def Ist (_STATE : stateGS «Σ») : iProp «Σ» := iprop(emp)

end ClightPlusgenLink

set_option linter.unusedTactic false in
@[rocq_alias compile_link_ref]
theorem compile_link_ref
    (srcs : Coqlib.nlist Clight.program) (md : Mod.t.{0} «Σ»)
    (srcall : Clight.program) (genv : GEnv.t.{0}) (ce : cp_cenv)
    («public» : List String) (mds : List (Mod.t.{0} «Σ»))
    (CLINK : link_list srcs = some srcall)
    (CHK : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).all chk_ident = true)
      (nlist2list srcs))
    (ND : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).Nodup)
      (nlist2list srcs))
    (COMP :
      SMod.to_mod (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{0} «Σ»)
        (compile («Σ» := «Σ») srcall genv ce «public») = md)
    (SEPCOMP : List.Forall₂
      (fun prog md =>
        SMod.to_mod (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{0} «Σ»)
          (compile («Σ» := «Σ») prog genv ce «public») = md)
      (nlist2list srcs) mds) :
    ⊢@{iProp «Σ»} ISim.t (Γ := Γ) (α := α) (β := β)
      contextuality.open (Mod.addL mds) md
      (fun STATE => iprop(ClightPlusgenLink.Ist («Σ» := «Σ») STATE ∗
        IstEq md STATE)) := by
  cStartModSim
  · rw [compile_scopes_nil srcs mds genv ce «public» SEPCOMP]
    rw [← COMP]
    exact List.Subperm.refl []
  · rename_i _ STATE
    irename: state_init_src _ _ STATE => SRC
    irename: state_init_tgt _ _ STATE => TGT
    have HSCOPE_SRC : Mod.scopes (Mod.addL mds) = [] :=
      compile_scopes_nil srcs mds genv ce «public» SEPCOMP
    have HINITIAL_SRC : Mod.initial_st (Mod.addL mds) =
        (∅ : initMap.{0}) :=
      compile_initial_st_nil srcs mds genv ce «public» SEPCOMP
    have HSCOPE_TGT : Mod.scopes md = [] := by
      rw [← COMP]
      rfl
    have HINITIAL_TGT : Mod.initial_st md = (∅ : initMap.{0}) := by
      rw [← COMP]
      rfl
    ieval (rewrite [HSCOPE_SRC, HINITIAL_SRC]) in SRC
    ieval (rewrite [HSCOPE_TGT, HINITIAL_TGT]) in TGT
    ieval (rewrite [← HSCOPE_TGT]) in SRC
    ieval (rewrite [← HSCOPE_TGT]) in TGT
    iunfold ClightPlusgenLink.Ist
    isplitl []
    · iemp_intro
    · iunfold IstEq
      iunfold state_eq
      iexists (∅ : initMap.{0})
      iexists (∅ : initMap.{0})
      isplitl []
      · ipure_intro
        rfl
      isplitl [SRC]
      · iexact SRC
      · iexact TGT
  · rename_i Hwf
    change FinMap.map_Forall
      (fun _ (v : Option (mod_fnsem.{0} «Σ»)) => v.isSome = true)
      (Mod.fnsems (Mod.addL mds))
    rw [compile_fnsems_perm srcs md srcall genv ce «public» mds
      CHK ND CLINK COMP SEPCOMP]
    exact Hwf.wf_fns
  · rw [compile_fnsems_perm srcs md srcall genv ce «public» mds
      CHK ND CLINK COMP SEPCOMP]
    intro fn Hfn
    exact Hfn
  · rename_i fn _ _
    iunfold ISim.sim_fun
    iintro %STATE %WFS %WFT %fs %Hfs
    let tgt :=
      SMod.to_mod (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{0} «Σ»)
        (compile («Σ» := «Σ») srcall genv ce «public»)
    have HFNSEMS : Mod.fnsems (Mod.addL mds) = Mod.fnsems tgt :=
      compile_fnsems_perm srcs tgt srcall genv ce «public» mds
        CHK ND CLINK rfl SEPCOMP
    rw [sandbox_fnsemmap_lookup, HFNSEMS] at Hfs
    cases Hc : PartialMap.get? (Mod.fnsems tgt) fn with
    | none =>
        simp only [Hc, Option.map_none, reduceCtorEq] at Hfs
    | some opt =>
        cases opt with
        | none =>
            simp only [Hc, Option.map_some, Option.map_none,
              Option.some.injEq, reduceCtorEq] at Hfs
        | some kb =>
            rcases kb with ⟨fmsk, fbdy⟩
            rw [Hc] at Hfs
            simp only [Option.map_some, Option.some.injEq] at Hfs
            subst fs
            have Hlookup :
                PartialMap.get? (omap_id (Mod.fnsems tgt)) fn =
                  some (fmsk, fbdy) := by
              rw [lookup_omap_id, Hc]
              rfl
            have HSCOPE := Mod.well_scoped_fns tgt fn
              (fmsk, fbdy) Hlookup
            rcases HSCOPE with ⟨HPUT, HGET⟩
            iexists SB.sandbox_body (fmsk, fbdy)
            isplitl []
            · ipure_intro
              rw [sandbox_fnsemmap_lookup, Hc]
              rfl
            · rw [HFNSEMS]
              iunfold isim_fsem
              iintro !# %arg IST _
              iunfold SB.sandbox_body
              iapply (isim_refl (STATE := STATE))
              · intro k v Hmsk
                iintro FULL
                icases FULL with ⟨EMPTY, EQ⟩
                iunfold IstEq in EQ
                ihave ⟨%ov, ⟨SRC, ⟨TGT, CLOSE⟩⟩⟩ :=
                  state_eq_put
                    (LawfulSet.ofList (Mod.scopes tgt)) k v (by
                      rw [← LawfulSet.mem_ofList]
                      exact HPUT k v Hmsk) $$ EQ
                iexists ov
                isplitl [SRC]
                · iexact SRC
                isplitl [TGT]
                · iexact TGT
                · iintro ST
                  ispecialize CLOSE $$ ST
                  isplitl [EMPTY]
                  · iexact EMPTY
                  · iunfold IstEq
                    iexact CLOSE
              · intro k Hmsk
                iintro FULL
                icases FULL with ⟨EMPTY, EQ⟩
                iunfold IstEq in EQ
                ihave ⟨%ov, ⟨SRC, ⟨TGT, CLOSE⟩⟩⟩ :=
                  state_eq_get
                    (LawfulSet.ofList (Mod.scopes tgt)) k (by
                      rw [← LawfulSet.mem_ofList]
                      exact HGET k Hmsk) $$ EQ
                iexists ov
                isplitl [SRC]
                · iexact SRC
                isplitl [TGT]
                · iexact TGT
                · iintro ST
                  ispecialize CLOSE $$ ST
                  isplitl [EMPTY]
                  · iexact EMPTY
                  · iunfold IstEq
                    iexact CLOSE
              · iexact IST

end LINKREFPROOF

/- Coq's final `solve_side_conditions` is a `match goal` dispatch.  Inspecting
the Lean goal before running a branch is important here: applying a rule for
the wrong shape can create a stuck `Linkable ?nl ?main` instance rather than
failing transactionally. -/
public meta def clightSolveSideConditionsCore : Lean.Elab.Tactic.TacticM Unit := do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let head := target.getAppFn.constName?
  let contains (decl : Name) := CRIS.cStartContainsConstDeep decl target
  let run (tac : Lean.Syntax) := evalTactic tac
  if head == some ``GEnv.wf then
    run (← `(tactic| apply Linkable_genv_wf))
  else if contains ``get_ce then
    if contains ``List.map then
      run (← `(tactic|
        (unfold get_ce
         exact PTree.elements_keys_norepet _)))
    else
      run (← `(tactic|
        (refine Linkable_get_ce_incl (H := ?_)
         _clight_solve_program_member)))
  else if contains ``get_public then
    run (← `(tactic|
      (refine Linkable_get_public_incl (H := ?_)
       _clight_solve_program_member)))
  else if head == some ``is_closed_prog then
    run (← `(tactic|
      (unfold is_closed_prog
       apply Exists.intro
       constructor
       · refine @Linkable_program_closed _ _ _ ?_ ?_
         _clight_solve_sig_in_among_id
       · constructor
         · rfl
         · rfl)))
  else if contains ``PartialMap.get? then
    run (← `(tactic|
      (rw [Linkable_get_main]
       rfl)))
  else if contains ``get_genv then
    let args := target.getAppArgs
    if head == some ``List.Subset && 3 ≤ args.size &&
        (← isDefEq args[args.size - 2]! args[args.size - 1]!) then
      run (← `(tactic| exact fun _ H => H))
    else
      run (← `(tactic| _clight_solve_sig))
  else
    throwError "solve_side_conditions: unsupported goal{indentExpr target}"

elab "solve_side_conditions" : tactic =>
  clightSolveSideConditionsCore

end

end ClightPlus
