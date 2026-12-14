/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Imp.GEnv
public import CRIS.Lib.AList
public import CRIS.IrisCompat.Std.ListBasics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # ClightPlus compiler skeleton environment

Lean port of `compiler/ClightPlusSkel.v`.
-/

namespace ClightPlus

open CRIS Iris.Std

set_option linter.unusedVariables false

@[rocq_alias _find_idx]
def _find_idx {A : Type u} (f : A → Bool) : List A → Nat → Option (Nat × A)
  | [], _ => none
  | hd :: tl, acc =>
      if f hd then some (acc, hd) else _find_idx f tl (acc + 1)

@[rocq_alias find_idx]
def find_idx {A : Type u} (f : A → Bool) (l : List A) : Option (Nat × A) :=
  _find_idx f l 0

private theorem _find_idx_add {A : Type u} (f : A → Bool) (l : List A)
    (acc k : Nat) :
    _find_idx f l (acc + k) =
      (_find_idx f l acc).map (fun p => (p.1 + k, p.2)) := by
  induction l generalizing acc with
  | nil => simp [_find_idx]
  | cons hd tl ih =>
      simp [_find_idx]
      split
      · simp
      · have hacc : (acc + k) + 1 = (acc + 1) + k := by omega
        rw [hacc, ih]

@[rocq_alias find_idx_red]
theorem find_idx_red {A : Type u} (f : A → Bool) (l : List A) :
    find_idx f l =
      match l with
      | [] => none
      | hd :: tl =>
          if f hd then some (0, hd)
          else
            match find_idx f tl with
            | some (n, a) => some (n + 1, a)
            | none => none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      simp [find_idx, _find_idx]
      split
      · rfl
      · rw [_find_idx_add f tl 0 1]
        cases _find_idx f tl 0 <;> simp

private theorem find_idx_some_getElem? {A : Type u} (f : A → Bool)
    {l : List A} {idx : Nat} {a : A}
    (FIND : find_idx f l = some (idx, a)) :
    l[idx]? = some a ∧ f a = true := by
  induction l generalizing idx with
  | nil => simp [find_idx, _find_idx] at FIND
  | cons hd tl ih =>
      rw [find_idx_red] at FIND
      by_cases hhd : f hd = true
      · simp [hhd] at FIND
        rcases FIND with ⟨rfl, rfl⟩
        simp [hhd]
      · have hhd_false : f hd = false := Bool.eq_false_iff.mpr hhd
        simp [hhd_false] at FIND
        cases hfind : find_idx f tl with
        | none => simp [hfind] at FIND
        | some p =>
            rcases p with ⟨idx', a'⟩
            simp [hfind] at FIND
            rcases FIND with ⟨rfl, rfl⟩
            have htail := ih hfind
            simp [htail.1, htail.2]

@[rocq_alias find_in]
theorem find_in {A : Type u} (l : alist String A) (x : A) (str : String)
    (FIND : ∃ n,
      find_idx (fun p : String × A => decide (str = p.1)) l =
        some (n, (str, x))) :
    (str, x) ∈ l := by
  obtain ⟨n, hn⟩ := FIND
  have hget := (find_idx_some_getElem?
    (fun p : String × A => decide (str = p.1)) hn).1
  exact List.mem_iff_getElem?.mpr ⟨n, hget⟩

private theorem find_idx_key_of_getElem? {l : List (String × Any.t.{g})}
    {idx : Nat} {id : String} {defn : Any.t.{g}}
    (ND : (l.map Prod.fst).Nodup)
    (GET : l[idx]? = some (id, defn)) :
    find_idx (fun p : String × Any.t.{g} => decide (id = p.1)) l =
      some (idx, (id, defn)) := by
  induction l generalizing idx with
  | nil => simp at GET
  | cons hd tl ih =>
      cases idx with
      | zero =>
          simp at GET
          subst hd
          rw [find_idx_red]
          simp
      | succ idx =>
          simp at GET
          have NDtl : (tl.map Prod.fst).Nodup := (List.nodup_cons.mp ND).2
          have hfind := ih NDtl GET
          have hne : id ≠ hd.1 := by
            intro heq
            have hmem_pair : (id, defn) ∈ tl :=
              List.mem_iff_getElem?.mpr ⟨idx, GET⟩
            have hmem_key : id ∈ tl.map Prod.fst :=
              List.mem_map.mpr ⟨(id, defn), hmem_pair, rfl⟩
            exact (List.nodup_cons.mp ND).1 (by simpa [heq] using hmem_key)
          rw [find_idx_red]
          simp [hne, hfind]

namespace CEnv

@[rocq_alias CEnv.t]
structure t where
  blk2id : Nat → Option String
  id2blk : String → Option Nat

@[rocq_alias CEnv.wf]
def wf (genve : t) : Prop :=
  ∀ id blk, genve.id2blk id = some blk ↔ genve.blk2id blk = some id

@[irreducible, rocq_alias CEnv.load_genvenv]
def load_genvenv (genv : GEnv.t.{g}) : t :=
  { blk2id := fun blk => (genv[blk]?).map Prod.fst
    id2blk := fun id =>
      (find_idx (fun p : String × Any.t.{g} => decide (id = p.1)) genv).map Prod.fst }

instance instCoeGEnvCEnv : Coe (GEnv.t.{g}) t where
  coe := load_genvenv

@[rocq_alias CEnv.load_genvenv_wf]
theorem load_genvenv_wf (genv : GEnv.t.{g}) (WF : GEnv.wf genv) :
    wf (load_genvenv genv) := by
  intro id blk
  constructor
  · intro H
    unfold load_genvenv at H ⊢
    simp only at H ⊢
    cases hfind : find_idx
      (fun p : String × Any.t.{g} => decide (id = p.1)) genv with
    | none => simp [hfind] at H
    | some p =>
        rcases p with ⟨idx, pair⟩
        simp [hfind] at H
        subst blk
        have hidx := find_idx_some_getElem?
          (fun p : String × Any.t.{g} => decide (id = p.1)) hfind
        have hid : pair.1 = id := (of_decide_eq_true hidx.2).symm
        subst id
        simp [hidx.1]
  · intro H
    unfold load_genvenv at H ⊢
    simp only at H ⊢
    cases hget : genv[blk]? with
    | none => simp [hget] at H
    | some pair =>
        simp [hget] at H
        subst id
        have hfind := find_idx_key_of_getElem? (l := genv) (idx := blk)
          (id := pair.1) (defn := pair.2) WF hget
        simp [hfind]

@[rocq_alias CEnv.incl_env]
def incl_env (genv0 : GEnv.t.{g}) (genvenv : t) : Prop :=
  ∀ gn gd, (gn, gd) ∈ genv0 → ∃ blk, genvenv.id2blk gn = some blk

@[rocq_alias CEnv.incl_incl_env]
theorem incl_incl_env (genv0 genv1 : GEnv.t.{g}) (WF : GEnv.wf genv1)
    (INCL : ∀ x, x ∈ genv0 → x ∈ genv1) :
    incl_env genv0 (load_genvenv genv1) := by
  intro gn gd IN
  have hmem : (gn, gd) ∈ genv1 := INCL (gn, gd) IN
  rcases List.mem_iff_getElem?.mp hmem with ⟨blk, hget⟩
  refine ⟨blk, ?_⟩
  unfold load_genvenv
  simp only
  have hfind := find_idx_key_of_getElem? (l := genv1) (idx := blk)
    (id := gn) (defn := gd) WF hget
  simp [hfind]

@[rocq_alias CEnv.in_env_in_genv]
theorem in_env_in_genv (genv : GEnv.t.{g}) (blk : Nat) (symb : String)
    (WF : GEnv.wf genv)
    (FIND : (load_genvenv genv).blk2id blk = some symb) :
    ∃ «def», (symb, «def») ∈ genv := by
  unfold load_genvenv at FIND
  simp only at FIND
  cases hget : genv[blk]? with
  | none => simp [hget] at FIND
  | some pair =>
      simp [hget] at FIND
      subst symb
      exact ⟨pair.2, List.mem_iff_getElem?.mpr ⟨blk, hget⟩⟩

@[rocq_alias CEnv.in_genv_in_env]
theorem in_genv_in_env (genv : GEnv.t.{g}) («def» : Any.t.{g})
    (symb : String) (WF : GEnv.wf genv) (IN : (symb, «def») ∈ genv) :
    ∃ blk, (load_genvenv genv).blk2id blk = some symb := by
  rcases List.mem_iff_getElem?.mp IN with ⟨blk, hget⟩
  refine ⟨blk, ?_⟩
  unfold load_genvenv
  simp [hget]

@[rocq_alias CEnv.env_range_some]
theorem env_range_some (genv : GEnv.t.{g}) (blk : Nat)
    (WF : GEnv.wf genv) (BLKRANGE : blk < genv.length) :
    ∃ symb, (load_genvenv genv).blk2id blk = some symb := by
  let pair := genv[blk]
  have hget : genv[blk]? = some pair :=
    List.getElem?_eq_some_iff.mpr ⟨BLKRANGE, rfl⟩
  refine ⟨pair.1, ?_⟩
  unfold load_genvenv
  simp [hget]

@[rocq_alias CEnv.env_found_range]
theorem env_found_range (genv : GEnv.t.{g}) (symb : String) (blk : Nat)
    (WF : GEnv.wf genv)
    (FOUND : (load_genvenv genv).id2blk symb = some blk) :
    blk < genv.length := by
  unfold load_genvenv at FOUND
  simp only at FOUND
  cases hfind : find_idx
    (fun p : String × Any.t.{g} => decide (symb = p.1)) genv with
  | none => simp [hfind] at FOUND
  | some p =>
      rcases p with ⟨idx, pair⟩
      simp [hfind] at FOUND
      subst blk
      have hidx := find_idx_some_getElem?
        (fun p : String × Any.t.{g} => decide (symb = p.1)) hfind
      exact (List.getElem?_eq_some_iff.mp hidx.1).1

@[rocq_alias CEnv.in_env_in_sk]
theorem in_env_in_sk (genv : GEnv.t.{g}) (blk : Nat) (symb : String)
    (WF : GEnv.wf genv)
    (FIND : (load_genvenv genv).blk2id blk = some symb) :
    ∃ «def», (symb, «def») ∈ genv :=
  in_env_in_genv genv blk symb WF FIND

end CEnv

@[rocq_alias genv_incl_gd]
theorem genv_incl_gd (genv0 genv1 : GEnv.t.{g}) (gn : String) (blk : Nat)
    (gd : Any.t.{g}) (GWF : GEnv.wf genv1)
    (LE : ∀ x, x ∈ genv0 → x ∈ genv1)
    (BLK : (CEnv.load_genvenv genv1).id2blk gn = some blk)
    (EX : (gn, gd) ∈ genv0) :
    genv1[blk]? = some (gn, gd) := by
  have GEX : (gn, gd) ∈ genv1 := LE (gn, gd) EX
  rcases List.mem_iff_getElem?.mp GEX with ⟨n, hget⟩
  have hfind := find_idx_key_of_getElem? (l := genv1) (idx := n)
    (id := gn) (defn := gd) GWF hget
  unfold CEnv.load_genvenv at BLK
  simp [hfind] at BLK
  subst blk
  exact hget

end ClightPlus
