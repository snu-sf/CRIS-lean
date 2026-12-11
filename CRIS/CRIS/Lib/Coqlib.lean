/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Lib.sflib
public import CRIS.Lib.StdAxioms
public import CRIS.IrisCompat.Std.Classes
public meta import Iris.Std.RocqPorting

/-! # `Coqlib` (CRIS port — utility lemmas)

Lean port of `theories/lib/Coqlib.v`.  The Coq file mixes general-purpose
notations, lemmas, and a large number of Ltac tactics.  We skip the tactic
definitions (Lean 4 has its own counterparts) and port only the utility
content that has Coq-style proofs without Ltac.
-/

@[expose] public section

namespace CRIS

@[rocq_alias incl_PreOrder]
opaque incl_PreOrder (A : Type _) : Iris.Std.Preorder (@List.Subset A) := by
  exact @Iris.Std.Preorder.mk (List A) (@List.Subset A)
    { refl := fun IN => IN }
    { trans := fun IN01 IN12 => fun {_} IN => IN12 (IN01 IN) }

attribute [instance] incl_PreOrder

/-- Lean counterpart of Coq's proof-relevant `sumbool`. -/
inductive sumbool (P Q : Prop) : Type where
  | left : P → sumbool P Q
  | right : Q → sumbool P Q

@[rocq_alias sumbool_to_bool]
def sumbool_to_bool {P Q : Prop} (a : sumbool P Q) : Bool :=
  match a with
  | .left _ => true
  | .right _ => false

@[rocq_alias find_map]
theorem find_map {X Y : Type _} (f : Y → Bool) (x2y : X → Y) (xs : List X) :
    (xs.map x2y).find? f = (xs.find? (f ∘ x2y)).map x2y := by
  exact List.find?_map

@[rocq_alias cons_app]
theorem cons_app {X : Type _} (xhd : X) (xtl : List X) :
    xhd :: xtl = [xhd] ++ xtl := by
  rfl

@[rocq_alias list_map_injective]
theorem list_map_injective {A B : Type _} (f : A → B)
    (INJECTIVE : ∀ a0 a1, f a0 = f a1 → a0 = a1)
    (l0 l1 : List A) (LEQ : l0.map f = l1.map f) : l0 = l1 := by
  induction l0 generalizing l1 with
  | nil =>
      cases l1 <;> simp_all
  | cons a0 l0 IH =>
      cases l1 with
      | nil => simp at LEQ
      | cons a1 l1 =>
          simp only [List.map_cons] at LEQ
          injection LEQ with EQ0 EQ1
          have EQ : a0 = a1 := INJECTIVE a0 a1 EQ0
          subst a1
          exact congrArg (List.cons a0) (IH l1 EQ1)

@[rocq_alias app_eq_inv]
theorem app_eq_inv {A : Type _} (x0 x1 y0 y1 : List A)
    (EQ : x0 ++ x1 = y0 ++ y1) (LEN : x0.length = y0.length) :
    x0 = y0 ∧ x1 = y1 := by
  have EQ0 : x0 = y0 := by
    calc
      x0 = (x0 ++ x1).take x0.length := by simp
      _ = (y0 ++ y1).take x0.length := congrArg (List.take x0.length) EQ
      _ = (y0 ++ y1).take y0.length := by rw [LEN]
      _ = y0 := by simp
  subst y0
  exact ⟨rfl, List.append_cancel_left EQ⟩

@[rocq_alias firstn_S]
theorem firstn_S {A : Type _} (l : List A) (n : Nat) :
    (l.length ≤ n ∧ l.take (n + 1) = l.take n) ∨
      (n < l.length ∧ ∃ x, l.take (n + 1) = l.take n ++ [x]) := by
  induction l generalizing n with
  | nil =>
      left
      simp
  | cons a l IH =>
      cases n with
      | zero =>
          right
          simp
      | succ n =>
          rcases IH n with H | H
          · left
            rcases H with ⟨HLEN, HFIRST⟩
            constructor
            · simp at HLEN ⊢
              omega
            · simpa [Nat.succ_eq_add_one] using congrArg (List.cons a) HFIRST
          · right
            rcases H with ⟨HLEN, x, HFIRST⟩
            constructor
            · simp at HLEN ⊢
              omega
            · refine ⟨x, ?_⟩
              simpa [Nat.succ_eq_add_one] using congrArg (List.cons a) HFIRST

/-- Coq's `List.nodup`, parameterized by an explicit equality decision. -/
def nodup {X : Type _} (x_dec : DecidableEq X) : List X → List X
  | [] => []
  | x :: xs =>
      letI : DecidableEq X := x_dec
      if x ∈ xs then nodup x_dec xs else x :: nodup x_dec xs

@[rocq_alias nodup_length]
theorem nodup_length {X : Type _} (xs : List X) (x_dec : DecidableEq X) :
    (nodup x_dec xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [nodup]
  | cons x xs IH =>
      letI : DecidableEq X := x_dec
      by_cases IN : x ∈ xs
      · rw [nodup]
        simp only [IN, ↓reduceIte, List.length_cons]
        exact Nat.le.step IH
      · simp [nodup, IN, IH]

@[rocq_alias nodup_app_l]
theorem nodup_app_l {A : Type _} (l0 l1 : List A) (ND : (l0 ++ l1).Nodup) :
    l0.Nodup :=
  (List.nodup_append.mp ND).1

@[rocq_alias nodup_app_r]
theorem nodup_app_r {A : Type _} (l0 l1 : List A) (ND : (l0 ++ l1).Nodup) :
    l1.Nodup :=
  (List.nodup_append.mp ND).2.1

@[rocq_alias nodup_comm]
theorem nodup_comm {A : Type _} (l0 l1 : List A) (NODUP : (l0 ++ l1).Nodup) :
    (l1 ++ l0).Nodup := by
  exact List.perm_append_comm.nodup_iff.mp NODUP

@[rocq_alias NoDup_snoc]
theorem NoDup_snoc {X : Type _} (x : X) (xs : List X)
    (NIN : x ∉ xs) (NDUP : xs.Nodup) : (xs ++ [x]).Nodup := by
  rw [List.nodup_append]
  refine ⟨NDUP, by simp, ?_⟩
  intro a IN0 b IN1
  simp only [List.mem_singleton] at IN1
  subst b
  exact fun EQ => NIN (EQ ▸ IN0)

@[rocq_alias NoDup_rev]
theorem NoDup_rev {X : Type _} (xs : List X) (UNIQ : xs.Nodup) : xs.reverse.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs IH =>
      rw [List.nodup_cons] at UNIQ
      rw [List.reverse_cons]
      apply NoDup_snoc
      · simpa only [List.mem_reverse] using UNIQ.1
      · exact IH UNIQ.2

@[rocq_alias NoDup_app_disjoint]
theorem NoDup_app_disjoint {A : Type _} (l0 l1 : List A)
    (NODUP : (l0 ++ l1).Nodup) :
    ∀ a, a ∈ l0 → a ∈ l1 → False := by
  obtain ⟨_, _, HDISJ⟩ := List.nodup_append.mp NODUP
  intro a IN0 IN1
  exact HDISJ a IN0 a IN1 rfl

@[rocq_alias func_ext_rev]
theorem func_ext_rev {A B : Type _} (a : A) (f g : A → B) (EQ : f = g) :
    f a = g a :=
  congrFun EQ a

@[rocq_alias NoDup_inj_aux]
theorem NoDup_inj_aux {X Y : Type _} (f : X → Y) (xs : List X)
    (NODUP : (xs.map f).Nodup) (x0 x1 : X) (NEQ : x0 ≠ x1)
    (IN0 : x0 ∈ xs) (IN1 : x1 ∈ xs) : f x0 ≠ f x1 := by
  induction xs with
  | nil => simp at IN0
  | cons x xs IH =>
      rw [List.map_cons, List.nodup_cons] at NODUP
      rcases NODUP with ⟨NIN, NODUP⟩
      rcases List.mem_cons.mp IN0 with EQ0 | IN0
      · subst x0
        rcases List.mem_cons.mp IN1 with EQ1 | IN1
        · intro _
          exact NEQ EQ1.symm
        · intro EQ
          apply NIN
          rw [List.mem_map]
          exact ⟨x1, IN1, EQ.symm⟩
      · rcases List.mem_cons.mp IN1 with EQ1 | IN1
        · subst x1
          intro EQ
          apply NIN
          rw [List.mem_map]
          exact ⟨x0, IN0, EQ⟩
        · exact IH NODUP IN0 IN1

/-- The `top1`/`top2`/.../`top6` constants: predicates that are trivially
true in any number of arguments. -/
@[rocq_alias top1]
abbrev top1 {α : Sort _} (_ : α) : Prop := True

@[rocq_alias top2]
abbrev top2 {α β : Sort _} (_ : α) (_ : β) : Prop := True

@[rocq_alias top3]
abbrev top3 {α β γ : Sort _} (_ : α) (_ : β) (_ : γ) : Prop := True

@[rocq_alias top4]
abbrev top4 {α β γ δ : Sort _} (_ : α) (_ : β) (_ : γ) (_ : δ) : Prop := True

@[rocq_alias top5]
abbrev top5 {α β γ δ ε : Sort _} (_ : α) (_ : β) (_ : γ) (_ : δ) (_ : ε) : Prop := True

@[rocq_alias top6]
abbrev top6 {α β γ δ ε ζ : Sort _} (_ : α) (_ : β) (_ : γ) (_ : δ) (_ : ε) (_ : ζ) : Prop :=
  True

@[rocq_alias map_fst]
def map_fst {A B C : Type _} (f : A → C) : A × B → C × B
  | (a, b) => (f a, b)

@[rocq_alias map_snd]
def map_snd {A B C : Type _} (f : B → C) : A × B → A × C
  | (a, b) => (a, f b)

@[rocq_alias fst_map_snd]
theorem fst_map_snd {A B C : Type _} (f : B → C) :
    (Prod.fst ∘ @map_snd A B C f) = Prod.fst := by
  funext ab
  cases ab
  rfl

@[rocq_alias or_else]
def or_else {X : Type _} (ox : Option X) (d : X) : X :=
  match ox with
  | some x => x
  | none => d

@[rocq_alias flat_map_map]
theorem flat_map_map {A B C : Type _} (f : A → B) (g : B → List C) (l : List A) :
    (l.map f).flatMap g = l.flatMap (g ∘ f) := by
  exact List.flatMap_map f g l

@[rocq_alias map_flat_map]
theorem map_flat_map {A B C : Type _} (f : A → List B) (g : B → C) (l : List A) :
    (l.flatMap f).map g = (l.map f).flatMap (List.map g) := by
  rw [List.map_flatMap, List.flatMap_map]

@[rocq_alias flat_map_single]
theorem flat_map_single {A B : Type _} (f : A → B) (l : List A) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l IH => simp [IH]

/-- Maximum of a list of naturals, with zero for the empty list. -/
def list_max : List Nat → Nat
  | [] => 0
  | n :: ns => max n (list_max ns)

theorem list_max_app (l1 l2 : List Nat) :
    list_max (l1 ++ l2) = max (list_max l1) (list_max l2) := by
  induction l1 with
  | nil => simp [list_max]
  | cons n l1 IH => simp [list_max, IH, Nat.max_assoc]

theorem list_max_perm {l1 l2 : List Nat} (PERM : l1.Perm l2) :
    list_max l1 = list_max l2 := by
  induction PERM with
  | nil => rfl
  | cons n PERM IH => simp [list_max, IH]
  | swap n m l => simp [list_max, Nat.max_left_comm]
  | trans _ _ IH1 IH2 => exact IH1.trans IH2

@[rocq_alias string_length_app]
theorem string_length_app (s1 s2 : String) :
    (s1 ++ s2).length = s1.length + s2.length :=
  String.length_append s1 s2

@[rocq_alias strings_maxlen]
def strings_maxlen (l : List String) : Nat :=
  list_max (l.map String.length)

@[rocq_alias string_repeat]
def string_repeat (s : String) : Nat → String
  | 0 => ""
  | n + 1 => s ++ string_repeat s n

@[rocq_alias string_repeat_length]
theorem string_repeat_length (s : String) (n : Nat) :
    (string_repeat s n).length = n * s.length := by
  induction n with
  | zero => simp [string_repeat]
  | succ n IH =>
      rw [string_repeat, String.length_append, IH, Nat.succ_mul]
      omega

@[rocq_alias strings_maxlen_app]
theorem strings_maxlen_app (l1 l2 : List String) :
    strings_maxlen (l1 ++ l2) = max (strings_maxlen l1) (strings_maxlen l2) := by
  simp [strings_maxlen, List.map_append, list_max_app]

@[rocq_alias strings_maxlen_notin]
theorem strings_maxlen_notin (s : String) (l : List String)
    (LONG : strings_maxlen l < s.length) :
    l.any (fun s' => s == s') = false := by
  induction l with
  | nil => rfl
  | cons a l IH =>
      have NEQ : s ≠ a := by
        intro EQ
        subst a
        simp [strings_maxlen, list_max] at LONG
        have HLE := Nat.le_max_left s.length (list_max (List.map String.length l))
        omega
      have LONG' : strings_maxlen l < s.length := by
        simp [strings_maxlen, list_max] at LONG ⊢
        omega
      simp [NEQ, IH LONG']

@[rocq_alias string_ex_not_in]
theorem string_ex_not_in (l : List String) : ∃ s, s ∉ l := by
  let s := string_repeat "H" (1 + strings_maxlen l)
  refine ⟨s, ?_⟩
  intro IN
  have HANY : l.any (fun s' => s == s') = true := by
    rw [List.any_eq_true]
    exact ⟨s, IN, by simp⟩
  have HLONG : strings_maxlen l < s.length := by
    dsimp [s]
    rw [string_repeat_length]
    change strings_maxlen l < (1 + strings_maxlen l) * 1
    omega
  rw [strings_maxlen_notin s l HLONG] at HANY
  contradiction

/-- The `maxlen` of a list of strings: the maximum length among the strings. -/
@[rocq_alias maxlen]
def maxlen (l : List String) : Nat :=
  list_max (l.map String.length)

/-- Coq `mname_long`: a module name made from `n` dots. -/
@[rocq_alias mname_long]
def mname_long : Nat → String
  | 0 => ""
  | n + 1 => "." ++ mname_long n

@[rocq_alias mname_long_length]
theorem mname_long_length (n : Nat) : (mname_long n).length = n := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [mname_long, String.length_append, ih]
      change 1 + n = n + 1
      omega

@[rocq_alias elem_of_maxlen]
theorem elem_of_maxlen (fn : String) :
    ∀ s : List String, fn ∈ s → fn.length ≤ maxlen s
  | [], h => by cases h
  | hd :: tl, h => by
      simp only [List.mem_cons] at h
      simp only [maxlen, List.map_cons, list_max]
      cases h with
      | inl h =>
          rw [h]
          exact Nat.le_max_left (String.length hd) (maxlen tl)
      | inr h =>
          exact Nat.le_trans (elem_of_maxlen fn tl h)
            (Nat.le_max_right (String.length hd) (maxlen tl))

@[rocq_alias maxlen_app]
theorem maxlen_app (s1 s2 : List String) :
    maxlen (s1 ++ s2) = max (maxlen s1) (maxlen s2) := by
  simp [maxlen, List.map_append, list_max_app]

@[rocq_alias list_max_in]
theorem list_max_in (k : Nat) (ns : List Nat) (IN : k ∈ ns) : k ≤ list_max ns := by
  induction ns with
  | nil => simp at IN
  | cons n ns IH =>
      rcases List.mem_cons.mp IN with EQ | IN
      · subst n
        exact Nat.le_max_left _ _
      · exact Nat.le_trans (IH IN) (Nat.le_max_right _ _)

namespace Seal

/-- Opaque sealing wrapper used by Coq CRIS to hide selected definitions behind
an explicit unsealing lemma. -/
@[rocq_alias Seal.sealing]
def sealing (_key : String) {X : Type u} (x : X) : X := x

@[rocq_alias Seal.sealing_eq]
theorem sealing_eq (key : String) {X : Type u} (x : X) : sealing key x = x := rfl

attribute [irreducible] sealing

end Seal

end CRIS
