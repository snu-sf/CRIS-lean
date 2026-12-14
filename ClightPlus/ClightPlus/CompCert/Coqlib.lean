/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Batteries.Data.List.Perm
public import Iris.Std.Positives
public meta import Iris.Std.RocqPorting

@[expose] public section

namespace Pos

@[rocq_alias Pos.of_succ_nat]
abbrev of_succ_nat (n : Nat) : Pos := Pos.ofNat n

@[rocq_alias Pos.of_nat]
def of_nat : Nat → Pos
  | 0 => Pos.xH
  | n + 1 => Pos.of_succ_nat n

@[rocq_alias Pos.ltb]
def ltb (x y : Pos) : Bool := decide (x.toNat < y.toNat)

@[rocq_alias Pos.max]
def max (x y : Pos) : Pos :=
  if x.toNat ≤ y.toNat then y else x

theorem succ_toNat (p : Pos) : p.succ.toNat = p.toNat + 1 := by
  induction p with
  | xH => rfl
  | xO p => simp [Pos.succ, Pos.toNat]
  | xI p ih => simp [Pos.succ, Pos.toNat, ih]; omega

end Pos

namespace ClightPlus

namespace SuccNat2Pos

private theorem toNat_ofNat (n : Nat) : (Pos.ofNat n).toNat = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Pos.ofNat, Pos.succ_toNat, ih]

@[rocq_alias SuccNat2Pos.pred_id]
theorem pred_id (n : Nat) : Nat.pred (Pos.of_succ_nat n).toNat = n := by
  change Nat.pred (Pos.ofNat n).toNat = n
  rw [toNat_ofNat]
  rfl

end SuccNat2Pos

@[rocq_alias list_forall2_app]
theorem list_forall2_app {A B : Type} (P : A → B → Prop)
    (a2 : List A) (b2 : List B) (a1 : List A) (b1 : List B)
    (H1 : List.Forall₂ P a1 b1) (H2 : List.Forall₂ P a2 b2) :
    List.Forall₂ P (a1 ++ a2) (b1 ++ b2) := by
  induction H1 with
  | nil => exact H2
  | cons HP _ IH =>
      exact List.Forall₂.cons HP IH

@[rocq_alias list_forall2_length]
theorem list_forall2_length {A B : Type} (P : A → B → Prop)
    (l1 : List A) (l2 : List B) (H : List.Forall₂ P l1 l2) :
    l1.length = l2.length := by
  induction H with
  | nil => rfl
  | cons _ _ IH =>
      simp only [List.length_cons, IH]

@[rocq_alias list_forall2_in_left]
theorem list_forall2_in_left {A B : Type} (P : A → B → Prop)
    (x1 : A) (l1 : List A) (l2 : List B)
    (H : List.Forall₂ P l1 l2) (IN : x1 ∈ l1) :
    ∃ x2, x2 ∈ l2 ∧ P x1 x2 := by
  induction H with
  | nil => simp at IN
  | @cons a b l1 l2 HEAD _TAIL IH =>
      rcases List.mem_cons.mp IN with SAME | MEMBER
      · subst x1
        exact ⟨b, List.mem_cons_self, HEAD⟩
      · rcases IH MEMBER with ⟨x2, MEMBER', REL⟩
        exact ⟨x2, List.mem_cons_of_mem b MEMBER', REL⟩

@[rocq_alias list_forall2_in_right]
theorem list_forall2_in_right {A B : Type} (P : A → B → Prop)
    (x2 : B) (l1 : List A) (l2 : List B)
    (H : List.Forall₂ P l1 l2) (IN : x2 ∈ l2) :
    ∃ x1, x1 ∈ l1 ∧ P x1 x2 := by
  induction H with
  | nil => simp at IN
  | @cons a b l1 l2 HEAD _TAIL IH =>
      rcases List.mem_cons.mp IN with SAME | MEMBER
      · subst x2
        exact ⟨a, List.mem_cons_self, HEAD⟩
      · rcases IH MEMBER with ⟨x1, MEMBER', REL⟩
        exact ⟨x1, List.mem_cons_of_mem a MEMBER', REL⟩

@[rocq_alias option_rel]
inductive option_rel {A B : Type} (R : A → B → Prop) :
    Option A → Option B → Prop where
  | option_rel_none : option_rel R none none
  | option_rel_some (x : A) (y : B) :
      R x y → option_rel R (some x) (some y)

export option_rel (option_rel_none option_rel_some)

@[rocq_alias Coqlib.option_map]
def option_map {A B : Type} (f : A → B) : Option A → Option B
  | none => none
  | some x => some (f x)

@[rocq_alias Coqlib.sum_left_map]
def sum_left_map {A B C : Type} (f : A → B) : A ⊕ C → B ⊕ C
  | Sum.inl x => Sum.inl (f x)
  | Sum.inr x => Sum.inr x

@[rocq_alias Plt]
def Plt (x y : Pos) : Prop := x.toNat < y.toNat

@[rocq_alias Plt_ne]
theorem Plt_ne (x y : Pos) (H : Plt x y) : x ≠ y := by
  intro SAME
  subst y
  unfold Plt at H
  omega

@[rocq_alias Plt_trans]
theorem Plt_trans (x y z : Pos) (Hxy : Plt x y) (Hyz : Plt y z) :
    Plt x z := by
  unfold Plt at *
  omega

@[rocq_alias Ple]
def Ple (x y : Pos) : Prop := x.toNat ≤ y.toNat

@[rocq_alias Ple_refl]
theorem Ple_refl (p : Pos) : Ple p p := by
  simp [Ple]

@[rocq_alias Ple_trans]
theorem Ple_trans (p q r : Pos) (Hpq : Ple p q) (Hqr : Ple q r) :
    Ple p r := by
  unfold Ple at *
  omega

@[rocq_alias Plt_Ple]
theorem Plt_Ple (p q : Pos) (H : Plt p q) : Ple p q := by
  unfold Plt Ple at *
  omega

@[rocq_alias Plt_succ]
theorem Plt_succ (x : Pos) : Plt x x.succ := by
  simp [Plt, Pos.succ_toNat]

@[rocq_alias Ple_succ]
theorem Ple_succ (p : Pos) : Ple p p.succ :=
  Plt_Ple p p.succ (Plt_succ p)

@[rocq_alias Plt_Ple_trans]
theorem Plt_Ple_trans (p q r : Pos) (Hpq : Plt p q) (Hqr : Ple q r) :
    Plt p r := by
  unfold Plt Ple at *
  omega

@[rocq_alias Plt_strict]
theorem Plt_strict (p : Pos) : ¬Plt p p := by
  simp [Plt]

@[rocq_alias Plt_trans_succ]
theorem Plt_trans_succ {x y : Pos} (H : Plt x y) : Plt x y.succ := by
  simp only [Plt, Pos.succ_toNat] at H ⊢
  omega

@[rocq_alias Plt_succ_inv]
theorem Plt_succ_inv (x y : Pos) (H : Plt x y.succ) :
    Plt x y ∨ x = y := by
  unfold Plt at *
  rw [Pos.succ_toNat] at H
  by_cases LT : x.toNat < y.toNat
  · exact Or.inl LT
  · right
    apply Pos.Pos_toNat_inj
    omega

@[irreducible, rocq_alias plt]
def plt (x y : Pos) : Decidable (Plt x y) := by
  unfold Plt
  infer_instance

@[rocq_alias Z_to_nat_neg]
theorem Z_to_nat_neg (n : _root_.Int) (H : n ≤ 0) : n.toNat = 0 := by
  exact _root_.Int.toNat_of_nonpos H

@[rocq_alias Z_to_nat_max]
theorem Z_to_nat_max (z : _root_.Int) :
    _root_.Int.ofNat z.toNat = max z 0 := by
  exact _root_.Int.ofNat_toNat z

namespace Coqlib

@[rocq_alias Coqlib.list_disjoint]
abbrev list_disjoint {A : Type} (l1 l2 : List A) : Prop :=
  l1.Disjoint l2

@[rocq_alias Coqlib.list_disjoint_dec]
def list_disjoint_dec {A : Type}
    (eqA_dec : ∀ x y : A, Decidable (x = y))
    (l1 l2 : List A) : Decidable (list_disjoint l1 l2) :=
  letI : DecidableEq A := fun x y => eqA_dec x y
  match l1 with
  | [] => isTrue (by
      intro x H
      exact (List.not_mem_nil H).elim)
  | a :: tail =>
      if HA : a ∈ l2 then
        isFalse (by
          intro HD
          exact HD List.mem_cons_self HA)
      else
        match list_disjoint_dec eqA_dec tail l2 with
        | isFalse HTAIL =>
            isFalse (by
              intro HD
              apply HTAIL
              intro x HX1 HX2
              exact HD (List.mem_cons_of_mem a HX1) HX2)
        | isTrue HTAIL =>
            isTrue (by
              intro x HX1 HX2
              rcases List.mem_cons.mp HX1 with HEQ | HX1
              · subst x
                exact HA HX2
              · exact HTAIL HX1 HX2)

@[rocq_alias Coqlib.list_norepet]
abbrev list_norepet {A : Type} (l : List A) : Prop := l.Nodup

@[rocq_alias Coqlib.list_norepet_dec]
def list_norepet_dec {A : Type}
    (eqA_dec : ∀ x y : A, Decidable (x = y))
    (l : List A) : Decidable (list_norepet l) := by
  letI : DecidableEq A := fun x y => eqA_dec x y
  exact inferInstance

/-! ## Well-founded orderings -/

@[rocq_alias Coqlib.lex_ord]
inductive lex_ord {A B : Type}
    (ordA : A → A → Prop) (ordB : B → B → Prop) :
    A × B → A × B → Prop where
  | lex_ord_left (a1 : A) (b1 : B) (a2 : A) (b2 : B)
      (H : ordA a1 a2) :
      lex_ord ordA ordB (a1, b1) (a2, b2)
  | lex_ord_right (a : A) (b1 b2 : B) (H : ordB b1 b2) :
      lex_ord ordA ordB (a, b1) (a, b2)

@[rocq_alias Coqlib.wf_lex_ord]
theorem wf_lex_ord {A B : Type}
    (ordA : A → A → Prop) (ordB : B → B → Prop)
    (Awf : WellFounded ordA) (Bwf : WellFounded ordB) :
    WellFounded (lex_ord ordA ordB) := by
  have H : ∀ a, Acc ordA a → ∀ b, Acc ordB b →
      Acc (lex_ord ordA ordB) (a, b) := by
    intro a ACCA
    induction ACCA with
    | intro a _PREDA IHA =>
        intro b ACCB
        induction ACCB with
        | intro b _PREDB IHB =>
            apply Acc.intro
            intro p REL
            cases REL with
            | lex_ord_left a1 b1 _ _ HA =>
                exact IHA a1 HA b1 (Bwf.apply b1)
            | lex_ord_right _ b1 _ HB =>
                exact IHB b1 HB
  refine ⟨?_⟩
  intro p
  rcases p with ⟨a, b⟩
  exact H a (Awf.apply a) b (Bwf.apply b)

@[rocq_alias Coqlib.transitive_lex_ord]
theorem transitive_lex_ord {A B : Type}
    (ordA : A → A → Prop) (ordB : B → B → Prop)
    (trA : ∀ x y z, ordA x y → ordA y z → ordA x z)
    (trB : ∀ x y z, ordB x y → ordB y z → ordB x z) :
    ∀ x y z, lex_ord ordA ordB x y →
      lex_ord ordA ordB y z → lex_ord ordA ordB x z := by
  intro x y z HXY HYZ
  cases HXY with
  | lex_ord_left a1 b1 a2 b2 HA =>
      cases HYZ with
      | lex_ord_left _ _ a3 b3 HA' =>
          exact lex_ord.lex_ord_left a1 b1 a3 b3
            (trA a1 a2 a3 HA HA')
      | lex_ord_right _ _ b3 _ =>
          exact lex_ord.lex_ord_left a1 b1 a2 b3 HA
  | lex_ord_right a b1 b2 HB =>
      cases HYZ with
      | lex_ord_left _ _ a3 b3 HA =>
          exact lex_ord.lex_ord_left a b1 a3 b3 HA
      | lex_ord_right _ _ b3 HB' =>
          exact lex_ord.lex_ord_right a b1 b3
            (trB b1 b2 b3 HB HB')

/-! ## Nonempty lists -/

@[rocq_alias Coqlib.nlist]
inductive nlist (A : Type) : Type where
  | nbase (a : A)
  | ncons (a : A) (tail : nlist A)

export nlist (nbase ncons)

@[rocq_alias Coqlib.nfirst]
def nfirst {A : Type} : nlist A → A
  | nbase a => a
  | ncons a _ => a

@[rocq_alias Coqlib.nlast]
def nlast {A : Type} : nlist A → A
  | nbase a => a
  | ncons _ tail => nlast tail

@[rocq_alias Coqlib.nIn]
def nIn {A : Type} (x : A) : nlist A → Prop
  | nbase a => a = x
  | ncons a tail => a = x ∨ nIn x tail

@[rocq_alias Coqlib.nlist_forall2]
inductive nlist_forall2 {A B : Type} (R : A → B → Prop) :
    nlist A → nlist B → Prop where
  | nbase_forall2 (a : A) (b : B) (H : R a b) :
      nlist_forall2 R (nbase a) (nbase b)
  | ncons_forall2 (a : A) (tailA : nlist A) (b : B)
      (tailB : nlist B) (H : R a b)
      (Htail : nlist_forall2 R tailA tailB) :
      nlist_forall2 R (ncons a tailA) (ncons b tailB)

export nlist_forall2 (nbase_forall2 ncons_forall2)

@[rocq_alias Coqlib.nlist_forall2_imply]
theorem nlist_forall2_imply
    (P1 : A → B → Prop) (l1 : nlist A) (l2 : nlist B)
    (Hrel : nlist_forall2 P1 l1 l2)
    (P2 : A → B → Prop)
    (Himp : ∀ v1 v2, nIn v1 l1 → nIn v2 l2 → P1 v1 v2 → P2 v1 v2) :
    nlist_forall2 P2 l1 l2 := by
  induction Hrel with
  | nbase_forall2 a b Hab =>
      exact nbase_forall2 a b (Himp a b rfl rfl Hab)
  | ncons_forall2 a tailA b tailB Hab Htail IH =>
      apply ncons_forall2 a tailA b tailB
      · exact Himp a b (Or.inl rfl) (Or.inl rfl) Hab
      · apply IH
        intro v1 v2 Hv1 Hv2 Hv
        exact Himp v1 v2 (Or.inr Hv1) (Or.inr Hv2) Hv

/-! ## Euclidean division and modulus -/

@[rocq_alias Z_div_mod_eq]
theorem Z_div_mod_eq (a b : _root_.Int) (HB : 0 < b) :
    a = b * (a / b) + a % b := by
  exact (_root_.Int.mul_ediv_add_emod a b).symm

@[rocq_alias Zmod_unique]
theorem Zmod_unique (x y a b : _root_.Int)
    (HEQ : x = a * y + b) (HRANGE : 0 ≤ b ∧ b < y) :
    x % y = b := by
  subst x
  rw [_root_.Int.mul_add_emod_self_right]
  exact _root_.Int.emod_eq_of_lt HRANGE.1 HRANGE.2

@[rocq_alias Zdiv_unique]
theorem Zdiv_unique (x y a b : _root_.Int)
    (HEQ : x = a * y + b) (HRANGE : 0 ≤ b ∧ b < y) :
    x / y = a := by
  subst x
  apply (_root_.Int.ediv_eq_iff_of_pos (by omega)).2
  constructor <;> omega

@[rocq_alias Zdiv_Zdiv]
theorem Zdiv_Zdiv (a b c : _root_.Int) (HB : 0 < b) (HC : 0 < c) :
    (a / b) / c = a / (b * c) := by
  exact _root_.Int.ediv_ediv_of_nonneg (by omega)

@[rocq_alias Zdiv_interval_1]
theorem Zdiv_interval_1 (lo hi a b : _root_.Int)
    (HLO : lo ≤ 0) (HHI : 0 < hi) (HB : 0 < b)
    (HRANGE : lo * b ≤ a ∧ a < hi * b) :
    lo ≤ a / b ∧ a / b < hi := by
  constructor
  · exact _root_.Int.le_ediv_of_mul_le HB HRANGE.1
  · exact _root_.Int.ediv_lt_of_lt_mul HB HRANGE.2

@[rocq_alias Zdivide_interval]
theorem Zdivide_interval (a b c : _root_.Int)
    (POS : 0 < c) (RANGE : 0 ≤ a ∧ a < b)
    (DIVA : c ∣ a) (DIVB : c ∣ b) :
    0 ≤ a ∧ a ≤ b - c := by
  rcases DIVA with ⟨x, HX⟩
  rcases DIVB with ⟨y, HY⟩
  rw [HX, HY] at RANGE ⊢
  constructor
  · exact RANGE.1
  · have HXY : x < y := by
      apply (_root_.Int.mul_lt_mul_left POS).mp
      simpa only [_root_.Int.mul_comm] using RANGE.2
    have HLE : x ≤ y - 1 := by omega
    have HMUL := _root_.Int.mul_le_mul_of_nonneg_left HLE (by omega : 0 ≤ c)
    calc
      c * x ≤ c * (y - 1) := HMUL
      _ = c * y - c := by
        rw [_root_.Int.mul_sub]
        simp only [_root_.Int.mul_one]

@[rocq_alias Coqlib.align]
def align (n amount : _root_.Int) : _root_.Int :=
  ((n + amount - 1) / amount) * amount

@[rocq_alias align_le]
theorem align_le (x y : _root_.Int) (H : 0 < y) : x ≤ align x y := by
  unfold align
  have Hdiv := _root_.Int.ediv_mul_add_emod (x + y - 1) y
  have Hmod := _root_.Int.emod_lt_of_pos (x + y - 1) H
  omega

@[rocq_alias align_divides]
theorem align_divides (x y : _root_.Int) (H : 0 < y) : y ∣ align x y := by
  have _Hy : y ≠ 0 := by omega
  refine ⟨(x + y - 1) / y, ?_⟩
  simp [align, _root_.Int.mul_comm]

@[rocq_alias Coqlib.zlt]
def zlt (x y : _root_.Int) : Decidable (x < y) := inferInstance

@[rocq_alias Coqlib.zle]
def zle (x y : _root_.Int) : Decidable (x ≤ y) := inferInstance

@[rocq_alias Coqlib.proj_sumbool]
def proj_sumbool {P : Prop} : Decidable P → Bool
  | .isTrue _ => true
  | .isFalse _ => false

/-! ## Lists indexed by mathematical integers -/

@[rocq_alias list_length_z_aux]
def list_length_z_aux {A : Type} : List A → _root_.Int → _root_.Int
  | [], acc => acc
  | _ :: tl, acc => list_length_z_aux tl (acc + 1)

@[rocq_alias list_length_z_aux_shift]
theorem list_length_z_aux_shift {A : Type} (l : List A)
    (n m : _root_.Int) :
    list_length_z_aux l n = list_length_z_aux l m + (n - m) := by
  induction l generalizing n m with
  | nil =>
      simp [list_length_z_aux]
      omega
  | cons hd tl IH =>
      simp only [list_length_z_aux]
      rw [IH (n + 1) (m + 1)]
      omega

@[rocq_alias list_length_z]
def list_length_z {A : Type} (l : List A) : _root_.Int :=
  list_length_z_aux l 0

@[rocq_alias list_length_z_cons]
theorem list_length_z_cons {A : Type} (hd : A) (tl : List A) :
    list_length_z (hd :: tl) = list_length_z tl + 1 := by
  unfold list_length_z
  simp only [list_length_z_aux]
  simp only [Int.zero_add]
  rw [list_length_z_aux_shift tl 1 0]
  omega

@[rocq_alias list_length_z_pos]
theorem list_length_z_pos {A : Type} (l : List A) :
    0 ≤ list_length_z l := by
  induction l with
  | nil =>
      simp [list_length_z, list_length_z_aux]
  | cons hd tl IH =>
      rw [list_length_z_cons]
      omega

@[rocq_alias list_length_z_map]
theorem list_length_z_map {A B : Type} (f : A → B) (l : List A) :
    list_length_z (List.map f l) = list_length_z l := by
  induction l with
  | nil => rfl
  | cons hd tl IH =>
      simp only [List.map_cons]
      rw [list_length_z_cons, list_length_z_cons, IH]

@[rocq_alias list_nth_z]
def list_nth_z {A : Type} : List A → _root_.Int → Option A
  | [], _ => none
  | hd :: tl, n =>
      if n = 0 then some hd else list_nth_z tl (n - 1)

@[rocq_alias list_nth_z_in]
theorem list_nth_z_in {A : Type} (l : List A) (n : _root_.Int) (x : A)
    (H : list_nth_z l n = some x) : x ∈ l := by
  induction l generalizing n with
  | nil =>
      simp [list_nth_z] at H
  | cons hd tl IH =>
      simp only [list_nth_z] at H
      split at H <;> rename_i Hn
      · have Heq : hd = x := Option.some.inj H
        exact List.mem_cons.mpr (Or.inl Heq.symm)
      · exact List.mem_cons.mpr (Or.inr (IH (n - 1) H))

@[rocq_alias list_nth_z_map]
theorem list_nth_z_map {A B : Type} (f : A → B) (l : List A)
    (n : _root_.Int) :
    list_nth_z (List.map f l) n = Option.map f (list_nth_z l n) := by
  induction l generalizing n with
  | nil => rfl
  | cons hd tl IH =>
      simp only [List.map_cons, list_nth_z]
      split
      · rfl
      · exact IH (n - 1)

@[rocq_alias list_nth_z_range]
theorem list_nth_z_range {A : Type} (l : List A) (n : _root_.Int) (x : A)
    (H : list_nth_z l n = some x) :
    0 ≤ n ∧ n < list_length_z l := by
  induction l generalizing n with
  | nil =>
      simp [list_nth_z] at H
  | cons hd tl IH =>
      rw [list_length_z_cons]
      simp only [list_nth_z] at H
      split at H <;> rename_i Hn
      · subst n
        have Hlen := list_length_z_pos tl
        omega
      · have Hrange := IH (n - 1) H
        omega

end Coqlib

/-! ## Folding a function over a list -/

@[rocq_alias list_fold_left]
def list_fold_left {A B : Type} (f : A → B → B) : B → List A → B
  | accu, [] => accu
  | accu, x :: l => list_fold_left f (f x accu) l

@[rocq_alias list_fold_right]
def list_fold_right {A B : Type} (f : A → B → B)
    (l : List A) (base : B) : B :=
  list_fold_left f base l.reverse

@[rocq_alias list_fold_left_app]
theorem list_fold_left_app {A B : Type} (f : A → B → B)
    (l1 l2 : List A) (accu : B) :
    list_fold_left f accu (l1 ++ l2) =
      list_fold_left f (list_fold_left f accu l1) l2 := by
  induction l1 generalizing accu with
  | nil => rfl
  | cons x l1 ih =>
      simp only [List.cons_append, list_fold_left]
      exact ih (f x accu)

@[rocq_alias list_fold_right_eq]
theorem list_fold_right_eq {A B : Type} (f : A → B → B)
    (l : List A) (base : B) :
    list_fold_right f l base =
      match l with
      | [] => base
      | x :: l' => f x (list_fold_right f l' base) := by
  cases l with
  | nil => rfl
  | cons x l =>
      unfold list_fold_right
      simp only [List.reverse_cons]
      rw [list_fold_left_app]
      rfl

@[rocq_alias list_fold_right_spec]
theorem list_fold_right_spec {A B : Type} (f : A → B → B)
    (l : List A) (base : B) :
    list_fold_right f l base = List.foldr f base l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      rw [list_fold_right_eq]
      simp only [List.foldr]
      rw [ih]

/-! ## Suffixes of lists -/

@[rocq_alias is_tail]
inductive is_tail {A : Type} : List A → List A → Prop where
  | is_tail_refl (c : List A) : is_tail c c
  | is_tail_cons (i : A) {c1 c2 : List A} :
      is_tail c1 c2 → is_tail c1 (i :: c2)

export is_tail (is_tail_refl is_tail_cons)

private theorem is_tail_mem_of_mem {A : Type} {l1 l2 : List A}
    (H : is_tail l1 l2) {x : A} (HX : x ∈ l1) : x ∈ l2 := by
  induction H with
  | is_tail_refl => exact HX
  | is_tail_cons i H IH => exact List.mem_cons_of_mem i (IH HX)

private theorem is_tail_trans_aux {A : Type} {l1 l2 l3 : List A}
    (H12 : is_tail l1 l2) (H23 : is_tail l2 l3) : is_tail l1 l3 := by
  induction H23 with
  | is_tail_refl => exact H12
  | is_tail_cons i H IH => exact is_tail_cons i (IH H12)

@[rocq_alias is_tail_in]
theorem is_tail_in {A : Type} (i : A) (c1 c2 : List A)
    (H : is_tail (i :: c1) c2) : i ∈ c2 := by
  exact is_tail_mem_of_mem H List.mem_cons_self

@[rocq_alias is_tail_cons_left]
theorem is_tail_cons_left {A : Type} (i : A) (c1 c2 : List A)
    (H : is_tail (i :: c1) c2) : is_tail c1 c2 := by
  exact is_tail_trans_aux (is_tail_cons i (is_tail_refl c1)) H

@[rocq_alias is_tail_incl]
theorem is_tail_incl {A : Type} (l1 l2 : List A)
    (H : is_tail l1 l2) : ∀ x, x ∈ l1 → x ∈ l2 := by
  intro x HX
  exact is_tail_mem_of_mem H HX

@[rocq_alias is_tail_trans]
theorem is_tail_trans {A : Type} (l1 l2 : List A)
    (H12 : is_tail l1 l2) (l3 : List A) (H23 : is_tail l2 l3) :
    is_tail l1 l3 := by
  exact is_tail_trans_aux H12 H23

end ClightPlus
