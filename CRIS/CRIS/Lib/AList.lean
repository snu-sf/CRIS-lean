/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Lib.StdAxioms
public import CRIS.Lib.Coqlib
public import Iris.Std.Positives
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Association lists (CRIS port)

Lean port of `theories/lib/AList.v`, including the small portion of ExtLib's
`RelDec` and `Map` interfaces that appears in that file's public API.
-/

namespace CRIS

/-! ## The `Dec` typeclass and basic instances

In Coq, `Dec A := forall a0 a1 : A, { a0 = a1 } + { a0 <> a1 }`.  In Lean
this is exactly `DecidableEq`. -/

/-- `Dec` is `DecidableEq` in Lean. -/
@[rocq_alias Dec]
abbrev Dec (A : Type _) : Type _ := DecidableEq A

/-- Decision procedure for equality. -/
@[rocq_alias dec]
def dec {A : Type _} [Dec A] (a0 a1 : A) : Decidable (a0 = a1) := inferInstance

@[rocq_alias positive_Dec]
instance positive_Dec : Dec Pos := inferInstance

@[rocq_alias string_Dec]
instance string_Dec : Dec String := inferInstance

@[rocq_alias nat_Dec]
instance nat_Dec : Dec Nat := inferInstance

@[rocq_alias Z_Dec]
instance Z_Dec : Dec Int := inferInstance

/-- Decidable equality for `Option`. -/
@[rocq_alias option_Dec]
instance option_Dec {A : Type _} [Dec A] : Dec (Option A) := inferInstance

/-! ## `update` -/

/-- Pointwise update of a function at a single point. -/
@[rocq_alias update]
def update {K : Type _} [Dec K] {V : Type _} (f : K → V) (k : K) (v : V) : K → V :=
  fun _k => if k = _k then v else f _k

/-! ## ExtLib compatibility interfaces -/

/-- The first-class map interface used by ExtLib's `Structures.Maps`. -/
class Map (K V map : Type _) where
  empty : map
  add : K → V → map → map
  remove : K → map → map
  lookup : K → map → Option V
  union : map → map → map

@[rocq_alias function_Map]
instance function_Map {K : Type _} [Dec K] (V : Type _) : Map K V (K → Option V) where
  empty := fun _ => none
  add := fun k0 v m k1 => if k0 = k1 then some v else m k1
  remove := fun k0 m k1 => if k0 = k1 then none else m k1
  lookup := fun k m => m k
  union := fun m0 m1 k => match m0 k with | some v => some v | none => m1 k

/-- ExtLib's Boolean decision procedure for a relation. -/
class RelDec {T : Type _} (equ : outParam (T → T → Prop)) where
  rel_dec : T → T → Bool

/-- Correctness of an ExtLib-style Boolean relation decision procedure. -/
class RelDec_Correct {T : Type _} {equ : T → T → Prop} (ED : RelDec equ) : Prop where
  rel_dec_correct : ∀ x y, ED.rel_dec x y = true ↔ equ x y

@[rocq_alias Dec_RelDec]
instance Dec_RelDec (K : Type _) [Dec K] : RelDec (@Eq K) where
  rel_dec := fun k0 k1 => decide (k0 = k1)

@[rocq_alias Dec_RelDec_Correct]
opaque Dec_RelDec_Correct (K : Type _) [Dec K] :
    RelDec_Correct (Dec_RelDec K) := by
  constructor
  · intro x y
    change decide (x = y) = true ↔ x = y
    simp

attribute [instance] Dec_RelDec_Correct

@[simp, rocq_alias eq_rel_dec_correct]
theorem eq_rel_dec_correct (T : Type _) [DEC : Dec T] (x0 x1 : T) :
    (Dec_RelDec T).rel_dec x0 x1 = decide (x0 = x1) := by
  rfl

@[simp]
theorem rel_dec_eq_true_iff {T : Type _} {R : T → T → Prop}
    [RD : RelDec R] [RDC : RelDec_Correct RD] (x y : T) :
    RD.rel_dec x y = true ↔ R x y :=
  RDC.rel_dec_correct x y

@[simp]
theorem rel_dec_eq_false_iff {T : Type _} {R : T → T → Prop}
    [RD : RelDec R] [RDC : RelDec_Correct RD] (x y : T) :
    RD.rel_dec x y = false ↔ ¬R x y := by
  constructor
  · intro Hxy HR
    have := (RDC.rel_dec_correct x y).2 HR
    simp [Hxy] at this
  · intro Hxy
    cases h : RD.rel_dec x y with
    | false => rfl
    | true =>
        exfalso
        exact Hxy ((RDC.rel_dec_correct x y).1 h)

/-! ## Association list operations

`alist K V` is just `List (K × V)`. -/

/-- The Coq `alist K V` type. -/
@[rocq_alias alist]
abbrev alist (K V : Type _) : Type _ := List (K × V)

/-- Look up the first value whose key is related to `k`. -/
@[rocq_alias alist_find]
def alist_find {K : Type _} {R : K → K → Prop} [RD_K : RelDec R]
    {V : Type _} (k : K) : List (K × V) → Option V
  | [] => none
  | (k', v) :: ms =>
      if RD_K.rel_dec k k' then some v
      else alist_find (R := R) (RD_K := RD_K) k ms

/-- Remove all entries with key `k`. -/
@[rocq_alias alist_remove]
def alist_remove {K : Type _} {R : K → K → Prop} [RD_K : RelDec R]
    {V : Type _} (k : K) (l : List (K × V)) :
    List (K × V) :=
  l.filter (fun x => !(RD_K.rel_dec k x.1))

/-- Add a new entry, removing any prior entry with the same key. -/
@[rocq_alias alist_add]
def alist_add {K : Type _} {R : K → K → Prop} [RD_K : RelDec R]
    {V : Type _} (k : K) (v : V) (l : List (K × V)) :
    List (K × V) :=
  (k, v) :: alist_remove (R := R) (RD_K := RD_K) k l

/-- Pop the first entry with key `k`, returning `(value, rest)`. -/
@[rocq_alias alist_pop]
def alist_pop {K : Type _} {R : K → K → Prop} [RD_K : RelDec R]
    {V : Type _} (k : K) :
    List (K × V) → Option (V × List (K × V))
  | [] => none
  | (k', v) :: ms =>
    if RD_K.rel_dec k k' then some (v, ms)
    else
      match alist_pop (R := R) (RD_K := RD_K) k ms with
      | some (v', ms') => some (v', (k', v) :: ms')
      | none => none

/-- Pop a list of keys, returning the popped associations and the rest. -/
@[rocq_alias alist_pops]
def alist_pops {K : Type _} {R : K → K → Prop} [RD_K : RelDec R]
    {V : Type _} :
    List K → List (K × V) → List (K × V) × List (K × V)
  | [], m => ([], m)
  | khd :: ktl, m =>
    let (l, m₀) := alist_pops (R := R) (RD_K := RD_K) ktl m
    match alist_pop (R := R) (RD_K := RD_K) khd m₀ with
    | some (v, m₁) => ((khd, v) :: l, m₁)
    | none => (l, m₀)

/-- In-place replacement: replace the first entry with key `k` (if any). -/
@[rocq_alias alist_replace]
def alist_replace {K : Type _} {R : K → K → Prop} [RD_K : RelDec R]
    {V : Type _} (k : K) (v : V) :
    List (K × V) → List (K × V)
  | [] => []
  | (k', v') :: ms =>
    if RD_K.rel_dec k k' then (k, v) :: ms
    else (k', v') :: alist_replace (R := R) (RD_K := RD_K) k v ms

/-- Filter keeping only entries whose key satisfies `f`. -/
@[rocq_alias alist_filter]
def alist_filter {K : Type _} [Dec K] {V : Type _}
    (f : K → Bool) (l : List (K × V)) : List (K × V) :=
  l.filter (fun kv => f kv.1)

/-- In-place update (does nothing if `k` is not in the list). -/
@[rocq_alias _alist_upd]
def _alist_upd {K : Type _} {R : K → K → Prop} [RD_K : RelDec R]
    {V : Type _} (k : K) (v : V) :
    List (K × V) → List (K × V)
  | [] => []
  | x :: l' =>
    if RD_K.rel_dec k x.1 then (k, v) :: l'
    else x :: _alist_upd (R := R) (RD_K := RD_K) k v l'

/-- The user-facing `alist_upd`. -/
@[rocq_alias alist_upd]
def alist_upd {K : Type _} {R : K → K → Prop} [RD_K : RelDec R]
    {V : Type _} (k : K) (v : V)
    (l : List (K × V)) : List (K × V) :=
  _alist_upd (R := R) (RD_K := RD_K) k v l

/-! ## Helper lemmas about `alist_find` -/

/-- Looking up a key with `alist_find` returns an `In` witness. -/
@[rocq_alias alist_find_some]
theorem alist_find_some {K : Type _} [Dec K] {V : Type _} (k : K) (l : List (K × V))
    (v : V) (FIND : alist_find k l = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [alist_find] at FIND
  | cons a l ih =>
    obtain ⟨k', v'⟩ := a
    simp [alist_find] at FIND
    by_cases h : k = k'
    · simp [h] at FIND
      subst FIND
      subst h
      exact List.mem_cons_self
    · simp [h] at FIND
      exact List.mem_cons_of_mem _ (ih FIND)

/-- Converse of `alist_find_some` when the keys are unique. -/
@[rocq_alias alist_find_some_iff]
theorem alist_find_some_iff {K : Type _} [Dec K] {V : Type _} (k : K)
    (l : List (K × V)) (v : V) (ND : (l.map Prod.fst).Nodup) (IN : (k, v) ∈ l) :
    alist_find k l = some v := by
  induction l with
  | nil => cases IN
  | cons a l ih =>
    obtain ⟨k', v'⟩ := a
    rw [List.map_cons, List.nodup_cons] at ND
    obtain ⟨hnotin, hndl⟩ := ND
    rcases List.mem_cons.mp IN with heq | hin
    · injection heq with h1 h2
      subst h1; subst h2
      simp [alist_find]
    · simp [alist_find]
      by_cases h : k = k'
      · subst h
        exfalso
        apply hnotin
        show k ∈ List.map Prod.fst l
        exact List.mem_map_of_mem (f := Prod.fst) hin
      · simp [h]
        exact ih hndl hin

/-- If `alist_find` returns `none`, then `(k, v)` is not in the list. -/
@[rocq_alias alist_find_none]
theorem alist_find_none {K : Type _} [Dec K] {V : Type _} (k : K)
    (l : List (K × V)) (FIND : alist_find k l = none) (v : V) : (k, v) ∉ l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨k', v'⟩ := a
    simp [alist_find] at FIND
    by_cases h : k = k'
    · simp [h] at FIND
    · simp [h] at FIND
      intro hmem
      rcases List.mem_cons.mp hmem with heq | hin
      · injection heq with h1 _
        exact h h1
      · exact ih FIND hin

/-- Finding in `l₀ ++ l₁` succeeds if it succeeds in `l₀`. -/
@[rocq_alias alist_find_app]
theorem alist_find_app {K : Type _} [Dec K] {V : Type _} (k : K)
    (l₀ l₁ : List (K × V)) (v : V) (FIND : alist_find k l₀ = some v) :
    alist_find k (l₀ ++ l₁) = some v := by
  induction l₀ with
  | nil => simp [alist_find] at FIND
  | cons a l₀ ih =>
    obtain ⟨k', v'⟩ := a
    simp [alist_find] at FIND ⊢
    by_cases h : k = k'
    · simp [h] at FIND ⊢
      exact FIND
    · simp [h] at FIND ⊢
      exact ih FIND

/-- `alist_find` commutes with `map` over the second component. -/
@[rocq_alias alist_find_map]
theorem alist_find_map {K : Type _} [Dec K] {V₀ V₁ : Type _} (f : V₀ → V₁)
    (k : K) (l : List (K × V₀)) :
    alist_find k (l.map (fun kv => (kv.1, f kv.2))) = (alist_find k l).map f := by
  induction l with
  | nil => simp [alist_find]
  | cons a l ih =>
    obtain ⟨k', v⟩ := a
    simp [alist_find]
    by_cases h : k = k' <;> simp [h, ih]

@[rocq_alias alist_find_find_some]
theorem alist_find_find_some {K : Type _} [Dec K] {V : Type _}
    (k : K) (l : alist K V) (v : V) :
    alist_find k l = some v ↔
      l.find? (fun (k2, _) => (Dec_RelDec K).rel_dec k k2) = some (k, v) := by
  induction l with
  | nil => simp [alist_find]
  | cons a l IH =>
      obtain ⟨k2, v2⟩ := a
      by_cases EQ : k = k2 <;> simp [alist_find, EQ, IH]

@[rocq_alias alist_find_find_none]
theorem alist_find_find_none {K : Type _} [Dec K] {V : Type _}
    (k : K) (l : alist K V) :
    alist_find k l = none ↔
      l.find? (fun (k2, _) => (Dec_RelDec K).rel_dec k k2) = none := by
  induction l with
  | nil => simp [alist_find]
  | cons a l IH =>
      obtain ⟨k2, v2⟩ := a
      by_cases EQ : k = k2 <;> simp [alist_find, EQ, IH]

/-- Adding `(k, v)` then looking up `k` returns `v`. -/
@[rocq_alias alist_add_find_eq]
theorem alist_add_find_eq {K : Type _} [Dec K] {V : Type _} (k : K)
    (l : List (K × V)) (v : V) :
    alist_find k (alist_add k v l) = some v := by
  simp [alist_add, alist_find]

/-- Removing `k` then looking up `k` gives `none`. -/
@[rocq_alias alist_remove_find_eq]
theorem alist_remove_find_eq {K : Type _} [Dec K] {V : Type _} (k : K)
    (l : List (K × V)) :
    alist_find k (alist_remove k l) = none := by
  induction l with
  | nil => simp [alist_remove, alist_find]
  | cons a l ih =>
    obtain ⟨k', v'⟩ := a
    simp [alist_remove, List.filter] at ih ⊢
    by_cases h : k = k'
    · simp [h] at ih ⊢
      exact ih
    · simp [h] at ih ⊢
      simp [alist_find, h]
      exact ih

/-- Removing `k₁` does not affect lookup of `k₀ ≠ k₁`. -/
@[rocq_alias alist_remove_find_neq]
theorem alist_remove_find_neq {K : Type _} [Dec K] {V : Type _} (k₀ k₁ : K)
    (l : List (K × V)) (NEQ : k₀ ≠ k₁) :
    alist_find k₀ (alist_remove k₁ l) = alist_find k₀ l := by
  induction l with
  | nil => simp [alist_remove, alist_find]
  | cons a l ih =>
    obtain ⟨k', v'⟩ := a
    by_cases h₁ : k₁ = k'
    · subst k'
      have ih' := ih
      simp only [alist_remove, eq_rel_dec_correct] at ih'
      simp [alist_remove, alist_find, NEQ, ih']
    · by_cases h₀ : k₀ = k'
      · simp [alist_remove, alist_find, h₁, h₀]
      · have ih' := ih
        simp only [alist_remove, eq_rel_dec_correct] at ih'
        simp [alist_remove, alist_find, h₁, h₀, ih']

/-- Adding a different key does not affect lookup. -/
@[rocq_alias alist_add_find_neq]
theorem alist_add_find_neq {K : Type _} [Dec K] {V : Type _} (k₀ k₁ : K)
    (l : List (K × V)) (v : V) (NEQ : k₀ ≠ k₁) :
    alist_find k₀ (alist_add k₁ v l) = alist_find k₀ l := by
  show alist_find k₀ ((k₁, v) :: alist_remove k₁ l) = _
  simp [alist_find, NEQ]
  exact alist_remove_find_neq k₀ k₁ l NEQ

/-- Lookup in an append: tries the left list first, then the right. -/
@[rocq_alias alist_find_app_o]
theorem alist_find_app_o {K : Type _} [Dec K] {V : Type _} (k : K)
    (l₀ l₁ : List (K × V)) :
    alist_find k (l₀ ++ l₁) =
      match alist_find k l₀ with
      | some v => some v
      | none => alist_find k l₁ := by
  induction l₀ with
  | nil => simp [alist_find]
  | cons a l₀ ih =>
    obtain ⟨k', v'⟩ := a
    simp [alist_find] at ih ⊢
    by_cases h : k = k' <;> simp [h, ih]

@[rocq_alias alist_find_map_snd]
theorem alist_find_map_snd {K : Type _} {R : K → K → Prop}
    [RD_K : RelDec R] {A B : Type _} (f : A → B) (l : alist K A) (k : K) :
    alist_find (R := R) k (l.map (map_snd f)) =
      (alist_find (R := R) k l).map f := by
  induction l with
  | nil => rfl
  | cons a l IH =>
      obtain ⟨k', v⟩ := a
      cases EQ : RD_K.rel_dec k k' <;> simp [alist_find, map_snd, EQ, IH]

/-! ## NoDup-related lemmas -/

/-- Helper: keys of `alist_remove k l` equals `filter (≠ k) (map fst l)`. -/
private theorem alist_remove_map_fst {K : Type _} [Dec K] {V : Type _}
    (k : K) (l : List (K × V)) :
    (alist_remove k l).map Prod.fst =
      (l.map Prod.fst).filter (fun k' => !(decide (k = k'))) := by
  show (l.filter _).map Prod.fst = (l.map Prod.fst).filter _
  rw [List.filter_map]
  rfl

/-- Adding preserves `NoDup` of the keys. -/
@[rocq_alias alist_add_nodup]
theorem alist_add_nodup {K : Type _} [Dec K] {V : Type _} (l : List (K × V))
    (k : K) (v : V) (ND : (l.map Prod.fst).Nodup) :
    ((alist_add k v l).map Prod.fst).Nodup := by
  show (((k, v) :: alist_remove k l).map Prod.fst).Nodup
  rw [List.map_cons, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · -- k is not in the keys of `alist_remove k l`
    intro hmem
    rw [alist_remove_map_fst, List.mem_filter] at hmem
    simp at hmem
  · -- Nodup of keys of remove
    rw [alist_remove_map_fst]
    exact ND.filter _

/-- `alist_filter` and `alist_remove` commute. -/
@[rocq_alias alist_remove_filter]
theorem alist_remove_filter {K : Type _} [Dec K] {V : Type _} (l : List (K × V))
    (k : K) (f : K → Bool) :
    alist_filter f (alist_remove k l) = alist_remove k (alist_filter f l) := by
  show (l.filter _).filter _ = (l.filter _).filter _
  rw [List.filter_filter, List.filter_filter]
  congr 1
  funext kv
  by_cases h : k = kv.1 <;> by_cases hf : f kv.1 <;>
    simp [h, hf]

/-- If `f k = true`, filtering and adding commute. -/
@[rocq_alias alist_add_filter]
theorem alist_add_filter {K : Type _} [Dec K] {V : Type _} (l : List (K × V))
    (k : K) (v : V) (f : K → Bool) (IN : f k = true) :
    alist_filter f (alist_add k v l) = alist_add k v (alist_filter f l) := by
  simp [alist_add, alist_filter, IN]
  exact alist_remove_filter l k f

/-- If `f k = false`, adding `(k, v)` doesn't affect `alist_filter f`. -/
@[rocq_alias alist_add_other_filter]
theorem alist_add_other_filter {K : Type _} [Dec K] {V : Type _}
    (f : K → Bool) (l : List (K × V)) (k : K) (v : V) (NIN : f k = false) :
    alist_filter f (alist_add k v l) = alist_filter f l := by
  -- alist_filter f (alist_add k v l) = filter f.fst ((k,v) :: filter (≠k) l)
  -- = (filter f.fst on (k,v)) ++ filter f.fst (filter (≠k) l)
  -- Since f k = false, the head is dropped.
  -- Then filter f.fst (filter (≠k) l) = filter f.fst l whenever f k = false:
  -- because for kv with f kv.1 = true, kv.1 must be ≠ k (since f k = false).
  show ((k, v) :: l.filter (fun kv => !(decide (k = kv.1)))).filter
        (fun kv => f kv.1) = l.filter (fun kv => f kv.1)
  rw [List.filter_cons]
  have hhead : f (k, v).1 = false := NIN
  rw [hhead]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [List.filter_filter]
  congr 1
  funext kv
  by_cases h : k = kv.1
  · -- k = kv.1, so f kv.1 = false, so both sides are false
    simp [h] at NIN ⊢
    have : f kv.1 = false := h ▸ NIN
    simp [this]
  · simp [h]

@[rocq_alias alist_find_filter]
theorem alist_find_filter {K : Type _} [Dec K] {V : Type _}
    (l : alist K V) (k : K) (v : V) (f : K → Bool)
    (FIND : alist_find k (alist_filter f l) = some v)
    (ND : (l.map Prod.fst).Nodup) :
    alist_find k l = some v := by
  apply alist_find_some_iff k l v ND
  have IN := alist_find_some k (alist_filter f l) v FIND
  exact (List.mem_filter.mp IN).1

@[rocq_alias alist_permutation_find]
theorem alist_permutation_find {K : Type _} [Dec K] {V : Type _}
    (l0 l1 : alist K V) (ND : (l0.map Prod.fst).Nodup)
    (PERM : l0.Perm l1) (k : K) :
    alist_find k l0 = alist_find k l1 := by
  have PERMkeys : (l0.map Prod.fst).Perm (l1.map Prod.fst) := PERM.map Prod.fst
  have ND1 : (l1.map Prod.fst).Nodup := PERMkeys.nodup_iff.mp ND
  cases FIND0 : alist_find k l0 with
  | none =>
      cases FIND1 : alist_find k l1 with
      | none => rfl
      | some v =>
          exfalso
          have IN1 := alist_find_some k l1 v FIND1
          have IN0 : (k, v) ∈ l0 := PERM.mem_iff.mpr IN1
          exact alist_find_none k l0 FIND0 v IN0
  | some v =>
      have IN0 := alist_find_some k l0 v FIND0
      have IN1 : (k, v) ∈ l1 := PERM.mem_iff.mp IN0
      rw [alist_find_some_iff k l1 v ND1 IN1]

/-! ## Lookup with `fst` projection -/

/-- If lookup succeeds, the key is in the keys of the list. -/
@[rocq_alias alist_find_fst_some]
theorem alist_find_fst_some {K : Type _} [Dec K] {V : Type _} (k : K)
    (l : List (K × V)) {v : V} (h : alist_find k l = some v) :
    k ∈ l.map Prod.fst := by
  have := alist_find_some k l v h
  exact List.mem_map_of_mem (f := Prod.fst) this

/-- If lookup fails, the key is not in the keys of the list. -/
@[rocq_alias alist_find_fst_none]
theorem alist_find_fst_none {K : Type _} [Dec K] {V : Type _} (k : K)
    (l : List (K × V)) (h : alist_find k l = none) :
    k ∉ l.map Prod.fst := by
  intro hmem
  rw [List.mem_map] at hmem
  obtain ⟨⟨k', v⟩, hin, heq⟩ := hmem
  simp at heq
  -- heq : k' = k
  rw [heq] at hin
  exact alist_find_none k l h v hin

/-- If a key is not in the list of keys, lookup returns `none`. -/
@[rocq_alias alist_find_fst_notin]
theorem alist_find_fst_notin {K : Type _} [Dec K] {V : Type _} (k : K)
    (l : List (K × V)) (h : k ∉ l.map Prod.fst) :
    alist_find k l = none := by
  cases hf : alist_find k l with
  | none => rfl
  | some v =>
    exfalso
    apply h
    exact alist_find_fst_some k l hf

/-- If a key is in the list of keys, lookup returns some value. -/
@[rocq_alias alist_find_fst_in]
theorem alist_find_fst_in {K : Type _} [Dec K] {V : Type _} (k : K)
    (l : List (K × V)) (h : k ∈ l.map Prod.fst) :
    ∃ v, alist_find k l = some v := by
  cases hf : alist_find k l with
  | none =>
    exfalso
    exact alist_find_fst_none k l hf h
  | some v => exact ⟨v, rfl⟩

/-! ## NoDup and equal-length lemmas -/

/-- Helper: in_elt_inv. -/
private theorem in_elt_inv {X : Type _} (x : X) (a : X) (l₀ l₁ : List X)
    (h : x ∈ l₀ ++ a :: l₁) : x = a ∨ x ∈ l₀ ++ l₁ := by
  rcases List.mem_append.mp h with hl | hr
  · right; exact List.mem_append.mpr (Or.inl hl)
  · rcases List.mem_cons.mp hr with heq | hin
    · left; exact heq
    · right; exact List.mem_append.mpr (Or.inr hin)

/-- If two equal-length lists agree on membership and one is `NoDup`,
    the other contains everything from the first. -/
@[rocq_alias nodup_eqlen_in_rev]
theorem nodup_eqlen_in_rev {X : Type _} (l₁ l₂ : List X)
    (LEN : l₁.length = l₂.length)
    (NODUP : l₁.Nodup)
    (MEM : ∀ x, x ∈ l₁ → x ∈ l₂) :
    ∀ x, x ∈ l₂ → x ∈ l₁ := by
  induction l₁ generalizing l₂ with
  | nil =>
    intro x hx
    have : l₂.length = 0 := LEN.symm
    rw [List.length_eq_zero_iff] at this
    rw [this] at hx
    exact hx
  | cons a l₁ ih =>
    intro x hx
    have ha : a ∈ l₂ := MEM a List.mem_cons_self
    obtain ⟨s, t, hst⟩ := List.append_of_mem ha
    rw [hst] at hx
    -- a ∈ s ++ a :: t, x ∈ s ++ a :: t
    rcases in_elt_inv x a s t hx with hxa | hxst
    · subst hxa
      exact List.mem_cons_self
    · -- x ∈ s ++ t, need x ∈ a :: l₁
      apply List.mem_cons_of_mem
      have hndl : l₁.Nodup := (List.nodup_cons.mp NODUP).2
      have hnotin : a ∉ l₁ := (List.nodup_cons.mp NODUP).1
      have hmem' : ∀ y, y ∈ l₁ → y ∈ s ++ t := by
        intro y hy
        have : y ∈ l₂ := MEM y (List.mem_cons_of_mem _ hy)
        rw [hst] at this
        rcases in_elt_inv y a s t this with hya | hyst
        · subst hya; exact (hnotin hy).elim
        · exact hyst
      have hlen' : l₁.length = (s ++ t).length := by
        have hl₂ : l₂.length = (s ++ a :: t).length := by rw [hst]
        simp [List.length_append, List.length_cons] at hl₂
        rw [List.length_cons] at LEN
        rw [List.length_append]
        omega
      exact ih (s ++ t) hlen' hndl hmem' x hxst

/-- Equal-length, NoDup, mem-preserving means the target is also NoDup. -/
@[rocq_alias in_eqlen_nodup_rev]
theorem in_eqlen_nodup_rev {X : Type _} (l₁ l₂ : List X)
    (LEN : l₁.length = l₂.length)
    (NODUP : l₁.Nodup)
    (MEM : ∀ x, x ∈ l₁ → x ∈ l₂) :
    l₂.Nodup := by
  induction l₁ generalizing l₂ with
  | nil =>
    have : l₂.length = 0 := LEN.symm
    rw [List.length_eq_zero_iff] at this
    rw [this]; exact List.nodup_nil
  | cons a l₁ ih =>
    have ha : a ∈ l₂ := MEM a List.mem_cons_self
    obtain ⟨s, t, hst⟩ := List.append_of_mem ha
    have hndl : l₁.Nodup := (List.nodup_cons.mp NODUP).2
    have hnotin : a ∉ l₁ := (List.nodup_cons.mp NODUP).1
    have hmem' : ∀ y, y ∈ l₁ → y ∈ s ++ t := by
      intro y hy
      have : y ∈ l₂ := MEM y (List.mem_cons_of_mem _ hy)
      rw [hst] at this
      rcases in_elt_inv y a s t this with hya | hyst
      · subst hya; exact (hnotin hy).elim
      · exact hyst
    have hlen' : l₁.length = (s ++ t).length := by
      have hl₂ : l₂.length = (s ++ a :: t).length := by rw [hst]
      simp [List.length_append, List.length_cons] at hl₂
      rw [List.length_cons] at LEN
      rw [List.length_append]
      omega
    have hnodup_st : (s ++ t).Nodup := ih (s ++ t) hlen' hndl hmem'
    rw [hst]
    have hp : (s ++ a :: t).Perm (a :: (s ++ t)) := List.perm_middle
    rw [hp.nodup_iff]
    apply List.nodup_cons.mpr
    refine ⟨?_, hnodup_st⟩
    intro hmem
    apply hnotin
    have := nodup_eqlen_in_rev l₁ (s ++ t) hlen' hndl hmem' a hmem
    exact this

/-- `alist_add` does not lose any prior keys. -/
@[rocq_alias alist_add_incl]
theorem alist_add_incl {K V : Type _} [Dec K] (k : K) (v : V) (db : List (K × V)) :
    ∀ x, x ∈ db.map Prod.fst → x ∈ (alist_add k v db).map Prod.fst := by
  intro x hx
  show x ∈ ((k, v) :: alist_remove k db).map Prod.fst
  rw [List.map_cons]
  rw [List.mem_map] at hx
  obtain ⟨⟨k', v'⟩, hin, heq⟩ := hx
  simp at heq
  subst heq
  by_cases h : k = k'
  · subst h
    exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    rw [alist_remove_map_fst, List.mem_filter]
    refine ⟨?_, ?_⟩
    · exact List.mem_map_of_mem (f := Prod.fst) hin
    · simp [h]

/-- Lookup in a NoDup list with explicit position succeeds. -/
@[rocq_alias alist_find_with_nodup]
theorem alist_find_with_nodup {K : Type _} [Dec K] {V : Type _}
    (l₁ l₂ : List (K × V)) (k : K) (v : V)
    (NODUP : ((l₁ ++ [(k, v)] ++ l₂).map Prod.fst).Nodup) :
    alist_find k (l₁ ++ [(k, v)] ++ l₂) = some v := by
  induction l₁ with
  | nil =>
    simp [alist_find]
  | cons a l₁ ih =>
    obtain ⟨k', v'⟩ := a
    rw [List.cons_append, List.cons_append, List.map_cons,
        List.nodup_cons] at NODUP
    obtain ⟨hnotin, hndl⟩ := NODUP
    have hne : k' ≠ k := by
      intro hk
      subst hk
      apply hnotin
      show k' ∈ List.map Prod.fst (l₁ ++ [(k', v)] ++ l₂)
      rw [List.map_append, List.map_append]
      apply List.mem_append.mpr
      left
      apply List.mem_append.mpr
      right
      simp
    show alist_find k ((k', v') :: (l₁ ++ [(k, v)] ++ l₂)) = _
    simp [alist_find]
    have hkne : k ≠ k' := fun hk => hne hk.symm
    simp [hkne]
    have h₁ := ih hndl
    simp at h₁ ⊢
    exact h₁

/-- Membership in `alist_upd` either picks the new entry or stays in the original. -/
@[rocq_alias alist_upd_in_or]
theorem alist_upd_in_or {K V : Type _} [Dec K] (k : K) (v : V) (l : List (K × V))
    (kv : K × V) (IN : kv ∈ alist_upd k v l) :
    kv = (k, v) ∨ kv ∈ l := by
  -- Generalize so the induction hypothesis works
  suffices h : ∀ (l : List (K × V)), kv ∈ _alist_upd k v l → kv = (k, v) ∨ kv ∈ l by
    exact h l IN
  intro l hIN
  induction l with
  | nil => simp [_alist_upd] at hIN
  | cons a l ih =>
    obtain ⟨k', v'⟩ := a
    show kv = (k, v) ∨ kv ∈ (k', v') :: l
    have hIN' : kv ∈ _alist_upd k v ((k', v') :: l) := hIN
    by_cases h : k = k'
    · have heq : _alist_upd k v ((k', v') :: l) = (k, v) :: l := by
        simp [_alist_upd, h]
      rw [heq] at hIN'
      rcases List.mem_cons.mp hIN' with hkv | hin
      · left; exact hkv
      · right; exact List.mem_cons_of_mem _ hin
    · have heq : _alist_upd k v ((k', v') :: l) = (k', v') :: _alist_upd k v l := by
        simp [_alist_upd, h]
      rw [heq] at hIN'
      rcases List.mem_cons.mp hIN' with hkv | hin
      · right; rw [hkv]; exact List.mem_cons_self
      · rcases ih hin with heq | hl
        · left; exact heq
        · right; exact List.mem_cons_of_mem _ hl

/-- `alist_upd` preserves the list of keys. -/
@[rocq_alias alist_upd_fst]
theorem alist_upd_fst {K : Type _} [Dec K] {V : Type _} (k : K) (v : V)
    (l : List (K × V)) :
    (alist_upd k v l).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => simp [alist_upd, _alist_upd]
  | cons a l ih =>
    obtain ⟨k', v'⟩ := a
    simp [alist_upd, _alist_upd]
    by_cases h : k = k'
    · simp [h]
    · simp [h]
      simp [alist_upd] at ih
      exact ih

/-- `alist_upd` preserves NoDup of keys. -/
@[rocq_alias alist_upd_nodup]
theorem alist_upd_nodup {K V : Type _} [Dec K] (k : K) (v : V) (l : List (K × V))
    (ND : (l.map Prod.fst).Nodup) :
    ((alist_upd k v l).map Prod.fst).Nodup := by
  rw [alist_upd_fst]
  exact ND

/-- Inverse: NoDup of `alist_upd` keys implies NoDup of original keys. -/
@[rocq_alias alist_upd_nodup_inv]
theorem alist_upd_nodup_inv {K V : Type _} [Dec K] (k : K) (v : V) (l : List (K × V))
    (ND : ((alist_upd k v l).map Prod.fst).Nodup) :
    (l.map Prod.fst).Nodup := by
  rw [alist_upd_fst] at ND
  exact ND

/-- A list is unchanged by `filter` if everything in it satisfies `f`. -/
@[rocq_alias List_filter_none]
theorem List_filter_none {A : Type _} (f : A → Bool) (l : List A)
    (NOTIN : ∀ a, a ∈ l → f a = true) : l.filter f = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : f a = true := NOTIN a List.mem_cons_self
    have hrest : ∀ x, x ∈ l → f x = true :=
      fun x hx => NOTIN x (List.mem_cons_of_mem _ hx)
    rw [List.filter_cons, ha, ite_eq_left rfl]
    congr 1
    exact ih hrest

/-- Updating in a properly-positioned NoDup list. -/
@[rocq_alias alist_upd_with_nodup]
theorem alist_upd_with_nodup {K : Type _} [Dec K] {V : Type _}
    (l₁ l₂ : List (K × V)) (k : K) (v v' : V)
    (NODUP : ((l₁ ++ [(k, v)] ++ l₂).map Prod.fst).Nodup) :
    alist_upd k v' (l₁ ++ [(k, v)] ++ l₂) = l₁ ++ [(k, v')] ++ l₂ := by
  show _alist_upd k v' (l₁ ++ [(k, v)] ++ l₂) = _
  induction l₁ with
  | nil =>
    simp [_alist_upd]
  | cons a l₁ ih =>
    obtain ⟨k', v''⟩ := a
    rw [List.cons_append, List.cons_append, List.map_cons, List.nodup_cons]
        at NODUP
    obtain ⟨hnotin, hndl⟩ := NODUP
    have hne : k' ≠ k := by
      intro hk
      subst hk
      apply hnotin
      show k' ∈ List.map Prod.fst (l₁ ++ [(k', v)] ++ l₂)
      rw [List.map_append, List.map_append]
      apply List.mem_append.mpr
      left
      apply List.mem_append.mpr
      right
      simp
    show _alist_upd k v' ((k', v'') :: (l₁ ++ [(k, v)] ++ l₂)) = _
    have hkne : k ≠ k' := fun hk => hne hk.symm
    simp [_alist_upd, hkne]
    have h₁ := ih hndl
    simp at h₁ ⊢
    exact h₁

/-- If `k` is in `l₁`, updating `l₁ ++ l₂` is the same as updating `l₁` then appending. -/
@[rocq_alias alist_upd_head]
theorem alist_upd_head {K : Type _} [Dec K] {V : Type _}
    (l₁ l₂ : List (K × V)) (k : K) (v : V)
    (NODUP : k ∈ l₁.map Prod.fst) :
    alist_upd k v (l₁ ++ l₂) = alist_upd k v l₁ ++ l₂ := by
  show _alist_upd k v (l₁ ++ l₂) = _alist_upd k v l₁ ++ l₂
  induction l₁ with
  | nil => exact (List.not_mem_nil NODUP).elim
  | cons a l₁ ih =>
    obtain ⟨k', v'⟩ := a
    show _alist_upd k v ((k', v') :: (l₁ ++ l₂)) =
         _alist_upd k v ((k', v') :: l₁) ++ l₂
    by_cases h : k = k'
    · simp [_alist_upd, h]
    · simp [_alist_upd, h]
      apply ih
      rw [List.map_cons, List.mem_cons] at NODUP
      rcases NODUP with hk | hl
      · exfalso; apply h; exact hk
      · exact hl

/-- If `k` is not in `l₁`, the update only changes `l₂`. -/
@[rocq_alias alist_upd_tail]
theorem alist_upd_tail {K : Type _} [Dec K] {V : Type _}
    (l₁ l₂ : List (K × V)) (k : K) (v : V)
    (NODUP : k ∉ l₁.map Prod.fst) :
    alist_upd k v (l₁ ++ l₂) = l₁ ++ alist_upd k v l₂ := by
  show _alist_upd k v (l₁ ++ l₂) = l₁ ++ _alist_upd k v l₂
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    obtain ⟨k', v'⟩ := a
    show _alist_upd k v ((k', v') :: (l₁ ++ l₂)) = _
    have hne : k ≠ k' := by
      intro h
      apply NODUP
      rw [List.map_cons]; exact List.mem_cons.mpr (Or.inl h)
    simp [_alist_upd, hne]
    apply ih
    intro hmem
    apply NODUP
    rw [List.map_cons]
    exact List.mem_cons.mpr (Or.inr hmem)

/-- `alist_upd` preserves the keys (alias for `alist_upd_fst`). -/
@[rocq_alias alist_upd_keys]
theorem alist_upd_keys {K : Type _} [Dec K] {V : Type _} (k : K) (v : V)
    (l : List (K × V)) : (alist_upd k v l).map Prod.fst = l.map Prod.fst :=
  alist_upd_fst k v l

/-- If `k` is not in `l₂`, updating `l₁ ++ l₂` is the same as updating `l₁` then appending. -/
@[rocq_alias alist_upd_not_tail]
theorem alist_upd_not_tail {K : Type _} [Dec K] {V : Type _}
    (l₁ l₂ : List (K × V)) (k : K) (v : V)
    (NODUP : k ∉ l₂.map Prod.fst) :
    alist_upd k v (l₁ ++ l₂) = alist_upd k v l₁ ++ l₂ := by
  show _alist_upd k v (l₁ ++ l₂) = _alist_upd k v l₁ ++ l₂
  induction l₁ with
  | nil =>
    show _alist_upd k v l₂ = l₂
    induction l₂ with
    | nil => simp [_alist_upd]
    | cons a l₂ ih =>
      obtain ⟨k', v'⟩ := a
      show _alist_upd k v ((k', v') :: l₂) = (k', v') :: l₂
      have hne : k ≠ k' := by
        intro h
        apply NODUP
        rw [List.map_cons]; exact List.mem_cons.mpr (Or.inl h)
      simp [_alist_upd, hne]
      apply ih
      intro hmem
      apply NODUP
      rw [List.map_cons]
      exact List.mem_cons.mpr (Or.inr hmem)
  | cons a l₁ ih =>
    obtain ⟨k', v'⟩ := a
    show _alist_upd k v ((k', v') :: (l₁ ++ l₂)) = _
    by_cases h : k = k'
    · simp [_alist_upd, h]
    · simp [_alist_upd, h]
      exact ih

/-- Updating a key not in the list is a no-op. -/
@[rocq_alias alist_upd_not_in]
theorem alist_upd_not_in {K V : Type _} [Dec K] (k : K) (v : V) (l : List (K × V))
    (NOTIN : k ∉ l.map Prod.fst) : alist_upd k v l = l := by
  show _alist_upd k v l = l
  induction l with
  | nil => simp [_alist_upd]
  | cons a l ih =>
    obtain ⟨k', v'⟩ := a
    show _alist_upd k v ((k', v') :: l) = _
    have hne : k ≠ k' := by
      intro h
      apply NOTIN
      rw [List.map_cons]; exact List.mem_cons.mpr (Or.inl h)
    simp [_alist_upd, hne]
    apply ih
    intro hmem
    apply NOTIN
    rw [List.map_cons]; exact List.mem_cons.mpr (Or.inr hmem)

/-- Updating with the existing value is a no-op. -/
@[rocq_alias alist_find_upd]
theorem alist_find_upd {K : Type _} [Dec K] {V : Type _} (k : K)
    (l : List (K × V)) (v : V) (FIND : alist_find k l = some v) :
    alist_upd k v l = l := by
  induction l with
  | nil => simp [alist_find] at FIND
  | cons a l ih =>
    obtain ⟨k', v'⟩ := a
    simp [alist_find] at FIND
    simp [alist_upd, _alist_upd]
    by_cases h : k = k'
    · simp [h] at FIND
      simp [h, FIND]
    · simp [h] at FIND
      simp [h]
      have := ih FIND
      simp [alist_upd] at this
      exact this

/-- Updating after a successful find returns the new value. -/
@[rocq_alias alist_upd_find]
theorem alist_upd_find {K : Type _} [Dec K] {V : Type _} (k : K)
    (l : List (K × V)) (v' v : V) (FIND : alist_find k l = some v') :
    alist_find k (alist_upd k v l) = some v := by
  induction l with
  | nil => simp [alist_find] at FIND
  | cons a l ih =>
    obtain ⟨k', v''⟩ := a
    simp [alist_find] at FIND
    simp [alist_upd, _alist_upd]
    by_cases h : k = k'
    · simp [h] at FIND
      simp [h, alist_find]
    · simp [h] at FIND
      simp [h, alist_find]
      have := ih FIND
      simp [alist_upd] at this
      exact this

/-- Updating twice is the same as updating once with the second value. -/
@[rocq_alias alist_shadow]
theorem alist_shadow {K : Type _} [Dec K] {V : Type _} (k : K)
    (l : List (K × V)) (v₁ v₂ : V) :
    alist_upd k v₂ (alist_upd k v₁ l) = alist_upd k v₂ l := by
  induction l with
  | nil => simp [alist_upd, _alist_upd]
  | cons a l ih =>
    obtain ⟨k', v'⟩ := a
    simp [alist_upd, _alist_upd]
    by_cases h : k = k'
    · simp [h, _alist_upd]
    · simp [h, _alist_upd]
      simp [alist_upd] at ih
      exact ih

/-! ## `alist_replace` lemmas -/

/-- `alist_replace` is a no-op when the key is absent. -/
@[rocq_alias alist_replace_find_None]
theorem alist_replace_find_None {K V : Type _} [Dec K] (k : K) (_v v' : V)
    (l : List (K × V)) (NONE : alist_find k l = none) : alist_replace k v' l = l := by
  induction l with
  | nil => simp [alist_replace]
  | cons a l ih =>
    obtain ⟨k', v''⟩ := a
    simp [alist_find] at NONE
    by_cases h : k = k'
    · simp [h] at NONE
    · simp [h] at NONE
      simp [alist_replace, h]
      exact ih NONE

/-- After replacing, lookup returns the new value. -/
@[rocq_alias alist_replace_find_eq_Some]
theorem alist_replace_find_eq_Some {K V : Type _} [Dec K] (k : K) (v v' : V)
    (l : List (K × V)) (SOME : alist_find k l = some v) :
    alist_find k (alist_replace k v' l) = some v' := by
  induction l with
  | nil => simp [alist_find] at SOME
  | cons a l ih =>
    obtain ⟨k'', v''⟩ := a
    simp [alist_find] at SOME
    simp [alist_replace]
    by_cases h : k = k''
    · simp [h] at SOME
      simp [h, alist_find]
    · simp [h] at SOME
      simp [h, alist_find]
      exact ih SOME

/-- After replacing on a missing key, lookup still returns `none`. -/
@[rocq_alias alist_replace_find_eq_None]
theorem alist_replace_find_eq_None {K V : Type _} [Dec K] (k : K) (v v' : V)
    (l : List (K × V)) (NONE : alist_find k l = none) :
    alist_find k (alist_replace k v' l) = none := by
  rw [alist_replace_find_None k v v' l NONE]
  exact NONE

/-- `alist_replace` does not affect lookup of a different key. -/
@[rocq_alias alist_replace_find_neq_Some]
theorem alist_replace_find_neq_Some {K V : Type _} [Dec K] (k k' : K) (_v v' : V)
    (l : List (K × V)) (ov : Option V)
    (NEQ : k ≠ k') (SOME : alist_find k' l = ov) :
    alist_find k' (alist_replace k v' l) = ov := by
  induction l with
  | nil => simp [alist_replace]; exact SOME
  | cons a l ih =>
    obtain ⟨k₂, v₂⟩ := a
    simp [alist_find] at SOME
    simp [alist_replace]
    by_cases h₁ : k = k₂
    · simp [h₁]
      subst h₁
      have hne : k' ≠ k := fun h => NEQ h.symm
      simp [hne, alist_find] at SOME ⊢
      exact SOME
    · simp [h₁, alist_find]
      by_cases h₂ : k' = k₂
      · simp [h₂] at SOME ⊢
        exact SOME
      · simp [h₂] at SOME ⊢
        exact ih SOME

/-- `alist_remove` is a no-op when the key is absent. -/
@[rocq_alias alist_remove_find_None]
theorem alist_remove_find_None {K V : Type _} [Dec K] (k : K) (l : List (K × V))
    (NONE : alist_find k l = none) : alist_remove k l = l := by
  induction l with
  | nil => simp [alist_remove]
  | cons a l ih =>
    obtain ⟨k', v'⟩ := a
    simp [alist_find] at NONE
    simp [alist_remove, List.filter]
    by_cases h : k = k'
    · simp [h] at NONE
    · simp [h] at NONE
      simp [h]
      simp [alist_remove] at ih
      exact ih NONE

@[rocq_alias alist_find_incl]
theorem alist_find_incl {K : Type _} [Dec K] {V : Type _}
    (k : K) (l l' : alist K V) (v : V)
    (INCL : l.Subset l') (ND : (l'.map Prod.fst).Nodup)
    (FIND : alist_find k l = some v) :
    alist_find k l' = some v := by
  apply alist_find_some_iff k l' v ND
  exact INCL (alist_find_some k l v FIND)

/-! ## Final lemmas -/

/-- `existsb` is monotone with inclusion. -/
@[rocq_alias existsb_incl]
theorem existsb_incl {A : Type _} (f : A → Bool) (l₁ l₂ : List A)
    (INCL : ∀ x, x ∈ l₁ → x ∈ l₂)
    (IN : l₁.any f = true) :
    l₂.any f = true := by
  rw [List.any_eq_true] at IN ⊢
  obtain ⟨x, hx, hf⟩ := IN
  exact ⟨x, INCL x hx, hf⟩

end CRIS
