/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Std.GMap
public import CRIS.IrisCompat.Std.Mapset
public import CRIS.IrisCompat.Std.PartialMap
public import CRIS.IrisCompat.Std.Strings
public import CRIS.Common.Events
public meta import Iris.Std.RocqPorting

/-! # Function name datatype (CRIS port)

Lean port of `theories/common/Fn.v`.  This Coq module imports `Events.v`,
which is now mirrored by the `CRIS.Common.Events` import above.
-/

@[expose] public section

namespace CRIS

/-- Function names: either a regular user-defined function name or the
distinguished entry-point. -/
@[rocq_alias fname]
inductive fname : Type
  | funid (fn : String)
  | entry

notation:10 "fid " fs => fname.funid fs.1

/-- Decidable equality for function names. -/
@[rocq_alias fn_id_eq_dec]
instance fn_id_eq_dec : DecidableEq fname
  | .funid s1, .funid s2 =>
    if h : s1 = s2 then
      isTrue (by subst h; rfl)
    else
      isFalse (fun heq => h (by injection heq))
  | .funid _, .entry => isFalse (fun h => by cases h)
  | .entry, .funid _ => isFalse (fun h => by cases h)
  | .entry, .entry => isTrue rfl

/-- Countability of function names, following the baseline's
`Option String` encoding. -/
@[rocq_alias fn_id_countable]
instance fn_id_countable : Iris.Std.Countable fname :=
  Iris.Std.inj_countable'
    (fun k =>
      match k with
      | fname.funid f => some f
      | fname.entry => none)
    (fun k =>
      match k with
      | some f => fname.funid f
      | none => fname.entry)
    (by intro k; cases k <;> rfl)

/-- Project a function name to its underlying string, when present. -/
@[rocq_alias fname_to_option]
def fname_to_option : fname → Option String
  | .funid fn => some fn
  | .entry => none

/-! ## Order instances for `fname`

We derive `Ord`, `TransOrd`, and `LawfulEqOrd` instances by encoding
`fname` to `Option String` (matching `fname_to_option`).  These are
needed so that `GMap fname _` works downstream.

The Coq baseline only requires `EqDecision` and `Countable` for
stdpp's `gmap`; the Lean-side `GMap` requires the order trio. -/

/-- The injective encoding `fname → Option String` used to derive order
instances. -/
@[rocq_alias fname_encode]
def fname_encode : fname → Option String
  | .funid fn => some fn
  | .entry => none

theorem fname_encode_inj : ∀ {a b : fname}, fname_encode a = fname_encode b → a = b
  | .funid _, .funid _, h => by injection h with h; subst h; rfl
  | .funid _, .entry, h => by simp [fname_encode] at h
  | .entry, .funid _, h => by simp [fname_encode] at h
  | .entry, .entry, _ => rfl

instance instOrdFname : Ord fname where
  compare a b := compare (fname_encode a) (fname_encode b)

instance instTransOrdFname : Std.TransOrd fname where
  eq_swap {a b} := by
    show compare (fname_encode a) (fname_encode b) =
         (compare (fname_encode b) (fname_encode a)).swap
    exact (inferInstance : Std.TransOrd (Option String)).eq_swap
  isLE_trans {a b c} := by
    show (compare (fname_encode a) (fname_encode b)).isLE = true →
         (compare (fname_encode b) (fname_encode c)).isLE = true →
         (compare (fname_encode a) (fname_encode c)).isLE = true
    exact (inferInstance : Std.TransOrd (Option String)).isLE_trans

instance instLawfulEqOrdFname : Std.LawfulEqOrd fname where
  eq_of_compare {a b} h := by
    have := (inferInstance : Std.LawfulEqOrd (Option String)).eq_of_compare
        (a := fname_encode a) (b := fname_encode b) h
    exact fname_encode_inj this
  compare_self {a} := by
    show compare (fname_encode a) (fname_encode a) = .eq
    exact (inferInstance : Std.LawfulEqOrd (Option String)).compare_self

/-- Coq `get_fids`: collect the regular function identifiers from a set of
`fname`s, dropping the distinguished `entry`. -/
@[rocq_alias get_fids]
def get_fids (fns : Iris.Std.GSet fname) : Iris.Std.GSet String :=
  Iris.Std.LawfulSet.ofList
    ((Iris.Std.FiniteSet.toList fns).filterMap fname_to_option)

@[rocq_alias elem_of_get_fids]
theorem elem_of_get_fids {fns : Iris.Std.GSet fname} {fn : String} :
    fn ∈ get_fids fns ↔ fname.funid fn ∈ fns := by
  constructor
  · intro h
    unfold get_fids at h
    change fn ∈
      (Iris.Std.LawfulSet.ofList
        ((Iris.Std.FiniteSet.toList fns).filterMap fname_to_option) :
          Iris.Std.GSet String) at h
    rw [← Iris.Std.LawfulSet.mem_ofList (S := Iris.Std.GSet String)] at h
    rcases List.mem_filterMap.mp h with ⟨fno, hfno, hopt⟩
    cases fno with
    | funid fn' =>
        simp [fname_to_option] at hopt
        subst hopt
        exact Iris.Std.LawfulFiniteSet.mem_toList.mp hfno
    | entry =>
        simp [fname_to_option] at hopt
  · intro h
    unfold get_fids
    rw [← Iris.Std.LawfulSet.mem_ofList (S := Iris.Std.GSet String)]
    exact List.mem_filterMap.mpr
      ⟨fname.funid fn, Iris.Std.LawfulFiniteSet.mem_toList.mpr h, rfl⟩

@[rocq_alias elem_of_get_fids_dom]
theorem elem_of_get_fids_dom {V : Type v} {m : Iris.Std.GMap fname V} {fn : String} :
    fn ∈ get_fids (Iris.Std.FiniteMap.dom_set m : Iris.Std.GSet fname) ↔
      fname.funid fn ∈ Iris.Std.FinMapDom.dom m := by
  rw [elem_of_get_fids, Iris.Std.LawfulFiniteMap.mem_dom_set]
  rfl

private theorem maxlen_le_of_forall {l : List String} {n : Nat}
    (H : ∀ fn, fn ∈ l → fn.length ≤ n) :
    maxlen l ≤ n := by
  induction l with
  | nil =>
      simp [maxlen, list_max]
  | cons hd tl ih =>
      simp only [maxlen, List.map_cons, list_max]
      exact Nat.max_le.mpr ⟨H hd (by simp), ih (fun fn hfn => H fn (by simp [hfn]))⟩

@[rocq_alias maxlen_get_fids_union]
theorem maxlen_get_fids_union (fns1 fns2 : Iris.Std.GSet fname) :
    maxlen (Iris.Std.FiniteSet.toList
      (get_fids (fns1 ∪ fns2) : Iris.Std.GSet String)) =
    max
      (maxlen (Iris.Std.FiniteSet.toList (get_fids fns1 : Iris.Std.GSet String)))
      (maxlen (Iris.Std.FiniteSet.toList (get_fids fns2 : Iris.Std.GSet String))) := by
  apply Nat.le_antisymm
  · apply maxlen_le_of_forall
    intro fn hfn
    have hmemUnion : fn ∈ get_fids (fns1 ∪ fns2) :=
      Iris.Std.LawfulFiniteSet.mem_toList.mp hfn
    rw [elem_of_get_fids, Iris.Std.LawfulSet.mem_union] at hmemUnion
    cases hmemUnion with
    | inl hfn =>
        exact Nat.le_trans
          (elem_of_maxlen fn (Iris.Std.FiniteSet.toList
            (get_fids fns1 : Iris.Std.GSet String))
            (Iris.Std.LawfulFiniteSet.mem_toList.mpr
              ((elem_of_get_fids).mpr hfn)))
          (Nat.le_max_left _ _)
    | inr hfn =>
        exact Nat.le_trans
          (elem_of_maxlen fn (Iris.Std.FiniteSet.toList
            (get_fids fns2 : Iris.Std.GSet String))
            (Iris.Std.LawfulFiniteSet.mem_toList.mpr
              ((elem_of_get_fids).mpr hfn)))
          (Nat.le_max_right _ _)
  · apply Nat.max_le.mpr
    constructor
    · apply maxlen_le_of_forall
      intro fn hfn
      have hset1 : fn ∈ get_fids fns1 :=
        Iris.Std.LawfulFiniteSet.mem_toList.mp hfn
      have hsetUnion : fn ∈ get_fids (fns1 ∪ fns2) := by
        rw [elem_of_get_fids]
        rw [elem_of_get_fids] at hset1
        rw [Iris.Std.LawfulSet.mem_union]
        exact Or.inl hset1
      exact elem_of_maxlen fn
        (Iris.Std.FiniteSet.toList (get_fids (fns1 ∪ fns2) : Iris.Std.GSet String))
        (Iris.Std.LawfulFiniteSet.mem_toList.mpr hsetUnion)
    · apply maxlen_le_of_forall
      intro fn hfn
      have hset2 : fn ∈ get_fids fns2 :=
        Iris.Std.LawfulFiniteSet.mem_toList.mp hfn
      have hsetUnion : fn ∈ get_fids (fns1 ∪ fns2) := by
        rw [elem_of_get_fids]
        rw [elem_of_get_fids] at hset2
        rw [Iris.Std.LawfulSet.mem_union]
        exact Or.inr hset2
      exact elem_of_maxlen fn
        (Iris.Std.FiniteSet.toList (get_fids (fns1 ∪ fns2) : Iris.Std.GSet String))
        (Iris.Std.LawfulFiniteSet.mem_toList.mpr hsetUnion)

end CRIS
