/-
Copyright (c) 2026 Iris-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.Agree
public import CRIS.IrisCompat.Algebra.DFrac
public import CRIS.IrisCompat.Algebra.GMap
public import CRIS.IrisCompat.Algebra.LocalUpdates
public import CRIS.IrisCompat.Algebra.ProofModeClasses
public import CRIS.IrisCompat.Algebra.Updates
public import CRIS.IrisCompat.Algebra.View
public import CRIS.IrisCompat.Algebra.BigOp

meta import Iris.Std.RocqPorting

@[expose] public section

namespace Iris.Discrete

open Iris.Discrete.CMRA DFrac OptionCMRA Iris.Std Iris.Discrete.Algebra
open scoped Iris.Algebra

noncomputable section

/-! # `gmap_view` (setoid-free port)

The view-CMRA wrapper around `GMap K V`.  The authoritative element stores a
`GMap K V`; fragments own one key together with a discardable fraction (a
`DFrac F`).  This is the non-step-indexed counterpart of Iris's `gmap_view`. -/

namespace GMapView

universe uF uK uV
variable {F : Type uF} [UFraction F]
variable {K : Type uK} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
variable {V : Type uV} [CMRA V]

/-- The `(DFrac F × V)`-valued GMap that fragments live in. -/
@[rocq_alias cris.gmap_view_fragUR]
abbrev FragUR (F : Type _) [UFraction F] (K : Type _) [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] (V : Type _) [CMRA V] : Type _ :=
  GMap K (DFrac F × V)

/-- The relation underlying the view CMRA.  An authoritative `m : GMap K V`
matches a fragment `f : GMap K (DFrac × V)` if every entry `(k, (dq, v))` of
`f` has a corresponding entry `m[k] = some v'` of validating fraction-value
pair `(dq', v')` containing `(dq, v)` as a sub-fragment. -/
@[rocq_alias cris.gmap_view_rel_raw]
def rel (m : GMap K V) (f : FragUR F K V) : Prop :=
  PartialMap.all
    (fun k fv => ∃ v dq, PartialMap.get? m k = some v ∧
      ✓ ((dq, v) : DFrac F × V) ∧
      (some fv : Option (DFrac F × V)) ≼ some (dq, v)) f

theorem rel_mono {m₁ m₂ : GMap K V} {f₁ f₂ : FragUR F K V}
    (Hrel : rel m₁ f₁) (Hm : m₁ = m₂) (Hf : f₂ ≼ f₁) :
    rel m₂ f₂ := by
  intros k v Hk
  subst Hm
  have Hinc := (GMap.lookup_included _ _).mp Hf k
  rw [Hk] at Hinc
  -- Hinc : some v ≼ get? f₁ k
  cases hk : PartialMap.get? f₁ k with
  | none =>
    -- Then get? f₂ k = none, but Hk says it's some v
    rw [hk] at Hinc
    -- some v ≼ none → contradiction
    obtain ⟨z, hz⟩ := Hinc
    cases z with
    | none => cases hz
    | some w => cases hz
  | some fv =>
    obtain ⟨v0, dq0, Hm0, Hvalid0, Hincl0⟩ := Hrel k fv hk
    refine ⟨v0, dq0, Hm0, Hvalid0, ?_⟩
    rw [hk] at Hinc
    exact Hinc.trans Hincl0

theorem rel_valid {m : GMap K V} {f : FragUR F K V}
    (Hrel : rel m f) : ✓ f := by
  intros k
  show optValid _
  cases hk : PartialMap.get? f k with
  | none => trivial
  | some fv =>
    obtain ⟨v, dq, _, Hvalid, Hincl⟩ := Hrel k fv hk
    show ✓ fv
    exact GMap.cmra_valid_Some_included Hvalid Hincl

theorem rel_unit : ∃ m : GMap K V, rel m (CMRA.unit : FragUR F K V) := by
  refine ⟨(PartialMap.empty : GMap K V), ?_⟩
  intros k v Hk
  rw [show PartialMap.get? (CMRA.unit : FragUR F K V) k = none from
    LawfulPartialMap.get?_empty k] at Hk
  cases Hk

@[rocq_alias cris.gmap_view_rel]
instance instViewRel : IsViewRel (rel (F := F) (K := K) (V := V)) where
  mono := rel_mono
  rel_valid := rel_valid
  rel_unit := rel_unit

/-- The `gmap_view` CMRA. -/
@[rocq_alias cris.gmap_viewR]
abbrev GMapViewR (F : Type _) [UFraction F] (K : Type _)
    [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] (V : Type _) [CMRA V] : Type _ :=
  View F (rel (F := F) (K := K) (V := V))

/-- The `gmap_view` UCMRA. -/
@[rocq_alias cris.gmap_viewUR]
abbrev GMapViewUR (F : Type _) [UFraction F] (K : Type _)
    [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] (V : Type _) [CMRA V] : Type _ :=
  View F (rel (F := F) (K := K) (V := V))

/-- The authoritative element of a `gmap_view` for fraction `dq` and map `m`. -/
@[rocq_alias cris.gmap_view_auth]
def auth (dq : DFrac F) (m : GMap K V) : GMapViewR F K V :=
  View.Auth (R := rel (F := F) (K := K) (V := V)) dq m

/-- The fragment of a `gmap_view` for one key. -/
@[rocq_alias cris.gmap_view_frag]
def frag (k : K) (dq : DFrac F) (v : V) : GMapViewR F K V :=
  View.Frag (R := rel (F := F) (K := K) (V := V))
    (PartialMap.singleton k (dq, v) : GMap K (DFrac F × V))

/-! ## Basic lemmas about `rel` -/

theorem rel_lookup {m : GMap K V} {k : K} {dq : DFrac F} {v : V} :
    rel m (PartialMap.singleton k (dq, v)) ↔
      ∃ v' dq', PartialMap.get? m k = some v' ∧
                ✓ ((dq', v') : DFrac F × V) ∧
                (some (dq, v) : Option (DFrac F × V)) ≼ some (dq', v') := by
  classical
  constructor
  · intro Hrel
    have h := Hrel k (dq, v) (LawfulPartialMap.get?_singleton_eq rfl)
    exact h
  · rintro ⟨v', dq', Hlookup, Hvalid, Hincl⟩ j fv Hj
    by_cases h : k = j
    · subst h
      rw [LawfulPartialMap.get?_singleton_eq rfl] at Hj
      cases Hj
      exact ⟨v', dq', Hlookup, Hvalid, Hincl⟩
    · rw [LawfulPartialMap.get?_singleton_ne h] at Hj
      cases Hj

theorem rel_exists {f : FragUR F K V} :
    (∃ m, rel m f) ↔ ✓ f := by
  classical
  constructor
  · rintro ⟨m, Hrel⟩
    exact rel_valid Hrel
  · intro Hvalid
    -- Build `m` by extracting `.snd` at every key.  We use `toList` here
    -- rather than `bindAlter`, since the fragment value type `DFrac F × V`
    -- can live in a larger universe than `V`.
    let m : GMap K V :=
      PartialMap.ofList (M := GMap K)
        ((toList f).map (fun kv => (kv.1, kv.2.snd)))
    refine ⟨m, ?_⟩
    intros k fv Hk
    refine ⟨fv.snd, fv.fst, ?_, ?_, ?_⟩
    · show PartialMap.get? m k = some fv.snd
      have hmem : (k, fv) ∈ toList f := toList_get.mpr Hk
      have hmem' : (k, fv.snd) ∈
          ((toList f).map (fun kv : K × (DFrac F × V) => (kv.1, kv.2.snd))) := by
        exact List.mem_map.mpr ⟨(k, fv), hmem, rfl⟩
      have hdup : NoDupKeys
          ((toList f).map (fun kv : K × (DFrac F × V) => (kv.1, kv.2.snd))) := by
        have h : NoDupKeys (toList f) := toList_noDupKeys (m := f)
        unfold NoDupKeys at h ⊢
        rw [List.map_map]
        exact h
      exact LawfulPartialMap.get?_ofList_some (M := GMap K) hmem' hdup
    · have hv : optValid (PartialMap.get? f k) := Hvalid k
      rw [Hk] at hv
      have hvfv : ✓ fv := hv
      exact hvfv
    · cases fv with
      | mk dq v => exact CMRA.inc_refl _

theorem rel_unit_self {m : GMap K V} : rel m (CMRA.unit : FragUR F K V) := by
  intros k v Hk
  rw [show PartialMap.get? (CMRA.unit : FragUR F K V) k = none from
    LawfulPartialMap.get?_empty k] at Hk
  cases Hk

/-! ## Lemmas matching `gmap_view.v` -/

@[rocq_alias cris.gmap_view_auth_dfrac_op]
theorem auth_dfrac_op (dp dq : DFrac F) (m : GMap K V) :
    auth (dp • dq) m = (auth dp m : GMapViewR F K V) • auth dq m := by
  exact View.auth_dfrac_op dp dq m

set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.gmap_view_auth_dfrac_is_op]
instance auth_dfrac_is_op {dq dq1 dq2 : DFrac F} {m : GMap K V}
    [hd : Iris.IsOp d dq dq1 dq2] :
    Iris.IsOp d (auth dq m : GMapViewR F K V) (auth dq1 m) (auth dq2 m) :=
  View.auth_dfrac_is_op (R := rel (F := F) (K := K) (V := V))

@[rocq_alias cris.gmap_view_auth_dfrac_op_inv]
theorem auth_dfrac_op_inv {dp : DFrac F} {m₁ : GMap K V} {dq : DFrac F} {m₂ : GMap K V}
    (h : ✓ ((auth dp m₁ : GMapViewR F K V) • auth dq m₂)) : m₁ = m₂ := by
  -- The op of two auths concatenates the option pair: the resulting auth is
  -- some (dp•dq, toAgree m₁ • toAgree m₂).  Validity of the option/agreement
  -- requires toAgree m₁ • toAgree m₂ valid, hence m₁ = m₂.
  unfold auth at h
  -- Unfold View.Auth and View.op into the View.mk constructor.
  have h' : View.valid (R := rel (F := F) (K := K) (V := V))
      (View.mk (some (dp, Agree.toAgree m₁) • some (dq, Agree.toAgree m₂))
        ((CMRA.unit : FragUR F K V) • CMRA.unit)) := h
  -- some • some = some (•), so the combined auth is some.
  change View.valid (R := rel (F := F) (K := K) (V := V))
      (View.mk (some ((dp, Agree.toAgree m₁) • (dq, Agree.toAgree m₂)))
        ((CMRA.unit : FragUR F K V) • CMRA.unit)) at h'
  -- Unpack the validity for `some _`.
  obtain ⟨_hdq, m, hag, _hrel⟩ := h'
  -- hag : Agree.toAgree m₁ • Agree.toAgree m₂ = Agree.toAgree m  (after computing snd)
  have hagree :
      (Agree.toAgree m₁ • Agree.toAgree m₂ : Agree (GMap K V)) = Agree.toAgree m := hag
  have hvalid : ✓ ((Agree.toAgree m₁ • Agree.toAgree m₂) : Agree (GMap K V)) := by
    rw [hagree]
    exact Iris.Agree.toAgree_valid
  exact Agree.toAgree_op_inv hvalid

@[rocq_alias cris.gmap_view_auth_dfrac_valid]
theorem auth_dfrac_valid (m : GMap K V) (dq : DFrac F) :
    ✓ (auth dq m : GMapViewR F K V) ↔ ✓ dq := by
  unfold auth
  rw [View.auth_dfrac_valid]
  exact ⟨fun h => h.1, fun hdq => ⟨hdq, rel_unit_self⟩⟩

@[rocq_alias cris.gmap_view_auth_valid]
theorem auth_valid (m : GMap K V) :
    ✓ (auth (DFrac.own (1 : F)) m : GMapViewR F K V) := by
  rw [auth_dfrac_valid]
  exact DFrac.valid_own_one

@[rocq_alias cris.gmap_view_frag_valid]
theorem frag_valid (k : K) (dq : DFrac F) (v : V) :
    ✓ (frag k dq v : GMapViewR F K V) ↔ ✓ dq ∧ ✓ v := by
  unfold frag
  rw [View.frag_valid]
  rw [show (∃ a, rel a (PartialMap.singleton k (dq, v) : FragUR F K V)) ↔
        ✓ (PartialMap.singleton k (dq, v) : FragUR F K V) from rel_exists]
  rw [GMap.singleton_valid]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

@[rocq_alias cris.gmap_view_frag_op]
theorem frag_op (k : K) (dq1 dq2 : DFrac F) (v1 v2 : V) :
    (frag k (dq1 • dq2) (v1 • v2) : GMapViewR F K V) =
      (frag k dq1 v1 : GMapViewR F K V) • frag k dq2 v2 := by
  unfold frag
  rw [← View.frag_op]
  congr 1
  -- singleton_op: singleton k (dq1, v1) • singleton k (dq2, v2) = singleton k ((dq1, v1) • (dq2, v2))
  rw [GMap.singleton_op]
  rfl

@[rocq_alias cris.gmap_view_frag_op_valid]
theorem frag_op_valid (k : K) (dq1 dq2 : DFrac F) (v1 v2 : V) :
    ✓ ((frag k dq1 v1 : GMapViewR F K V) • frag k dq2 v2) ↔
      ✓ (dq1 • dq2) ∧ ✓ (v1 • v2) := by
  rw [← frag_op]
  exact frag_valid k (dq1 • dq2) (v1 • v2)

@[rocq_alias cris.gmap_view_both_dfrac_valid_discrete]
theorem both_dfrac_valid_discrete (dp : DFrac F) (m : GMap K V) (k : K) (dq : DFrac F) (v : V) :
    ✓ ((auth dp m : GMapViewR F K V) • frag k dq v) ↔
      ∃ v' dq', ✓ dp ∧ PartialMap.get? m k = some v' ∧
                ✓ ((dq', v') : DFrac F × V) ∧
                (some (dq, v) : Option (DFrac F × V)) ≼ some (dq', v') := by
  unfold auth frag
  rw [View.both_dfrac_valid]
  rw [rel_lookup]
  constructor
  · rintro ⟨hdp, v', dq', Hl, Hv, Hi⟩
    exact ⟨v', dq', hdp, Hl, Hv, Hi⟩
  · rintro ⟨v', dq', hdp, Hl, Hv, Hi⟩
    exact ⟨hdp, v', dq', Hl, Hv, Hi⟩

@[rocq_alias cris.gmap_view_both_dfrac_valid_discrete_total]
theorem both_dfrac_valid_discrete_total [CMRA.IsTotal V]
    (dp : DFrac F) (m : GMap K V) (k : K) (dq : DFrac F) (v : V)
    (h : ✓ ((auth dp m : GMapViewR F K V) • frag k dq v)) :
    ∃ v', ✓ dp ∧ ✓ dq ∧ PartialMap.get? m k = some v' ∧ ✓ v' ∧ v ≼ v' := by
  rw [both_dfrac_valid_discrete] at h
  obtain ⟨v', dq', Hdp, Hlookup, Hvalid, Hincl⟩ := h
  -- some (dq, v) ≼ some (dq', v') gives ✓ (dq, v) since (dq', v') is valid
  have Hfrag_valid : ✓ ((dq, v) : DFrac F × V) :=
    GMap.cmra_valid_Some_included Hvalid Hincl
  -- ✓ (dq', v') gives ✓ dq' and ✓ v'
  have Hv' : ✓ v' := Hvalid.2
  refine ⟨v', Hdp, Hfrag_valid.1, Hlookup, Hv', ?_⟩
  -- some v ≼ some v' from snd-projection of pair-included
  have hopt : (some v : Option V) ≼ some v' :=
    GMap.Some_pair_included_r Hincl
  exact GMap.Some_included_total.mp hopt

/-! ## Frame-preserving updates -/

@[rocq_alias cris.gmap_view_alloc]
theorem alloc (m : GMap K V) (k : K) (dq : DFrac F) (v : V)
    (hfresh : PartialMap.get? m k = none) (hdq : ✓ dq) (hval : ✓ v) :
    (auth (DFrac.own (1 : F)) m : GMapViewR F K V) ~~>₀
      (auth (DFrac.own (1 : F)) (PartialMap.insert m k v) : GMapViewR F K V) •
      frag k dq v := by
  -- Use `update_alloc` which is the right version for going auth → auth • frag.
  unfold auth frag
  apply View.update_alloc
  intros bf Hrel
  intros j fv Hj
  rw [GMap.lookup_op_eq] at Hj
  by_cases hjk : j = k
  · -- j = k
    subst hjk
    -- bf !! k = none
    have hbf : PartialMap.get? bf j = none := by
      cases hbfk : PartialMap.get? bf j with
      | none => rfl
      | some fv' =>
        exfalso
        have h_get_bf := Hrel j fv' hbfk
        obtain ⟨v0, _dq0, hm, _, _⟩ := h_get_bf
        rw [hm] at hfresh
        cases hfresh
    rw [LawfulPartialMap.get?_singleton_eq rfl, hbf, optOp_none_r] at Hj
    -- Hj : some (dq, v) = some fv
    have hfv : fv = (dq, v) := (Option.some.inj Hj).symm
    subst hfv
    refine ⟨v, dq, ?_, ?_, CMRA.inc_refl _⟩
    · rw [LawfulPartialMap.get?_insert_eq rfl]
    · exact ⟨hdq, hval⟩
  · -- j ≠ k
    rw [LawfulPartialMap.get?_singleton_ne (Ne.symm hjk), optOp_none_l] at Hj
    obtain ⟨v0, dq0, Hm, Hvalid0, Hincl0⟩ := Hrel j fv Hj
    refine ⟨v0, dq0, ?_, Hvalid0, Hincl0⟩
    rw [LawfulPartialMap.get?_insert_ne (Ne.symm hjk)]
    exact Hm

/-- Allocate all entries of a finite map at once.  This is the finite-map
induction proof of `gmap_view_alloc_big` in Iris: allocate the head entry and
frame the update for the remaining fragments. -/
@[rocq_alias cris.gmap_view_alloc_big]
theorem alloc_big (m m' : GMap K V) (dq : DFrac F)
    (hdisj : PartialMap.disjoint m' m) (hdq : ✓ dq)
    (hm' : FinMap.map_Forall (fun _ v => ✓ v) m') :
    (auth (DFrac.own (1 : F)) m : GMapViewR F K V) ~~>₀
      (auth (DFrac.own (1 : F)) (PartialMap.union m' m) : GMapViewR F K V) •
      ([^ CMRA.op map] k ↦ v ∈ m', frag k dq v) := by
  classical
  let P : GMap K V → Prop := fun m' =>
    PartialMap.disjoint m' m →
    FinMap.map_Forall (fun _ v => ✓ v) m' →
    (auth (DFrac.own (1 : F)) m : GMapViewR F K V) ~~>₀
      (auth (DFrac.own (1 : F)) (PartialMap.union m' m) : GMapViewR F K V) •
      ([^ CMRA.op map] k ↦ v ∈ m', frag k dq v)
  suffices h : P m' from h hdisj hm'
  apply LawfulFiniteMap.induction_on (P := P)
  · intro _hdisj _hm'
    have hunion : PartialMap.union (∅ : GMap K V) m = m :=
      LawfulPartialMap.union_empty_left
    have hbig :
        ([^ CMRA.op map] k ↦ v ∈ (∅ : GMap K V), frag k dq v) =
          (CMRA.unit : GMapViewR F K V) :=
      Iris.Algebra.BigOpM.bigOpM_empty _
    simpa only [hunion, hbig, CMRA.unit_right_id] using
      (Update.id : (auth (DFrac.own (1 : F)) m : GMapViewR F K V) ~~>₀
        auth (DFrac.own (1 : F)) m)
  · intro k v m' hfresh IH hdisj' hm'ins
    have hdisj_rest : PartialMap.disjoint m' m := by
      rw [PartialMap.disjoint_iff] at hdisj' ⊢
      intro j
      rcases hdisj' j with hnone | hnone
      · left
        by_cases hkj : k = j
        · subst j
          rw [LawfulPartialMap.get?_insert_eq rfl] at hnone
          contradiction
        · rwa [LawfulPartialMap.get?_insert_ne hkj] at hnone
      · exact .inr hnone
    have hmk : PartialMap.get? m k = none := by
      rcases (PartialMap.disjoint_iff
        (PartialMap.insert m' k v) m).mp hdisj' k with hnone | hnone
      · rw [LawfulPartialMap.get?_insert_eq rfl] at hnone
        contradiction
      · exact hnone
    have hvalid_v : ✓ v :=
      (map_Forall_insert hfresh).mp hm'ins |>.1
    have hvalid_rest : FinMap.map_Forall (fun _ v => ✓ v) m' :=
      (map_Forall_insert hfresh).mp hm'ins |>.2
    have hIH := IH hdisj_rest hvalid_rest
    refine Update.trans hIH ?_
    rw [Iris.Algebra.BigOpM.bigOpM_insert_eq _ v hfresh]
    have hunion_insert :
        PartialMap.insert (PartialMap.union m' m) k v =
          PartialMap.union (PartialMap.insert m' k v) m :=
      LawfulPartialMap.union_insert_left
    have halloc := alloc (F := F) (m := PartialMap.union m' m) k dq v
      ((LawfulPartialMap.get?_union_none).2 ⟨hfresh, hmk⟩) hdq hvalid_v
    simpa only [hunion_insert, CMRA.assoc] using
      Update.op halloc
        (Update.id :
          ([^ CMRA.op map] k ↦ v ∈ m', frag k dq v) ~~>₀
            ([^ CMRA.op map] k ↦ v ∈ m', frag k dq v))

@[rocq_alias cris.gmap_view_delete]
theorem delete (m : GMap K V) (k : K) (v : V) :
    (auth (DFrac.own (1 : F)) m : GMapViewR F K V) • frag k (DFrac.own (1 : F)) v ~~>₀
      auth (DFrac.own (1 : F)) (PartialMap.delete m k) := by
  unfold auth frag
  apply View.update_dealloc
  -- Hrel : rel m (singleton k (DFrac.own 1, v) • bf)
  -- Goal: rel (delete k m) bf
  intro bf Hrel j fv Hj
  by_cases hjk : j = k
  · -- j = k: derive contradiction
    subst hjk
    exfalso
    -- bf !! j = some fv, so at index j the combined lookup is some ((DFrac.own 1, v) • fv).
    have hsrc : PartialMap.get?
        ((PartialMap.singleton j (DFrac.own (1 : F), v) : FragUR F K V) • bf) j =
        some ((DFrac.own (1 : F), v) • fv) := by
      rw [GMap.lookup_op_eq, LawfulPartialMap.get?_singleton_eq rfl, Hj]
      rfl
    obtain ⟨v', dq', _Hm, Hvalid, Hincl⟩ := Hrel j _ hsrc
    -- Hvalid : ✓ (dq', v') with Hincl : some ((DFrac.own 1, v) • fv) ≼ some (dq', v').
    -- Validity transports back: ✓ ((DFrac.own 1, v) • fv).
    have hvalid_lhs : ✓ (((DFrac.own (1 : F), v) • fv) : DFrac F × V) :=
      GMap.cmra_valid_Some_included Hvalid Hincl
    -- The first component is DFrac.own 1 • fv.1, which is ¬✓ by exclusivity.
    have hbad : ✓ (DFrac.own (1 : F) • fv.1) := hvalid_lhs.1
    exact CMRA.exclusive_l (x := DFrac.own (1 : F)) fv.1 hbad
  · -- j ≠ k: lookup (delete k m) j = lookup m j
    have hkj : k ≠ j := fun h => hjk h.symm
    have hsrc : PartialMap.get?
        ((PartialMap.singleton k (DFrac.own (1 : F), v) : FragUR F K V) • bf) j =
        some fv := by
      rw [GMap.lookup_op_eq, LawfulPartialMap.get?_singleton_ne hkj, optOp_none_l]
      exact Hj
    obtain ⟨v', dq', Hm, Hvalid, Hincl⟩ := Hrel j fv hsrc
    refine ⟨v', dq', ?_, Hvalid, Hincl⟩
    rw [LawfulPartialMap.get?_delete_ne hkj]
    exact Hm

@[rocq_alias cris.gmap_view_replace]
theorem replace (m : GMap K V) (k : K) (v v' : V) (Hval' : ✓ v') :
    (auth (DFrac.own (1 : F)) m : GMapViewR F K V) • frag k (DFrac.own (1 : F)) v ~~>₀
      (auth (DFrac.own (1 : F)) (PartialMap.insert m k v') : GMapViewR F K V) •
      frag k (DFrac.own (1 : F)) v' := by
  unfold auth frag
  apply View.update
  intro bf Hrel
  intros j fv Hj
  rw [GMap.lookup_op_eq] at Hj
  by_cases hjk : j = k
  · subst hjk
    -- bf !! j = none
    have hbf : PartialMap.get? bf j = none := by
      cases hbfk : PartialMap.get? bf j with
      | none => rfl
      | some fv' =>
        exfalso
        have hsrc : PartialMap.get?
            ((PartialMap.singleton j (DFrac.own (1 : F), v) : FragUR F K V) • bf) j =
            some ((DFrac.own (1 : F), v) • fv') := by
          rw [GMap.lookup_op_eq, LawfulPartialMap.get?_singleton_eq rfl, hbfk]
          rfl
        obtain ⟨v0, dq0, _Hm, Hvalid0, Hincl0⟩ := Hrel j _ hsrc
        have hvalid_lhs : ✓ (((DFrac.own (1 : F), v) • fv') : DFrac F × V) :=
          GMap.cmra_valid_Some_included Hvalid0 Hincl0
        have hbad : ✓ (DFrac.own (1 : F) • fv'.1) := hvalid_lhs.1
        exact CMRA.exclusive_l (x := DFrac.own (1 : F)) fv'.1 hbad
    rw [LawfulPartialMap.get?_singleton_eq rfl, hbf, optOp_none_r] at Hj
    have hfv : fv = (DFrac.own (1 : F), v') := (Option.some.inj Hj).symm
    subst hfv
    refine ⟨v', DFrac.own (1 : F), ?_, ?_, CMRA.inc_refl _⟩
    · rw [LawfulPartialMap.get?_insert_eq rfl]
    · exact ⟨DFrac.valid_own_one, Hval'⟩
  · have hkj : k ≠ j := fun h => hjk h.symm
    rw [LawfulPartialMap.get?_singleton_ne hkj, optOp_none_l] at Hj
    have hsrc : PartialMap.get?
        ((PartialMap.singleton k (DFrac.own (1 : F), v) : FragUR F K V) • bf) j = some fv := by
      rw [GMap.lookup_op_eq, LawfulPartialMap.get?_singleton_ne hkj, optOp_none_l]
      exact Hj
    obtain ⟨v0, dq0, Hm, Hvalid0, Hincl0⟩ := Hrel j fv hsrc
    refine ⟨v0, dq0, ?_, Hvalid0, Hincl0⟩
    rw [LawfulPartialMap.get?_insert_ne hkj]
    exact Hm

@[rocq_alias cris.gmap_view_frag_add]
theorem frag_add (k : K) (q1 q2 : F) (v1 v2 : V) :
    (frag k (DFrac.own (q1 + q2)) (v1 • v2) : GMapViewR F K V) =
      (frag k (DFrac.own q1) v1 : GMapViewR F K V) • frag k (DFrac.own q2) v2 := by
  rw [show (DFrac.own (q1 + q2) : DFrac F) = DFrac.own q1 • DFrac.own q2 from rfl]
  exact frag_op k (DFrac.own q1) (DFrac.own q2) v1 v2

/-- Singletons with `CoreId` values give `CoreId` GMaps. -/
instance singleton_core_id (k : K) (dq : DFrac F) (v : V)
    [CMRA.CoreId dq] [CMRA.CoreId v] :
    CMRA.CoreId (PartialMap.singleton k (dq, v) : GMap K (DFrac F × V)) where
  core_id := by
    show CMRA.pcore (PartialMap.singleton k (dq, v) : GMap K (DFrac F × V)) =
      some (PartialMap.singleton k (dq, v))
    show some (GMap.coreMap (PartialMap.singleton k (dq, v)
        : GMap K (DFrac F × V))) =
      some (PartialMap.singleton k (dq, v))
    apply congrArg some
    apply GMap.ext
    intro k'
    rw [GMap.lookup_coreMap]
    by_cases hk : k = k'
    · subst hk
      rw [LawfulPartialMap.get?_singleton_eq rfl]
      show optCore (some (dq, v)) = some (dq, v)
      -- optCore is `bind pcore`; on `some (dq, v)`, `pcore (dq, v)` evaluates via Prod.pcore.
      -- Use the option `core_id` instance.
      have h2 : CMRA.pcore (some (dq, v) : Option (DFrac F × V)) = some (some (dq, v)) :=
        (inferInstance : CMRA.CoreId (some (dq, v) : Option (DFrac F × V))).core_id
      change some (optCore (some (dq, v))) = some (some (dq, v)) at h2
      exact Option.some.inj h2
    · rw [LawfulPartialMap.get?_singleton_ne hk]
      rfl

@[rocq_alias cris.gmap_view_frag_core_id]
instance frag_core_id (k : K) (dq : DFrac F) (v : V)
    [CMRA.CoreId dq] [CMRA.CoreId v] :
    CMRA.CoreId (frag k dq v : GMapViewR F K V) := by
  unfold frag
  -- View.frag_core_id b says CoreId (◯V b) when CoreId b.
  exact View.frag_core_id (R := rel (F := F) (K := K) (V := V))
    (PartialMap.singleton k (dq, v))

set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.gmap_view_frag_mut_is_op]
instance frag_mut_is_op {dq dq1 dq2 : DFrac F} {k : K} {v v1 v2 : V}
    [hd : Iris.IsOp d dq dq1 dq2] [hv : Iris.IsOp d v v1 v2] :
    Iris.IsOp d (frag k dq v : GMapViewR F K V) (frag k dq1 v1) (frag k dq2 v2) where
  is_op := by
    show frag k dq v = frag k dq1 v1 • frag k dq2 v2
    rw [hd.is_op, hv.is_op]
    exact frag_op k dq1 dq2 v1 v2

/-- Persisting a fragment: discard its discardable fraction.  Mirrors
`gmap_view_frag_persist` from `iris/algebra/lib/gmap_view.v`. -/
@[rocq_alias cris.gmap_view_frag_persist]
theorem frag_persist [CMRA.IsTotal V] (k : K) (dq : DFrac F) (v : V) :
    (frag k dq v : GMapViewR F K V) ~~>₀ frag k DFrac.discard v := by
  unfold frag
  apply View.update_frag
  intro m bf Hrel j fv Hj
  rw [GMap.lookup_op_eq] at Hj
  by_cases hjk : j = k
  · subst hjk
    cases hbfk : PartialMap.get? bf j with
    | none =>
      have hsrc : PartialMap.get?
          ((PartialMap.singleton j (dq, v) : FragUR F K V) • bf) j =
          some (dq, v) := by
        rw [GMap.lookup_op_eq, LawfulPartialMap.get?_singleton_eq rfl, hbfk,
            optOp_none_r]
      obtain ⟨v0, dq0, Hm, Hvalid0, Hincl0⟩ := Hrel j (dq, v) hsrc
      rw [LawfulPartialMap.get?_singleton_eq rfl, hbfk, optOp_none_r] at Hj
      have hfv : fv = ((DFrac.discard, v) : DFrac F × V) :=
        (Option.some.inj Hj).symm
      subst hfv
      have Hsrc_valid : ✓ ((dq, v) : DFrac F × V) :=
        GMap.cmra_valid_Some_included Hvalid0 Hincl0
      have Hdqsrc : ✓ dq := Hsrc_valid.1
      have Hv0 : ✓ v0 := Hvalid0.2
      have Hv_incl : v ≼ v0 :=
        GMap.Some_included_total.mp (GMap.Some_pair_included_r Hincl0)
      refine ⟨v0, DFrac.discard, Hm, ⟨?_, Hv0⟩, ?_⟩
      · exact DFrac.update_discard dq none Hdqsrc
      · apply GMap.Some_included_mono
        rw [Prod.inc_iff]
        refine ⟨?_, Hv_incl⟩
        -- DFrac.discard ≼ DFrac.discard via core_id witness
        exact CMRA.pcore_inc_self Iris.ORA.CoreId.core_id
    | some pair =>
      cases pair with
      | mk df' vf' =>
      have hsrc : PartialMap.get?
          ((PartialMap.singleton j (dq, v) : FragUR F K V) • bf) j =
          some ((dq • df', v • vf') : DFrac F × V) := by
        rw [GMap.lookup_op_eq, LawfulPartialMap.get?_singleton_eq rfl, hbfk]
        rfl
      obtain ⟨v0, dq0, Hm, Hvalid0, Hincl0⟩ := Hrel j _ hsrc
      rw [LawfulPartialMap.get?_singleton_eq rfl, hbfk] at Hj
      have hfv : fv = (((DFrac.discard : DFrac F) • df', v • vf') : DFrac F × V) :=
        (Option.some.inj Hj).symm
      subst hfv
      have Hsrc_valid : ✓ (((dq • df', v • vf') : DFrac F × V)) :=
        GMap.cmra_valid_Some_included Hvalid0 Hincl0
      have Hdqsrc : ✓ (dq • df' : DFrac F) := Hsrc_valid.1
      have Hv0 : ✓ v0 := Hvalid0.2
      have Hv_incl : (v • vf' : V) ≼ v0 :=
        GMap.Some_included_total.mp (GMap.Some_pair_included_r Hincl0)
      refine ⟨v0, (DFrac.discard : DFrac F) • df', Hm, ⟨?_, Hv0⟩, ?_⟩
      · exact DFrac.update_discard dq (some df') Hdqsrc
      · apply GMap.Some_included_mono
        show (((DFrac.discard : DFrac F) • df', v • vf') : DFrac F × V) ≼
             ((DFrac.discard : DFrac F) • df', v0)
        rw [Prod.inc_iff]
        refine ⟨?_, Hv_incl⟩
        -- (DFrac.discard : DFrac F) • df' ≼ (DFrac.discard : DFrac F) • df' via DFrac.discard witness
        refine ⟨DFrac.discard, ?_⟩
        cases df' with
        | own _ => rfl
        | discard => rfl
        | ownDiscard _ => rfl
  · have hkj : k ≠ j := fun h => hjk h.symm
    rw [LawfulPartialMap.get?_singleton_ne hkj, optOp_none_l] at Hj
    have hsrc : PartialMap.get?
        ((PartialMap.singleton k (dq, v) : FragUR F K V) • bf) j = some fv := by
      rw [GMap.lookup_op_eq, LawfulPartialMap.get?_singleton_ne hkj,
          optOp_none_l]
      exact Hj
    exact Hrel j fv hsrc

-- `gmap_view_delete_big` remains absent because the only CRIS use of it is in
-- a Rocq lemma that is itself commented out.  The active `alloc_big` rule is
-- provided above.

/-! ## Discreteness

In the setoid-free port, the underlying `GMap` CMRA does not carry an
OFE/step-indexed structure: every element is automatically "discrete".  We
encode this trivially. -/

-- `gmap_view_cmra_discrete` is automatic in this setoid-free port.

end GMapView

end

end Iris.Discrete
