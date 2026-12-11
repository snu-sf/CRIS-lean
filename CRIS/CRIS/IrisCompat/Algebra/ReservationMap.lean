/-
Copyright (c) 2026 Iris-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.GMap
public import CRIS.IrisCompat.Algebra.LeibnizSet
public import Iris.Std.CoPset
meta import Iris.Std.RocqPorting

@[expose] public section

namespace Iris.Discrete

open Iris.Discrete.CMRA Iris.Std Iris.Std.LawfulSet

@[rocq_alias cris.coPset_disj_included]
theorem coPset_disj_included (X Y : CoPset) :
    DisjointLeibnizSet.valid X ≼ DisjointLeibnizSet.valid Y ↔ X ⊆ Y :=
  DisjointLeibnizSet.included_iff_subset

/-!
# Reservation maps

This is the setoid-free Lean port of `iris/algebra/reservation_map.v`.
Besides finite data at positive keys, a reservation map owns a (possibly
infinite) `CoPset` of keys at which data is known to be absent.
-/

@[ext, rocq_alias cris.reservation_map]
structure reservation_map (A : Type u) where
  reservation_map_data_proj : GMap Pos A
  reservation_map_token_proj : DisjointLeibnizSet CoPset

@[rocq_alias cris.ReservationMap]
abbrev ReservationMap {A : Type u} (data : GMap Pos A)
    (token : DisjointLeibnizSet CoPset) : reservation_map A :=
  ⟨data, token⟩

@[rocq_alias cris.reservation_map_data]
def reservation_map_data [CMRA A] (k : Pos) (a : A) : reservation_map A :=
  ReservationMap (PartialMap.singleton k a) (DisjointLeibnizSet.valid ∅)

@[rocq_alias cris.reservation_map_token]
def reservation_map_token [CMRA A] (E : CoPset) : reservation_map A :=
  ReservationMap PartialMap.empty (DisjointLeibnizSet.valid E)

namespace reservation_map

variable {A : Type u} [CMRA A]

def reservation_map_pcore_instance (x : reservation_map A) : Option (reservation_map A) :=
  some (ReservationMap (GMap.coreMap x.reservation_map_data_proj)
    (DisjointLeibnizSet.valid ∅))

def reservation_map_op_instance (x y : reservation_map A) : reservation_map A :=
  ReservationMap
    (x.reservation_map_data_proj • y.reservation_map_data_proj)
    (x.reservation_map_token_proj • y.reservation_map_token_proj)

def reservation_map_valid_instance (x : reservation_map A) : Prop :=
  match x.reservation_map_token_proj with
  | DisjointLeibnizSet.valid E =>
      ✓ x.reservation_map_data_proj ∧
        ∀ i, PartialMap.get? x.reservation_map_data_proj i = none ∨ i ∉ E
  | DisjointLeibnizSet.error => False

@[rocq_alias cris.reservation_mapR]
instance instCMRA : CMRA (reservation_map A) := Iris.Discrete.ofLaws {
  pcore := reservation_map_pcore_instance
  op := reservation_map_op_instance
  Valid := reservation_map_valid_instance
  assoc {x y z} := by
    apply reservation_map.ext
    · exact CMRA.assoc
    · exact CMRA.assoc
  comm {x y} := by
    apply reservation_map.ext
    · exact CMRA.comm
    · exact CMRA.comm
  pcore_op_left {x cx} h := by
    have hcx : cx = ReservationMap (GMap.coreMap x.reservation_map_data_proj)
        (DisjointLeibnizSet.valid ∅) := (Option.some.inj h).symm
    subst cx
    apply reservation_map.ext
    · exact CMRA.pcore_op_left (x := x.reservation_map_data_proj) rfl
    · exact CMRA.unit_left_id
  pcore_idem {x cx} h := by
    have hcx : cx = ReservationMap (GMap.coreMap x.reservation_map_data_proj)
        (DisjointLeibnizSet.valid ∅) := (Option.some.inj h).symm
    subst cx
    apply congrArg some
    apply reservation_map.ext
    · exact Option.some.inj (CMRA.pcore_idem
        (x := x.reservation_map_data_proj)
        (cx := GMap.coreMap x.reservation_map_data_proj) rfl)
    · rfl
  pcore_op_mono {x cx} h y := by
    have hcx : cx = ReservationMap (GMap.coreMap x.reservation_map_data_proj)
        (DisjointLeibnizSet.valid ∅) := (Option.some.inj h).symm
    subst cx
    obtain ⟨cy, hcy⟩ := CMRA.pcore_op_mono
      (x := x.reservation_map_data_proj)
      (cx := GMap.coreMap x.reservation_map_data_proj) rfl
      y.reservation_map_data_proj
    refine ⟨ReservationMap cy (DisjointLeibnizSet.valid ∅), ?_⟩
    apply congrArg some
    apply reservation_map.ext
    · exact Option.some.inj hcy
    · exact CMRA.unit_left_id.symm
  valid_op_left {x y} h := by
    rcases x with ⟨xd, xt⟩
    rcases y with ⟨yd, yt⟩
    cases xt with
    | error =>
        cases yt <;>
          simpa [reservation_map_op_instance, reservation_map_valid_instance,
            Iris.Op.op] using h
    | valid E =>
        cases yt with
        | error =>
            have : False := by
              simpa [reservation_map_op_instance, reservation_map_valid_instance,
                Iris.Op.op] using h
            exact this.elim
        | valid F =>
            simp only [reservation_map_op_instance, reservation_map_valid_instance] at h ⊢
            by_cases hdisj : E ## F
            · rw [DisjointLeibnizSet.disj_op_union hdisj] at h
              change ✓ (xd • yd) ∧
                ∀ i, PartialMap.get? (xd • yd) i = none ∨ i ∉ E ∪ F at h
              change ✓ xd ∧ ∀ i, PartialMap.get? xd i = none ∨ i ∉ E
              refine ⟨CMRA.valid_op_left h.1, ?_⟩
              intro i
              cases h.2 i with
              | inl hnone =>
                  left
                  rw [GMap.lookup_op_eq] at hnone
                  cases hxd : PartialMap.get? xd i with
                  | none => rfl
                  | some a =>
                      cases hyd : PartialMap.get? yd i <;>
                        simp [hxd, hyd, OptionCMRA.optOp] at hnone
              | inr hnot =>
                  right
                  intro hi
                  exact hnot (CoPset.in_union.mpr (.inl hi))
            · have hop :
                  DisjointLeibnizSet.valid E • DisjointLeibnizSet.valid F =
                    DisjointLeibnizSet.error := by
                change (if E ## _ then _ else _) = _
                simp [hdisj]
              rw [hop] at h
              exact h.elim }

@[rocq_alias cris.reservation_map_valid_eq]
theorem valid_eq (x : reservation_map A) :
    ✓ x ↔
      match x.reservation_map_token_proj with
      | DisjointLeibnizSet.valid E =>
          ✓ x.reservation_map_data_proj ∧
            ∀ i, PartialMap.get? x.reservation_map_data_proj i = none ∨ i ∉ E
      | DisjointLeibnizSet.error => False :=
  Iff.rfl

@[rocq_alias cris.reservation_map_included]
theorem included (x y : reservation_map A) :
    x ≼ y ↔
      x.reservation_map_data_proj ≼ y.reservation_map_data_proj ∧
      x.reservation_map_token_proj ≼ y.reservation_map_token_proj := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨CMRA.inc_op_left _ _, CMRA.inc_op_left _ _⟩
  · rintro ⟨⟨zd, hd⟩, ⟨zt, ht⟩⟩
    refine ⟨ReservationMap zd zt, ?_⟩
    apply reservation_map.ext
    · exact hd
    · exact ht

@[rocq_alias cris.reservation_map_data_proj_valid]
theorem data_proj_valid {x : reservation_map A} :
    ✓ x → ✓ x.reservation_map_data_proj := by
  intro h
  cases hx : x.reservation_map_token_proj with
  | error => simp [valid_eq, hx] at h
  | valid E =>
      rw [valid_eq, hx] at h
      exact h.1

@[rocq_alias cris.reservation_map_token_proj_valid]
theorem token_proj_valid {x : reservation_map A} :
    ✓ x → ✓ x.reservation_map_token_proj := by
  intro h
  cases hx : x.reservation_map_token_proj with
  | error => simp [valid_eq, hx] at h
  | valid E => trivial

@[rocq_alias cris.reservation_mapUR]
instance instUCMRA : UCMRA (reservation_map A) := Iris.UORA.ofUCMRAData {
  unit := ReservationMap PartialMap.empty (DisjointLeibnizSet.valid ∅)
  unit_valid := by
    rw [valid_eq]
    refine ⟨CMRA.unit_valid (α := GMap Pos A), fun _ => Or.inl ?_⟩
    exact LawfulPartialMap.get?_empty _
  unit_left_id {x} := by
    rcases x with ⟨data, token⟩
    apply reservation_map.ext
    · exact CMRA.unit_left_id (α := GMap Pos A)
    · exact CMRA.unit_left_id (α := DisjointLeibnizSet CoPset)
  pcore_unit := by
    change reservation_map_pcore_instance
        (ReservationMap (PartialMap.empty : GMap Pos A) (DisjointLeibnizSet.valid ∅)) =
      some (ReservationMap PartialMap.empty (DisjointLeibnizSet.valid ∅))
    apply congrArg some
    apply reservation_map.ext
    · exact Option.some.inj (CMRA.pcore_unit (α := GMap Pos A))
    · rfl }

@[rocq_alias cris.reservation_map_data_core_id]
instance data_core_id (k : Pos) (a : A) [CMRA.CoreId a] :
    CMRA.CoreId (reservation_map_data k a) where
  core_id := by
    change some
        (ReservationMap
          (GMap.coreMap (PartialMap.singleton k a : GMap Pos A))
          (DisjointLeibnizSet.valid ∅)) =
      some (ReservationMap (PartialMap.singleton k a) (DisjointLeibnizSet.valid ∅))
    apply congrArg some
    apply reservation_map.ext
    · apply GMap.ext
      intro i
      rw [GMap.lookup_coreMap]
      by_cases h : k = i
      · subst i
        rw [LawfulPartialMap.get?_singleton_eq rfl]
        simp [OptionCMRA.optCore, CMRA.core_id]
      · rw [LawfulPartialMap.get?_singleton_ne h]
        rfl
    · rfl

@[rocq_alias cris.reservation_map_data_valid]
theorem data_valid (k : Pos) (a : A) : ✓ reservation_map_data k a ↔ ✓ a := by
  rw [valid_eq]
  constructor
  · intro h
    exact (GMap.singleton_valid k a).mp h.1
  · intro h
    refine ⟨(GMap.singleton_valid k a).mpr h, fun i => Or.inr ?_⟩
    simp [LawfulSet.mem_empty]

@[rocq_alias cris.reservation_map_token_valid]
theorem token_valid (E : CoPset) : ✓ (reservation_map_token E : reservation_map A) := by
  rw [valid_eq]
  change ✓ (PartialMap.empty : GMap Pos A) ∧
    ∀ i, PartialMap.get? (PartialMap.empty : GMap Pos A) i = none ∨ i ∉ E
  refine ⟨CMRA.unit_valid, fun i => Or.inl ?_⟩
  exact LawfulPartialMap.get?_empty _

@[rocq_alias cris.reservation_map_data_op]
theorem data_op (k : Pos) (a b : A) :
    reservation_map_data k (a • b) =
      reservation_map_data k a • reservation_map_data k b := by
  apply reservation_map.ext
  · exact (GMap.singleton_op k a b).symm
  · exact CMRA.unit_left_id.symm

@[rocq_alias cris.reservation_map_data_mono]
theorem data_mono (k : Pos) (a b : A) :
    a ≼ b → reservation_map_data k a ≼ reservation_map_data k b := by
  rintro ⟨c, rfl⟩
  refine ⟨reservation_map_data k c, ?_⟩
  exact data_op k a c

set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.reservation_map_data_is_op]
instance data_is_op (k : Pos) (a b1 b2 : A) [Iris.IsOp d a b1 b2] :
    Iris.IsOp d (reservation_map_data k a)
      (reservation_map_data k b1) (reservation_map_data k b2) where
  is_op := by
    rw [(Iris.IsOp.is_op (d := d) : a = b1 • b2), data_op]

@[rocq_alias cris.reservation_map_token_union]
theorem token_union (E1 E2 : CoPset) (h : E1 ## E2) :
    reservation_map_token (A := A) (E1 ∪ E2) =
      reservation_map_token (A := A) E1 • reservation_map_token (A := A) E2 := by
  apply reservation_map.ext
  · exact CMRA.unit_left_id.symm
  · exact (DisjointLeibnizSet.disj_op_union h).symm

@[rocq_alias cris.reservation_map_token_difference]
theorem token_difference (E1 E2 : CoPset) (h : E1 ⊆ E2) :
    reservation_map_token (A := A) E2 =
      reservation_map_token (A := A) E1 • reservation_map_token (A := A) (E2 \ E1) := by
  rw [← token_union E1 (E2 \ E1) disjoint_diff_right]
  rw [subset_union_diff h]

@[rocq_alias cris.reservation_map_token_valid_op]
theorem token_valid_op (E1 E2 : CoPset) :
    ✓ (reservation_map_token (A := A) E1 • reservation_map_token (A := A) E2) ↔ E1 ## E2 := by
  constructor
  · intro h
    apply DisjointLeibnizSet.valid_op_iff_disj.mp
    exact token_proj_valid h
  · intro h
    rw [← token_union E1 E2 h]
    exact token_valid (A := A) (E1 ∪ E2)

@[rocq_alias cris.reservation_map_alloc]
theorem alloc (E : CoPset) (k : Pos) (a : A) :
    k ∈ E → ✓ a →
      reservation_map_token (A := A) E ~~>₀ reservation_map_data k a := by
  intro hk ha mz h
  cases mz with
  | none => exact (data_valid k a).mpr ha
  | some x =>
      rcases x with ⟨mf, token⟩
      cases token with
      | error =>
          have : False := by
            exact h
          exact this.elim
      | valid Ef =>
          change
            (match DisjointLeibnizSet.valid E • DisjointLeibnizSet.valid Ef with
            | DisjointLeibnizSet.valid E' =>
                ✓ ((PartialMap.empty : GMap Pos A) • mf) ∧
                  ∀ i, PartialMap.get? ((PartialMap.empty : GMap Pos A) • mf) i = none ∨
                    i ∉ E'
            | DisjointLeibnizSet.error => False) at h
          by_cases hdisj : E ## Ef
          · rw [DisjointLeibnizSet.disj_op_union hdisj] at h
            have hunit : (PartialMap.empty : GMap Pos A) • mf = mf :=
              CMRA.unit_left_id
            rw [hunit] at h
            rw [valid_eq]
            change
              (match
                (DisjointLeibnizSet.valid ∅ : DisjointLeibnizSet CoPset) •
                  DisjointLeibnizSet.valid Ef with
              | DisjointLeibnizSet.valid E' =>
                  ✓ ((PartialMap.singleton k a : GMap Pos A) • mf) ∧
                    ∀ i,
                      PartialMap.get? ((PartialMap.singleton k a : GMap Pos A) • mf) i =
                          none ∨ i ∉ E'
              | DisjointLeibnizSet.error => False)
            have htoken :
                (DisjointLeibnizSet.valid ∅ : DisjointLeibnizSet CoPset) •
                    DisjointLeibnizSet.valid Ef =
                  DisjointLeibnizSet.valid Ef := CMRA.unit_left_id
            rw [htoken]
            refine ⟨?_, ?_⟩
            · intro i
              rw [GMap.lookup_op_eq]
              by_cases hki : k = i
              · subst i
                rw [LawfulPartialMap.get?_singleton_eq rfl]
                have hmf : PartialMap.get? mf k = none :=
                  (h.2 k).resolve_right fun hnot =>
                    hnot (CoPset.in_union.mpr (.inl hk))
                rw [hmf]
                exact ha
              · rw [LawfulPartialMap.get?_singleton_ne hki]
                exact h.1 i
            · intro i
              rw [GMap.lookup_op_eq]
              by_cases hki : k = i
              · subst i
                rw [LawfulPartialMap.get?_singleton_eq rfl]
                have hmf : PartialMap.get? mf k = none :=
                  (h.2 k).resolve_right fun hnot =>
                    hnot (CoPset.in_union.mpr (.inl hk))
                rw [hmf]
                right
                intro hkEf
                exact hdisj k ⟨hk, hkEf⟩
              · rw [LawfulPartialMap.get?_singleton_ne hki]
                cases h.2 i with
                | inl hnone => exact .inl hnone
                | inr hnot =>
                    exact .inr fun hiEf => hnot (CoPset.in_union.mpr (.inr hiEf))
          · have hop :
                DisjointLeibnizSet.valid E • DisjointLeibnizSet.valid Ef =
                  DisjointLeibnizSet.error := by
              change (if E ## Ef then _ else _) = _
              simp [hdisj]
            rw [hop] at h
            exact h.elim

@[rocq_alias cris.reservation_map_updateP]
theorem updateP (P : A → Prop) (Q : reservation_map A → Prop) (k : Pos) (a : A) :
    a ~~>:₀ P →
    (∀ a', P a' → Q (reservation_map_data k a')) →
    reservation_map_data k a ~~>:₀ Q := by
  intro hup hQ mz h
  cases mz with
  | none =>
      obtain ⟨a', hP, ha'⟩ := hup none ((data_valid k a).mp h)
      exact ⟨reservation_map_data k a', hQ a' hP, (data_valid k a').mpr ha'⟩
  | some x =>
      rcases x with ⟨mf, token⟩
      cases token with
      | error =>
          have : False := by
            exact h
          exact this.elim
      | valid Ef =>
          change
            (match
              (DisjointLeibnizSet.valid ∅ : DisjointLeibnizSet CoPset) •
                DisjointLeibnizSet.valid Ef with
            | DisjointLeibnizSet.valid E' =>
                ✓ ((PartialMap.singleton k a : GMap Pos A) • mf) ∧
                  ∀ i,
                    PartialMap.get? ((PartialMap.singleton k a : GMap Pos A) • mf) i =
                        none ∨ i ∉ E'
            | DisjointLeibnizSet.error => False) at h
          have htoken :
              (DisjointLeibnizSet.valid ∅ : DisjointLeibnizSet CoPset) •
                  DisjointLeibnizSet.valid Ef =
                DisjointLeibnizSet.valid Ef := CMRA.unit_left_id
          rw [htoken] at h
          have hka : ✓ (a •? PartialMap.get? mf k) := by
            have hkvalid := h.1 k
            rw [GMap.lookup_op_eq, LawfulPartialMap.get?_singleton_eq rfl] at hkvalid
            cases hmf : PartialMap.get? mf k <;>
              simpa [CMRA.op?, OptionCMRA.optOp, OptionCMRA.optValid, hmf, Iris.Option.some_valid] using hkvalid
          obtain ⟨a', hP, ha'⟩ := hup (PartialMap.get? mf k) hka
          refine ⟨reservation_map_data k a', hQ a' hP, ?_⟩
          rw [valid_eq]
          change
            (match
              (DisjointLeibnizSet.valid ∅ : DisjointLeibnizSet CoPset) •
                DisjointLeibnizSet.valid Ef with
            | DisjointLeibnizSet.valid E' =>
                ✓ ((PartialMap.singleton k a' : GMap Pos A) • mf) ∧
                  ∀ i,
                    PartialMap.get? ((PartialMap.singleton k a' : GMap Pos A) • mf) i =
                        none ∨ i ∉ E'
            | DisjointLeibnizSet.error => False)
          rw [htoken]
          refine ⟨?_, ?_⟩
          · intro i
            rw [GMap.lookup_op_eq]
            by_cases hki : k = i
            · subst i
              rw [LawfulPartialMap.get?_singleton_eq rfl]
              cases hmf : PartialMap.get? mf k <;>
                simpa [CMRA.op?, OptionCMRA.optOp, OptionCMRA.optValid, hmf, Iris.Option.some_valid] using ha'
            · rw [LawfulPartialMap.get?_singleton_ne hki]
              have hi := h.1 i
              rw [GMap.lookup_op_eq, LawfulPartialMap.get?_singleton_ne hki] at hi
              exact hi
          · intro i
            by_cases hki : k = i
            · subst i
              right
              cases h.2 k with
              | inr hnot => exact hnot
              | inl hnone =>
                  rw [GMap.lookup_op_eq,
                    LawfulPartialMap.get?_singleton_eq rfl] at hnone
                  cases hmf : PartialMap.get? mf k <;>
                    simp [hmf, OptionCMRA.optOp] at hnone
            · have hi := h.2 i
              rw [GMap.lookup_op_eq, LawfulPartialMap.get?_singleton_ne hki] at hi ⊢
              exact hi

@[rocq_alias cris.reservation_map_update]
theorem update (k : Pos) (a b : A) :
    a ~~>₀ b → reservation_map_data k a ~~>₀ reservation_map_data k b := by
  intro hup
  apply Update.of_updateP
  refine updateP (P := fun a' => b = a')
    (Q := fun x => reservation_map_data k b = x) k a (UpdateP.of_update hup) ?_
  intro a' ha'
  subst a'
  rfl

end reservation_map

end Iris.Discrete
