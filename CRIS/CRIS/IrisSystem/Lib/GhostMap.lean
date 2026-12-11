/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.CMRA
public import CRIS.IrisCompat.Algebra.Frac
public import CRIS.IrisCompat.Algebra.QpFrac
public import CRIS.IrisCompat.Algebra.DFrac
public import CRIS.IrisCompat.Algebra.Agree
public import CRIS.IrisCompat.Algebra.GMap
public import CRIS.IrisCompat.Algebra.Lib.GMapView
public import CRIS.IrisCompat.Algebra.Updates
public import Iris.BI.Updates
public import Iris.BI.Lib.Fractional
public import CRIS.IrisCompat.Std.GMap
public import CRIS.IrisCompat.Std.PartialMap
public import CRIS.IrisSystem.IProp
public import CRIS.IrisSystem.Own
public import CRIS.IrisSystem.SProp
public import CRIS.IrisSystem.BaseLogic.Derived
public import CRIS.IrisSystem.BaseLogic.Bi
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Ghost map (CRIS port)

Lean port of `theories/iris_system/lib/ghost_map.v`.  Provides a "ghost map"
with authoritative ownership of the entire heap, and a points-to-like
proposition for individual elements.

The Coq library is built on `iris.algebra.lib.gmap_view`; the Lean port
uses the corresponding `Iris.Algebra.Lib.GMapView` infrastructure.

**Note:** The fractional carrier matches the Coq baseline: `Qp` (positive
rationals), wired through the `UFraction` typeclass.

The active Rocq allocation, deletion, and bulk insertion/lookup operations are
all provided below; only the operations that are themselves commented out in
the baseline remain absent. -/

namespace CRIS

open Iris hiding Qp DFrac Agree
open Iris.Discrete BI Iris.Discrete.CMRA Iris.ProofMode Iris.Std Iris.Algebra
open scoped Iris.Algebra PartialMap

noncomputable section

/-! ## Helpers on `Iris.Std.PartialMap.map` over GMap

We specialize to `GMap` here because the two diamonds
(`LawfulPartialMap` and `ExtensionalPartialMap` over a polymorphic `M`)
make typeclass-resolution ambiguous; pinning `M := GMap K` resolves the
issue cleanly. -/

namespace GMapHelpers

private theorem option_map_inj {V V' : Type _} {f : V → V'}
    (hf : Function.Injective f) :
    ∀ {a b : Option V}, a.map f = b.map f → a = b := by
  intro a b h
  match a, b with
  | none, none => rfl
  | none, some _ => simp at h
  | some _, none => simp at h
  | some _, some _ =>
    simp at h
    exact congrArg some (hf h)

variable {K : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
variable {V V' : Type _}

/-- Get of a mapped GMap. -/
theorem get?_map (f : V → V') (m : GMap K V) (k : K) :
    PartialMap.get? (Iris.Std.PartialMap.map f m) k = (PartialMap.get? m k).map f :=
  LawfulPartialMap.get?_map

/-- `Iris.Std.PartialMap.map` is injective when the value-level function is injective (GMap). -/
theorem map_inj_of_inj {f : V → V'} (hf : Function.Injective f) {m₁ m₂ : GMap K V}
    (h : Iris.Std.PartialMap.map f m₁ = Iris.Std.PartialMap.map f m₂) : m₁ = m₂ := by
  apply Iris.Discrete.GMap.ext
  intro k
  apply option_map_inj hf
  rw [← get?_map f m₁ k, ← get?_map f m₂ k, h]

/-- Mapping `f` over the empty map is empty (GMap). -/
theorem map_empty {f : V → V'} :
    Iris.Std.PartialMap.map f (PartialMap.empty : GMap K V) = (PartialMap.empty : GMap K V') :=
  LawfulPartialMap.map_empty

/-- Mapping `f` over an `insert` commutes with `insert` after `f` (GMap). -/
theorem map_insert {f : V → V'} {m : GMap K V} {k : K} {v : V} :
    Iris.Std.PartialMap.map f (PartialMap.insert m k v) =
      PartialMap.insert (Iris.Std.PartialMap.map f m) k (f v) := by
  apply Iris.Discrete.GMap.ext
  intro k'
  rw [get?_map f]
  by_cases h : k = k'
  · subst h
    rw [LawfulPartialMap.get?_insert_eq (k := k) (k' := k) rfl,
        LawfulPartialMap.get?_insert_eq (k := k) (k' := k) rfl]
    rfl
  · rw [LawfulPartialMap.get?_insert_ne (k := k) (k' := k') h,
        LawfulPartialMap.get?_insert_ne (k := k) (k' := k') h, get?_map f]

/-- Mapping commutes with left-biased map union. -/
theorem map_union {f : V → V'} {m₁ m₂ : GMap K V} :
    Iris.Std.PartialMap.map f (PartialMap.union m₁ m₂) =
      PartialMap.union (Iris.Std.PartialMap.map f m₁) (Iris.Std.PartialMap.map f m₂) :=
  LawfulPartialMap.map_union

/-- Empty is a right identity for left-biased GMap union. -/
theorem union_empty_right (m : GMap K V) :
    PartialMap.union m (PartialMap.empty : GMap K V) = m :=
  LawfulPartialMap.union_empty_right

/-- Mapping preserves disjointness of map domains. -/
theorem map_disjoint {f : V → V'} {m₁ m₂ : GMap K V}
    (h : PartialMap.disjoint m₁ m₂) :
    PartialMap.disjoint (Iris.Std.PartialMap.map f m₁) (Iris.Std.PartialMap.map f m₂) := by
  rw [PartialMap.disjoint_iff] at h ⊢
  intro k
  rcases h k with hnone | hnone
  · left
    rw [get?_map f, hnone]
    rfl
  · right
    rw [get?_map f, hnone]
    rfl

/-- Mapping commutes with deletion. -/
theorem map_delete {f : V → V'} {m : GMap K V} {k : K} :
    Iris.Std.PartialMap.map f (PartialMap.delete m k) =
      PartialMap.delete (Iris.Std.PartialMap.map f m) k := by
  apply Iris.Discrete.GMap.ext
  intro k'
  rw [get?_map f]
  by_cases h : k = k'
  · subst k'
    rw [LawfulPartialMap.get?_delete_eq rfl,
      LawfulPartialMap.get?_delete_eq rfl]
    rfl
  · rw [LawfulPartialMap.get?_delete_ne h,
      LawfulPartialMap.get?_delete_ne h, get?_map f]

/-- If `(map f m) k = some w` then `m k = some v` for some `v` with `f v = w` (GMap). -/
theorem lookup_map_eq_some {f : V → V'} {m : GMap K V} {k : K} {w : V'} :
    PartialMap.get? (Iris.Std.PartialMap.map f m) k = some w →
      ∃ v, PartialMap.get? m k = some v ∧ w = f v := by
  intro h
  rw [get?_map f] at h
  cases h₁ : PartialMap.get? m k with
  | none => rw [h₁] at h; cases h
  | some v =>
    rw [h₁] at h
    refine ⟨v, rfl, ?_⟩
    have : some (f v) = some w := h
    exact (Option.some_inj.mp this).symm

end GMapHelpers

/-! ## The CMRA -/

/-- The CMRA we need: `gmap_view K (Agree V)` over `Qp` fractions. -/
@[rocq_alias cris.ghost_mapG]
class ghost_mapG («Σ» : GRA) (K : Type) [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (V : Type) where
  ghost_map_inG : inG (GMapView.GMapViewR Qp K (Agree V)) «Σ»

attribute [reducible, instance] ghost_mapG.ghost_map_inG

/-- The pre-allocated GRA singleton for `ghost_map`. -/
@[reducible, rocq_alias «ghost_mapΣ»]
def «ghost_mapΣ» (K : Type) [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] (V : Type) : GRA where
  len := 1
  lookup _ := ⟨GMapView.GMapViewR Qp K (Agree V), inferInstance⟩

@[rocq_alias «subG_ghost_mapΣ»]
noncomputable instance «subG_ghost_mapΣ» («Σ» : GRA) (K : Type)
    [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] (V : Type)
    [h : subG («ghost_mapΣ» K V) «Σ»] : ghost_mapG «Σ» K V where
  ghost_map_inG := by
    obtain ⟨j, hd⟩ := h.subG_in 0
    refine { inG_id := j, inG_prf := ?_, inG_heq := ?_ }
    · exact (congrArg DRA.RA hd).symm
    · have hcmra : ∀ {d d' : DRA}, d = d' → HEq d.cmra d'.cmra := by
        intros d d' h; cases h; rfl
      exact (hcmra hd).symm

/-! ## Definitions

These mirror Coq's sealed `ghost_map_auth_def` / `ghost_map_auth` and
`ghost_map_elem_def` / `ghost_map_elem` from `lib/ghost_map.v`.  Each public
accessor transparently unseals an opaque `Seal`, matching Rocq's opacity
boundary; proofs expose the body through the corresponding `_unseal`
equation. -/

/-- Unsealed body of authoritative ghost-map ownership. -/
@[rocq_alias ghost_map_auth_def]
def ghost_map_auth_def {«Σ» : GRA} {K : Type} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K]
    {V : Type} [ghost_mapG «Σ» K V]
    (γ : GName) (q : Qp) (m : GMap K V) : iProp «Σ» :=
  own γ (GMapView.auth (DFrac.own q) (Iris.Std.PartialMap.map (Agree.toAgree (α := V)) m))

@[rocq_alias ghost_map_auth_aux]
noncomputable opaque ghost_map_auth_aux : Iris.Std.Seal (@ghost_map_auth_def) :=
  ⟨@ghost_map_auth_def, rfl⟩

/-- The sealed authoritative ownership assertion. -/
@[rocq_alias cris.ghost_map_auth]
noncomputable def ghost_map_auth :=
  @Iris.Std.«unseal» _ (@ghost_map_auth_def) ghost_map_auth_aux

@[rocq_alias ghost_map_auth_unseal]
def ghost_map_auth_unseal : @ghost_map_auth = @ghost_map_auth_def :=
  Iris.Std.seal_eq ghost_map_auth_aux

/-- Unsealed body of the points-to-like assertion for one key. -/
@[rocq_alias ghost_map_elem_def]
def ghost_map_elem_def {«Σ» : GRA} {K : Type} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K]
    {V : Type} [ghost_mapG «Σ» K V]
    (γ : GName) (k : K) (dq : DFrac Qp) (v : V) : iProp «Σ» :=
  own γ (GMapView.frag (F := Qp) k dq (Agree.toAgree v))

@[rocq_alias ghost_map_elem_aux]
noncomputable opaque ghost_map_elem_aux : Iris.Std.Seal (@ghost_map_elem_def) :=
  ⟨@ghost_map_elem_def, rfl⟩

/-- The sealed element assertion. -/
@[rocq_alias cris.ghost_map_elem]
noncomputable def ghost_map_elem :=
  @Iris.Std.«unseal» _ (@ghost_map_elem_def) ghost_map_elem_aux

@[rocq_alias ghost_map_elem_unseal]
def ghost_map_elem_unseal : @ghost_map_elem = @ghost_map_elem_def :=
  Iris.Std.seal_eq ghost_map_elem_aux

section lemmas

variable {«Σ» : GRA} {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
variable {V : Type} [ghost_mapG «Σ» K V]

/-! ### Lemmas about the map elements -/

/-- `Timeless (ghost_map_elem γ k dq v)` (universal in CRIS). -/
@[rocq_alias cris.ghost_map_elem_timeless]
instance ghost_map_elem_timeless (k : K) (γ : GName) (dq : DFrac Qp) (v : V) :
    Iris.BI.Timeless (ghost_map_elem («Σ» := «Σ») γ k dq v) :=
  CRIS.UPred.upred_timeless _

/-- `Persistent (ghost_map_elem γ k DFrac.discard v)`. -/
@[rocq_alias cris.ghost_map_elem_persistent]
instance ghost_map_elem_persistent (k : K) (γ : GName) (v : V) :
    Iris.BI.Persistent
      (ghost_map_elem («Σ» := «Σ») γ k DFrac.discard v) := by
  rw [ghost_map_elem_unseal]
  unfold ghost_map_elem_def
  exact own_core_persistent γ
    (GMapView.frag (F := Qp) k DFrac.discard (Agree.toAgree v))

/-- `Fractional (fun q => ghost_map_elem γ k (DFrac.own q) v)`. -/
@[rocq_alias cris.ghost_map_elem_fractional]
instance ghost_map_elem_fractional (k : K) (γ : GName) (v : V) :
    Iris.Fractional (PROP := iProp «Σ»)
      (fun q => ghost_map_elem («Σ» := «Σ») γ k (DFrac.own q) v) where
  fractional p q := by
    rw [ghost_map_elem_unseal]
    unfold ghost_map_elem_def
    rw [← own_op, ← GMapView.frag_add, Agree.agree_idemp]
    exact ⟨.rfl, .rfl⟩

/-- `AsFractional` for a fractionally owned ghost-map element. -/
@[rocq_alias cris.ghost_map_elem_as_fractional]
instance ghost_map_elem_as_fractional (k : K) (γ : GName) (q : Qp) (v : V) :
    Iris.AsFractional (PROP := iProp «Σ»)
      (ghost_map_elem («Σ» := «Σ») γ k (DFrac.own q) v) ioΦ
      (fun q => ghost_map_elem γ k (DFrac.own q) v) ioq q where
  as_fractional := BIBase.BiEntails.rfl
  as_fractional_fractional := ghost_map_elem_fractional k γ v

/-- An element's discardable fraction is valid (sep ⊢ pure form). -/
private theorem ghost_map_elem_valid_sep
    (γ : GName) (k : K) (dq : DFrac Qp) (v : V) :
    (ghost_map_elem («Σ» := «Σ») γ k dq v : iProp «Σ») ⊢
      iprop(⌜✓ dq⌝ : iProp «Σ») := by
  rw [ghost_map_elem_unseal]
  unfold ghost_map_elem_def
  refine BIBase.Entails.trans
    (own_valid («Σ» := «Σ») γ (GMapView.frag (F := Qp) k dq (Agree.toAgree v))) ?_
  apply pure_mono
  intro hv
  rw [GMapView.frag_valid] at hv
  exact hv.1

/-- An element's discardable fraction is valid. -/
@[rocq_alias cris.ghost_map_elem_valid]
theorem ghost_map_elem_valid (γ : GName) (k : K) (dq : DFrac Qp) (v : V) :
    ⊢@{iProp «Σ»} iprop(ghost_map_elem γ k dq v -∗ ⌜✓ dq⌝) := by
  iintro H
  iapply (ghost_map_elem_valid_sep γ k dq v)
  iexact H

/-- Combined ownership of two elements: validity plus value agreement (sep ⊢ pure). -/
private theorem ghost_map_elem_valid_2_sep
    (γ : GName) (k : K) (dq₁ dq₂ : DFrac Qp) (v₁ v₂ : V) :
    (iprop(ghost_map_elem γ k dq₁ v₁ ∗ ghost_map_elem γ k dq₂ v₂ : iProp «Σ»)) ⊢
      iprop(⌜✓ (dq₁ • dq₂) ∧ v₁ = v₂⌝ : iProp «Σ») := by
  rw [ghost_map_elem_unseal]
  unfold ghost_map_elem_def
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») γ
      (GMapView.frag (F := Qp) k dq₁ (Agree.toAgree v₁))
      (GMapView.frag (F := Qp) k dq₂ (Agree.toAgree v₂))) ?_
  apply pure_mono
  intro hv
  rw [GMapView.frag_op_valid] at hv
  refine ⟨hv.1, ?_⟩
  exact Agree.toAgree_op_valid_L.mp hv.2

/-- Combined ownership of two elements yields validity plus value agreement. -/
@[rocq_alias cris.ghost_map_elem_valid_2]
theorem ghost_map_elem_valid_2 (γ : GName) (k : K) (dq₁ dq₂ : DFrac Qp) (v₁ v₂ : V) :
    ⊢@{iProp «Σ»} iprop(ghost_map_elem γ k dq₁ v₁ -∗ ghost_map_elem γ k dq₂ v₂ -∗
      ⌜✓ (dq₁ • dq₂) ∧ v₁ = v₂⌝) := by
  iintro H1 H2
  iapply (ghost_map_elem_valid_2_sep γ k dq₁ dq₂ v₁ v₂)
  isplitl [H1]
  · iexact H1
  · iexact H2

/-- Two elements at the same key agree on the value. -/
@[rocq_alias cris.ghost_map_elem_agree]
theorem ghost_map_elem_agree (γ : GName) (k : K) (dq₁ dq₂ : DFrac Qp) (v₁ v₂ : V) :
    ⊢@{iProp «Σ»} iprop(ghost_map_elem γ k dq₁ v₁ -∗ ghost_map_elem γ k dq₂ v₂ -∗
      ⌜v₁ = v₂⌝) := by
  iintro H1 H2
  ihave Hv := (ghost_map_elem_valid_2 γ k dq₁ dq₂ v₁ v₂)
  ihave Hv := Hv $$ H1
  ihave Hv := Hv $$ H2
  icases Hv with %hv
  ipure_intro
  exact hv.2

/-- The `CombineSepGives` instance for elements at the same key. -/
@[rocq_alias cris.ghost_map_elem_combine_gives]
instance ghost_map_elem_combine_gives (γ : GName) (k : K) (dq₁ dq₂ : DFrac Qp) (v₁ v₂ : V) :
    CombineSepGives (ghost_map_elem («Σ» := «Σ») γ k dq₁ v₁)
                    (ghost_map_elem («Σ» := «Σ») γ k dq₂ v₂)
      (iprop(⌜✓ (dq₁ • dq₂) ∧ v₁ = v₂⌝) : iProp «Σ») where
  combine_sep_gives :=
    BIBase.Entails.trans (ghost_map_elem_valid_2_sep γ k dq₁ dq₂ v₁ v₂)
                         persistently_pure.2

/-- Combining two elements at the same key combines their fractions and
records agreement of their values. -/
@[rocq_alias cris.ghost_map_elem_combine]
theorem ghost_map_elem_combine (k : K) (γ : GName)
    (dq1 dq2 : DFrac Qp) (v1 v2 : V) :
    ⊢@{iProp «Σ»} iprop(ghost_map_elem γ k dq1 v1 -∗
      ghost_map_elem γ k dq2 v2 -∗
      ghost_map_elem γ k (dq1 • dq2) v1 ∗ ⌜v1 = v2⌝) := by
  iintro H1 H2
  icombine H1 H2 gives %Hvalid
  obtain ⟨_Hvalid, Hagree⟩ := Hvalid
  subst v2
  isplitl [H1 H2]
  · rw [ghost_map_elem_unseal]
    unfold ghost_map_elem_def
    rw [← own_op, ← GMapView.frag_op, Agree.agree_idemp]
    exact .rfl
  · ipure_intro
    rfl

set_option synthInstance.checkSynthOrder false in
/-- Combining two same-key elements as a single combined-fraction element.
The lower priority mirrors Rocq's instance cost `60`. -/
@[rocq_alias cris.ghost_map_elem_combine_as]
instance (priority := 940) ghost_map_elem_combine_as (k : K) (γ : GName)
    (dq1 dq2 : DFrac Qp) (v1 v2 : V) :
    CombineSepAs (ghost_map_elem («Σ» := «Σ») γ k dq1 v1)
      (ghost_map_elem («Σ» := «Σ») γ k dq2 v2)
      (ghost_map_elem («Σ» := «Σ») γ k (dq1 • dq2) v1) where
  combine_sep_as := by
    iintro H
    icases H with ⟨H1, H2⟩
    ihave H := (ghost_map_elem_combine k γ dq1 dq2 v1 v2)
    ihave H := H $$ H1
    ihave H := H $$ H2
    icases H with ⟨H, _Hagree⟩
    iexact H

/-- If two fractions don't combine validly, the keys must differ. -/
@[rocq_alias cris.ghost_map_elem_frac_ne]
theorem ghost_map_elem_frac_ne (γ : GName) (k₁ k₂ : K) (dq₁ dq₂ : DFrac Qp)
    (v₁ v₂ : V) (h : ¬ ✓ (dq₁ • dq₂)) :
    ⊢@{iProp «Σ»} iprop(ghost_map_elem γ k₁ dq₁ v₁ -∗ ghost_map_elem γ k₂ dq₂ v₂ -∗
      ⌜k₁ ≠ k₂⌝) := by
  iintro H1 H2
  by_cases hk : k₁ = k₂
  · subst hk
    iexfalso
    ihave Hv := (ghost_map_elem_valid_2 γ k₁ dq₁ dq₂ v₁ v₂)
    ihave Hv := Hv $$ H1
    ihave Hv := Hv $$ H2
    icases Hv with %hv
    exact (h hv.1).elim
  · ipure_intro
    exact hk

/-- If one of the elements is fully owned, the other must have a different key. -/
@[rocq_alias cris.ghost_map_elem_ne]
theorem ghost_map_elem_ne (γ : GName) (k₁ k₂ : K) (dq₂ : DFrac Qp)
    (v₁ v₂ : V) :
    ⊢@{iProp «Σ»} iprop(ghost_map_elem γ k₁ (DFrac.own (1 : Qp)) v₁ -∗
      ghost_map_elem γ k₂ dq₂ v₂ -∗ ⌜k₁ ≠ k₂⌝) := by
  apply ghost_map_elem_frac_ne
  exact Discrete.CMRA.exclusive_l (x := Discrete.DFrac.own (1 : Qp)) dq₂

/-- BI-form: discard the fraction of an element. -/
private theorem ghost_map_elem_persist_BI {γ : GName} (k : K) (dq : DFrac Qp) (v : V) :
    (ghost_map_elem («Σ» := «Σ») γ k dq v : iProp «Σ») ⊢
      iprop(|==> ghost_map_elem γ k DFrac.discard v) := by
  rw [ghost_map_elem_unseal]
  unfold ghost_map_elem_def
  exact own_update («Σ» := «Σ») γ
    (GMapView.frag_persist (F := Qp) k dq (Agree.toAgree v))

/-- Make an element read-only. -/
@[rocq_alias cris.ghost_map_elem_persist]
theorem ghost_map_elem_persist (γ : GName) (k : K) (dq : DFrac Qp) (v : V) :
    ⊢@{iProp «Σ»} iprop(ghost_map_elem γ k dq v ==∗
      ghost_map_elem γ k DFrac.discard v) := by
  iintro H
  iapply (ghost_map_elem_persist_BI (γ := γ) k dq v)
  iexact H

/-! ### Lemmas about `ghost_map_auth` -/

/-- Allocate an authoritative ghost map together with fully-owned elements for
all of its entries. -/
@[rocq_alias cris.ghost_map_alloc]
theorem ghost_map_alloc (m : GMap K V) :
    ⊢@{iProp «Σ»} o=> ∃ γ : GName,
      ghost_map_auth γ (1 : Qp) m ∗
      [∗map] k ↦ v ∈ m, ghost_map_elem γ k (DFrac.own (1 : Qp)) v := by
  rw [ghost_map_auth_unseal, ghost_map_elem_unseal]
  unfold ghost_map_auth_def ghost_map_elem_def
  let empty : GMap K (Agree V) := PartialMap.empty
  imod (own_alloc («Σ» := «Σ»)
    (A := GMapView.GMapViewR Qp K (Agree V))
    (a := GMapView.auth (F := Qp) (DFrac.own (1 : Qp)) empty)
    (GMapView.auth_valid empty)) as (γ) Hauth
  let m' : GMap K (Agree V) := Iris.Std.PartialMap.map Agree.toAgree m
  have Hvalid : FinMap.map_Forall (fun _ v => ✓ v) m' := by
    intro k v Hlookup
    change PartialMap.get? (Iris.Std.PartialMap.map Agree.toAgree m) k = some v at Hlookup
    obtain ⟨w, _Hmw, Hvw⟩ := GMapHelpers.lookup_map_eq_some Hlookup
    subst v
    exact Iris.Agree.toAgree_valid
  have Hupd := own_update («Σ» := «Σ») γ
    (GMapView.alloc_big (F := Qp) empty m' (DFrac.own (1 : Qp))
      (LawfulPartialMap.disjoint_empty_right m') Discrete.DFrac.valid_own_one Hvalid)
  have Hunion : PartialMap.union m' empty = m' := GMapHelpers.union_empty_right m'
  rw [Hunion] at Hupd
  have Hbig :
      ([^ Discrete.CMRA.op map] k ↦ v ∈ m',
        GMapView.frag (F := Qp) k (DFrac.own (1 : Qp)) v) =
      ([^ Discrete.CMRA.op map] k ↦ v ∈ m,
        GMapView.frag (F := Qp) k (DFrac.own (1 : Qp)) (Agree.toAgree v)) :=
    BigOpM.bigOpM_map_eq (Agree.toAgree (α := V))
      (fun k v => GMapView.frag (F := Qp) k (DFrac.own (1 : Qp)) v) m
  rw [Hbig] at Hupd
  imod Hupd $$ Hauth with Hall
  ihave Hall := (BIBase.Entails.of_eq (own_op γ
    (GMapView.auth (F := Qp) (DFrac.own (1 : Qp)) m')
    ([^ Discrete.CMRA.op map] k ↦ v ∈ m,
      GMapView.frag (F := Qp) k (DFrac.own (1 : Qp)) (Agree.toAgree v)))) $$ Hall
  icases Hall with ⟨Hauth, Helems⟩
  iapply own_bupd_intro
  iexists γ
  isplitl [Hauth]
  · iexact Hauth
  · iapply (big_opM_own_1 γ
      (fun k v => GMapView.frag (F := Qp) k (DFrac.own (1 : Qp))
        (Agree.toAgree v)) m)
    iexact Helems

/-- Allocate an empty ghost map. -/
@[rocq_alias cris.ghost_map_alloc_empty]
theorem ghost_map_alloc_empty :
    ⊢@{iProp «Σ»} o=> ∃ γ : GName,
      ghost_map_auth («Σ» := «Σ») γ (1 : Qp) (PartialMap.empty : GMap K V) := by
  rw [ghost_map_auth_unseal]
  unfold ghost_map_auth_def
  iapply own_alloc
  rw [GMapHelpers.map_empty]
  exact GMapView.auth_valid (PartialMap.empty : GMap K (Agree V))

/-- `Fractional (fun q => ghost_map_auth γ q m)`. -/
@[rocq_alias cris.ghost_map_auth_fractional]
instance ghost_map_auth_fractional (γ : GName) (m : GMap K V) :
    Iris.Fractional (PROP := iProp «Σ»)
      (fun q => ghost_map_auth («Σ» := «Σ») γ q m) where
  fractional p q := by
    rw [ghost_map_auth_unseal]
    unfold ghost_map_auth_def
    rw [← own_op, ← GMapView.auth_dfrac_op]
    exact ⟨.rfl, .rfl⟩

/-- `AsFractional` for fractional authoritative ghost-map ownership. -/
@[rocq_alias cris.ghost_map_auth_as_fractional]
instance ghost_map_auth_as_fractional (γ : GName) (q : Qp) (m : GMap K V) :
    Iris.AsFractional (PROP := iProp «Σ»)
      (ghost_map_auth («Σ» := «Σ») γ q m) ioΦ
      (fun q => ghost_map_auth γ q m) ioq q where
  as_fractional := BIBase.BiEntails.rfl
  as_fractional_fractional := ghost_map_auth_fractional γ m

/-- The authoritative ownership's fraction is at most 1 (sep ⊢ pure form). -/
private theorem ghost_map_auth_valid_sep (γ : GName) (q : Qp) (m : GMap K V) :
    (ghost_map_auth («Σ» := «Σ») γ q m : iProp «Σ») ⊢
      iprop(⌜DFrac.valid (DFrac.own q : DFrac Qp)⌝ : iProp «Σ») := by
  rw [ghost_map_auth_unseal]
  unfold ghost_map_auth_def
  refine BIBase.Entails.trans
    (own_valid («Σ» := «Σ») γ
      (GMapView.auth (F := Qp) (DFrac.own q) (Iris.Std.PartialMap.map Agree.toAgree m))) ?_
  apply pure_mono
  intro hv
  rw [GMapView.auth_dfrac_valid] at hv
  exact hv

/-- The authoritative ownership's fraction is at most 1. -/
@[rocq_alias cris.ghost_map_auth_valid]
theorem ghost_map_auth_valid (γ : GName) (q : Qp) (m : GMap K V) :
    ⊢@{iProp «Σ»} iprop(ghost_map_auth γ q m -∗
      ⌜DFrac.valid (DFrac.own q : DFrac Qp)⌝) := by
  iintro H
  iapply (ghost_map_auth_valid_sep γ q m)
  iexact H

/-- Two authoritative ownerships agree on the map (sep ⊢ pure form). -/
private theorem ghost_map_auth_valid_2_sep (γ : GName) (q₁ q₂ : Qp) (m₁ m₂ : GMap K V) :
    (iprop(ghost_map_auth («Σ» := «Σ») γ q₁ m₁ ∗ ghost_map_auth γ q₂ m₂ : iProp «Σ»)) ⊢
      iprop(⌜DFrac.valid ((DFrac.own q₁ : DFrac Qp) • DFrac.own q₂) ∧ m₁ = m₂⌝
            : iProp «Σ») := by
  rw [ghost_map_auth_unseal]
  unfold ghost_map_auth_def
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») γ
      (GMapView.auth (F := Qp) (DFrac.own q₁) (Iris.Std.PartialMap.map Agree.toAgree m₁))
      (GMapView.auth (F := Qp) (DFrac.own q₂) (Iris.Std.PartialMap.map Agree.toAgree m₂))) ?_
  apply pure_mono
  intro hv
  have hmeq : Iris.Std.PartialMap.map (Agree.toAgree (α := V)) m₁ =
              Iris.Std.PartialMap.map (Agree.toAgree (α := V)) m₂ :=
    GMapView.auth_dfrac_op_inv hv
  have hv' : ✓ (GMapView.auth (F := Qp) (DFrac.own q₁ • DFrac.own q₂)
                              (Iris.Std.PartialMap.map Agree.toAgree m₁) :
                GMapView.GMapViewR Qp K (Agree V)) := by
    rw [GMapView.auth_dfrac_op]
    have heq : (GMapView.auth (F := Qp) (DFrac.own q₂)
              (Iris.Std.PartialMap.map Agree.toAgree m₂) : GMapView.GMapViewR Qp K (Agree V)) =
           GMapView.auth (DFrac.own q₂) (Iris.Std.PartialMap.map Agree.toAgree m₁) := by
      rw [hmeq]
    rw [← heq]
    exact hv
  rw [GMapView.auth_dfrac_valid] at hv'
  refine ⟨hv', ?_⟩
  exact GMapHelpers.map_inj_of_inj
    (fun _ _ h => Agree.toAgree_inj h) hmeq

/-- Two authoritative ownerships agree on the map plus combined-fraction validity. -/
@[rocq_alias cris.ghost_map_auth_valid_2]
theorem ghost_map_auth_valid_2 (γ : GName) (q₁ q₂ : Qp) (m₁ m₂ : GMap K V) :
    ⊢@{iProp «Σ»} iprop(ghost_map_auth γ q₁ m₁ -∗ ghost_map_auth γ q₂ m₂ -∗
      ⌜DFrac.valid ((DFrac.own q₁ : DFrac Qp) • DFrac.own q₂) ∧ m₁ = m₂⌝) := by
  iintro H1 H2
  iapply (ghost_map_auth_valid_2_sep γ q₁ q₂ m₁ m₂)
  isplitl [H1]
  · iexact H1
  · iexact H2

/-- Two authoritative ownerships agree on the map. -/
@[rocq_alias cris.ghost_map_auth_agree]
theorem ghost_map_auth_agree (γ : GName) (q₁ q₂ : Qp) (m₁ m₂ : GMap K V) :
    ⊢@{iProp «Σ»} iprop(ghost_map_auth γ q₁ m₁ -∗ ghost_map_auth γ q₂ m₂ -∗
      ⌜m₁ = m₂⌝) := by
  iintro H1 H2
  ihave Hv := (ghost_map_auth_valid_2 γ q₁ q₂ m₁ m₂)
  ihave Hv := Hv $$ H1
  ihave Hv := Hv $$ H2
  icases Hv with %hv
  ipure_intro
  exact hv.2

/-! ### Interaction of `ghost_map_auth` with elements -/

/-- Lookup: an auth and an element together imply the lookup (sep ⊢ pure form). -/
private theorem ghost_map_lookup_sep (γ : GName) (q : Qp) (m : GMap K V)
    (k : K) (dq : DFrac Qp) (v : V) :
    (iprop(ghost_map_auth («Σ» := «Σ») γ q m ∗
           ghost_map_elem γ k dq v : iProp «Σ»)) ⊢
      iprop(⌜PartialMap.get? m k = some v⌝ : iProp «Σ») := by
  rw [ghost_map_auth_unseal, ghost_map_elem_unseal]
  unfold ghost_map_auth_def ghost_map_elem_def
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») γ
      (GMapView.auth (F := Qp) (DFrac.own q) (Iris.Std.PartialMap.map Agree.toAgree m))
      (GMapView.frag (F := Qp) k dq (Agree.toAgree v))) ?_
  apply pure_mono
  intro hv
  obtain ⟨v', _hdp, _hdq, hlookup, _hv', hincl⟩ :=
    GMapView.both_dfrac_valid_discrete_total
      (DFrac.own q) (Iris.Std.PartialMap.map (Agree.toAgree (α := V)) m) k dq (Agree.toAgree v) hv
  obtain ⟨w, hmw, hweq⟩ := GMapHelpers.lookup_map_eq_some hlookup
  subst hweq
  have hwv : v = w := Agree.toAgree_included_L hincl
  rw [hwv]
  exact hmw

/-- Lookup: an auth and an element together imply the lookup. -/
@[rocq_alias cris.ghost_map_lookup]
theorem ghost_map_lookup (γ : GName) (q : Qp) (m : GMap K V)
    (k : K) (dq : DFrac Qp) (v : V) :
    ⊢@{iProp «Σ»} iprop(ghost_map_auth γ q m -∗ ghost_map_elem γ k dq v -∗
      ⌜PartialMap.get? m k = some v⌝) := by
  iintro H1 H2
  iapply (ghost_map_lookup_sep γ q m k dq v)
  isplitl [H1]
  · iexact H1
  · iexact H2

/-- The `CombineSepGives` instance for `ghost_map_lookup` (auth then elem). -/
@[rocq_alias cris.ghost_map_lookup_combine_gives_1]
instance ghost_map_lookup_combine_gives_1 (γ : GName) (q : Qp) (m : GMap K V)
    (k : K) (dq : DFrac Qp) (v : V) :
    CombineSepGives (ghost_map_auth («Σ» := «Σ») γ q m)
                    (ghost_map_elem («Σ» := «Σ») γ k dq v)
      (iprop(⌜PartialMap.get? m k = some v⌝) : iProp «Σ») where
  combine_sep_gives :=
    BIBase.Entails.trans (ghost_map_lookup_sep γ q m k dq v)
                         persistently_pure.2

/-- The `CombineSepGives` instance for `ghost_map_lookup` (elem then auth). -/
@[rocq_alias cris.ghost_map_lookup_combine_gives_2]
instance ghost_map_lookup_combine_gives_2 (γ : GName) (q : Qp) (m : GMap K V)
    (k : K) (dq : DFrac Qp) (v : V) :
    CombineSepGives (ghost_map_elem («Σ» := «Σ») γ k dq v)
                    (ghost_map_auth («Σ» := «Σ») γ q m)
      (iprop(⌜PartialMap.get? m k = some v⌝) : iProp «Σ») where
  combine_sep_gives := by
    show iprop(ghost_map_elem γ k dq v ∗ ghost_map_auth γ q m
                : iProp «Σ») ⊢ iprop(<pers> ⌜PartialMap.get? m k = some v⌝)
    refine BIBase.Entails.trans ?_ persistently_pure.2
    refine BIBase.Entails.trans ?_ (ghost_map_lookup_sep γ q m k dq v)
    refine sep_comm.mp

/-! ### Insert / Update / Delete via auth -/

/-- BI-form: insert a fresh key into an authoritative ghost map.

The proof goes through `own_update` with `gmap_view_alloc`. -/
theorem ghost_map_insert_BI {γ : GName} {m : GMap K V} (k : K) (v : V)
    (hfresh : PartialMap.get? m k = none) :
    (ghost_map_auth («Σ» := «Σ») γ (1 : Qp) m : iProp «Σ») ⊢
      iprop(|==> (ghost_map_auth γ (1 : Qp) (PartialMap.insert m k v) ∗
                  ghost_map_elem γ k (DFrac.own (1 : Qp)) v)) := by
  rw [ghost_map_auth_unseal, ghost_map_elem_unseal]
  unfold ghost_map_auth_def ghost_map_elem_def
  have hupd := own_update («Σ» := «Σ») γ
    (GMapView.alloc
      (m := Iris.Std.PartialMap.map (Agree.toAgree (α := V)) m)
      (k := k) (dq := DFrac.own (1 : Qp)) (v := Agree.toAgree v)
      (by rw [GMapHelpers.get?_map (Agree.toAgree (α := V)) m k, hfresh]; rfl)
      Discrete.DFrac.valid_own_one Iris.Agree.toAgree_valid)
  rw [show Iris.Std.PartialMap.map (Agree.toAgree (α := V)) (PartialMap.insert m k v) =
          PartialMap.insert (Iris.Std.PartialMap.map (Agree.toAgree (α := V)) m) k (Agree.toAgree v)
        from GMapHelpers.map_insert]
  rw [own_op γ
        (GMapView.auth (F := Qp) (DFrac.own (1 : Qp))
          (PartialMap.insert (Iris.Std.PartialMap.map (Agree.toAgree (α := V)) m) k (Agree.toAgree v)))
        (GMapView.frag (F := Qp) k (DFrac.own (1 : Qp)) (Agree.toAgree v))] at hupd
  exact hupd

/-- Insert a fresh key into an authoritative ghost map. -/
@[rocq_alias cris.ghost_map_insert]
theorem ghost_map_insert (γ : GName) (m : GMap K V) (k : K) (v : V)
    (hfresh : PartialMap.get? m k = none) :
    ⊢@{iProp «Σ»} iprop(ghost_map_auth γ (1 : Qp) m ==∗
      (ghost_map_auth γ (1 : Qp) (PartialMap.insert m k v) ∗
       ghost_map_elem γ k (DFrac.own (1 : Qp)) v)) := by
  iintro H
  iapply (ghost_map_insert_BI (γ := γ) k v hfresh)
  iexact H

/-- Insert a fresh key into an authoritative ghost map; the resulting element
is persistent (i.e., its fraction has been discarded). -/
@[rocq_alias cris.ghost_map_insert_persist]
theorem ghost_map_insert_persist (γ : GName) (m : GMap K V) (k : K) (v : V)
    (hfresh : PartialMap.get? m k = none) :
    ⊢@{iProp «Σ»} iprop(ghost_map_auth γ (1 : Qp) m ==∗
      (ghost_map_auth γ (1 : Qp) (PartialMap.insert m k v) ∗
       ghost_map_elem γ k DFrac.discard v)) := by
  iintro Hauth
  imod (ghost_map_insert_BI (γ := γ) k v hfresh) $$ Hauth with ⟨Hauth, Helem⟩
  imod (ghost_map_elem_persist_BI (γ := γ) k (DFrac.own (1 : Qp)) v) $$ Helem with Helem
  imodintro
  isplitl [Hauth]
  · iexact Hauth
  · iexact Helem

/-- BI-form: delete a fully-owned element from an authoritative ghost map. -/
private theorem ghost_map_delete_BI {γ : GName} {m : GMap K V} {k : K} {v : V} :
    (iprop(ghost_map_auth («Σ» := «Σ») γ (1 : Qp) m ∗
      ghost_map_elem γ k (DFrac.own (1 : Qp)) v : iProp «Σ»)) ⊢
      iprop(|==> ghost_map_auth γ (1 : Qp) (PartialMap.delete m k)) := by
  rw [ghost_map_auth_unseal, ghost_map_elem_unseal]
  unfold ghost_map_auth_def ghost_map_elem_def
  rw [← own_op γ
    (GMapView.auth (F := Qp) (DFrac.own (1 : Qp))
      (Iris.Std.PartialMap.map (Agree.toAgree (α := V)) m))
    (GMapView.frag (F := Qp) k (DFrac.own (1 : Qp)) (Agree.toAgree v))]
  have Hupd := own_update («Σ» := «Σ») γ
    (GMapView.delete (F := Qp)
      (m := Iris.Std.PartialMap.map (Agree.toAgree (α := V)) m)
      (k := k) (v := Agree.toAgree v))
  rw [GMapHelpers.map_delete]
  exact Hupd

/-- Delete a fully-owned element from an authoritative ghost map. -/
@[rocq_alias cris.ghost_map_delete]
theorem ghost_map_delete (γ : GName) (m : GMap K V) (k : K) (v : V) :
    ⊢@{iProp «Σ»} iprop(ghost_map_auth γ (1 : Qp) m -∗
      ghost_map_elem γ k (DFrac.own (1 : Qp)) v ==∗
      ghost_map_auth γ (1 : Qp) (PartialMap.delete m k)) := by
  iintro Hauth Helem
  iapply (ghost_map_delete_BI (γ := γ) (m := m) (k := k) (v := v))
  isplitl [Hauth]
  · iexact Hauth
  · iexact Helem

/-- BI-form: update an existing key in an authoritative ghost map. -/
theorem ghost_map_update_BI {γ : GName} {m : GMap K V} {k : K} {v : V} (w : V) :
    (iprop(ghost_map_auth («Σ» := «Σ») γ (1 : Qp) m ∗
           ghost_map_elem γ k (DFrac.own (1 : Qp)) v : iProp «Σ»)) ⊢
      iprop(|==> (ghost_map_auth γ (1 : Qp) (PartialMap.insert m k w) ∗
                  ghost_map_elem γ k (DFrac.own (1 : Qp)) w)) := by
  rw [ghost_map_auth_unseal, ghost_map_elem_unseal]
  unfold ghost_map_auth_def ghost_map_elem_def
  rw [← own_op γ
        (GMapView.auth (F := Qp) (DFrac.own (1 : Qp))
          (Iris.Std.PartialMap.map (Agree.toAgree (α := V)) m))
        (GMapView.frag (F := Qp) k (DFrac.own (1 : Qp)) (Agree.toAgree v))]
  have hupd := own_update («Σ» := «Σ») γ
    (GMapView.replace (F := Qp)
      (m := Iris.Std.PartialMap.map (Agree.toAgree (α := V)) m)
      (k := k) (v := Agree.toAgree v) (v' := Agree.toAgree w) Iris.Agree.toAgree_valid)
  rw [show Iris.Std.PartialMap.map (Agree.toAgree (α := V)) (PartialMap.insert m k w) =
          PartialMap.insert (Iris.Std.PartialMap.map (Agree.toAgree (α := V)) m) k (Agree.toAgree w)
        from GMapHelpers.map_insert]
  rw [own_op γ
        (GMapView.auth (F := Qp) (DFrac.own (1 : Qp))
          (PartialMap.insert (Iris.Std.PartialMap.map (Agree.toAgree (α := V)) m) k (Agree.toAgree w)))
        (GMapView.frag (F := Qp) k (DFrac.own (1 : Qp)) (Agree.toAgree w))] at hupd
  exact hupd

/-- Update an existing key in an authoritative ghost map. -/
@[rocq_alias cris.ghost_map_update]
theorem ghost_map_update (γ : GName) (m : GMap K V) (k : K) (v : V) (w : V) :
    ⊢@{iProp «Σ»} iprop(ghost_map_auth γ (1 : Qp) m -∗
      ghost_map_elem γ k (DFrac.own (1 : Qp)) v ==∗
      (ghost_map_auth γ (1 : Qp) (PartialMap.insert m k w) ∗
       ghost_map_elem γ k (DFrac.own (1 : Qp)) w)) := by
  iintro H1 H2
  iapply (ghost_map_update_BI (γ := γ) (m := m) (k := k) (v := v) w)
  isplitl [H1]
  · iexact H1
  · iexact H2

/-! ### Big-op versions -/

/-- A collection of fully-owned elements is a submap of the authoritative
map. -/
@[rocq_alias cris.ghost_map_lookup_big]
theorem ghost_map_lookup_big (γ : GName) (q : Qp) (m m0 : GMap K V) :
    ⊢@{iProp «Σ»} iprop(ghost_map_auth γ q m -∗
      ([∗map] k ↦ v ∈ m0, ghost_map_elem γ k (DFrac.own (1 : Qp)) v) -∗
      ⌜m0 ⊆ m⌝) := by
  iintro Hauth Helems
  rw [show (m0 ⊆ m) = (∀ k v, PartialMap.get? m0 k = some v →
    PartialMap.get? m k = some v) from rfl]
  iapply pure_forall.2
  iintro %k
  iapply pure_forall.2
  iintro %v
  iapply pure_imp.2
  iintro %Hm0
  ihave Hacc :=
    (Iris.BI.BigSepM.bigSepM_lookup_acc
      (Φ := fun k v => ghost_map_elem («Σ» := «Σ») γ k
        (DFrac.own (1 : Qp)) v) Hm0).mp $$ Helems
  icases Hacc with ⟨Helem, _Hrest⟩
  ihave Hlookup := (ghost_map_lookup γ q m k (DFrac.own (1 : Qp)) v)
  ihave Hlookup := Hlookup $$ Hauth
  ihave Hlookup := Hlookup $$ Helem
  icases Hlookup with %Hlookup
  ipure_intro
  exact Hlookup

/-- BI-form: insert a disjoint finite map and obtain fully-owned elements for
all inserted entries. -/
private theorem ghost_map_insert_big_BI {γ : GName} {m : GMap K V}
    (m' : GMap K V) (Hdisj : PartialMap.disjoint m' m) :
    (ghost_map_auth («Σ» := «Σ») γ (1 : Qp) m : iProp «Σ») ⊢
      iprop(|==> (ghost_map_auth γ (1 : Qp) (PartialMap.union m' m) ∗
        [∗map] k ↦ v ∈ m', ghost_map_elem γ k (DFrac.own (1 : Qp)) v)) := by
  rw [ghost_map_auth_unseal, ghost_map_elem_unseal]
  unfold ghost_map_auth_def ghost_map_elem_def
  let ma : GMap K (Agree V) := Iris.Std.PartialMap.map Agree.toAgree m
  let ma' : GMap K (Agree V) := Iris.Std.PartialMap.map Agree.toAgree m'
  have Hvalid : FinMap.map_Forall (fun _ v => ✓ v) ma' := by
    intro k v Hlookup
    change PartialMap.get? (Iris.Std.PartialMap.map Agree.toAgree m') k = some v at Hlookup
    obtain ⟨w, _Hmw, Hvw⟩ := GMapHelpers.lookup_map_eq_some Hlookup
    subst v
    exact Iris.Agree.toAgree_valid
  have Hupd := own_update («Σ» := «Σ») γ
    (GMapView.alloc_big (F := Qp) ma ma' (DFrac.own (1 : Qp))
      (GMapHelpers.map_disjoint Hdisj) Discrete.DFrac.valid_own_one Hvalid)
  have HmapUnion :
      Iris.Std.PartialMap.map Agree.toAgree (PartialMap.union m' m) =
        PartialMap.union ma' ma := GMapHelpers.map_union
  rw [HmapUnion]
  have Hbig :
      ([^ Discrete.CMRA.op map] k ↦ v ∈ ma',
        GMapView.frag (F := Qp) k (DFrac.own (1 : Qp)) v) =
      ([^ Discrete.CMRA.op map] k ↦ v ∈ m',
        GMapView.frag (F := Qp) k (DFrac.own (1 : Qp)) (Agree.toAgree v)) :=
    BigOpM.bigOpM_map_eq (Agree.toAgree (α := V))
      (fun k v => GMapView.frag (F := Qp) k (DFrac.own (1 : Qp)) v) m'
  rw [Hbig] at Hupd
  iintro Hauth
  imod Hupd $$ Hauth with Hall
  ihave Hall := (BIBase.Entails.of_eq (own_op γ
    (GMapView.auth (F := Qp) (DFrac.own (1 : Qp))
      (PartialMap.union ma' ma))
    ([^ Discrete.CMRA.op map] k ↦ v ∈ m',
      GMapView.frag (F := Qp) k (DFrac.own (1 : Qp))
        (Agree.toAgree v)))) $$ Hall
  icases Hall with ⟨Hauth, Helems⟩
  imodintro
  isplitl [Hauth]
  · iexact Hauth
  · iapply (big_opM_own_1 γ
      (fun k v => GMapView.frag (F := Qp) k (DFrac.own (1 : Qp))
        (Agree.toAgree v)) m')
    iexact Helems

/-- Insert a disjoint finite map and obtain fully-owned elements for all new
entries. -/
@[rocq_alias cris.ghost_map_insert_big]
theorem ghost_map_insert_big (γ : GName) (m m' : GMap K V)
    (Hdisj : PartialMap.disjoint m' m) :
    ⊢@{iProp «Σ»} iprop(ghost_map_auth γ (1 : Qp) m ==∗
      ghost_map_auth γ (1 : Qp) (PartialMap.union m' m) ∗
      [∗map] k ↦ v ∈ m', ghost_map_elem γ k (DFrac.own (1 : Qp)) v) := by
  iintro Hauth
  iapply (ghost_map_insert_big_BI (γ := γ) (m := m) m' Hdisj)
  iexact Hauth

/-- BI-form: persist every element in a finite ghost-map fragment. -/
private theorem ghost_map_elems_persist_big_BI (γ : GName) (m' : GMap K V) :
    ([∗map] k ↦ v ∈ m',
      ghost_map_elem («Σ» := «Σ») γ k (DFrac.own (1 : Qp)) v) ⊢
      iprop(|==> [∗map] k ↦ v ∈ m',
        ghost_map_elem γ k DFrac.discard v) := by
  classical
  refine (Iris.BI.BigSepM.bigSepM_mono (m := m') (Φ := fun k v =>
    ghost_map_elem («Σ» := «Σ») γ k (DFrac.own (1 : Qp)) v)
    (Ψ := fun k v => iprop(|==> ghost_map_elem γ k DFrac.discard v)) ?_).trans ?_
  · intro k v _Hlookup
    exact ghost_map_elem_persist_BI (γ := γ) k (DFrac.own (1 : Qp)) v
  · exact Iris.BigSepM.bigSepM_bupd _

/-- Insert a disjoint finite map and make every resulting element read-only. -/
@[rocq_alias cris.ghost_map_insert_persist_big]
theorem ghost_map_insert_persist_big (γ : GName) (m m' : GMap K V)
    (Hdisj : PartialMap.disjoint m' m) :
    ⊢@{iProp «Σ»} iprop(ghost_map_auth γ (1 : Qp) m ==∗
      ghost_map_auth γ (1 : Qp) (PartialMap.union m' m) ∗
      [∗map] k ↦ v ∈ m', ghost_map_elem γ k DFrac.discard v) := by
  iintro Hauth
  imod (ghost_map_insert_big_BI (γ := γ) (m := m) m' Hdisj) $$ Hauth
    with ⟨Hauth, Helems⟩
  imod (ghost_map_elems_persist_big_BI γ m') $$ Helems with Helems
  imodintro
  isplitl [Hauth]
  · iexact Hauth
  · iexact Helems

/-! ### Additional Lean instance -/

/-- `Timeless (ghost_map_auth γ q m)` (universal in CRIS). -/
@[rocq_alias cris.ghost_map_auth_timeless]
instance ghost_map_auth_timeless (γ : GName) (q : Qp) (m : GMap K V) :
    Iris.BI.Timeless (ghost_map_auth («Σ» := «Σ») γ q m) :=
  CRIS.UPred.upred_timeless _

end lemmas

end -- noncomputable section

/-! ## Lifting `ghost_mapG` through HRA / subHG -/

@[rocq_alias «subG_ghost_mapΓ»]
noncomputable instance «subG_ghost_mapΓ» {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {V : Type} {Γ : HRA} [subG («ghost_mapΣ» K V) Γ.toGRA] : ghost_mapG Γ.toGRA K V :=
  «subG_ghost_mapΣ» Γ.toGRA K V

/-- The Coq instance `subHG_ghost_map` lifts `ghost_mapG Γ K V` to
`ghost_mapG Σ K V` via `subHG Γ Σ`.  Exposed as a `def` callable explicitly. -/
@[reducible, rocq_alias subHG_ghost_map]
noncomputable def subHG_ghost_map {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {V : Type} {Γ : HRA} {«Σ» : GRA} [subHG Γ «Σ»]
    (_GM : ghost_mapG Γ.toGRA K V) : ghost_mapG «Σ» K V where
  ghost_map_inG := in_subG_general Γ «Σ» (M := GMapView.GMapViewR Qp K (Agree V))

/-- FIXME: Ideally automatic, but unification of HRA and GRA is problematic. -/
@[rocq_alias inGΓ_ghost_map]
noncomputable instance inGΓ_ghost_map {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {V : Type} {Γ : HRA}
    [_GM : ghost_mapG Γ.toGRA K V] :
    inG (GMapView.GMapViewR Qp K (Agree V)) Γ.toGRA :=
  _GM.ghost_map_inG

/-! ## Syntactic ghost map -/

namespace SynGhostMap

variable {α : GAT.t} {Γ : HRA} {«Σ» : GRA}
variable [hsub : subHG Γ «Σ»] [SPropiProp.synG Γ α]
variable [β : GATIntp.t (iProp «Σ») α] [SPropiProp.semG Γ α «Σ» β]
variable {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
variable {V : Type} [GM : ghost_mapG Γ.toGRA K V]

/-- Syntactic version of `ghost_map_auth`. -/
@[rocq_alias syn_ghost_map_auth]
noncomputable def syn_ghost_map_auth {n : level} (γ : GName) (q : Qp) (m : GMap K V) :
    GTerm.t α n :=
  SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
    (M := GMapView.GMapViewR Qp K (Agree V))
    (INM := inGΓ_ghost_map (Γ := Γ)) γ
    (GMapView.auth (DFrac.own q) (Iris.Std.PartialMap.map (Agree.toAgree (α := V)) m))

/-- Syntactic version of `ghost_map_elem`. -/
@[rocq_alias syn_ghost_map_elem]
noncomputable def syn_ghost_map_elem {n : level} (γ : GName) (k : K) (dq : DFrac Qp) (v : V) :
    GTerm.t α n :=
  SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
    (M := GMapView.GMapViewR Qp K (Agree V))
    (INM := inGΓ_ghost_map (Γ := Γ)) γ
    (GMapView.frag (F := Qp) k dq (Agree.toAgree v))

/-- Reduction: `⟦syn_ghost_map_auth γ q m⟧ ⊣⊢ ghost_map_auth γ q m`. -/
@[rocq_alias ghost_map_auth_red]
instance ghost_map_auth_red (n : level) (γ : GName) (q : Qp) (m : GMap K V) :
    SLRed n (syn_ghost_map_auth (Γ := Γ) (α := α) (n := n) γ q m)
      (let _ : ghost_mapG «Σ» K V := subHG_ghost_map GM
       (ghost_map_auth («Σ» := «Σ») γ q m : iProp «Σ»)) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_ghost_map_auth (Γ := Γ) γ q m) : iProp «Σ») ⊣⊢ _
    have h := (SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
                (M := GMapView.GMapViewR Qp K (Agree V))
                (INM := inGΓ_ghost_map (Γ := Γ)) n γ
                (GMapView.auth (DFrac.own q) (Iris.Std.PartialMap.map Agree.toAgree m))).sl_red
    rw [ghost_map_auth_unseal]
    unfold ghost_map_auth_def
    exact h

/-- Reduction: `⟦syn_ghost_map_elem γ k dq v⟧ ⊣⊢ ghost_map_elem γ k dq v`. -/
@[rocq_alias ghost_map_elem_red]
instance ghost_map_elem_red (n : level) (γ : GName) (k : K) (dq : DFrac Qp) (v : V) :
    SLRed n (syn_ghost_map_elem (Γ := Γ) (α := α) (n := n) γ k dq v)
      (let _ : ghost_mapG «Σ» K V := subHG_ghost_map GM
       (ghost_map_elem («Σ» := «Σ») γ k dq v : iProp «Σ»)) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_ghost_map_elem (Γ := Γ) γ k dq v) : iProp «Σ») ⊣⊢ _
    have h := (SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
                (M := GMapView.GMapViewR Qp K (Agree V))
                (INM := inGΓ_ghost_map (Γ := Γ)) n γ
                (GMapView.frag (F := Qp) k dq (Agree.toAgree v))).sl_red
    rw [ghost_map_elem_unseal]
    unfold ghost_map_elem_def
    exact h

end SynGhostMap

end CRIS
