/-
Copyright (c) 2026 Iris-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Algebra.Heap
public import CRIS.IrisCompat.Algebra.CMRA
public import CRIS.IrisCompat.Algebra.Monoid
public import CRIS.IrisCompat.Algebra.Updates
public import CRIS.IrisCompat.Algebra.ProofModeClasses
public import CRIS.IrisCompat.Std.GMap
public import CRIS.IrisCompat.Std.HeapInstances

meta import Iris.Std.RocqPorting

@[expose] public section

namespace Iris.Discrete

open CMRA OptionCMRA Iris.Std

/-! ## GMap CMRA (setoid-free port)

This file equips `Iris.Std.GMap K V` with a `CMRA`/`UCMRA` instance, mirroring
`iris/algebra/gmap.v`.  The approach lifts `OptionCMRA` pointwise via the
`PartialMap` / `LawfulPartialMap` interface.

The construction uses the underlying `merge` operation on the partial map.
Equality of maps is Leibniz, supplied by `ExtensionalPartialMap`. -/

namespace GMap

variable {K : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
variable {V : Type _} [CMRA V]

/-- The "core" map: applies `CMRA.pcore` of `V` at every key. -/
def coreMap (m : GMap K V) : GMap K V :=
  PartialMap.bindAlter (fun _ v => CMRA.pcore (α := V) v) m

/-- Pointwise core: take the partial core at every key. -/
def pcore (m : GMap K V) : Option (GMap K V) := some (coreMap m)

/-- Pointwise op: merge with the underlying CMRA op. -/
def op (m₁ m₂ : GMap K V) : GMap K V :=
  PartialMap.merge (fun _ a b => a • b) m₁ m₂

/-- Pointwise validity: every key must be valid. -/
def Valid (m : GMap K V) : Prop := ∀ k, optValid (PartialMap.get? m k)

/-- The lookup-of-op equation: `(m₁ • m₂)[k]? = m₁[k]? • m₂[k]?`. -/
theorem lookup_op (m₁ m₂ : GMap K V) (k : K) :
    PartialMap.get? (op m₁ m₂) k = optOp (PartialMap.get? m₁ k) (PartialMap.get? m₂ k) := by
  show PartialMap.get? (PartialMap.merge _ m₁ m₂) k = _
  rw [LawfulPartialMap.get?_merge]
  cases h₁ : PartialMap.get? m₁ k <;> cases h₂ : PartialMap.get? m₂ k <;> rfl

/-- A direct version of the lookup-of-pcore equation. -/
theorem lookup_coreMap (m : GMap K V) (k : K) :
    PartialMap.get? (coreMap m) k = optCore (PartialMap.get? m k) := by
  show PartialMap.get? (PartialMap.bindAlter _ m) k = _
  rw [LawfulPartialMap.get?_bindAlter]
  cases PartialMap.get? m k with
  | none => rfl
  | some v => rfl

omit [CMRA V] in
theorem ext (m₁ m₂ : GMap K V)
    (h : ∀ k, PartialMap.get? m₁ k = PartialMap.get? m₂ k) : m₁ = m₂ :=
  ExtensionalPartialMap.equiv_iff_eq.mp h

/-! ## Lookup lemmas -/

@[rocq_alias cris.gmap_op]
theorem op_def (m₁ m₂ : GMap K V) :
    m₁ • m₂ = PartialMap.merge (fun (_ : K) (a b : V) => a • b) m₁ m₂ := rfl

@[rocq_alias cris.lookup_op]
theorem lookup_op_eq (m₁ m₂ : GMap K V) (k : K) :
    PartialMap.get? ((m₁ • m₂ : GMap K V)) k =
      optOp (PartialMap.get? m₁ k) (PartialMap.get? m₂ k) :=
  lookup_op m₁ m₂ k

theorem lookup_unit (k : K) :
    PartialMap.get? (CMRA.unit : GMap K V) k = none :=
  LawfulPartialMap.get?_empty k

/-! ## Singleton lemmas -/

@[rocq_alias cris.singleton_op]
theorem singleton_op (k : K) (v₁ v₂ : V) :
    (PartialMap.singleton k v₁ : GMap K V) • PartialMap.singleton k v₂ =
      PartialMap.singleton k (v₁ • v₂) :=
  Heap.singleton_op_singleton


@[rocq_alias cris.insert_singleton_op]
theorem insert_singleton_op (m : GMap K V) (i : K) (x : V)
    (NONE : PartialMap.get? m i = none) :
    PartialMap.insert m i x = PartialMap.singleton i x • m := by
  apply ext
  intro j
  rw [lookup_op_eq]
  by_cases EQ : i = j
  · subst j
    rw [LawfulPartialMap.get?_insert_eq rfl,
      LawfulPartialMap.get?_singleton_eq rfl, NONE]
    rfl
  · rw [LawfulPartialMap.get?_insert_ne EQ,
      LawfulPartialMap.get?_singleton_ne EQ]
    rfl

@[rocq_alias cris.singleton_valid]
theorem singleton_valid (k : K) (v : V) :
    ✓ (PartialMap.singleton k v : GMap K V) ↔ ✓ v :=
  Heap.singleton_valid_iff


/-- A map is included in another iff at every key the lookup is included. -/
@[rocq_alias cris.lookup_included]
theorem lookup_included (m₁ m₂ : GMap K V) :
    m₁ ≼ m₂ ↔ ∀ k, PartialMap.get? m₁ k ≼ PartialMap.get? m₂ k :=
  Heap.lookup_inc


@[rocq_alias cris.singleton_included_l]
theorem singleton_included_l {m : GMap K V} {k : K} {v : V} :
    PartialMap.singleton k v ≼ m ↔
      ∃ v', PartialMap.get? m k = some v' ∧
        (some v : Option V) ≼ some v' :=
  Heap.singleton_inc_iff


@[rocq_alias cris.singleton_included_exclusive_l]
theorem singleton_included_exclusive_l {m : GMap K V} {k : K} {v : V}
    [CMRA.Exclusive v] (VALID : ✓ m) :
    PartialMap.singleton k v ≼ m ↔ PartialMap.get? m k = some v := by
  rw [singleton_included_l]
  constructor
  · rintro ⟨y, LOOK, INCL⟩
    have VALID_Y : ✓ y := by
      have VALID_LOOK := VALID k
      rw [LOOK] at VALID_LOOK
      exact VALID_LOOK
    rcases INCL with ⟨z, EQ⟩
    cases z with
    | none =>
        change some y = some v at EQ
        have EQY : y = v := Option.some.inj EQ
        subst y
        exact LOOK
    | some z =>
        change some y = some (v • z) at EQ
        have EQY : y = v • z := Option.some.inj EQ
        subst y
        exact (CMRA.exclusive_l z VALID_Y).elim
  · intro LOOK
    exact ⟨v, LOOK, CMRA.inc_refl _⟩

/-! ## Some `Option`-based helpers used by clients -/

/-- `cmra_valid_Some_included`: validity is preserved by `Some` inclusion. -/
@[rocq_alias cris.cmra_valid_Some_included]
theorem cmra_valid_Some_included {α : Type _} [CMRA α] {a b : α} :
    ✓ a → (some b : Option α) ≼ some a → ✓ b := by
  intro hva hinc
  have hva_opt : ✓ (some a : Option α) := by show optValid (some a); exact hva
  have hvb_opt : ✓ (some b : Option α) := CMRA.valid_of_included hinc hva_opt
  exact hvb_opt

/-- `Some_included`: `some a ≼ some b ↔ a = b ∨ a ≼ b`. -/
@[rocq_alias cris.Some_included]
theorem Some_included {α : Type _} [CMRA α] {a b : α} :
    (some a : Option α) ≼ some b ↔ a = b ∨ a ≼ b :=
  Iris.Option.some_inc_some_iff


/-- `Some_included_total`: total cores collapse the disjunction. -/
@[rocq_alias cris.Some_included_total]
theorem Some_included_total {α : Type _} [CMRA α] [CMRA.IsTotal α] {a b : α} :
    (some a : Option α) ≼ some b ↔ a ≼ b :=
  Iris.Option.some_inc_some_iff_is_total


/-- `Some_pair_included_r`: pair inclusion implies snd inclusion. -/
@[rocq_alias cris.Some_pair_included_r]
theorem Some_pair_included_r {α β : Type _} [CMRA α] [CMRA β]
    {a₁ a₂ : α} {b₁ b₂ : β} :
    (some (a₁, b₁) : Option (α × β)) ≼ some (a₂, b₂) →
    (some b₁ : Option β) ≼ some b₂ := by
  rintro ⟨z, hz⟩
  cases z with
  | none =>
    change some (a₂, b₂) = some (a₁, b₁) at hz
    have h := Option.some.inj hz
    have hb : b₂ = b₁ := congrArg Prod.snd h
    refine ⟨none, ?_⟩
    change some b₂ = some b₁
    rw [hb]
  | some p =>
    rcases p with ⟨c, d⟩
    change some (a₂, b₂) = some ((a₁, b₁) • (c, d)) at hz
    have h := Option.some.inj hz
    have hb : b₂ = b₁ • d := congrArg Prod.snd h
    refine ⟨some d, ?_⟩
    change some b₂ = some (b₁ • d)
    rw [hb]

/-- `Some_included_mono`: an inclusion lifts to `Option`. -/
@[rocq_alias cris.Some_included_mono]
theorem Some_included_mono {α : Type _} [CMRA α] {a b : α} :
    a ≼ b → (some a : Option α) ≼ some b := by
  rw [Some_included]; exact Or.inr

end GMap

end Iris.Discrete
