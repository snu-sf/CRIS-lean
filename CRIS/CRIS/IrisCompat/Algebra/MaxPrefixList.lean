/-
Copyright (c) 2026 Iris-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.LocalUpdates
public import Iris.Algebra.MaxPrefixList

@[expose] public section

namespace Iris.Discrete

abbrev MaxPrefixList (α : Type _) := Iris.MaxPrefixList (Carrier α)

namespace MaxPrefixList

abbrev toMaxPrefixList (l : List α) : MaxPrefixList α :=
  Iris.MaxPrefixList.toMaxPrefixList (α := Carrier α) l

theorem toMaxPrefixList_op_eq {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    toMaxPrefixList l₁ • toMaxPrefixList l₂ = toMaxPrefixList l₂ :=
  Iris.MaxPrefixList.toMaxPrefixList_op_left (α := Carrier α) h

theorem toMaxPrefixList_op_l {l₁ l₂ : List α} (h : l₂ <+: l₁) :
    toMaxPrefixList l₁ • toMaxPrefixList l₂ = toMaxPrefixList l₁ :=
  Iris.MaxPrefixList.toMaxPrefixList_op_right (α := Carrier α) h

theorem toMaxPrefixList_valid (l : List α) : ✓ toMaxPrefixList l :=
  Iris.MaxPrefixList.toMaxPrefixList_valid (α := Carrier α) l

theorem toMaxPrefixList_included (l₁ l₂ : List α) :
    toMaxPrefixList l₁ ≼ toMaxPrefixList l₂ ↔ l₁ <+: l₂ :=
  Iris.MaxPrefixList.toMaxPrefixList_inc_iff (α := Carrier α)

theorem toMaxPrefixList_op_valid (l₁ l₂ : List α) :
    ✓ (toMaxPrefixList l₁ • toMaxPrefixList l₂) ↔ l₁ <+: l₂ ∨ l₂ <+: l₁ :=
  Iris.MaxPrefixList.toMaxPrefixList_op_valid (α := Carrier α)

theorem local_update {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    (toMaxPrefixList l₁, toMaxPrefixList l₁) ~l~>₀ (toMaxPrefixList l₂, toMaxPrefixList l₂) :=
  localUpdate_iff.mp (Iris.MaxPrefixList.local_update (α := Carrier α) h)

end MaxPrefixList
end Iris.Discrete
