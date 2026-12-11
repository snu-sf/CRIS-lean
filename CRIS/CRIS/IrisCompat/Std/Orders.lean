module

public import CRIS.IrisCompat.Std.Base

/-! Order-related stdpp compatibility wrappers. -/

@[expose] public section

namespace Iris.Std

class Irreflexive {α : Type u} (R : α → α → Prop) : Prop where
  irreflexivity : ∀ x, ¬R x x

class StrictOrder {α : Type u} (R : α → α → Prop) : Prop
    extends Irreflexive R, Transitive R

class Trichotomy {α : Type u} (R : α → α → Prop) : Prop where
  trichotomy : ∀ x y, R x y ∨ x = y ∨ R y x

class TrichotomyT {α : Type u} (R : α → α → Prop) where
  trichotomyT : ∀ x y, PSum (PSum (R x y) (x = y)) (R y x)

class PartialOrder {α : Type u} (R : α → α → Prop) : Prop
    extends Reflexive R, Transitive R, Antisymmetric (@Eq α) R

class TotalOrder {α : Type u} (R : α → α → Prop) : Prop
    extends PartialOrder R, Total R

export Irreflexive (irreflexivity)
export Trichotomy (trichotomy)
export TrichotomyT (trichotomyT)

theorem anti_symm {α : Type u} {R : α → α → Prop} [Antisymmetric (@Eq α) R]
    {x y : α} : R x y → R y x → x = y :=
  antisymm

theorem reflexive_eq {α : Type u} {R : α → α → Prop} [Reflexive R] (X Y : α) :
    X = Y → R X Y := by
  rintro rfl
  exact refl

theorem anti_symm_iff {α : Type u} {R : α → α → Prop} [PartialOrder R] (X Y : α) :
    X = Y ↔ R X Y ∧ R Y X := by
  constructor
  · rintro rfl
    exact ⟨refl, refl⟩
  · rintro ⟨hXY, hYX⟩
    exact anti_symm hXY hYX

theorem strict_spec {α : Type u} {R : α → α → Prop} (X Y : α) :
    strict R X Y ↔ R X Y ∧ ¬R Y X :=
  Iff.rfl

theorem strict_include {α : Type u} {R : α → α → Prop} (X Y : α) :
    strict R X Y → R X Y :=
  And.left

theorem strict_ne {α : Type u} {R : α → α → Prop} (X Y : α) :
    strict R X Y → X ≠ Y := by
  rintro ⟨hXY, hYX⟩ rfl
  exact hYX hXY

theorem strict_ne_sym {α : Type u} {R : α → α → Prop} (X Y : α) :
    strict R X Y → Y ≠ X := by
  intro h hYX
  exact strict_ne X Y h hYX.symm

theorem strict_transitive_l {α : Type u} {R : α → α → Prop} [Transitive R]
    (X Y Z : α) : strict R X Y → R Y Z → strict R X Z := by
  rintro ⟨hXY, hnYX⟩ hYZ
  exact ⟨trans hXY hYZ, fun hZX => hnYX (trans hYZ hZX)⟩

theorem strict_transitive_r {α : Type u} {R : α → α → Prop} [Transitive R]
    (X Y Z : α) : R X Y → strict R Y Z → strict R X Z := by
  intro hXY
  rintro ⟨hYZ, hnZY⟩
  exact ⟨trans hXY hYZ, fun hZX => hnZY (trans hZX hXY)⟩

instance strict_irreflexive {α : Type u} {R : α → α → Prop} :
    Irreflexive (strict R) where
  irreflexivity x := by
    rintro ⟨h, hn⟩
    exact hn h

instance strict_strictOrder {α : Type u} {R : α → α → Prop} [Transitive R] :
    StrictOrder (strict R) where
  trans := by
    intro x y z hxy hyz
    exact strict_transitive_r x y z (strict_include x y hxy) hyz

instance (priority := 100) preorder_subset_dec_slow {α : Type u} {R : α → α → Prop}
    [RelDecision R] : RelDecision (strict R) where
  decide_rel _ _ := by
    unfold strict
    infer_instance

theorem strict_spec_alt {α : Type u} {R : α → α → Prop} [Antisymmetric (@Eq α) R]
    (X Y : α) : strict R X Y ↔ R X Y ∧ X ≠ Y := by
  constructor
  · rintro ⟨hXY, hnYX⟩
    exact ⟨hXY, fun hEq => by subst hEq; exact hnYX hXY⟩
  · rintro ⟨hXY, hne⟩
    exact ⟨hXY, fun hYX => hne (anti_symm hXY hYX)⟩

@[reducible]
def po_eq_dec {α : Type u} {R : α → α → Prop} [PartialOrder R] [RelDecision R] :
    EqDecision α :=
  fun X Y =>
    if hXY : R X Y then
      if hYX : R Y X then
        isTrue (anti_symm hXY hYX)
      else
        isFalse (fun hEq => hYX (hEq ▸ refl))
    else
      isFalse (fun hEq => hXY (hEq ▸ refl))

theorem total_not {α : Type u} {R : α → α → Prop} [Total R] (X Y : α) :
    ¬R X Y → R Y X := by
  intro hnXY
  rcases Total.total (R := R) X Y with hXY | hYX
  · exact False.elim (hnXY hXY)
  · exact hYX

theorem total_not_strict {α : Type u} {R : α → α → Prop} [Total R] (X Y : α) :
    ¬R X Y → strict R Y X := by
  intro hnXY
  exact ⟨total_not X Y hnXY, hnXY⟩

instance trichotomy_total {α : Type u} {R : α → α → Prop} [Trichotomy (strict R)]
    [Reflexive R] : Total R where
  total X Y := by
    rcases Trichotomy.trichotomy (R := strict R) X Y with hXY | hEq | hYX
    · exact Or.inl hXY.1
    · subst hEq
      exact Or.inl refl
    · exact Or.inr hYX.1

theorem irreflexive_eq {α : Type u} {R : α → α → Prop} [Irreflexive R] (X Y : α) :
    X = Y → ¬R X Y := by
  rintro rfl
  exact irreflexivity X

theorem strict_anti_symm {α : Type u} {R : α → α → Prop} [StrictOrder R] (X Y : α) :
    R X Y → R Y X → False := by
  intro hXY hYX
  exact irreflexivity X (trans hXY hYX)

instance trichotomyT_dec {α : Type u} {R : α → α → Prop} [TrichotomyT R]
    [StrictOrder R] : RelDecision R where
  decide_rel X Y :=
    match TrichotomyT.trichotomyT X Y with
    | PSum.inl (PSum.inl hXY) => isTrue hXY
    | PSum.inl (PSum.inr hEq) => isFalse (fun hXY => irreflexive_eq X Y hEq hXY)
    | PSum.inr hYX => isFalse (fun hXY => strict_anti_symm X Y hXY hYX)

instance trichotomyT_trichotomy {α : Type u} {R : α → α → Prop} [TrichotomyT R] :
    Trichotomy R where
  trichotomy X Y :=
    match TrichotomyT.trichotomyT X Y with
    | PSum.inl (PSum.inl hXY) => Or.inl hXY
    | PSum.inl (PSum.inr hEq) => Or.inr (Or.inl hEq)
    | PSum.inr hYX => Or.inr (Or.inr hYX)

/-! ## Additional convenience lemmas. -/

/-- A partial order is reflexive. -/
theorem partial_order_refl {α : Type u} {R : α → α → Prop} [PartialOrder R] (X : α) :
    R X X := refl

/-- A partial order is transitive. -/
theorem partial_order_trans {α : Type u} {R : α → α → Prop} [PartialOrder R]
    {X Y Z : α} : R X Y → R Y Z → R X Z := trans

/-- A partial order is antisymmetric. -/
theorem partial_order_anti_symm {α : Type u} {R : α → α → Prop} [PartialOrder R]
    {X Y : α} : R X Y → R Y X → X = Y := anti_symm

/-- A total order is total. -/
theorem total_order_total {α : Type u} {R : α → α → Prop} [TotalOrder R]
    (X Y : α) : R X Y ∨ R Y X := Total.total X Y

/-- Strict order is irreflexive. -/
theorem strict_order_irreflexive {α : Type u} {R : α → α → Prop} [StrictOrder R]
    (X : α) : ¬R X X := irreflexivity X

/-- Strict order is transitive. -/
theorem strict_order_trans {α : Type u} {R : α → α → Prop} [StrictOrder R]
    {X Y Z : α} : R X Y → R Y Z → R X Z := trans

end Iris.Std
