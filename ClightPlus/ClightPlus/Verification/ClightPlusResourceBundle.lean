module
public import CRIS.Simulations.MSim.Tactics
public import Iris.BI.BigOp.BigSepList
@[expose] public section
namespace ClightPlus.ClightResources
open Iris BI
variable {PROP : Type u} [BI PROP] {A : Type v}

def bundle (owns : Nat → A → PROP) (xs : List A) : PROP :=
  iprop([∗list] i ↦ x ∈ xs, owns i x)

theorem focus_update (owns : Nat → A → PROP) xs i x (AT : xs[i]? = some x) :
    bundle owns xs ⊢ iprop(owns i x ∗ (∀ y, owns i y -∗ bundle owns (xs.set i y))) :=
  BigSepL.bigSepL_insert_acc AT

theorem focus (owns : Nat → A → PROP) xs i x (AT : xs[i]? = some x) :
    bundle owns xs ⊢ iprop(owns i x ∗ (owns i x -∗ bundle owns xs)) := by
  iintro WHOLE
  ihave ⟨ACTIVE, CLOSE⟩ := focus_update owns xs i x AT $$ WHOLE
  isplitl [ACTIVE]
  · iexact ACTIVE
  · iintro ACTIVE
    have EQ : xs.set i x = xs := by
      obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp AT
      exact List.set_getElem_self h
    ispecialize CLOSE $$ %x
    ieval (rewrite [EQ]) in CLOSE
    iapply CLOSE $$ ACTIVE

theorem close (owns : Nat → A → PROP) xs i x :
    iprop(owns i x ∗ (owns i x -∗ bundle owns xs)) ⊢ bundle owns xs := by
  iintro ⟨CELL, CLOSE⟩
  iapply CLOSE $$ CELL

def accessor (whole active : PROP) : PROP := iprop(whole -∗ active ∗ (active -∗ whole))

theorem accessor_frame (whole active frame : PROP) :
    accessor whole active ⊢ accessor iprop(whole ∗ frame) active := by
  unfold accessor
  iintro OPEN ⟨WHOLE, FRAME⟩
  ihave ⟨ACTIVE, CLOSE⟩ := OPEN $$ WHOLE
  isplitl [ACTIVE]
  · iexact ACTIVE
  · iintro ACTIVE
    isplitl [ACTIVE CLOSE]
    · iapply CLOSE $$ ACTIVE
    · iexact FRAME

theorem accessor_compose (whole middle active : PROP) :
    iprop(accessor whole middle ∗ accessor middle active) ⊢ accessor whole active := by
  unfold accessor
  iintro ⟨OUTER, INNER⟩ WHOLE
  ihave ⟨MIDDLE, CLOSE_OUTER⟩ := OUTER $$ WHOLE
  ihave ⟨ACTIVE, CLOSE_INNER⟩ := INNER $$ MIDDLE
  isplitl [ACTIVE]
  · iexact ACTIVE
  · iintro ACTIVE
    iapply CLOSE_OUTER
    iapply CLOSE_INNER $$ ACTIVE
end ClightPlus.ClightResources
