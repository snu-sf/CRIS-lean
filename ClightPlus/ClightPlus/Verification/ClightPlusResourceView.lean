module
public import ClightPlus.Verification.ClightPlusResourceBundle
@[expose] public section
namespace ClightPlus.ClightResourceView
open Iris BI
variable {PROP : Type u} [BI PROP]

/-- A logical accessor: no invariant-opening or mask change is hidden. -/
def updating (whole before after whole' : PROP) : PROP :=
  iprop(whole -∗ before ∗ (after -∗ whole'))

theorem frame (whole before after whole' F : PROP) :
    updating whole before after whole' ⊢ updating iprop(whole ∗ F) before after iprop(whole' ∗ F) := by
  unfold updating
  iintro OPEN ⟨WHOLE, FRAME⟩
  ihave ⟨ACTIVE, CLOSE⟩ := OPEN $$ WHOLE
  isplitl [ACTIVE]
  · iexact ACTIVE
  · iintro ACTIVE
    isplitl [ACTIVE CLOSE]
    · iapply CLOSE $$ ACTIVE
    · iexact FRAME

theorem compose (whole middle before after middle' whole' : PROP) :
    iprop(updating whole middle middle' whole' ∗ updating middle before after middle') ⊢
      updating whole before after whole' := by
  unfold updating
  iintro ⟨OUTER, INNER⟩ WHOLE
  ihave ⟨MID, CLOSE_OUTER⟩ := OUTER $$ WHOLE
  ihave ⟨ACTIVE, CLOSE_INNER⟩ := INNER $$ MID
  isplitl [ACTIVE]
  · iexact ACTIVE
  · iintro ACTIVE
    iapply CLOSE_OUTER
    iapply CLOSE_INNER $$ ACTIVE

theorem adapt (whole before after whole' before' after' : PROP)
    (OPEN : before ⊢ before') (CLOSE : after' ⊢ after) :
    updating whole before after whole' ⊢ updating whole before' after' whole' := by
  unfold updating
  iintro ACCESS WHOLE
  ihave ⟨ACTIVE, RESTORE⟩ := ACCESS $$ WHOLE
  isplitl [ACTIVE]
  · iapply OPEN $$ ACTIVE
  · iintro ACTIVE
    iapply RESTORE
    iapply CLOSE $$ ACTIVE

theorem readonly (whole active : PROP) :
    ClightResources.accessor whole active ⊢ updating whole active active whole := by
  unfold updating ClightResources.accessor
  iintro H
  iexact H

theorem restore (whole before after whole' : PROP) :
    iprop(updating whole before after whole' ∗ whole ∗ (before -∗ after)) ⊢ whole' := by
  unfold updating
  iintro ⟨ACCESS, WHOLE, UPDATE⟩
  ihave ⟨BEFORE, CLOSE⟩ := ACCESS $$ WHOLE
  iapply CLOSE
  iapply UPDATE $$ BEFORE
end ClightPlus.ClightResourceView
