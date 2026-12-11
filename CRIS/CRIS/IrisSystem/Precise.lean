/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisSystem.IProp
public import CRIS.IrisSystem.BaseLogic.UPred
public import CRIS.IrisSystem.Own
public import CRIS.IrisSystem.Lib.Allocs
public import CRIS.IrisSystem.BaseLogic.Bi
public import Iris.ProofMode
meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS

open Iris Iris.Discrete Iris.BI Iris.Discrete.CMRA

/-!
# `precise` predicates (CRIS-style)

Ports `theories/iris_system/precise.v`.  A `precise P` records a witness
"uniform reservation" `pr` such that `P` is interchangeable with `Own pr`
under the basic update modality.
-/

variable {«Σ» : GRA}

/-- `precise P` says: `P` corresponds to ownership of some uniform resource. -/
@[rocq_alias precise]
def precise (P : iProp «Σ») : iProp «Σ» :=
  iprop(□ ∃ pr, (Own pr -∗ |==> P) ∗ (P -∗ |==> Own pr))

@[rocq_alias precise_sep]
theorem precise_sep (P Q : iProp «Σ») :
    iprop(precise P ∗ precise Q) ⊢ precise iprop(P ∗ Q) := by
  unfold precise
  iintro H
  icases H with ⟨HP, HQ⟩
  icases HP with #HP
  icases HQ with #HQ
  icases HP with ⟨%r1, H1H2⟩
  icases HQ with ⟨%r2, H3H4⟩
  icases H1H2 with ⟨#H1, #H2⟩
  icases H3H4 with ⟨#H3, #H4⟩
  imodintro
  iexists (r1 • r2)
  isplitl []
  · iintro HPQ
    isimp only [Own_op] at HPQ
    icases HPQ with ⟨HP, HQ⟩
    isplitl [HP]
    · iapply H1
      iexact HP
    · iapply H3
      iexact HQ
  · iintro HPQ
    rw [Own_op]
    icases HPQ with ⟨HP, HQ⟩
    isplitl [HP]
    · iapply H2
      iexact HP
    · iapply H4
      iexact HQ

@[rocq_alias precise_or_ex_sep_l]
theorem precise_or_ex_sep_l (X : Type _) (P : iProp «Σ»)
    (Q : X → iProp «Σ») :
    iprop(precise P ∗ precise (∃ x, Q x)) ⊢
      precise iprop(∃ x, P ∗ Q x) := by
  unfold precise
  iintro H
  icases H with ⟨HP, HQ⟩
  icases HP with #HP
  icases HQ with #HQ
  icases HP with ⟨%r1, H1H2⟩
  icases HQ with ⟨%r2, H3H4⟩
  icases H1H2 with ⟨#H1, #H2⟩
  icases H3H4 with ⟨#H3, #H4⟩
  imodintro
  iexists (r1 • r2)
  isplitl []
  · iintro HPQ
    isimp only [Own_op] at HPQ
    icases HPQ with ⟨HP1, HP2⟩
    ihave HupdQ := H3 $$ HP2
    imod HupdQ with ⟨%x, HQx⟩
    ihave HupdP := H1 $$ HP1
    imod HupdP with HP
    imodintro
    iexists x
    isplitl [HP]
    · iexact HP
    · iexact HQx
  · iintro H
    rw [Own_op]
    icases H with ⟨%x, HP, HQx⟩
    isplitl [HP]
    · iapply H2
      iexact HP
    · iapply H4
      iexists x
      iexact HQx

@[rocq_alias ex_sep_comm]
theorem ex_sep_comm {X : Type _} (P Q : X → iProp «Σ») :
    iprop(∃ x, P x ∗ Q x) ⊣⊢ iprop(∃ x, Q x ∗ P x) := by
  constructor
  · iintro H
    icases H with ⟨%x, HP, HQ⟩
    iexists x
    isplitl [HQ]
    · iexact HQ
    · iexact HP
  · iintro H
    icases H with ⟨%x, HQ, HP⟩
    iexists x
    isplitl [HP]
    · iexact HP
    · iexact HQ

@[rocq_alias precise_or_ex_sep_r]
theorem precise_or_ex_sep_r (X : Type _) (P : X → iProp «Σ»)
    (Q : iProp «Σ») :
    iprop(precise (∃ x, P x) ∗ precise Q) ⊢
      precise iprop(∃ x, P x ∗ Q) := by
  unfold precise
  iintro H
  icases H with ⟨HP, HQ⟩
  icases HP with #HP
  icases HQ with #HQ
  icases HP with ⟨%r1, H1H2⟩
  icases HQ with ⟨%r2, H3H4⟩
  icases H1H2 with ⟨#H1, #H2⟩
  icases H3H4 with ⟨#H3, #H4⟩
  imodintro
  iexists (r1 • r2)
  isplitl []
  · iintro HPQ
    isimp only [Own_op] at HPQ
    icases HPQ with ⟨HP1, HP2⟩
    ihave HupdP := H1 $$ HP1
    imod HupdP with ⟨%x, HPx⟩
    ihave HupdQ := H3 $$ HP2
    imod HupdQ with HQ
    imodintro
    iexists x
    isplitl [HPx]
    · iexact HPx
    · iexact HQ
  · iintro H
    rw [Own_op]
    icases H with ⟨%x, HPx, HQ⟩
    isplitl [HPx]
    · iapply H2
      iexists x
      iexact HPx
    · iapply H4
      iexact HQ

@[rocq_alias precise_or_l]
theorem precise_or_l (P Q1 Q2 : iProp «Σ») :
    iprop(precise P ∗ precise iprop(Q1 ∨ Q2)) ⊢
      precise iprop((P ∗ Q1) ∨ (P ∗ Q2)) := by
  unfold precise
  iintro H
  icases H with ⟨HP, HQ⟩
  icases HP with #HP
  icases HQ with #HQ
  icases HP with ⟨%r1, H1H2⟩
  icases HQ with ⟨%r2, H3H4⟩
  icases H1H2 with ⟨#H1, #H2⟩
  icases H3H4 with ⟨#H3, #H4⟩
  imodintro
  iexists (r1 • r2)
  isplitl []
  · iintro HPQ
    isimp only [Own_op] at HPQ
    icases HPQ with ⟨HP1, HP2⟩
    ihave HupdP := H1 $$ HP1
    imod HupdP with HP
    ihave HupdQ := H3 $$ HP2
    imod HupdQ with (HQ1 | HQ2)
    · imodintro
      ileft
      isplitl [HP]
      · iexact HP
      · iexact HQ1
    · imodintro
      iright
      isplitl [HP]
      · iexact HP
      · iexact HQ2
  · iintro H
    rw [Own_op]
    icases H with (H | H)
    · icases H with ⟨HP, HQ1⟩
      isplitl [HP]
      · iapply H2
        iexact HP
      · iapply H4
        ileft
        iexact HQ1
    · icases H with ⟨HP, HQ2⟩
      isplitl [HP]
      · iapply H2
        iexact HP
      · iapply H4
        iright
        iexact HQ2

@[rocq_alias precise_or_r]
theorem precise_or_r (P1 P2 Q : iProp «Σ») :
    iprop(precise iprop(P1 ∨ P2) ∗ precise Q) ⊢
      precise iprop((P1 ∗ Q) ∨ (P2 ∗ Q)) := by
  unfold precise
  iintro H
  icases H with ⟨HP, HQ⟩
  icases HP with #HP
  icases HQ with #HQ
  icases HP with ⟨%r1, H1H2⟩
  icases HQ with ⟨%r2, H3H4⟩
  icases H1H2 with ⟨#H1, #H2⟩
  icases H3H4 with ⟨#H3, #H4⟩
  imodintro
  iexists (r1 • r2)
  isplitl []
  · iintro HPQ
    isimp only [Own_op] at HPQ
    icases HPQ with ⟨HOwn1, HOwn2⟩
    ihave HupdP := H1 $$ HOwn1
    imod HupdP with (HP1 | HP2)
    · ihave HupdQ := H3 $$ HOwn2
      imod HupdQ with HQ
      imodintro
      ileft
      isplitl [HP1]
      · iexact HP1
      · iexact HQ
    · ihave HupdQ := H3 $$ HOwn2
      imod HupdQ with HQ
      imodintro
      iright
      isplitl [HP2]
      · iexact HP2
      · iexact HQ
  · iintro H
    rw [Own_op]
    icases H with (H | H)
    · icases H with ⟨HP1, HQ⟩
      isplitl [HP1]
      · iapply H2
        ileft
        iexact HP1
      · iapply H4
        iexact HQ
    · icases H with ⟨HP2, HQ⟩
      isplitl [HP2]
      · iapply H2
        iright
        iexact HP2
      · iapply H4
        iexact HQ

@[rocq_alias precise_emp]
theorem precise_emp : ⊢@{iProp «Σ»} precise emp := by
  unfold precise
  imodintro
  iexists (Discrete.CMRA.unit : GRAUR «Σ»)
  isplitl []
  · iintro _
    imodintro
    iemp_intro
  · iintro _
    imodintro
    iapply Own_unit

@[rocq_alias precise_Own]
theorem precise_Own (r : GRAUR «Σ») : ⊢ precise (Own r) := by
  unfold precise
  imodintro
  iexists r
  isplitl []
  · iintro Hown
    imodintro
    iexact Hown
  · iintro Hown
    imodintro
    iexact Hown

@[rocq_alias precise_own]
theorem precise_own {A : Type _} [CMRA A] [inG A «Σ»] (γ : GName) (r : A) :
    ⊢@{iProp «Σ»} precise (own γ r) := by
  unfold precise
  rw [own_eq, Own_eq]
  unfold own_def Own_def
  imodintro
  iexists (iRes_singleton γ r)
  isplitl []
  · iintro Hown
    imodintro
    iexact Hown
  · iintro Hown
    imodintro
    iexact Hown

end CRIS
