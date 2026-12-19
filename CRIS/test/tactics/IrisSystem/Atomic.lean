module

import CRIS.IrisSystem.Atomic

namespace CRIS
open Iris Iris.Discrete Iris.Std BI Iris.ProofMode

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α]
variable {X : Type (g+2)} (n : Nat) (Ew Eo : CoPset)

-- iAuIntro captures exactly the spatial hypotheses. The default accessor
-- introduction frames HP only, leaving HT for both return paths.
example (P : X → iProp «Σ») (x : X) (T R : iProp «Σ») :
    ⊢@{iProp «Σ»} iprop(□ R -∗ P x -∗ T -∗
      atomicUpdate (Γ := Γ) (α := α) (β := β) n Ew Eo Eo
        (fun _ : PUnit => iprop(emp)) P (fun _ _ => iprop(emp))
        (fun _ _ => iprop(emp)) (fun _ _ _ _ => iprop(T ∗ R))) := by
  iintro #HR HP HT
  iAuIntro
  fail_if_success iAuIntro
  fail_if_success iAaccIntro with [HT]
  iAaccIntro with [HP]
  isplit
  · iintro HP
    imodintro
    iframe HP HT
  · iintro %_ _
    imodintro
    iexists (Any.upcast PUnit.unit)
    isplitr
    · itrivial
    · imodintro
      iframe HT HR

-- Explicit source binders and an empty selection preserve the source fact.
example (P : X → iProp «Σ») (Ei : CoPset) (h : Ei ⊆ Eo) :
    ⊢@{iProp «Σ»}
      atomicAcc (Γ := Γ) (α := α) (β := β) n Ew Eo Ei P P iprop(emp)
        (fun _ _ => iprop(emp)) (fun _ _ => iprop(emp))
        (fun _ _ _ _ => iprop(emp)) := by
  iAaccIntro %x HP !> with []
  iexists x
  isplitl [HP]
  · iexact HP
  · isplit
    · iintro HP
      imodintro
      iframe HP
    · iintro %_ _
      imodintro
      iexists (Any.upcast PUnit.unit)
      isplit
      · itrivial
      · imodintro
        itrivial

-- An unsolved mask obligation stays first. The last subgoal still receives
-- the default pattern even when the selection is empty.
example (Ei : CoPset) (h : Unit → Ei ⊆ Eo) :
    ⊢@{iProp «Σ»}
      atomicAcc (Γ := Γ) (α := α) (β := β) n Ew Eo Ei
        (fun _ : PUnit => iprop(emp)) (fun _ : PUnit => iprop(emp)) iprop(emp)
        (fun _ _ => iprop(emp)) (fun _ _ => iprop(emp))
        (fun _ _ _ _ => iprop(emp)) := by
  iAaccIntro with []
  · exact h ()
  · iexists PUnit.unit
    isplit
    · itrivial
    · isplit
      · iintro _
        imodintro
        isplit <;> itrivial
      · iintro %_ _
        imodintro
        iexists (Any.upcast PUnit.unit)
        isplit
        · itrivial
        · imodintro
          itrivial

-- Both tactics reject a goal without the corresponding update head.
example (P : iProp «Σ») : P ⊢ P := by
  iintro HP
  fail_if_success iAuIntro
  fail_if_success iAaccIntro with []
  iexact HP

-- The new AACC notation specializes the relational accessor to PUnit and emp.
example (Ei : CoPset) (Ist : iProp «Σ») (P : X → iProp «Σ») (B : iProp «Σ»)
    (Q K : X → Any.t.{g+1} → iProp «Σ») :
    atomicAcc (Γ := Γ) (α := α) (β := β)
      n Ew Eo Ei (fun _ : PUnit => Ist) P B Q (fun _ _ => iprop(emp))
      (fun _ x _ ret => K x ret) ⊣⊢
    (AACC <{ Ist, ∃∃ x, P x, ABORT B }> @ n, Ew, Eo, Ei
      <{ ∀∀ ret, Q x ret, COMM K x ret }>) :=
  atomic_acc_equiv_simple (Γ := Γ) (α := α) (β := β) n Ew Eo Ei Ist P B Q K

end CRIS
