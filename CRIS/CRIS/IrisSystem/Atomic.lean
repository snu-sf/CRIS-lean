/-
Copyright (c) 2026 Iris-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.ConcRA
public import CRIS.Lib.Any
public import CRIS.IrisCompat.Std.NamespaceSolver
public import Iris.BI.Lib.Fixpoint
public import Iris.ProofMode
public import Iris.Std.CoPset
public meta import Iris.ProofMode
meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS
open Iris Iris.Discrete Iris.Std BI Iris.ProofMode

/-!
# Atomic updates (CRIS-style)

Ports `theories/iris_system/atomic.v`.

The CRIS atomic update is source/target split and uses CRIS's stratified
fancy update `=|n,Ew|={Eo,Ei}=>` together with the CRIS `own_bupd`
modality.  This file follows the Coq declaration order: accessor, recursive
atomic update, AU/AACC notation, and proof-mode support.

Rocq to Lean tactic mapping

* `iAuIntro` → `iAuIntro`, `envs_entails (Envs Γp Γs _)` → `IrisGoal`.
* `env_to_prop Γs`, `pm_reflexivity` → `Hyps.splitIntuitionisticSpatial`
  constructs the spatial proposition and proves the split.
* `notypeclasses refine (tac_aupd_intro ...)` → apply `tac_aupd_intro` via
  `mkAppN`, retaining the goal's instances and `addBIGoal` context.
* `iAaccIntro pat with sel` → `iAaccIntro pat with [sel]`.
* `iStartProof` → `startProofMode`, `lazymatch goal` → `let_expr`.
* `iApply (@aacc_intro ...)` → `iapply aacc_intro`.
* `first try solve_ndisj` → `evalTacticAt (try solve_ndisj) mask`.
* `iIntros pat; iFrame sel` → `iintro pat` followed by `iframe sel`.
  The default `_ _ !>` becomes `%_ _ !>` to introduce a pure witness.
  Empty selection skips framing because bare Lean `iframe` frames everything.
-/

set_option linter.unusedVariables false

noncomputable section

universe g

attribute [local refl] Nat.le_refl Iris.Std.LawfulSet.subset_refl

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable {X_pub_s X_pub_t : Type (g+2)}

private theorem uPred_fupd_intro_same (n : Nat) (Ew E : CoPset) (P : iProp «Σ») :
    P ⊢ =|n,Ew|={E}=> P := by
  rw [uPred_fupd_eq]
  unfold uPred_fupd_def
  iintro HP
  iintro ⟨HW, HE⟩
  iapply own_bupd_intro
  isplitl [HW]
  · iexact HW
  · isplitl [HE]
    · iexact HE
    · iexact HP

private theorem uPred_fupd_mask_frame_acc_atomic (n : Nat) (Ew E Eo Ed : CoPset)
    (P Q : iProp «Σ») (HE : Eo ⊆ E) :
    (=|n,Ew|={Eo,Eo \ Ed}=> Q) ⊢
    BIBase.wand
      (BIBase.wand Q
      (iprop(=|n,Ew|={E \ Ed}=>
        BIBase.forall (fun R : iProp «Σ» => iprop(
            (=|n,Ew|={Eo \ Ed,Eo}=> R) -∗
            =|n,Ew|={E \ Ed,E}=> R)) -∗ P) : iProp «Σ»))
      (iprop(=|n,Ew|={E,E \ Ed}=> P) : iProp «Σ») := by
  have hmask : E \ Ed ⊆ (Eo \ Ed) ∪ (E \ Eo) := by
    intro x hx
    rw [mem_diff] at hx
    by_cases hx1 : x ∈ Eo
    · exact mem_union.2 <| .inl <| mem_diff.2 ⟨hx1, hx.2⟩
    · exact mem_union.2 <| .inr <| mem_diff.2 ⟨hx.1, hx1⟩
  have hdisj : (Eo \ Ed) ## (E \ Eo) :=
    Iris.Std.LawfulSet.disjoint_subset_left
      Iris.Std.LawfulSet.diff_subset_left Iris.Std.LawfulSet.disjoint_diff_right
  have hUnion : Eo ∪ (E \ Eo) = E :=
    Iris.Std.LawfulSet.subset_union_diff HE
  iintro Hupd Hcont
  iapply (uPred_fupd_mask_frame (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    n Ew E (E \ Ed) Eo (Eo \ Ed) P HE)
  imod Hupd with HQ
  iapply uPred_fupd_intro_same
  imod (uPred_fupd_intro_subseteq (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    n Ew ((Eo \ Ed) ∪ (E \ Eo)) (E \ Ed) hmask) with HcloseM
  imod Hcont $$ HQ with Hwand
  iapply uPred_fupd_intro_same
  iapply Hwand
  iintro %R HR
  imod HcloseM with _
  have hFrame := uPred_fupd_mask_frame_r (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    n Ew (Eo \ Ed) Eo (E \ Eo) R hdisj
  rw [hUnion] at hFrame
  iapply hFrame
  iexact HR

/-! ## `atomicAcc`: introduction form of atomic updates -/

/--
Atomic accessor: an accessor that can be aborted back to `P`.

Coq baseline:
```coq
Definition atomic_acc n Ew Eo Ei αP_s αP_t P αQ_t αQ_s Q : iProp Σ :=
  =|n, Ew|={Eo, Ei}=>
    ∀ x_s, αP_s x_s o==∗ ∃ x_t, αP_t x_t ∗
      ((αP_t x_t =|n, Ew|={Ei, Eo}=∗ αP_s x_s ∗ P) ∧
       (∀ ret_t, αQ_t x_t ret_t o==∗ ∃ ret_s, αQ_s x_s ret_s ∗
        =|n, Ew|={Ei, Eo}=> Q x_s x_t ret_s ret_t)).
```
-/
@[rocq_alias cris.atomic_acc]
def atomicAcc (n : Nat) (Ew Eo Ei : CoPset)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ») (P : iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ») :
    iProp «Σ» :=
  iprop(=|n,Ew|={Eo,Ei}=>
    ∀ x_s, αP_s x_s o==∗ ∃ x_t, αP_t x_t ∗
      ((αP_t x_t =|n,Ew|={Ei,Eo}=∗ αP_s x_s ∗ P) ∧
       (∀ ret_t, αQ_t x_t ret_t o==∗ ∃ ret_s, αQ_s x_s ret_s ∗
          =|n,Ew|={Ei,Eo}=> Q x_s x_t ret_s ret_t)))

@[rocq_alias cris.atomic_acc_wand]
theorem atomic_acc_wand (n : Nat) (Ew Eo Ei : CoPset)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (P1 P2 : iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Φ1 Φ2 : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ») :
    ⊢@{iProp «Σ»} iprop(
      ((P1 -∗ P2) ∧
        (∀ x_s x_t ret_s ret_t,
          Φ1 x_s x_t ret_s ret_t -∗ Φ2 x_s x_t ret_s ret_t)) -∗
      atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Eo Ei αP_s αP_t P1 αQ_t αQ_s Φ1 -∗
      atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Eo Ei αP_s αP_t P2 αQ_t αQ_s Φ2) := by
  unfold atomicAcc
  iintro HP12 AS
  imod AS with AS
  iapply uPred_fupd_intro_same
  iintro %x_s Hα
  imod AS $$ Hα with ⟨%x_t, Hαt, Hclose⟩
  iapply own_bupd_intro
  iexists x_t
  isplitl [Hαt]
  · iexact Hαt
  · isplit
    · iintro Hαt'
      ihave Habort := BI.and_elim_l $$ Hclose
      imod Habort $$ Hαt' with ⟨Hαs, HP1⟩
      iapply uPred_fupd_intro_same
      isplitl [Hαs]
      · iexact Hαs
      · iapply HP12
        iexact HP1
    · iintro %ret_t Hβ
      ihave Hcommit := BI.and_elim_r $$ Hclose
      imod Hcommit $$ Hβ with ⟨%ret_s, Hβs, HΦ1⟩
      iapply own_bupd_intro
      iexists ret_s
      isplitl [Hβs]
      · iexact Hβs
      · imod HΦ1
        iapply uPred_fupd_intro_same
        iapply HP12
        iexact HΦ1

@[rocq_alias cris.atomic_acc_mask_weaken]
theorem atomic_acc_mask_weaken (n : Nat) (Ew Eo1 Eo2 Ei : CoPset)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (P : iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»)
    (HE : Eo1 ⊆ Eo2) :
    atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo1 Ei αP_s αP_t P αQ_t αQ_s Q ⊢
    atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo2 Ei αP_s αP_t P αQ_t αQ_s Q := by
  unfold atomicAcc
  iintro Hstep
  imod (uPred_fupd_intro_subseteq (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    n Ew Eo2 Eo1 HE) with Hclose1
  imod Hstep with Hstep
  iapply uPred_fupd_intro_same
  iintro %x_s Hα
  imod Hstep $$ Hα with ⟨%x_t, Hαt, Hclose2⟩
  iapply own_bupd_intro
  iexists x_t
  isplitl [Hαt]
  · iexact Hαt
  · isplit
    · iintro Hαt'
      ihave Habort := BI.and_elim_l $$ Hclose2
      imod Habort $$ Hαt' with ⟨Hαs, HP⟩
      imod Hclose1 with _
      iapply uPred_fupd_intro_same
      isplitl [Hαs]
      · iexact Hαs
      · iexact HP
    · iintro %ret_t Hβ
      ihave Hcommit := BI.and_elim_r $$ Hclose2
      imod Hcommit $$ Hβ with ⟨%ret_s, Hβs, HΦ⟩
      iapply own_bupd_intro
      iexists ret_s
      isplitl [Hβs]
      · iexact Hβs
      · imod HΦ
        imod Hclose1 with _
        iapply uPred_fupd_intro_same
        iexact HΦ

@[rocq_alias cris.atomic_acc_mask]
theorem atomic_acc_mask (n : Nat) (Ew Eo Ed : CoPset)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (P : iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ») :
    atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo (Eo \ Ed) αP_s αP_t P αQ_t αQ_s Q ⊣⊢
    BIBase.forall (fun E : CoPset =>
      BIBase.imp (BIBase.pure (PROP := iProp «Σ») (Eo ⊆ E))
        (atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          n Ew E (E \ Ed) αP_s αP_t P αQ_t αQ_s Q)) := by
  isplit
  · iintro Hstep
    iintro %E %HE
    unfold atomicAcc
    ihave Hframed := uPred_fupd_mask_frame_acc_atomic (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew E Eo Ed
      (iprop(∀ x_s, αP_s x_s o==∗ ∃ x_t, αP_t x_t ∗
        ((αP_t x_t =|n,Ew|={E \ Ed,E}=∗ αP_s x_s ∗ P) ∧
         (∀ ret_t, αQ_t x_t ret_t o==∗ ∃ ret_s, αQ_s x_s ret_s ∗
            =|n,Ew|={E \ Ed,E}=> Q x_s x_t ret_s ret_t))) : iProp «Σ»)
      (iprop(∀ x_s, αP_s x_s o==∗ ∃ x_t, αP_t x_t ∗
        ((αP_t x_t =|n,Ew|={Eo \ Ed,Eo}=∗ αP_s x_s ∗ P) ∧
         (∀ ret_t, αQ_t x_t ret_t o==∗ ∃ ret_s, αQ_s x_s ret_s ∗
            =|n,Ew|={Eo \ Ed,Eo}=> Q x_s x_t ret_s ret_t))) : iProp «Σ»)
      HE $$ Hstep
    iapply Hframed
    iintro Hinner
    iapply uPred_fupd_intro_same
    iintro Hclose'
    iintro %x_s Hα
    imod Hinner $$ Hα with ⟨%x_t, Hαt, Hclose⟩
    iapply own_bupd_intro
    iexists x_t
    isplitl [Hαt]
    · iexact Hαt
    · isplit
      · iintro Hαt'
        ihave Habort := BI.and_elim_l $$ Hclose
        iapply Hclose'
        iapply Habort
        iexact Hαt'
      · iintro %ret_t Hβ
        ihave Hcommit := BI.and_elim_r $$ Hclose
        imod Hcommit $$ Hβ with ⟨%ret_s, Hβs, HΦ⟩
        iapply own_bupd_intro
        iexists ret_s
        isplitl [Hβs]
        · iexact Hβs
        · iapply Hclose'
          iexact HΦ
  · iintro Hstep
    iapply Hstep
    ipure_intro
    intro x hx
    exact hx

/-! ## `atomicUpdate`: greatest fixed point -/

local instance : OFE PUnit.{g+2} := OFE.ofDiscrete _

local instance {A : Type _} [OFE A] (f : PUnit.{g+2} → A) : OFE.NonExpansive f where
  ne {_ x y} _ := OFE.Dist.of_eq (congrArg f (Subsingleton.elim x y))

/-- The pre-functor of `atomicUpdate`. -/
@[rocq_alias cris.atomic_update_pre]
def atomicUpdatePre (n : Nat) (Ew Eo Ei : CoPset)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»)
    (Ψ : PUnit.{g+2} → iProp «Σ») (_ : PUnit.{g+2}) : iProp «Σ» :=
  atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    n Ew Eo Ei αP_s αP_t (Ψ PUnit.unit) αQ_t αQ_s Q

@[rocq_alias cris.atomic_update_pre_mono]
instance atomicUpdatePre_mono (n : Nat) (Ew Eo Ei : CoPset)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ») :
    BIMonoPred
      (atomicUpdatePre (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q) where
  mono_pred_ne := inferInstance
  mono_pred {Ψ1 Ψ2} _ _ := by
    iintro #HΨ
    iintro %u AU
    cases u
    unfold atomicUpdatePre
    iapply (atomic_acc_wand (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo Ei αP_s αP_t (Ψ1 PUnit.unit) (Ψ2 PUnit.unit) αQ_t αQ_s Q Q)
    · isplit
      · iapply HΨ
      · iintro %x_s %x_t %ret_s %ret_t HΦ
        iexact HΦ
    · iexact AU

/-- Coq's local `atomic_update_def`; exposed for porting traceability. -/
@[rocq_alias atomic_update_def]
def atomicUpdateDef (n : Nat) (Ew Eo Ei : CoPset)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ») :
    iProp «Σ» :=
  bi_greatest_fixpoint
    (atomicUpdatePre (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q)
    PUnit.unit

/-- The sealed atomic update predicate. -/
@[rocq_alias cris.atomic_update]
def atomicUpdate (n : Nat) (Ew Eo Ei : CoPset)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ») :
    iProp «Σ» :=
  atomicUpdateDef (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q

@[rocq_alias atomic_update_unseal]
theorem atomicUpdate_unseal (n : Nat) (Ew Eo Ei : CoPset)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ») :
    atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q =
    atomicUpdateDef (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q := by
  rfl

@[rocq_alias cris.aupd_unfold]
theorem aupd_unfold (n : Nat) (Ew Eo Ei : CoPset)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ») :
    atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q ⊣⊢
    atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo Ei αP_s αP_t
        (atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q)
        αQ_t αQ_s Q := by
  conv =>
    lhs
    unfold atomicUpdate
    unfold atomicUpdateDef
    rw [greatest_fixpoint_unfold
      (atomicUpdatePre (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q) (x := PUnit.unit)]
    unfold atomicUpdatePre
  rw [atomicUpdate_unseal (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q]
  unfold atomicUpdateDef
  unfold atomicUpdatePre
  exact .rfl

@[rocq_alias cris.aupd_aacc]
theorem aupd_aacc (n : Nat) (Ew Eo Ei : CoPset)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ») :
    atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q ⊢
    atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo Ei αP_s αP_t
        (atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q)
        αQ_t αQ_s Q :=
  (aupd_unfold (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q).mp

@[rocq_alias cris.atomic_update_mask_weaken]
theorem atomic_update_mask_weaken (n : Nat) (Ew Eo1 Eo2 Ei : CoPset)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»)
    (HE : Eo1 ⊆ Eo2) :
    atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo1 Ei αP_s αP_t αQ_t αQ_s Q ⊢
    atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo2 Ei αP_s αP_t αQ_t αQ_s Q := by
  rw [atomicUpdate_unseal (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    n Ew Eo2 Ei αP_s αP_t αQ_t αQ_s Q]
  unfold atomicUpdateDef
  iintro HAU
  iapply (greatest_fixpoint_coiter
    (F := atomicUpdatePre (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo2 Ei αP_s αP_t αQ_t αQ_s Q)
    (Φ := fun _ : PUnit.{g+2} =>
      atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Eo1 Ei αP_s αP_t αQ_t αQ_s Q))
  · iintro !> %u HAU1
    cases u
    unfold atomicUpdatePre
    iapply (atomic_acc_mask_weaken (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo1 Eo2 Ei αP_s αP_t
      (atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Eo1 Ei αP_s αP_t αQ_t αQ_s Q) αQ_t αQ_s Q HE)
    iapply aupd_aacc
    iexact HAU1
  · iexact HAU

/- This lets proof mode eliminate atomic updates with `imod`, matching Coq's
`elim_mod_aupd` instance. -/
set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.elim_mod_aupd]
instance elim_mod_aupd (n : Nat) (φ : Prop) (Ew Eo Ei E : CoPset)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»)
    (Q1 Q2 : iProp «Σ»)
    [Helim : ∀ R : iProp «Σ»,
      Iris.ProofMode.ElimModal φ false io false
        (iprop(=|n,Ew|={E,Ei}=> R) : iProp «Σ») R Q1 Q2] :
    Iris.ProofMode.ElimModal (φ ∧ Eo ⊆ E) false io false
      (atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q)
      (iprop(∀ x_s, αP_s x_s o==∗ ∃ x_t, αP_t x_t ∗
        ((αP_t x_t =|n,Ew|={Ei,E}=∗
              αP_s x_s ∗
                atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q) ∧
         (∀ ret_t, αQ_t x_t ret_t o==∗ ∃ ret_s, αQ_s x_s ret_s ∗
            =|n,Ew|={Ei,E}=> Q x_s x_t ret_s ret_t))) : iProp «Σ»)
      Q1 Q2 where
  elim_modal := fun hφE => by
    rcases hφE with ⟨hφ, HE⟩
    iintro ⟨HAU, Hcont⟩
    have hElim := (Helim
      (iprop(∀ x_s, αP_s x_s o==∗ ∃ x_t, αP_t x_t ∗
        ((αP_t x_t =|n,Ew|={Ei,E}=∗
              αP_s x_s ∗
                atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q) ∧
         (∀ ret_t, αQ_t x_t ret_t o==∗ ∃ ret_s, αQ_s x_s ret_s ∗
            =|n,Ew|={Ei,E}=> Q x_s x_t ret_s ret_t))) : iProp «Σ»)).elim_modal hφ
    iapply hElim
    isplitl [HAU]
    · ihave HA := aupd_aacc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q $$ HAU
      ihave HB := (atomic_acc_mask_weaken (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Eo E Ei αP_s αP_t
        (atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q) αQ_t αQ_s Q HE) $$ HA
      iunfold atomicAcc at HB
      isimp only [BI.intuitionisticallyIf_false']
      iexact HB
    · iexact Hcont

@[rocq_alias cris.aupd_intro]
theorem aupd_intro (n : Nat) (P P2 : iProp «Σ»)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Ew Eo Ei : CoPset)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»)
    [Absorbing P] [Persistent P]
    (HAU : iprop(P ∧ P2) ⊢
      atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Eo Ei αP_s αP_t P2 αQ_t αQ_s Q) :
    iprop(P ∧ P2) ⊢
      atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q := by
  rw [atomicUpdate_unseal (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q]
  unfold atomicUpdateDef
  iintro ⟨#HP, HP2⟩
  iapply (greatest_fixpoint_coiter
    (F := atomicUpdatePre (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q)
    (Φ := fun _ : PUnit.{g+2} => P2))
  · iintro !> %u HP2'
    cases u
    unfold atomicUpdatePre
    iapply HAU
    isplit
    · iexact HP
    · iexact HP2'
  · iexact HP2

@[rocq_alias cris.aacc_intro]
theorem aacc_intro (n : Nat) (Ew Eo Ei : CoPset)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (P : iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»)
    (HSub : Ei ⊆ Eo) :
    ⊢@{iProp «Σ»} iprop(
      (∀ x_s, αP_s x_s o==∗ ∃ x_t, αP_t x_t ∗
        ((αP_t x_t =|n,Ew|={Eo}=∗ αP_s x_s ∗ P) ∧
         (∀ ret_t, αQ_t x_t ret_t o==∗ ∃ ret_s, αQ_s x_s ret_s ∗
            =|n,Ew|={Eo}=> Q x_s x_t ret_s ret_t))) -∗
      atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Eo Ei αP_s αP_t P αQ_t αQ_s Q) := by
  iintro H
  unfold atomicAcc
  imod (uPred_fupd_intro_subseteq (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    n Ew Eo Ei HSub) with Hclose'
  iapply uPred_fupd_intro_same
  iintro %x_s Hα
  imod H $$ Hα with ⟨%x_t, Hαt, Hclose⟩
  iapply own_bupd_intro
  iexists x_t
  isplitl [Hαt]
  · iexact Hαt
  · isplit
    · iintro Hαt'
      ihave Habort := BI.and_elim_l $$ Hclose
      imod Hclose' with _
      iapply Habort
      iexact Hαt'
    · iintro %ret_t Hβ
      ihave Hcommit := BI.and_elim_r $$ Hclose
      imod Hcommit $$ Hβ with ⟨%ret_s, Hβs, HΦ⟩
      iapply own_bupd_intro
      iexists ret_s
      isplitl [Hβs]
      · iexact Hβs
      · imod Hclose' with _
        iapply HΦ

/- Everything that fancy updates can eliminate without changing, atomic
accessors can eliminate as well.  This forwarding instance is needed once
`atomicAcc` is made opaque. -/
@[rocq_alias cris.elim_modal_acc]
instance elim_modal_acc (p q : Bool) (φ : Prop) (P0 P0' : iProp «Σ»)
    (n : Nat) (Ew Eo Ei : CoPset)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (Pas : iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»)
    [Helim : ∀ QQ : iProp «Σ»,
      Iris.ProofMode.ElimModal φ p io q P0 P0'
        (iprop(=|n,Ew|={Eo,Ei}=> QQ) : iProp «Σ»)
        (iprop(=|n,Ew|={Eo,Ei}=> QQ) : iProp «Σ»)] :
    Iris.ProofMode.ElimModal φ p io q P0 P0'
      (atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Eo Ei αP_s αP_t Pas αQ_t αQ_s Q)
      (atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Eo Ei αP_s αP_t Pas αQ_t αQ_s Q) where
  elim_modal := fun hφ => by
    unfold atomicAcc
    exact (Helim _).elim_modal hφ

set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.elim_acc_aacc]
instance elim_acc_aacc {X : Type _} (n : Nat) (Ew E1 E2 Ei : CoPset)
    (αP' αQ' : X → iProp «Σ») (mγ' : X → Option (iProp «Σ»))
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (Pas : iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ») :
    Iris.ProofMode.ElimAcc (X := X) True
      (fun P => iprop(=|n,Ew|={E1,E2}=> P))
      (fun P => iprop(=|n,Ew|={E2,E1}=> P))
      αP' αQ' mγ'
      (atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew E1 Ei αP_s αP_t Pas αQ_t αQ_s Q)
      (fun x' =>
        atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          n Ew E2 Ei αP_s αP_t
          (iprop(αQ' x' ∗ ((mγ' x').getD emp -∗ Pas)) : iProp «Σ»)
          αQ_t αQ_s
          (fun x_s x_t ret_s ret_t =>
            iprop(αQ' x' ∗
              ((mγ' x').getD emp -∗ Q x_s x_t ret_s ret_t)))) where
  elim_acc := fun _ => by
    unfold Iris.ProofMode.accessor
    unfold atomicAcc
    iintro Hinner Hacc
    let Inner : iProp «Σ» := iprop(∀ x',
      αP' x' -∗
        atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          n Ew E2 Ei αP_s αP_t
          (iprop(αQ' x' ∗ ((mγ' x').getD emp -∗ Pas)) : iProp «Σ»)
          αQ_t αQ_s
          (fun x_s x_t ret_s ret_t =>
            iprop(αQ' x' ∗
              ((mγ' x').getD emp -∗ Q x_s x_t ret_s ret_t))))
    let AccBody : iProp «Σ» := iprop(∃ x',
      αP' x' ∗ (αQ' x' -∗ =|n,Ew|={E2,E1}=> (mγ' x').getD emp))
    let Goal : iProp «Σ» := iprop(∀ x_s, αP_s x_s o==∗ ∃ x_t, αP_t x_t ∗
      ((αP_t x_t =|n,Ew|={Ei,E1}=∗ αP_s x_s ∗ Pas) ∧
       (∀ ret_t, αQ_t x_t ret_t o==∗ ∃ ret_s, αQ_s x_s ret_s ∗
          =|n,Ew|={Ei,E1}=> Q x_s x_t ret_s ret_t)))
    iapply (uPred_fupd_trans (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew E1 E2 Ei Goal)
    iapply (uPred_fupd_mono (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew E1 E2 (iprop(AccBody ∗ Inner) : iProp «Σ»)
      (iprop(=|n,Ew|={E2,Ei}=> Goal) : iProp «Σ»))
    · iintro H
      icases H with ⟨HaccBody, HinnerAll⟩
      icases HaccBody with ⟨%x', Hα', Hclose⟩
      ihave Hinner := HinnerAll $$ %x'
      ihave Hinner := Hinner $$ Hα'
      let Close : iProp «Σ» :=
        iprop(αQ' x' -∗ =|n,Ew|={E2,E1}=> (mγ' x').getD emp)
      let InnerGoal : iProp «Σ» := iprop(∀ x_s, αP_s x_s o==∗ ∃ x_t, αP_t x_t ∗
        ((αP_t x_t =|n,Ew|={Ei,E2}=∗
            αP_s x_s ∗ αQ' x' ∗ ((mγ' x').getD emp -∗ Pas)) ∧
         (∀ ret_t, αQ_t x_t ret_t o==∗ ∃ ret_s, αQ_s x_s ret_s ∗
            =|n,Ew|={Ei,E2}=>
              αQ' x' ∗
                ((mγ' x').getD emp -∗ Q x_s x_t ret_s ret_t))))
      iunfold atomicAcc in Hinner
      iapply (uPred_fupd_mono (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew E2 Ei (iprop(InnerGoal ∗ Close) : iProp «Σ») Goal)
      · iintro H
        icases H with ⟨Hinner, Hclose⟩
        dsimp [InnerGoal, Close] at *
        iintro %x_s Hα
        imod Hinner $$ Hα with ⟨%x_t, Hαt, Hclose'⟩
        iapply own_bupd_intro
        iexists x_t
        isplitl [Hαt]
        · iexact Hαt
        · isplit
          · iintro Hαt'
            ihave Habort := BI.and_elim_l $$ Hclose'
            ihave HabortStep := Habort $$ Hαt'
            iapply (uPred_fupd_trans (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              n Ew Ei E2 E1 (iprop(αP_s x_s ∗ Pas) : iProp «Σ»))
            iapply (uPred_fupd_mono (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              n Ew Ei E2
              (iprop((αP_s x_s ∗ αQ' x' ∗
                ((mγ' x').getD emp -∗ Pas)) ∗ Close) : iProp «Σ»)
              (iprop(=|n,Ew|={E2,E1}=> αP_s x_s ∗ Pas) : iProp «Σ»))
            · iintro H
              icases H with ⟨Hres, Hclose⟩
              icases Hres with ⟨Hαs, Hβ', HPas⟩
              ihave HcloseStep := Hclose $$ Hβ'
              iapply (uPred_fupd_mono (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) n Ew E2 E1
                (iprop((mγ' x').getD emp ∗
                  (αP_s x_s ∗ ((mγ' x').getD emp -∗ Pas))) :
                  iProp «Σ»)
                (iprop(αP_s x_s ∗ Pas) : iProp «Σ»))
              · iintro H
                icases H with ⟨Hγ', Hαs, HPas⟩
                isplitl [Hαs]
                · iexact Hαs
                · iapply HPas
                  iexact Hγ'
              · iapply (uPred_fupd_frame_r (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) n Ew E2 E1 ((mγ' x').getD emp)
                  (iprop(αP_s x_s ∗ ((mγ' x').getD emp -∗ Pas)) :
                    iProp «Σ»))
                isplitl [HcloseStep]
                · iexact HcloseStep
                · isplitl [Hαs]
                  · iexact Hαs
                  · iexact HPas
            · iapply (uPred_fupd_frame_r (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) n Ew Ei E2
                (iprop(αP_s x_s ∗ αQ' x' ∗
                  ((mγ' x').getD emp -∗ Pas)) : iProp «Σ»)
                Close)
              isplitl [HabortStep]
              · iexact HabortStep
              · dsimp [Close]
                iexact Hclose
          · iintro %ret_t Hβ
            ihave Hcommit := BI.and_elim_r $$ Hclose'
            imod Hcommit $$ Hβ with ⟨%ret_s, Hβs, HΦ⟩
            iapply own_bupd_intro
            iexists ret_s
            isplitl [Hβs]
            · iexact Hβs
            · iapply (uPred_fupd_trans (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                n Ew Ei E2 E1 (Q x_s x_t ret_s ret_t))
              iapply (uPred_fupd_mono (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                n Ew Ei E2
                (iprop((αQ' x' ∗
                  ((mγ' x').getD emp -∗ Q x_s x_t ret_s ret_t)) ∗
                  Close) : iProp «Σ»)
                (iprop(=|n,Ew|={E2,E1}=> Q x_s x_t ret_s ret_t) : iProp «Σ»))
              · iintro H
                icases H with ⟨HΦ, Hclose⟩
                icases HΦ with ⟨Hβ', HΦ⟩
                ihave HcloseStep := Hclose $$ Hβ'
                iapply (uPred_fupd_mono (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) n Ew E2 E1
                  (iprop((mγ' x').getD emp ∗
                    ((mγ' x').getD emp -∗ Q x_s x_t ret_s ret_t)) :
                    iProp «Σ»)
                  (Q x_s x_t ret_s ret_t))
                · iintro H
                  icases H with ⟨Hγ', HΦ⟩
                  iapply HΦ
                  iexact Hγ'
                · iapply (uPred_fupd_frame_r (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) n Ew E2 E1 ((mγ' x').getD emp)
                    (iprop((mγ' x').getD emp -∗
                      Q x_s x_t ret_s ret_t) : iProp «Σ»))
                  isplitl [HcloseStep]
                  · iexact HcloseStep
                  · iexact HΦ
              · iapply (uPred_fupd_frame_r (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) n Ew Ei E2
                  (iprop(αQ' x' ∗
                    ((mγ' x').getD emp -∗ Q x_s x_t ret_s ret_t)) :
                    iProp «Σ»)
                  Close)
                isplitl [HΦ]
                · iexact HΦ
                · dsimp [Close]
                  iexact Hclose
      · iapply (uPred_fupd_frame_r (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          n Ew E2 Ei InnerGoal Close)
        isplitl [Hinner]
        · iexact Hinner
        · dsimp [Close]
          iexact Hclose
    · iapply (uPred_fupd_frame_r (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew E1 E2 AccBody Inner)
      isplitl [Hacc]
      · iexact Hacc
      · dsimp [Inner]
        iunfold atomicAcc
        iexact Hinner

/-! ## Target-only accessors

The retry resource `B` comes from the original atomic update's coiteration.
On abort we restore both `Ist` and `B`. -/

section Simple

variable {X : Type (g+2)}

@[rocq_alias cris.atomic_acc_simple]
def atomicAccSimple (n : Nat) (Ew Eo Ei : CoPset) (Ist : iProp «Σ»)
    (P : X → iProp «Σ») (B : iProp «Σ»)
    (Q K : X → Any.t.{g+1} → iProp «Σ») : iProp «Σ» :=
  iprop(=|n,Ew|={Eo,Ei}=>
    (Ist o==∗ ∃ x, P x ∗
      ((P x =|n,Ew|={Ei,Eo}=∗ Ist ∗ B) ∧
       (∀ ret, Q x ret o==∗ =|n,Ew|={Ei,Eo}=> K x ret))))

@[rocq_alias cris.atomic_acc_equiv_simple]
theorem atomic_acc_equiv_simple (n : Nat) (Ew Eo Ei : CoPset) (Ist : iProp «Σ»)
    (P : X → iProp «Σ») (B : iProp «Σ»)
    (Q K : X → Any.t.{g+1} → iProp «Σ») :
    atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo Ei (fun _ : PUnit => Ist) P B Q (fun _ _ => iprop(emp))
      (fun _ x _ ret => K x ret) ⊣⊢
    atomicAccSimple (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew Eo Ei Ist P B Q K := by
  have heq {A B : iProp «Σ»} (h : A ⊣⊢ B) : A = B :=
    UPred.entails_antisymm h.mp h.mpr
  have Hret (R : iProp «Σ») : iprop(∃ _ : Any.t.{g+1}, emp ∗ R) = R := by
    apply heq
    exact ⟨BI.exists_elim fun _ => BI.emp_sep.mp,
      BI.emp_sep.mpr.trans (BI.exists_intro
        (Ψ := fun _ : Any.t.{g+1} => iprop(emp ∗ R)) (Any.upcast PUnit.unit))⟩
  have Hunit (R : iProp «Σ») : iprop(∀ _ : PUnit.{g+3}, R) = R := by
    apply heq
    exact ⟨BI.forall_elim PUnit.unit, BI.forall_intro fun _ => .rfl⟩
  simp only [atomicAcc, atomicAccSimple, Hunit, Hret, BIBase.BiEntails.refl]

syntax:20 "AACC" "<{" term "," "∃∃" ident "," term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "COMM" term "}>" : term

macro_rules
  | `(AACC <{ $Ist:term, ∃∃ $x:ident, $P:term, ABORT $B:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret:ident, $Q:term, COMM $K:term }>) =>
      -- As in the CRIS fancy-update notation, the interpreter parameters
      -- cannot be inferred from the iProp result alone.
      let gammaId := Lean.mkIdent (Lean.Name.mkSimple "Γ")
      let sigmaId := Lean.mkIdent (Lean.Name.mkSimple "Σ")
      let alphaId := Lean.mkIdent (Lean.Name.mkSimple "α")
      let betaId := Lean.mkIdent (Lean.Name.mkSimple "β")
      `(atomicAccSimple (Γ := $gammaId) («Σ» := $sigmaId) (α := $alphaId) (β := $betaId)
        $n $Ew $Eo $Ei iprop($Ist) (fun $x:ident => iprop($P))
        iprop($B) (fun $x:ident $ret:ident => iprop($Q))
        (fun $x:ident $ret:ident => iprop($K)))

end Simple

/-! ## Proof mode -/

/-- The `!>` in `iAaccIntro` uses CRIS's own update modality. -/
instance from_modal_own_bupd (P : iProp «Σ») :
    FromModal io modality_id True (own_bupd P) (own_bupd P) P where
  from_modal := by
    simp [modality_id]
    exact own_bupd_intro P

/-- Split the environment, keeping exactly its spatial hypotheses for retries. -/
@[rocq_alias cris.tac_aupd_intro]
theorem tac_aupd_intro (n : Nat) (Ew Eo Ei : CoPset)
    (αP_s : X_pub_s → iProp «Σ») (αP_t : X_pub_t → iProp «Σ»)
    (αQ_t : X_pub_t → Any.t.{g+1} → iProp «Σ»)
    (αQ_s : X_pub_s → Any.t.{g+1} → iProp «Σ»)
    (Q : X_pub_s → X_pub_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»)
    {e eI eS : iProp «Σ»} (hsplit : e ⊣⊢ eI ∗ eS) (hI : eI ⊢ □ eI)
    (H : e ⊢ atomicAcc (Γ := Γ) (α := α) (β := β)
      n Ew Eo Ei αP_s αP_t eS αQ_t αQ_s Q) :
    e ⊢ atomicUpdate (Γ := Γ) (α := α) (β := β)
      n Ew Eo Ei αP_s αP_t αQ_t αQ_s Q := by
  have h : e ⊣⊢ <pers> eI ∧ eS := calc
    _ ⊣⊢ eI ∗ eS        := hsplit
    _ ⊣⊢ □ eI ∗ eS      := BI.sep_congr_left ⟨hI, BI.intuitionistically_elim⟩
    _ ⊣⊢ <pers> eI ∧ eS := BI.persistently_and_intuitionistically_sep_left.symm
  exact h.mp.trans <| aupd_intro (Γ := Γ) (α := α) (β := β)
    n _ eS αP_s αP_t αQ_t αQ_s Ew Eo Ei Q (h.mpr.trans H)

public meta section
open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic

/-- Introduce an atomic update with its spatial context as the abort condition. -/
elab "iAuIntro" : tactic => do
  ProofModeM.runTactic `iAuIntro fun mvar { e, hyps, goal, .. } => do
    let goal := (← instantiateMVars goal).consumeMData
    -- Coq: | |- envs_entails (Envs ?Γp ?Γs _) (atomic_update ... ?Q) =>
    let_expr atomicUpdate Γ «Σ» α β hs hi Xs Xt n Ew Eo Ei Ps Pt Qt Qs Q := goal
      | throwIPMError "goal is not an atomic update"
    let ⟨eI, eS, pfSplit, pfInt⟩ := hyps.splitIntuitionisticSpatial
    let us := goal.getAppFn.constLevels!
    let acc := mkAppN (mkConst ``atomicAcc us)
      #[Γ, «Σ», α, β, hs, hi, Xs, Xt, n, Ew, Eo, Ei, Ps, Pt, eS, Qt, Qs, Q]
    let h ← addBIGoal hyps acc
    mvar.assign <| mkAppN (mkConst ``tac_aupd_intro us)
      (goal.getAppArgs ++ (#[e, eI, eS, pfSplit, pfInt, h] : Array Expr))

/-- Apply the accessor rule, introduce the source state and frame the selection. -/
elab "iAaccIntro " pats:(colGt ppSpace introPat)+ " with " "[" sels:selPat* "]" : tactic => do
  focus do
    let (g, ig) ← startProofMode (← getMainGoal)
    replaceMainGoal [g]
    -- Coq: | |- envs_entails _ (@atomic_acc ... ?Q) =>
    -- The lazymatch commits here: an introduction or framing failure propagates.
    let_expr atomicAcc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := (← instantiateMVars ig.goal).consumeMData
      -- Coq: | _ => fail "iAAccIntro: Goal is not an atomic accessor"
      | throwError "iAAccIntro: Goal is not an atomic accessor"
    evalTactic (← `(tactic| iapply aacc_intro))
    let [mask, body] ← getUnsolvedGoals
      | throwError "iAaccIntro: unexpected subgoals of aacc_intro"
    let rest ← evalTacticAt (← `(tactic| try solve_ndisj)) mask
    setGoals [body]
    evalTactic (← `(tactic| iintro $pats:introPat*))
    unless sels.isEmpty do
      evalTactic (← `(tactic| iframe $sels:selPat*))
    setGoals (rest ++ (← getUnsolvedGoals))

macro "iAaccIntro" " with " "[" sels:selPat* "]" : tactic =>
  `(tactic| iAaccIntro %_ _ !> with [$sels:selPat*])

end

/-! ## Notation: atomic updates -/

syntax:20 "AU" "<{" "∀∀" ident "," term "," "∃∃" ident "," term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "∃∃" ident "," term "," "COMM" term "}>" : term
syntax:20 "AU" "<{" "∀∀" ident "," term "," "∃∃" ident "," term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "COMM" term "}>" : term
syntax:20 "AU" "<{" "∀∀" ident "," term "," "∃∃" ident "," term "}>" "@"
  term "," term "," term "," term "<{" term "," "∃∃" ident "," term "," "COMM" term "}>" : term
syntax:20 "AU" "<{" "∀∀" ident "," term "," "∃∃" ident "," term "}>" "@"
  term "," term "," term "," term "<{" term "," "COMM" term "}>" : term
syntax:20 "AU" "<{" "∀∀" ident "," term "," term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "∃∃" ident "," term "," "COMM" term "}>" : term
syntax:20 "AU" "<{" "∀∀" ident "," term "," term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "COMM" term "}>" : term
syntax:20 "AU" "<{" "∀∀" ident "," term "," term "}>" "@"
  term "," term "," term "," term "<{" term "," "∃∃" ident "," term "," "COMM" term "}>" : term
syntax:20 "AU" "<{" "∀∀" ident "," term "," term "}>" "@"
  term "," term "," term "," term "<{" term "," "COMM" term "}>" : term
syntax:20 "AU" "<{" "∃∃" ident "," term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "∃∃" ident "," term "," "COMM" term "}>" : term
syntax:20 "AU" "<{" "∃∃" ident "," term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "COMM" term "}>" : term
syntax:20 "AU" "<{" "∃∃" ident "," term "}>" "@"
  term "," term "," term "," term "<{" term "," "∃∃" ident "," term "," "COMM" term "}>" : term
syntax:20 "AU" "<{" "∃∃" ident "," term "}>" "@"
  term "," term "," term "," term "<{" term "," "COMM" term "}>" : term
syntax:20 "AU" "<{" term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "∃∃" ident "," term "," "COMM" term "}>" : term
syntax:20 "AU" "<{" term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "COMM" term "}>" : term
syntax:20 "AU" "<{" term "}>" "@"
  term "," term "," term "," term "<{" term "," "∃∃" ident "," term "," "COMM" term "}>" : term
syntax:20 "AU" "<{" term "}>" "@"
  term "," term "," term "," term "<{" term "," "COMM" term "}>" : term

macro_rules
  | `(AU <{ ∀∀ $x_s:ident, $αP_s:term, ∃∃ $x_t:ident, $αP_t:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret_t:ident, $αQ_t:term, ∃∃ $ret_s:ident, $αQ_s:term, COMM $Q:term }>) =>
      `(atomicUpdate $n $Ew $Eo $Ei
        (fun $x_s:ident => iprop($αP_s))
        (fun $x_t:ident => iprop($αP_t))
        (fun $x_t:ident $ret_t:ident => iprop($αQ_t))
        (fun $x_s:ident $ret_s:ident => iprop($αQ_s))
        (fun $x_s:ident $x_t:ident $ret_s:ident $ret_t:ident => iprop($Q)))
  | `(AU <{ ∀∀ $x_s:ident, $αP_s:term, ∃∃ $x_t:ident, $αP_t:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret_t:ident, $αQ_t:term, COMM $Q:term }>) =>
      `(atomicUpdate $n $Ew $Eo $Ei
        (fun $x_s:ident => iprop($αP_s))
        (fun $x_t:ident => iprop($αP_t))
        (fun $x_t:ident $ret_t:ident => iprop($αQ_t))
        (fun $x_s:ident _ => iprop(emp))
        (fun $x_s:ident $x_t:ident _ $ret_t:ident => iprop($Q)))
  | `(AU <{ ∀∀ $x_s:ident, $αP_s:term, ∃∃ $x_t:ident, $αP_t:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ $αQ_t:term, ∃∃ $ret_s:ident, $αQ_s:term, COMM $Q:term }>) =>
      `(atomicUpdate $n $Ew $Eo $Ei
        (fun $x_s:ident => iprop($αP_s))
        (fun $x_t:ident => iprop($αP_t))
        (fun $x_t:ident _ => iprop($αQ_t))
        (fun $x_s:ident $ret_s:ident => iprop($αQ_s))
        (fun $x_s:ident $x_t:ident $ret_s:ident _ => iprop($Q)))
  | `(AU <{ ∀∀ $x_s:ident, $αP_s:term, ∃∃ $x_t:ident, $αP_t:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ $αQ_t:term, COMM $Q:term }>) =>
      `(atomicUpdate $n $Ew $Eo $Ei
        (fun $x_s:ident => iprop($αP_s))
        (fun $x_t:ident => iprop($αP_t))
        (fun $x_t:ident _ => iprop($αQ_t))
        (fun $x_s:ident _ => iprop(emp))
        (fun $x_s:ident $x_t:ident _ _ => iprop($Q)))
  | `(AU <{ ∀∀ $x_s:ident, $αP_s:term, $αP_t:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret_t:ident, $αQ_t:term, ∃∃ $ret_s:ident, $αQ_s:term, COMM $Q:term }>) =>
      `(atomicUpdate $n $Ew $Eo $Ei
        (fun $x_s:ident => iprop($αP_s))
        (fun _ => iprop($αP_t))
        (fun _ $ret_t:ident => iprop($αQ_t))
        (fun $x_s:ident $ret_s:ident => iprop($αQ_s))
        (fun $x_s:ident _ $ret_s:ident $ret_t:ident => iprop($Q)))
  | `(AU <{ ∀∀ $x_s:ident, $αP_s:term, $αP_t:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret_t:ident, $αQ_t:term, COMM $Q:term }>) =>
      `(atomicUpdate $n $Ew $Eo $Ei
        (fun $x_s:ident => iprop($αP_s))
        (fun _ => iprop($αP_t))
        (fun _ $ret_t:ident => iprop($αQ_t))
        (fun $x_s:ident _ => iprop(emp))
        (fun $x_s:ident _ _ $ret_t:ident => iprop($Q)))
  | `(AU <{ ∀∀ $x_s:ident, $αP_s:term, $αP_t:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ $αQ_t:term, ∃∃ $ret_s:ident, $αQ_s:term, COMM $Q:term }>) =>
      `(atomicUpdate $n $Ew $Eo $Ei
        (fun $x_s:ident => iprop($αP_s))
        (fun _ => iprop($αP_t))
        (fun _ _ => iprop($αQ_t))
        (fun $x_s:ident $ret_s:ident => iprop($αQ_s))
        (fun $x_s:ident _ $ret_s:ident _ => iprop($Q)))
  | `(AU <{ ∀∀ $x_s:ident, $αP_s:term, $αP_t:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ $αQ_t:term, COMM $Q:term }>) =>
      `(atomicUpdate $n $Ew $Eo $Ei
        (fun $x_s:ident => iprop($αP_s))
        (fun _ => iprop($αP_t))
        (fun _ _ => iprop($αQ_t))
        (fun $x_s:ident _ => iprop(emp))
        (fun $x_s:ident _ _ _ => iprop($Q)))
  | `(AU <{ ∃∃ $x_t:ident, $αP_t:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret_t:ident, $αQ_t:term, ∃∃ $ret_s:ident, $αQ_s:term, COMM $Q:term }>) =>
      `(atomicUpdate $n $Ew $Eo $Ei
        (fun _ : PUnit => iprop(emp))
        (fun $x_t:ident => iprop($αP_t))
        (fun $x_t:ident $ret_t:ident => iprop($αQ_t))
        (fun _ $ret_s:ident => iprop($αQ_s))
        (fun _ $x_t:ident $ret_s:ident $ret_t:ident => iprop($Q)))
  | `(AU <{ ∃∃ $x_t:ident, $αP_t:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret_t:ident, $αQ_t:term, COMM $Q:term }>) =>
      `(atomicUpdate $n $Ew $Eo $Ei
        (fun _ : PUnit => iprop(emp))
        (fun $x_t:ident => iprop($αP_t))
        (fun $x_t:ident $ret_t:ident => iprop($αQ_t))
        (fun _ _ => iprop(emp))
        (fun _ $x_t:ident _ $ret_t:ident => iprop($Q)))
  | `(AU <{ ∃∃ $x_t:ident, $αP_t:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ $αQ_t:term, ∃∃ $ret_s:ident, $αQ_s:term, COMM $Q:term }>) =>
      `(atomicUpdate $n $Ew $Eo $Ei
        (fun _ : PUnit => iprop(emp))
        (fun $x_t:ident => iprop($αP_t))
        (fun $x_t:ident _ => iprop($αQ_t))
        (fun _ $ret_s:ident => iprop($αQ_s))
        (fun _ $x_t:ident $ret_s:ident _ => iprop($Q)))
  | `(AU <{ ∃∃ $x_t:ident, $αP_t:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ $αQ_t:term, COMM $Q:term }>) =>
      `(atomicUpdate $n $Ew $Eo $Ei
        (fun _ : PUnit => iprop(emp))
        (fun $x_t:ident => iprop($αP_t))
        (fun $x_t:ident _ => iprop($αQ_t))
        (fun _ _ => iprop(emp))
        (fun _ $x_t:ident _ _ => iprop($Q)))
  | `(AU <{ $αP_t:term }> @ $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret_t:ident, $αQ_t:term, ∃∃ $ret_s:ident, $αQ_s:term, COMM $Q:term }>) =>
      `(atomicUpdate $n $Ew $Eo $Ei
        (fun _ : PUnit => iprop(emp))
        (fun _ => iprop($αP_t))
        (fun _ $ret_t:ident => iprop($αQ_t))
        (fun _ $ret_s:ident => iprop($αQ_s))
        (fun _ _ $ret_s:ident $ret_t:ident => iprop($Q)))
  | `(AU <{ $αP_t:term }> @ $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret_t:ident, $αQ_t:term, COMM $Q:term }>) =>
      `(atomicUpdate $n $Ew $Eo $Ei
        (fun _ : PUnit => iprop(emp))
        (fun _ => iprop($αP_t))
        (fun _ $ret_t:ident => iprop($αQ_t))
        (fun _ _ => iprop(emp))
        (fun _ _ _ $ret_t:ident => iprop($Q)))
  | `(AU <{ $αP_t:term }> @ $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ $αQ_t:term, ∃∃ $ret_s:ident, $αQ_s:term, COMM $Q:term }>) =>
      `(atomicUpdate $n $Ew $Eo $Ei
        (fun _ : PUnit => iprop(emp))
        (fun _ => iprop($αP_t))
        (fun _ _ => iprop($αQ_t))
        (fun _ $ret_s:ident => iprop($αQ_s))
        (fun _ _ $ret_s:ident _ => iprop($Q)))
  | `(AU <{ $αP_t:term }> @ $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ $αQ_t:term, COMM $Q:term }>) =>
      `(atomicUpdate $n $Ew $Eo $Ei
        (fun _ : PUnit => iprop(emp))
        (fun _ => iprop($αP_t))
        (fun _ _ => iprop($αQ_t))
        (fun _ _ => iprop(emp))
        (fun _ _ _ _ => iprop($Q)))

/-! ## Notation: atomic accessors -/

syntax:20 "AACC" "<{" "∀∀" ident "," term "," "∃∃" ident "," term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "∃∃" ident "," term "," "COMM" term "}>" : term
syntax:20 "AACC" "<{" "∀∀" ident "," term "," "∃∃" ident "," term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "COMM" term "}>" : term
syntax:20 "AACC" "<{" "∀∀" ident "," term "," "∃∃" ident "," term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" term "," "∃∃" ident "," term "," "COMM" term "}>" : term
syntax:20 "AACC" "<{" "∀∀" ident "," term "," "∃∃" ident "," term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" term "," "COMM" term "}>" : term
syntax:20 "AACC" "<{" "∀∀" ident "," term "," term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "∃∃" ident "," term "," "COMM" term "}>" : term
syntax:20 "AACC" "<{" "∀∀" ident "," term "," term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "COMM" term "}>" : term
syntax:20 "AACC" "<{" "∀∀" ident "," term "," term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" term "," "∃∃" ident "," term "," "COMM" term "}>" : term
syntax:20 "AACC" "<{" "∀∀" ident "," term "," term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" term "," "COMM" term "}>" : term
syntax:20 "AACC" "<{" "∃∃" ident "," term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "∃∃" ident "," term "," "COMM" term "}>" : term
syntax:20 "AACC" "<{" "∃∃" ident "," term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "COMM" term "}>" : term
syntax:20 "AACC" "<{" "∃∃" ident "," term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" term "," "∃∃" ident "," term "," "COMM" term "}>" : term
syntax:20 "AACC" "<{" "∃∃" ident "," term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" term "," "COMM" term "}>" : term
syntax:20 "AACC" "<{" term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "∃∃" ident "," term "," "COMM" term "}>" : term
syntax:20 "AACC" "<{" term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" "∀∀" ident "," term "," "COMM" term "}>" : term
syntax:20 "AACC" "<{" term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" term "," "∃∃" ident "," term "," "COMM" term "}>" : term
syntax:20 "AACC" "<{" term "," "ABORT" term "}>" "@"
  term "," term "," term "," term "<{" term "," "COMM" term "}>" : term

macro_rules
  | `(AACC <{ ∀∀ $x_s:ident, $αP_s:term, ∃∃ $x_t:ident, $αP_t:term, ABORT $P:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret_t:ident, $αQ_t:term, ∃∃ $ret_s:ident, $αQ_s:term, COMM $Q:term }>) =>
      `(atomicAcc $n $Ew $Eo $Ei
        (fun $x_s:ident => iprop($αP_s)) (fun $x_t:ident => iprop($αP_t)) iprop($P)
        (fun $x_t:ident $ret_t:ident => iprop($αQ_t))
        (fun $x_s:ident $ret_s:ident => iprop($αQ_s))
        (fun $x_s:ident $x_t:ident $ret_s:ident $ret_t:ident => iprop($Q)))
  | `(AACC <{ ∀∀ $x_s:ident, $αP_s:term, ∃∃ $x_t:ident, $αP_t:term, ABORT $P:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret_t:ident, $αQ_t:term, COMM $Q:term }>) =>
      `(atomicAcc $n $Ew $Eo $Ei
        (fun $x_s:ident => iprop($αP_s)) (fun $x_t:ident => iprop($αP_t)) iprop($P)
        (fun $x_t:ident $ret_t:ident => iprop($αQ_t))
        (fun $x_s:ident _ => iprop(emp))
        (fun $x_s:ident $x_t:ident _ $ret_t:ident => iprop($Q)))
  | `(AACC <{ ∀∀ $x_s:ident, $αP_s:term, ∃∃ $x_t:ident, $αP_t:term, ABORT $P:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ $αQ_t:term, ∃∃ $ret_s:ident, $αQ_s:term, COMM $Q:term }>) =>
      `(atomicAcc $n $Ew $Eo $Ei
        (fun $x_s:ident => iprop($αP_s)) (fun $x_t:ident => iprop($αP_t)) iprop($P)
        (fun $x_t:ident _ => iprop($αQ_t))
        (fun $x_s:ident $ret_s:ident => iprop($αQ_s))
        (fun $x_s:ident $x_t:ident $ret_s:ident _ => iprop($Q)))
  | `(AACC <{ ∀∀ $x_s:ident, $αP_s:term, ∃∃ $x_t:ident, $αP_t:term, ABORT $P:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ $αQ_t:term, COMM $Q:term }>) =>
      `(atomicAcc $n $Ew $Eo $Ei
        (fun $x_s:ident => iprop($αP_s)) (fun $x_t:ident => iprop($αP_t)) iprop($P)
        (fun $x_t:ident _ => iprop($αQ_t))
        (fun $x_s:ident _ => iprop(emp))
        (fun $x_s:ident $x_t:ident _ _ => iprop($Q)))
  | `(AACC <{ ∀∀ $x_s:ident, $αP_s:term, $αP_t:term, ABORT $P:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret_t:ident, $αQ_t:term, ∃∃ $ret_s:ident, $αQ_s:term, COMM $Q:term }>) =>
      `(atomicAcc $n $Ew $Eo $Ei
        (fun $x_s:ident => iprop($αP_s)) (fun _ => iprop($αP_t)) iprop($P)
        (fun _ $ret_t:ident => iprop($αQ_t))
        (fun $x_s:ident $ret_s:ident => iprop($αQ_s))
        (fun $x_s:ident _ $ret_s:ident $ret_t:ident => iprop($Q)))
  | `(AACC <{ ∀∀ $x_s:ident, $αP_s:term, $αP_t:term, ABORT $P:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret_t:ident, $αQ_t:term, COMM $Q:term }>) =>
      `(atomicAcc $n $Ew $Eo $Ei
        (fun $x_s:ident => iprop($αP_s)) (fun _ => iprop($αP_t)) iprop($P)
        (fun _ $ret_t:ident => iprop($αQ_t))
        (fun $x_s:ident _ => iprop(emp))
        (fun $x_s:ident _ _ $ret_t:ident => iprop($Q)))
  | `(AACC <{ ∀∀ $x_s:ident, $αP_s:term, $αP_t:term, ABORT $P:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ $αQ_t:term, ∃∃ $ret_s:ident, $αQ_s:term, COMM $Q:term }>) =>
      `(atomicAcc $n $Ew $Eo $Ei
        (fun $x_s:ident => iprop($αP_s)) (fun _ => iprop($αP_t)) iprop($P)
        (fun _ _ => iprop($αQ_t))
        (fun $x_s:ident $ret_s:ident => iprop($αQ_s))
        (fun $x_s:ident _ $ret_s:ident _ => iprop($Q)))
  | `(AACC <{ ∀∀ $x_s:ident, $αP_s:term, $αP_t:term, ABORT $P:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ $αQ_t:term, COMM $Q:term }>) =>
      `(atomicAcc $n $Ew $Eo $Ei
        (fun $x_s:ident => iprop($αP_s)) (fun _ => iprop($αP_t)) iprop($P)
        (fun _ _ => iprop($αQ_t))
        (fun $x_s:ident _ => iprop(emp))
        (fun $x_s:ident _ _ _ => iprop($Q)))
  | `(AACC <{ ∃∃ $x_t:ident, $αP_t:term, ABORT $P:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret_t:ident, $αQ_t:term, ∃∃ $ret_s:ident, $αQ_s:term, COMM $Q:term }>) =>
      `(atomicAcc $n $Ew $Eo $Ei
        (fun _ : PUnit => iprop(emp)) (fun $x_t:ident => iprop($αP_t)) iprop($P)
        (fun $x_t:ident $ret_t:ident => iprop($αQ_t))
        (fun _ $ret_s:ident => iprop($αQ_s))
        (fun _ $x_t:ident $ret_s:ident $ret_t:ident => iprop($Q)))
  | `(AACC <{ ∃∃ $x_t:ident, $αP_t:term, ABORT $P:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret_t:ident, $αQ_t:term, COMM $Q:term }>) =>
      `(atomicAcc $n $Ew $Eo $Ei
        (fun _ : PUnit => iprop(emp)) (fun $x_t:ident => iprop($αP_t)) iprop($P)
        (fun $x_t:ident $ret_t:ident => iprop($αQ_t))
        (fun _ _ => iprop(emp))
        (fun _ $x_t:ident _ $ret_t:ident => iprop($Q)))
  | `(AACC <{ ∃∃ $x_t:ident, $αP_t:term, ABORT $P:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ $αQ_t:term, ∃∃ $ret_s:ident, $αQ_s:term, COMM $Q:term }>) =>
      `(atomicAcc $n $Ew $Eo $Ei
        (fun _ : PUnit => iprop(emp)) (fun $x_t:ident => iprop($αP_t)) iprop($P)
        (fun $x_t:ident _ => iprop($αQ_t))
        (fun _ $ret_s:ident => iprop($αQ_s))
        (fun _ $x_t:ident $ret_s:ident _ => iprop($Q)))
  | `(AACC <{ ∃∃ $x_t:ident, $αP_t:term, ABORT $P:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ $αQ_t:term, COMM $Q:term }>) =>
      `(atomicAcc $n $Ew $Eo $Ei
        (fun _ : PUnit => iprop(emp)) (fun $x_t:ident => iprop($αP_t)) iprop($P)
        (fun $x_t:ident _ => iprop($αQ_t))
        (fun _ _ => iprop(emp))
        (fun _ $x_t:ident _ _ => iprop($Q)))
  | `(AACC <{ $αP_t:term, ABORT $P:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret_t:ident, $αQ_t:term, ∃∃ $ret_s:ident, $αQ_s:term, COMM $Q:term }>) =>
      `(atomicAcc $n $Ew $Eo $Ei
        (fun _ : PUnit => iprop(emp)) (fun _ => iprop($αP_t)) iprop($P)
        (fun _ $ret_t:ident => iprop($αQ_t))
        (fun _ $ret_s:ident => iprop($αQ_s))
        (fun _ _ $ret_s:ident $ret_t:ident => iprop($Q)))
  | `(AACC <{ $αP_t:term, ABORT $P:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ ∀∀ $ret_t:ident, $αQ_t:term, COMM $Q:term }>) =>
      `(atomicAcc $n $Ew $Eo $Ei
        (fun _ : PUnit => iprop(emp)) (fun _ => iprop($αP_t)) iprop($P)
        (fun _ $ret_t:ident => iprop($αQ_t))
        (fun _ _ => iprop(emp))
        (fun _ _ _ $ret_t:ident => iprop($Q)))
  | `(AACC <{ $αP_t:term, ABORT $P:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ $αQ_t:term, ∃∃ $ret_s:ident, $αQ_s:term, COMM $Q:term }>) =>
      `(atomicAcc $n $Ew $Eo $Ei
        (fun _ : PUnit => iprop(emp)) (fun _ => iprop($αP_t)) iprop($P)
        (fun _ _ => iprop($αQ_t))
        (fun _ $ret_s:ident => iprop($αQ_s))
        (fun _ _ $ret_s:ident _ => iprop($Q)))
  | `(AACC <{ $αP_t:term, ABORT $P:term }> @
        $n:term, $Ew:term, $Eo:term, $Ei:term
        <{ $αQ_t:term, COMM $Q:term }>) =>
      `(atomicAcc $n $Ew $Eo $Ei
        (fun _ : PUnit => iprop(emp)) (fun _ => iprop($αP_t)) iprop($P)
        (fun _ _ => iprop($αQ_t))
        (fun _ _ => iprop(emp))
        (fun _ _ _ _ => iprop($Q)))

attribute [irreducible] atomicAcc atomicUpdate atomicAccSimple

end

end CRIS
