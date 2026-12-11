/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.CMRA
public import CRIS.IrisCompat.Algebra.Functions
public import CRIS.IrisCompat.Algebra.Frac
public import CRIS.IrisCompat.Algebra.QpFrac
public import CRIS.IrisCompat.Algebra.Lib.DFracAgree
public import CRIS.IrisCompat.Algebra.DFrac
public import CRIS.IrisCompat.Algebra.Updates
public import CRIS.Lib.SAT
public import CRIS.IrisSystem.IProp
public import CRIS.IrisSystem.Own
public import CRIS.IrisSystem.SProp
public import CRIS.IrisSystem.BaseLogic.Bi
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Saved propositions / saved predicates (CRIS port)

Lean port of `theories/iris_system/lib/saved_prop.v`.  The Coq file
defines two assertions:
* `saved_prop_own γ dq P` records agreement on a stored level-`n`
  syntactic proposition `P : GTerm.t n` with discardable-fraction `dq`.
* `saved_pred_own γ dq F` records agreement on a stored level-`n`
  syntactic predicate `F : A → GTerm.t n` with discardable-fraction `dq`.

Both are built on `discrete_fun (λ n, optionUR (dfracR_agreeR (GTerm.t n)))`.

This file ports the resource-algebra layer, the typeclass scaffolding,
the basic-assertion lemmas (`saved_prop_alloc`, `saved_prop_valid_2`,
`saved_prop_update`, `saved_prop_persist`) plus their `_pred_` analogues,
and the syntactic SAT/GAT wiring.

**Note:** The fractional carrier matches the Coq baseline: `Qp` (positive
rationals), wired through the `UFraction` typeclass.

-/

namespace CRIS

open Iris hiding Qp DFrac Agree
open Iris.Discrete Iris.Std BI Iris.Discrete.CMRA Iris.ProofMode

noncomputable section

/-- The CMRA we need: `discrete_funR (λ n, optionUR (dfracR_agreeR (GTerm.t α n)))`. -/
@[reducible, rocq_alias savedPropR]
def savedPropR (α : GAT.t) : Type :=
  Discrete.DiscreteFun (B := fun n : level => Option (DFracAgree.DFracAgreeR Qp (GTerm.t α n)))

/-- `savedPropG Σ α` provides an `inG savedPropR Σ`. -/
@[rocq_alias savedPropG]
class savedPropG («Σ» : GRA) (α : GAT.t) where
  saved_prop_inG : inG (savedPropR α) «Σ»

attribute [reducible, instance] savedPropG.saved_prop_inG

/-- The pre-allocated GRA singleton for `saved_prop`. -/
@[reducible, rocq_alias «savedPropΣ»]
def «savedPropΣ» (α : GAT.t) : GRA where
  len := 1
  lookup _ := ⟨savedPropR α, inferInstance⟩

@[rocq_alias «subG_savedPropΓ»]
noncomputable instance «subG_savedPropΓ» («Σ» : GRA) (α : GAT.t)
    [h : subG («savedPropΣ» α) «Σ»] : savedPropG «Σ» α where
  saved_prop_inG := by
    obtain ⟨j, hd⟩ := h.subG_in 0
    refine { inG_id := j, inG_prf := ?_, inG_heq := ?_ }
    · exact (congrArg DRA.RA hd).symm
    · have hcmra : ∀ {d d' : DRA}, d = d' → HEq d.cmra d'.cmra := by
        intros d d' h; cases h; rfl
      exact (hcmra hd).symm

/-- The `saved_prop` assertion: own a singleton at level `n` with content
`some (mk dq x)`. -/
@[rocq_alias cris.saved_prop_own]
def saved_prop_own {«Σ» : GRA} {α : GAT.t} [savedPropG «Σ» α]
    (γ : GName) (dq : DFrac Qp) {n : level} (x : GTerm.t α n) : iProp «Σ» :=
  own γ (discreteFunSingleton
    (β := fun n => Option (DFracAgree.DFracAgreeR Qp (GTerm.t α n)))
    n (some (DFracAgree.mk dq x)))

section saved_prop_lemmas

variable {«Σ» : GRA} {α : GAT.t} [savedPropG «Σ» α]

/-- Saved-proposition allocation. -/
@[rocq_alias cris.saved_prop_alloc]
theorem saved_prop_alloc {n : level} (x : GTerm.t α n) (dq : DFrac Qp) (Hv : ✓ dq) :
    ⊢@{iProp «Σ»} o=> ∃ γ : GName, saved_prop_own γ dq x := by
  unfold saved_prop_own
  iapply own_alloc
  -- Validity of the singleton: ✓ singleton iff ✓ value, and ✓ Some(mk dq x) iff ✓ (dq, agree x).
  rw [discreteFunSingletonValid]
  show DFrac.valid dq ∧ ✓ Agree.toAgree x
  exact ⟨Hv, Iris.Agree.toAgree_valid⟩

/-- Sep-form: agreement after combining two saved-prop ownerships. -/
theorem saved_prop_valid_2_sep (γ : GName) (dq₁ dq₂ : DFrac Qp) {n : level}
    (P Q : GTerm.t α n) :
    (iprop(saved_prop_own γ dq₁ P ∗ saved_prop_own γ dq₂ Q : iProp «Σ»)) ⊢
      iprop(⌜✓ (dq₁ • dq₂) ∧ P = Q⌝ : iProp «Σ») := by
  unfold saved_prop_own
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») γ
      (discreteFunSingleton
        (β := fun n => Option (DFracAgree.DFracAgreeR Qp (GTerm.t α n)))
        n (some (DFracAgree.mk dq₁ P)))
      (discreteFunSingleton
        (β := fun n => Option (DFracAgree.DFracAgreeR Qp (GTerm.t α n)))
        n (some (DFracAgree.mk dq₂ Q)))) ?_
  apply pure_mono
  intro hv
  rw [discreteFunSingletonOp, discreteFunSingletonValid] at hv
  have hv' : ✓ (DFracAgree.mk dq₁ P • DFracAgree.mk dq₂ Q) := hv
  exact (DFracAgree.op_valid_L dq₁ P dq₂ Q).mp hv'

/-- Combining two saved-prop ownerships yields agreement plus combined-fraction validity. -/
@[rocq_alias cris.saved_prop_valid_2]
theorem saved_prop_valid_2 (γ : GName) (dq₁ dq₂ : DFrac Qp) {n : level}
    (P Q : GTerm.t α n) :
    ⊢@{iProp «Σ»} iprop(saved_prop_own γ dq₁ P -∗ saved_prop_own γ dq₂ Q -∗
      ⌜✓ (dq₁ • dq₂) ∧ P = Q⌝) := by
  iintro H1 H2
  iapply (saved_prop_valid_2_sep γ dq₁ dq₂ P Q)
  isplitl [H1]
  · iexact H1
  · iexact H2

/-- Update a fully-owned saved-proposition to a new value (BI ⊢ form). -/
theorem saved_prop_update_BI {n : level} (y : GTerm.t α n) (γ : GName) (x : GTerm.t α n) :
    (saved_prop_own («Σ» := «Σ») γ (DFrac.own (1 : Qp)) x : iProp «Σ») ⊢
      iprop(|==> saved_prop_own γ (DFrac.own (1 : Qp)) y) := by
  unfold saved_prop_own
  apply own_update («Σ» := «Σ») γ
  apply discreteFunSingletonUpdate
  apply Iris.Discrete.Update.option
  -- Update mk (own 1) x ~~>₀ mk (own 1) y, via Exclusive.
  exact Discrete.Update.exclusive
    (show (✓ DFracAgree.mk (Discrete.DFrac.own (1 : Qp)) y) from ⟨Discrete.DFrac.valid_own_one, Iris.Agree.toAgree_valid⟩)

/-- Update a fully-owned saved-proposition to a new value. -/
@[rocq_alias cris.saved_prop_update]
theorem saved_prop_update {n : level} (y : GTerm.t α n) (γ : GName) (x : GTerm.t α n) :
    ⊢@{iProp «Σ»} iprop(saved_prop_own γ (DFrac.own (1 : Qp)) x ==∗
                         saved_prop_own γ (DFrac.own (1 : Qp)) y) := by
  iintro H
  iapply (saved_prop_update_BI y γ x)
  iexact H

/-- Persist a saved-proposition (move from any DFrac to discarded) (BI ⊢ form). -/
theorem saved_prop_persist_BI (γ : GName) (dq : DFrac Qp) {n : level}
    (v : GTerm.t α n) :
    (saved_prop_own («Σ» := «Σ») γ dq v : iProp «Σ») ⊢
      iprop(|==> saved_prop_own γ DFrac.discard v) := by
  unfold saved_prop_own
  apply own_update («Σ» := «Σ») γ
  apply discreteFunSingletonUpdate
  apply Iris.Discrete.Update.option
  exact DFracAgree.persist

/-- Persist a saved-proposition. -/
@[rocq_alias cris.saved_prop_persist]
theorem saved_prop_persist (γ : GName) (dq : DFrac Qp) {n : level}
    (v : GTerm.t α n) :
    ⊢@{iProp «Σ»} iprop(saved_prop_own γ dq v ==∗ saved_prop_own γ DFrac.discard v) := by
  iintro H
  iapply (saved_prop_persist_BI γ dq v)
  iexact H

/-- `Persistent (saved_prop_own γ DFrac.discard x)`. -/
@[rocq_alias saved_prop_own_persistent]
instance saved_prop_own_persistent (γ : GName) {n : level} (x : GTerm.t α n) :
    Iris.BI.Persistent (saved_prop_own («Σ» := «Σ») γ DFrac.discard x) := by
  unfold saved_prop_own
  have _ : CoreId (discreteFunSingleton
              (β := fun n => Option (DFracAgree.DFracAgreeR Qp (GTerm.t α n)))
              n (some (DFracAgree.mk DFrac.discard x))) :=
    discreteFunSingleton_core_id n _
  exact own_core_persistent γ _

end saved_prop_lemmas

/-! ## Saved predicates -/

/-- The CMRA for saved-predicates: `discrete_funR (λ n, optionUR (dfracR_agreeR (A → GTerm.t α n)))`. -/
@[reducible, rocq_alias savedPredR]
def savedPredR (A : Type _) (α : GAT.t) : Type :=
  Discrete.DiscreteFun (B := fun n : level => Option (DFracAgree.DFracAgreeR Qp (A → GTerm.t α n)))

/-- `savedPredG Σ A α` provides an `inG savedPredR Σ`. -/
@[rocq_alias savedPredG]
class savedPredG («Σ» : GRA) (A : Type _) (α : GAT.t) where
  saved_pred_inG : inG (savedPredR A α) «Σ»

attribute [reducible, instance] savedPredG.saved_pred_inG

/-- The pre-allocated GRA singleton for `saved_pred`. -/
@[reducible, rocq_alias «savedPredΣ»]
def «savedPredΣ» (A : Type) (α : GAT.t) : GRA where
  len := 1
  lookup _ := ⟨savedPredR A α, inferInstance⟩

@[rocq_alias «subG_savedPredΣ»]
noncomputable instance «subG_savedPredΣ» («Σ» : HRA) (A : Type) (α : GAT.t)
    [h : subG («savedPredΣ» A α) «Σ».toGRA] : savedPredG «Σ».toGRA A α where
  saved_pred_inG := by
    obtain ⟨j, hd⟩ := h.subG_in 0
    refine { inG_id := j, inG_prf := ?_, inG_heq := ?_ }
    · exact (congrArg DRA.RA hd).symm
    · have hcmra : ∀ {d d' : DRA}, d = d' → HEq d.cmra d'.cmra := by
        intros d d' h; cases h; rfl
      exact (hcmra hd).symm

/-- The `saved_pred` assertion: own a singleton at level `n` with content
`some (mk dq x)`. -/
@[rocq_alias cris.saved_pred_own]
def saved_pred_own {«Σ» : GRA} {A : Type _} {α : GAT.t} [savedPredG «Σ» A α]
    (γ : GName) (dq : DFrac Qp) {n : level} (x : A → GTerm.t α n) : iProp «Σ» :=
  own γ (discreteFunSingleton
    (β := fun n => Option (DFracAgree.DFracAgreeR Qp (A → GTerm.t α n)))
    n (some (DFracAgree.mk dq x)))

section saved_pred_lemmas

variable {«Σ» : GRA} {A : Type _} {α : GAT.t} [savedPredG «Σ» A α]

/-- Saved-predicate allocation. -/
@[rocq_alias cris.saved_pred_alloc]
theorem saved_pred_alloc (dq : DFrac Qp) {n : level} (x : A → GTerm.t α n) (Hv : ✓ dq) :
    ⊢@{iProp «Σ»} o=> ∃ γ : GName, saved_pred_own γ dq x := by
  unfold saved_pred_own
  iapply own_alloc
  rw [discreteFunSingletonValid]
  show DFrac.valid dq ∧ ✓ Agree.toAgree x
  exact ⟨Hv, Iris.Agree.toAgree_valid⟩

/-- Sep-form: agreement after combining two saved-pred ownerships. -/
theorem saved_pred_valid_2_sep (γ : GName) {n : level} (dq₁ dq₂ : DFrac Qp)
    (P Q : A → GTerm.t α n) :
    (iprop(saved_pred_own γ dq₁ P ∗ saved_pred_own γ dq₂ Q : iProp «Σ»)) ⊢
      iprop(⌜✓ (dq₁ • dq₂) ∧ P = Q⌝ : iProp «Σ») := by
  unfold saved_pred_own
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») γ
      (discreteFunSingleton
        (β := fun n => Option (DFracAgree.DFracAgreeR Qp (A → GTerm.t α n)))
        n (some (DFracAgree.mk dq₁ P)))
      (discreteFunSingleton
        (β := fun n => Option (DFracAgree.DFracAgreeR Qp (A → GTerm.t α n)))
        n (some (DFracAgree.mk dq₂ Q)))) ?_
  apply pure_mono
  intro hv
  rw [discreteFunSingletonOp, discreteFunSingletonValid] at hv
  have hv' : ✓ (DFracAgree.mk dq₁ P • DFracAgree.mk dq₂ Q) := hv
  exact (DFracAgree.op_valid_L dq₁ P dq₂ Q).mp hv'

/-- Combining two saved-pred ownerships yields agreement plus combined-fraction validity. -/
@[rocq_alias cris.saved_pred_valid_2]
theorem saved_pred_valid_2 (γ : GName) {n : level} (dq₁ dq₂ : DFrac Qp)
    (P Q : A → GTerm.t α n) :
    ⊢@{iProp «Σ»} iprop(saved_pred_own γ dq₁ P -∗ saved_pred_own γ dq₂ Q -∗
      ⌜✓ (dq₁ • dq₂) ∧ P = Q⌝) := by
  iintro H1 H2
  iapply (saved_pred_valid_2_sep γ dq₁ dq₂ P Q)
  isplitl [H1]
  · iexact H1
  · iexact H2

/-- Update a fully-owned saved-pred to a new value (BI ⊢ form). -/
theorem saved_pred_update_BI {n : level} (y : A → GTerm.t α n) (γ : GName)
    (x : A → GTerm.t α n) :
    (saved_pred_own («Σ» := «Σ») γ (DFrac.own (1 : Qp)) x : iProp «Σ») ⊢
      iprop(|==> saved_pred_own γ (DFrac.own (1 : Qp)) y) := by
  unfold saved_pred_own
  apply own_update («Σ» := «Σ») γ
  apply discreteFunSingletonUpdate
  apply Iris.Discrete.Update.option
  exact Discrete.Update.exclusive
    (show (✓ DFracAgree.mk (Discrete.DFrac.own (1 : Qp)) y) from ⟨Discrete.DFrac.valid_own_one, Iris.Agree.toAgree_valid⟩)

/-- Update a fully-owned saved-pred to a new value. -/
@[rocq_alias cris.saved_pred_update]
theorem saved_pred_update {n : level} (y : A → GTerm.t α n) (γ : GName)
    (x : A → GTerm.t α n) :
    ⊢@{iProp «Σ»} iprop(saved_pred_own γ (DFrac.own (1 : Qp)) x ==∗
                         saved_pred_own γ (DFrac.own (1 : Qp)) y) := by
  iintro H
  iapply (saved_pred_update_BI y γ x)
  iexact H

/-- Persist a saved-pred (BI ⊢ form). -/
theorem saved_pred_persist_BI {n : level} (γ : GName) (dq : DFrac Qp)
    (v : A → GTerm.t α n) :
    (saved_pred_own («Σ» := «Σ») γ dq v : iProp «Σ») ⊢
      iprop(|==> saved_pred_own γ DFrac.discard v) := by
  unfold saved_pred_own
  apply own_update («Σ» := «Σ») γ
  apply discreteFunSingletonUpdate
  apply Iris.Discrete.Update.option
  exact DFracAgree.persist

/-- Persist a saved-pred. -/
@[rocq_alias cris.saved_pred_persist]
theorem saved_pred_persist {n : level} (γ : GName) (dq : DFrac Qp)
    (v : A → GTerm.t α n) :
    ⊢@{iProp «Σ»} iprop(saved_pred_own γ dq v ==∗ saved_pred_own γ DFrac.discard v) := by
  iintro H
  iapply (saved_pred_persist_BI γ dq v)
  iexact H

/-- `Persistent (saved_pred_own γ DFrac.discard x)`. -/
@[rocq_alias saved_pred_own_persistent]
instance saved_pred_own_persistent (γ : GName) {n : level} (x : A → GTerm.t α n) :
    Iris.BI.Persistent (saved_pred_own («Σ» := «Σ») γ DFrac.discard x) := by
  unfold saved_pred_own
  have _ : CoreId (discreteFunSingleton
              (β := fun n => Option (DFracAgree.DFracAgreeR Qp (A → GTerm.t α n)))
              n (some (DFracAgree.mk DFrac.discard x))) :=
    discreteFunSingleton_core_id n _
  exact own_core_persistent γ _

end saved_pred_lemmas

end -- noncomputable section

/-! ## Syntactic saved propositions -/

/-- The SAT operators for `saved_prop`. -/
@[rocq_alias saved_prop_ops]
inductive saved_prop_ops : Type
  | _saved_prop_own (γ : GName) (dq : DFrac Qp) : saved_prop_ops

/-- Extra arity: each operator takes one `GTerm.t` argument. -/
@[rocq_alias saved_prop_arity]
def saved_prop_arity : saved_prop_ops → Type → Type
  | saved_prop_ops._saved_prop_own _ _ => fun _ => Fin 1

/-- The SAT syntax for saved propositions. -/
@[reducible, rocq_alias saved_prop_syntax]
instance saved_prop_syntax : SAT.t.{0} where
  ops := saved_prop_ops
  arity := saved_prop_arity

noncomputable section

variable {«Σ» : GRA} {α : GAT.t.{0}} [savedPropG «Σ» α]

/-- Semantic interpretation of saved-proposition operators. -/
@[rocq_alias saved_prop_interp_aux]
def saved_prop_interp_aux : (n : level) → (op : saved_prop_ops) →
    (saved_prop_arity op (GTerm.t_prev α n) → GTerm.t α n) →
    (saved_prop_arity op (GTerm.t_prev α n) → iProp «Σ») →
    iProp «Σ»
  | _, saved_prop_ops._saved_prop_own γ dq, syn, _ =>
      saved_prop_own («Σ» := «Σ») γ dq (syn ⟨0, Nat.zero_lt_succ 0⟩)

@[reducible, rocq_alias saved_prop_interp]
instance saved_prop_interp : SATIntp.t (iProp «Σ») α saved_prop_syntax where
  sem := saved_prop_interp_aux («Σ» := «Σ») (α := α)

/-- Class providing the SAT-extension `inG`s for syntactic `saved_prop`. -/
@[rocq_alias syn_saved_propG]
class syn_saved_propG («Σ» : GRA) (α : GAT.t.{0}) [savedPropG «Σ» α]
    (β : GATIntp.t (iProp «Σ») α) : Type where
  syn_saved_prop_inG_syntax : GAT.inG saved_prop_syntax α
  syn_saved_prop_inG_interp :
    GATIntp.inG (iProp «Σ») saved_prop_syntax α
      (saved_prop_interp («Σ» := «Σ») (α := α)) β

attribute [reducible, instance] syn_saved_propG.syn_saved_prop_inG_syntax
attribute [instance] syn_saved_propG.syn_saved_prop_inG_interp

section syn_saved_prop

variable [β : GATIntp.t (iProp «Σ») α] [SP : syn_saved_propG «Σ» α β]

/-- Syntactic version of `saved_prop_own`. -/
@[rocq_alias syn_saved_prop_own]
def syn_saved_prop_own {n : level} (γ : GName) (dq : DFrac Qp)
    (p : GTerm.t α n) : GTerm.t α n :=
  GTerm.cur (A := saved_prop_syntax)
    (saved_prop_ops._saved_prop_own γ dq) (fun _ => p)

/-- Reduction: `⟦syn_saved_prop_own γ dq p⟧ ⊣⊢ saved_prop_own γ dq p`. -/
@[rocq_alias saved_prop_own_red]
instance saved_prop_own_red (n : level) (γ : GName) (dq : DFrac Qp)
    (p : GTerm.t α n) :
    SLRed n (syn_saved_prop_own («Σ» := «Σ») (α := α) γ dq p)
      (saved_prop_own («Σ» := «Σ») γ dq p) where
  sl_red := by
    show (GTermSem.t (β := β) n
      (syn_saved_prop_own (α := α) γ dq p) : iProp «Σ») ⊣⊢ saved_prop_own γ dq p
    unfold syn_saved_prop_own
    rw [SATRed.cur (β := β)
      (B := saved_prop_interp («Σ» := «Σ») (α := α)) n
      (saved_prop_ops._saved_prop_own γ dq) _]
    exact ⟨.rfl, .rfl⟩

end syn_saved_prop

-- Rocq applies `Global Opaque` after proving the reduction instance.
attribute [irreducible] syn_saved_prop_own

/-! ## Syntactic saved predicates -/

/-- The SAT operators for `saved_pred`. -/
@[rocq_alias saved_pred_ops]
inductive saved_pred_ops : Type
  | _saved_pred_own (γ : GName) (dq : DFrac Qp) : saved_pred_ops

/-- Extra arity: each operator takes arguments from `A`. -/
@[rocq_alias saved_pred_arity]
def saved_pred_arity (A : Type) : saved_pred_ops → Type → Type
  | saved_pred_ops._saved_pred_own _ _ => fun _ => A

/-- The SAT syntax for saved predicates over `A`. -/
@[reducible, rocq_alias saved_pred_syntax]
def saved_pred_syntax {A : Type} : SAT.t.{0} where
  ops := saved_pred_ops
  arity := saved_pred_arity A

variable {A : Type} [savedPredG «Σ» A α]

/-- Semantic interpretation of saved-predicate operators. -/
@[rocq_alias saved_pred_interp_aux]
def saved_pred_interp_aux : (n : level) → (op : saved_pred_ops) →
    (saved_pred_arity A op (GTerm.t_prev α n) → GTerm.t α n) →
    (saved_pred_arity A op (GTerm.t_prev α n) → iProp «Σ») →
    iProp «Σ»
  | _, saved_pred_ops._saved_pred_own γ dq, syn, _ =>
      saved_pred_own («Σ» := «Σ») (A := A) γ dq (syn : A → GTerm.t α _)

@[reducible, rocq_alias saved_pred_interp]
instance saved_pred_interp :
    SATIntp.t (iProp «Σ») α (saved_pred_syntax (A := A)) where
  sem := saved_pred_interp_aux («Σ» := «Σ») (α := α) (A := A)

/-- Class providing the SAT-extension `inG`s for syntactic `saved_pred`. -/
@[rocq_alias syn_saved_predG]
class syn_saved_predG («Σ» : GRA) (A : Type) (α : GAT.t.{0})
    [savedPredG «Σ» A α] (β : GATIntp.t (iProp «Σ») α) : Type where
  syn_saved_pred_inG_syntax : GAT.inG (saved_pred_syntax (A := A)) α
  syn_saved_pred_inG_interp :
    GATIntp.inG (iProp «Σ») (saved_pred_syntax (A := A)) α
      (saved_pred_interp («Σ» := «Σ») (α := α) (A := A)) β

attribute [reducible, instance] syn_saved_predG.syn_saved_pred_inG_syntax
attribute [instance] syn_saved_predG.syn_saved_pred_inG_interp

section syn_saved_pred

variable [β : GATIntp.t (iProp «Σ») α] [SP : syn_saved_predG «Σ» A α β]

/-- Syntactic version of `saved_pred_own`. -/
@[rocq_alias syn_saved_pred_own]
def syn_saved_pred_own {n : level} (γ : GName) (dq : DFrac Qp)
    (p : A → GTerm.t α n) : GTerm.t α n :=
  GTerm.cur (A := saved_pred_syntax (A := A))
    (saved_pred_ops._saved_pred_own γ dq) p

/-- Reduction: `⟦syn_saved_pred_own γ dq p⟧ ⊣⊢ saved_pred_own γ dq p`. -/
@[rocq_alias saved_pred_own_red]
instance saved_pred_own_red (n : level) (γ : GName) (dq : DFrac Qp)
    (p : A → GTerm.t α n) :
    SLRed n (syn_saved_pred_own («Σ» := «Σ») (α := α) γ dq p)
      (saved_pred_own («Σ» := «Σ») γ dq p) where
  sl_red := by
    show (GTermSem.t (β := β) n
      (syn_saved_pred_own (α := α) γ dq p) : iProp «Σ») ⊣⊢ saved_pred_own γ dq p
    unfold syn_saved_pred_own
    erw [SATRed.cur (β := β)
      (B := saved_pred_interp («Σ» := «Σ») (α := α) (A := A)) n
      (saved_pred_ops._saved_pred_own γ dq) _]
    exact ⟨.rfl, .rfl⟩

end syn_saved_pred

-- Rocq applies `Global Opaque` after proving the reduction instance.
attribute [irreducible] syn_saved_pred_own

end -- noncomputable section

end CRIS
