/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.CMRA
public import CRIS.IrisCompat.Algebra.Frac
public import CRIS.IrisCompat.Algebra.QpFrac
public import CRIS.IrisCompat.Algebra.Lib.DFracAgree
public import CRIS.IrisCompat.Algebra.DFrac
public import CRIS.IrisCompat.Algebra.Updates
public import Iris.BI.Lib.Fractional
public import CRIS.IrisSystem.IProp
public import CRIS.IrisSystem.Own
public import CRIS.IrisSystem.SProp
public import CRIS.IrisSystem.BaseLogic.Derived
public import CRIS.IrisSystem.BaseLogic.Bi
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Ghost variable (CRIS port)

Lean port of `theories/iris_system/lib/ghost_var.v`.  The Coq file provides
a "ghost variable" of arbitrary type with fractional ownership.

This file ports the resource-algebra layer, the basic-assertion lemmas
(`ghost_var_alloc`, `ghost_var_valid_2`, `ghost_var_agree`,
`ghost_var_split`, `ghost_var_update`, `ghost_var_update_2`,
`ghost_var_update_halves`),
the `CombineSepGives` / `CombineSepAs` instances, and the
syntactic-sProp wiring (`syn_ghost_var`, `SLRed` instance).

The fractional carrier matches the Coq baseline: `Qp` (positive
rationals), wired through the `UFraction` typeclass. -/

namespace CRIS

open Iris hiding Qp DFrac Agree
open Iris.Discrete Iris.Std BI Iris.Discrete.CMRA Iris.ProofMode

noncomputable section

/-- The CMRA we need: `dfrac_agree` over the value type, using `Qp` as
the underlying fractional carrier. -/
@[rocq_alias cris.ghost_varG]
class ghost_varG («Σ» : GRA) (A : Type _) where
  ghost_var_inG : inG (DFracAgree.DFracAgreeR Qp A) «Σ»

attribute [reducible, instance] ghost_varG.ghost_var_inG

variable {«Σ» : GRA} {A : Type _} [ghost_varG «Σ» A]

/-- The pre-allocated GRA singleton for `ghost_var`. -/
@[reducible, rocq_alias «ghost_varΣ»]
def «ghost_varΣ» (A : Type) : GRA where
  len := 1
  lookup _ := ⟨DFracAgree.DFracAgreeR Qp A, inferInstance⟩

@[rocq_alias «subG_ghost_varΣ»]
noncomputable instance «subG_ghost_varΣ» («Σ» : GRA) (A : Type)
    [h : subG («ghost_varΣ» A) «Σ»] : ghost_varG «Σ» A where
  ghost_var_inG := by
    obtain ⟨j, hd⟩ := h.subG_in 0
    refine { inG_id := j, inG_prf := ?_, inG_heq := ?_ }
    · exact (congrArg DRA.RA hd).symm
    · have hcmra : ∀ {d d' : DRA}, d = d' → HEq d.cmra d'.cmra := by
        intros d d' h; cases h; rfl
      exact (hcmra hd).symm

/-- Unsealed body of the ghost-variable assertion. -/
@[rocq_alias ghost_var_def]
def ghost_var_def (γ : GName) (q : Qp) (a : A) : iProp «Σ» :=
  own γ (DFracAgree.mkFrac q a)

@[rocq_alias ghost_var_aux]
noncomputable opaque ghost_var_aux : Iris.Std.Seal (@ghost_var_def) :=
  ⟨@ghost_var_def, rfl⟩

/-- The sealed ghost-variable assertion. -/
@[rocq_alias cris.ghost_var]
def ghost_var (γ : GName) (q : Qp) (a : A) : iProp «Σ» :=
  (@Iris.Std.«unseal» _ (@ghost_var_def) ghost_var_aux) γ q a

@[rocq_alias ghost_var_unseal]
def ghost_var_unseal : @ghost_var = @ghost_var_def := by
  funext «Σ» A inst γ q a
  change (@Iris.Std.«unseal» _ (@ghost_var_def) ghost_var_aux) γ q a =
    ghost_var_def γ q a
  rw [Iris.Std.seal_eq ghost_var_aux]

section lemmas

/-- Validity of `mkFrac 1 a`. -/
private theorem mkFrac_one_valid (a : A) : ✓ (DFracAgree.mkFrac (1 : Qp) a) :=
  ⟨Discrete.DFrac.valid_own_one, Iris.Agree.toAgree_valid⟩

/-- Helper: own at the same name combines via `mkFrac` op (BI ⊢ form). -/
private theorem own_ghost_var_op_eq (γ : GName) (a : A) (q₁ q₂ : Qp) :
    (iprop(ghost_var γ q₁ a ∗ ghost_var γ q₂ a : iProp «Σ»)) =
    (ghost_var γ (q₁ + q₂) a : iProp «Σ») := by
  rw [ghost_var_unseal]
  unfold ghost_var_def
  rw [← own_op γ (DFracAgree.mkFrac q₁ a) (DFracAgree.mkFrac q₂ a)]
  rw [← DFracAgree.mkFrac_op q₁ q₂ a]

/-- Ghost-variable allocation: under the `o=>` modality we can produce a
fresh ghost variable. -/
@[rocq_alias cris.ghost_var_alloc]
theorem ghost_var_alloc (a : A) :
    ⊢@{iProp «Σ»} o=> ∃ γ : GName, ghost_var γ (1 : Qp) a := by
  rw [ghost_var_unseal]
  unfold ghost_var_def
  iapply own_alloc
  exact mkFrac_one_valid a

/-- Combined ownership at the same name yields combined-fraction validity
plus value agreement (sep ⊢ pure form). -/
theorem ghost_var_valid_2_sep (γ : GName) (a₁ : A) (q₁ : Qp) (a₂ : A) (q₂ : Qp) :
    (iprop(ghost_var γ q₁ a₁ ∗ ghost_var γ q₂ a₂ : iProp «Σ»)) ⊢
      iprop(⌜Iris.Discrete.Fraction.Proper (q₁ + q₂) ∧ a₁ = a₂⌝ : iProp «Σ») := by
  rw [ghost_var_unseal]
  unfold ghost_var_def
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») γ
      (DFracAgree.mkFrac q₁ a₁) (DFracAgree.mkFrac q₂ a₂)) ?_
  apply pure_mono
  exact (DFracAgree.frac_op_valid q₁ a₁ q₂ a₂).mp

/-- Combined ownership at the same name yields agreement on the value
plus combined-fraction validity. -/
@[rocq_alias cris.ghost_var_valid_2]
theorem ghost_var_valid_2 (γ : GName) (a₁ : A) (q₁ : Qp) (a₂ : A) (q₂ : Qp) :
    ⊢@{iProp «Σ»} iprop(ghost_var γ q₁ a₁ -∗ ghost_var γ q₂ a₂ -∗
      ⌜Iris.Discrete.Fraction.Proper (q₁ + q₂) ∧ a₁ = a₂⌝) := by
  iintro Hv1 Hv2
  iapply (ghost_var_valid_2_sep γ a₁ q₁ a₂ q₂)
  isplitl [Hv1]
  · iexact Hv1
  · iexact Hv2

/-- Two ghost variables at the same name agree on the value. -/
@[rocq_alias cris.ghost_var_agree]
theorem ghost_var_agree (γ : GName) (a₁ : A) (q₁ : Qp) (a₂ : A) (q₂ : Qp) :
    ⊢@{iProp «Σ»} iprop(ghost_var γ q₁ a₁ -∗ ghost_var γ q₂ a₂ -∗ ⌜a₁ = a₂⌝) := by
  iintro Hv1 Hv2
  ihave Hv := (ghost_var_valid_2 γ a₁ q₁ a₂ q₂)
  ihave Hv := Hv $$ Hv1
  ihave Hv := Hv $$ Hv2
  icases Hv with %hv
  ipure_intro
  exact hv.2

/-- The `CombineSepGives` instance: combining two ghost variables at the
same name yields agreement plus combined-fraction validity. -/
@[rocq_alias cris.ghost_var_combine_gives]
instance ghost_var_combine_gives (γ : GName) (a₁ : A) (q₁ : Qp)
    (a₂ : A) (q₂ : Qp) :
    CombineSepGives (ghost_var («Σ» := «Σ») γ q₁ a₁) (ghost_var («Σ» := «Σ») γ q₂ a₂)
      (iprop(⌜Iris.Discrete.Fraction.Proper (q₁ + q₂) ∧ a₁ = a₂⌝) : iProp «Σ») where
  combine_sep_gives :=
    BIBase.Entails.trans (ghost_var_valid_2_sep γ a₁ q₁ a₂ q₂) persistently_pure.2

set_option synthInstance.checkSynthOrder false in
/-- Combining two ghost variables at the same name first establishes value
agreement, then combines their fractions.  The deliberately lower priority
matches the Rocq instance's cost `60`, so the direct fractional instance is
preferred when both values are already definitionally equal. -/
@[rocq_alias cris.ghost_var_combine_as]
instance (priority := 940) ghost_var_combine_as (γ : GName) (a1 : A) (q1 : Qp)
    (a2 : A) (q2 q : Qp) [hq : Iris.IsOp .merge q q1 q2] :
    CombineSepAs (ghost_var («Σ» := «Σ») γ q1 a1) (ghost_var («Σ» := «Σ») γ q2 a2)
      (ghost_var («Σ» := «Σ») γ q a1) where
  combine_sep_as := by
    iintro H
    icases H with ⟨H1, H2⟩
    icombine H1 H2 gives %Hvalid
    obtain ⟨_, Ha⟩ := Hvalid
    subst a2
    rw [hq.is_op]
    iapply (BIBase.Entails.of_eq (own_ghost_var_op_eq γ a1 q1 q2))
    isplitl [H1]
    · iexact H1
    · iexact H2

/-- Splitting fractional ghost-variable ownership. -/
@[rocq_alias cris.ghost_var_split]
theorem ghost_var_split (γ : GName) (a : A) (q₁ q₂ : Qp) :
    ⊢@{iProp «Σ»} iprop(ghost_var γ (q₁ + q₂) a -∗
      ghost_var γ q₁ a ∗ ghost_var γ q₂ a) := by
  rw [← own_ghost_var_op_eq γ a q₁ q₂]
  iintro H
  iexact H

/-- Update the ghost variable to a new value when it's fully owned (BI ⊢ form). -/
theorem ghost_var_update_BI (b : A) (γ : GName) (a : A) :
    (ghost_var («Σ» := «Σ») γ (1 : Qp) a) ⊢
      iprop(|==> ghost_var («Σ» := «Σ») γ (1 : Qp) b) := by
  rw [ghost_var_unseal]
  unfold ghost_var_def
  apply own_update («Σ» := «Σ») γ
  have hex : Exclusive (DFracAgree.mkFrac (1 : Qp) a) := by
    show Exclusive (DFracAgree.mk (DFrac.own (1 : Qp)) a)
    exact DFracAgree.mk_exclusive a
  exact Discrete.Update.exclusive (mkFrac_one_valid b)

/-- Update the ghost variable to a new value when it's fully owned. -/
@[rocq_alias cris.ghost_var_update]
theorem ghost_var_update (b : A) (γ : GName) (a : A) :
    ⊢@{iProp «Σ»} iprop(ghost_var γ (1 : Qp) a ==∗ ghost_var γ (1 : Qp) b) := by
  iintro H
  iapply (ghost_var_update_BI b γ a)
  iexact H

/-- Update both fractions of a ghost variable when they sum to 1 (BI ⊢ form). -/
theorem ghost_var_update_2_BI (b : A) (γ : GName) (a₁ : A) (q₁ : Qp)
    (a₂ : A) (q₂ : Qp) (Hq : q₁ + q₂ = (1 : Qp)) :
    (iprop(ghost_var («Σ» := «Σ») γ q₁ a₁ ∗ ghost_var («Σ» := «Σ») γ q₂ a₂)) ⊢
      iprop(|==> (ghost_var («Σ» := «Σ») γ q₁ b ∗ ghost_var («Σ» := «Σ») γ q₂ b)) := by
  -- Use own_ghost_var_op_eq to combine LHS and RHS into single own's, then
  -- apply own_update with frac_update₂.
  rw [ghost_var_unseal]
  unfold ghost_var_def
  rw [← own_op γ (DFracAgree.mkFrac q₁ a₁) (DFracAgree.mkFrac q₂ a₂)]
  rw [← own_op γ (DFracAgree.mkFrac q₁ b) (DFracAgree.mkFrac q₂ b)]
  apply own_update («Σ» := «Σ») γ
  exact DFracAgree.Frac.update₂ Hq

/-- Update both fractions of a ghost variable when they sum to 1. -/
@[rocq_alias cris.ghost_var_update_2]
theorem ghost_var_update_2 (b : A) (γ : GName) (a₁ : A) (q₁ : Qp) (a₂ : A) (q₂ : Qp)
    (Hq : q₁ + q₂ = (1 : Qp)) :
    ⊢@{iProp «Σ»} iprop(ghost_var γ q₁ a₁ -∗ ghost_var γ q₂ a₂ ==∗
      ghost_var γ q₁ b ∗ ghost_var γ q₂ b) := by
  iintro H1 H2
  iapply (ghost_var_update_2_BI b γ a₁ q₁ a₂ q₂ Hq)
  isplitl [H1]
  · iexact H1
  · iexact H2

/-- Update both halves of a ghost variable.  Mirrors Coq's
`ghost_var_update_halves`. -/
@[rocq_alias cris.ghost_var_update_halves]
theorem ghost_var_update_halves (b : A) (γ : GName) (a₁ a₂ : A) :
    ⊢@{iProp «Σ»} iprop(ghost_var γ ((1 : Qp) / 2) a₁ -∗
      ghost_var γ ((1 : Qp) / 2) a₂ ==∗
      ghost_var γ ((1 : Qp) / 2) b ∗ ghost_var γ ((1 : Qp) / 2) b) :=
  ghost_var_update_2 b γ a₁ ((1 : Qp) / 2) a₂ ((1 : Qp) / 2) Qp.half_half

/-! ### Timeless / Fractional instances -/

/-- `Timeless (ghost_var γ q a)` (universal in CRIS). -/
@[rocq_alias cris.ghost_var_timeless]
instance ghost_var_timeless (γ : GName) (q : Qp) (a : A) :
    Iris.BI.Timeless (ghost_var («Σ» := «Σ») γ q a) :=
  CRIS.UPred.upred_timeless _

/-- `Fractional (λ q. ghost_var γ q a)`. -/
@[rocq_alias cris.ghost_var_fractional]
instance ghost_var_fractional (γ : GName) (a : A) :
    Iris.Fractional (PROP := iProp «Σ»)
      (fun q => ghost_var («Σ» := «Σ») γ q a) where
  fractional p q := by
    show iprop(ghost_var γ (p + q) a ⊣⊢ ghost_var γ p a ∗ ghost_var γ q a)
    rw [ghost_var_unseal]
    unfold ghost_var_def
    rw [DFracAgree.mkFrac_op p q a, own_op]
    exact ⟨.rfl, .rfl⟩

/-- `AsFractional (ghost_var γ q a) (λ q. ghost_var γ q a) q`. -/
@[rocq_alias cris.ghost_var_as_fractional]
instance ghost_var_as_fractional (γ : GName) (q : Qp) (a : A) :
    Iris.AsFractional (PROP := iProp «Σ»)
      (ghost_var («Σ» := «Σ») γ q a) ioΦ (fun q => ghost_var γ q a) ioq q where
  as_fractional := BIBase.BiEntails.rfl
  as_fractional_fractional := ghost_var_fractional γ a

@[rocq_alias cris.frame_ghost_var]
instance frame_ghost_var (p : Bool) (γ : GName) (a : A)
    (q1 q2 q : Qp) [h : FrameFractionalQp q1 q2 q] :
    Frame p (ghost_var («Σ» := «Σ») γ q1 a)
      (ghost_var («Σ» := «Σ») γ q2 a) (ghost_var («Σ» := «Σ») γ q a) :=
  Iris.frame_fractional (fun q => ghost_var («Σ» := «Σ») γ q a) q1 q2 q

/-! ### Proof-mode instances for splitting a sum of fractions -/
/-- `IntoSep` for `ghost_var γ (q₁ + q₂) a`: enables `iCases "H" as "[H₁ H₂]"`. -/
instance into_sep_ghost_var (γ : GName) (q₁ q₂ : Qp) (a : A) :
    Iris.ProofMode.IntoSep
      (ghost_var («Σ» := «Σ») γ (q₁ + q₂) a) (ghost_var γ q₁ a) (ghost_var γ q₂ a) where
  into_sep := by rw [← own_ghost_var_op_eq γ a q₁ q₂]

/-- `FromSep` for `ghost_var γ (q₁ + q₂) a`. -/
instance from_sep_ghost_var (γ : GName) (q₁ q₂ : Qp) (a : A) :
    Iris.ProofMode.FromSep
      (ghost_var («Σ» := «Σ») γ (q₁ + q₂) a) (ghost_var γ q₁ a) (ghost_var γ q₂ a) where
  from_sep := by rw [← own_ghost_var_op_eq γ a q₁ q₂]

end lemmas

end -- noncomputable section

/-! ## Lifting ghost_varG through HRA / subHG -/

@[rocq_alias «subG_ghost_varΓ»]
noncomputable instance «subG_ghost_varΓ» {A : Type} {Γ : HRA}
    [subG («ghost_varΣ» A) Γ.toGRA] : ghost_varG Γ.toGRA A :=
  «subG_ghost_varΣ» Γ.toGRA A

/-- The Coq instance `subHG_ghost_var` lifts `ghost_varG Γ A` to
`ghost_varG Σ A` via `subHG Γ Σ`.  In Lean, instance resolution cannot find
`Γ` from `ghost_varG Σ A`, so this is exposed as a `def` callable explicitly. -/
@[reducible, rocq_alias subHG_ghost_var]
noncomputable def subHG_ghost_var {A : Type _} {Γ : HRA} {«Σ» : GRA} [subHG Γ «Σ»]
    (_GV : ghost_varG Γ.toGRA A) : ghost_varG «Σ» A where
  ghost_var_inG := in_subG_general Γ «Σ» (M := DFracAgree.DFracAgreeR Qp A)

/-- FIXME: Ideally automatic, but unification of HRA and GRA is problematic. -/
@[rocq_alias inGΓ_ghost_var]
noncomputable instance inGΓ_ghost_var {A : Type _} {Γ : HRA}
    [_GV : ghost_varG Γ.toGRA A] :
    inG (DFracAgree.DFracAgreeR Qp A) Γ.toGRA :=
  _GV.ghost_var_inG

/-! ## Syntactic ghost variable

The Coq side defines `syn_ghost_var γ q a := sown γ (to_frac_agree q a)`,
with `SLRed` instance `ghost_var_red` showing the syntactic and semantic
forms agree. -/

namespace SynGhostVar

variable {α : GAT.t} {Γ : HRA} {«Σ» : GRA}
variable [hsub : subHG Γ «Σ»] [SPropiProp.synG Γ α]
variable [β : GATIntp.t (iProp «Σ») α] [SPropiProp.semG Γ α «Σ» β]
variable {A : Type _} [GV : ghost_varG Γ.toGRA A]

/-- Syntactic version of `ghost_var`: `sown γ (to_frac_agree q a)`. -/
@[rocq_alias syn_ghost_var]
noncomputable def syn_ghost_var {n : level} (γ : GName) (q : Qp) (a : A) :
    GTerm.t α n :=
  SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
    (M := DFracAgree.DFracAgreeR Qp A)
    (INM := inGΓ_ghost_var (Γ := Γ)) γ (DFracAgree.mkFrac q a)

/-- Reduction: `⟦syn_ghost_var γ q a⟧ ⊣⊢ ghost_var γ q a`. -/
@[rocq_alias ghost_var_red]
instance ghost_var_red (n : level) (γ : GName) (q : Qp) (a : A) :
    SLRed n (syn_ghost_var (Γ := Γ) (α := α) (n := n) γ q a)
      (let _ : ghost_varG «Σ» A := subHG_ghost_var GV
       (ghost_var («Σ» := «Σ») γ q a : iProp «Σ»)) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_ghost_var (Γ := Γ) γ q a) : iProp «Σ») ⊣⊢ _
    have h := (SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
                (M := DFracAgree.DFracAgreeR Qp A)
                (INM := inGΓ_ghost_var (Γ := Γ)) n γ
                (DFracAgree.mkFrac q a)).sl_red
    rw [ghost_var_unseal]
    unfold ghost_var_def
    exact h

end SynGhostVar

end CRIS
