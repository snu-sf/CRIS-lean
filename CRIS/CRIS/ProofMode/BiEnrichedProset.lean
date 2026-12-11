/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.ProofMode.Compat
public meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS

open Iris Iris.BI

/-! # BI-enriched prosets

Lean port of `theories/proofmode/BiEnrichedProset.v`.
-/

section BI_PROSET_MIXIN

variable (PROP : Type u) [BI PROP]
variable (ob : Type v) (hom : ob → ob → PROP)

@[rocq_alias BiProsetMixin]
structure BiProsetMixin : Prop where
  proset_mixin_refl : ∀ x, (emp : PROP) ⊢ hom x x
  proset_mixin_trans : ∀ x y z, hom x y ∗ hom y z ⊢ hom x z

variable (unit : ob) (tensor : ob → ob → ob)

@[rocq_alias BiMonProsetMixin]
structure BiMonProsetMixin : Prop where
  proset_mixin_tensor_hom : ∀ x x' y y',
    hom x x' ∗ hom y y' ⊢ hom (tensor x y) (tensor x' y')
  proset_mixin_tensor_assoc : ∀ x y z,
    (emp : PROP) ⊢ hom (tensor (tensor x y) z) (tensor x (tensor y z))
  proset_mixin_tensor_assoc_inv : ∀ x y z,
    (emp : PROP) ⊢ hom (tensor x (tensor y z)) (tensor (tensor x y) z)
  proset_mixin_tensor_left_unit : ∀ x,
    (emp : PROP) ⊢ hom (tensor unit x) x
  proset_mixin_tensor_left_unit_inv : ∀ x,
    (emp : PROP) ⊢ hom x (tensor unit x)
  proset_mixin_tensor_right_unit : ∀ x,
    (emp : PROP) ⊢ hom (tensor x unit) x
  proset_mixin_tensor_right_unit_inv : ∀ x,
    (emp : PROP) ⊢ hom x (tensor x unit)

@[rocq_alias BiSymMonProsetMixin]
structure BiSymMonProsetMixin : Prop where
  proset_mixin_tensor_braid : ∀ x y,
    (emp : PROP) ⊢ hom (tensor x y) (tensor y x)

end BI_PROSET_MIXIN

@[rocq_alias BiProset]
structure BiProset.{u, v} (PROP : Type u) [BI PROP] where
  proset_ob : Type v
  proset_hom : proset_ob → proset_ob → PROP
  proset_unit : proset_ob
  proset_tensor : proset_ob → proset_ob → proset_ob
  proset_bi_proset_mixin :
    BiProsetMixin PROP proset_ob proset_hom
  proset_bi_mon_proset_mixin :
    BiMonProsetMixin PROP proset_ob proset_hom proset_unit proset_tensor
  proset_bi_sym_mon_proset_mixin :
    BiSymMonProsetMixin PROP proset_ob proset_hom proset_tensor

instance {PROP : Type u} [BI PROP] :
    CoeSort (BiProset.{u, v} PROP) (Type v) :=
  ⟨BiProset.proset_ob⟩

@[rocq_alias BiProsetFrame]
class BiProsetFrame {PROP : Type u} [BI PROP]
    (X : BiProset.{u, v} PROP) (R P : X) (Q : outParam X) : Prop where
  biproset_frame :
    (emp : PROP) ⊢ X.proset_hom (X.proset_tensor R Q) P

/-! ## Proof-mode representation -/

/-- The detectable BiProset proof-mode goal marker.  As with Iris-Lean's
`Entails'`, the marker is definitionally the underlying relation.  The
context itself is the direct tensor expression; hypothesis names are carried
only by expression metadata and interpreted by the meta-level `JHyps` tree. -/
@[rocq_alias bpenv_entails]
abbrev bpenv_entails {PROP : Type u} [BI PROP]
    (X : BiProset.{u, v} PROP) (Γ Q : X) : PROP :=
  X.proset_hom Γ Q

section BI_PROSET_LAWS

variable {PROP : Type u} [BI PROP] (X : BiProset.{u, v} PROP)

@[rocq_alias biproset_refl]
theorem biproset_refl (x : X) :
    (emp : PROP) ⊢ X.proset_hom x x :=
  X.proset_bi_proset_mixin.proset_mixin_refl x

@[rocq_alias biproset_trans]
theorem biproset_trans (x y z : X) :
    X.proset_hom x y ∗ X.proset_hom y z ⊢ X.proset_hom x z :=
  X.proset_bi_proset_mixin.proset_mixin_trans x y z

@[rocq_alias biproset_tensor_hom]
theorem biproset_tensor_hom (x x' y y' : X) :
    X.proset_hom x x' ∗ X.proset_hom y y' ⊢
      X.proset_hom (X.proset_tensor x y) (X.proset_tensor x' y') :=
  X.proset_bi_mon_proset_mixin.proset_mixin_tensor_hom x x' y y'

@[rocq_alias biproset_tensor_assoc]
theorem biproset_tensor_assoc (x y z : X) :
    (emp : PROP) ⊢ X.proset_hom
      (X.proset_tensor (X.proset_tensor x y) z)
      (X.proset_tensor x (X.proset_tensor y z)) :=
  X.proset_bi_mon_proset_mixin.proset_mixin_tensor_assoc x y z

@[rocq_alias biproset_tensor_assoc_inv]
theorem biproset_tensor_assoc_inv (x y z : X) :
    (emp : PROP) ⊢ X.proset_hom
      (X.proset_tensor x (X.proset_tensor y z))
      (X.proset_tensor (X.proset_tensor x y) z) :=
  X.proset_bi_mon_proset_mixin.proset_mixin_tensor_assoc_inv x y z

@[rocq_alias biproset_tensor_left_unit_inv]
theorem biproset_tensor_left_unit_inv (x : X) :
    (emp : PROP) ⊢ X.proset_hom x (X.proset_tensor X.proset_unit x) :=
  X.proset_bi_mon_proset_mixin.proset_mixin_tensor_left_unit_inv x

@[rocq_alias biproset_tensor_left_unit]
theorem biproset_tensor_left_unit (x : X) :
    (emp : PROP) ⊢ X.proset_hom (X.proset_tensor X.proset_unit x) x :=
  X.proset_bi_mon_proset_mixin.proset_mixin_tensor_left_unit x

@[rocq_alias biproset_tensor_right_unit]
theorem biproset_tensor_right_unit (x : X) :
    (emp : PROP) ⊢ X.proset_hom (X.proset_tensor x X.proset_unit) x :=
  X.proset_bi_mon_proset_mixin.proset_mixin_tensor_right_unit x

theorem biproset_tensor_right_unit_inv (x : X) :
    (emp : PROP) ⊢ X.proset_hom x (X.proset_tensor x X.proset_unit) :=
  X.proset_bi_mon_proset_mixin.proset_mixin_tensor_right_unit_inv x

@[rocq_alias biproset_tensor_braid]
theorem biproset_tensor_braid (x y : X) :
    (emp : PROP) ⊢
      X.proset_hom (X.proset_tensor x y) (X.proset_tensor y x) :=
  X.proset_bi_sym_mon_proset_mixin.proset_mixin_tensor_braid x y

theorem biproset_comp {x y z : X}
    (Hxy : (emp : PROP) ⊢ X.proset_hom x y)
    (Hyz : (emp : PROP) ⊢ X.proset_hom y z) :
    (emp : PROP) ⊢ X.proset_hom x z :=
  emp_sep.2.trans <| (BI.sep_mono Hxy Hyz).trans <| biproset_trans X x y z

theorem biproset_tensor_intro {x x' y y' : X}
    (Hxx' : (emp : PROP) ⊢ X.proset_hom x x')
    (Hyy' : (emp : PROP) ⊢ X.proset_hom y y') :
    (emp : PROP) ⊢
      X.proset_hom (X.proset_tensor x y) (X.proset_tensor x' y') :=
  emp_sep.2.trans <| (BI.sep_mono Hxx' Hyy').trans <|
    biproset_tensor_hom X x x' y y'

theorem biproset_tensor_mono_l (x x' y : X) :
    X.proset_hom x x' ⊢
      X.proset_hom (X.proset_tensor x y) (X.proset_tensor x' y) :=
  sep_emp.2.trans <|
    (BI.sep_mono BIBase.Entails.rfl (biproset_refl X y)).trans <|
      biproset_tensor_hom X x x' y y

theorem biproset_tensor_mono_r (x y y' : X) :
    X.proset_hom y y' ⊢
      X.proset_hom (X.proset_tensor x y) (X.proset_tensor x y') :=
  emp_sep.2.trans <|
    (BI.sep_mono (biproset_refl X x) BIBase.Entails.rfl).trans <|
      biproset_tensor_hom X x x y y'

theorem biproset_replace_here (x y : X) :
    X.proset_hom x y ⊢ X.proset_hom x y :=
  BIBase.Entails.rfl

theorem biproset_tensor_interchange (a b c d : X) :
    (emp : PROP) ⊢ X.proset_hom
      (X.proset_tensor (X.proset_tensor a b) (X.proset_tensor c d))
      (X.proset_tensor (X.proset_tensor a c) (X.proset_tensor b d)) := by
  let Hbc : (emp : PROP) ⊢ X.proset_hom
      (X.proset_tensor b (X.proset_tensor c d))
      (X.proset_tensor c (X.proset_tensor b d)) :=
    biproset_comp X (biproset_tensor_assoc_inv X b c d) <|
      biproset_comp X
        (biproset_tensor_intro X (biproset_tensor_braid X b c) (biproset_refl X d))
        (biproset_tensor_assoc X c b d)
  exact biproset_comp X (biproset_tensor_assoc X a b (X.proset_tensor c d)) <|
    biproset_comp X (biproset_tensor_intro X (biproset_refl X a) Hbc) <|
      biproset_tensor_assoc_inv X a c (X.proset_tensor b d)

@[rocq_alias biproset_tensor_move_right]
theorem biproset_tensor_move_right (x y z : X) :
    (emp : PROP) ⊢ X.proset_hom
      (X.proset_tensor (X.proset_tensor x y) z)
      (X.proset_tensor (X.proset_tensor x z) y) := by
  exact biproset_comp X (biproset_tensor_assoc X x y z) <|
    biproset_comp X
      (biproset_tensor_intro X (biproset_refl X x) (biproset_tensor_braid X y z))
      (biproset_tensor_assoc_inv X x z y)

@[rocq_alias biproset_frame_unit]
instance (priority := 1100) biproset_frame_unit (P : X) :
    BiProsetFrame X X.proset_unit P P where
  biproset_frame := biproset_tensor_left_unit X P

@[rocq_alias biproset_frame_here]
instance (priority := 1090) biproset_frame_here (R : X) :
    BiProsetFrame X R R X.proset_unit where
  biproset_frame := biproset_tensor_right_unit X R

@[rocq_alias biproset_frame_tensor_l]
instance (priority := 1080) biproset_frame_tensor_l (R P : X) :
    BiProsetFrame X R (X.proset_tensor R P) P where
  biproset_frame := biproset_refl X (X.proset_tensor R P)

@[rocq_alias biproset_frame_tensor_r]
instance (priority := 1070) biproset_frame_tensor_r (R P : X) :
    BiProsetFrame X R (X.proset_tensor P R) P where
  biproset_frame := biproset_tensor_braid X R P

@[rocq_alias biproset_frame_tensor_l_rec]
instance (priority := 1010) biproset_frame_tensor_l_rec (R P1 P2 Q : X)
    [FRAME : BiProsetFrame X R P1 Q] :
    BiProsetFrame X R (X.proset_tensor P1 P2) (X.proset_tensor Q P2) where
  biproset_frame :=
    biproset_comp X (biproset_tensor_assoc_inv X R Q P2) <|
      biproset_tensor_intro X FRAME.biproset_frame (biproset_refl X P2)

@[rocq_alias biproset_frame_tensor_r_rec]
instance (priority := 1000) biproset_frame_tensor_r_rec (R P1 P2 Q : X)
    [FRAME : BiProsetFrame X R P2 Q] :
    BiProsetFrame X R (X.proset_tensor P1 P2) (X.proset_tensor P1 Q) where
  biproset_frame :=
    biproset_comp X (biproset_tensor_assoc_inv X R P1 Q) <|
      biproset_comp X
        (biproset_tensor_intro X (biproset_tensor_braid X R P1)
          (biproset_refl X Q)) <|
        biproset_comp X (biproset_tensor_assoc X P1 R Q) <|
          biproset_tensor_intro X (biproset_refl X P1) FRAME.biproset_frame

@[rocq_alias bpenv_start]
theorem bpenv_start (x Q : X) :
    bpenv_entails X x Q ⊢ X.proset_hom x Q :=
  BIBase.Entails.rfl

@[rocq_alias bpenv_apply]
theorem bpenv_apply (Γ x y : X) :
    X.proset_hom x y ∗ bpenv_entails X Γ x ⊢
      bpenv_entails X Γ y := by
  iintro ⟨Hxy, Hx⟩
  iapply (biproset_trans X Γ x y)
  isplitl [Hx]
  · iexact Hx
  · iexact Hxy

@[rocq_alias bpenv_partition_entails]
theorem bpenv_partition_entails (Γ Γ1 Γ2 x y : X)
    (PARTITION : (emp : PROP) ⊢
      X.proset_hom Γ (X.proset_tensor Γ1 Γ2)) :
    bpenv_entails X Γ1 x ∗ bpenv_entails X Γ2 y ⊢
      bpenv_entails X Γ (X.proset_tensor x y) := by
  iintro ⟨Hx, Hy⟩
  iapply (biproset_trans X Γ
    (X.proset_tensor Γ1 Γ2) (X.proset_tensor x y))
  isplitr [Hx Hy]
  · iapply PARTITION
    iemp_intro
  · iapply biproset_tensor_hom
    isplitl [Hx]
    · iexact Hx
    · iexact Hy

@[rocq_alias bpenv_partition_entails_right]
theorem bpenv_partition_entails_right (Γ Γ1 Γ2 x y : X)
    (PARTITION : (emp : PROP) ⊢
      X.proset_hom Γ (X.proset_tensor Γ1 Γ2)) :
    bpenv_entails X Γ2 x ∗ bpenv_entails X Γ1 y ⊢
      bpenv_entails X Γ (X.proset_tensor x y) := by
  iintro ⟨Hx, Hy⟩
  iapply (biproset_trans X Γ
    (X.proset_tensor Γ2 Γ1) (X.proset_tensor x y))
  isplitr [Hx Hy]
  · iapply (biproset_trans X Γ
      (X.proset_tensor Γ1 Γ2) (X.proset_tensor Γ2 Γ1))
    isplitl []
    · iapply PARTITION
      iemp_intro
    · iapply biproset_tensor_braid
      iemp_intro
  · iapply biproset_tensor_hom
    isplitl [Hx]
    · iexact Hx
    · iexact Hy

@[rocq_alias bpenv_assert]
theorem bpenv_assert (Γ Γ1 Γ2 x Q : X)
    (PARTITION : (emp : PROP) ⊢
      X.proset_hom Γ (X.proset_tensor Γ1 Γ2)) :
    bpenv_entails X Γ1 x ∗
      bpenv_entails X (X.proset_tensor Γ2 x) Q ⊢
      bpenv_entails X Γ Q := by
  iintro ⟨Hx, HQ⟩
  iapply (biproset_trans X Γ (X.proset_tensor Γ1 Γ2) Q)
  isplitr [Hx HQ]
  · iapply PARTITION
    iemp_intro
  · iapply (biproset_trans X
      (X.proset_tensor Γ1 Γ2) (X.proset_tensor x Γ2) Q)
    isplitl [Hx]
    · iapply biproset_tensor_hom
      isplitl [Hx]
      · iexact Hx
      · iapply biproset_refl
        iemp_intro
    · iapply (biproset_trans X
        (X.proset_tensor x Γ2) (X.proset_tensor Γ2 x) Q)
      isplitr [HQ]
      · iapply biproset_tensor_braid
        iemp_intro
      · iexact HQ

@[rocq_alias bpenv_stop]
theorem bpenv_stop (Γ Γ' Q : X)
    (STRIP : (emp : PROP) ⊢ X.proset_hom Γ Γ') :
    X.proset_hom Γ' Q ⊢ bpenv_entails X Γ Q := by
  iintro H
  iapply (biproset_trans X Γ Γ' Q)
  isplitr [H]
  · iapply STRIP
    iemp_intro
  · iexact H

@[rocq_alias bpenv_drop_unit]
theorem bpenv_drop_unit (Γ Γ' Q : X)
    (DROP : (emp : PROP) ⊢ X.proset_hom Γ Γ') :
    bpenv_entails X Γ' Q ⊢ bpenv_entails X Γ Q :=
  bpenv_stop X Γ Γ' Q DROP

@[rocq_alias bpenv_singleton_refl]
theorem bpenv_singleton_refl (x : X) :
    (emp : PROP) ⊢ bpenv_entails X x x :=
  biproset_refl X x

@[rocq_alias bpenv_frame]
theorem bpenv_frame (Γ Γ' R P Q : X)
    (PARTITION : (emp : PROP) ⊢
      X.proset_hom Γ (X.proset_tensor R Γ'))
    [FRAME : BiProsetFrame X R P Q] :
    bpenv_entails X Γ' Q ⊢ bpenv_entails X Γ P := by
  iintro HQ
  iapply (biproset_trans X Γ (X.proset_tensor R Γ') P)
  isplitr [HQ]
  · iapply PARTITION
    iemp_intro
  · iapply (biproset_trans X
      (X.proset_tensor R Γ') (X.proset_tensor R Q) P)
    isplitl [HQ]
    · iapply biproset_tensor_hom
      isplitr [HQ]
      · iapply biproset_refl
        iemp_intro
      · iexact HQ
    · iapply FRAME.biproset_frame
      iemp_intro

@[rocq_alias bpenv_pose]
theorem bpenv_pose (Γ Γ' x y Q : X)
    (REPLACE : X.proset_hom x y ⊢ X.proset_hom Γ Γ') :
    X.proset_hom x y ∗ bpenv_entails X Γ' Q ⊢
      bpenv_entails X Γ Q := by
  iintro ⟨Hxy, HQ⟩
  iapply (biproset_trans X Γ Γ' Q)
  isplitr [HQ]
  · iapply REPLACE
    iexact Hxy
  · iexact HQ

@[rocq_alias bpenv_pose_selected]
theorem bpenv_pose_selected (Γ Γ1 Γ2 Γ' x y Q : X)
    (PARTITION : (emp : PROP) ⊢
      X.proset_hom Γ (X.proset_tensor Γ1 Γ2))
    (REPLACE : X.proset_hom x y ⊢
      X.proset_hom (X.proset_tensor Γ2 x) Γ') :
    X.proset_hom x y ∗
      (bpenv_entails X Γ1 x ∗ bpenv_entails X Γ' Q) ⊢
      bpenv_entails X Γ Q := by
  iintro ⟨Hxy, Hx, HQ⟩
  iapply (bpenv_assert X Γ Γ1 Γ2 x Q PARTITION)
  isplitl [Hx]
  · iexact Hx
  · iapply (bpenv_pose X (X.proset_tensor Γ2 x) Γ' x y Q REPLACE)
    isplitl [Hxy]
    · iexact Hxy
    · iexact HQ

end BI_PROSET_LAWS

end CRIS

namespace CRIS

open Iris Iris.BI

/-- Proof-mode plumbing for applying a possibly persistent BiProset
morphism.  This is the Lean counterpart of the `iFrame Hm` step in the
baseline `jApplyMorphismCore`. -/
theorem jApply_morphism_rule {PROP : Type u} [BI PROP]
    (X : BiProset.{u, v} PROP) (Γ x y : X)
    (p : Bool) {e : PROP} (H : e ⊢ bpenv_entails X Γ x) :
    e ∗ iprop(□?p X.proset_hom x y) ⊢ bpenv_entails X Γ y :=
  sep_comm.1.trans <| (BI.sep_mono intuitionisticallyIf_elim H).trans <|
    bpenv_apply X Γ x y

/-- Proof-mode plumbing for replacing one BiProset hypothesis with the target
of a possibly persistent morphism. -/
theorem jPose_morphism_rule {PROP : Type u} [BI PROP]
    (X : BiProset.{u, v} PROP) (Γ Γ' x y Q : X) (p : Bool) {e : PROP}
    (REPLACE : X.proset_hom x y ⊢ X.proset_hom Γ Γ')
    (H : e ⊢ bpenv_entails X Γ' Q) :
    e ∗ iprop(□?p X.proset_hom x y) ⊢ bpenv_entails X Γ Q :=
  sep_comm.1.trans <| (BI.sep_mono intuitionisticallyIf_elim H).trans <|
    bpenv_pose X Γ Γ' x y Q REPLACE

/-- Proof-mode plumbing for applying a morphism to a selected tensor of
BiProset hypotheses. -/
theorem jPose_selected_rule {PROP : Type u} [BI PROP]
    (X : BiProset.{u, v} PROP) (Γ Γ1 Γ2 Γ' x y Q : X) (p : Bool)
    {e e1 e2 : PROP}
    (PARTITION : (emp : PROP) ⊢
      X.proset_hom Γ (X.proset_tensor Γ1 Γ2))
    (REPLACE : X.proset_hom x y ⊢
      X.proset_hom (X.proset_tensor Γ2 x) Γ')
    (SPLIT : e ⊣⊢ e1 ∗ e2)
    (H1 : e1 ⊢ bpenv_entails X Γ1 x)
    (H2 : e2 ⊢ bpenv_entails X Γ' Q) :
    e ∗ iprop(□?p X.proset_hom x y) ⊢ bpenv_entails X Γ Q :=
  sep_comm.1.trans <| (BI.sep_mono intuitionisticallyIf_elim
    (SPLIT.1.trans (BI.sep_mono H1 H2))).trans <|
    bpenv_pose_selected X Γ Γ1 Γ2 Γ' x y Q PARTITION REPLACE

end CRIS

public meta section

namespace CRIS.ProofMode

open Lean Elab Tactic Meta Qq
open Iris Iris.BI Iris.ProofMode

declare_syntax_cat biProsetHyp
syntax ("□" <|> "∗" <|> "⊗") ident " : " term : biProsetHyp

structure JHyp where
  name : Name
  uniq : Name
  value : Expr

/-- Meta-level view of a direct BiProset tensor context.

This mirrors Iris-Lean's `Hyps`: `tm` is the actual object-language
context, while user-visible and unique hypothesis names live only in metadata
on the leaves. -/
inductive JHyps where
  | unit (tm : Expr)
  | tensor (tm : Expr) (lhs rhs : JHyps)
  | hyp (tm : Expr) (entry : JHyp)

def JHyps.tm : JHyps → Expr
  | .unit tm | .tensor tm .. | .hyp tm _ => tm

partial def JHyps.toArray : JHyps → Array JHyp
  | .unit _ => #[]
  | .tensor _ lhs rhs => lhs.toArray ++ rhs.toArray
  | .hyp _ entry => #[entry]

def JHyps.count (hyps : JHyps) : Nat :=
  hyps.toArray.size

def JHyps.onlyHyp? (hyps : JHyps) : Option JHyp := do
  guard (hyps.count = 1)
  hyps.toArray[0]?

def JHyps.uniqs (hyps : JHyps) : List Name :=
  hyps.toArray.toList.map (·.uniq)

structure JGoal where
  X : Expr
  hyps : JHyps
  Q : Expr

def exprAppArgs? (e : Expr) (decl : Name) : Option (Array Expr) :=
  let e := e.consumeMData
  if e.getAppFn.constName? == some decl then some e.getAppArgs else none

def mkJUnit (X : Expr) : MetaM Expr :=
  pure <| .proj ``CRIS.BiProset 2 X

def mkJTensor (X lhs rhs : Expr) : MetaM Expr :=
  pure <| mkApp2 (.proj ``CRIS.BiProset 3 X) lhs rhs

def JHyps.mkHyp (name uniq : Name) (value : Expr) : JHyps :=
  .hyp (.mdata ⟨[(`jname, .ofName name), (`juniq, .ofName uniq)]⟩ value) { name, uniq, value }

def JHyps.mkTensor (X : Expr) (lhs rhs : JHyps) : MetaM JHyps := do
  return .tensor (← mkJTensor X lhs.tm rhs.tm) lhs rhs

def parseTensor? (X x : Expr) : MetaM (Option (Expr × Expr)) := do
  let x ← instantiateMVars x
  if let some args := exprAppArgs? x ``CRIS.BiProset.proset_tensor then
    if args.size ≥ 3 then
      let X' := args[args.size - 3]!
      if ← isDefEq X X' then
        return some (args[args.size - 2]!, args[args.size - 1]!)
  let args := x.consumeMData.getAppArgs
  if args.size < 2 then
    return none
  let x₁ := args[args.size - 2]!
  let x₂ := args[args.size - 1]!
  let candidate ← try
      mkJTensor X x₁ x₂
    catch _ =>
      return none
  unless ← isDefEq candidate x do
    return none
  return some (x₁, x₂)

partial def parseJHyps? (X Γ : Expr) : MetaM (Option JHyps) := do
  let Γ ← instantiateMVars Γ
  if let .mdata ⟨[(`jname, .ofName name), (`juniq, .ofName uniq)]⟩ value := Γ then
    return some (.hyp Γ { name, uniq, value })
  let unit ← mkJUnit X
  if ← isDefEq Γ unit then
    return some (.unit Γ)
  let some (lhs, rhs) ← parseTensor? X Γ
    | return none
  let some lhs ← parseJHyps? X lhs
    | return none
  let some rhs ← parseJHyps? X rhs
    | return none
  return some (.tensor Γ lhs rhs)

def sameUserName (lhs rhs : Name) : Bool :=
  lhs.eraseMacroScopes == rhs.eraseMacroScopes

partial def JHyps.find? (name : Name) : JHyps → Option JHyp
  | .unit _ => none
  | .tensor _ lhs rhs => rhs.find? name <|> lhs.find? name
  | .hyp _ entry => if sameUserName entry.name name then some entry else none

partial def JHyps.findUniq? (uniq : Name) : JHyps → Option JHyp
  | .unit _ => none
  | .tensor _ lhs rhs => rhs.findUniq? uniq <|> lhs.findUniq? uniq
  | .hyp _ entry => if entry.uniq == uniq then some entry else none

def JHyps.contains (hyps : JHyps) (name : Name) : Bool :=
  (hyps.find? name).isSome

partial def JHyps.rename (X : Expr) (uniq newName : Name) :
    JHyps → MetaM (Option JHyps)
  | .unit _ => pure none
  | .hyp _ entry =>
      if entry.uniq == uniq then
        pure <| some <| JHyps.mkHyp newName uniq entry.value
      else
        pure none
  | .tensor _ lhs rhs => do
      match ← rhs.rename X uniq newName with
      | some rhs' => return some (← JHyps.mkTensor X lhs rhs')
      | none =>
          match ← lhs.rename X uniq newName with
          | some lhs' => return some (← JHyps.mkTensor X lhs' rhs)
          | none => return none

partial def JHyps.replaceMeta (hyps : JHyps) (X : Expr) (uniq : Name)
    (replacement : JHyps) : MetaM (Option JHyps) :=
  match hyps with
  | .unit _ => pure none
  | .hyp _ entry =>
      if entry.uniq == uniq then pure (some replacement) else pure none
  | .tensor _ lhs rhs => do
      match ← rhs.replaceMeta X uniq replacement with
      | some rhs' => return some (← JHyps.mkTensor X lhs rhs')
      | none =>
          match ← lhs.replaceMeta X uniq replacement with
          | some lhs' => return some (← JHyps.mkTensor X lhs' rhs)
          | none => return none

partial def JHyps.stripTm (X : Expr) : JHyps → MetaM Expr
  | .unit tm => pure tm.consumeMData
  | .hyp _ entry => pure entry.value
  | .tensor _ lhs rhs => do
      mkJTensor X (← lhs.stripTm X) (← rhs.stripTm X)

structure JCompact where
  hyps : JHyps
  count : Nat
  proof : Expr

partial def JHyps.compact (X : Expr) : JHyps → MetaM JCompact
  | hyps@(.unit tm) => do
      let proof ← mkAppM ``CRIS.biproset_refl #[X, tm]
      return { hyps, count := 0, proof }
  | hyps@(.hyp tm _) => do
      let proof ← mkAppM ``CRIS.biproset_refl #[X, tm]
      return { hyps, count := 1, proof }
  | .tensor _ lhs rhs => do
      let lhs ← lhs.compact X
      let rhs ← rhs.compact X
      let proof ← mkAppM ``CRIS.biproset_tensor_intro #[X, lhs.proof, rhs.proof]
      if lhs.count = 0 then
        let step ← mkAppM ``CRIS.biproset_tensor_left_unit #[X, rhs.hyps.tm]
        let proof ← mkAppM ``CRIS.biproset_comp #[X, proof, step]
        return { hyps := rhs.hyps, count := rhs.count, proof }
      if rhs.count = 0 then
        let step ← mkAppM ``CRIS.biproset_tensor_right_unit #[X, lhs.hyps.tm]
        let proof ← mkAppM ``CRIS.biproset_comp #[X, proof, step]
        return { hyps := lhs.hyps, count := lhs.count, proof }
      return {
        hyps := ← JHyps.mkTensor X lhs.hyps rhs.hyps
        count := lhs.count + rhs.count
        proof
      }

structure JPartition where
  lhs : JHyps
  rhs : JHyps
  proof : Expr

partial def JHyps.partition (X : Expr) (selected : NameSet) :
    JHyps → MetaM JPartition
  | .unit _ => do
      let unit ← mkJUnit X
      let lhs := JHyps.unit unit
      let rhs := JHyps.unit unit
      let proof ← mkAppM ``CRIS.biproset_tensor_left_unit_inv #[X, unit]
      return { lhs, rhs, proof }
  | hyps@(.hyp tm entry) => do
      let unit ← mkJUnit X
      if selected.contains entry.uniq then
        let proof ← mkAppM ``CRIS.biproset_tensor_right_unit_inv #[X, tm]
        return { lhs := hyps, rhs := .unit unit, proof }
      else
        let proof ← mkAppM ``CRIS.biproset_tensor_left_unit_inv #[X, tm]
        return { lhs := .unit unit, rhs := hyps, proof }
  | .tensor _ lhs rhs => do
      let lhsPart ← lhs.partition X selected
      let rhsPart ← rhs.partition X selected
      let distribute ←
        mkAppM ``CRIS.biproset_tensor_intro #[X, lhsPart.proof, rhsPart.proof]
      let interchange ← mkAppM ``CRIS.biproset_tensor_interchange
        #[X, lhsPart.lhs.tm, lhsPart.rhs.tm, rhsPart.lhs.tm, rhsPart.rhs.tm]
      let proof ← mkAppM ``CRIS.biproset_comp #[X, distribute, interchange]
      return {
        lhs := ← JHyps.mkTensor X lhsPart.lhs rhsPart.lhs
        rhs := ← JHyps.mkTensor X lhsPart.rhs rhsPart.rhs
        proof
      }

def JHyps.partitionCompact (hyps : JHyps) (X : Expr)
    (selected : NameSet) : MetaM JPartition := do
  let part ← hyps.partition X selected
  let lhs ← part.lhs.compact X
  let rhs ← part.rhs.compact X
  let compact ← mkAppM ``CRIS.biproset_tensor_intro #[X, lhs.proof, rhs.proof]
  let proof ← mkAppM ``CRIS.biproset_comp #[X, part.proof, compact]
  return { lhs := lhs.hyps, rhs := rhs.hyps, proof }

structure JReplace where
  hyps : JHyps
  proof : Expr

partial def JHyps.replace? (hyps : JHyps) (X : Expr) (uniq : Name)
    (replacement : JHyps) : MetaM (Option JReplace) :=
  match hyps with
  | .unit _ => pure none
  | .hyp _ entry => do
      if entry.uniq == uniq then
        let proof ← mkAppM ``CRIS.biproset_replace_here #[X, entry.value, replacement.tm]
        pure <| some { hyps := replacement, proof }
      else
        pure none
  | .tensor _ lhs rhs => do
      match ← rhs.replace? X uniq replacement with
      | some result =>
          let hyps ← JHyps.mkTensor X lhs result.hyps
          let step ← mkAppM ``CRIS.biproset_tensor_mono_r
            #[X, lhs.tm, rhs.tm, result.hyps.tm]
          let proof ← mkAppM ``Iris.BI.BIBase.Entails.trans #[result.proof, step]
          return some { hyps, proof }
      | none =>
          match ← lhs.replace? X uniq replacement with
          | some result =>
              let hyps ← JHyps.mkTensor X result.hyps rhs
              let step ← mkAppM ``CRIS.biproset_tensor_mono_l
                #[X, lhs.tm, result.hyps.tm, rhs.tm]
              let proof ← mkAppM ``Iris.BI.BIBase.Entails.trans #[result.proof, step]
              return some { hyps, proof }
          | none => return none

def addJHypInfo (stx : Syntax) (entry : JHyp) (isBinder := false) : MetaM Unit := do
  let lctx ← getLCtx
  let ty ← mkAppM ``Iris.ProofMode.HypMarker #[entry.value]
  addLocalVarInfo stx (lctx.mkLocalDecl ⟨entry.uniq⟩ entry.name ty)
    (.fvar ⟨entry.uniq⟩) ty isBinder

def JHyps.findWithInfo (hyps : JHyps) (name : Ident) : MetaM JHyp := do
  let some entry := hyps.find? name.getId
    | throwError "unknown BiProset hypothesis {name}"
  addJHypInfo name entry
  return entry

def parseJGoal? (goal : Expr) : MetaM (Option JGoal) := do
  let goal ← instantiateMVars goal
  let some args := exprAppArgs? goal ``CRIS.bpenv_entails
    | return none
  guard (args.size ≥ 3)
  let X := args[args.size - 3]!
  let Γ := args[args.size - 2]!
  let Q := args[args.size - 1]!
  let some hyps ← parseJHyps? X Γ
    | return none
  return some { X, hyps, Q }

def parseMorphism? (P : Expr) : Option (Expr × Expr × Expr) := do
  let args ← exprAppArgs? P ``CRIS.BiProset.proset_hom
  guard (args.size ≥ 3)
  return (args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!)

/-- Recover a morphism whose concrete relation has unfolded away the
`BiProset.proset_hom` projection. -/
def parseMorphismWithExplicit? (X P : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  if let some morphism := parseMorphism? P then
    return some morphism
  let args := P.getAppArgs
  if args.size < 2 then
    return none
  let x := args[args.size - 2]!
  let y := args[args.size - 1]!
  let candidate ← try
      mkAppM ``CRIS.BiProset.proset_hom #[X, x, y]
    catch _ =>
      return none
  unless ← isDefEq candidate P do
    return none
  return some (X, x, y)

def expectJGoal (goal : Expr) : MetaM JGoal := do
  let some jgoal ← parseJGoal? goal
    | throwError "BiProset proof mode has not been started"
  return jgoal

def entailsSides (P : Expr) : MetaM (Expr × Expr) := do
  let P ← instantiateMVars P
  if let some args := exprAppArgs? P ``Iris.BI.BIBase.Entails then
    if args.size ≥ 2 then
      return (args[args.size - 2]!, args[args.size - 1]!)
  let P ← whnf P
  let args := P.getAppArgs
  if args.size < 2 then throwError "malformed BI entailment {P}"
  return (args[args.size - 2]!, args[args.size - 1]!)

def applyEntailsLemma (mvar : MVarId) (g : IrisGoal)
    (lemma : Expr) : ProofModeM MVarId := do
  let lemma ← instantiateMVars lemma
  let (lhs, rhs) ← entailsSides (← inferType lemma)
  let goal ← instantiateMVars g.goal
  unless ← isDefEq rhs goal do
    throwError "BiProset rule concludes {rhs}, but the goal is {goal}"
  let some lhsQ ← checkTypeQ lhs g.prop
    | throwError "BiProset rule premise {lhs} is not an Iris proposition"
  let sub ← addBIGoal g.hyps lhsQ
  let proof ← mkAppM ``Iris.BI.BIBase.Entails.trans #[sub, lemma]
  mvar.assign proof
  return sub.mvarId!

def addCurrentGoal (mvar : MVarId) : ProofModeM Unit :=
  addMVarGoal mvar

def mkJGoalExpr (X : Expr) (hyps : JHyps) (Q : Expr) : MetaM Expr :=
  mkAppM ``CRIS.bpenv_entails #[X, hyps.tm, Q]

def replaceJGoal (mvar : MVarId) (g : IrisGoal)
    (X : Expr) (hyps : JHyps) (Q : Expr) : ProofModeM Unit := do
  let goal ← mkJGoalExpr X hyps Q
  let some goalQ ← checkTypeQ goal g.prop
    | throwError "internal BiProset goal type mismatch"
  unless ← isDefEq g.goal goalQ do
    throwError "internal BiProset metadata update changed the semantic goal"
  mvar.setType (IrisGoal.toExpr { g with goal := goalQ })
  addCurrentGoal mvar

syntax biProsetGoalStx :=
  ppDedent(ppLine biProsetHyp)*
  ppDedent(ppLine "⊢ " term)

open Lean.PrettyPrinter
open Lean.PrettyPrinter.Delaborator
open Lean.PrettyPrinter.Delaborator.SubExpr

abbrev BiProsetHypStx := TSyntax `biProsetHyp

partial def delabIrisHypotheses {u prop bi s}
    (hyps : @Hyps u prop bi s)
    (acc : NameMap Nat × Array BiProsetHypStx) :
    DelabM (NameMap Nat × Array BiProsetHypStx) := do
  match hyps with
  | .emp _ => pure acc
  | .hyp _ name _ p ty _ =>
      let mut (map, acc) := acc
      let (idx, name') ← if let some idx := map.find? name then
        pure (idx + 1, name.appendAfter <|
          if idx == 0 then "✝" else "✝" ++ idx.toSuperscriptString)
      else
        pure (0, name)
      let ty ← unpackIprop (← delab ty)
      let stx ← if isTrue p then
        `(biProsetHyp| □$(mkIdent name') : $ty:term)
      else
        `(biProsetHyp| ∗$(mkIdent name') : $ty:term)
      pure (map.insert name idx, acc.push stx)
  | .sep _ _ _ _ lhs rhs =>
      delabIrisHypotheses lhs (← delabIrisHypotheses rhs acc)

def delabJHypotheses (hyps : JHyps)
    (acc : NameMap Nat × Array BiProsetHypStx) :
    DelabM (NameMap Nat × Array BiProsetHypStx) := do
  let mut (map, out) := acc
  for entry in hyps.toArray do
    let (idx, name') ← if let some idx := map.find? entry.name then
      pure (idx + 1, entry.name.appendAfter <|
        if idx == 0 then "✝" else "✝" ++ idx.toSuperscriptString)
    else
      pure (0, entry.name)
    let ty ← delab entry.value
    let stx ← `(biProsetHyp| ⊗$(mkIdent name') : $ty:term)
    map := map.insert entry.name idx
    out := out.push stx
  return (map, out)

@[delab app.Iris.ProofMode.Entails']
def delabBiProsetGoal : Delab := do
  let expr ← instantiateMVars <| ← getExpr
  let some { hyps, goal, .. } := parseIrisGoal? expr
    | failure
  let some jgoal ← parseJGoal? goal
    | failure
  let (names, irisHyps) ← delabIrisHypotheses hyps ({}, #[])
  let (_, jhyps) ← delabJHypotheses jgoal.hyps (names, #[])
  let goal ← delab jgoal.Q
  return ⟨← `(biProsetGoalStx| $irisHyps.reverse* $jhyps* ⊢ $goal:term)⟩

def jStartCore (Xstx? : Option Term := none) : TacticM Unit := do
  let explicitX? ← Xstx?.mapM fun Xstx => do
    instantiateMVars (← elabTerm Xstx none (mayPostpone := true))
  ProofModeM.runTactic `jstart fun mvar g => do
    let goal ← instantiateMVars g.goal
    if let some jgoal ← parseJGoal? goal then
      if let some explicitX := explicitX? then
        unless ← isDefEq explicitX jgoal.X do
          throwError "jstart: current goal uses a different BiProset"
      addCurrentGoal mvar
      return
    let morphism? ← match explicitX? with
      | some explicitX => parseMorphismWithExplicit? explicitX goal
      | none => pure (parseMorphism? goal)
    let some (X, x, Q) := morphism?
      | throwError "jstart: not a BiProset entailment: {goal}"
    if let some explicitX := explicitX? then
      unless ← isDefEq explicitX X do
        throwError "jstart: goal is not a morphism of {explicitX}"
    let name ← mkFreshUserName `x
    let uniq ← mkFreshId
    replaceJGoal mvar g X (JHyps.mkHyp name uniq x) Q

def jStopCore : TacticM Unit := do
  ProofModeM.runTactic `jstop fun mvar g => do
    let ⟨X, hyps, Q⟩ ← expectJGoal g.goal
    let compact ← hyps.compact X
    let stripped ← compact.hyps.stripTm X
    let lemma ← mkAppM ``CRIS.bpenv_stop
      #[X, hyps.tm, stripped, Q, compact.proof]
    let _ ← applyEntailsLemma mvar g lemma

def jUnitIntroCore : TacticM Unit := do
  jStartCore
  ProofModeM.runTactic `junit_intro fun mvar g => do
    let ⟨X, hyps, Q⟩ ← expectJGoal g.goal
    let compact ← hyps.compact X
    unless compact.count = 0 do
      throwError "junit_intro: BiProset context is not empty"
    let unit ← mkJUnit X
    unless ← isDefEq Q unit do
      throwError "junit_intro: goal is not the monoidal unit: {Q}"
    let _ ← applyEntailsLemma mvar g compact.proof
  evalTactic (← `(tactic| iemp_intro))

def jRenameUniqCore (uniq newName : Name)
    (ref? : Option Syntax := none) : TacticM Unit := do
  jStartCore
  ProofModeM.runTactic `jrename fun mvar g => do
    let ⟨X, hyps, Q⟩ ← expectJGoal g.goal
    let some oldHyp := hyps.findUniq? uniq
      | throwError "BiProset hypothesis not found"
    let some hyps' ← hyps.rename X uniq newName
      | throwError "BiProset hypothesis not found"
    if let some ref := ref? then
      addJHypInfo ref { oldHyp with name := newName } (isBinder := true)
    replaceJGoal mvar g X hyps' Q

def jRenameCore (old : Ident) (new : TSyntax ``binderIdent) : TacticM Unit := do
  jStartCore
  let entry ← withMainContext do
    let (_, g) ← startProofMode (← getMainGoal)
    let jgoal ← expectJGoal g.goal
    jgoal.hyps.findWithInfo old
  let (newName, ref) ← getFreshName new
  jRenameUniqCore entry.uniq newName (some ref)

partial def jDestructCore (oldUniq : Name)
    (pat : iCasesPat) : TacticM Unit := do
  match pat.case with
  | .one name => do
      let (newName, ref) ← getFreshName name
      jRenameUniqCore oldUniq newName (some ref)
  | .clear =>
      jStartCore
      ProofModeM.runTactic `jcases fun mvar g => do
        let ⟨X, hyps, Q⟩ ← expectJGoal g.goal
        let some entry := hyps.findUniq? oldUniq
          | throwError "jcases: BiProset hypothesis not found"
        let unit ← mkJUnit X
        unless ← isDefEq entry.value unit do
          throwError "jcases: {entry.name} is not the monoidal unit"
        let some hyps' ← hyps.replaceMeta X oldUniq (.unit unit)
          | throwError "jcases: BiProset hypothesis not found"
        replaceJGoal mvar g X hyps' Q
  | .conjunction [pat1, pat2] =>
      jStartCore
      let (first, second) ← ProofModeM.runTactic `jcases fun mvar g => do
        let ⟨X, hyps, Q⟩ ← expectJGoal g.goal
        let some entry := hyps.findUniq? oldUniq
          | throwError "jcases: BiProset hypothesis not found"
        let some (x1, x2) ← parseTensor? X entry.value
          | throwError "jcases: {entry.name} does not contain a tensor"
        let firstName ← mkFreshUserName `x
        let firstUniq ← mkFreshId
        let secondName ← mkFreshUserName `x
        let secondUniq ← mkFreshId
        let replacement ← JHyps.mkTensor X
          (JHyps.mkHyp firstName firstUniq x1)
          (JHyps.mkHyp secondName secondUniq x2)
        let some hyps' ← hyps.replaceMeta X oldUniq replacement
          | throwError "jcases: BiProset hypothesis not found"
        replaceJGoal mvar g X hyps' Q
        return (firstUniq, secondUniq)
      jDestructCore first pat1
      jDestructCore second pat2
  | _ =>
      throwError "jcases: unsupported BiProset introduction pattern"

def jIntroCore (Xstx? : Option Term) (pat : iCasesPat) : TacticM Unit := do
  jStartCore Xstx?
  let entry ← withMainContext do
    let (_, g) ← startProofMode (← getMainGoal)
    let jgoal ← expectJGoal g.goal
    let some entry := jgoal.hyps.onlyHyp?
      | throwError "jintro: BiProset context is not a singleton"
    return entry
  jDestructCore entry.uniq pat

structure ClassifiedHyps where
  iris : NameSet := {}
  jhyps : NameSet := {}

def classifyHyps {u} {prop : Q(Type u)} {bi : Q(BI $prop)} {e}
    (hyps : Hyps bi e) (jhyps : JHyps) (names : Array Ident) :
    MetaM ClassifiedHyps := do
  let mut out : ClassifiedHyps := {}
  for name in names do
    let jhyp? := jhyps.find? name.getId
    let ihyp? := hyps.find? name.getId
    if jhyp?.isSome && ihyp?.isSome then
      throwError "BiProset selector {name} is ambiguous"
    if let some jhyp := jhyp? then
      addJHypInfo name jhyp
      out := { out with jhyps := out.jhyps.insert jhyp.uniq }
    else if let some (ivar, ty) := ihyp? then
      addHypInfo name name.getId ivar prop ty
      out := { out with iris := out.iris.insert ivar.name }
    else
      throwError "BiProset selector {name} was not found"
  return out

inductive JSplitSide where
  | left
  | right
deriving BEq

def assignSplitProof (mvar : MVarId) (splitPf m1 m2 lemma : Expr) : MetaM Unit := do
  let forward ← mkAppM ``Iris.BI.BIBase.BiEntails.mp #[splitPf]
  let branches ← mkAppM ``Iris.BI.sep_mono #[m1, m2]
  let proof ← mkAppM ``Iris.BI.BIBase.Entails.trans #[forward, branches]
  let proof ← mkAppM ``Iris.BI.BIBase.Entails.trans #[proof, lemma]
  mvar.assign proof

def jSplitCore (side : JSplitSide) (names : Array Ident)
    (allToSelectedSide : Bool := false) : TacticM Unit := do
  jStartCore
  ProofModeM.runTactic `jsplit fun mvar g => do
    let ⟨X, hyps, Q⟩ ← expectJGoal g.goal
    let some (x, y) ← parseTensor? X Q
      | throwError "jsplit: goal does not contain a tensor"
    let classified ← classifyHyps g.hyps hyps names
    let selectedJ := if allToSelectedSide then
        hyps.uniqs.foldl (init := ({} : NameSet)) (fun out uniq => out.insert uniq)
      else
        classified.jhyps
    let selectedIris := if allToSelectedSide then
        (g.hyps.spatialIVarIds .topToBottom).foldl (init := ({} : NameSet)) (fun out ivar => out.insert ivar.name)
      else
        classified.iris
    let part ← hyps.partitionCompact X selectedJ
    let selectedGoRight := side == .right
    let ⟨_, _, lhs, rhs, splitPf⟩ :=
      g.hyps.split g.bi (fun _ uniq => selectedIris.contains uniq.name == selectedGoRight)
    match side with
    | .left =>
        let goal1 ← mkJGoalExpr X part.lhs x
        let goal2 ← mkJGoalExpr X part.rhs y
        let some goal1 ← checkTypeQ goal1 g.prop
          | throwError "internal jsplit goal type mismatch"
        let some goal2 ← checkTypeQ goal2 g.prop
          | throwError "internal jsplit goal type mismatch"
        let m1 ← addBIGoal lhs goal1
        let m2 ← addBIGoal rhs goal2
        let lemma ← mkAppM ``CRIS.bpenv_partition_entails
          #[X, hyps.tm, part.lhs.tm, part.rhs.tm, x, y, part.proof]
        assignSplitProof mvar splitPf m1 m2 lemma
    | .right =>
        let goal1 ← mkJGoalExpr X part.rhs x
        let goal2 ← mkJGoalExpr X part.lhs y
        let some goal1 ← checkTypeQ goal1 g.prop
          | throwError "internal jsplit goal type mismatch"
        let some goal2 ← checkTypeQ goal2 g.prop
          | throwError "internal jsplit goal type mismatch"
        let m1 ← addBIGoal lhs goal1
        let m2 ← addBIGoal rhs goal2
        let lemma ← mkAppM ``CRIS.bpenv_partition_entails_right
          #[X, hyps.tm, part.lhs.tm, part.rhs.tm, x, y, part.proof]
        assignSplitProof mvar splitPf m1 m2 lemma

def jFrameHypCore (uniq : Name) : TacticM Unit := do
  jStartCore
  ProofModeM.runTactic `jframe fun mvar g => do
    let ⟨X, hyps, P⟩ ← expectJGoal g.goal
    let some selectedHyp := hyps.findUniq? uniq
      | throwError "jframe: BiProset hypothesis not found"
    let part ← hyps.partitionCompact X (({} : NameSet).insert uniq)
    let some isolated := part.lhs.onlyHyp?
      | throwError "jframe: could not isolate BiProset hypothesis {selectedHyp.name}"
    unless isolated.uniq == uniq do
      throwError "jframe: could not isolate BiProset hypothesis {selectedHyp.name}"
    let R := isolated.value
    let Q ← mkFreshExprMVar (← inferType P)
    let PForTC ← match ← parseTensor? X P with
      | some (P₁, P₂) => mkJTensor X P₁ P₂
      | none => pure P
    let frameTy ← mkAppM ``CRIS.BiProsetFrame #[X, R, PForTC, Q]
    let directFrame? ← if ← isDefEq R P then
        let unit ← mkJUnit X
        Q.mvarId!.assign unit
        pure (some (← mkAppM ``CRIS.biproset_frame_here #[X, R]))
      else
        match ← parseTensor? X P with
        | none => pure none
        | some (P₁, P₂) =>
            if ← isDefEq R P₁ then
              Q.mvarId!.assign P₂
              pure (some (← mkAppM ``CRIS.biproset_frame_tensor_l #[X, R, P₂]))
            else if ← isDefEq R P₂ then
              Q.mvarId!.assign P₁
              pure (some (← mkAppM ``CRIS.biproset_frame_tensor_r #[X, R, P₁]))
            else
              pure none
    let frame ← match directFrame? with
      | some frame => pure frame
      | none => try
          synthInstance frameTy
        catch _ =>
          throwError "jframe: cannot frame BiProset hypothesis {selectedHyp.name}"
    Term.synthesizeSyntheticMVarsNoPostponing (ignoreStuckTC := true)
    let Q ← instantiateMVars Q
    let lemma ← mkAppM ``CRIS.bpenv_frame
      #[X, hyps.tm, part.rhs.tm, R, P, Q, part.proof]
    let lemma := mkApp lemma frame
    let _ ← applyEntailsLemma mvar g lemma

def tryJUnitIntro : TacticM Unit := do
  let saved ← saveState
  try
    jUnitIntroCore
  catch _ =>
    restoreState saved

def jFrameNamedCore (names : Array Ident) : TacticM Unit := do
  if names.isEmpty then throwError "jframe: expected at least one BiProset hypothesis"
  for name in names do
    let entry ← withMainContext do
      let (_, g) ← startProofMode (← getMainGoal)
      let jgoal ← expectJGoal g.goal
      jgoal.hyps.findWithInfo name
    jFrameHypCore entry.uniq
    if (← getGoals).isEmpty then return
    tryJUnitIntro

def jFrameAnyCore : TacticM Unit := do
  jStartCore
  let uniqs ← withMainContext do
    let (_, g) ← startProofMode (← getMainGoal)
    let jgoal ← expectJGoal g.goal
    return jgoal.hyps.toArray.reverse.map (·.uniq)
  for uniq in uniqs do
    if (← getGoals).isEmpty then return
    let saved ← saveState
    try
      jFrameHypCore uniq
      tryJUnitIntro
    catch _ =>
      restoreState saved
  if !(← getGoals).isEmpty then tryJUnitIntro

def jApplyBpenvCore (uniq : Name) : TacticM Unit := do
  jStartCore
  ProofModeM.runTactic `japply fun mvar g => do
    let ⟨X, hyps, Q⟩ ← expectJGoal g.goal
    let compact ← hyps.compact X
    let some entry := compact.hyps.onlyHyp?
      | throwError "japply: selected BiProset hypothesis is not the only hypothesis"
    unless entry.uniq == uniq do
      throwError "japply: selected BiProset hypothesis is not the only hypothesis"
    unless ← isDefEq entry.value Q do
      throwError "japply: BiProset hypothesis {entry.name} does not match the goal"
    let _ ← applyEntailsLemma mvar g compact.proof
  evalTactic (← `(tactic| iemp_intro))

def jApplyMorphismCore (pmt : PMTerm) : TacticM Unit := do
  jStartCore
  ProofModeM.runTactic `japply fun mvar g => do
    let ⟨X, hyps, Q⟩ ← expectJGoal g.goal
    let ⟨_, hyps', p, out, pf⟩ ← iHave g.hyps g.goal pmt true
    let out ← instantiateMVars out
    let some (X', x, y) ← parseMorphismWithExplicit? X out
      | throwError "japply: expected a BiProset morphism, got {out}"
    unless ← isDefEq X X' do
      throwError "japply: morphism belongs to a different BiProset"
    unless ← isDefEq y Q do
      throwError "japply: morphism target does not match the goal"
    let next ← mkJGoalExpr X hyps x
    let some next ← checkTypeQ next g.prop
      | throwError "internal japply goal type mismatch"
    let sub ← addBIGoal hyps' next
    let rule ← mkAppM ``CRIS.jApply_morphism_rule #[X, hyps.tm, x, y, p, sub]
    let proof := mkApp pf rule
    mvar.assign proof

def jApplyCore (pmt : PMTerm) : TacticM Unit := do
  let maybeName? ← if pmt.spats.isEmpty then
      match pmt.term with
      | `(term| $id:ident) => pure (some id)
      | _ => pure none
    else
      pure none
  if let some name := maybeName? then
    let jhyp? ← withMainContext do
      let (_, g) ← startProofMode (← getMainGoal)
      let some jgoal ← parseJGoal? g.goal
        | return none
      return jgoal.hyps.find? name.getId
    if let some jhyp := jhyp? then
      addJHypInfo name jhyp
      jApplyBpenvCore jhyp.uniq
      return
  jApplyMorphismCore pmt

def focusAndRewriteGoal (target : MVarId) (action : TacticM Unit) : TacticM Unit := do
  let original ← getGoals
  unless original.contains target do
    throwError "internal BiProset tactic goal-ordering error"
  setGoals [target]
  action
  let replacement ← getGoals
  let rewritten := original.flatMap fun goal =>
    if goal == target then replacement else [goal]
  setGoals rewritten

def jAssertCore (Pstx : Term) (names : Array Ident)
    (pat : iCasesPat) : TacticM Unit := do
  jStartCore
  let (m2, Hnew) ← ProofModeM.runTactic `jassert fun mvar g => do
    let ⟨X, hyps, Q⟩ ← expectJGoal g.goal
    let objTy ← inferType Q
    let P ← instantiateMVars (← elabTerm Pstx (some objTy) (mayPostpone := true))
    let classified ← classifyHyps g.hyps hyps names
    let part ← hyps.partitionCompact X classified.jhyps
    let HnewName ← mkFreshUserName `x
    let HnewUniq ← mkFreshId
    let Hnew := JHyps.mkHyp HnewName HnewUniq P
    let Γcont ← JHyps.mkTensor X part.rhs Hnew
    let ⟨_, _, lhs, rhs, splitPf⟩ :=
      g.hyps.split g.bi (fun _ uniq => !classified.iris.contains uniq.name)
    let goal1 ← mkJGoalExpr X part.lhs P
    let goal2 ← mkJGoalExpr X Γcont Q
    let some goal1 ← checkTypeQ goal1 g.prop
      | throwError "internal jassert goal type mismatch"
    let some goal2 ← checkTypeQ goal2 g.prop
      | throwError "internal jassert goal type mismatch"
    let m1 ← addBIGoal lhs goal1
    let m2 ← addBIGoal rhs goal2
    let lemma ← mkAppM ``CRIS.bpenv_assert
      #[X, hyps.tm, part.lhs.tm, part.rhs.tm, P, Q, part.proof]
    assignSplitProof mvar splitPf m1 m2 lemma
    return (m2.mvarId!, HnewUniq)
  focusAndRewriteGoal m2 (jDestructCore Hnew pat)

def findJHypByValue (hyps : JHyps) (x : Expr) : MetaM (Option JHyp) := do
  for entry in hyps.toArray.reverse do
    if ← isDefEq entry.value x then return some entry
  return none

def jPoseSingleCore (pmt : PMTerm) (requested? : Option Name)
    (pat : iCasesPat) : TacticM Unit := do
  jStartCore
  let (sub, Hnew) ← ProofModeM.runTactic `jpose fun mvar g => do
    let ⟨X, hyps, Q⟩ ← expectJGoal g.goal
    let ⟨_, hyps', p, out, pf⟩ ← iHave g.hyps g.goal pmt true
    let out ← instantiateMVars out
    let some (X', x, y) ← parseMorphismWithExplicit? X out
      | throwError "jpose: expected a BiProset morphism, got {out}"
    unless ← isDefEq X X' do
      throwError "jpose: morphism belongs to a different BiProset"
    let entry ← match requested? with
      | some name =>
          let some entry := hyps.find? name
            | throwError "jpose: BiProset hypothesis {name} not found"
          pure entry
      | none =>
          let some entry ← findJHypByValue hyps x
            | throwError "jpose: morphism source not found in BiProset context"
          pure entry
    unless ← isDefEq entry.value x do
      throwError "jpose: morphism source does not match {entry.name}"
    let HnewName ← mkFreshUserName `x
    let HnewUniq ← mkFreshId
    let Hnew := JHyps.mkHyp HnewName HnewUniq y
    let some replaced ← hyps.replace? X entry.uniq Hnew
      | throwError "jpose: BiProset hypothesis {entry.name} not found"
    let next ← mkJGoalExpr X replaced.hyps Q
    let some next ← checkTypeQ next g.prop
      | throwError "internal jpose goal type mismatch"
    let sub ← addBIGoal hyps' next
    let rule ← mkAppM ``CRIS.jPose_morphism_rule
      #[X, hyps.tm, replaced.hyps.tm, x, y, Q, p, replaced.proof, sub]
    let proof := mkApp pf rule
    mvar.assign proof
    return (sub.mvarId!, HnewUniq)
  focusAndRewriteGoal sub (jDestructCore Hnew pat)

def jPoseManyCore (pmt : PMTerm) (names : Array Ident)
    (pat : iCasesPat) : TacticM Unit := do
  if names.isEmpty then
    throwError "jpose: expected at least one selected BiProset hypothesis"
  jStartCore
  let (sub, Hnew) ← ProofModeM.runTactic `jpose fun mvar g => do
    let ⟨X, hyps, Q⟩ ← expectJGoal g.goal
    let classified ← classifyHyps g.hyps hyps names
    unless classified.iris.isEmpty do
      throwError "jpose: the selection contains Iris proof-mode hypotheses"
    let ⟨_, hyps', p, out, pf⟩ ← iHave g.hyps g.goal pmt true
    let out ← instantiateMVars out
    let some (X', x, y) ← parseMorphismWithExplicit? X out
      | throwError "jpose: expected a BiProset morphism, got {out}"
    unless ← isDefEq X X' do
      throwError "jpose: morphism belongs to a different BiProset"
    let part ← hyps.partitionCompact X classified.jhyps
    let HnewName ← mkFreshUserName `x
    let HnewUniq ← mkFreshId
    let Hnew := JHyps.mkHyp HnewName HnewUniq y
    let Γ' ← JHyps.mkTensor X part.rhs Hnew
    let replace ← mkAppM ``CRIS.biproset_tensor_mono_r
      #[X, part.rhs.tm, x, Hnew.tm]
    let ⟨_, _, lhs, rhs, splitPf⟩ :=
      hyps'.split g.bi (fun _ _ => true)
    let goal1 ← mkJGoalExpr X part.lhs x
    let goal2 ← mkJGoalExpr X Γ' Q
    let some goal1 ← checkTypeQ goal1 g.prop
      | throwError "internal jpose goal type mismatch"
    let some goal2 ← checkTypeQ goal2 g.prop
      | throwError "internal jpose goal type mismatch"
    let m1 ← addBIGoal lhs goal1
    let m2 ← addBIGoal rhs goal2
    let rule ← mkAppM ``CRIS.jPose_selected_rule
      #[X, hyps.tm, part.lhs.tm, part.rhs.tm, Γ'.tm, x, y, Q, p,
        part.proof, replace, splitPf, m1, m2]
    let proof := mkApp pf rule
    mvar.assign proof
    return (m2.mvarId!, HnewUniq)
  focusAndRewriteGoal sub (jDestructCore Hnew pat)

elab "jstart" : tactic => jStartCore
elab "jstart" "(" X:term ")" : tactic => jStartCore (some X)
elab "jstop" : tactic => jStopCore
elab "junit_intro" : tactic => jUnitIntroCore

elab "jrename" old:ident "=>" new:binderIdent : tactic =>
  jRenameCore old new

elab "jcases" old:ident "with" pat:icasesPat : tactic => do
  jStartCore
  let entry ← withMainContext do
    let (_, g) ← startProofMode (← getMainGoal)
    let jgoal ← expectJGoal g.goal
    jgoal.hyps.findWithInfo old
  jDestructCore entry.uniq (← liftMacroM <| iCasesPat.parse pat)

elab "jintro" pat:icasesPat : tactic => do
  jIntroCore none (← liftMacroM <| iCasesPat.parse pat)

elab "jintro" "(" X:term ")" pat:icasesPat : tactic => do
  jIntroCore (some X) (← liftMacroM <| iCasesPat.parse pat)

elab "jintro" ipats:(colGt introPat)+ "⊗" pat:icasesPat : tactic => do
  evalTactic (← `(tactic| iintro $ipats*))
  jIntroCore none (← liftMacroM <| iCasesPat.parse pat)

elab "jsplitl" "[" names:(colGt ident)* "]" : tactic =>
  jSplitCore .left names
elab "jsplitr" "[" names:(colGt ident)* "]" : tactic =>
  jSplitCore .right names
elab "jsplitl" : tactic => jSplitCore .left #[] true
elab "jsplitr" : tactic => jSplitCore .right #[] true

elab "jframe" names:(colGt ident)+ : tactic =>
  jFrameNamedCore names
elab "jframe" : tactic => jFrameAnyCore

elab "japply" colGt pmt:pmTerm : tactic => do
  jApplyCore (← liftMacroM <| PMTerm.parse pmt)

elab "jassert" P:term "with" "[" names:(colGt ident)* "]"
    "as" pat:icasesPat : tactic => do
  jAssertCore P names (← liftMacroM <| iCasesPat.parse pat)

elab "jpose" pmt:pmTerm "with" H:ident "as" pat:icasesPat : tactic => do
  jPoseSingleCore (← liftMacroM <| PMTerm.parse pmt) (some H.getId)
    (← liftMacroM <| iCasesPat.parse pat)

elab "jpose" pmt:pmTerm "with" "[" names:(colGt ident)+ "]"
    "as" pat:icasesPat : tactic => do
  jPoseManyCore (← liftMacroM <| PMTerm.parse pmt) names
    (← liftMacroM <| iCasesPat.parse pat)

elab "jpose" pmt:pmTerm "as" pat:icasesPat : tactic => do
  jPoseSingleCore (← liftMacroM <| PMTerm.parse pmt) none
    (← liftMacroM <| iCasesPat.parse pat)

macro "jStartProof" : tactic => `(tactic| jstart)
macro "jStartProof" "(" X:term ")" : tactic => `(tactic| jstart ($X))
macro "jStartProofIn" X:term : tactic => `(tactic| jstart ($X))
macro "jStopProof" : tactic => `(tactic| jstop)
macro "jUnitIntro" : tactic => `(tactic| junit_intro)
macro "jDestruct" H:ident "as" pat:icasesPat : tactic =>
  `(tactic| jcases $H with $pat)
macro "jIntros" pat:icasesPat : tactic => `(tactic| jintro $pat)
elab "jIntros" ipat:introPat pat:icasesPat : tactic => do
  evalTactic (← `(tactic| iintro $ipat))
  jIntroCore none (← liftMacroM <| iCasesPat.parse pat)
macro "jIntros" "(" X:term ")" pat:icasesPat : tactic =>
  `(tactic| jintro ($X) $pat)
macro "jSplitL" "[" names:(colGt ident)* "]" : tactic =>
  `(tactic| jsplitl [$names*])
macro "jSplitR" "[" names:(colGt ident)* "]" : tactic =>
  `(tactic| jsplitr [$names*])
macro "jSplitL" : tactic => `(tactic| jsplitl)
macro "jSplitR" : tactic => `(tactic| jsplitr)
macro "jFrame" names:(colGt ident)+ : tactic => `(tactic| jframe $names*)
macro "jFrame" : tactic => `(tactic| jframe)
macro "jApply" colGt pmt:pmTerm : tactic => `(tactic| japply $pmt)
macro "jAssert" P:term "with" "[" names:(colGt ident)* "]"
    "as" pat:icasesPat : tactic =>
  `(tactic| jassert $P with [$names*] as $pat)
macro "jPoseProof" pmt:pmTerm "with" H:ident "as" pat:icasesPat : tactic =>
  `(tactic| jpose $pmt with $H as $pat)
macro "jPoseProof" pmt:pmTerm "with" "[" names:(colGt ident)+ "]"
    "as" pat:icasesPat : tactic =>
  `(tactic| jpose $pmt with [$names*] as $pat)
macro "jPoseProof" pmt:pmTerm "as" pat:icasesPat : tactic =>
  `(tactic| jpose $pmt as $pat)

end CRIS.ProofMode
