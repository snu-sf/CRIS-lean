/-
Copyright (c) Software Foundations Lab and The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.BI

/-! Additional laws of CRIS's discrete model of the Iris BI interface. -/

@[expose] public section

namespace CRIS

open Iris BI Iris.Std

universe u

@[rocq_alias cris.InternalEq]
class InternalEq (PROP : Type u) where
  internalEqCore : {A : Type u} → A → A → PROP

@[rocq_alias cris.internal_eq]
def internalEq [InternalEq PROP] {A : Type u} (a b : A) : PROP :=
  InternalEq.internalEqCore a b

@[rocq_alias cris.BiInternalEq]
class BIInternalEq (PROP : Type u) [BI PROP] extends InternalEq PROP where
  refl {A : Type u} {P : PROP} (a : A) : P ⊢ CRIS.internalEq a a
  rewrite {A : Type u} (a b : A) (Ψ : A → PROP) : CRIS.internalEq a b ⊢ Ψ a → Ψ b

/-- Plainly modality mixin, ported in the no-SBI/no-setoid style of the
CRIS-facing Coq fork. -/
@[rocq_alias cris.BiPlainly]
class BIPlainly (PROP : Type u) [BI PROP] extends BIBase.Plainly PROP where
  mono {P Q : PROP} : (P ⊢ Q) → ■ P ⊢ ■ Q
  elim_persistently {P : PROP} : ■ P ⊢ <pers> P
  idemp_2 {P : PROP} : ■ P ⊢ ■ ■ P
  forall_2 {A : Type u} (Ψ : A → PROP) : (∀ a, ■ Ψ a) ⊢ ■ (∀ a, Ψ a)
  impl_plainly {P Q : PROP} : (■ P → ■ Q) ⊢ ■ (■ P → Q)
  emp_intro {P : PROP} : P ⊢ ■ emp
  absorb {P Q : PROP} : ■ P ∗ Q ⊢ ■ P
  later_1 {P : PROP} : ▷ ■ P ⊢ ■ ▷ P
  later_2 {P : PROP} : ■ ▷ P ⊢ ▷ ■ P

@[rocq_alias cris.BiPersistentlyImplPlainly]
class BIPersistentlyImplPlainly (PROP : Type u) [BI PROP] [BIPlainly PROP] where
  persistently_impl_plainly {P Q : PROP} : (■ P → <pers> Q) ⊢ <pers> (■ P → Q)

/-- Plainly distributes over existential quantification from left to right.

This is the setoid-free Lean counterpart of Iris's `BiPlainlyExist` class.
As elsewhere in this CRIS port, the quantified type uses the carrier universe
to preserve the project's monomorphic universe convention. -/
@[rocq_alias cris.BiPlainlyExist]
class BIPlainlyExist (PROP : Type u) [BI PROP] [BIPlainly PROP] where
  plainly_exist_1 {A : Type u} (Ψ : A → PROP) : ■ (∃ a, Ψ a) ⊢ ∃ a, ■ Ψ a

class BIBUpdatePlainly (PROP : Type _) [BI PROP] [BIUpdate PROP] [BIPlainly PROP] where
  bupd_plainly {P : PROP} : (|==> ■ P) ⊢ P

theorem bupd_elim_plain [BI PROP] [BIUpdate PROP] [BIPlainly PROP] [BIBUpdatePlainly PROP]
    {P : PROP} [Plain P] : (|==> P) ⊢ P :=
  (BIUpdate.mono Plain.plain).trans BIBUpdatePlainly.bupd_plainly

end CRIS

namespace Iris
open BI Iris.Std
/-- Law-only mixin for a basic-update operation.  Rocq Iris keeps this
separate from the transparent `BiBUpd` bundle; Lean's `BIUpdate` normally
combines both pieces, so this adapter preserves the same opacity boundary. -/
structure BIUpdateMixin (PROP : Type _) [BI PROP] (bupd : PROP → PROP) where
  intro {P : PROP} : P ⊢ bupd P
  mono {P Q : PROP} : (P ⊢ Q) → bupd P ⊢ bupd Q
  trans {P : PROP} : bupd (bupd P) ⊢ bupd P
  frame_r {P R : PROP} : bupd P ∗ R ⊢ bupd iprop(P ∗ R)

/-- Assemble the transparent `BIUpdate` bundle from an operation and its
opaque law mixin. -/
@[reducible] def BIUpdate.ofMixin [BI PROP] (bupd : PROP → PROP)
    [OFE.Discrete PROP]
    (mixin : BIUpdateMixin PROP bupd) : BIUpdate PROP where
  bupd := bupd
  intro := mixin.intro
  mono := mixin.mono
  trans := mixin.trans
  frame_right := mixin.frame_r

/-- Law-only mixin for a fancy-update operation.  Rocq Iris keeps this
separate from the transparent `BiFUpd` bundle; this mirrors
`BIUpdateMixin` above and preserves that opacity boundary for clients whose
fancy update is parameterized before it is installed as an instance. -/
structure BIFUpdateMixin (PROP : Type _) [BI PROP]
    (fupd : CoPset → CoPset → PROP → PROP) where
  subset {E1 E2 : CoPset} :
    E2 ⊆ E1 → ⊢@{PROP} fupd E1 E2 (fupd E2 E1 (emp : PROP))
  except0 {E1 E2 : CoPset} {P : PROP} :
    (◇ fupd E1 E2 P) ⊢ fupd E1 E2 P
  mono {E1 E2 : CoPset} {P Q : PROP} :
    (P ⊢ Q) → fupd E1 E2 P ⊢ fupd E1 E2 Q
  trans {E1 E2 E3 : CoPset} {P : PROP} :
    fupd E1 E2 (fupd E2 E3 P) ⊢ fupd E1 E3 P
  mask_frame_r' {E1 E2 Ef : CoPset} {P : PROP} :
    E1 ## Ef →
      fupd E1 E2 iprop(⌜E2 ## Ef⌝ → P) ⊢ fupd (E1 ∪ Ef) (E2 ∪ Ef) P
  frame_r {E1 E2 : CoPset} {P R : PROP} :
    iprop(fupd E1 E2 P ∗ R) ⊢ fupd E1 E2 iprop(P ∗ R)

/-- Assemble the transparent `BIFUpdate` bundle from an operation and its
opaque law mixin. -/
@[reducible] def BIFUpdate.ofMixin [BI PROP]
    (fupd : CoPset → CoPset → PROP → PROP)
    [OFE.Discrete PROP]
    (mixin : BIFUpdateMixin PROP fupd) : BIFUpdate PROP where
  fupd := fupd
  subset := mixin.subset
  except0 := mixin.except0
  mono := mixin.mono
  trans := mixin.trans
  mask_frame_right_strong := mixin.mask_frame_r'
  frame_right := mixin.frame_r

end Iris
