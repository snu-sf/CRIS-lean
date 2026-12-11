/-
Copyright (c) 2026 Iris-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.Agree
public import CRIS.IrisCompat.Algebra.DFrac
public import CRIS.IrisCompat.Algebra.LocalUpdates
public import CRIS.IrisCompat.Algebra.ProofModeClasses
public import CRIS.IrisCompat.Algebra.Updates

meta import Iris.Std.RocqPorting

@[expose] public section

namespace Iris.Discrete

open Iris.Discrete.CMRA DFrac

noncomputable section

namespace DFracAgree

@[rocq_alias cris.dfrac_agreeR]
abbrev DFracAgreeR (F : Type _) [UFraction F] (A : Type _) := DFrac F × Agree A

@[rocq_alias cris.to_dfrac_agree]
def mk [UFraction F] (d : DFrac F) (a : A) : DFracAgreeR F A :=
  (d, Agree.toAgree a)

def mkFrac [UFraction F] (q : F) (a : A) : DFracAgreeR F A :=
  mk (DFrac.own q) a

variable {F : Type _} [UFraction F] {A : Type _}

@[rocq_alias cris.to_dfrac_agree_exclusive]
instance mk_exclusive (a : A) : Exclusive (mk (F := F) (DFrac.own (1 : F)) a) := by
  change Exclusive ((DFrac.own (1 : F), Agree.toAgree a) : DFracAgreeR F A)
  infer_instance

/-- `mk DFrac.discard a` is `CoreId`, mirroring `to_dfrac_agree_core_id` in
the Coq baseline (provided implicitly by `Prod`/`DFrac.discard` `CoreId`
instances). -/
@[rocq_alias cris.to_dfrac_agree_discard_core_id]
instance mk_discard_core_id (a : A) : CoreId (mk (F := F) DFrac.discard a) := by
  change CoreId ((DFrac.discard, Agree.toAgree a) : DFracAgreeR F A)
  infer_instance

@[rocq_alias cris.dfrac_agree_op]
theorem mk_op (d₁ d₂ : DFrac F) (a : A) :
    mk (d₁ • d₂) a = mk d₁ a • mk d₂ a := by
  unfold mk
  ext
  · rfl
  · exact (Agree.agree_idemp (Agree.toAgree a)).symm

theorem mkFrac_op (q₁ q₂ : F) (a : A) :
    mkFrac (q₁ + q₂) a = mkFrac q₁ a • mkFrac q₂ a := by
  unfold mkFrac
  exact mk_op (DFrac.own q₁) (DFrac.own q₂) a

@[rocq_alias cris.dfrac_agree_op_valid]
theorem op_valid (d₁ : DFrac F) (a₁ : A) (d₂ : DFrac F) (a₂ : A) :
    ✓ (mk d₁ a₁ • mk d₂ a₂) ↔ ✓ (d₁ • d₂) ∧ a₁ = a₂ := by
  unfold mk
  change (✓ (d₁ • d₂) ∧ ✓ (Agree.toAgree a₁ • Agree.toAgree a₂)) ↔
    ✓ (d₁ • d₂) ∧ a₁ = a₂
  rw [Agree.toAgree_op_valid]

@[rocq_alias cris.dfrac_agree_op_valid_L]
theorem op_valid_L (d₁ : DFrac F) (a₁ : A) (d₂ : DFrac F) (a₂ : A) :
    ✓ (mk d₁ a₁ • mk d₂ a₂) ↔ ✓ (d₁ • d₂) ∧ a₁ = a₂ :=
  op_valid d₁ a₁ d₂ a₂

theorem frac_op_valid (q₁ : F) (a₁ : A) (q₂ : F) (a₂ : A) :
    ✓ (mkFrac q₁ a₁ • mkFrac q₂ a₂) ↔ Fraction.Proper (q₁ + q₂) ∧ a₁ = a₂ :=
  op_valid (DFrac.own q₁) a₁ (DFrac.own q₂) a₂

theorem frac_op_valid_L (q₁ : F) (a₁ : A) (q₂ : F) (a₂ : A) :
    ✓ (mkFrac q₁ a₁ • mkFrac q₂ a₂) ↔ Fraction.Proper (q₁ + q₂) ∧ a₁ = a₂ :=
  frac_op_valid q₁ a₁ q₂ a₂

@[rocq_alias cris.dfrac_agree_included]
theorem included {d₁ d₂ : DFrac F} {a₁ a₂ : A} :
    mk d₁ a₁ ≼ mk d₂ a₂ ↔ d₁ ≼ d₂ ∧ a₁ = a₂ := by
  unfold mk
  rw [Prod.inc_iff, Agree.toAgree_included]

@[rocq_alias cris.dfrac_agree_included_L]
theorem included_L {d₁ d₂ : DFrac F} {a₁ a₂ : A} :
    mk d₁ a₁ ≼ mk d₂ a₂ ↔ d₁ ≼ d₂ ∧ a₁ = a₂ :=
  included

@[rocq_alias cris.dfrac_agree_update_2]
theorem update₂ {d₁ d₂ : DFrac F} {a₁ a₂ a' : A} (hd : d₁ • d₂ = DFrac.own (1 : F)) :
    mk d₁ a₁ • mk d₂ a₂ ~~>₀ mk d₁ a' • mk d₂ a' := by
  have hsrc : mk d₁ a₁ • mk d₂ a₂ =
      ((DFrac.own (1 : F), Agree.toAgree a₁ • Agree.toAgree a₂) :
        DFracAgreeR F A) := by
    unfold mk
    change (d₁ • d₂, Agree.toAgree a₁ • Agree.toAgree a₂) =
      (DFrac.own (1 : F), Agree.toAgree a₁ • Agree.toAgree a₂)
    ext
    · exact hd
    · rfl
  have hvalid : ✓ (mk d₁ a' • mk d₂ a') := by
    exact (op_valid d₁ a' d₂ a').mpr ⟨by rw [hd]; exact DFrac.valid_own_one, rfl⟩
  rw [hsrc]
  exact Update.exclusive hvalid

theorem frac_update₂ {q₁ q₂ : F} {a₁ a₂ a' : A} (hq : q₁ + q₂ = 1) :
    mkFrac q₁ a₁ • mkFrac q₂ a₂ ~~>₀ mkFrac q₁ a' • mkFrac q₂ a' := by
  apply update₂ (F := F) (A := A)
  change DFrac.own (q₁ + q₂) = DFrac.own (1 : F)
  rw [hq]

@[rocq_alias cris.dfrac_agree_persist]
theorem persist {d : DFrac F} {a : A} : mk d a ~~>₀ mk DFrac.discard a := by
  unfold mk
  exact Update.prod (DFrac.update_discard d) Update.id

namespace Frac

@[rocq_alias cris.to_frac_agree]
abbrev mk [UFraction F] (q : F) (a : A) : DFracAgreeR F A :=
  DFracAgree.mkFrac q a

variable {F : Type _} [UFraction F] {A : Type _}

@[rocq_alias cris.frac_agree_op]
theorem mk_op (q₁ q₂ : F) (a : A) :
    mk (q₁ + q₂) a = mk q₁ a • mk q₂ a :=
  DFracAgree.mkFrac_op q₁ q₂ a

@[rocq_alias cris.frac_agree_op_valid]
theorem op_valid (q₁ : F) (a₁ : A) (q₂ : F) (a₂ : A) :
    ✓ (mk q₁ a₁ • mk q₂ a₂) ↔ Fraction.Proper (q₁ + q₂) ∧ a₁ = a₂ :=
  DFracAgree.frac_op_valid q₁ a₁ q₂ a₂

@[rocq_alias cris.frac_agree_op_valid_L]
theorem op_valid_L (q₁ : F) (a₁ : A) (q₂ : F) (a₂ : A) :
    ✓ (mk q₁ a₁ • mk q₂ a₂) ↔ Fraction.Proper (q₁ + q₂) ∧ a₁ = a₂ :=
  op_valid q₁ a₁ q₂ a₂

@[rocq_alias cris.frac_agree_included]
theorem included {q₁ q₂ : F} {a₁ a₂ : A} :
    mk q₁ a₁ ≼ mk q₂ a₂ ↔ DFrac.own q₁ ≼ DFrac.own q₂ ∧ a₁ = a₂ :=
  DFracAgree.included

@[rocq_alias cris.frac_agree_included_L]
theorem included_L {q₁ q₂ : F} {a₁ a₂ : A} :
    mk q₁ a₁ ≼ mk q₂ a₂ ↔ DFrac.own q₁ ≼ DFrac.own q₂ ∧ a₁ = a₂ :=
  included

@[rocq_alias cris.frac_agree_update_2]
theorem update₂ {q₁ q₂ : F} {a₁ a₂ a' : A} (hq : q₁ + q₂ = 1) :
    mk q₁ a₁ • mk q₂ a₂ ~~>₀ mk q₁ a' • mk q₂ a' :=
  DFracAgree.frac_update₂ hq

end Frac

end DFracAgree

end

end Iris.Discrete
