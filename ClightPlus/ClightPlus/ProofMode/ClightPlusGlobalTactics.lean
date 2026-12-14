/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.ClightPlusMemA
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! Select a suffix of global ownership, preserving its concrete block numbering. -/
namespace ClightPlus
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
noncomputable section
variable {«Σ» : GRA.{1}} [clightmemGS «Σ»]

@[rocq_alias permissions_skip]
theorem permissions_skip («public» : List String) (ge defs : GEnv.t.{0}) (n : Nat)
    (b : block) :
    genv_permissions («Σ» := «Σ») «public» ge defs b ⊢
      genv_permissions «public» ge (defs.drop n) ((Pos.succ^[n]) b) := by
  induction n generalizing defs b with
  | zero => exact Iris.BI.entails_refl
  | succ n ih =>
    cases defs with
    | nil => simp [genv_permissions]
    | cons hd defs =>
      rcases hd with ⟨name, gd⟩
      simp only [List.drop_succ_cons]
      rw [show (Pos.succ^[n + 1]) b = (Pos.succ^[n]) (Pos.succ b) from rfl]
      cases E : Any.downcast (T := globdef Clight.fundef Ctypes.type) gd with
      | none =>
        simp only [genv_permissions, E]
        iintro %H
        exact H.elim
      | some defn =>
        cases defn <;> simp only [genv_permissions, E] <;>
          (iintro ⟨_, H⟩; iapply (ih defs (Pos.succ b)); iexact H)
end
end ClightPlus
