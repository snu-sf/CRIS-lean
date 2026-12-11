/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.ConcRA
public import CRIS.Modules.Mod
public import CRIS.IrisSystem.Invariants
public import CRIS.IrisSystem.Lib.Allocs
public import Paco.paconotation

@[expose] public section

/-! # Contextual refinement

Lean port of `theories/simulations/ctxrefine/CtxRefine.v`.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Paco
open scoped itreeS.ITreeNotations

universe g

@[rocq_alias refines_lmod]
def refines_lmod {«Σ» : Type (g+1)} (ms_tgt ms_src : LMod.t.{g} «Σ») : Prop :=
  Beh.of_itree
      (LMod.compile ms_tgt
        (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ()))) <1=
    Beh.of_itree
      (LMod.compile ms_src
        (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())))

section MOD_BEHAVIOR

variable {«Σ» : GRA.{g+1}}

/-- The behavior of `M` from every valid resource extension of the current
resource, matching the direct `uPred` construction in the Rocq baseline. -/
@[rocq_alias Beh_def]
def Beh_def (M : Mod.t.{g} «Σ») (t : Tr.t.{g}) : iProp «Σ» where
  holds r :=
    forall r', ✓ r' ->
      r ≼ r' ->
        Beh.of_itree
          (LMod.compile (Mod.to_lmod M r')
            (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ()))) t
  invalid := by
    intro r INVALID r' VALID INCL
    exact (INVALID (valid_of_included INCL VALID)).elim
  mono := by
    intro r1 r2 H INCL12 r' VALID INCL2
    exact H r' VALID (Included.trans INCL12 INCL2)

@[rocq_alias Beh_aux]
noncomputable opaque Beh_aux : Iris.Std.Seal (@Beh_def «Σ») :=
  ⟨@Beh_def «Σ», rfl⟩

@[rocq_alias Beh]
noncomputable def Beh (M : Mod.t.{g} «Σ») (t : Tr.t.{g}) : iProp «Σ» :=
  (Iris.Std.«unseal» (Beh_aux («Σ» := «Σ»))) M t

@[rocq_alias Beh_unseal]
def Beh_unseal : @Beh «Σ» = @Beh_def «Σ» :=
  Iris.Std.seal_eq (Beh_aux («Σ» := «Σ»))

end MOD_BEHAVIOR

section REFINEMENT

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]

@[reducible, rocq_alias refines]
noncomputable def refines (Mt Ms : Mod.t.{g} «Σ») : iProp «Σ» :=
  iprop(⌜Mod.wf Mt⌝ ->
    ⌜Mod.wf Ms⌝ ∧
      (winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          ((∅, ∅) : CoPset × CoPset) -∗
        ∀ (t : Tr.t.{g}), Beh Mt t -∗ Beh Ms t))

@[reducible, rocq_alias ctx_refines]
noncomputable def ctx_refines (Mt Ms : Mod.t.{g} «Σ») : iProp «Σ» :=
  iprop(∀ (Ctx : Mod.t.{g} «Σ»),
    refines (Γ := Γ) (α := α) (β := β) (Mt ★ Ctx) (Ms ★ Ctx))

end REFINEMENT

end CRIS
