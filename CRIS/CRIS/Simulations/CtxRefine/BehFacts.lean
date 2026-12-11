/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.Common.ConcRA
public import CRIS.Modules.Mod
public import CRIS.Modules.LMod
public import CRIS.Simulations.GSim.GSimAdequacy
public import CRIS.Simulations.LSim.LSimAdequacy
public import CRIS.Simulations.LSim.LSimMod
public import CRIS.Simulations.MSim.MSimCommon
public import CRIS.Simulations.MSim.ISimFacts
public import CRIS.Simulations.MSim.ISimAdequacy
public import CRIS.Simulations.CtxRefine.CtxRefine
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Module-behavior facts

Lean port of `theories/simulations/ctxrefine/BehFacts.v`.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std

section MOD_BEHAVIOR

universe g

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG0 : crisG Γ «Σ» α β τ]

include τ crisG0 in
@[rocq_alias Beh_intro]
theorem Beh_intro
    (M : Mod.t.{g} «Σ») (t : Tr.t.{g}) (r : GRAUR «Σ»)
    (WF : Mod.wf M)
    (BEH : Beh.of_itree
      (LMod.compile (Mod.to_lmod M r)
        (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ()))) t) :
    iprop(Own r ∗
      winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        ((∅, ∅) : CoPset × CoPset)) ⊢
      Beh M t := by
  apply entails_pointwise
  intro rt Vrt Hrt
  apply Own_general_completeness
  rw [Beh_unseal]
  intro rt' Vrt' LE
  have REFL' : (Own (Discrete.CMRA.unit : GRAUR «Σ») : iProp «Σ») ⊢
      lsim_mod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) M M := by
    iintro _
    iapply (ISim_adequacy (τ := τ) contextuality.open)
    iapply ISim_refl
  rw [lsim_mod_unseal (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β)] at REFL'
  have REFL' := Own_general_soundness (Discrete.CMRA.unit_valid (α := GRAUR «Σ»)) REFL'
  rcases REFL' (Discrete.CMRA.unit_valid (α := GRAUR «Σ»)) WF with ⟨_, REFL'⟩
  have SUB : (Own rt' : iProp «Σ») ⊢
      iprop(Own r ∗ Own (Discrete.CMRA.unit : GRAUR «Σ») ∗
        winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          ((∅, ∅) : CoPset × CoPset)) := by
    iintro H
    ihave H := Own_extends rt rt' LE $$ H
    ihave ⟨R, WINV⟩ := Hrt $$ H
    isplitl [R]
    · iexact R
    isplitl []
    · iapply Own_unit
    · iexact WINV
  rcases REFL' r rt' Vrt' SUB with ⟨lw, REFL'⟩
  have REFL' := lsim_adequacy
    (Mod.to_lmod M rt') (Mod.to_lmod M r)
    (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())) lw REFL'
  exact gsim_adequacy smj_bot smj_bot _ _ REFL' t BEH

@[rocq_alias Beh_elim]
theorem Beh_elim
    (M : Mod.t.{g} «Σ») (t : Tr.t.{g}) (r : GRAUR «Σ»)
    (BEH : (Own r : iProp «Σ») ⊢
      Beh M t) :
    forall r', ✓ r' -> r ≼ r' ->
      Beh.of_itree
        (LMod.compile (Mod.to_lmod M r)
          (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ()))) t := by
  intro r' Vr' LE
  have Vr : ✓ r := valid_of_included LE Vr'
  have BEH := Own_general_soundness Vr BEH
  rw [Beh_unseal] at BEH
  exact BEH r Vr (Discrete.CMRA.inc_refl r)

end MOD_BEHAVIOR

end CRIS
