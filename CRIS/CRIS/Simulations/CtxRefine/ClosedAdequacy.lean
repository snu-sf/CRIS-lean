/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.Common.ConcRA
public import CRIS.Modules.Mod
public import CRIS.Simulations.GSim.GSimAdequacy
public import CRIS.Simulations.GSim.GSimMod
public import CRIS.Simulations.LSim.LSimAdequacy
public import CRIS.Simulations.LSim.LSimMod
public import CRIS.Simulations.MSim.MSimCommon
public import CRIS.Simulations.MSim.ISim
public import CRIS.Simulations.MSim.ISimAdequacy
public import CRIS.Simulations.CtxRefine.CtxRefine
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Closed adequacy

Lean port of `theories/simulations/ctxrefine/ClosedAdequacy.v`.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std

section ADEQUACY

universe g

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG0 : crisG Γ «Σ» α β τ]

@[rocq_alias Own_split']
theorem Own_split'
    (r : GRAUR «Σ») (P Q : iProp «Σ»)
    (Vr : ✓ r)
    (H : (Own r : iProp «Σ») ⊢ iprop(P ∗ Q)) :
    ∃ x, ✓ x ∧
      ((Own x : iProp «Σ») ⊢ P) ∧
      ((Own r : iProp «Σ») ⊢ iprop(Own x ∗ Q)) := by
  rcases Own_split H Vr with ⟨a, b, E, H1, H2⟩
  refine ⟨a, ?_, H1, ?_⟩
  · apply Discrete.CMRA.valid_op_left
    rw [← E]
    exact Vr
  · rw [E, Own_op]
    iintro ⟨Ha, Hb⟩
    isplitl [Ha]
    · iexact Ha
    · iapply H2
      iexact Hb

@[rocq_alias gsim_closed_adequacy]
theorem gsim_closed_adequacy
    (Mt Ms : Mod.t.{g} «Σ») :
    gsim_mod (Γ := Γ) (α := α) (β := β) Ms Mt ⊢
      refines (Γ := Γ) (α := α) (β := β) Mt Ms := by
  apply entails_pointwise
  intro r Vr Hsim
  rw [gsim_mod_unseal (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)] at Hsim
  have Hsim := Own_general_soundness Vr Hsim
  iintro R %WFT
  rcases Hsim Vr WFT with ⟨WFS, SIM⟩
  isplit
  · ipure_intro
    exact WFS
  · iintro WINV %t TGT
    irevert TGT R WINV
    iintro TGT R WINV
    apply entails_pointwise
    intro rs Vrs Hrs
    have Hrs' : (Own rs : iProp «Σ») ⊢
        iprop(Beh Mt t ∗
          (Own r ∗
            winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              ((∅, ∅) : CoPset × CoPset))) := by
      iintro H
      ihave ⟨⟨TGT, R⟩, WINV⟩ := Hrs $$ H
      isplitl [TGT]
      · iexact TGT
      · isplitl [R]
        · iexact R
        · iexact WINV
    rcases Own_split' rs (Beh Mt t)
        iprop(Own r ∗
          winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            ((∅, ∅) : CoPset × CoPset)) Vrs Hrs' with
      ⟨rt, Vrt, Hrt, Hrs⟩
    apply Own_general_completeness
    rw [Beh_unseal]
    intro rs' Vrs' LE
    have SPLIT : (Own rs' : iProp «Σ») ⊢
        iprop(Own rt ∗ Own r ∗
          winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            ((∅, ∅) : CoPset × CoPset)) := by
      iintro H
      iapply Hrs
      iapply (Own_extends rs rs' LE)
      iexact H
    have SIM := SIM rt rs' Vrs' SPLIT
    have TGT := Own_general_soundness Vrt Hrt
    rw [Beh_unseal] at TGT
    have TGT := TGT rt Vrt (Discrete.CMRA.inc_refl rt)
    exact gsim_adequacy smj_bot smj_bot _ _ SIM t TGT

@[rocq_alias lsim_closed_adequacy]
theorem lsim_closed_adequacy
    (Mt Ms : Mod.t.{g} «Σ») :
    lsim_mod (Γ := Γ) (α := α) (β := β) Ms Mt ⊢
      refines (Γ := Γ) (α := α) (β := β) Mt Ms := by
  apply Entails.trans (Q := gsim_mod (Γ := Γ) (α := α) (β := β) Ms Mt)
  · apply entails_pointwise
    intro r Vr Hsim
    rw [lsim_mod_unseal (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β)] at Hsim
    have Hsim := Own_general_soundness Vr Hsim
    apply Own_general_completeness
    rw [gsim_mod_unseal (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)]
    intro _ WFT
    rcases Hsim Vr WFT with ⟨WFS, SIM⟩
    refine ⟨WFS, ?_⟩
    intro rt rs Vrs Hrs
    rcases SIM rt rs Vrs Hrs with ⟨lw, SIM⟩
    exact lsim_adequacy
      (Mod.to_lmod Ms rs) (Mod.to_lmod Mt rt)
      (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())) lw SIM
  · exact gsim_closed_adequacy Mt Ms

include τ crisG0 in
@[rocq_alias ISim_closed_adequacy]
theorem ISim_closed_adequacy
    (Mt Ms : Mod.t.{g} «Σ») (Ist : stateGS «Σ» → iProp «Σ») :
    ISim.t (Γ := Γ) (α := α) (β := β)
        contextuality.closed Ms Mt Ist ⊢
      refines (Γ := Γ) (α := α) (β := β) Mt Ms := by
  exact (ISim_adequacy (τ := τ) contextuality.closed Ms Mt Ist).trans
    (lsim_closed_adequacy Mt Ms)

end ADEQUACY

end CRIS
