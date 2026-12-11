/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.ConcRA
public import CRIS.Modules.Mod
public import CRIS.Simulations.LSim.LSim
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Resource-indexed local-module simulation

Lean port of `theories/simulations/lsim/LSimMod.v`.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std

section LSIM_MOD

universe g

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]

@[rocq_alias lsim_mod_def]
def lsim_mod_def (Ms Mt : Mod.t.{g} «Σ») : iProp «Σ» where
  holds r :=
    ✓ r ->
      Mod.wf Mt ->
        Mod.wf Ms /\
          forall rt rs,
            ✓ rs ->
              ((Own rs : iProp «Σ») ⊢
                iprop(Own rt ∗ Own r ∗
                  winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                    ((∅, ∅) : CoPset × CoPset))) ->
                exists lw : LWorld.{g,g+1} (GRAUR «Σ»),
                  lsim_lmod (Mod.to_lmod Ms rs) (Mod.to_lmod Mt rt) lw
  invalid := by
    intro r INVALID VALID
    exact (INVALID VALID).elim
  mono := by
    intro x1 x2 H LE VALID2 WFT
    have VALID1 : ✓ x1 := valid_of_included LE VALID2
    rcases H VALID1 WFT with ⟨WFS, H⟩
    refine ⟨WFS, ?_⟩
    intro rt rs VALID SPLIT
    apply H rt rs VALID
    refine SPLIT.trans ?_
    iintro ⟨Hrt, Hx2, Hwinv⟩
    isplitl [Hrt]
    · iexact Hrt
    isplitl [Hx2]
    · iapply (Own_extends x1 x2 LE)
      iexact Hx2
    · iexact Hwinv

@[rocq_alias lsim_mod_aux]
noncomputable opaque lsim_mod_aux
    {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α}
    [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α] : Iris.Std.Seal (@lsim_mod_def) :=
  ⟨@lsim_mod_def, rfl⟩

@[rocq_alias lsim_mod]
noncomputable def lsim_mod (Ms Mt : Mod.t.{g} «Σ») : iProp «Σ» :=
  (@Iris.Std.«unseal» _ (@lsim_mod_def)
      (lsim_mod_aux (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (_S := _S) (_I := _I)))
    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (_S := _S) (_I := _I) Ms Mt

@[rocq_alias lsim_mod_unseal]
def lsim_mod_unseal :
    @lsim_mod Γ «Σ» α β _S _I =
      @lsim_mod_def Γ «Σ» α β _S _I := by
  funext Ms Mt
  change (@Iris.Std.«unseal» _ (@lsim_mod_def)
      (lsim_mod_aux (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (_S := _S) (_I := _I)))
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (_S := _S) (_I := _I) Ms Mt =
    lsim_mod_def Ms Mt
  rw [Iris.Std.seal_eq (lsim_mod_aux (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (_S := _S) (_I := _I))]

@[rocq_alias lsim_mod_intro]
theorem lsim_mod_intro
    (Ms Mt : Mod.t.{g} «Σ») (P : iProp «Σ»)
    (SIM : Mod.wf Mt ->
      Mod.wf Ms /\
        forall rt rs,
          ✓ rs ->
            ((Own rs : iProp «Σ») ⊢
              iprop(Own rt ∗ P ∗
                winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  ((∅, ∅) : CoPset × CoPset))) ->
              exists lw : LWorld.{g,g+1} (GRAUR «Σ»),
                lsim_lmod (Mod.to_lmod Ms rs) (Mod.to_lmod Mt rt) lw) :
    P ⊢ lsim_mod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ms Mt := by
  rw [lsim_mod_unseal (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)]
  apply entails_pointwise
  intro r VALID HP
  apply Own_general_completeness
  intro _
  intro WFT
  rcases SIM WFT with ⟨WFS, SIM⟩
  refine ⟨WFS, ?_⟩
  intro rt rs VRS SPLIT
  apply SIM rt rs VRS
  refine SPLIT.trans ?_
  iintro ⟨Hrt, HR, Hwinv⟩
  isplitl [Hrt]
  · iexact Hrt
  isplitl [HR]
  · iapply HP
    iexact HR
  · iexact Hwinv

end LSIM_MOD

end CRIS
