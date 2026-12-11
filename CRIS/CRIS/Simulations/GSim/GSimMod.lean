/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.Common.ConcRA
public import CRIS.Modules.LMod
public import CRIS.Modules.Mod
public import CRIS.Simulations.GSim.GSimAdequacy
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Resource-indexed global module simulation

Lean port of `theories/simulations/gsim/GSimMod.v`.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std

section GSIM_MOD

universe g

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]

@[rocq_alias gsim_mod_def]
def gsim_mod_def (Ms Mt : Mod.t.{g} «Σ») : iProp «Σ» where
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
                @gsim.{g} (Any.t.{g}) (Any.t.{g}) Eq smj_bot smj_bot
                  (LMod.compile (Mod.to_lmod Ms rs)
                    (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())))
                  (LMod.compile (Mod.to_lmod Mt rt)
                    (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())))
  invalid := by
    intro r INVALID VALID
    exact (INVALID VALID).elim
  mono := by
    intro x1 x2 H LE VALID WFT
    have VALID1 : ✓ x1 := valid_of_included LE VALID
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

@[rocq_alias gsim_mod_aux]
noncomputable opaque gsim_mod_aux
    {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α}
    [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α] :
    Iris.Std.Seal (@gsim_mod_def) :=
  ⟨@gsim_mod_def, rfl⟩

@[rocq_alias gsim_mod]
noncomputable def gsim_mod (Ms Mt : Mod.t.{g} «Σ») : iProp «Σ» :=
  (@Iris.Std.«unseal» _ (@gsim_mod_def)
      (gsim_mod_aux (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (_S := _S) (_I := _I)))
    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (_S := _S) (_I := _I) Ms Mt

@[rocq_alias gsim_mod_unseal]
def gsim_mod_unseal :
    @gsim_mod Γ «Σ» α β _S _I =
      @gsim_mod_def Γ «Σ» α β _S _I := by
  funext Ms Mt
  change (@Iris.Std.«unseal» _ (@gsim_mod_def)
      (gsim_mod_aux (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (_S := _S) (_I := _I)))
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (_S := _S) (_I := _I) Ms Mt =
    gsim_mod_def Ms Mt
  rw [Iris.Std.seal_eq (gsim_mod_aux (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (_S := _S) (_I := _I))]

@[rocq_alias gsim_mod_intro]
theorem gsim_mod_intro
    (Ms Mt : Mod.t.{g} «Σ») (P : iProp «Σ»)
    (SIM : Mod.wf Mt ->
      Mod.wf Ms /\
        forall rt rs,
          ✓ rs ->
            ((Own rs : iProp «Σ») ⊢
              iprop(Own rt ∗ P ∗
                winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  ((∅, ∅) : CoPset × CoPset))) ->
              @gsim.{g} (Any.t.{g}) (Any.t.{g}) Eq smj_bot smj_bot
                (LMod.compile (Mod.to_lmod Ms rs)
                  (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())))
                (LMod.compile (Mod.to_lmod Mt rt)
                  (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())))) :
    P ⊢ gsim_mod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ms Mt := by
  rw [gsim_mod_unseal (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)]
  apply entails_pointwise
  intro r VALID HP
  apply Own_general_completeness
  intro _ WFT
  rcases SIM WFT with ⟨WFS, SIM⟩
  refine ⟨WFS, ?_⟩
  intro rt rs VALID SPLIT
  apply SIM rt rs VALID
  refine SPLIT.trans ?_
  iintro ⟨Hrt, R, Hwinv⟩
  isplitl [Hrt]
  · iexact Hrt
  isplitl [R]
  · iapply HP
    iexact R
  · iexact Hwinv

end GSIM_MOD

end CRIS
