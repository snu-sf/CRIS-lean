/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.ProofMode
public import CRIS.Common.Common
public import CRIS.Common.ConcRA
public import CRIS.Modules.Mod
public import CRIS.Simulations.CtxRefine.CtxRefine
public import CRIS.Simulations.CtxRefine.ClosedAdequacy
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.CtxRefine.BehFacts
public import CRIS.Simulations.MSim.Tactics
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.MSimCommon
public import CRIS.Simulations.MSim.ISimFacts
public import CRIS.ProofMode.BiEnrichedProset
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Contextual-refinement facts

Lean port of `theories/simulations/ctxrefine/CtxRefineFacts.v`.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open scoped itreeS.ITreeNotations

section CtxRefineFacts

universe g

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [_crisG : crisG Γ «Σ» α β τ]

@[rocq_alias refines_mod_PreOrder]
instance refines_mod_PreOrder :
    Iris.Std.Preorder (@refines_lmod (GRAUR «Σ»)) where
  refl := by
    intro M t TGT
    exact TGT
  trans := by
    intro M1 M2 M3 H H0 t TGT
    exact H0 t (H t TGT)

@[rocq_alias refines_refl]
theorem refines_refl (M : Mod.t.{g} «Σ») :
    ⊢@{iProp «Σ»} refines (Γ := Γ) (α := α) (β := β) M M := by
  iintro %WFT
  isplit
  · ipure_intro
    exact WFT
  · iintro WINV %t BEH
    iexact BEH

@[rocq_alias refines_trans]
theorem refines_trans (M1 M2 M3 : Mod.t.{g} «Σ») :
    iprop(refines (Γ := Γ) (α := α) (β := β) M1 M2 ∗
      refines (Γ := Γ) (α := α) (β := β) M2 M3) ⊢
      refines (Γ := Γ) (α := α) (β := β) M1 M3 := by
  iintro ⟨H1, H2⟩ %WF1
  ispecialize H1 $$ [#]
  · ipure_intro
    exact WF1
  icases H1 with ⟨%WF2, H1⟩
  ispecialize H2 $$ [#]
  · ipure_intro
    exact WF2
  icases H2 with ⟨%WF3, H2⟩
  isplit
  · ipure_intro
    exact WF3
  · iintro WINV %t BEH1
    ihave ⟨WINV1, WINV2⟩ :=
      winv_split_empty (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        ((∅, ∅) : CoPset × CoPset) $$ WINV
    ihave BEH2 := H1 $$ WINV1 %t BEH1
    ihave BEH3 := H2 $$ WINV2 %t BEH2
    iexact BEH3

/-! ## Vertical composition -/

@[rocq_alias ctxr_refl]
theorem ctxr_refl (M : Mod.t.{g} «Σ») :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β) M M := by
  iintro %Ctx
  iapply refines_refl

@[rocq_alias ctxr_trans]
theorem ctxr_trans (M1 M2 M3 : Mod.t.{g} «Σ») :
    iprop(ctx_refines (Γ := Γ) (α := α) (β := β) M1 M2 ∗
      ctx_refines (Γ := Γ) (α := α) (β := β) M2 M3) ⊢
      ctx_refines (Γ := Γ) (α := α) (β := β) M1 M3 := by
  iintro ⟨H1, H2⟩ %Ctx
  ispecialize H1 $$ %Ctx
  ispecialize H2 $$ %Ctx
  iapply refines_trans
  isplitl [H1]
  · iexact H1
  · iexact H2

@[rocq_alias ctxr_refines]
theorem ctxr_refines (Mt Ms : Mod.t.{g} «Σ») :
    ctx_refines (Γ := Γ) (α := α) (β := β) Mt Ms ⊢
      refines (Γ := Γ) (α := α) (β := β) Mt Ms := by
  iintro H
  ispecialize H $$ %((⌽ : Mod.t.{g} «Σ»))
  ieval (rewrite [mod_add_empty_r Mt, mod_add_empty_r Ms]) in H
  iexact H

/-! ## Algebraic equalities -/

@[rocq_alias ctxr_comm]
theorem ctxr_comm (M N : Mod.t.{g} «Σ») :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
      (M ★ N) (N ★ M) := by
  rw [Mod.add_comm M N]
  iapply ctxr_refl

@[rocq_alias ctxr_assoc]
theorem ctxr_assoc (M1 M2 M3 : Mod.t.{g} «Σ») :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
      ((M1 ★ M2) ★ M3) (M1 ★ (M2 ★ M3)) := by
  rw [mod_add_assoc]
  iapply ctxr_refl

@[rocq_alias ctxr_assoc_inv]
theorem ctxr_assoc_inv (M1 M2 M3 : Mod.t.{g} «Σ») :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
      (M1 ★ (M2 ★ M3)) ((M1 ★ M2) ★ M3) := by
  rw [mod_add_assoc]
  iapply ctxr_refl

@[rocq_alias ctxr_swap]
theorem ctxr_swap (M1 M2 M3 : Mod.t.{g} «Σ») :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
      (M1 ★ (M2 ★ M3)) ((M2 ★ M1) ★ M3) := by
  rw [Mod.add_comm M2 M1]
  exact ctxr_assoc_inv M1 M2 M3

/-! ## Elimination of a module -/

include τ _crisG in
@[rocq_alias elim_module]
theorem elim_module (M : Mod.t.{g} «Σ») :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
      M (⌽ : Mod.t.{g} «Σ») := by
  iapply (main_adequacy (τ := τ) M (⌽ : Mod.t.{g} «Σ»))
  istop
  cStartModSim (fun _ => (emp : iProp «Σ»))
  all_goals
    first
    | iemp_intro
    | exact Iris.Std.map_Forall_empty _
    | (intro fn Hfn
       change fn ∈ FinMapDom.dom (∅ : fnsemMap.{g} «Σ») at Hfn
       rw [Iris.Std.dom_empty] at Hfn
       exact Hfn.elim)

/-! ## Frame rules -/

@[rocq_alias ctxr_frameL]
theorem ctxr_frameL (Mt Ms C : Mod.t.{g} «Σ») :
    ctx_refines (Γ := Γ) (α := α) (β := β) Mt Ms ⊢
      ctx_refines (Γ := Γ) (α := α) (β := β) (C ★ Mt) (C ★ Ms) := by
  iintro H %Ctx
  ispecialize H $$ %(C ★ Ctx)
  rw [Mod.add_comm C Mt, Mod.add_comm C Ms]
  rw [mod_add_assoc, mod_add_assoc]
  iexact H

@[rocq_alias ctxr_frameR]
theorem ctxr_frameR (Mt Ms C : Mod.t.{g} «Σ») :
    ctx_refines (Γ := Γ) (α := α) (β := β) Mt Ms ⊢
      ctx_refines (Γ := Γ) (α := α) (β := β) (Mt ★ C) (Ms ★ C) := by
  iintro H %Ctx
  ispecialize H $$ %(C ★ Ctx)
  rw [mod_add_assoc, mod_add_assoc]
  iexact H

/-! ## Horizontal composition -/

@[rocq_alias ctxr_compose_hor]
theorem ctxr_compose_hor (Mt Ms Nt Ns : Mod.t.{g} «Σ») :
    iprop(ctx_refines (Γ := Γ) (α := α) (β := β) Mt Ms ∗
      ctx_refines (Γ := Γ) (α := α) (β := β) Nt Ns) ⊢
      ctx_refines (Γ := Γ) (α := α) (β := β)
        (Mt ★ Nt) (Ms ★ Ns) := by
  iintro ⟨H1, H2⟩
  ihave H1 := ctxr_frameR Mt Ms Nt $$ H1
  ihave H2 := ctxr_frameL Nt Ns Ms $$ H2
  iapply ctxr_trans
  isplitl [H1]
  · iexact H1
  · iexact H2

/-! ## Mixed composition -/

@[rocq_alias ctxr_compose_mix]
theorem ctxr_compose_mix (Mt Ms Nt Ns C : Mod.t.{g} «Σ») :
    iprop(ctx_refines (Γ := Γ) (α := α) (β := β) (Mt ★ C) (Ms ★ C) ∗
      ctx_refines (Γ := Γ) (α := α) (β := β) (Nt ★ C) (Ns ★ C)) ⊢
      ctx_refines (Γ := Γ) (α := α) (β := β)
        (Mt ★ Nt ★ C) (Ms ★ Ns ★ C) := by
  have HMt : Nt ★ (Mt ★ C) = Mt ★ (Nt ★ C) := by
    rw [mod_add_assoc Nt Mt C, Mod.add_comm Nt Mt,
      ← mod_add_assoc Mt Nt C]
  have HMs : Nt ★ (Ms ★ C) = Ms ★ (Nt ★ C) := by
    rw [mod_add_assoc Nt Ms C, Mod.add_comm Nt Ms,
      ← mod_add_assoc Ms Nt C]
  have FRAME1 :
      ctx_refines (Γ := Γ) (α := α) (β := β) (Mt ★ C) (Ms ★ C) ⊢
        ctx_refines (Γ := Γ) (α := α) (β := β)
          (Mt ★ Nt ★ C) (Ms ★ Nt ★ C) := by
    rw [← HMt, ← HMs]
    exact ctxr_frameL (Mt ★ C) (Ms ★ C) Nt
  iintro ⟨H1, H2⟩
  ihave H1 := FRAME1 $$ H1
  ihave H2 := ctxr_frameL (Nt ★ C) (Ns ★ C) Ms $$ H2
  iapply ctxr_trans
  isplitl [H1]
  · iexact H1
  · iexact H2

@[rocq_alias ctx_refines_BiProset]
noncomputable def ctx_refines_BiProset : BiProset (iProp «Σ») where
  proset_ob := Mod.t.{g} «Σ»
  proset_hom := ctx_refines (Γ := Γ) (α := α) (β := β)
  proset_unit := (⌽ : Mod.t.{g} «Σ»)
  proset_tensor := Mod.add
  proset_bi_proset_mixin := {
    proset_mixin_refl := ctxr_refl
    proset_mixin_trans := ctxr_trans
  }
  proset_bi_mon_proset_mixin := {
    proset_mixin_tensor_hom := ctxr_compose_hor
    proset_mixin_tensor_assoc := ctxr_assoc
    proset_mixin_tensor_assoc_inv := ctxr_assoc_inv
    proset_mixin_tensor_left_unit := by
      intro M
      rw [mod_add_empty_l]
      exact ctxr_refl _
    proset_mixin_tensor_left_unit_inv := by
      intro M
      rw [mod_add_empty_l]
      exact ctxr_refl _
    proset_mixin_tensor_right_unit := by
      intro M
      rw [mod_add_empty_r]
      exact ctxr_refl _
    proset_mixin_tensor_right_unit_inv := by
      intro M
      rw [mod_add_empty_r]
      exact ctxr_refl _
  }
  proset_bi_sym_mon_proset_mixin := {
    proset_mixin_tensor_braid := ctxr_comm
  }

end CtxRefineFacts

section ADEQUACY

universe g

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG0 : crisG Γ «Σ» α β τ]

include τ crisG0 in
@[rocq_alias refines_adequacy]
theorem refines_adequacy
    (Mt Ms : Mod.t.{g} «Σ») (WF : Mod.wf Mt) :
    iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        ((∅, ∅) : CoPset × CoPset) ∗
      refines (Γ := Γ) (α := α) (β := β) Mt Ms) ⊢
      ⌜∃ rs : GRAUR «Σ», ✓ rs ∧
        refines_lmod
          (Mod.to_lmod Mt (Discrete.CMRA.unit : GRAUR «Σ»))
          (Mod.to_lmod Ms rs)⌝ := by
  apply entails_pointwise
  intro rs Vrs Hrs
  iintro _
  ipure_intro
  refine ⟨rs, Vrs, ?_⟩
  intro t TGT
  have H :
      winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          ((∅, ∅) : CoPset × CoPset) ⊢
        Beh Mt t := by
    iintro WINV
    iapply (Beh_intro (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
      Mt t (Discrete.CMRA.unit : GRAUR «Σ») WF TGT)
    isplitl []
    · iapply Own_unit
    · iexact WINV
  have SRC : (Own rs : iProp «Σ») ⊢ Beh Ms t := by
    iintro R
    ihave ⟨WINV, REF⟩ := Hrs $$ R
    ihave ⟨WINV1, WINV2⟩ :=
      winv_split_empty (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        ((∅, ∅) : CoPset × CoPset) $$ WINV
    ispecialize REF $$ [#]
    · ipure_intro
      exact WF
    icases REF with ⟨_, REF⟩
    ihave SRC0 := REF $$ WINV1 %t
    ihave SRC1 := H $$ WINV2
    ihave SRC2 := SRC0 $$ SRC1
    iexact SRC2
  exact Beh_elim Ms t rs SRC rs Vrs (Discrete.CMRA.inc_refl rs)

end ADEQUACY

end CRIS
