/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.Cannon.CannonIAproof
public import CRIS.Examples.Sequential.Cannon.CannonMainA
public import CRIS.Examples.Sequential.Cannon.CannonMainI
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Cannon main concrete-to-abstract proof

Lean port of `sequential/cannon/CannonMainIAproof.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace CannonMainIA

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} [α : GAT.t.{g+2}]
variable [β : GATIntp.t (iProp «Σ») α] {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [cannonGS «Σ»]

variable (sp : specmap.{g+1} «Σ»)

@[rocq_alias CannonMainIA.Ist]
def Ist (_ : stateGS «Σ») : iProp «Σ» :=
  iprop(True)

@[rocq_alias CannonMainIA.MainAMod]
abbrev MainAMod : Mod.t.{g+1} «Σ» :=
  MainA.t.{g} (Γ := Γ) (α := α) (β := β) (τ := τ) sp 1

@[rocq_alias CannonMainIA.MainIMod]
abbrev MainIMod : Mod.t.{g+1} «Σ» :=
  MainI.t.{g} (Γ := Γ) (α := α) (β := β) (τ := τ) 1

set_option linter.unusedTactic false in
@[rocq_alias CannonMainIA.simF_main]
theorem simF_main [STATE : stateGS «Σ»]
    (CannonInMain : CannonA.sp («Σ» := «Σ») ⊆ sp) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open (MainAMod (τ := τ) sp) (MainIMod (τ := τ))
      (Ist STATE) fname.entry := by
  let ftMainI : fbody.{g+1} «Σ» :=
    SB.sandbox_body
      (msk_scp MainI.scopes msk_true,
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ») (none, MainI.main 1))
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  rw [ISim.fnsem_ext_lookup _ _ _ _ EXTS (by
      rw [dom_sandbox_fnsemmap _ WFS.wf_fns, Iris.Std.elem_of_dom]
      simp [MainAMod, MainA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
        MainA.smod, MainA.fnsems,
        cStart_lookup_extTreeMap_map, Iris.Std.lookup_singleton])] at Hfs
  simp [MainAMod, MainA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    MainA.smod, MainA.fnsems, sandbox_fnsemmap_lookup,
    cStart_lookup_extTreeMap_map, Iris.Std.lookup_singleton] at Hfs
  cases Hfs
  iexists ftMainI
  isplitl []
  · ipure_intro
    apply ISim.fnsem_ext_weaken EXTT
    simp [ftMainI, MainIMod, MainI.t, SMod.to_mod, Mod.fnsems,
      SMod.fnsems, SMod.fnsem_to_mod, MainI.smod, MainI.fnsems,
      sandbox_fnsemmap_lookup, cStart_lookup_extTreeMap_map,
      Iris.Std.lookup_singleton]
  · dsimp only [ftMainI]
    _cStart_fun_body
    rename_i arg
    irename: (Ist STATE) => IST
    unfold MainA.main MainI.main
    cNormS
    iapply wsim_take_src_fspec
    iintro %mainMeta
    cNormS
    iapply wsim_take_src
    iintro %varg
    cNormS
    iapply wsim_assume_src
    iintro ASM
    iunfold MainA.main_spec, fspec_simple, fspec_mk in ASM
    icases ASM with ⟨%Harg, Ball⟩
    subst arg
    cSimpl
    cStepsT
    unfold MainA.main_repeat MainI.main_repeat
    cNormS
    cNormT
    iapply wsim_tau_src
    have HFireSpec :
        PartialMap.get? sp.1 (fname.funid (fn_name CannonHdr.fire)) =
          some (CannonA.fire_spec («Σ» := «Σ») : fspec_rel «Σ») := by
      apply CannonInMain.1
      unfold CannonA.sp
      exact Iris.Std.lookup_singleton
    letI : COptionNorm
        (PartialMap.get? sp.1 (fname.funid (fn_name CannonHdr.fire)))
        (some (CannonA.fire_spec («Σ» := «Σ») : fspec_rel «Σ»)) := ⟨HFireSpec⟩
    rw [HFireSpec]
    cNormS
    cNormS
    cNormS
    iapply wsim_choose_src
    iexists
      (FSpec_mk ((CannonA.fire_spec («Σ» := «Σ»)).precond
          (ULift.up () : ImpUnit.{g+1}))
        ((CannonA.fire_spec («Σ» := «Σ»)).postcond
          (ULift.up () : ImpUnit.{g+1}))
        (fspec_to_rel_satisfy (CannonA.fire_spec («Σ» := «Σ»))
          (ULift.up () : ImpUnit.{g+1})))
    cNormS
    cNormS
    iapply wsim_choose_src
    iexists ((([] : List val.{g+1})↑) : Any.t.{g+1})
    cNormS
    iapply wsim_guarantee_src
    isplitl [Ball]
    · iunfold CannonA.fire_spec, fspec_simple_typ, fspec_simple, fspec_mk
      isimpl
      isplitl []
      · ipure_intro
        trivial
      · iexists ([] : List val.{g+1})
        isplitl []
        · ipure_intro
          rfl
        · isplitl []
          · ipure_intro
            rfl
          · iexact Ball
    · cNormS
      cNormS
      cNormS
      cNormS
      have HNoFireSpecT :
          PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
            (fname.funid (fn_name CannonHdr.fire.{g})) = none := by
        change PartialMap.get? (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
          (fname.funid (fn_name CannonHdr.fire.{g})) = none
        exact Iris.Std.lookup_empty
      letI : COptionNorm
          (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
            (fname.funid (fn_name CannonHdr.fire.{g})))
          none := ⟨HNoFireSpecT⟩
      iapply wsim_tau_tgt
      rw [HNoFireSpecT]
      cNormT
      cNormT
      cNormT
      cNormT
      cCall [IST] as (ret) IST
      cNormS
      iapply wsim_take_src
      iintro %vret
      cNormS
      iapply wsim_assume_src
      iintro ASM
      iunfold CannonA.fire_spec, fspec_simple_typ, fspec_simple, fspec_mk in ASM
      icases ASM with ⟨%HvretRet, Hret⟩
      icases Hret with ⟨%retZ, HretZ⟩
      icases HretZ with ⟨%HvretZ, %HretZ⟩
      rw [← HvretRet, HvretZ, HretZ]
      rw [Any.upcast_downcast (zOfInt 1 : Z.{g+1})]
      cNormS
      cNormT
      cNormS
      cStep
      unfold MainA.main_repeat MainI.main_repeat
      cNormS
      cNormT
      iapply wsim_choose_src
      iexists ((((ULift.up () : ImpUnit.{g+1}) : ImpUnit.{g+1})↑) : Any.t.{g+1})
      cNormS
      iapply wsim_guarantee_src
      isplitl []
      · iunfold MainA.main_spec, fspec_simple, fspec_mk
        ipure_intro
        constructor
        · rfl
        · trivial
      · cNormS
        iapply wsim_ret
        iunfold ist_with_eq
        isplitl []
        · ipure_intro
          rfl
        · iunfold Ist
          ipure_intro
          trivial

@[rocq_alias CannonMainIA.sim]
theorem sim
    (CannonInMain : CannonA.sp («Σ» := «Σ») ⊆ sp) :
    ⊢@{iProp «Σ»} ISim.t (Γ := Γ) (α := α) (β := β)
      contextuality.open (MainAMod (τ := τ) sp) (MainIMod (τ := τ)) := by
  have Hsrc (fn : fname) :
      fn ∈ FinMapDom.dom (Mod.fnsems (MainAMod (τ := τ) sp)) ↔
        fname.entry = fn := by
    rw [Iris.Std.elem_of_dom]
    change ((Std.ExtTreeMap.map
        (fun _ => Option.map (SMod.fnsem_to_mod
          (Γ := Γ) (α := α) (β := β) sp))
        (MainA.fnsems («Σ» := «Σ») 1))[fn]?).isSome ↔ _
    rw [Std.ExtTreeMap.getElem?_map]
    unfold MainA.fnsems
    change (Option.map _
      (PartialMap.get? (M := fun V => GMap fname V)
        (PartialMap.singleton fname.entry _ : fnsemmap.{g+1} «Σ») fn)).isSome ↔ _
    by_cases h : fname.entry = fn
    · subst fn
      rw [Iris.Std.lookup_singleton]
      simp
    · rw [Iris.Std.lookup_singleton_ne h]
      simp [h]
  have Htgt (fn : fname) :
      fn ∈ FinMapDom.dom (Mod.fnsems
        (MainIMod (Γ := Γ) (α := α) (β := β) (τ := τ))) ↔
        fname.entry = fn := by
    rw [Iris.Std.elem_of_dom]
    change ((Std.ExtTreeMap.map
        (fun _ => Option.map (SMod.fnsem_to_mod
          (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)))
        (MainI.fnsems («Σ» := «Σ») 1))[fn]?).isSome ↔ _
    rw [Std.ExtTreeMap.getElem?_map]
    unfold MainI.fnsems
    change (Option.map _
      (PartialMap.get? (M := fun V => GMap fname V)
        (PartialMap.singleton fname.entry _ : fnsemmap.{g+1} «Σ») fn)).isSome ↔ _
    by_cases h : fname.entry = fn
    · subst fn
      rw [Iris.Std.lookup_singleton]
      simp
    · rw [Iris.Std.lookup_singleton_ne h]
      simp [h]
  iunfold ISim.t
  iintro %STATE
  iexists (Ist STATE)
  isplitl []
  · iunfold ISim.init_ist
    iintro %Hwf
    isplitl []
    · ipure_intro
      simp [MainAMod, MainIMod, MainA.t, MainI.t, SMod.to_mod,
        Mod.scopes, SMod.scopes, MainA.smod, MainI.smod,
        MainA.scopes, MainI.scopes]
    · iintro SRC TGT
      iunfold Ist
      ipure_intro
      trivial
  · iunfold ISim.sim_funs
    iintro %Hwf
    isplitl []
    · ipure_intro
      constructor
      · intro k v Hlookup
        simp [MainAMod, MainA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
          MainA.smod, MainA.fnsems, cStart_lookup_extTreeMap_map] at Hlookup
        rcases Hlookup with ⟨a, hget, hv⟩
        subst v
        rw [Iris.Std.lookup_singleton_Some] at hget
        rcases hget with ⟨_, ha⟩
        subst a
        rfl
      · intro fn Hfn
        exact (Htgt fn).mpr ((Hsrc fn).mp Hfn)
    · iintro %fn %Hfn
      rw [Hsrc fn] at Hfn
      rw [← Hfn]
      iapply (simF_main (sp := sp) CannonInMain)

@[rocq_alias CannonMainIA.ctxr]
theorem ctxr
    (CannonInMain : CannonA.sp («Σ» := «Σ») ⊆ sp) :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
      (MainIMod (τ := τ)) (MainAMod (τ := τ) sp) := by
  iapply (main_adequacy (τ := τ) (MainIMod (τ := τ))
    (MainAMod (τ := τ) sp))
  iapply (sim (sp := sp) CannonInMain)

end CannonMainIA

end
end CRIS
