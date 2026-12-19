/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.Cannon.CannonA
public import CRIS.Examples.Sequential.Cannon.CannonI
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Cannon concrete-to-abstract proof

Lean port of `sequential/cannon/CannonIAproof.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace CannonIA

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} [α : GAT.t.{g+2}]
variable [β : GATIntp.t (iProp «Σ») α] {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [cannonGS «Σ»]

variable (sp : specmap.{g+1} «Σ»)

@[rocq_alias CannonIA.Ist]
def Ist (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(
    ((CannonI.v_lv ↦tgt
        (((zOfInt 1 : Z.{g+1})↑ : Any.t.{g+1}))) ∗ CannonA.Ready) ∨
    ((CannonI.v_lv ↦tgt
        (((zOfInt 0 : Z.{g+1})↑ : Any.t.{g+1}))) ∗ CannonA.Fired))

@[rocq_alias CannonIA.CannonAMod]
abbrev CannonAMod : Mod.t.{g+1} «Σ» :=
  CannonA.t.{g} (Γ := Γ) (α := α) (β := β) (τ := τ) sp

@[rocq_alias CannonIA.CannonIMod]
abbrev CannonIMod : Mod.t.{g+1} «Σ» :=
  CannonI.t.{g} (Γ := Γ) (α := α) (β := β) (τ := τ)

universe r s u

omit α β [cannonGS «Σ»] in
instance (priority := default + 60) cMaskPass_cannon_v_lv_sget :
    CMaskPass (msk_scp CannonI.scopes msk_true)
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet CannonI.v_lv)) where
  eq := by
    classical
    simp [CannonI.v_lv, CannonI.scopes, msk_scp, SB.msk_default, sf]
    exact bool_decide_eq_true_2 True True.intro

omit α β [cannonGS «Σ»] in
instance (priority := default + 60) cMaskPass_cannon_v_lv_sput (v : Any.t.{g+1}) :
    CMaskPass (msk_scp CannonI.scopes msk_true)
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut CannonI.v_lv v)) where
  eq := by
    classical
    simp [CannonI.v_lv, CannonI.scopes, msk_scp, SB.msk_default, sf]
    exact bool_decide_eq_true_2 True True.intro

omit α in
theorem cannon_div_one_one :
    CannonI.div (zOfInt 1 : Z.{g+1}) (zOfInt 1 : Z.{g+1}) =
      some (zOfInt 1 : Z.{g+1}) := by
  unfold CannonI.div zOfInt
  decide

instance (priority := default + 80) wOptionNorm_cannon_div_one_one :
    COptionNorm (CannonI.div (zOfInt 1 : Z.{g+1}) (zOfInt 1 : Z.{g+1}))
      (some (zOfInt 1 : Z.{g+1})) where
  eq := cannon_div_one_one

set_option linter.unusedTactic false in
@[rocq_alias CannonIA.simF_fire]
theorem simF_fire [STATE : stateGS «Σ»] :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open (CannonAMod (τ := τ) sp) (CannonIMod (τ := τ))
      (Ist STATE) (fname.funid (fn_name CannonHdr.fire.{g})) := by
  let ftCannonI : fbody.{g+1} «Σ» :=
    SB.sandbox_body
      (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (msk_scp CannonI.scopes msk_true,
          (none, cfunU (E := crisE.{g+1} «Σ»)
            CannonHdr.fire.{g} CannonI.fire)))
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  rw [ISim.fnsem_ext_lookup _ _ _ _ EXTS (by
      rw [dom_sandbox_fnsemmap _ WFS.wf_fns, Iris.Std.elem_of_dom]
      simp [CannonAMod, CannonA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
        CannonA.smod, CannonA.fnsems,
        cStart_lookup_extTreeMap_map, Iris.Std.lookup_singleton])] at Hfs
  simp [CannonAMod, CannonA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CannonA.smod, CannonA.fnsems, sandbox_fnsemmap_lookup,
    cStart_lookup_extTreeMap_map, Iris.Std.lookup_singleton] at Hfs
  cases Hfs
  iexists ftCannonI
  isplitl []
  · ipure_intro
    apply ISim.fnsem_ext_weaken EXTT
    simp [ftCannonI, CannonIMod, CannonI.t, SMod.to_mod, Mod.fnsems,
      SMod.fnsems, CannonI.smod, CannonI.fnsems, sandbox_fnsemmap_lookup,
      cStart_lookup_extTreeMap_map, Iris.Std.lookup_singleton]
  · dsimp only [ftCannonI]
    _cStart_fun_body
    rename_i _ _ _ _ arg
    irename: (Ist STATE) => IST
    unfold CannonI.fire CannonA.fire
    cStepsS
    iintro %metaVal
    cNormS
    iapply wsim_take_src
    iintro %varg
    cNormS
    iapply wsim_assume_src
    iintro ASM
    iunfold CannonA.fire_spec, fspec_simple_typ, fspec_simple, fspec_mk in ASM
    icases ASM with ⟨%Hvarg, Harg⟩
    icases Harg with ⟨%argTyped, HargTyped⟩
    icases HargTyped with ⟨%HvargTyped, Hpre⟩
    icases Hpre with ⟨%HargTyped, Ball⟩
    subst arg
    rw [HvargTyped, HargTyped]
    cSimpl
    iunfold Ist in IST
    icases IST with (⟨LV, Ready⟩ | ⟨LV, Fired⟩)
    · cNormS
      cNormT
      iapply wsim_tau_tgt
      cNormT
      cStepT
      iexists (((zOfInt 1 : Z.{g+1})↑) : Any.t.{g+1})
      isplitl [LV]
      · iexact LV
      · iintro LV
        cNormT
        simp [cannon_div_one_one]
        cNormT
        cStep
        cNormT
        cStepT
        iexists (((zOfInt 1 : Z.{g+1})↑) : Any.t.{g+1})
        isplitl [LV]
        · iexact LV
        · iintro LV
          cNormS
          iapply wsim_choose_src
          iexists (((zOfInt 1 : Z.{g+1})↑) : Any.t.{g+1})
          cNormS
          iapply wsim_guarantee_src
          isplitl []
          · iunfold CannonA.fire_spec, fspec_simple_typ, fspec_simple, fspec_mk
            ipure_intro
            constructor
            · rfl
            · exact ⟨(zOfInt 1 : Z.{g+1}), rfl, rfl⟩
          · cNormS
            cNormT
            iapply wsim_ret
            iunfold ist_with_eq
            isplitl []
            · ipure_intro
              rfl
            · iunfold Ist
              iright
              isplitl [LV]
              · simp only [show (zOfInt 1 : Z.{g+1}).down - 1 = 0 from rfl]
                iexact LV
              · iapply CannonA.ReadyBall
                iframe
    · iexfalso
      iapply CannonA.FiredBall
      iframe

set_option maxHeartbeats 2000000 in
@[rocq_alias CannonIA.sim]
theorem sim :
    CannonA.Ready ⊢@{iProp «Σ»}
      ISim.t (Γ := Γ) (α := α) (β := β) contextuality.open
        (CannonAMod (τ := τ) sp) (CannonIMod (τ := τ)) := by
  have Hsrc (fn : fname) :
      fn ∈ FinMapDom.dom (Mod.fnsems (CannonAMod (τ := τ) sp)) ↔
        fname.funid (fn_name CannonHdr.fire.{g}) = fn := by
    rw [Iris.Std.elem_of_dom]
    change ((Std.ExtTreeMap.map
        (fun _ => Option.map (SMod.fnsem_to_mod
          (Γ := Γ) (α := α) (β := β) sp))
        (CannonA.fnsems («Σ» := «Σ»)))[fn]?).isSome ↔ _
    rw [Std.ExtTreeMap.getElem?_map]
    unfold CannonA.fnsems
    change (Option.map _
      (PartialMap.get? (M := fun V => GMap fname V)
        (PartialMap.singleton
          (fname.funid (fn_name CannonHdr.fire.{g})) _ :
          fnsemmap.{g+1} «Σ») fn)).isSome ↔ _
    by_cases h : fname.funid (fn_name CannonHdr.fire.{g}) = fn
    · subst fn
      rw [Iris.Std.lookup_singleton]
      simp
    · rw [Iris.Std.lookup_singleton_ne h]
      simp [h]
  have Htgt (fn : fname) :
      fn ∈ FinMapDom.dom (Mod.fnsems
        (CannonIMod (Γ := Γ) (α := α) (β := β) (τ := τ))) ↔
        fname.funid (fn_name CannonHdr.fire.{g}) = fn := by
    rw [Iris.Std.elem_of_dom]
    change ((Std.ExtTreeMap.map
        (fun _ => Option.map (SMod.fnsem_to_mod
          (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)))
        (CannonI.fnsems («Σ» := «Σ»)))[fn]?).isSome ↔ _
    rw [Std.ExtTreeMap.getElem?_map]
    unfold CannonI.fnsems
    change (Option.map _
      (PartialMap.get? (M := fun V => GMap fname V)
        (PartialMap.singleton
          (fname.funid (fn_name CannonHdr.fire.{g})) _ :
          fnsemmap.{g+1} «Σ») fn)).isSome ↔ _
    by_cases h : fname.funid (fn_name CannonHdr.fire.{g}) = fn
    · subst fn
      rw [Iris.Std.lookup_singleton]
      simp
    · rw [Iris.Std.lookup_singleton_ne h]
      simp [h]
  iintro Ready
  iunfold ISim.t
  iintro %STATE
  iexists (Ist STATE)
  isplitl [Ready]
  · iunfold ISim.init_ist
    iintro %Hwf
    isplitl []
    · ipure_intro
      exact List.Subperm.refl _
    · iintro SRC TGT
      ihave ⟨%ov, ⟨%Hlv, ⟨LV, _⟩⟩⟩ :=
        state_init_tgt_acc _ _ CannonI.v_lv (by
          simp [CannonIMod, CannonI.t, SMod.to_mod, Mod.scopes,
            SMod.scopes, CannonI.smod, CannonI.v_lv, CannonI.scopes, sf]) $$ TGT
      simp [CannonIMod, CannonI.t, SMod.to_mod, Mod.initial_st,
        SMod.initial_st, CannonI.smod, CannonI.initial_st,
        CannonI.v_lv, Iris.Std.lookup_singleton] at Hlv
      subst ov
      iunfold Ist
      ileft
      iframe
  · iunfold ISim.sim_funs
    iintro %Hwf
    isplitl []
    · ipure_intro
      constructor
      · intro k v Hlookup
        simp [CannonAMod, CannonA.t, SMod.to_mod, Mod.fnsems,
          SMod.fnsems, CannonA.smod, CannonA.fnsems,
          cStart_lookup_extTreeMap_map] at Hlookup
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
      iapply (simF_fire (sp := sp))

@[rocq_alias CannonIA.ctxr]
theorem ctxr :
    CannonA.Ready ⊢@{iProp «Σ»}
      ctx_refines (Γ := Γ) (α := α) (β := β)
        (CannonIMod (τ := τ)) (CannonAMod (τ := τ) sp) := by
  iintro Ready
  iapply (main_adequacy (τ := τ) (CannonIMod (τ := τ))
    (CannonAMod (τ := τ) sp))
  iapply (sim (sp := sp))
  iexact Ready

end CannonIA

end
end CRIS
