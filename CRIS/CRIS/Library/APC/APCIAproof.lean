/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.APC.APCA
public import CRIS.Library.APC.APCI
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # APC abstract-to-initial proof

Lean port of `library/apc/APCIAproof.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace APCIA

universe g

variable [Γ : HRA.{g+2}] [«Σ» : GRA.{g+2}] [α : GAT.t.{g+2}]
variable [β : GATIntp.t (iProp «Σ») α] [τ : TypG.t.{g+2}]
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

variable (SpA SpPure : specmap.{g+1} «Σ»)

@[rocq_alias APCIA.Ist]
def Ist (_ : stateGS «Σ») : iProp «Σ» := iprop(True)

abbrev APCAMod (SpA SpPure : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  APCA.t (Γ := Γ) (α := α) (β := β) SpPure SpA

abbrev APCIMod : Mod.t.{g+1} «Σ» :=
  APCI.t (Γ := Γ) (α := α) (β := β)

set_option maxHeartbeats 2000000 in
@[rocq_alias APCIA.simF_apc]
theorem simF_apc [STATE : stateGS «Σ»] :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open (APCAMod SpA SpPure) APCIMod (Ist STATE)
      (fname.funid (fn_name APC.apc.{g})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fs %Hfs
  rw [sandbox_fnsemmap_lookup] at Hfs
  simp [APCAMod, APCA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    APCA.smod, APCA.fnsems, PartialMap.get?] at Hfs
  rcases Hfs with ⟨msk, fsp, bd, Hlookup, rfl⟩
  change get? (M := fun V => GMap fname V)
    (PartialMap.singleton (fname.funid (fn_name APC.apc))
      (some (msk_scp APCI.scp msk_true,
        (fsp_some (APCA.apc_spec («Σ» := «Σ»)),
          cfunN (E := crisE.{g+1} «Σ») (fntyp APCOrd.{g} APCUnit.{g})
            (APCA.apc_body (SpPure := SpPure))))) : fnsemmap.{g+1} «Σ»)
      (fname.funid (fn_name APC.apc)) = some (some (msk, fsp, bd)) at Hlookup
  rw [Iris.Std.lookup_singleton_Some] at Hlookup
  rcases Hlookup with ⟨_, Hbody⟩
  injection Hbody with Hbody
  cases Hbody
  iexists _
  isplitl []
  · ipure_intro
    prove_inline_cond
  · _cStart_fun_body
    unfold APCA.apc_body
    cNormS
    iapply wsim_take_src_fspec
    iintro %ordMeta
    change APCOrd.{g} at ordMeta
    cNormS
    iapply wsim_take_src
    iintro %varg
    cNormS
    iapply wsim_assume_src
    iintro ASM
    iunfold APCA.apc_spec, fspec_mk in ASM
    ipure ASM
    rcases ASM with ⟨Hvarg, Harg⟩
    rw [Harg, Hvarg]
    cNormT
    iapply wsim_tau_tgt
    cNormT
    iapply wsim_choose_tgt
    iintro %retT
    simp only [apcOrdAny, Any.upcast_downcast, itreeS.bind_ret_l]
    cNormS
    unfold APC
    cNormS
    iapply wsim_choose_src
    iexists (ULift.up ordMeta.down)
    rw [unfold_APC]
    cNormS
    iapply wsim_choose_src
    iexists (ULift.up true)
    cNormS
    try simp only [ite_true]
    cNormS
    iapply wsim_choose_src
    iexists retT
    cNormS
    cNormT
    iapply wsim_guarantee_src
    isplitl []
    · iunfold APCA.apc_spec, fspec_mk
      ipure_intro
      trivial
    · cNormS
      iapply wsim_ret
      iunfold ist_with_eq
      isplitl []
      · ipure_intro
        rfl
      · iframe

set_option maxHeartbeats 2000000 in
@[rocq_alias APCIA.sim]
theorem sim :
    ⊢@{iProp «Σ»} ISim.t (Γ := Γ) (α := α) (β := β)
      contextuality.open (APCAMod SpA SpPure) APCIMod := by
  cStartModSim Ist
  · iunfold Ist
    ipure_intro
    trivial
  · iapply (simF_apc (SpA := SpA) (SpPure := SpPure))

set_option maxHeartbeats 2000000 in
@[rocq_alias APCIA.ctxr]
theorem ctxr :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
      APCIMod (APCAMod SpA SpPure) := by
  iapply (main_adequacy (τ := τ) APCIMod (APCAMod SpA SpPure))
  iapply (sim (SpA := SpA) (SpPure := SpPure))

end APCIA

end
end CRIS
