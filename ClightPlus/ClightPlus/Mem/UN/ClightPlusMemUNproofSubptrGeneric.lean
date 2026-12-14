/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
public import ClightPlus.Mem.IA.ClightPlusMemIAproofSubptr
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # U/N pointer-subtraction proof

Lean port of `mem/UN/ClightPlusMemUNproof_subptr.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Discrete Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.iris.style.nameCheck false
set_option maxHeartbeats 12000000

noncomputable section

namespace ClightPlusMemUNproof_subptr

open ClightPlusMemIAproof_subptr

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

variable (SpMem : specmap.{0} «Σ»)

theorem simF_sub_ptr_in (Ms Mt : CRIS.Mod.t.{0} «Σ»)
    (LOOKS : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Ms)) (fid MemName.sub_ptr) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem))) (fid MemName.sub_ptr))
    (LOOKT : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Mt)) (fid MemName.sub_ptr) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemI.t (Γ := Γ) (β := β) (τ := τ) genv))) (fid MemName.sub_ptr))
    (Q : stateGS «Σ» → iProp «Σ»)
    (ACCESS : ⊢@{iProp «Σ»} iprop(□ ∀ STATE,
      Q STATE -∗ MemUNProof.Ist genv STATE ∗
      (MemUNProof.Ist genv STATE -∗ Q STATE))) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
        Ms Mt Q (fid MemName.sub_ptr) := by
  run_tac do
    let applied ← CRIS.cStartApplyFunExplicit
    Lean.Elab.Tactic.setGoals (applied.premises ++ applied.rest)
  case Hsrc =>
    intro WFS WFT
    rw [LOOKS]
    unfold MemN.t SMod.to_mod Mod.fnsems SMod.fnsems MemN.Mod
    simp only [sandbox_fnsemmap_lookup, CRIS.cStart_lookup_extTreeMap_map]
    unfold MemN.fnsems
    simp (disch := decide) only [fn_name, Iris.Std.LawfulPartialMap.ofList_cons,
      Iris.Std.lookup_insert, Iris.Std.lookup_insert_ne, Option.map]
    rfl
  case Htgt =>
    intro WFS WFT
    rw [LOOKT]
    unfold MemI.t SMod.to_mod Mod.fnsems SMod.fnsems MemI.Mod
    simp only [sandbox_fnsemmap_lookup, CRIS.cStart_lookup_extTreeMap_map]
    unfold MemI.fnsems
    simp (disch := decide) only [fn_name, Iris.Std.LawfulPartialMap.ofList_cons,
      Iris.Std.lookup_insert, Iris.Std.lookup_insert_ne, Option.map]
    rfl
  intro STATE WFS WFT
  _cStart_fun_body
  ihave #ACC := ACCESS
  irename: (Q STATE) => IST
  ihave OPEN := ACC $$ %STATE IST
  icases OPEN with ⟨IST, CLOSE⟩
  letI hNormMaskTake :
      (X : Type 1) →
        HNormBool ((msk_scp MemN.scopes (msk_true («Σ» := «Σ»))) _ (subevent X (coreE.Take X)) ||
          SB.msk_default («Σ» := «Σ») _ (subevent X (coreE.Take X))) true := fun X =>
    { HNormBool_equal := by
        simp [msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq, subevent_ag_cris_eq] }
  letI hNormMaskAssume :
      (P : iProp «Σ») →
        HNormBool ((msk_scp MemN.scopes (msk_true («Σ» := «Σ»))) _ (subevent EventUnit.{0} (agE.Assume
          P)) ||
          SB.msk_default («Σ» := «Σ») _ (subevent EventUnit.{0} (agE.Assume P))) true := fun P =>
    { HNormBool_equal := by
        simp [msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq, subevent_ag_cris_eq] }
  letI hNormMaskSGetMemN :
      HNormBool ((msk_scp MemN.scopes (msk_true («Σ» := «Σ»))) _ (subevent Any.t.{0} (pgE.SGet
        MemI.v_mem)) ||
        SB.msk_default («Σ» := «Σ») _ (subevent Any.t.{0} (pgE.SGet MemI.v_mem))) true :=
    ⟨by simp [msk_scp, MemN.scopes, MemI.scopes, MemI.v_mem,
      SB.msk_default]; exact bool_decide_eq_true_2 True True.intro⟩
  letI hNormMaskSPutMemN : (v : Any.t.{0}) →
      HNormBool ((msk_scp MemN.scopes (msk_true («Σ» := «Σ»))) _ (subevent EventUnit.{0} (pgE.SPut
        MemI.v_mem v)) ||
        SB.msk_default («Σ» := «Σ») _ (subevent EventUnit.{0} (pgE.SPut MemI.v_mem v))) true := fun v =>
    ⟨by simp [msk_scp, MemN.scopes, MemI.scopes, MemI.v_mem,
      SB.msk_default]; exact bool_decide_eq_true_2 True True.intro⟩
  cNormS
  iapply wsim_take_src_fspec
  iintro %u
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold MemA.sub_ptr_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨%Hst_src, ASM⟩
  rcases u with ⟨size, vaddr0, vaddr1, m, ofs0, ofs1, q0, q1, tg⟩
  icases ASM with ⟨%HPRE, LIVE0, LIVE1⟩
  rcases HPRE with
    ⟨Hvarg, Hsize0, Hsize1, Hdiff0, Hdiff1, Hwv0, Hwv1⟩
  rw [← Hst_src, Hvarg]
  simp only [Any.upcast_downcast]
  iunfold MemUNProof.Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEMS, MEM, %Hsim_mem, MEMOWN, INIT⟩
  unfold MemN.sub_ptr MemI.sub_ptr_mode FailureMode.cget
  simp only [FailureMode.unwrap_N]
  cNormS
  cNormT
  iapply wsim_tau_tgt
  cNormS
  cNormT
  unfold MemI.sub_ptr
  letI hNormMaskSGetMem :
      HNormBool ((MemI.mask («Σ» := «Σ»)) _ (subevent Any.t.{0} (pgE.SGet MemI.v_mem)) ||
        SB.msk_default («Σ» := «Σ») _ (subevent Any.t.{0} (pgE.SGet MemI.v_mem))) true :=
    { HNormBool_equal := by
        simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real, msk_scp,
          SB.msk_default]
        exact bool_decide_eq_true_2 True True.intro }
  cNormS
  cNormT
  cNormS
  cNormS
  iapply wsim_sget_src
  isplitl [MEMS]
  · iexact MEMS
  · iintro MEMS
    cNormS
    iapply wsim_sget_tgt
    isplitl [MEM]
    · iexact MEM
    · iintro MEM
      cNormS
      cNormT
      ihave %Hptr0 := live_is_ptr_ofs vaddr0 m tg q0 ofs0 $$ LIVE0
      ihave %Hptr1 := live_is_ptr_ofs vaddr1 m tg q1 ofs1 $$ LIVE1
      ihave HAS0 := live_offset_exchage vaddr0 m tg q0 ofs0 $$ LIVE0
      ihave HAS1 := live_offset_exchage vaddr1 m tg q1 ofs1 $$ LIVE1
      cases Hblk : m.blk with
      | none =>
          iunfold has_offset in HAS0
          ieval (simp [Hblk]) in HAS0
          icases HAS0 with %Hfalse
          contradiction
      | some b =>
          iunfold has_offset in HAS0 HAS1
          ieval (simp [Hblk]) in HAS0 HAS1
          icases HAS0 with ⟨ALLOC0, OFF0⟩
          icases HAS1 with ⟨ALLOC1, OFF1⟩
          ihave OFF0S := _has_offset_dup vaddr0 m ofs0 $$ OFF0
          icases OFF0S with ⟨OFF0_SEM, OFF0_POST⟩
          ihave OFF1S := _has_offset_dup vaddr1 m ofs1 $$ OFF1
          icases OFF1S with ⟨OFF1_SEM, OFF1_POST⟩
          ihave %Hsem : iprop(⌜Cop._sem_ptr_sub_join_common
              vaddr0 vaddr1 mem_tgt = some (Ptrofs.sub ofs0 ofs1)⌝)
              $$ [MEMOWN OFF0_SEM OFF1_SEM]
          · cases Hsim_mem with
            | sim_mem_intro _ p a s c SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
                rcases ptr64_val_cases vaddr0 Hptr0 with
                    ⟨i0, rfl⟩ | ⟨b0, o0, rfl⟩
                · rcases ptr64_val_cases vaddr1 Hptr1 with
                      ⟨i1, rfl⟩ | ⟨b1, o1, rfl⟩
                  · iunfold _has_offset in OFF0_SEM OFF1_SEM
                    ieval (rewrite [Seal.sealing_eq]) in OFF0_SEM OFF1_SEM
                    ieval (simp [Archi.ptr64, Hblk]) in OFF0_SEM OFF1_SEM
                    icases OFF0_SEM with ⟨SZ0, OFF0_SEM⟩
                    icases OFF0_SEM as (base0) ⟨BASE0, %HOFF0⟩
                    icases OFF1_SEM with ⟨SZ1, OFF1_SEM⟩
                    icases OFF1_SEM as (base1) ⟨BASE1, %HOFF1⟩
                    ihave %Hbase : iprop(⌜base0 = base1⌝) $$ [BASE0 BASE1]
                    · iapply (_has_base_unique (some b) base0 base1)
                      rw [show ULift.up
                          (_has_base (some b) base0 • _has_base (some b) base1) =
                        (ULift.up (_has_base (some b) base0) : ClightMemRA) •
                          ULift.up (_has_base (some b) base1) by rfl, own_op]
                      isplitl [BASE0]
                      · iexact BASE0
                      · iexact BASE1
                    subst base1
                    ipure_intro
                    simpa [Cop._sem_ptr_sub_join_common, Cop._sem_ptr_sub,
                      Archi.ptr64] using
                      (offsets_sub_eq i0 i1 base0 ofs0 ofs1
                        HOFF0.1 HOFF1.1)
                  · iunfold _has_offset in OFF0_SEM OFF1_SEM
                    ieval (rewrite [Seal.sealing_eq]) in OFF0_SEM OFF1_SEM
                    ieval (simp [Archi.ptr64, Hblk]) in OFF0_SEM OFF1_SEM
                    icases OFF0_SEM with ⟨SZ0, OFF0_SEM⟩
                    icases OFF0_SEM as (base0) ⟨BASE0, %HOFF0⟩
                    icases OFF1_SEM with ⟨SZ1, %HOFF1⟩
                    have Hb1 : b1 = b := HOFF1.1
                    have Ho1 : o1 = ofs1 := HOFF1.2.1.symm
                    subst b1
                    subst o1
                    ihave %HvalidBase := own_valid_2
                      (clightmemGS.clightmem_name «Σ»)
                      (ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA)
                      (ULift.up (_has_base (some b) base0) : ClightMemRA) $$
                        [MEMOWN BASE0]
                    · isplitl [MEMOWN]
                      · iexact MEMOWN
                      · iexact BASE0
                    have HvalidBase' : Valid
                        (op (α := memUR) (((● p, ● a), s), c)
                          (_has_base (some b) base0)) := by
                      exact HvalidBase
                    ipure_intro
                    have Hsum : Ptrofs.unsigned base0 +
                        Ptrofs.unsigned ofs0 ≤ Ptrofs.max_unsigned := by
                      unfold weak_valid at Hwv0
                      omega
                    have Haddr := ptr_arith i0 base0 ofs0 HOFF0.1 Hsum
                    have Hconc := base_captured p a s c mem_tgt SIM_CONC
                      b base0 HvalidBase'
                    have Hneq := long_not_zero i0 base0 ofs0 m
                      HOFF0.1 HOFF0.2.1 HOFF0.2.2 Hwv0
                    exact sem_sub_long_ptr mem_tgt b base0 ofs0 ofs1 i0
                      Hneq Hconc Haddr.symm HOFF0.1
                · rcases ptr64_val_cases vaddr1 Hptr1 with
                      ⟨i1, rfl⟩ | ⟨b1, o1, rfl⟩
                  · iunfold _has_offset in OFF0_SEM OFF1_SEM
                    ieval (rewrite [Seal.sealing_eq]) in OFF0_SEM OFF1_SEM
                    ieval (simp [Archi.ptr64, Hblk]) in OFF0_SEM OFF1_SEM
                    icases OFF0_SEM with ⟨SZ0, %HOFF0⟩
                    icases OFF1_SEM with ⟨SZ1, OFF1_SEM⟩
                    icases OFF1_SEM as (base1) ⟨BASE1, %HOFF1⟩
                    have Hb0 : b0 = b := HOFF0.1
                    have Ho0 : o0 = ofs0 := HOFF0.2.1.symm
                    subst b0
                    subst o0
                    ihave %HvalidBase := own_valid_2
                      (clightmemGS.clightmem_name «Σ»)
                      (ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA)
                      (ULift.up (_has_base (some b) base1) : ClightMemRA) $$
                        [MEMOWN BASE1]
                    · isplitl [MEMOWN]
                      · iexact MEMOWN
                      · iexact BASE1
                    have HvalidBase' : Valid
                        (op (α := memUR) (((● p, ● a), s), c)
                          (_has_base (some b) base1)) := by
                      exact HvalidBase
                    ipure_intro
                    have Hsum : Ptrofs.unsigned base1 +
                        Ptrofs.unsigned ofs1 ≤ Ptrofs.max_unsigned := by
                      unfold weak_valid at Hwv1
                      omega
                    have Haddr := ptr_arith i1 base1 ofs1 HOFF1.1 Hsum
                    have Hconc := base_captured p a s c mem_tgt SIM_CONC
                      b base1 HvalidBase'
                    have Hneq := long_not_zero i1 base1 ofs1 m
                      HOFF1.1 HOFF1.2.1 HOFF1.2.2 Hwv1
                    exact sem_sub_ptr_long mem_tgt b base1 ofs0 ofs1 i1
                      Hneq Hconc Haddr.symm HOFF1.1
                  · iunfold _has_offset in OFF0_SEM OFF1_SEM
                    ieval (rewrite [Seal.sealing_eq]) in OFF0_SEM OFF1_SEM
                    ieval (simp [Hblk]) in OFF0_SEM OFF1_SEM
                    icases OFF0_SEM with ⟨SZ0, %HOFF0⟩
                    icases OFF1_SEM with ⟨SZ1, %HOFF1⟩
                    have Hb0 : b0 = b := HOFF0.1
                    have Hb1 : b1 = b := HOFF1.1
                    have Ho0 : o0 = ofs0 := HOFF0.2.1.symm
                    have Ho1 : o1 = ofs1 := HOFF1.2.1.symm
                    subst b0
                    subst b1
                    subst o0
                    subst o1
                    ipure_intro
                    simp [Cop._sem_ptr_sub_join_common, Cop._sem_ptr_sub]
          · have Hcond := size_condition size Hsize0 Hsize1
            rw [Hsem, Hcond]
            cNormS
            cNormT
            ihave LIVE0_POST : iprop(is_alive m tg q0
                (Val.subl vaddr0 (Vptrofs ofs0))) $$ [ALLOC0 OFF0_POST]
            · iapply (live_offset_exchage_rev vaddr0 m tg q0 ofs0)
              iunfold has_offset
              ieval (simp [Hblk])
              isplitl [ALLOC0]
              · iexact ALLOC0
              · iexact OFF0_POST
            ihave LIVE1_POST : iprop(is_alive m tg q1
                (Val.subl vaddr1 (Vptrofs ofs1))) $$ [ALLOC1 OFF1_POST]
            · iapply (live_offset_exchage_rev vaddr1 m tg q1 ofs1)
              iunfold has_offset
              ieval (simp [Hblk])
              isplitl [ALLOC1]
              · iexact ALLOC1
              · iexact OFF1_POST
            have HsizeSigned : Ptrofs.min_signed ≤ size ∧
                size ≤ Ptrofs.max_signed := by
              constructor
              · have Hmin : Ptrofs.min_signed < 0 := by
                  simp [Ptrofs.min_signed, Ptrofs.wordsize, Archi.ptr64,
                    wordMinSigned, wordHalfModulus, wordModulus]
                omega
              · exact Hsize1
            have Hdiv := divs_sub_repr ofs0 ofs1 size
              ⟨Hdiff0, Hdiff1⟩ HsizeSigned
            cNormS
            iapply wsim_choose_src
            iexists (((Vptrofs (Ptrofs.divs (Ptrofs.sub ofs0 ofs1)
              (Ptrofs.repr size)))↑) : Any.t.{0})
            cNormS
            iapply wsim_guarantee_src
            isplitl [LIVE0_POST LIVE1_POST]
            · simp only [MemA.sub_ptr_spec, fspec_simple, fspec_mk]
              isplitl []
              · ipure_intro
                trivial
              · isplitl []
                · ipure_intro
                  rw [Hdiv]
                · isplitl [LIVE0_POST]
                  · iexact LIVE0_POST
                  · iexact LIVE1_POST
            · cNormS
              cNormS
              cNormT
              iapply wsim_ret
              iunfold ist_with_eq
              isplitl []
              · ipure_intro
                rfl
              · iapply CLOSE
                iunfold MemUNProof.Ist
                iexists mem_tgt
                iexists mem_src
                isplitl [MEMS]
                · iexact MEMS
                · isplitl [MEM]
                  · iexact MEM
                  · isplitl []
                    · ipure_intro
                      exact Hsim_mem
                    · isplitl [MEMOWN]
                      · iexact MEMOWN
                      · iexact INIT

end ClightPlusMemUNproof_subptr

end
end ClightPlus
