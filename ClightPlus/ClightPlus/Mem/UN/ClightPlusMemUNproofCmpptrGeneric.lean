/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
public import ClightPlus.Mem.UN.ClightPlusMemUNState
public import ClightPlus.Mem.IA.ClightPlusMemIAproofCmpptr
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # U/N pointer-comparison proof

Lean port of `mem/UN/ClightPlusMemUNproof_cmpptr.v`.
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

namespace ClightPlusMemUNproof_cmpptr

open ClightPlusMemIAproof_cmpptr

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

variable (SpMem : specmap.{0} «Σ»)

/-- Execute every original native comparison case once on the exact ambient maps.
The accessor retains the same physical/logical witnesses and complete init
resources so arbitrary registered-header clients can close their relation. -/
theorem simF_cmp_ptr_same_state_in (Ms Mt : CRIS.Mod.t.{0} «Σ»)
    (LOOKS : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Ms)) (fid MemName.cmp_ptr) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem))) (fid MemName.cmp_ptr))
    (LOOKT : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Mt)) (fid MemName.cmp_ptr) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemI.t (Γ := Γ) (β := β) (τ := τ) genv))) (fid MemName.cmp_ptr))
    (Q : stateGS «Σ» → iProp «Σ»)
    (ACCESS : ⊢@{iProp «Σ»} iprop(□ ∀ STATE,
      Q STATE -∗ ∃ mem_tgt mem_src,
        ClightPlusMemUNproof_load.LoadState genv STATE mem_tgt mem_src ∗
        (ClightPlusMemUNproof_load.LoadState genv STATE mem_tgt mem_src -∗ Q STATE))) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
        Ms Mt Q (fid MemName.cmp_ptr) := by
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
  letI hNormMaskSGetMem :
      HNormBool ((MemI.mask («Σ» := «Σ»)) _ (subevent Any.t.{0} (pgE.SGet MemI.v_mem)) ||
        SB.msk_default («Σ» := «Σ») _ (subevent Any.t.{0} (pgE.SGet MemI.v_mem))) true :=
    { HNormBool_equal := by
        simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real, msk_scp,
          SB.msk_default]
        exact bool_decide_eq_true_2 True True.intro }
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
  rcases u with c | u
  · iunfold MemA.cmp_ptr_spec, add_fspec, MemA.cmp_ptr_spec0,
      fspec_simple, fspec_mk in ASM
    icases ASM with ⟨%Hst_src, %Hvarg⟩
    rw [← Hst_src, Hvarg]
    simp only [Any.upcast_downcast]
    clear Hst_src Hvarg
    ihave OPEN := ACC $$ %STATE IST
    icases OPEN as (mem_tgt mem_src) ⟨IST,CLOSE⟩
    iunfold ClightPlusMemUNproof_load.LoadState in IST
    icases IST with ⟨MEMS, MEM, %Hsim_mem, MEMOWN, INIT⟩
    unfold MemN.cmp_ptr MemI.cmp_ptr_mode FailureMode.cget
    simp only [FailureMode.unwrap_N]
    cNormS
    cNormT
    iapply wsim_tau_tgt
    cNormS
    cNormT
    unfold MemI.cmp_ptr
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
        simp only [Archi.ptr64, if_true]
        have Hcmp : cmplu_join_common mem_tgt c Vnullptr Vnullptr =
            some (match c with | Ceq | Cle | Cge => true | _ => false) := by
          cases c <;>
            simp [cmplu_join_common, Val.cmplu_bool, Vnullptr, Archi.ptr64,
              Int64.cmpu, wordCmpu, wordEq, wordLtu]
        rw [Hcmp]
        cNormS
        cNormT
        cNormS
        iapply wsim_choose_src
        iexists (Any.upcast (T := Bool) (match c with
          | Ceq | Cle | Cge => true
          | _ => false))
        cNormS
        iapply wsim_guarantee_src
        isplitl []
        · simp only [MemA.cmp_ptr_spec, add_fspec, MemA.cmp_ptr_spec0,
            fspec_simple, fspec_mk]
          ipure_intro
          constructor
          · cases c <;> rfl
          · cases c <;> rfl
        · cNormS
          cNormS
          cNormT
          iapply wsim_ret
          iunfold ist_with_eq
          isplitl []
          · ipure_intro
            cases c <;> rfl
          · iapply CLOSE
            iunfold ClightPlusMemUNproof_load.LoadState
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
  · rcases u with u | u
    · iunfold MemA.cmp_ptr_spec, add_fspec, MemA.cmp_ptr_spec1,
        fspec_simple, fspec_mk in ASM
      icases ASM with ⟨%Hst_src, ASM⟩
      rcases u with ⟨c, vaddr, m, tg, q, ofs⟩
      icases ASM with ⟨%HPRE, LIVE⟩
      rcases HPRE with ⟨Hvarg, Hwv, Hc⟩
      rw [← Hst_src, Hvarg]
      simp only [Any.upcast_downcast]
      clear Hst_src Hvarg
      ihave OPEN := ACC $$ %STATE IST
      icases OPEN as (mem_tgt mem_src) ⟨IST,CLOSE⟩
      iunfold ClightPlusMemUNproof_load.LoadState in IST
      icases IST with ⟨MEMS, MEM, %Hsim_mem, MEMOWN, INIT⟩
      unfold MemN.cmp_ptr MemI.cmp_ptr_mode FailureMode.cget
      simp only [FailureMode.unwrap_N]
      cNormS
      cNormT
      iapply wsim_tau_tgt
      cNormS
      cNormT
      unfold MemI.cmp_ptr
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
          simp only [Archi.ptr64, if_true]
          ihave %Hptr := live_is_ptr_ofs vaddr m tg q ofs $$ LIVE
          ihave HAS := live_offset_exchage vaddr m tg q ofs $$ LIVE
          cases Hblk : m.blk with
          | none =>
              iunfold has_offset in HAS
              ieval (simp [Hblk]) in HAS
              icases HAS with %Hfalse
              contradiction
          | some b =>
              iunfold has_offset in HAS
              ieval (simp [Hblk]) in HAS
              icases HAS with ⟨ALLOC, OFF⟩
              ihave OFFS := _has_offset_dup vaddr m ofs $$ OFF
              icases OFFS with ⟨OFF_SEM, OFF_POST⟩
              ihave %Hsem : iprop(⌜cmplu_join_common mem_tgt c
                  Vnullptr vaddr =
                some (match c with | Ceq => false | _ => true)⌝)
                  $$ [MEMOWN ALLOC OFF_SEM]
              · cases Hsim_mem with
                | sim_mem_intro _ p a s conc SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
                    rcases ptr64_val_cases vaddr Hptr with
                        ⟨i, rfl⟩ | ⟨b', o, rfl⟩
                    · iunfold _has_offset in OFF_SEM
                      ieval (rewrite [Seal.sealing_eq]) in OFF_SEM
                      ieval (simp [Archi.ptr64, Hblk]) in OFF_SEM
                      icases OFF_SEM with ⟨SZ, OFF_SEM⟩
                      icases OFF_SEM as (base) ⟨BASE, %HOFF⟩
                      ipure_intro
                      have Hbase : Ptrofs.unsigned base ≠ 0 := HOFF.2.1
                      have Hne := long_not_zero i base ofs m HOFF.1 Hbase
                        HOFF.2.2 Hwv
                      exact cmp_null_long mem_tgt c i Hne Hc
                    · iunfold _has_offset in OFF_SEM
                      ieval (rewrite [Seal.sealing_eq]) in OFF_SEM
                      ieval (simp [Hblk]) in OFF_SEM
                      icases OFF_SEM with ⟨SZ, %HOFF⟩
                      have Hb : b' = b := HOFF.1
                      have Ho : o = ofs := HOFF.2.1.symm
                      subst b'
                      subst o
                      ihave %HvalidAlloc := own_valid_2
                        (clightmemGS.clightmem_name «Σ»)
                        (ULift.up ((((● p, ● a), s), conc) : memUR) :
                          ClightMemRA)
                        (ULift.up (_allocated_with b tg q) : ClightMemRA)
                          $$ [MEMOWN ALLOC]
                      · isplitl [MEMOWN]
                        · iexact MEMOWN
                        · iexact ALLOC
                      ihave %HvalidSize := own_valid_2
                        (clightmemGS.clightmem_name «Σ»)
                        (ULift.up ((((● p, ● a), s), conc) : memUR) :
                          ClightMemRA)
                        (ULift.up (_has_size (some b) m.sz) : ClightMemRA)
                          $$ [MEMOWN SZ]
                      · isplitl [MEMOWN]
                        · iexact MEMOWN
                        · iexact SZ
                      ipure_intro
                      have HvalidAlloc' : Valid
                          (op (α := memUR) (((● p, ● a), s), conc)
                            (_allocated_with b tg q)) := HvalidAlloc
                      have HvalidSize' : Valid
                          (op (α := memUR) (((● p, ● a), s), conc)
                            (_has_size (some b) m.sz)) := HvalidSize
                      have Hszpos : 0 < m.sz := m.SZPOS (by simp [Hblk])
                      have Hweak := allocated_weak_valid_pointer p a s conc
                        mem_tgt SIM_ALLOC b tg q m.sz ofs HvalidAlloc'
                        HvalidSize' Hszpos Hwv
                      exact cmp_null_ptr mem_tgt c b ofs Hweak Hc
              rw [Hsem]
              cNormS
              cNormT
              ihave LIVE_POST : iprop(is_alive m tg q
                  (Val.subl vaddr (Vptrofs ofs))) $$ [ALLOC OFF_POST]
              · iapply (live_offset_exchage_rev vaddr m tg q ofs)
                iunfold has_offset
                ieval (simp [Hblk])
                isplitl [ALLOC]
                · iexact ALLOC
                · iexact OFF_POST
              cNormS
              iapply wsim_choose_src
              iexists (Any.upcast (T := Bool)
                (match c with | Ceq => false | _ => true))
              cNormS
              iapply wsim_guarantee_src
              isplitl [LIVE_POST]
              · simp only [MemA.cmp_ptr_spec, add_fspec,
                  MemA.cmp_ptr_spec1, fspec_simple, fspec_mk]
                isplitl []
                · ipure_intro
                  cases c <;> rfl
                · isplitl []
                  · ipure_intro
                    cases c <;> rfl
                  · iexact LIVE_POST
              · cNormS
                cNormS
                cNormT
                iapply wsim_ret
                iunfold ist_with_eq
                isplitl []
                · ipure_intro
                  cases c <;> rfl
                · iapply CLOSE
                  iunfold ClightPlusMemUNproof_load.LoadState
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
    · rcases u with u | u
      · iunfold MemA.cmp_ptr_spec, add_fspec, MemA.cmp_ptr_spec2,
          fspec_simple, fspec_mk in ASM
        icases ASM with ⟨%Hst_src, ASM⟩
        rcases u with ⟨c, vaddr, m, tg, q, ofs⟩
        icases ASM with ⟨%HPRE, LIVE⟩
        rcases HPRE with ⟨Hvarg, Hwv, Hc⟩
        rw [← Hst_src, Hvarg]
        simp only [Any.upcast_downcast]
        clear Hst_src Hvarg
        ihave OPEN := ACC $$ %STATE IST
        icases OPEN as (mem_tgt mem_src) ⟨IST,CLOSE⟩
        iunfold ClightPlusMemUNproof_load.LoadState in IST
        icases IST with ⟨MEMS, MEM, %Hsim_mem, MEMOWN, INIT⟩
        unfold MemN.cmp_ptr MemI.cmp_ptr_mode FailureMode.cget
        simp only [FailureMode.unwrap_N]
        cNormS
        cNormT
        iapply wsim_tau_tgt
        cNormS
        cNormT
        unfold MemI.cmp_ptr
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
            simp only [Archi.ptr64, if_true]
            ihave %Hptr := live_is_ptr_ofs vaddr m tg q ofs $$ LIVE
            ihave HAS := live_offset_exchage vaddr m tg q ofs $$ LIVE
            cases Hblk : m.blk with
            | none =>
                iunfold has_offset in HAS
                ieval (simp [Hblk]) in HAS
                icases HAS with %Hfalse
                contradiction
            | some b =>
                iunfold has_offset in HAS
                ieval (simp [Hblk]) in HAS
                icases HAS with ⟨ALLOC, OFF⟩
                ihave OFFS := _has_offset_dup vaddr m ofs $$ OFF
                icases OFFS with ⟨OFF_SEM, OFF_POST⟩
                ihave %Hsem : iprop(⌜cmplu_join_common mem_tgt c
                    vaddr Vnullptr =
                  some (match c with | Ceq => false | _ => true)⌝)
                    $$ [MEMOWN ALLOC OFF_SEM]
                · cases Hsim_mem with
                  | sim_mem_intro _ p a s conc SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
                      rcases ptr64_val_cases vaddr Hptr with
                          ⟨i, rfl⟩ | ⟨b', o, rfl⟩
                      · iunfold _has_offset in OFF_SEM
                        ieval (rewrite [Seal.sealing_eq]) in OFF_SEM
                        ieval (simp [Archi.ptr64, Hblk]) in OFF_SEM
                        icases OFF_SEM with ⟨SZ, OFF_SEM⟩
                        icases OFF_SEM as (base) ⟨BASE, %HOFF⟩
                        ipure_intro
                        have Hbase : Ptrofs.unsigned base ≠ 0 := HOFF.2.1
                        have Hne := long_not_zero i base ofs m HOFF.1 Hbase
                          HOFF.2.2 Hwv
                        exact cmp_long_null mem_tgt c i Hne Hc
                      · iunfold _has_offset in OFF_SEM
                        ieval (rewrite [Seal.sealing_eq]) in OFF_SEM
                        ieval (simp [Hblk]) in OFF_SEM
                        icases OFF_SEM with ⟨SZ, %HOFF⟩
                        have Hb : b' = b := HOFF.1
                        have Ho : o = ofs := HOFF.2.1.symm
                        subst b'
                        subst o
                        ihave %HvalidAlloc := own_valid_2
                          (clightmemGS.clightmem_name «Σ»)
                          (ULift.up ((((● p, ● a), s), conc) : memUR) :
                            ClightMemRA)
                          (ULift.up (_allocated_with b tg q) : ClightMemRA)
                            $$ [MEMOWN ALLOC]
                        · isplitl [MEMOWN]
                          · iexact MEMOWN
                          · iexact ALLOC
                        ihave %HvalidSize := own_valid_2
                          (clightmemGS.clightmem_name «Σ»)
                          (ULift.up ((((● p, ● a), s), conc) : memUR) :
                            ClightMemRA)
                          (ULift.up (_has_size (some b) m.sz) : ClightMemRA)
                            $$ [MEMOWN SZ]
                        · isplitl [MEMOWN]
                          · iexact MEMOWN
                          · iexact SZ
                        ipure_intro
                        have HvalidAlloc' : Valid
                            (op (α := memUR) (((● p, ● a), s), conc)
                              (_allocated_with b tg q)) := HvalidAlloc
                        have HvalidSize' : Valid
                            (op (α := memUR) (((● p, ● a), s), conc)
                              (_has_size (some b) m.sz)) := HvalidSize
                        have Hszpos : 0 < m.sz := m.SZPOS (by simp [Hblk])
                        have Hweak := allocated_weak_valid_pointer p a s conc
                          mem_tgt SIM_ALLOC b tg q m.sz ofs HvalidAlloc'
                          HvalidSize' Hszpos Hwv
                        exact cmp_ptr_null mem_tgt c b ofs Hweak Hc
                rw [Hsem]
                cNormS
                cNormT
                ihave LIVE_POST : iprop(is_alive m tg q
                    (Val.subl vaddr (Vptrofs ofs))) $$ [ALLOC OFF_POST]
                · iapply (live_offset_exchage_rev vaddr m tg q ofs)
                  iunfold has_offset
                  ieval (simp [Hblk])
                  isplitl [ALLOC]
                  · iexact ALLOC
                  · iexact OFF_POST
                cNormS
                iapply wsim_choose_src
                iexists (Any.upcast (T := Bool)
                  (match c with | Ceq => false | _ => true))
                cNormS
                iapply wsim_guarantee_src
                isplitl [LIVE_POST]
                · simp only [MemA.cmp_ptr_spec, add_fspec,
                    MemA.cmp_ptr_spec2, fspec_simple, fspec_mk]
                  isplitl []
                  · ipure_intro
                    cases c <;> rfl
                  · isplitl []
                    · ipure_intro
                      cases c <;> rfl
                    · iexact LIVE_POST
                · cNormS
                  cNormS
                  cNormT
                  iapply wsim_ret
                  iunfold ist_with_eq
                  isplitl []
                  · ipure_intro
                    cases c <;> rfl
                  · iapply CLOSE
                    iunfold ClightPlusMemUNproof_load.LoadState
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
      · rcases u with u | u
        · iunfold MemA.cmp_ptr_spec, add_fspec, MemA.cmp_ptr_spec3,
            fspec_simple, fspec_mk in ASM
          icases ASM with ⟨%Hst_src, ASM⟩
          rcases u with
            ⟨c, vaddr0, vaddr1, m, ofs0, ofs1, q0, q1, tg⟩
          icases ASM with ⟨%HPRE, LIVE0, LIVE1⟩
          rcases HPRE with ⟨Hvarg, Hwv0, Hwv1⟩
          rw [← Hst_src, Hvarg]
          simp only [Any.upcast_downcast]
          clear Hst_src Hvarg
          ihave OPEN := ACC $$ %STATE IST
          icases OPEN as (mem_tgt mem_src) ⟨IST,CLOSE⟩
          iunfold ClightPlusMemUNproof_load.LoadState in IST
          icases IST with ⟨MEMS, MEM, %Hsim_mem, MEMOWN, INIT⟩
          unfold MemN.cmp_ptr MemI.cmp_ptr_mode FailureMode.cget
          simp only [FailureMode.unwrap_N]
          cNormS
          cNormT
          iapply wsim_tau_tgt
          cNormS
          cNormT
          unfold MemI.cmp_ptr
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
              simp only [Archi.ptr64, if_true]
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
                  ihave %Hsem : iprop(⌜cmplu_join_common mem_tgt c
                      vaddr0 vaddr1 = some (MemA.cmp_ofs c
                        (Ptrofs.unsigned ofs0) (Ptrofs.unsigned ofs1))⌝)
                      $$ [MEMOWN ALLOC0 ALLOC1 OFF0_SEM OFF1_SEM]
                  · cases Hsim_mem with
                    | sim_mem_intro _ p a s conc SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
                        rcases ptr64_val_cases vaddr0 Hptr0 with
                            ⟨i0, rfl⟩ | ⟨b0, o0, rfl⟩
                        · rcases ptr64_val_cases vaddr1 Hptr1 with
                              ⟨i1, rfl⟩ | ⟨b1, o1, rfl⟩
                          · iunfold _has_offset in OFF0_SEM OFF1_SEM
                            ieval (rewrite [Seal.sealing_eq]) in OFF0_SEM OFF1_SEM
                            ieval (simp [Archi.ptr64, Hblk]) in
                              OFF0_SEM OFF1_SEM
                            icases OFF0_SEM with ⟨SZ0, OFF0_SEM⟩
                            icases OFF0_SEM as (base0) ⟨BASE0, %HOFF0⟩
                            icases OFF1_SEM with ⟨SZ1, OFF1_SEM⟩
                            icases OFF1_SEM as (base1) ⟨BASE1, %HOFF1⟩
                            ihave %Hbase := _has_base_unique (some b)
                              base0 base1 $$ [BASE0 BASE1]
                            · rw [show ULift.up
                                  (_has_base (some b) base0 •
                                    _has_base (some b) base1) =
                                (ULift.up (_has_base (some b) base0) :
                                    ClightMemRA) •
                                  ULift.up (_has_base (some b) base1) by rfl,
                                own_op]
                              isplitl [BASE0]
                              · iexact BASE0
                              · iexact BASE1
                            subst base1
                            ipure_intro
                            have Hsum0 : Ptrofs.unsigned base0 +
                                Ptrofs.unsigned ofs0 ≤ Ptrofs.max_unsigned := by
                              unfold weak_valid at Hwv0
                              omega
                            have Hsum1 : Ptrofs.unsigned base0 +
                                Ptrofs.unsigned ofs1 ≤ Ptrofs.max_unsigned := by
                              unfold weak_valid at Hwv1
                              omega
                            have Haddr0 := ptr_arith i0 base0 ofs0
                              HOFF0.1 Hsum0
                            have Haddr1 := ptr_arith i1 base0 ofs1
                              HOFF1.1 Hsum1
                            simp only [cmplu_join_common, Val.cmplu_bool,
                              Option.some.injEq]
                            exact cmp_int64_base c i0 i1
                              (Ptrofs.unsigned ofs0) (Ptrofs.unsigned ofs1)
                              (Ptrofs.unsigned base0) Haddr0.symm Haddr1.symm
                          · iunfold _has_offset in OFF0_SEM OFF1_SEM
                            ieval (rewrite [Seal.sealing_eq]) in OFF0_SEM OFF1_SEM
                            ieval (simp [Archi.ptr64, Hblk]) in
                              OFF0_SEM OFF1_SEM
                            icases OFF0_SEM with ⟨SZ0, OFF0_SEM⟩
                            icases OFF0_SEM as (base) ⟨BASE, %HOFF0⟩
                            icases OFF1_SEM with ⟨SZ1, %HOFF1⟩
                            have Hb1 : b1 = b := HOFF1.1
                            have Ho1 : o1 = ofs1 := HOFF1.2.1.symm
                            subst b1
                            subst o1
                            ihave %HvalidAlloc0 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_allocated_with b tg q0) :
                                ClightMemRA) $$ [MEMOWN ALLOC0]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact ALLOC0
                            ihave %HvalidSize0 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_size (some b) m.sz) :
                                ClightMemRA) $$ [MEMOWN SZ0]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact SZ0
                            ihave %HvalidAlloc1 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_allocated_with b tg q1) :
                                ClightMemRA) $$ [MEMOWN ALLOC1]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact ALLOC1
                            ihave %HvalidSize1 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_size (some b) m.sz) :
                                ClightMemRA) $$ [MEMOWN SZ1]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact SZ1
                            ihave %HvalidBase := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_base (some b) base) :
                                ClightMemRA) $$ [MEMOWN BASE]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact BASE
                            ipure_intro
                            have HA0 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_allocated_with b tg q0)) := HvalidAlloc0
                            have HS0 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_size (some b) m.sz)) := HvalidSize0
                            have HA1 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_allocated_with b tg q1)) := HvalidAlloc1
                            have HS1 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_size (some b) m.sz)) := HvalidSize1
                            have HB : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_base (some b) base)) := HvalidBase
                            have Hszpos : 0 < m.sz := m.SZPOS (by simp [Hblk])
                            have Hw0 := allocated_weak_valid_pointer p a s conc
                              mem_tgt SIM_ALLOC b tg q0 m.sz ofs0 HA0 HS0
                              Hszpos Hwv0
                            have Hw1 := allocated_weak_valid_pointer p a s conc
                              mem_tgt SIM_ALLOC b tg q1 m.sz ofs1 HA1 HS1
                              Hszpos Hwv1
                            have Hsum0 : Ptrofs.unsigned base +
                                Ptrofs.unsigned ofs0 ≤ Ptrofs.max_unsigned := by
                              unfold weak_valid at Hwv0
                              omega
                            have Hsum1 : Ptrofs.unsigned base +
                                Ptrofs.unsigned ofs1 ≤ Ptrofs.max_unsigned := by
                              unfold weak_valid at Hwv1
                              omega
                            have Haddr0 := ptr_arith i0 base ofs0
                              HOFF0.1 Hsum0
                            have Hconc := base_captured p a s conc mem_tgt
                              SIM_CONC b base HB
                            have Hne := long_not_zero i0 base ofs0 m
                              HOFF0.1 HOFF0.2.1 HOFF0.2.2 Hwv0
                            exact cmplu_long_ptr_same mem_tgt b base ofs0
                              ofs1 i0 c Hne Hconc Haddr0.symm Hsum1 Hw0 Hw1
                        · rcases ptr64_val_cases vaddr1 Hptr1 with
                              ⟨i1, rfl⟩ | ⟨b1, o1, rfl⟩
                          · iunfold _has_offset in OFF0_SEM OFF1_SEM
                            ieval (rewrite [Seal.sealing_eq]) in OFF0_SEM OFF1_SEM
                            ieval (simp [Archi.ptr64, Hblk]) in
                              OFF0_SEM OFF1_SEM
                            icases OFF0_SEM with ⟨SZ0, %HOFF0⟩
                            icases OFF1_SEM with ⟨SZ1, OFF1_SEM⟩
                            icases OFF1_SEM as (base) ⟨BASE, %HOFF1⟩
                            have Hb0 : b0 = b := HOFF0.1
                            have Ho0 : o0 = ofs0 := HOFF0.2.1.symm
                            subst b0
                            subst o0
                            ihave %HvalidAlloc0 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_allocated_with b tg q0) :
                                ClightMemRA) $$ [MEMOWN ALLOC0]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact ALLOC0
                            ihave %HvalidSize0 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_size (some b) m.sz) :
                                ClightMemRA) $$ [MEMOWN SZ0]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact SZ0
                            ihave %HvalidAlloc1 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_allocated_with b tg q1) :
                                ClightMemRA) $$ [MEMOWN ALLOC1]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact ALLOC1
                            ihave %HvalidSize1 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_size (some b) m.sz) :
                                ClightMemRA) $$ [MEMOWN SZ1]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact SZ1
                            ihave %HvalidBase := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_base (some b) base) :
                                ClightMemRA) $$ [MEMOWN BASE]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact BASE
                            ipure_intro
                            have HA0 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_allocated_with b tg q0)) := HvalidAlloc0
                            have HS0 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_size (some b) m.sz)) := HvalidSize0
                            have HA1 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_allocated_with b tg q1)) := HvalidAlloc1
                            have HS1 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_size (some b) m.sz)) := HvalidSize1
                            have HB : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_base (some b) base)) := HvalidBase
                            have Hszpos : 0 < m.sz := m.SZPOS (by simp [Hblk])
                            have Hw0 := allocated_weak_valid_pointer p a s conc
                              mem_tgt SIM_ALLOC b tg q0 m.sz ofs0 HA0 HS0
                              Hszpos Hwv0
                            have Hw1 := allocated_weak_valid_pointer p a s conc
                              mem_tgt SIM_ALLOC b tg q1 m.sz ofs1 HA1 HS1
                              Hszpos Hwv1
                            have Hsum0 : Ptrofs.unsigned base +
                                Ptrofs.unsigned ofs0 ≤ Ptrofs.max_unsigned := by
                              unfold weak_valid at Hwv0
                              omega
                            have Hsum1 : Ptrofs.unsigned base +
                                Ptrofs.unsigned ofs1 ≤ Ptrofs.max_unsigned := by
                              unfold weak_valid at Hwv1
                              omega
                            have Haddr1 := ptr_arith i1 base ofs1
                              HOFF1.1 Hsum1
                            have Hconc := base_captured p a s conc mem_tgt
                              SIM_CONC b base HB
                            have Hne := long_not_zero i1 base ofs1 m
                              HOFF1.1 HOFF1.2.1 HOFF1.2.2 Hwv1
                            exact cmplu_ptr_long_same mem_tgt b base ofs0
                              ofs1 i1 c Hne Hconc Haddr1.symm Hsum0 Hw0 Hw1
                          · iunfold _has_offset in OFF0_SEM OFF1_SEM
                            ieval (rewrite [Seal.sealing_eq]) in OFF0_SEM OFF1_SEM
                            ieval (simp [Hblk]) in
                              OFF0_SEM OFF1_SEM
                            icases OFF0_SEM with ⟨SZ0, %HOFF0⟩
                            icases OFF1_SEM with ⟨SZ1, %HOFF1⟩
                            have Hb0 : b0 = b := HOFF0.1
                            have Ho0 : o0 = ofs0 := HOFF0.2.1.symm
                            have Hb1 : b1 = b := HOFF1.1
                            have Ho1 : o1 = ofs1 := HOFF1.2.1.symm
                            subst b0
                            subst o0
                            subst b1
                            subst o1
                            ihave %HvalidAlloc0 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_allocated_with b tg q0) :
                                ClightMemRA) $$ [MEMOWN ALLOC0]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact ALLOC0
                            ihave %HvalidSize0 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_size (some b) m.sz) :
                                ClightMemRA) $$ [MEMOWN SZ0]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact SZ0
                            ihave %HvalidAlloc1 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_allocated_with b tg q1) :
                                ClightMemRA) $$ [MEMOWN ALLOC1]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact ALLOC1
                            ihave %HvalidSize1 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_size (some b) m.sz) :
                                ClightMemRA) $$ [MEMOWN SZ1]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact SZ1
                            ipure_intro
                            have HA0 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_allocated_with b tg q0)) := HvalidAlloc0
                            have HS0 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_size (some b) m.sz)) := HvalidSize0
                            have HA1 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_allocated_with b tg q1)) := HvalidAlloc1
                            have HS1 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_size (some b) m.sz)) := HvalidSize1
                            have Hszpos : 0 < m.sz := m.SZPOS (by simp [Hblk])
                            have Hw0 := allocated_weak_valid_pointer p a s conc
                              mem_tgt SIM_ALLOC b tg q0 m.sz ofs0 HA0 HS0
                              Hszpos Hwv0
                            have Hw1 := allocated_weak_valid_pointer p a s conc
                              mem_tgt SIM_ALLOC b tg q1 m.sz ofs1 HA1 HS1
                              Hszpos Hwv1
                            have Hwo0 : Val.valWeakValidPtr
                                (Mem.valid_pointer mem_tgt) b
                                (Ptrofs.unsigned ofs0) = true := by
                              simpa [Val.valWeakValidPtr,
                                Mem.weak_valid_pointer] using Hw0
                            have Hwo1 : Val.valWeakValidPtr
                                (Mem.valid_pointer mem_tgt) b
                                (Ptrofs.unsigned ofs1) = true := by
                              simpa [Val.valWeakValidPtr,
                                Mem.weak_valid_pointer] using Hw1
                            simp [cmplu_join_common, Val.cmplu_bool,
                              Archi.ptr64, Hwo0, Hwo1, cmp_ptrofs]
                  rw [Hsem]
                  cNormS
                  cNormT
                  ihave LIVE0_POST : iprop(is_alive m tg q0
                      (Val.subl vaddr0 (Vptrofs ofs0)))
                      $$ [ALLOC0 OFF0_POST]
                  · iapply (live_offset_exchage_rev vaddr0 m tg q0 ofs0)
                    iunfold has_offset
                    ieval (simp [Hblk])
                    isplitl [ALLOC0]
                    · iexact ALLOC0
                    · iexact OFF0_POST
                  ihave LIVE1_POST : iprop(is_alive m tg q1
                      (Val.subl vaddr1 (Vptrofs ofs1)))
                      $$ [ALLOC1 OFF1_POST]
                  · iapply (live_offset_exchage_rev vaddr1 m tg q1 ofs1)
                    iunfold has_offset
                    ieval (simp [Hblk])
                    isplitl [ALLOC1]
                    · iexact ALLOC1
                    · iexact OFF1_POST
                  cNormS
                  iapply wsim_choose_src
                  iexists (Any.upcast (MemA.cmp_ofs c
                    (Ptrofs.unsigned ofs0) (Ptrofs.unsigned ofs1)))
                  cNormS
                  iapply wsim_guarantee_src
                  isplitl [LIVE0_POST LIVE1_POST]
                  · simp only [MemA.cmp_ptr_spec, add_fspec,
                      MemA.cmp_ptr_spec3, fspec_simple, fspec_mk]
                    isplitl []
                    · ipure_intro
                      trivial
                    · isplitl []
                      · ipure_intro
                        trivial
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
                      cases c <;> rfl
                    · iapply CLOSE
                      iunfold ClightPlusMemUNproof_load.LoadState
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
        · rcases u with u | u
          · iunfold MemA.cmp_ptr_spec, add_fspec, MemA.cmp_ptr_spec4,
              fspec_simple, fspec_mk in ASM
            icases ASM with ⟨%Hst_src, ASM⟩
            rcases u with
              ⟨c, vaddr0, vaddr1, m0, m1, ofs0, ofs1,
                q0, q1, tg0, tg1⟩
            icases ASM with ⟨%HPRE, LIVE0, LIVE1⟩
            rcases HPRE with
              ⟨Hvarg, Hdis, Hvalid0, Hvalid1, Hc⟩
            rw [← Hst_src, Hvarg]
            simp only [Any.upcast_downcast]
            clear Hst_src Hvarg
            ihave OPEN := ACC $$ %STATE IST
            icases OPEN as (mem_tgt mem_src) ⟨IST,CLOSE⟩
            iunfold ClightPlusMemUNproof_load.LoadState in IST
            icases IST with ⟨MEMS, MEM, %Hsim_mem, MEMOWN, INIT⟩
            unfold MemN.cmp_ptr MemI.cmp_ptr_mode FailureMode.cget
            simp only [FailureMode.unwrap_N]
            cNormS
            cNormT
            iapply wsim_tau_tgt
            cNormS
            cNormT
            unfold MemI.cmp_ptr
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
                simp only [Archi.ptr64, if_true]
                ihave %Hptr0 := live_is_ptr_ofs vaddr0 m0 tg0 q0 ofs0
                  $$ LIVE0
                ihave %Hptr1 := live_is_ptr_ofs vaddr1 m1 tg1 q1 ofs1
                  $$ LIVE1
                ihave HAS0 := live_offset_exchage vaddr0 m0 tg0 q0 ofs0
                  $$ LIVE0
                ihave HAS1 := live_offset_exchage vaddr1 m1 tg1 q1 ofs1
                  $$ LIVE1
                cases Hblk0 : m0.blk with
                | none =>
                    iunfold has_offset in HAS0
                    ieval (simp [Hblk0]) in HAS0
                    icases HAS0 with %Hfalse
                    contradiction
                | some b0 =>
                  cases Hblk1 : m1.blk with
                  | none =>
                      iunfold has_offset in HAS1
                      ieval (simp [Hblk1]) in HAS1
                      icases HAS1 with %Hfalse
                      contradiction
                  | some b1 =>
                    have Hblock : b0 ≠ b1 := by
                      intro Heq
                      apply Hdis
                      rw [Hblk0, Hblk1, Heq]
                    iunfold has_offset in HAS0 HAS1
                    ieval (simp [Hblk0]) in HAS0
                    ieval (simp [Hblk1]) in HAS1
                    icases HAS0 with ⟨ALLOC0, OFF0⟩
                    icases HAS1 with ⟨ALLOC1, OFF1⟩
                    ihave OFF0S := _has_offset_dup vaddr0 m0 ofs0 $$ OFF0
                    icases OFF0S with ⟨OFF0_SEM, OFF0_POST⟩
                    ihave OFF1S := _has_offset_dup vaddr1 m1 ofs1 $$ OFF1
                    icases OFF1S with ⟨OFF1_SEM, OFF1_POST⟩
                    ihave %Hsem : iprop(⌜cmplu_join_common mem_tgt c
                        vaddr0 vaddr1 =
                          some (match c with | Ceq => false | _ => true)⌝)
                        $$ [MEMOWN ALLOC0 ALLOC1 OFF0_SEM OFF1_SEM]
                    · cases Hsim_mem with
                      | sim_mem_intro _ p a s conc SIM_CNT SIM_CONC
                          SIM_ALLOC SIM_CA =>
                        rcases ptr64_val_cases vaddr0 Hptr0 with
                            ⟨i0, rfl⟩ | ⟨bp0, op0, rfl⟩
                        · rcases ptr64_val_cases vaddr1 Hptr1 with
                              ⟨i1, rfl⟩ | ⟨bp1, op1, rfl⟩
                          · iunfold _has_offset in OFF0_SEM OFF1_SEM
                            ieval (rewrite [Seal.sealing_eq]) in
                              OFF0_SEM OFF1_SEM
                            ieval (simp [Archi.ptr64, Hblk0]) in OFF0_SEM
                            ieval (simp [Archi.ptr64, Hblk1]) in OFF1_SEM
                            icases OFF0_SEM with ⟨SZ0, OFF0_SEM⟩
                            icases OFF0_SEM as (base0) ⟨BASE0, %HOFF0⟩
                            icases OFF1_SEM with ⟨SZ1, OFF1_SEM⟩
                            icases OFF1_SEM as (base1) ⟨BASE1, %HOFF1⟩
                            ihave %HvalidAlloc0 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_allocated_with b0 tg0 q0) :
                                ClightMemRA) $$ [MEMOWN ALLOC0]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact ALLOC0
                            ihave %HvalidSize0 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_size (some b0) m0.sz) :
                                ClightMemRA) $$ [MEMOWN SZ0]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact SZ0
                            ihave %HvalidAlloc1 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_allocated_with b1 tg1 q1) :
                                ClightMemRA) $$ [MEMOWN ALLOC1]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact ALLOC1
                            ihave %HvalidSize1 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_size (some b1) m1.sz) :
                                ClightMemRA) $$ [MEMOWN SZ1]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact SZ1
                            ihave %HvalidBase0 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_base (some b0) base0) :
                                ClightMemRA) $$ [MEMOWN BASE0]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact BASE0
                            ihave %HvalidBase1 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_base (some b1) base1) :
                                ClightMemRA) $$ [MEMOWN BASE1]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact BASE1
                            ipure_intro
                            have HA0 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_allocated_with b0 tg0 q0)) := HvalidAlloc0
                            have HS0 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_size (some b0) m0.sz)) := HvalidSize0
                            have HA1 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_allocated_with b1 tg1 q1)) := HvalidAlloc1
                            have HS1 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_size (some b1) m1.sz)) := HvalidSize1
                            have HB0 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_base (some b0) base0)) := HvalidBase0
                            have HB1 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_base (some b1) base1)) := HvalidBase1
                            have Hv0 := allocated_valid_pointer p a s conc
                              mem_tgt SIM_ALLOC b0 tg0 q0 m0.sz ofs0
                              HA0 HS0 Hvalid0
                            have Hv1 := allocated_valid_pointer p a s conc
                              mem_tgt SIM_ALLOC b1 tg1 q1 m1.sz ofs1
                              HA1 HS1 Hvalid1
                            have Hsum0 : Ptrofs.unsigned base0 +
                                Ptrofs.unsigned ofs0 ≤ Ptrofs.max_unsigned := by
                              unfold valid at Hvalid0
                              omega
                            have Hsum1 : Ptrofs.unsigned base1 +
                                Ptrofs.unsigned ofs1 ≤ Ptrofs.max_unsigned := by
                              unfold valid at Hvalid1
                              omega
                            have Haddr0 := ptr_arith i0 base0 ofs0
                              HOFF0.1 Hsum0
                            have Haddr1 := ptr_arith i1 base1 ofs1
                              HOFF1.1 Hsum1
                            have Hconc0 := base_captured p a s conc mem_tgt
                              SIM_CONC b0 base0 HB0
                            have Hconc1 := base_captured p a s conc mem_tgt
                              SIM_CONC b1 base1 HB1
                            exact cmplu_long_long_disjoint mem_tgt c b0 b1
                              base0 base1 ofs0 ofs1 i0 i1 Hblock Hconc0
                              Hconc1 Haddr0.symm Haddr1.symm Hv0 Hv1 Hc
                          · iunfold _has_offset in OFF0_SEM OFF1_SEM
                            ieval (rewrite [Seal.sealing_eq]) in
                              OFF0_SEM OFF1_SEM
                            ieval (simp [Archi.ptr64, Hblk0]) in OFF0_SEM
                            ieval (simp [Hblk1]) in OFF1_SEM
                            icases OFF0_SEM with ⟨SZ0, OFF0_SEM⟩
                            icases OFF0_SEM as (base0) ⟨BASE0, %HOFF0⟩
                            icases OFF1_SEM with ⟨SZ1, %HOFF1⟩
                            have Hbp1 : bp1 = b1 := HOFF1.1
                            have Hop1 : op1 = ofs1 := HOFF1.2.1.symm
                            subst bp1
                            subst op1
                            ihave %HvalidAlloc0 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_allocated_with b0 tg0 q0) :
                                ClightMemRA) $$ [MEMOWN ALLOC0]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact ALLOC0
                            ihave %HvalidSize0 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_size (some b0) m0.sz) :
                                ClightMemRA) $$ [MEMOWN SZ0]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact SZ0
                            ihave %HvalidAlloc1 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_allocated_with b1 tg1 q1) :
                                ClightMemRA) $$ [MEMOWN ALLOC1]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact ALLOC1
                            ihave %HvalidSize1 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_size (some b1) m1.sz) :
                                ClightMemRA) $$ [MEMOWN SZ1]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact SZ1
                            ihave %HvalidBase0 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_base (some b0) base0) :
                                ClightMemRA) $$ [MEMOWN BASE0]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact BASE0
                            ipure_intro
                            have HA0 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_allocated_with b0 tg0 q0)) := HvalidAlloc0
                            have HS0 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_size (some b0) m0.sz)) := HvalidSize0
                            have HA1 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_allocated_with b1 tg1 q1)) := HvalidAlloc1
                            have HS1 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_size (some b1) m1.sz)) := HvalidSize1
                            have HB0 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_base (some b0) base0)) := HvalidBase0
                            have Hv0 := allocated_valid_pointer p a s conc
                              mem_tgt SIM_ALLOC b0 tg0 q0 m0.sz ofs0
                              HA0 HS0 Hvalid0
                            have Hv1 := allocated_valid_pointer p a s conc
                              mem_tgt SIM_ALLOC b1 tg1 q1 m1.sz ofs1
                              HA1 HS1 Hvalid1
                            have Hsum0 : Ptrofs.unsigned base0 +
                                Ptrofs.unsigned ofs0 ≤ Ptrofs.max_unsigned := by
                              unfold valid at Hvalid0
                              omega
                            have Haddr0 := ptr_arith i0 base0 ofs0
                              HOFF0.1 Hsum0
                            have Hconc0 := base_captured p a s conc mem_tgt
                              SIM_CONC b0 base0 HB0
                            have Hweak0 : weak_valid m0 ofs0 := by
                              unfold weak_valid
                              exact le_of_lt Hvalid0
                            have Hne0 := long_not_zero i0 base0 ofs0 m0
                              HOFF0.1 HOFF0.2.1 HOFF0.2.2 Hweak0
                            have HconcCases1 :
                                (∃ base1, PTree.get b1 mem_tgt.mem_concrete =
                                  some (Ptrofs.unsigned base1)) ∨
                                PTree.get b1 mem_tgt.mem_concrete = none := by
                              rcases sim_concrete_cases (SIM_CONC (some b1))
                                  with ⟨base1, _, Hconc1⟩ | ⟨_, Hconc1⟩
                              · exact Or.inl ⟨base1, Hconc1⟩
                              · exact Or.inr Hconc1
                            exact cmplu_long_ptr_disjoint mem_tgt c b0 b1
                              base0 ofs0 ofs1 i0 Hblock Hne0 Hconc0
                              HconcCases1 Haddr0.symm Hv0 Hv1 Hc
                        · rcases ptr64_val_cases vaddr1 Hptr1 with
                              ⟨i1, rfl⟩ | ⟨bp1, op1, rfl⟩
                          · iunfold _has_offset in OFF0_SEM OFF1_SEM
                            ieval (rewrite [Seal.sealing_eq]) in
                              OFF0_SEM OFF1_SEM
                            ieval (simp [Hblk0]) in OFF0_SEM
                            ieval (simp [Archi.ptr64, Hblk1]) in OFF1_SEM
                            icases OFF0_SEM with ⟨SZ0, %HOFF0⟩
                            icases OFF1_SEM with ⟨SZ1, OFF1_SEM⟩
                            icases OFF1_SEM as (base1) ⟨BASE1, %HOFF1⟩
                            have Hbp0 : bp0 = b0 := HOFF0.1
                            have Hop0 : op0 = ofs0 := HOFF0.2.1.symm
                            subst bp0
                            subst op0
                            ihave %HvalidAlloc0 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_allocated_with b0 tg0 q0) :
                                ClightMemRA) $$ [MEMOWN ALLOC0]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact ALLOC0
                            ihave %HvalidSize0 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_size (some b0) m0.sz) :
                                ClightMemRA) $$ [MEMOWN SZ0]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact SZ0
                            ihave %HvalidAlloc1 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_allocated_with b1 tg1 q1) :
                                ClightMemRA) $$ [MEMOWN ALLOC1]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact ALLOC1
                            ihave %HvalidSize1 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_size (some b1) m1.sz) :
                                ClightMemRA) $$ [MEMOWN SZ1]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact SZ1
                            ihave %HvalidBase1 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_base (some b1) base1) :
                                ClightMemRA) $$ [MEMOWN BASE1]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact BASE1
                            ipure_intro
                            have HA0 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_allocated_with b0 tg0 q0)) := HvalidAlloc0
                            have HS0 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_size (some b0) m0.sz)) := HvalidSize0
                            have HA1 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_allocated_with b1 tg1 q1)) := HvalidAlloc1
                            have HS1 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_size (some b1) m1.sz)) := HvalidSize1
                            have HB1 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_base (some b1) base1)) := HvalidBase1
                            have Hv0 := allocated_valid_pointer p a s conc
                              mem_tgt SIM_ALLOC b0 tg0 q0 m0.sz ofs0
                              HA0 HS0 Hvalid0
                            have Hv1 := allocated_valid_pointer p a s conc
                              mem_tgt SIM_ALLOC b1 tg1 q1 m1.sz ofs1
                              HA1 HS1 Hvalid1
                            have Hsum1 : Ptrofs.unsigned base1 +
                                Ptrofs.unsigned ofs1 ≤ Ptrofs.max_unsigned := by
                              unfold valid at Hvalid1
                              omega
                            have Haddr1 := ptr_arith i1 base1 ofs1
                              HOFF1.1 Hsum1
                            have Hconc1 := base_captured p a s conc mem_tgt
                              SIM_CONC b1 base1 HB1
                            have Hweak1 : weak_valid m1 ofs1 := by
                              unfold weak_valid
                              exact le_of_lt Hvalid1
                            have Hne1 := long_not_zero i1 base1 ofs1 m1
                              HOFF1.1 HOFF1.2.1 HOFF1.2.2 Hweak1
                            have HconcCases0 :
                                (∃ base0, PTree.get b0 mem_tgt.mem_concrete =
                                  some (Ptrofs.unsigned base0)) ∨
                                PTree.get b0 mem_tgt.mem_concrete = none := by
                              rcases sim_concrete_cases (SIM_CONC (some b0))
                                  with ⟨base0, _, Hconc0⟩ | ⟨_, Hconc0⟩
                              · exact Or.inl ⟨base0, Hconc0⟩
                              · exact Or.inr Hconc0
                            exact cmplu_ptr_long_disjoint mem_tgt c b0 b1
                              ofs0 base1 ofs1 i1 Hblock Hne1 HconcCases0
                              Hconc1 Haddr1.symm Hv0 Hv1 Hc
                          · iunfold _has_offset in OFF0_SEM OFF1_SEM
                            ieval (rewrite [Seal.sealing_eq]) in
                              OFF0_SEM OFF1_SEM
                            ieval (simp [Hblk0]) in OFF0_SEM
                            ieval (simp [Hblk1]) in OFF1_SEM
                            icases OFF0_SEM with ⟨SZ0, %HOFF0⟩
                            icases OFF1_SEM with ⟨SZ1, %HOFF1⟩
                            have Hbp0 : bp0 = b0 := HOFF0.1
                            have Hop0 : op0 = ofs0 := HOFF0.2.1.symm
                            have Hbp1 : bp1 = b1 := HOFF1.1
                            have Hop1 : op1 = ofs1 := HOFF1.2.1.symm
                            subst bp0
                            subst op0
                            subst bp1
                            subst op1
                            ihave %HvalidAlloc0 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_allocated_with b0 tg0 q0) :
                                ClightMemRA) $$ [MEMOWN ALLOC0]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact ALLOC0
                            ihave %HvalidSize0 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_size (some b0) m0.sz) :
                                ClightMemRA) $$ [MEMOWN SZ0]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact SZ0
                            ihave %HvalidAlloc1 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_allocated_with b1 tg1 q1) :
                                ClightMemRA) $$ [MEMOWN ALLOC1]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact ALLOC1
                            ihave %HvalidSize1 := own_valid_2
                              (clightmemGS.clightmem_name «Σ»)
                              (ULift.up ((((● p, ● a), s), conc) : memUR) :
                                ClightMemRA)
                              (ULift.up (_has_size (some b1) m1.sz) :
                                ClightMemRA) $$ [MEMOWN SZ1]
                            · isplitl [MEMOWN]
                              · iexact MEMOWN
                              · iexact SZ1
                            ipure_intro
                            have HA0 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_allocated_with b0 tg0 q0)) := HvalidAlloc0
                            have HS0 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_size (some b0) m0.sz)) := HvalidSize0
                            have HA1 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_allocated_with b1 tg1 q1)) := HvalidAlloc1
                            have HS1 : Valid
                                (op (α := memUR)
                                  (((● p, ● a), s), conc)
                                  (_has_size (some b1) m1.sz)) := HvalidSize1
                            have Hv0 := allocated_valid_pointer p a s conc
                              mem_tgt SIM_ALLOC b0 tg0 q0 m0.sz ofs0
                              HA0 HS0 Hvalid0
                            have Hv1 := allocated_valid_pointer p a s conc
                              mem_tgt SIM_ALLOC b1 tg1 q1 m1.sz ofs1
                              HA1 HS1 Hvalid1
                            exact cmplu_ptr_ptr_disjoint mem_tgt c b0 b1
                              ofs0 ofs1 Hblock Hv0 Hv1 Hc
                    rw [Hsem]
                    cNormS
                    cNormT
                    ihave LIVE0_POST : iprop(is_alive m0 tg0 q0
                        (Val.subl vaddr0 (Vptrofs ofs0)))
                        $$ [ALLOC0 OFF0_POST]
                    · iapply (live_offset_exchage_rev vaddr0 m0 tg0 q0 ofs0)
                      iunfold has_offset
                      ieval (simp [Hblk0])
                      isplitl [ALLOC0]
                      · iexact ALLOC0
                      · iexact OFF0_POST
                    ihave LIVE1_POST : iprop(is_alive m1 tg1 q1
                        (Val.subl vaddr1 (Vptrofs ofs1)))
                        $$ [ALLOC1 OFF1_POST]
                    · iapply (live_offset_exchage_rev vaddr1 m1 tg1 q1 ofs1)
                      iunfold has_offset
                      ieval (simp [Hblk1])
                      isplitl [ALLOC1]
                      · iexact ALLOC1
                      · iexact OFF1_POST
                    cNormS
                    iapply wsim_choose_src
                    iexists (Any.upcast (T := Bool)
                      (match c with | Ceq => false | _ => true))
                    cNormS
                    iapply wsim_guarantee_src
                    isplitl [LIVE0_POST LIVE1_POST]
                    · simp only [MemA.cmp_ptr_spec, add_fspec,
                        MemA.cmp_ptr_spec4, fspec_simple, fspec_mk]
                      isplitl []
                      · ipure_intro
                        cases c <;> rfl
                      · isplitl []
                        · ipure_intro
                          cases c <;> rfl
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
                        cases c <;> rfl
                      · iapply CLOSE
                        iunfold ClightPlusMemUNproof_load.LoadState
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
          · exact PEmpty.elim u

end ClightPlusMemUNproof_cmpptr
end
end ClightPlus
