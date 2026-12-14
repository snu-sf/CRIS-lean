/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
public import ClightPlus.Mem.IA.ClightPlusMemIAproofGetvalidptr
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # U/N valid-pointer conversion proof

Lean port of `mem/UN/ClightPlusMemUNproof_getvalidptr.v`.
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

namespace ClightPlusMemUNproof_getvalidptr

open ClightPlusMemIAproof_getvalidptr

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

variable (SpMem : specmap.{0} «Σ»)

theorem simF_get_valid_ptr_in (Ms Mt : CRIS.Mod.t.{0} «Σ»)
    (LOOKS : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Ms)) (fid MemName.get_valid_ptr) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem))) (fid MemName.get_valid_ptr))
    (LOOKT : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Mt)) (fid MemName.get_valid_ptr) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemI.t (Γ := Γ) (β := β) (τ := τ) genv))) (fid MemName.get_valid_ptr))
    (Q : stateGS «Σ» → iProp «Σ»)
    (ACCESS : ⊢@{iProp «Σ»} iprop(□ ∀ STATE,
      Q STATE -∗ MemUNProof.Ist genv STATE ∗
      (MemUNProof.Ist genv STATE -∗ Q STATE))) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
        Ms Mt Q (fid MemName.get_valid_ptr) := by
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
  iunfold MemA.get_valid_ptr_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨%Hst_src, ASM⟩
  rcases u with ⟨vaddr, m, q, tg, ofs⟩
  icases ASM with ⟨%HPRE, LIVE⟩
  rcases HPRE with ⟨Hvarg, Hvalid⟩
  rw [← Hst_src, Hvarg]
  simp only [Any.upcast_downcast]
  clear Hst_src Hvarg
  iunfold MemUNProof.Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEMS, MEM, %Hsim_mem, MEMOWN, INIT⟩
  unfold MemN.get_valid_ptr MemI.get_valid_ptr_mode FailureMode.cget
  simp only [FailureMode.unwrap_N]
  cNormS
  cNormT
  iapply wsim_tau_tgt
  cNormS
  cNormT
  unfold MemI.get_valid_ptr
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
        ihave %Hfacts : iprop(⌜Mem.to_ptr vaddr mem_tgt =
            some (Vptr b ofs) ∧
            Mem.perm mem_tgt b (Ptrofs.unsigned ofs) Cur Nonempty⌝)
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
              ihave %HvalidAlloc := own_valid_2
                (clightmemGS.clightmem_name «Σ»)
                (ULift.up ((((● p, ● a), s), conc) : memUR) : ClightMemRA)
                (ULift.up (_allocated_with b tg q) : ClightMemRA)
                  $$ [MEMOWN ALLOC]
              · isplitl [MEMOWN]
                · iexact MEMOWN
                · iexact ALLOC
              ihave %HvalidSize := own_valid_2
                (clightmemGS.clightmem_name «Σ»)
                (ULift.up ((((● p, ● a), s), conc) : memUR) : ClightMemRA)
                (ULift.up (_has_size (some b) m.sz) : ClightMemRA)
                  $$ [MEMOWN SZ]
              · isplitl [MEMOWN]
                · iexact MEMOWN
                · iexact SZ
              ihave %HvalidBase := own_valid_2
                (clightmemGS.clightmem_name «Σ»)
                (ULift.up ((((● p, ● a), s), conc) : memUR) : ClightMemRA)
                (ULift.up (_has_base (some b) base) : ClightMemRA)
                  $$ [MEMOWN BASE]
              · isplitl [MEMOWN]
                · iexact MEMOWN
                · iexact BASE
              ipure_intro
              have HA : Valid
                  (op (α := memUR) (((● p, ● a), s), conc)
                    (_allocated_with b tg q)) := HvalidAlloc
              have HS : Valid
                  (op (α := memUR) (((● p, ● a), s), conc)
                    (_has_size (some b) m.sz)) := HvalidSize
              have HB : Valid
                  (op (α := memUR) (((● p, ● a), s), conc)
                    (_has_base (some b) base)) := HvalidBase
              have Hv := allocated_valid_pointer p a s conc mem_tgt
                SIM_ALLOC b tg q m.sz ofs HA HS Hvalid
              have Hsum : Ptrofs.unsigned base + Ptrofs.unsigned ofs ≤
                  Ptrofs.max_unsigned := by
                unfold valid at Hvalid
                omega
              have Haddr := ptr_arith i base ofs HOFF.1 Hsum
              have Hconc := base_captured p a s conc mem_tgt SIM_CONC
                b base HB
              have Hweak : weak_valid m ofs := by
                unfold weak_valid
                exact le_of_lt Hvalid
              have Hne := long_not_zero i base ofs m HOFF.1 HOFF.2.1
                HOFF.2.2 Hweak
              have Hto := to_ptr_long_valid mem_tgt b base ofs i Hne
                Hconc Haddr.symm Hv
              exact ⟨Hto, (Mem.valid_pointer_nonempty_perm mem_tgt b
                (Ptrofs.unsigned ofs)).mp Hv⟩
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
                (ULift.up ((((● p, ● a), s), conc) : memUR) : ClightMemRA)
                (ULift.up (_allocated_with b tg q) : ClightMemRA)
                  $$ [MEMOWN ALLOC]
              · isplitl [MEMOWN]
                · iexact MEMOWN
                · iexact ALLOC
              ihave %HvalidSize := own_valid_2
                (clightmemGS.clightmem_name «Σ»)
                (ULift.up ((((● p, ● a), s), conc) : memUR) : ClightMemRA)
                (ULift.up (_has_size (some b) m.sz) : ClightMemRA)
                  $$ [MEMOWN SZ]
              · isplitl [MEMOWN]
                · iexact MEMOWN
                · iexact SZ
              ipure_intro
              have HA : Valid
                  (op (α := memUR) (((● p, ● a), s), conc)
                    (_allocated_with b tg q)) := HvalidAlloc
              have HS : Valid
                  (op (α := memUR) (((● p, ● a), s), conc)
                    (_has_size (some b) m.sz)) := HvalidSize
              have Hv := allocated_valid_pointer p a s conc mem_tgt
                SIM_ALLOC b tg q m.sz ofs HA HS Hvalid
              exact ⟨rfl, (Mem.valid_pointer_nonempty_perm mem_tgt b
                (Ptrofs.unsigned ofs)).mp Hv⟩
        rcases Hfacts with ⟨Hto, Hperm⟩
        simp only [Hto]
        cNormS
        cNormT
        cForceT
        isplitl []
        · ipure_intro
          exact Hperm
        · cNormT
          rw [FailureMode.guard_N]
          cNormS
          cForceS
          isplitl []
          · ipure_intro
            exact Hperm
          · cNormS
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
            iexists (((b, ofs)↑) : Any.t.{0})
            cNormS
            iapply wsim_guarantee_src
            isplitl [LIVE_POST]
            · simp only [MemA.get_valid_ptr_spec, fspec_simple, fspec_mk]
              isplitl []
              · ipure_intro
                trivial
              · isplitl []
                · ipure_intro
                  exact ⟨b, rfl, Hblk.symm⟩
                · iexact LIVE_POST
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

end ClightPlusMemUNproof_getvalidptr

end
end ClightPlus
