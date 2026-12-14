/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
public import ClightPlus.Mem.IA.ClightPlusMemIAproofCapture
public import ClightPlus.Mem.ClightPlusMemRAUpdate
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # U/N capture memory proof

Lean port of `mem/UN/ClightPlusMemUNproof_capture.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Discrete Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.iris.style.nameCheck false
set_option maxHeartbeats 8000000

noncomputable section

namespace ClightPlusMemUNproof_capture

open ClightPlusMemIAproof_capture

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

variable (SpMem : specmap.{0} «Σ»)

theorem simF_capture_in (Ms Mt : CRIS.Mod.t.{0} «Σ»)
    (LOOKS : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Ms)) (fid MemName.capture) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem))) (fid MemName.capture))
    (LOOKT : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Mt)) (fid MemName.capture) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemI.t (Γ := Γ) (β := β) (τ := τ) genv))) (fid MemName.capture))
    (Q : stateGS «Σ» → iProp «Σ»)
    (ACCESS : ⊢@{iProp «Σ»} iprop(□ ∀ STATE,
      Q STATE -∗ MemUNProof.Ist genv STATE ∗
      (MemUNProof.Ist genv STATE -∗ Q STATE))) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
        Ms Mt Q (fid MemName.capture) := by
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
  letI hNormMaskSGetMem :
      HNormBool ((MemI.mask («Σ» := «Σ»)) _ (subevent Any.t.{0} (pgE.SGet MemI.v_mem)) ||
        SB.msk_default («Σ» := «Σ») _ (subevent Any.t.{0} (pgE.SGet MemI.v_mem))) true :=
    { HNormBool_equal := by
        simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real, msk_scp,
          SB.msk_default]
        exact bool_decide_eq_true_2 True True.intro }
  letI hNormMaskSPutMem :
      (v : Any.t.{0}) →
        HNormBool ((MemI.mask («Σ» := «Σ»)) _ (subevent EventUnit.{0} (pgE.SPut MemI.v_mem v)) ||
          SB.msk_default («Σ» := «Σ») _ (subevent EventUnit.{0} (pgE.SPut MemI.v_mem v))) true := fun v
            =>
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
  rcases u with u | u
  · iunfold MemA.capture_spec, add_fspec, MemA.capture_spec0,
      fspec_simple, fspec_mk in ASM
    icases ASM with ⟨%Hst_src, %Hvarg⟩
    rcases u with ⟨⟩
    rw [← Hst_src, Hvarg]
    simp only [Any.upcast_downcast]
    clear Hst_src Hvarg
    iunfold MemUNProof.Ist in IST
    icases IST as (mem_tgt mem_src) ⟨MEMS, MEM, %Hsim_mem, MEMOWN, INIT⟩
    unfold MemN.capture MemI.capture_mode FailureMode.cget
    simp only [FailureMode.unwrap_N]
    cNormS
    cNormT
    iapply wsim_tau_tgt
    cNormS
    cNormT
    unfold MemI.capture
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
        simp only [Vnullptr, Archi.ptr64, if_true]
        cNormS
        cNormT
        cNormS
        iapply wsim_choose_src
        iexists (((Vnullptr : val)↑) : Any.t.{0})
        cNormS
        iapply wsim_guarantee_src
        isplitl []
        · simp only [MemA.capture_spec, add_fspec,
            MemA.capture_spec0, fspec_simple, fspec_mk]
          ipure_intro
          constructor <;> simp [Vnullptr, Archi.ptr64]
        · cNormS
          cNormS
          cNormT
          iapply wsim_ret
          iunfold ist_with_eq
          isplitl []
          · ipure_intro
            simp [Vnullptr, Archi.ptr64]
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
                  · ieval (rewrite [show Vlong Int64.zero = Vnullptr by
                        simp [Vnullptr, Archi.ptr64]]) in INIT
                    iexact INIT
  · rcases u with u | u
    · iunfold MemA.capture_spec, add_fspec, MemA.capture_spec1,
        fspec_simple, fspec_mk in ASM
      icases ASM with ⟨%Hst_src, ASM⟩
      rcases u with ⟨vaddr, m, q, ofs, tg⟩
      icases ASM with ⟨%Hvarg, LIVE⟩
      rw [← Hst_src, Hvarg]
      simp only [Any.upcast_downcast]
      clear Hst_src Hvarg
      iunfold MemUNProof.Ist in IST
      icases IST as (mem_tgt mem_src) ⟨MEMS, MEM, %Hsim_mem, MEMOWN, INIT⟩
      unfold MemN.capture MemI.capture_mode FailureMode.cget
      simp only [FailureMode.unwrap_N]
      cNormS
      cNormT
      iapply wsim_tau_tgt
      cNormS
      cNormT
      unfold MemI.capture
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
          cases vaddr with
          | Vundef => simp [is_ptr_val] at Hptr
          | Vint i => simp [is_ptr_val, Archi.ptr64] at Hptr
          | Vlong i =>
            simp only [Archi.ptr64, if_true]
            cNormS
            cNormT
            ihave LIVE_EQ := equiv_refl_live m
              (Val.subl (Vlong i) (Vptrofs ofs)) tg q $$ LIVE
            icases LIVE_EQ with ⟨LIVE, #EQUIV⟩
            ihave #EQUIV := equiv_slide
              (Val.subl (Vlong i) (Vptrofs ofs))
              (Val.subl (Vlong i) (Vptrofs ofs)) m ofs $$ EQUIV
            have Hrestore :
                Val.addl (Val.subl (Vlong i) (Vptrofs ofs))
                    (Vptrofs ofs) = Vlong i := by
              simp only [Val.subl, Vptrofs, Archi.ptr64, if_true,
                Val.addl, val.Vlong.injEq]
              rw [Int64.sub_add_opp, Int64.add_assoc,
                Int64.add_commut (Int64.neg (Ptrofs.to_int64 ofs)),
                Int64.add_neg_zero, Int64.add_zero]
            ieval (rewrite [Hrestore]) in EQUIV
            have Hret : Vptrofs (Ptrofs.of_int64 i) = Vlong i := by
              simp only [Vptrofs, Archi.ptr64, if_true, val.Vlong.injEq]
              exact Ptrofs.to_int64_of_int64 i (by simp [Archi.ptr64])
            cNormS
            iapply wsim_choose_src
            iexists (((Vptrofs (Ptrofs.of_int64 i) : val)↑) : Any.t.{0})
            cNormS
            iapply wsim_guarantee_src
            isplitl [LIVE EQUIV]
            · simp only [MemA.capture_spec, add_fspec,
                MemA.capture_spec1, fspec_simple, fspec_mk]
              isplitl []
              · ipure_intro
                simp only [Hret]
              · iexists Ptrofs.of_int64 i
                isplitl []
                · ipure_intro
                  simp only [Hret]
                · isplitl [LIVE]
                  · iexact LIVE
                  · ieval (rewrite [Hret])
                    iexact EQUIV
            · cNormS
              cNormS
              cNormT
              iapply wsim_ret
              iunfold ist_with_eq
              isplitl []
              · ipure_intro
                exact congrArg Any.upcast Hret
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
          | Vfloat f => simp [is_ptr_val] at Hptr
          | Vsingle f => simp [is_ptr_val] at Hptr
          | Vptr b i =>
            cNormS
            cNormT
            ihave HAS := live_offset_exchage (Vptr b i) m tg q ofs $$ LIVE
            iunfold has_offset in HAS
            cases Hblk : m.blk with
            | none =>
                ieval (simp [Hblk]) in HAS
                icases HAS with %HF
                contradiction
            | some b' =>
                ieval (simp [Hblk]) in HAS
                icases HAS with ⟨ALLOC, #OFF⟩
                ihave %HOFF := has_offset_vptr_info b i m ofs $$ OFF
                rcases HOFF with ⟨Hptrblk, Hofs, Hszmax⟩
                have Hb : b = b' := Option.some.inj (Hptrblk.trans Hblk)
                subst b'
                have Hi : i = ofs := Hofs.symm
                subst i
                ihave OFFS := _has_offset_dup (Vptr b ofs) m ofs $$ OFF
                icases OFFS with ⟨OFF_SEM, #OFF_POST⟩
                iunfold _has_offset in OFF_SEM
                ieval (rewrite [Seal.sealing_eq]) in OFF_SEM
                icases OFF_SEM with ⟨SZ, %_INFO⟩
                ieval (rewrite [Hblk]) in SZ
                cases Hsim_mem with
                | sim_mem_intro _ p a s c SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
                  ihave %HvalidAlloc := own_valid_2
                    (clightmemGS.clightmem_name «Σ»)
                    (ULift.up ((((● p, ● a), s), c) : memUR) :
                      ClightMemRA)
                    (ULift.up (_allocated_with b tg q) : ClightMemRA)
                      $$ [MEMOWN ALLOC]
                  · isplitl [MEMOWN]
                    · iexact MEMOWN
                    · iexact ALLOC
                  have HvalidAlloc' : Valid
                      (op (α := memUR) (((● p, ● a), s), c)
                        (_allocated_with b tg q)) := HvalidAlloc
                  have Halloc : a b ≠ Iris.Discrete.CMRA.unit :=
                    allocated_auth_nonunit (● p) a s c b tg q HvalidAlloc'
                  ihave %HvalidSize := own_valid_2
                    (clightmemGS.clightmem_name «Σ»)
                    (ULift.up ((((● p, ● a), s), c) : memUR) :
                      ClightMemRA)
                    (ULift.up (_has_size (some b) m.sz) : ClightMemRA)
                      $$ [MEMOWN SZ]
                  · isplitl [MEMOWN]
                    · iexact MEMOWN
                    · iexact SZ
                  have HvalidSize' : Valid
                      (op (α := memUR) (((● p, ● a), s), c)
                        (_has_size (some b) m.sz)) := HvalidSize
                  have Hszsrc : s (some b) = some (Shot m.sz) :=
                    size_auth_shot p a s c b m.sz
                      (SIM_ALLOC (some b)).2.2 HvalidSize'
                  have Hszpos : 0 < m.sz := m.SZPOS (by simp [Hblk])
                  have Hvalidblk : Mem.valid_block mem_tgt b := by
                    by_contra Hnot
                    have Hple : Ple mem_tgt.nextblock b := by
                      unfold Mem.valid_block Plt at Hnot
                      unfold Ple
                      omega
                    have Hpending := (SIM_ALLOC (some b)).2.1 Hple
                    rw [Hszsrc] at Hpending
                    simp [Pending, Shot] at Hpending
                  cStepT
                  iintro %GRT
                  cForceT
                  isplitl []
                  · ipure_intro
                    by_contra Hnone
                    apply GRT
                    constructor
                    · exact Hvalidblk
                    · intro addr mem_tgt' Hcap
                      apply Hnone
                      exact ⟨addr, mem_tgt', Hcap⟩
                  · cNormT
                    cStepT
                    iintro %chosen
                    rcases chosen with ⟨⟨⟨z, mem_tgt'⟩, HCAP⟩⟩
                    cNormS
                    cForceS
                    isplitl []
                    · ipure_intro
                      exact GRT
                    · rw [FailureMode.guard_N]
                      cNormS
                      cForceS
                      isplitl []
                      · ipure_intro
                        exact ⟨z, mem_tgt', HCAP⟩
                      · cNormS
                        cForceS (ULift.up (Subtype.mk (z, mem_tgt') HCAP))
                        cNormS
                        have Hzrange :
                            0 < z ∧ z ≤ Ptrofs.max_unsigned - m.sz :=
                          capture_addr_range p a s c mem_tgt mem_tgt' b z m.sz
                            Halloc Hszsrc Hszpos Hszmax
                            (sim_mem.sim_mem_intro mem_tgt p a s c SIM_CNT
                              SIM_CONC SIM_ALLOC SIM_CA)
                            HCAP
                        let c' : _blockaddressRA :=
                          update c (some b) (some (Shot (Ptrofs.repr z)))
                        let mem_src' : memUR := (((● p, ● a), s), c')
                        have Hupdate := capture_progress p a s c mem_tgt mem_tgt'
                          b z tg q m.sz Halloc ⟨Hszsrc, Hszpos⟩
                          (sim_mem.sim_mem_intro mem_tgt p a s c SIM_CNT
                            SIM_CONC SIM_ALLOC SIM_CA)
                          HCAP
                        ihave MEMALL : own (clightmemGS.clightmem_name «Σ»)
                            ((ULift.up ((((● p, ● a), s), c) : memUR) :
                                ClightMemRA) •
                              ULift.up (_allocated_with b tg q)) $$ [MEMOWN ALLOC]
                        · ieval (rewrite [own_op])
                          isplitl [MEMOWN]
                          · iexact MEMOWN
                          · iexact ALLOC
                        have HupdateLift :
                            ((ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA) •
                              ULift.up (_allocated_with b tg q)) ~~>₀
                            ((ULift.up mem_src' : ClightMemRA) •
                              (ULift.up (_allocated_with b tg q) •
                                ULift.up (_has_base (some b) (Ptrofs.repr z)))) := by
                          have Hpre :
                              Iris.Discrete.CMRA.op (α := memUR) (((● p, ● a), s), c)
                                  (_allocated_with b tg q) =
                                ((((Iris.Discrete.Auth.authFull p,
                                  (Iris.Discrete.Auth.authFull a : _allocatedRA) •
                                    Iris.Discrete.Auth.frag (__allocated_with b tg q)),
                                  s), c) : memUR) := by
                            unfold _allocated_with
                            rw [← memUR_op]
                            simp only [Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]
                            rfl
                          rw [← Hpre] at Hupdate
                          exact ulift_update Hupdate
                        imod (own_update (clightmemGS.clightmem_name «Σ»)
                          HupdateLift) $$ MEMALL with MEMALL
                        ieval (rewrite [own_op, own_op]) in MEMALL
                        icases MEMALL with ⟨MEMOWN, ALLOC, #BASE⟩
                        have Hsim_mem' : sim_mem mem_src' mem_tgt' := by
                          unfold mem_src' c'
                          exact capture_match p a s c mem_tgt mem_tgt' b z
                            m.sz Halloc ⟨Hszsrc, Hszpos⟩
                            (sim_mem.sim_mem_intro mem_tgt p a s c SIM_CNT
                              SIM_CONC SIM_ALLOC SIM_CA)
                            HCAP
                        ihave #INT_ZERO : iprop(
                            _has_offset (Vptrofs (Ptrofs.repr z)) m
                              Ptrofs.zero) $$ [BASE SZ]
                        · iunfold _has_offset
                          ieval (rewrite [Seal.sealing_eq])
                          isplitl [SZ]
                          · ieval (rewrite [Hblk])
                            iexact SZ
                          · ieval (simp [Vptrofs, Archi.ptr64])
                            iexists Ptrofs.repr z
                            isplitl [BASE]
                            · ieval (rewrite [Hblk])
                              iexact BASE
                            · ipure_intro
                              have Hzbounds :
                                  0 ≤ z ∧ z ≤ Ptrofs.max_unsigned := by
                                constructor <;> omega
                              have Hzrepr := Ptrofs.unsigned_repr z Hzbounds
                              constructor
                              · rw [Ptrofs.of_int64_to_int64 (Ptrofs.repr z)
                                    (by simp [Archi.ptr64]),
                                  Ptrofs.sub_idem]
                              · constructor
                                · intro Hz0
                                  rw [Hzrepr] at Hz0
                                  omega
                                · rw [Hzrepr]
                                  omega
                        ihave #INT_OFF := _has_offset_slide
                          (Vptrofs (Ptrofs.repr z)) m Ptrofs.zero ofs
                            $$ INT_ZERO
                        have Hptr64 : Archi.ptr64 = true := by
                          simp [Archi.ptr64]
                        have HvalAdd :
                            Val.addl (Vptrofs (Ptrofs.repr z))
                                (Vptrofs ofs) =
                              Vptrofs (Ptrofs.add (Ptrofs.repr z) ofs) := by
                          simp only [Vptrofs, Hptr64, if_true, Val.addl,
                            val.Vlong.injEq]
                          calc
                            Int64.add (Ptrofs.to_int64 (Ptrofs.repr z))
                                (Ptrofs.to_int64 ofs) =
                                Ptrofs.to_int64
                                  (Ptrofs.of_int64
                                    (Int64.add
                                      (Ptrofs.to_int64 (Ptrofs.repr z))
                                      (Ptrofs.to_int64 ofs))) :=
                              (Ptrofs.to_int64_of_int64 _ Hptr64).symm
                            _ = Ptrofs.to_int64
                                  (Ptrofs.add (Ptrofs.repr z) ofs) := by
                              congr 1
                              rw [← ptrofs_int64_add _ ofs Hptr64,
                                Ptrofs.of_int64_to_int64 _ Hptr64]
                        ieval (rewrite [Ptrofs.add_zero_l, HvalAdd]) in INT_OFF
                        ihave #EQUIV_POST : iprop(
                            equiv_prov (Vptr b ofs)
                              (Vptrofs
                                (Ptrofs.add (Ptrofs.repr z) ofs)) m)
                              $$ [OFF_POST INT_OFF]
                        · iunfold equiv_prov
                          ieval (rewrite [Seal.sealing_eq])
                          iexists ofs
                          isplitl [OFF_POST]
                          · iexact OFF_POST
                          · iexact INT_OFF
                        ihave LIVE_POST : iprop(is_alive m tg q
                            (Val.subl (Vptr b ofs) (Vptrofs ofs)))
                              $$ [ALLOC OFF_POST]
                        · iapply (live_offset_exchage_rev
                            (Vptr b ofs) m tg q ofs)
                          iunfold has_offset
                          ieval (simp [Hblk])
                          isplitl [ALLOC]
                          · iexact ALLOC
                          · iexact OFF_POST
                        have Haddr :
                            Ptrofs.add (Ptrofs.repr z) ofs =
                              Ptrofs.repr (z + Ptrofs.unsigned ofs) := by
                          rw [Ptrofs.add_unsigned]
                          congr 1
                          rw [Ptrofs.unsigned_repr]
                          constructor <;> omega
                        cNormS
                        cNormT
                        cNormS
                        cNormS
                        iapply wsim_sput_src
                        isplitl [MEMS]
                        · iexact MEMS
                        · iintro MEMS
                          cNormS
                          iapply wsim_sput_tgt
                          isplitl [MEM]
                          · iexact MEM
                          · iintro MEM
                            cNormS
                            cNormT
                            cNormS
                            iapply wsim_choose_src
                            iexists (((Vptrofs
                              (Ptrofs.add (Ptrofs.repr z) ofs) : val)↑) :
                                Any.t.{0})
                            cNormS
                            iapply wsim_guarantee_src
                            isplitl [LIVE_POST EQUIV_POST]
                            · simp only [MemA.capture_spec, add_fspec,
                                MemA.capture_spec1, fspec_simple, fspec_mk]
                              isplitl []
                              · ipure_intro
                                simp only [Haddr]
                              · iexists Ptrofs.add (Ptrofs.repr z) ofs
                                isplitl []
                                · ipure_intro
                                  simp only [Haddr]
                                · isplitl [LIVE_POST]
                                  · iexact LIVE_POST
                                  · iexact EQUIV_POST
                            · cNormS
                              cNormS
                              cNormT
                              iapply wsim_ret
                              iunfold ist_with_eq
                              isplitl []
                              · ipure_intro
                                exact congrArg
                                  (fun v : val => ((v↑) : Any.t.{0}))
                                  (congrArg Vptrofs Haddr)
                              · iapply CLOSE
                                iunfold MemUNProof.Ist
                                iexists mem_tgt'
                                iexists mem_src'
                                isplitl [MEMS]
                                · iexact MEMS
                                · isplitl [MEM]
                                  · iexact MEM
                                  · isplitl []
                                    · ipure_intro
                                      exact Hsim_mem'
                                    · isplitl [MEMOWN]
                                      · iexact MEMOWN
                                      · iexact INIT
    · exact PEmpty.elim u
end ClightPlusMemUNproof_capture

end
end ClightPlus
