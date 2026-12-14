/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
public import ClightPlus.Mem.IA.ClightPlusMemIAproofMemcpy
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import ClightPlus.Mem.ClightPlusMemRAUpdate
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # U/N memory-copy proof

Lean port of `mem/UN/ClightPlusMemUNproof_memcpy.v`.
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
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ClightPlusMemUNproof_memcpy

open ClightPlusMemIAproof_memcpy

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

variable (SpMem : specmap.{0} «Σ»)

theorem simF_memcpy_for (Ms : CRIS.Mod.t.{0} «Σ»)
    (LOOK : PartialMap.get? (Mod.fnsems Ms) (fid MemName.memcpy) =
      PartialMap.get? (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)) (fid MemName.memcpy)) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      Ms
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (MemUNProof.Ist (genv := genv))
      (fid MemName.memcpy) := by
  cStartMemUNFunSimUsing LOOK
  irename: (MemUNProof.Ist genv _) => IST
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
  · iunfold MemA.memcpy_spec, add_fspec, MemA.memcpy_spec0,
      fspec_simple, fspec_mk in ASM
    icases ASM with ⟨%Hst_src, ASM⟩
    rcases u with
      ⟨vaddr, vaddr', tg, tg', qp, q, q', ofs_src, ofs_dst,
        m_src, m_dst, mvs_src⟩
    icases ASM as (al sz mvs_dst)
      ⟨%HPRE, LIVE_SRC, LIVE_DST, POINTS_SRC, POINTS_DST⟩
    rcases HPRE with
      ⟨Hvarg, Hlen, HlenDst, Hal, HalSrc, HalDst, Hsz, HalSz⟩
    rw [← Hst_src, Hvarg]
    simp only [Any.upcast_downcast]
    clear Hst_src Hvarg
    iunfold MemUNProof.Ist in IST
    icases IST as (mem_tgt mem_src) ⟨MEMS, MEM, %Hsim_mem, MEMOWN, INIT⟩
    unfold MemN.memcpy MemI.memcpy_mode FailureMode.cget
    simp only [FailureMode.unwrap_N]
    cNormS
    cNormT
    iapply wsim_tau_tgt
    cNormS
    cNormT
    unfold MemI.memcpy
    by_cases Hzero : sz = 0
    · simp only [Hzero, ↓reduceIte] at ⊢
      have HdstNil : mvs_dst = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [HlenDst, Hzero]
        rfl
      have HsrcNil : mvs_src = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [Hlen, HdstNil]
        rfl
      have Hmvs : mvs_src = mvs_dst := HsrcNil.trans HdstNil.symm
      subst mvs_src
      cNormS
      cNormT
      cNormS
      iapply wsim_choose_src
      iexists (((Vundef : val)↑) : Any.t.{0})
      cNormS
      iapply wsim_guarantee_src
      isplitl [LIVE_SRC LIVE_DST POINTS_SRC POINTS_DST]
      · simp only [MemA.memcpy_spec, add_fspec,
          MemA.memcpy_spec0, fspec_simple, fspec_mk]
        isplitl []
        · ipure_intro
          trivial
        · isplitl []
          · ipure_intro
            trivial
          · isplitl [LIVE_SRC]
            · iexact LIVE_SRC
            · isplitl [LIVE_DST]
              · iexact LIVE_DST
              · isplitl [POINTS_SRC]
                · iexact POINTS_SRC
                · ieval (rewrite [HdstNil]) in POINTS_DST
                  iexact POINTS_DST
      · cNormS
        iapply wsim_ret
        iunfold ist_with_eq
        isplitl []
        · ipure_intro
          rfl
        · iunfold MemUNProof.Ist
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
    · simp only [Hzero, ↓reduceIte] at ⊢
      have HlenSrc : mvs_src.length = sz.toNat := Hlen.trans HlenDst
      have HlenDstZ : _root_.Int.ofNat mvs_dst.length = sz := by
        rw [HlenDst]
        exact _root_.Int.toNat_of_nonneg Hsz
      have HlenSrcZ : _root_.Int.ofNat mvs_src.length = sz := by
        rw [Hlen]
        exact HlenDstZ
      have Hszpos : 0 < sz := by omega
      have HlenSrcPos : 0 < _root_.Int.ofNat mvs_src.length := by omega
      have HlenDstPos : 0 < _root_.Int.ofNat mvs_dst.length := by omega
      ihave HAS_SRC :=
        live_offset_exchage vaddr' m_src tg' q' ofs_src $$ LIVE_SRC
      ihave HAS_DST :=
        live_offset_exchage vaddr m_dst tg q ofs_dst $$ LIVE_DST
      ihave %HsrcIsPtr :=
        points_to_is_ptr vaddr' m_src qp mvs_src $$ POINTS_SRC
      ihave %HsrcNotnull :=
        point_notnull vaddr' m_src qp mvs_src $$ POINTS_SRC
      ihave %HdstIsPtr :=
        points_to_is_ptr vaddr m_dst 1 mvs_dst $$ POINTS_DST
      ihave %HdstNotnull :=
        point_notnull vaddr m_dst 1 mvs_dst $$ POINTS_DST
      cases HblkSrc : m_src.blk with
      | none =>
          iunfold points_to in POINTS_SRC
          ieval (rewrite [Seal.sealing_eq]) in POINTS_SRC
          ieval (simp [HblkSrc]) in POINTS_SRC
          icases POINTS_SRC with %Hfalse
          contradiction
      | some b_src =>
          cases HblkDst : m_dst.blk with
          | none =>
              iunfold points_to in POINTS_DST
              ieval (rewrite [Seal.sealing_eq]) in POINTS_DST
              ieval (simp [HblkDst]) in POINTS_DST
              icases POINTS_DST with %Hfalse
              contradiction
          | some b_dst =>
              iunfold has_offset in HAS_SRC
              ieval (simp [HblkSrc]) in HAS_SRC
              icases HAS_SRC with ⟨ALLOC_SRC, OFF_A_SRC⟩
              iunfold has_offset in HAS_DST
              ieval (simp [HblkDst]) in HAS_DST
              icases HAS_DST with ⟨ALLOC_DST, OFF_A_DST⟩
              iunfold points_to in POINTS_SRC
              ieval (rewrite [Seal.sealing_eq]) in POINTS_SRC
              ieval (simp [HblkSrc]) in POINTS_SRC
              icases POINTS_SRC as (ofs_src0)
                ⟨CNT_SRC, OFF_P_SRC, %HboundSrc⟩
              iunfold points_to in POINTS_DST
              ieval (rewrite [Seal.sealing_eq]) in POINTS_DST
              ieval (simp [HblkDst]) in POINTS_DST
              icases POINTS_DST as (ofs_dst0)
                ⟨CNT_DST, OFF_P_DST, %HboundDst⟩
              ihave %HofsSrc : iprop(⌜ofs_src = ofs_src0⌝) $$
                  [OFF_A_SRC OFF_P_SRC]
              · iapply (_has_offset_unique vaddr' m_src ofs_src ofs_src0)
                isplitl [OFF_A_SRC]
                · iexact OFF_A_SRC
                · iexact OFF_P_SRC
              subst ofs_src0
              ihave %HofsDst : iprop(⌜ofs_dst = ofs_dst0⌝) $$
                  [OFF_A_DST OFF_P_DST]
              · iapply (_has_offset_unique vaddr m_dst ofs_dst ofs_dst0)
                isplitl [OFF_A_DST]
                · iexact OFF_A_DST
                · iexact OFF_P_DST
              subst ofs_dst0
              cases Hsim_mem with
              | sim_mem_intro _ p a s c SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
                ihave %HvalidSrc := own_valid_2
                  (clightmemGS.clightmem_name «Σ»)
                  (ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA)
                  (ULift.up
                    (_points_to b_src (Ptrofs.unsigned ofs_src)
                      mvs_src qp) : ClightMemRA) $$ [MEMOWN CNT_SRC]
                · isplitl [MEMOWN]
                  · iexact MEMOWN
                  · iexact CNT_SRC
                have HvalidSrc' : Valid
                    (op (α := memUR) (((● p, ● a), s), c)
                      (_points_to b_src (Ptrofs.unsigned ofs_src)
                        mvs_src qp)) := by
                  exact HvalidSrc
                ihave %HvalidDst := own_valid_2
                  (clightmemGS.clightmem_name «Σ»)
                  (ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA)
                  (ULift.up
                    (_points_to b_dst (Ptrofs.unsigned ofs_dst)
                      mvs_dst 1) : ClightMemRA) $$ [MEMOWN CNT_DST]
                · isplitl [MEMOWN]
                  · iexact MEMOWN
                  · iexact CNT_DST
                have HvalidDst' : Valid
                    (op (α := memUR) (((● p, ● a), s), c)
                      (_points_to b_dst (Ptrofs.unsigned ofs_dst)
                        mvs_dst 1)) := by
                  exact HvalidDst
                ihave %HvalidBoth := own_valid_2
                  (clightmemGS.clightmem_name «Σ»)
                  (ULift.up
                    (_points_to b_src (Ptrofs.unsigned ofs_src)
                      mvs_src qp) : ClightMemRA)
                  (ULift.up
                    (_points_to b_dst (Ptrofs.unsigned ofs_dst)
                      mvs_dst 1) : ClightMemRA) $$ [CNT_SRC CNT_DST]
                · isplitl [CNT_SRC]
                  · iexact CNT_SRC
                  · iexact CNT_DST
                have HvalidBoth' : Valid
                    (op (α := memUR)
                      (_points_to b_src (Ptrofs.unsigned ofs_src)
                        mvs_src qp)
                      (_points_to b_dst (Ptrofs.unsigned ofs_dst)
                        mvs_dst 1)) := by
                  exact HvalidBoth
                have HbaseSrc : 0 ≤ Ptrofs.unsigned ofs_src :=
                  (Ptrofs.unsigned_range ofs_src).1
                have HbaseDst : 0 ≤ Ptrofs.unsigned ofs_dst :=
                  (Ptrofs.unsigned_range ofs_dst).1
                have Hload := points_to_loadbytes p a s c mem_tgt SIM_CNT
                  b_src (Ptrofs.unsigned ofs_src) sz mvs_src qp HbaseSrc
                  Hsz HlenSrc HvalidSrc'
                have HwriteRange := points_to_range_writable p a s c
                  mem_tgt SIM_CNT b_dst (Ptrofs.unsigned ofs_dst)
                  mvs_dst HbaseDst HvalidDst'
                have HwriteNew : Mem.range_perm mem_tgt b_dst
                    (Ptrofs.unsigned ofs_dst)
                    (Ptrofs.unsigned ofs_dst +
                      _root_.Int.ofNat mvs_src.length) Cur Writable := by
                  rw [Hlen]
                  exact HwriteRange
                have Hstore : Mem.storebytes mem_tgt b_dst
                    (Ptrofs.unsigned ofs_dst) mvs_src =
                      some (Mem.storeMem mem_tgt b_dst
                        (Ptrofs.unsigned ofs_dst) mvs_src) := by
                  unfold Mem.storebytes
                  simp only [if_pos HwriteNew]
                have HFULL := points_to_full p a s c b_dst
                  (Ptrofs.unsigned ofs_dst) mvs_dst HvalidDst'
                have Hcompatible := points_to_ranges_compatible b_src b_dst
                  (Ptrofs.unsigned ofs_src) (Ptrofs.unsigned ofs_dst)
                  mvs_src mvs_dst qp Hlen HlenSrcPos HvalidBoth'
                ihave %HtoPtrSrc := points_to_to_ptr p a s c mem_tgt
                  SIM_CNT SIM_CONC vaddr' m_src b_src ofs_src mvs_src qp
                  HblkSrc HboundSrc HlenSrcPos HsrcIsPtr HsrcNotnull
                  HvalidSrc' $$ [MEMOWN OFF_P_SRC]
                · isplitl [MEMOWN]
                  · iexact MEMOWN
                  · iexact OFF_P_SRC
                ihave %HtoPtrDst := points_to_to_ptr p a s c mem_tgt
                  SIM_CNT SIM_CONC vaddr m_dst b_dst ofs_dst mvs_dst 1
                  HblkDst HboundDst HlenDstPos HdstIsPtr HdstNotnull
                  HvalidDst' $$ [MEMOWN OFF_P_DST]
                · isplitl [MEMOWN]
                  · iexact MEMOWN
                  · iexact OFF_P_DST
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
                    rw [HtoPtrDst, HtoPtrSrc]
                    cNormS
                    cNormT
                    have Hchk1 : (decide (al = 1) || decide (al = 2) ||
                        decide (al = 4) || decide (al = 8)) = true := by
                      rcases Hal with h | h | h | h <;> simp [h]
                    have Hchk2 : (decide (0 ≤ sz) && decide (al ∣ sz)) =
                        true := by
                      simp [Hsz, HalSz]
                    have Hchk3 :
                        (decide (al ∣ Ptrofs.unsigned ofs_src) &&
                          decide (al ∣ Ptrofs.unsigned ofs_dst)) = true := by
                      simp [HalSrc, HalDst]
                    have Hsep :
                        Ptrofs.unsigned ofs_src + sz ≤
                            Ptrofs.unsigned ofs_dst ∨
                          Ptrofs.unsigned ofs_dst + sz ≤
                            Ptrofs.unsigned ofs_src ∨
                          b_src ≠ b_dst := by
                      rcases Hcompatible with Hsep | Hsep | Hsep
                      · left
                        rwa [← HlenSrcZ]
                      · right
                        left
                        rwa [← HlenDstZ]
                      · exact Or.inr (Or.inr Hsep)
                    have Hguard4 : ¬
                        (((Ptrofs.unsigned ofs_dst <
                              Ptrofs.unsigned ofs_src + sz ∧
                            Ptrofs.unsigned ofs_src <
                              Ptrofs.unsigned ofs_dst + sz) ∧
                          b_src = b_dst) ∧
                        ¬ Ptrofs.unsigned ofs_dst =
                          Ptrofs.unsigned ofs_src) := by
                      rintro ⟨⟨⟨HdstSrc, HsrcDst⟩, Hb⟩, Hne⟩
                      rcases Hsep with Hsep | Hsep | Hsep
                      · omega
                      · omega
                      · exact Hsep Hb
                    simp [Hchk1, Hchk2, Hchk3, Hguard4]
                    cNormS
                    cNormT
                    rw [Hload]
                    cNormS
                    cNormT
                    rw [Hstore]
                    cNormS
                    cNormT
                    let mem_tgt' := Mem.storeMem mem_tgt b_dst
                      (Ptrofs.unsigned ofs_dst) mvs_src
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
                        let mem_src' : memUR :=
                          (((● store_points p b_dst
                                (Ptrofs.unsigned ofs_dst) mvs_src,
                              ● a), s), c)
                        let mem_post : memUR :=
                          _points_to b_dst (Ptrofs.unsigned ofs_dst) mvs_src 1
                        let mem_pre : memUR :=
                          ((((Iris.Discrete.Auth.authFull p) •
                                Iris.Discrete.Auth.frag
                                  (__points_to b_dst
                                    (Ptrofs.unsigned ofs_dst) mvs_dst 1),
                              Iris.Discrete.Auth.authFull a), s), c)
                        have Hupd := store_update p (● a) s c b_dst
                          (Ptrofs.unsigned ofs_dst) mvs_dst mvs_src 1
                          Hlen.symm HFULL
                        have Hupd' : Iris.Discrete.Update (α := memUR)
                            mem_pre
                            (op (α := memUR) mem_src' mem_post) := by
                          simpa [mem_pre, mem_src', mem_post, store_points,
                            _points_to] using! Hupd
                        ihave MEMALL : own (clightmemGS.clightmem_name «Σ»)
                            ((ULift.up ((((● p, ● a), s), c) : memUR) :
                                ClightMemRA) •
                              ULift.up (_points_to b_dst
                                (Ptrofs.unsigned ofs_dst) mvs_dst 1)) $$
                            [MEMOWN CNT_DST]
                        · ieval (rewrite [own_op])
                          isplitl [MEMOWN]
                          · iexact MEMOWN
                          · iexact CNT_DST
                        have Hpre :
                            ((ULift.up ((((● p, ● a), s), c) : memUR) :
                                  ClightMemRA) •
                                ULift.up (_points_to b_dst
                                  (Ptrofs.unsigned ofs_dst) mvs_dst 1)) =
                              (ULift.up mem_pre : ClightMemRA) := by
                          apply ULift.ext
                          change op (α := memUR) (((● p, ● a), s), c)
                              (_points_to b_dst (Ptrofs.unsigned ofs_dst)
                                mvs_dst 1) = mem_pre
                          unfold mem_pre
                          unfold _points_to
                          calc
                            op (α := memUR) (((● p, ● a), s), c)
                                (((Iris.Discrete.Auth.frag
                                      (__points_to b_dst
                                        (Ptrofs.unsigned ofs_dst) mvs_dst 1),
                                    (Iris.Discrete.CMRA.unit : _allocatedRA)),
                                  (Iris.Discrete.CMRA.unit : _blocksizeRA)),
                                  (Iris.Discrete.CMRA.unit : _blockaddressRA)) =
                              (((((● p) • Iris.Discrete.Auth.frag
                                        (__points_to b_dst
                                          (Ptrofs.unsigned ofs_dst) mvs_dst 1),
                                      (Iris.Discrete.Auth.authFull a) •
                                        (Iris.Discrete.CMRA.unit : _allocatedRA)),
                                    s • (Iris.Discrete.CMRA.unit : _blocksizeRA)),
                                  c • (Iris.Discrete.CMRA.unit : _blockaddressRA)) : memUR) := rfl
                            _ = _ := by simp only [Iris.Discrete.CMRA.unit_right_id]
                        ieval (rewrite [Hpre]) in MEMALL
                        have HupdLift :
                            (ULift.up mem_pre : ClightMemRA) ~~>₀
                              (ULift.up mem_src' : ClightMemRA) •
                                ULift.up mem_post := by
                          exact ulift_update Hupd'
                        imod (own_update (clightmemGS.clightmem_name «Σ»)
                          HupdLift) $$ MEMALL with MEMALL
                        ieval (rewrite [own_op]) in MEMALL
                        icases MEMALL with ⟨MEMOWN, CNT_POST⟩
                        ihave LIVE_SRC_POST : iprop(is_alive m_src tg' q'
                            (Val.subl vaddr' (Vptrofs ofs_src))) $$
                            [ALLOC_SRC OFF_A_SRC]
                        · iapply (live_offset_exchage_rev vaddr' m_src tg' q'
                            ofs_src)
                          iunfold has_offset
                          ieval (simp [HblkSrc])
                          isplitl [ALLOC_SRC]
                          · iexact ALLOC_SRC
                          · iexact OFF_A_SRC
                        ihave LIVE_DST_POST : iprop(is_alive m_dst tg q
                            (Val.subl vaddr (Vptrofs ofs_dst))) $$
                            [ALLOC_DST OFF_A_DST]
                        · iapply (live_offset_exchage_rev vaddr m_dst tg q
                            ofs_dst)
                          iunfold has_offset
                          ieval (simp [HblkDst])
                          isplitl [ALLOC_DST]
                          · iexact ALLOC_DST
                          · iexact OFF_A_DST
                        ihave POINTS_SRC_POST : iprop(points_to vaddr' m_src
                            mvs_src qp) $$ [CNT_SRC OFF_P_SRC]
                        · iunfold points_to
                          ieval (rewrite [Seal.sealing_eq])
                          ieval (simp [HblkSrc])
                          iexists ofs_src
                          isplitl [CNT_SRC]
                          · iexact CNT_SRC
                          · isplitl [OFF_P_SRC]
                            · iexact OFF_P_SRC
                            · ipure_intro
                              exact HboundSrc
                        ihave POINTS_DST_POST : iprop(points_to vaddr m_dst
                            mvs_src 1) $$ [CNT_POST OFF_P_DST]
                        · iunfold points_to
                          ieval (rewrite [Seal.sealing_eq])
                          ieval (simp [HblkDst])
                          iexists ofs_dst
                          isplitl [CNT_POST]
                          · iexact CNT_POST
                          · isplitl [OFF_P_DST]
                            · iexact OFF_P_DST
                            · ipure_intro
                              rw [Hlen]
                              exact HboundDst
                        have Hsim_mem' : sim_mem mem_src' mem_tgt' := by
                          unfold mem_src' mem_tgt'
                          exact sim_mem_store p a s c mem_tgt SIM_CNT SIM_CONC
                            SIM_ALLOC SIM_CA b_dst (Ptrofs.unsigned ofs_dst)
                            mvs_dst mvs_src HbaseDst Hlen.symm HFULL
                        cNormS
                        cNormT
                        cNormS
                        iapply wsim_choose_src
                        iexists (((Vundef : val)↑) : Any.t.{0})
                        cNormS
                        iapply wsim_guarantee_src
                        isplitl [LIVE_SRC_POST LIVE_DST_POST POINTS_SRC_POST
                            POINTS_DST_POST]
                        · simp only [MemA.memcpy_spec, add_fspec,
                            MemA.memcpy_spec0, fspec_simple, fspec_mk]
                          isplitl []
                          · ipure_intro
                            trivial
                          · isplitl []
                            · ipure_intro
                              trivial
                            · isplitl [LIVE_SRC_POST]
                              · iexact LIVE_SRC_POST
                              · isplitl [LIVE_DST_POST]
                                · iexact LIVE_DST_POST
                                · isplitl [POINTS_SRC_POST]
                                  · iexact POINTS_SRC_POST
                                  · iexact POINTS_DST_POST
                        · cNormS
                          iapply wsim_ret
                          iunfold ist_with_eq
                          isplitl []
                          · ipure_intro
                            rfl
                          · iunfold MemUNProof.Ist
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
  · rcases u with u | u
    · iunfold MemA.memcpy_spec, add_fspec, MemA.memcpy_spec1,
        fspec_simple, fspec_mk in ASM
      icases ASM with ⟨%Hst_src, ASM⟩
      rcases u with ⟨vaddr, m_dst, tg, q, ofs_dst, mvs_dst⟩
      icases ASM as (al sz) ⟨%HPRE, LIVE_DST, POINTS_DST⟩
      rcases HPRE with ⟨Hvarg, HlenDst, Hal, HalDst, Hsz, HalSz⟩
      rw [← Hst_src, Hvarg]
      simp only [Any.upcast_downcast]
      clear Hst_src Hvarg
      iunfold MemUNProof.Ist in IST
      icases IST as (mem_tgt mem_src) ⟨MEMS, MEM, %Hsim_mem, MEMOWN, INIT⟩
      unfold MemN.memcpy MemI.memcpy_mode FailureMode.cget
      simp only [FailureMode.unwrap_N]
      cNormS
      cNormT
      iapply wsim_tau_tgt
      cNormS
      cNormT
      unfold MemI.memcpy
      by_cases Hzero : sz = 0
      · simp only [Hzero, ↓reduceIte] at ⊢
        cNormS
        cNormT
        cNormS
        iapply wsim_choose_src
        iexists (((Vundef : val)↑) : Any.t.{0})
        cNormS
        iapply wsim_guarantee_src
        isplitl [LIVE_DST POINTS_DST]
        · simp only [MemA.memcpy_spec, add_fspec,
            MemA.memcpy_spec1, fspec_simple, fspec_mk]
          isplitl []
          · ipure_intro
            trivial
          · isplitl []
            · ipure_intro
              trivial
            · isplitl [LIVE_DST]
              · iexact LIVE_DST
              · iexact POINTS_DST
        · cNormS
          iapply wsim_ret
          iunfold ist_with_eq
          isplitl []
          · ipure_intro
            rfl
          · iunfold MemUNProof.Ist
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
      · simp only [Hzero, ↓reduceIte] at ⊢
        ihave HAS_OFFSET :=
          live_offset_exchage vaddr m_dst tg q ofs_dst $$ LIVE_DST
        ihave %Hpoints_to_is_ptr :=
          points_to_is_ptr vaddr m_dst 1 mvs_dst $$ POINTS_DST
        ihave %Hpoint_notnull :=
          point_notnull vaddr m_dst 1 mvs_dst $$ POINTS_DST
        cases Hblk : m_dst.blk with
        | none =>
            iunfold points_to in POINTS_DST
            ieval (rewrite [Seal.sealing_eq]) in POINTS_DST
            ieval (simp [Hblk]) in POINTS_DST
            icases POINTS_DST with %Hfalse
            contradiction
        | some b =>
            iunfold has_offset in HAS_OFFSET
            ieval (simp [Hblk]) in HAS_OFFSET
            icases HAS_OFFSET with ⟨ALLOC_ASM, OFF_A⟩
            iunfold points_to in POINTS_DST
            ieval (rewrite [Seal.sealing_eq]) in POINTS_DST
            ieval (simp [Hblk]) in POINTS_DST
            icases POINTS_DST as (ofs0) ⟨CNT_ASM, OFF_P, %Hbound⟩
            ihave %Hofs : iprop(⌜ofs_dst = ofs0⌝) $$ [OFF_A OFF_P]
            · iapply (_has_offset_unique vaddr m_dst ofs_dst ofs0)
              isplitl [OFF_A]
              · iexact OFF_A
              · iexact OFF_P
            subst ofs0
            cases Hsim_mem with
            | sim_mem_intro _ p a s c SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
              ihave %HvalidCnt := own_valid_2
                (clightmemGS.clightmem_name «Σ»)
                (ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA)
                (ULift.up
                  (_points_to b (Ptrofs.unsigned ofs_dst) mvs_dst 1) :
                    ClightMemRA) $$ [MEMOWN CNT_ASM]
              · isplitl [MEMOWN]
                · iexact MEMOWN
                · iexact CNT_ASM
              have HvalidCnt' : Valid
                  (op (α := memUR) (((● p, ● a), s), c)
                    (_points_to b (Ptrofs.unsigned ofs_dst) mvs_dst 1)) := by
                exact HvalidCnt
              have Hbase : 0 ≤ Ptrofs.unsigned ofs_dst :=
                (Ptrofs.unsigned_range ofs_dst).1
              have HlenZ : _root_.Int.ofNat mvs_dst.length = sz := by
                rw [HlenDst]
                exact _root_.Int.toNat_of_nonneg Hsz
              have Hszpos : 0 < sz := by omega
              have Hload := points_to_loadbytes p a s c mem_tgt SIM_CNT b
                (Ptrofs.unsigned ofs_dst) sz mvs_dst 1 Hbase Hsz HlenDst
                HvalidCnt'
              have HwriteRange := points_to_range_writable p a s c mem_tgt
                SIM_CNT b (Ptrofs.unsigned ofs_dst) mvs_dst Hbase HvalidCnt'
              have Hstore : Mem.storebytes mem_tgt b
                  (Ptrofs.unsigned ofs_dst) mvs_dst =
                    some (Mem.storeMem mem_tgt b
                      (Ptrofs.unsigned ofs_dst) mvs_dst) := by
                unfold Mem.storebytes
                simp only [if_pos HwriteRange]
              have HFULL := points_to_full p a s c b
                (Ptrofs.unsigned ofs_dst) mvs_dst HvalidCnt'
              ihave %HtoPtr : iprop(⌜Mem.to_ptr vaddr mem_tgt =
                  some (Vptr b ofs_dst)⌝) $$ [MEMOWN OFF_P]
              · cases vaddr with
                | Vundef =>
                    simp [is_ptr_val] at Hpoints_to_is_ptr
                | Vint i =>
                    simp [is_ptr_val, Archi.ptr64] at Hpoints_to_is_ptr
                | Vlong i =>
                    iunfold _has_offset in OFF_P
                    ieval (rewrite [Seal.sealing_eq]) in OFF_P
                    ieval (simp [Archi.ptr64, Hblk]) in OFF_P
                    icases OFF_P with ⟨SZ_P, OFF_P⟩
                    icases OFF_P as (base) ⟨BASE, %HOFF⟩
                    ihave %HvalidBase := own_valid_2
                      (clightmemGS.clightmem_name «Σ»)
                      (ULift.up ((((● p, ● a), s), c) : memUR) :
                        ClightMemRA)
                      (ULift.up (_has_base (some b) base) : ClightMemRA) $$
                        [MEMOWN BASE]
                    · isplitl [MEMOWN]
                      · iexact MEMOWN
                      · iexact BASE
                    have HvalidBase' : Valid
                        (op (α := memUR) (((● p, ● a), s), c)
                          (_has_base (some b) base)) := by
                      exact HvalidBase
                    ipure_intro
                    have Hi : i ≠ Int64.zero := by
                      intro Hi
                      subst i
                      apply Hpoint_notnull
                      simp [Vnullptr, Archi.ptr64]
                    have Hieq : Int64.eq i Int64.zero = false := by
                      unfold Int64.eq wordEq
                      simp only [decide_eq_false_iff_not]
                      intro Heq
                      apply Hi
                      exact word_ext i Int64.zero Heq
                    have Hsum : Ptrofs.unsigned base +
                        Ptrofs.unsigned ofs_dst ≤ Ptrofs.max_unsigned := by
                      have Hlen0 :
                          0 ≤ (_root_.Int.ofNat mvs_dst.length) := by omega
                      omega
                    have Haddr := ptr_arith i base ofs_dst HOFF.1 Hsum
                    have Hconc := base_captured p a s c mem_tgt SIM_CONC b
                      base HvalidBase'
                    have Hwrite : Mem.perm mem_tgt b
                        (Ptrofs.unsigned ofs_dst) Cur Writable :=
                      HwriteRange (Ptrofs.unsigned ofs_dst) (by omega) (by
                        rw [HlenZ]
                        omega)
                    have Hnonempty : Mem.perm mem_tgt b
                        (Ptrofs.unsigned ofs_dst) Cur Nonempty :=
                      Mem.perm_implies mem_tgt b (Ptrofs.unsigned ofs_dst)
                        Cur Writable Nonempty Hwrite (perm_any_N Writable)
                    have HvalidPointer : Mem.valid_pointer mem_tgt b
                        (Ptrofs.unsigned ofs_dst) = true :=
                      (Mem.valid_pointer_nonempty_perm mem_tgt b
                        (Ptrofs.unsigned ofs_dst)).mpr Hnonempty
                    exact to_ptr_long_valid mem_tgt b base ofs_dst i Hieq
                      Hconc Haddr.symm HvalidPointer
                | Vfloat f =>
                    simp [is_ptr_val] at Hpoints_to_is_ptr
                | Vsingle f =>
                    simp [is_ptr_val] at Hpoints_to_is_ptr
                | Vptr b0 i =>
                    iunfold _has_offset in OFF_P
                    ieval (rewrite [Seal.sealing_eq]) in OFF_P
                    ieval (simp [Hblk]) in OFF_P
                    icases OFF_P with ⟨SZ_P, %HOFF⟩
                    have Hb0 : b0 = b := HOFF.1
                    have Hi : i = ofs_dst := HOFF.2.1.symm
                    subst b0
                    subst i
                    ipure_intro
                    simp [Mem.to_ptr]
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
                  rw [HtoPtr]
                  cNormS
                  cNormT
                  have Hguard : ¬ (((¬ al = 1 ∧ ¬ al = 2) ∧
                      ¬ al = 4) ∧ ¬ al = 8) := by
                    tauto
                  simp [Hsz, HalSz, HalDst, Hguard]
                  cNormS
                  cNormT
                  rw [Hload]
                  cNormS
                  cNormT
                  rw [Hstore]
                  cNormS
                  cNormT
                  let mem_tgt' := Mem.storeMem mem_tgt b
                    (Ptrofs.unsigned ofs_dst) mvs_dst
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
                      ihave LIVE_POST : iprop(is_alive m_dst tg q
                          (Val.subl vaddr (Vptrofs ofs_dst))) $$
                          [ALLOC_ASM OFF_A]
                      · iapply (live_offset_exchage_rev vaddr m_dst tg q ofs_dst)
                        iunfold has_offset
                        ieval (simp [Hblk])
                        isplitl [ALLOC_ASM]
                        · iexact ALLOC_ASM
                        · iexact OFF_A
                      ihave POINTS_POST : iprop(points_to vaddr m_dst
                          mvs_dst 1) $$ [CNT_ASM OFF_P]
                      · iunfold points_to
                        ieval (rewrite [Seal.sealing_eq])
                        ieval (simp [Hblk])
                        iexists ofs_dst
                        isplitl [CNT_ASM]
                        · iexact CNT_ASM
                        · isplitl [OFF_P]
                          · iexact OFF_P
                          · ipure_intro
                            exact Hbound
                      have Hsim_mem' : sim_mem
                          (((● p, ● a), s), c) mem_tgt' := by
                        unfold mem_tgt'
                        exact sim_mem_store_self p a s c mem_tgt SIM_CNT
                          SIM_CONC SIM_ALLOC SIM_CA b
                          (Ptrofs.unsigned ofs_dst) mvs_dst Hbase HFULL
                      cNormS
                      cNormT
                      cNormS
                      iapply wsim_choose_src
                      iexists (((Vundef : val)↑) : Any.t.{0})
                      cNormS
                      iapply wsim_guarantee_src
                      isplitl [LIVE_POST POINTS_POST]
                      · simp only [MemA.memcpy_spec, add_fspec,
                          MemA.memcpy_spec1, fspec_simple, fspec_mk]
                        isplitl []
                        · ipure_intro
                          trivial
                        · isplitl []
                          · ipure_intro
                            trivial
                          · isplitl [LIVE_POST]
                            · iexact LIVE_POST
                            · iexact POINTS_POST
                      · cNormS
                        iapply wsim_ret
                        iunfold ist_with_eq
                        isplitl []
                        · ipure_intro
                          rfl
                        · iunfold MemUNProof.Ist
                          iexists mem_tgt'
                          iexists ((((● p, ● a), s), c) : memUR)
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

@[rocq_alias ClightPlusMemUNproof_memcpy.simF_memcpy]
theorem simF_memcpy :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (MemUNProof.Ist (genv := genv))
      (fid MemName.memcpy) := by
  exact simF_memcpy_for (Γ := Γ) (β := β) (τ := τ) genv SpMem _ rfl

end ClightPlusMemUNproof_memcpy

end
end ClightPlus
