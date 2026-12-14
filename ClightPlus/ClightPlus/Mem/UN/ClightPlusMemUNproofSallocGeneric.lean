/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
public import ClightPlus.Mem.UN.ClightPlusMemUNState
public import ClightPlus.Mem.UN.ClightPlusMemUNLoadPhaseState
public import ClightPlus.Mem.ClightPlusMemRAUpdate
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # U/N stack-allocation memory proof

Lean port of `mem/UN/ClightPlusMemUNproof_salloc.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Discrete Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.iris.style.nameCheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000

noncomputable section

namespace ClightPlusMemUNproof_salloc

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

variable (SpMem : specmap.{0} «Σ»)

/-- The SINGLE native salloc executor, retaining any linear STATE-only phase.
Allocation changes both memory witnesses, so Phase intentionally does not
depend on CURRENT memories. Its phase may retain original memory snapshots.
The closing accessor receives the actual updated witnesses and both cells,
sole authority and captured-address preservation; no outcome is supplied. -/
theorem simF_salloc_with_phase_preserving_concrete_in (Ms Mt : CRIS.Mod.t.{0} «Σ»)
    (LOOKS : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Ms)) (fid MemName.salloc) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem))) (fid MemName.salloc))
    (LOOKT : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Mt)) (fid MemName.salloc) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemI.t (Γ := Γ) (β := β) (τ := τ) genv))) (fid MemName.salloc))
    (Phase : stateGS «Σ» → iProp «Σ»)
    (Q : stateGS «Σ» → iProp «Σ»)
    (ACCESS : ⊢@{iProp «Σ»} iprop(□ ∀ STATE,
      Q STATE -∗ ∃ mem_tgt mem_src,
        ClightPlusMemUNproof_load.LoadStateWith (fun STATE _ _ => Phase STATE) STATE mem_tgt mem_src ∗
        (∀ (mem_tgt' : Mem.mem) (mem_src' : memUR), ⌜mem_tgt'.mem_concrete = mem_tgt.mem_concrete⌝ -∗
          ClightPlusMemUNproof_load.LoadStateWith (fun STATE _ _ => Phase STATE) STATE mem_tgt' mem_src' -∗ Q STATE))) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
        Ms Mt Q (fid MemName.salloc) := by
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
  icases OPEN as (mem_tgt mem_src) ⟨IST, CLOSE⟩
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
  iintro %sz
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold MemA.salloc_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨%Hst_src, %HPRE⟩
  rcases HPRE with ⟨Hvarg, szran1, szran2⟩
  rw [← Hst_src, Hvarg]
  simp only [Any.upcast_downcast]
  iunfold ClightPlusMemUNproof_load.LoadStateWith in IST
  icases IST with ⟨MEMS, MEM, %Hsim_mem, MEMOWN, INIT⟩
  unfold MemN.salloc MemI.salloc_mode FailureMode.cget
  simp only [FailureMode.unwrap_N]
  cNormS
  cNormS
  iapply wsim_sget_src
  isplitl [MEMS]
  · iexact MEMS
  · iintro MEMS
    cNormS
    cNormS
    iapply wsim_sput_src
    isplitl [MEMS]
    · iexact MEMS
    · iintro MEMS
      cNormS
      cNormT
      iapply wsim_tau_tgt
      cNormT
      unfold MemI.salloc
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
              SB.msk_default («Σ» := «Σ») _ (subevent EventUnit.{0} (pgE.SPut MemI.v_mem v))) true := fun
                v =>
        { HNormBool_equal := by
            simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real, msk_scp,
              SB.msk_default]
            exact bool_decide_eq_true_2 True True.intro }
      cNormT
      iapply wsim_sget_tgt
      isplitl [MEM]
      · iexact MEM
      · iintro MEM
        cNormT
        iapply wsim_sput_tgt
        isplitl [MEM]
        · iexact MEM
        · iintro MEM
          cNormT
          cases Hsim_mem with
          | sim_mem_intro _ p a s c SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
            have UP : ∀ ofs : _root_.Int,
                (0 : _root_.Int) ≤ ofs ∧
                  ofs < (0 : _root_.Int) +
                    _root_.Int.ofNat (List.replicate sz.toNat memval.Undef).length →
                  p mem_tgt.nextblock ofs = Iris.Discrete.CMRA.unit := by
              intro ofs RANGE
              have Hcnt := SIM_CNT mem_tgt.nextblock ofs (by omega)
              cases Hcnt with
              | sim_empty => assumption
              | sim_cnt_readable =>
                  have Hnone := mem_tgt.nextblock_noaccess mem_tgt.nextblock ofs Cur (by
                    simp [Plt])
                  simp_all
            have BS : s (some mem_tgt.nextblock) = some Pending := by
              exact (SIM_ALLOC (some mem_tgt.nextblock)).2.1 (by simp [Ple])
            have UA : a mem_tgt.nextblock = Iris.Discrete.CMRA.unit := by
              have Halloc := (SIM_ALLOC (some mem_tgt.nextblock)).1
              cases Halloc <;> simp_all [Pending, Shot]
            have BC : c (some mem_tgt.nextblock) = some Pending := by
              have Hconc := SIM_CONC (some mem_tgt.nextblock)
              simp only at Hconc
              have Hlogical := mem_tgt.nextblocks_logical mem_tgt.nextblock (by
                simp [Plt])
              rw [Hlogical] at Hconc
              cases Hconc; simp_all [Pending, Shot]
            have Hupd := alloc_update
              (p := p) (a := a) (s := s) (c := c)
              (blk := mem_tgt.nextblock) (z := (0 : _root_.Int))
              (mvl := List.replicate sz.toNat memval.Undef)
              (tg := Local) (qp := (1 : Iris.Std.Qp)) (qa := (1 : Iris.Std.Qp)) (sz := sz)
              (Qprange := le_rfl) (Qarange := le_rfl)
              (UP := UP) (UA := UA) (BS := BS) (BC := BC)
            let mem_src' : memUR :=
              (((● p • __points_to mem_tgt.nextblock 0
                    (List.replicate sz.toNat memval.Undef) 1,
                  ● a • __allocated_with mem_tgt.nextblock Local 1),
                update s (some mem_tgt.nextblock) (some (Shot sz))), c)
            let mem_post : memUR :=
              (((◯ __points_to mem_tgt.nextblock 0
                    (List.replicate sz.toNat memval.Undef) 1,
                  ◯ __allocated_with mem_tgt.nextblock Local 1),
                __has_size (some mem_tgt.nextblock) sz), Iris.Discrete.CMRA.unit)
            have Hupd' :
                Iris.Discrete.Update (α := memUR) (((● p, ● a), s), c)
                  (Iris.Discrete.CMRA.op (α := memUR) mem_src' mem_post) := by
              simpa [mem_src', mem_post] using Hupd
            have HupdLift :
                (ULift.up (((● p, ● a), s), c) : ClightMemRA) ~~>₀
                  (ULift.up mem_src' : ClightMemRA) • ULift.up mem_post := by
              exact ulift_update Hupd'
            imod (own_update (clightmemGS.clightmem_name «Σ»)
              HupdLift) $$ MEMOWN with MEMALL
            ieval (rewrite [own_op]) in MEMALL
            icases MEMALL with ⟨MEMOWN, MEM_POST⟩
            cNormS
            iapply wsim_choose_src
            iexists (((mem_tgt.nextblock : block)↑) : Any.t.{0})
            cNormS
            iapply wsim_guarantee_src
            isplitl [MEM_POST]
            · simp only [MemA.salloc_spec, fspec_simple, fspec_mk]
              isplitl []
              · ipure_intro
                trivial
              · let m : metadata :=
                  { blk := some mem_tgt.nextblock
                    sz := sz
                    SZPOS := fun _ => szran1 }
                iexists m
                iexists (Vptr mem_tgt.nextblock Ptrofs.zero)
                iexists mem_tgt.nextblock
                isplitl []
                · ipure_intro
                  exact ⟨rfl, rfl, rfl⟩
                · have HpostSplit :
                      (ULift.up mem_post : ClightMemRA) =
                        ((ULift.up (_points_to mem_tgt.nextblock 0
                            (List.replicate sz.toNat memval.Undef) 1) : ClightMemRA) •
                          ULift.up (_allocated_with mem_tgt.nextblock Local 1)) •
                          ULift.up (_has_size (some mem_tgt.nextblock) sz) := by
                      apply ULift.ext
                      exact mem_split mem_tgt.nextblock 0
                        (List.replicate sz.toNat memval.Undef) 1 Local 1 sz
                  have Hzero : Ptrofs.unsigned Ptrofs.zero = 0 := by
                    rw [Ptrofs.zero]
                    apply Ptrofs.unsigned_repr
                    constructor
                    · omega
                    · have Hmod := wordModulus_pos Ptrofs.wordsize
                      unfold Ptrofs.max_unsigned wordMaxUnsigned
                      omega
                  ieval (rewrite [HpostSplit, own_op, own_op]) in MEM_POST
                  icases MEM_POST with ⟨⟨CNT_POST, ALLOC_POST⟩, SZ_POST⟩
                  ihave SZ_DUP := _has_size_dup (some mem_tgt.nextblock) sz $$ SZ_POST
                  icases SZ_DUP with ⟨SZ_POINT, SZ_POST⟩
                  ihave SZ_DUP := _has_size_dup (some mem_tgt.nextblock) sz $$ SZ_POST
                  icases SZ_DUP with ⟨SZ_ALIVE, SZ_POST⟩
                  isplitl [CNT_POST SZ_POINT]
                  · iunfold points_to
                    ieval (rewrite [Seal.sealing_eq])
                    ieval (simp [m])
                    iexists Ptrofs.zero
                    isplitl [CNT_POST]
                    · ieval (rewrite [Hzero])
                      iexact CNT_POST
                    · isplitl [SZ_POINT]
                      · iunfold _has_offset
                        ieval (rewrite [Seal.sealing_eq])
                        isplitl [SZ_POINT]
                        · iexact SZ_POINT
                        · ipure_intro
                          exact ⟨rfl, rfl, szran2⟩
                      · ipure_intro
                        rw [Hzero]
                        omega
                  · iunfold is_alive
                    ieval (rewrite [Seal.sealing_eq])
                    iunfold has_offset
                    ieval (simp [m])
                    isplitl [ALLOC_POST]
                    · iexact ALLOC_POST
                    · iunfold _has_offset
                      ieval (rewrite [Seal.sealing_eq])
                      isplitl [SZ_ALIVE]
                      · iexact SZ_ALIVE
                      · ipure_intro
                        exact ⟨rfl, rfl, szran2⟩
            · have Hsim_mem' :
                  sim_mem mem_src' (Mem.alloc mem_tgt 0 sz).1 := by
                unfold mem_src'
                constructor
                · intro b ofs Hofs
                  have SIM_CNT0 := SIM_CNT b ofs Hofs
                  rw [discreteFunLookupOp, discreteFunLookupOp]
                  by_cases hb : b = mem_tgt.nextblock
                  · subst b
                    have Hp : p mem_tgt.nextblock ofs = Iris.Discrete.CMRA.unit := by
                      cases SIM_CNT0 with
                      | sim_empty => assumption
                      | sim_cnt_readable =>
                          have Hnone := mem_tgt.nextblock_noaccess
                            mem_tgt.nextblock ofs Cur (by simp [Plt])
                          simp_all
                    simp only [Mem.alloc]
                    unfold Mem.allocAccessMap Mem.allocContents
                    rw [PMap.gss, PMap.gss, ZMap.gi, Hp, Iris.Discrete.CMRA.unit_left_id]
                    have Hlen :
                        _root_.Int.ofNat
                            (List.replicate sz.toNat memval.Undef).length = sz := by
                      simp
                      omega
                    by_cases Hin : ofs < sz
                    · unfold __points_to
                      rw [if_pos]
                      · have Hidx : ofs.toNat < sz.toNat :=
                          (Int.toNat_lt_toNat szran1).mpr Hin
                        simp only [sub_zero]
                        rw [repeat_nth_some memval.Undef sz.toNat ofs.toNat Hidx]
                        apply sim_cnt.sim_cnt_readable (p := Freeable)
                        · rfl
                        · simp [Q1]
                        · simp [Mem.allocAccess, Hofs, Hin]
                        · exact perm_F_any Readable
                        · intro _
                          exact perm_F_any Writable
                      · refine ⟨rfl, Hofs, ?_⟩
                        rw [zero_add, Hlen]
                        exact Hin
                    · have Hrange : ¬((0 : _root_.Int) ≤ ofs ∧
                          ofs < 0 + _root_.Int.ofNat
                            (List.replicate sz.toNat memval.Undef).length) := by
                        rw [zero_add, Hlen]
                        exact fun H => Hin H.2
                      rw [points_to_outbound mem_tgt.nextblock 0
                        (List.replicate sz.toNat memval.Undef) 1 ofs Hrange]
                      exact sim_cnt.sim_empty _ _ _ rfl
                  · rw [points_to_diff_blk mem_tgt.nextblock b 0
                      (List.replicate sz.toNat memval.Undef) 1 ofs (Ne.symm hb)]
                    rw [Iris.Discrete.CMRA.unit_right_id]
                    simp only [Mem.alloc]
                    unfold Mem.allocAccessMap Mem.allocContents
                    rw [PMap.gso b mem_tgt.nextblock (Mem.allocAccess 0 sz)
                      mem_tgt.mem_access hb]
                    rw [PMap.gso b mem_tgt.nextblock (ZMap.init memval.Undef)
                      mem_tgt.mem_contents hb]
                    exact SIM_CNT0
                · intro ob
                  cases ob with
                  | none => exact SIM_CONC none
                  | some b =>
                      simpa only [Mem.alloc] using SIM_CONC (some b)
                · intro ob
                  cases ob with
                  | none =>
                      rw [update_diff_blk s (some mem_tgt.nextblock) none
                        (some (Shot sz)) (by simp)]
                      exact SIM_ALLOC none
                  | some b =>
                      by_cases hb : b = mem_tgt.nextblock
                      · subst b
                        simp only [Mem.alloc]
                        unfold Mem.allocAccessMap Mem.allocContents
                        rw [PMap.gss, PMap.gss, update_same_blk]
                        rw [discreteFunLookupOp, UA, Iris.Discrete.CMRA.unit_left_id]
                        unfold __allocated_with
                        rw [if_pos rfl]
                        refine ⟨?_, ?_, ?_⟩
                        · apply sim_allocated.sim_allocated_nonempty
                            (q := (1 : Iris.Std.Qp)) (tag := Local) (sz := sz)
                            (init := 0) (minp := Freeable)
                          · rfl
                          · rfl
                          · intro H
                            cases H
                          · intro _
                            rfl
                          · simp [Q1]
                          · intro H
                            exact (Iris.Std.Qp.lt_strict.irreflexivity 1 H).elim
                          · intro _
                            rfl
                          · intro ofs RANGE
                            refine ⟨Freeable, ?_, perm_refl Freeable⟩
                            simp [Mem.allocAccess, RANGE.1, RANGE.2]
                          · intro ofs RANGE
                            unfold Mem.allocAccess
                            simp only [Bool.and_eq_true, decide_eq_true_eq]
                            split
                            · rename_i H
                              exact (RANGE H).elim
                            · rfl
                        · intro Hfresh
                          simp [Ple, Pos.succ_toNat] at Hfresh
                          omega
                        · simp [Shot]
                      · have HOLD := SIM_ALLOC (some b)
                        simp only [Mem.alloc]
                        rw [discreteFunLookupOp,
                          allocated_with_diff_blk mem_tgt.nextblock b Local 1
                            (Ne.symm hb),
                          Iris.Discrete.CMRA.unit_right_id]
                        rw [update_diff_blk s (some mem_tgt.nextblock) (some b)
                          (some (Shot sz)) (by
                            intro H
                            exact (Ne.symm hb) (Option.some.inj H))]
                        unfold Mem.allocAccessMap Mem.allocContents
                        rw [PMap.gso b mem_tgt.nextblock (Mem.allocAccess 0 sz)
                          mem_tgt.mem_access hb]
                        rw [PMap.gso b mem_tgt.nextblock (ZMap.init memval.Undef)
                          mem_tgt.mem_contents hb]
                        refine ⟨HOLD.1, ?_, HOLD.2.2⟩
                        intro Hfresh
                        apply HOLD.2.1
                        simp only [Ple, Pos.succ_toNat] at Hfresh ⊢
                        omega
                · intro b ofs q mv sz0 RANGE PRES SRES
                  rw [discreteFunLookupOp, discreteFunLookupOp] at PRES
                  rw [discreteFunLookupOp]
                  by_cases hb : b = mem_tgt.nextblock
                  · subst b
                    rw [UA, Iris.Discrete.CMRA.unit_left_id]
                    unfold __allocated_with
                    rw [if_pos rfl]
                    exact ⟨Iris.Discrete.DFrac.own (1 : Iris.Std.Qp), Agree.toAgree Local, rfl⟩
                  · rw [points_to_diff_blk mem_tgt.nextblock b 0
                        (List.replicate sz.toNat memval.Undef) 1 ofs
                        (Ne.symm hb),
                      Iris.Discrete.CMRA.unit_right_id] at PRES
                    rw [allocated_with_diff_blk mem_tgt.nextblock b Local 1
                        (Ne.symm hb),
                      Iris.Discrete.CMRA.unit_right_id]
                    rw [update_diff_blk s (some mem_tgt.nextblock) (some b)
                      (some (Shot sz)) (by
                        intro H
                        exact (Ne.symm hb) (Option.some.inj H))] at SRES
                    exact SIM_CA b ofs q mv sz0 RANGE PRES SRES
              cNormS
              iapply wsim_ret
              iunfold ist_with_eq
              isplitl []
              · ipure_intro
                rfl
              · iapply CLOSE $$ %((Mem.alloc mem_tgt 0 sz).1) %mem_src'
                · ipure_intro; rfl
                · iunfold ClightPlusMemUNproof_load.LoadStateWith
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

/-- The exact original whole-function API. Its original complete legacy
initialization tail is a STATE-only phase; all existing callers stay unchanged. -/
theorem simF_salloc_preserving_concrete_in (Ms Mt : CRIS.Mod.t.{0} «Σ»)
    (LOOKS : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Ms)) (fid MemName.salloc) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem))) (fid MemName.salloc))
    (LOOKT : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Mt)) (fid MemName.salloc) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemI.t (Γ := Γ) (β := β) (τ := τ) genv))) (fid MemName.salloc))
    (Q : stateGS «Σ» → iProp «Σ»)
    (ACCESS : ⊢@{iProp «Σ»} iprop(□ ∀ STATE,
      Q STATE -∗ ∃ mem_tgt mem_src,
        ClightPlusMemUNproof_load.LoadState genv STATE mem_tgt mem_src ∗
        (∀ (mem_tgt' : Mem.mem) (mem_src' : memUR), ⌜mem_tgt'.mem_concrete = mem_tgt.mem_concrete⌝ -∗
          ClightPlusMemUNproof_load.LoadState genv STATE mem_tgt' mem_src' -∗ Q STATE))) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
        Ms Mt Q (fid MemName.salloc) := by
  exact simF_salloc_with_phase_preserving_concrete_in (Γ := Γ) (β := β) (τ := τ)
    genv SpMem Ms Mt LOOKS LOOKT
    (fun _ => iprop((uninit ((1 : Iris.Std.Qp) / 2) ∗
      genv_permissions_uncaptured genv genv Pos.P1 ∗
      (Vnullptr ≃[m_null] Vnullptr)) ∨ init)) Q ACCESS

/-- Compatibility API: the existing existential-memory accessor remains
unchanged; the native implementation is shared with the transition-aware rule. -/
theorem simF_salloc_in (Ms Mt : CRIS.Mod.t.{0} «Σ»)
    (LOOKS : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Ms)) (fid MemName.salloc) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem))) (fid MemName.salloc))
    (LOOKT : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Mt)) (fid MemName.salloc) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemI.t (Γ := Γ) (β := β) (τ := τ) genv))) (fid MemName.salloc))
    (Q : stateGS «Σ» → iProp «Σ»)
    (ACCESS : ⊢@{iProp «Σ»} iprop(□ ∀ STATE,
      Q STATE -∗ MemUNProof.Ist genv STATE ∗
      (MemUNProof.Ist genv STATE -∗ Q STATE))) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
        Ms Mt Q (fid MemName.salloc) := by
  refine simF_salloc_preserving_concrete_in (Γ := Γ) (β := β) (τ := τ)
    genv SpMem Ms Mt LOOKS LOOKT Q ?_
  ihave #ACC := ACCESS
  iintro !# %STATE IST
  letI := STATE
  ihave OPEN := ACC $$ %STATE IST
  icases OPEN with ⟨IST, CLOSE⟩
  iunfold MemUNProof.Ist in IST
  icases IST as (mem_tgt mem_src) IST
  iexists mem_tgt, mem_src
  isplitl [IST]
  · iunfold ClightPlusMemUNproof_load.LoadState
    iexact IST
  · iintro %mem_tgt' %mem_src' %CONCRETE UPDATED
    iapply CLOSE
    iunfold MemUNProof.Ist
    iexists mem_tgt', mem_src'
    iunfold ClightPlusMemUNproof_load.LoadState in UPDATED
    iexact UPDATED

end ClightPlusMemUNproof_salloc

end
end ClightPlus
