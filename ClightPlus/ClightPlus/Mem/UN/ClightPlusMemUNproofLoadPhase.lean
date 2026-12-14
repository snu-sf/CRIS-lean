/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
public import ClightPlus.Mem.UN.ClightPlusMemUNLoadPhaseState
public import ClightPlus.Mem.IA.ClightPlusMemIAproofLoad
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # U/N memory-load proof

Lean port of `mem/UN/ClightPlusMemUNproof_load.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Discrete Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.iris.style.nameCheck false
set_option maxHeartbeats 10000000

noncomputable section

namespace ClightPlusMemUNproof_load

open ClightPlusMemIAproof_load

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

variable (SpMem : specmap.{0} «Σ»)

/-- The literal memory-masked annotated native N load. Concrete client body
constants may remain unchanged and are definitionally this same wrapper. -/
def sourceBody (sp : specmap «Σ») : fbody.{0} «Σ» :=
  SB.sandbox_body (msk_scp MemN.scopes msk_true,
    SModTr.trans_fnsem (Γ := Γ) (β := β) sp
      (fsp_some (MemA.load_spec («Σ» := «Σ»)), cfunN MemName.load MemN.load))

def targetBody : fbody.{0} «Σ» :=
  SB.sandbox_body (MemI.mask,
    SModTr.trans_fnsem (Γ := Γ) (β := β) (∅ : specmap «Σ»)
      (none, cfunU MemName.load MemI.load))

/-- The SINGLE native load executor at the body boundary. The accessor opens
and closes the SAME physical/logical witnesses, retaining its complete linear
phase. Maps, outer invariant, logical mask pair and both progress flags are
arbitrary. Native sandbox masks stay fixed. All original annotation, malformed-
input and native read branches remain. -/
theorem wsim_load_with_phase [STATE : stateGS «Σ»]
    (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»)))
    (Phase : stateGS «Σ» → Mem.mem → memUR → iProp «Σ»)
    (Resource : stateGS «Σ» → iProp «Σ»)
    (ACCESS : ⊢@{iProp «Σ»} iprop(□ ∀ STATE,
      Resource STATE -∗ ∃ mem_tgt mem_src,
        LoadStateWith Phase STATE mem_tgt mem_src ∗
        (LoadStateWith Phase STATE mem_tgt mem_src -∗ Resource STATE)))
    (Invariant : iProp «Σ») (Ep : CoPset × CoPset)
    (arg : Any.t.{0}) (ps pt : Bool) :
    Resource STATE ⊢@{iProp «Σ»}
      wsim (Γ := Γ) (β := β) fl_s fl_t Invariant Ep (ibot («Σ» := «Σ»))
        Any.t.{0} Any.t.{0} (ist_with_eq (Resource STATE)) ps pt
        (sourceBody (Γ := Γ) (β := β) (τ := τ) SpMem arg)
        (targetBody (Γ := Γ) (β := β) (τ := τ) arg) := by
  iintro IST
  unfold sourceBody targetBody SB.sandbox_body SModTr.trans_fnsem SModTr.HoareFun fsp_some
  dsimp only
  unfold SModTr.takeFSpec SModTr.takeAny SModTr.chooseAny
    SModTr.triggerAssume SModTr.triggerGuarantee cfunU cfunN
  cNormS
  cNormT
  ihave #ACC := ACCESS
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
  iintro %u
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold MemA.load_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨%Hst_src, ASM⟩
  rcases u with ⟨chunk, vaddr, m, tg, q0, ofs, q1, mvs⟩
  icases ASM with ⟨%HPRE, LIVE, POINTS_TO⟩
  rcases HPRE with ⟨Hvarg, Hlength, Hchange, Hchunk, Halign⟩
  rw [← Hst_src, Hvarg]
  simp only [Any.upcast_downcast]
  iunfold LoadStateWith in IST
  icases IST with ⟨MEMS, MEM, %Hsim_mem, MEMOWN, INIT⟩
  unfold MemN.load MemI.load_mode FailureMode.cget
  simp only [FailureMode.unwrap_N]
  cNormS
  cNormS
  iapply wsim_sget_src
  isplitl [MEMS]
  · iexact MEMS
  · iintro MEMS
    cNormS
    cNormT
    iapply wsim_tau_tgt
    cNormT
    unfold MemI.load
    letI hNormMaskSGetMem :
        HNormBool ((MemI.mask («Σ» := «Σ»)) _ (subevent Any.t.{0} (pgE.SGet MemI.v_mem)) ||
          SB.msk_default («Σ» := «Σ») _ (subevent Any.t.{0} (pgE.SGet MemI.v_mem))) true :=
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
      ihave %Hloadv : iprop(⌜Mem.loadv chunk mem_tgt vaddr =
          some (decode_val chunk mvs)⌝) $$ [MEMOWN LIVE POINTS_TO]
      · ihave HAS_OFFSET := live_offset_exchage vaddr m tg q0 ofs $$ LIVE
        ihave %Hpoints_to_is_ptr :=
          points_to_is_ptr vaddr m q1 mvs $$ POINTS_TO
        ihave %Hpoint_notnull := point_notnull vaddr m q1 mvs $$ POINTS_TO
        cases Hblk : m.blk with
        | none =>
            iunfold points_to in POINTS_TO
            ieval (rewrite [Seal.sealing_eq]) in POINTS_TO
            ieval (simp [Hblk]) in POINTS_TO
            icases POINTS_TO with %Hfalse
            contradiction
        | some b =>
            iunfold points_to in POINTS_TO
            ieval (rewrite [Seal.sealing_eq]) in POINTS_TO
            ieval (simp [Hblk]) in POINTS_TO
            icases POINTS_TO as (ofs0) ⟨CNT_ASM, OFF_P, %Hbound⟩
            iunfold has_offset in HAS_OFFSET
            ieval (simp [Hblk]) in HAS_OFFSET
            icases HAS_OFFSET with ⟨ALLOC_ASM, OFF_A⟩
            ihave %Hofs : iprop(⌜ofs = ofs0⌝) $$ [OFF_A OFF_P]
            · iapply (_has_offset_unique vaddr m ofs ofs0)
              isplitl [OFF_A]
              · iexact OFF_A
              · iexact OFF_P
            subst ofs0
            cases Hsim_mem with
            | sim_mem_intro _ p a s c SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
              ihave %HvalidCnt := own_valid_2
                (clightmemGS.clightmem_name «Σ»)
                (ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA)
                (ULift.up (_points_to b (Ptrofs.unsigned ofs) mvs q1) :
                  ClightMemRA) $$ [MEMOWN CNT_ASM]
              · isplitl [MEMOWN]
                · iexact MEMOWN
                · iexact CNT_ASM
              have HvalidCnt' : Valid
                  (op (α := memUR) (((● p, ● a), s), c)
                    (_points_to b (Ptrofs.unsigned ofs) mvs q1)) := by
                exact HvalidCnt
              cases vaddr with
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
                    (ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA)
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
                  have HofsRange : 0 ≤ Ptrofs.unsigned ofs ∧
                      Ptrofs.unsigned ofs ≤ Ptrofs.max_unsigned := by
                    have Hrange := Ptrofs.unsigned_range ofs
                    constructor
                    · exact Hrange.1
                    · unfold Ptrofs.max_unsigned wordMaxUnsigned
                      unfold Ptrofs.modulus at Hrange
                      omega
                  have Hsum : Ptrofs.unsigned base + Ptrofs.unsigned ofs ≤
                      Ptrofs.max_unsigned := by
                    have Hlen0 : 0 ≤ (mvs.length : _root_.Int) := by omega
                    omega
                  have Haddr := ptr_arith i base ofs HOFF.1 Hsum
                  have Hconc := base_captured p a s c mem_tgt SIM_CONC b base
                    HvalidBase'
                  have Hptr2int : Mem.ptr2int b (Ptrofs.unsigned ofs) mem_tgt =
                      some (Int64.unsigned i) := by
                    unfold Mem.ptr2int
                    rw [Hconc]
                    simp only [Option.map_some]
                    congr 1
                  have HvalidAccess := points_to_valid_access p a s c mem_tgt
                    SIM_CNT chunk b (Ptrofs.unsigned ofs) mvs q1
                    HofsRange.1 Hlength Halign HvalidCnt'
                  have Hread : Mem.perm mem_tgt b (Ptrofs.unsigned ofs)
                      Cur Readable :=
                    HvalidAccess.1 (Ptrofs.unsigned ofs) (by omega) (by
                      have Hsize := size_chunk_pos chunk
                      omega)
                  have Hnonempty : Mem.perm mem_tgt b (Ptrofs.unsigned ofs)
                      Cur Nonempty :=
                    Mem.perm_implies mem_tgt b (Ptrofs.unsigned ofs) Cur
                      Readable Nonempty Hread (perm_any_N Readable)
                  have HvalidPointer :
                      Mem.valid_pointer mem_tgt b (Ptrofs.unsigned ofs) = true :=
                    (Mem.valid_pointer_nonempty_perm mem_tgt b
                      (Ptrofs.unsigned ofs)).mpr Hnonempty
                  have Hdenormalize := Mem.ptr2int_to_denormalize b
                    (Ptrofs.unsigned ofs) mem_tgt (Int64.unsigned i)
                    Hptr2int HofsRange HvalidPointer
                  have Hload := points_to_load p a s c mem_tgt SIM_CNT
                    chunk b (Ptrofs.unsigned ofs) mvs q1 HofsRange.1 Hlength
                    Hchange Hchunk Halign HvalidCnt'
                  have Hrepr :
                      Ptrofs.unsigned (Ptrofs.repr (Ptrofs.unsigned ofs)) =
                        Ptrofs.unsigned ofs :=
                    Ptrofs.unsigned_repr (Ptrofs.unsigned ofs) HofsRange
                  unfold Mem.loadv Mem.to_ptr
                  simp only [Archi.ptr64, if_true, Hieq, Bool.false_eq_true,
                    if_false, Hdenormalize, Option.map_some]
                  rw [Hrepr]
                  exact Hload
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
                  have Hi : i = ofs := HOFF.2.1.symm
                  subst b0
                  subst i
                  ipure_intro
                  have Hbase := (Ptrofs.unsigned_range ofs).1
                  have Hload := points_to_load p a s c mem_tgt SIM_CNT
                    chunk b (Ptrofs.unsigned ofs) mvs q1 Hbase Hlength
                    Hchange Hchunk Halign HvalidCnt'
                  simpa [Mem.loadv, Mem.to_ptr] using Hload
      · rw [Hloadv]
        cNormT
        cNormS
        iapply wsim_choose_src
        iexists (((decode_val chunk mvs)↑) : Any.t.{0})
        cNormS
        iapply wsim_guarantee_src
        isplitl [LIVE POINTS_TO]
        · simp only [MemA.load_spec, fspec_simple, fspec_mk]
          isplitl []
          · ipure_intro
            trivial
          · iexists (decode_val chunk mvs)
            isplitl []
            · ipure_intro
              exact ⟨rfl, rfl⟩
            · isplitl [LIVE]
              · iexact LIVE
              · iexact POINTS_TO
        · cNormS
          iapply wsim_ret
          iunfold ist_with_eq
          isplitl []
          · ipure_intro
            rfl
          · iapply CLOSE
            iunfold LoadStateWith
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

/-- The exact original whole-function interface, now assembled from the one
body executor above. No behavioral body or successful-load premise is added. -/
theorem simF_load_with_phase_in (Ms Mt : CRIS.Mod.t.{0} «Σ»)
    (LOOKS : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Ms)) (fid MemName.load) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem))) (fid MemName.load))
    (LOOKT : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Mt)) (fid MemName.load) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemI.t (Γ := Γ) (β := β) (τ := τ) genv))) (fid MemName.load))
    (Phase : stateGS «Σ» → Mem.mem → memUR → iProp «Σ»)
    (Q : stateGS «Σ» → iProp «Σ»)
    (ACCESS : ⊢@{iProp «Σ»} iprop(□ ∀ STATE,
      Q STATE -∗ ∃ mem_tgt mem_src,
        LoadStateWith Phase STATE mem_tgt mem_src ∗
        (LoadStateWith Phase STATE mem_tgt mem_src -∗ Q STATE))) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
        Ms Mt Q (fid MemName.load) := by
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
  iunfold isim_fsem
  imodintro
  iintro %arg IST
  iapply wsim_isim
  have RUN := (wsim_load_with_phase (Γ := Γ) (β := β) (τ := τ)
    (SpMem := SpMem) (fl_s := sandbox_fnsemmap Ms.fnsems)
    (fl_t := sandbox_fnsemmap Mt.fnsems) (Phase := Phase) (Resource := Q)
    (ACCESS := ACCESS) (Invariant := Q STATE) (Ep := (∅, ∅))
    (arg := arg) (ps := false) (pt := false))
  unfold sourceBody targetBody at RUN
  simp only [SMod.fnsem_to_mod]
  iapply RUN
  iexact IST



end ClightPlusMemUNproof_load
end
end ClightPlus
