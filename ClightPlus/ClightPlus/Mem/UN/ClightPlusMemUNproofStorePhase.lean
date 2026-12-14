/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
public import ClightPlus.Mem.UN.ClightPlusMemUNLoadPhaseState
public import ClightPlus.Mem.IA.ClightPlusMemIAproofStore
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import ClightPlus.Mem.ClightPlusMemRAUpdate
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # U/N memory-store proof

Lean port of `mem/UN/ClightPlusMemUNproof_store.v`.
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

namespace ClightPlusMemUNproof_store

open ClightPlusMemIAproof_store

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

variable (SpMem : specmap.{0} «Σ»)

/-- The exact resource change performed by the shared store executor. Only
contents change; allocator, size and captured-address resources are retained. -/
def StoreTransitionWithPhase (before after : memUR) : Prop :=
  ∃ (p : __pointstoRA) (a : __allocatedRA) (s : _blocksizeRA)
    (c : _blockaddressRA) (b : block) (ofs : _root_.Int) (mvs : List memval),
    before = (((Iris.Discrete.Auth.authFull (F := Iris.Discrete.PNat) p,
      Iris.Discrete.Auth.authFull (F := Iris.Discrete.PNat) a), s), c) ∧
    after = (((Iris.Discrete.Auth.authFull (F := Iris.Discrete.PNat)
      (store_points p b ofs mvs),
      Iris.Discrete.Auth.authFull (F := Iris.Discrete.PNat) a), s), c)

/-- Share the authentic annotated store executor with any STATE-only linear
phase. The close continuation receives the actual updated cells and authority,
exact store transition and preserved concrete-address component. No initial
legacy permission phase or successful store is assumed. -/
theorem simF_store_with_phase_preserving_concrete_in (Ms Mt : CRIS.Mod.t.{0} «Σ»)
    (LOOKS : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Ms)) (fid MemName.store) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem))) (fid MemName.store))
    (LOOKT : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems Mt)) (fid MemName.store) =
      PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (MemI.t (Γ := Γ) (β := β) (τ := τ) genv))) (fid MemName.store))
    (Phase : stateGS «Σ» → iProp «Σ»)
    (Q : stateGS «Σ» → iProp «Σ»)
    (ACCESS : ⊢@{iProp «Σ»} iprop(□ ∀ STATE,
      Q STATE -∗ ∃ mem_tgt mem_src,
        ClightPlusMemUNproof_load.LoadStateWith (fun STATE _ _ => Phase STATE) STATE mem_tgt mem_src ∗
        (∀ mem_tgt' mem_src', ⌜StoreTransitionWithPhase mem_src mem_src'⌝ -∗
          ⌜mem_tgt'.mem_concrete = mem_tgt.mem_concrete⌝ -∗
          ClightPlusMemUNproof_load.LoadStateWith (fun STATE _ _ => Phase STATE) STATE mem_tgt' mem_src' -∗ Q STATE))) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
      Ms Mt Q (fid MemName.store) := by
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
  iintro %u
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold MemA.store_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨%Hst_src, ASM⟩
  rcases u with ⟨chunk, vaddr, m, ofs, tg, q, v_new⟩
  icases ASM as (mvs_old) ⟨%HPRE, LIVE, POINTS_TO⟩
  rcases HPRE with ⟨Hvarg, Hlength, Halign⟩
  rw [← Hst_src, Hvarg]
  simp only [Any.upcast_downcast]
  iunfold ClightPlusMemUNproof_load.LoadStateWith in IST
  icases IST with ⟨MEMS, MEM, %Hsim_mem, MEMOWN, INIT⟩
  unfold MemN.store MemI.store_mode FailureMode.cget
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
    unfold MemI.store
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
    cNormT
    iapply wsim_sget_tgt
    isplitl [MEM]
    · iexact MEM
    · iintro MEM
      cNormT
      ihave %Hpoints_to_is_ptr :=
        points_to_is_ptr vaddr m 1 mvs_old $$ POINTS_TO
      ihave %Hpoint_notnull := point_notnull vaddr m 1 mvs_old $$ POINTS_TO
      ihave HAS_OFFSET := live_offset_exchage vaddr m tg q ofs $$ LIVE
      cases Hblk : m.blk with
      | none =>
          iunfold points_to in POINTS_TO
          ieval (rewrite [Seal.sealing_eq]) in POINTS_TO
          ieval (simp [Hblk]) in POINTS_TO
          icases POINTS_TO with %Hfalse
          contradiction
      | some b =>
          iunfold has_offset in HAS_OFFSET
          ieval (simp [Hblk]) in HAS_OFFSET
          icases HAS_OFFSET with ⟨ALLOC_ASM, OFF_A⟩
          iunfold points_to in POINTS_TO
          ieval (rewrite [Seal.sealing_eq]) in POINTS_TO
          ieval (simp [Hblk]) in POINTS_TO
          icases POINTS_TO as (ofs0) ⟨CNT_ASM, OFF_P, %Hbound⟩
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
              (ULift.up (_points_to b (Ptrofs.unsigned ofs) mvs_old 1) :
                ClightMemRA) $$ [MEMOWN CNT_ASM]
            · isplitl [MEMOWN]
              · iexact MEMOWN
              · iexact CNT_ASM
            have HvalidCnt' : Valid
                (op (α := memUR) (((● p, ● a), s), c)
                  (_points_to b (Ptrofs.unsigned ofs) mvs_old 1)) := by
              exact HvalidCnt
            have Hbase : 0 ≤ Ptrofs.unsigned ofs :=
              (Ptrofs.unsigned_range ofs).1
            have HvalidAccess := points_to_valid_access_write p a s c mem_tgt
              SIM_CNT chunk b (Ptrofs.unsigned ofs) mvs_old Hbase Hlength
              Halign HvalidCnt'
            have HFULL := points_to_full p a s c b (Ptrofs.unsigned ofs)
              mvs_old HvalidCnt'
            let mvs_new := encode_val chunk v_new
            have HEQ : mvs_old.length = mvs_new.length := by
              unfold mvs_new
              rw [encode_val_length]
              exact Hlength
            ihave %Hstorev : iprop(⌜Mem.storev chunk mem_tgt vaddr v_new =
                some (Mem.storeMem mem_tgt b (Ptrofs.unsigned ofs) mvs_new)⌝)
                $$ [MEMOWN OFF_P]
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
                    have Hlen0 : 0 ≤ (mvs_old.length : _root_.Int) := by
                      omega
                    omega
                  have Haddr := ptr_arith i base ofs HOFF.1 Hsum
                  have Hconc := base_captured p a s c mem_tgt SIM_CONC b base
                    HvalidBase'
                  have Hptr2int :
                      Mem.ptr2int b (Ptrofs.unsigned ofs) mem_tgt =
                        some (Int64.unsigned i) := by
                    unfold Mem.ptr2int
                    rw [Hconc]
                    simp only [Option.map_some]
                    congr 1
                  have Hwrite : Mem.perm mem_tgt b (Ptrofs.unsigned ofs)
                      Cur Writable :=
                    HvalidAccess.1 (Ptrofs.unsigned ofs) (by omega) (by
                      have Hsize := size_chunk_pos chunk
                      omega)
                  have Hnonempty : Mem.perm mem_tgt b (Ptrofs.unsigned ofs)
                      Cur Nonempty :=
                    Mem.perm_implies mem_tgt b (Ptrofs.unsigned ofs) Cur
                      Writable Nonempty Hwrite (perm_any_N Writable)
                  have HvalidPointer :
                      Mem.valid_pointer mem_tgt b (Ptrofs.unsigned ofs) = true :=
                    (Mem.valid_pointer_nonempty_perm mem_tgt b
                      (Ptrofs.unsigned ofs)).mpr Hnonempty
                  have Hdenormalize := Mem.ptr2int_to_denormalize b
                    (Ptrofs.unsigned ofs) mem_tgt (Int64.unsigned i)
                    Hptr2int HofsRange HvalidPointer
                  have Hstore :
                      Mem.store chunk mem_tgt b (Ptrofs.unsigned ofs) v_new =
                        some (Mem.storeMem mem_tgt b
                          (Ptrofs.unsigned ofs) mvs_new) := by
                    unfold Mem.store
                    simp only [if_pos HvalidAccess]
                    rfl
                  unfold Mem.storev
                  simp only [Archi.ptr64, if_true, Hdenormalize,
                    Option.bind_some]
                  exact Hstore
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
                  have Hstore :
                      Mem.store chunk mem_tgt b (Ptrofs.unsigned ofs) v_new =
                        some (Mem.storeMem mem_tgt b
                          (Ptrofs.unsigned ofs) mvs_new) := by
                    unfold Mem.store
                    simp only [if_pos HvalidAccess]
                    rfl
                  simpa [Mem.storev] using! Hstore
            · let mem_tgt' :=
                Mem.storeMem mem_tgt b (Ptrofs.unsigned ofs) mvs_new
              rw [Hstorev]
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
                  cNormT
                  let mem_src' : memUR :=
                    (((● store_points p b (Ptrofs.unsigned ofs) mvs_new,
                        ● a), s), c)
                  let mem_post : memUR :=
                    _points_to b (Ptrofs.unsigned ofs) mvs_new 1
                  let mem_pre : memUR :=
                    ((((Iris.Discrete.Auth.authFull p) •
                          Iris.Discrete.Auth.frag
                            (__points_to b (Ptrofs.unsigned ofs) mvs_old 1),
                        Iris.Discrete.Auth.authFull a), s), c)
                  have Hupd := store_update p (● a) s c b
                    (Ptrofs.unsigned ofs) mvs_old mvs_new 1 HEQ HFULL
                  have Hupd' : Iris.Discrete.Update (α := memUR)
                      mem_pre
                      (op (α := memUR) mem_src' mem_post) := by
                    simpa [mem_pre, mem_src', mem_post, store_points,
                      _points_to] using! Hupd
                  ihave MEMALL : own (clightmemGS.clightmem_name «Σ»)
                      ((ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA) •
                        ULift.up
                          (_points_to b (Ptrofs.unsigned ofs) mvs_old 1))
                      $$ [MEMOWN CNT_ASM]
                  · ieval (rewrite [own_op])
                    isplitl [MEMOWN]
                    · iexact MEMOWN
                    · iexact CNT_ASM
                  have Hpre :
                      ((ULift.up ((((● p, ● a), s), c) : memUR) :
                            ClightMemRA) •
                          ULift.up
                            (_points_to b (Ptrofs.unsigned ofs) mvs_old 1)) =
                        (ULift.up mem_pre : ClightMemRA) := by
                    apply ULift.ext
                    change op (α := memUR) (((● p, ● a), s), c)
                        (_points_to b (Ptrofs.unsigned ofs) mvs_old 1) =
                      mem_pre
                    unfold mem_pre
                    unfold _points_to
                    calc
                      op (α := memUR) (((● p, ● a), s), c)
                          (((Iris.Discrete.Auth.frag
                                (__points_to b (Ptrofs.unsigned ofs) mvs_old 1),
                              (Iris.Discrete.CMRA.unit : _allocatedRA)),
                            (Iris.Discrete.CMRA.unit : _blocksizeRA)),
                            (Iris.Discrete.CMRA.unit : _blockaddressRA)) =
                        (((((● p) • Iris.Discrete.Auth.frag
                                  (__points_to b (Ptrofs.unsigned ofs) mvs_old 1),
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
                  ihave LIVE_POST : iprop(is_alive m tg q
                      (Val.subl vaddr (Vptrofs ofs))) $$ [ALLOC_ASM OFF_A]
                  · iapply (live_offset_exchage_rev vaddr m tg q ofs)
                    iunfold has_offset
                    ieval (simp [Hblk])
                    isplitl [ALLOC_ASM]
                    · iexact ALLOC_ASM
                    · iexact OFF_A
                  ihave POINTS_POST : iprop(points_to vaddr m mvs_new 1)
                      $$ [CNT_POST OFF_P]
                  · iunfold points_to
                    ieval (rewrite [Seal.sealing_eq])
                    ieval (simp [Hblk])
                    iexists ofs
                    isplitl [CNT_POST]
                    · iexact CNT_POST
                    · isplitl [OFF_P]
                      · iexact OFF_P
                      · ipure_intro
                        rw [← HEQ]
                        exact Hbound
                  cNormS
                  iapply wsim_choose_src
                  iexists (((()↑) : Any.t.{0}))
                  cNormS
                  iapply wsim_guarantee_src
                  isplitl [LIVE_POST POINTS_POST]
                  · simp only [MemA.store_spec, fspec_simple, fspec_mk]
                    isplitl []
                    · ipure_intro
                      trivial
                    · iexists mvs_new
                      isplitl []
                      · ipure_intro
                        exact ⟨True.intro, rfl⟩
                      · isplitl [LIVE_POST]
                        · iexact LIVE_POST
                        · iexact POINTS_POST
                  · have Hsim_mem' : sim_mem mem_src' mem_tgt' := by
                      unfold mem_src' mem_tgt'
                      exact sim_mem_store p a s c mem_tgt SIM_CNT SIM_CONC
                        SIM_ALLOC SIM_CA b (Ptrofs.unsigned ofs) mvs_old
                        mvs_new Hbase HEQ HFULL
                    cNormS
                    iapply wsim_ret
                    iunfold ist_with_eq
                    isplitl []
                    · ipure_intro
                      rfl
                    · iapply CLOSE $$ %mem_tgt' %mem_src'
                      · ipure_intro
                        exact ⟨p, a, s, c, b, Ptrofs.unsigned ofs, mvs_new, rfl, rfl⟩
                      · ipure_intro
                        rfl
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

end ClightPlusMemUNproof_store
end
end ClightPlus
