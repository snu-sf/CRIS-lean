/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.IA.Start
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import ClightPlus.Mem.ClightPlusMemRAUpdate
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Concrete-to-abstract heap-allocation proof

Lean port of `mem/ClightPlusMemIAproof_malloc.v`.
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
set_option maxHeartbeats 12000000

noncomputable section

namespace ClightPlusMemIAproof_malloc

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

@[rocq_alias ClightPlusMemIAproof_malloc.Ist]
def Ist (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(∃ mem_tgt : Mem.mem, ∃ mem_src : memUR,
    (MemI.v_mem ↦tgt (((mem_tgt : Mem.mem)↑) : Any.t.{0})) ∗
    ⌜sim_mem mem_src mem_tgt⌝ ∗
    own (clightmemGS.clightmem_name «Σ») (ULift.up mem_src : ClightMemRA) ∗
    ((uninit ((1 : Iris.Std.Qp) / 2) ∗
        genv_permissions_uncaptured genv genv Pos.P1 ∗
        (Vnullptr ≃[m_null] Vnullptr)) ∨ init))

variable (SpMem : specmap.{0} «Σ»)

noncomputable def malloc_mem (m : Mem.mem) (sz : ptrofs) : Mem.mem :=
  let m1 := (Mem.alloc m (-size_chunk Mptr) (Ptrofs.unsigned sz)).1
  Mem.storeMem m1 m.nextblock (-size_chunk Mptr)
    (encode_val Mptr (Vptrofs sz))

theorem malloc_header_valid_access (m : Mem.mem) (sz : ptrofs)
    (Hsz : 0 < Ptrofs.unsigned sz) :
    Mem.valid_access
      (Mem.alloc m (-size_chunk Mptr) (Ptrofs.unsigned sz)).1
      Mptr m.nextblock (-size_chunk Mptr) Writable := by
  unfold Mem.valid_access Mem.range_perm Mem.perm
  constructor
  · intro ofs Hlo Hhi
    simp only [Mem.alloc]
    unfold Mem.allocAccessMap
    rw [PMap.gss]
    unfold Mem.allocAccess Mem.perm_order'
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [if_pos]
    · exact perm_F_any Writable
    · exact ⟨Hlo, by
        have Hchunk : 0 < size_chunk Mptr := by
          simp [Mptr, Archi.ptr64, size_chunk]
        omega⟩
  · simp [align_chunk, Mptr, Archi.ptr64, size_chunk]

theorem malloc_store_eq (m : Mem.mem) (sz : ptrofs)
    (Hsz : 0 < Ptrofs.unsigned sz) :
    Mem.store Mptr
      (Mem.alloc m (-size_chunk Mptr) (Ptrofs.unsigned sz)).1
      m.nextblock (-size_chunk Mptr) (Vptrofs sz) =
        some (malloc_mem m sz) := by
  unfold Mem.store
  rw [if_pos (malloc_header_valid_access m sz Hsz)]
  rfl

theorem unsigned_to_int64 (sz : ptrofs) :
    Int64.unsigned (Ptrofs.to_int64 sz) = Ptrofs.unsigned sz := by
  unfold Ptrofs.to_int64
  apply Int64.unsigned_repr
  have H := Ptrofs.unsigned_range sz
  simp [Ptrofs.modulus, Ptrofs.wordsize, Int64.max_unsigned,
    wordMaxUnsigned, wordModulus, Archi.ptr64] at H ⊢
  omega

theorem malloc_header_encoding (sz : ptrofs) :
    encode_val Mptr (Vptrofs sz) =
      inj_bytes (encode_int (size_chunk_nat Mptr) (Ptrofs.unsigned sz)) := by
  simp only [Mptr, Archi.ptr64, if_true, Vptrofs, encode_val,
    size_chunk_nat, size_chunk, unsigned_to_int64]
  have H : (8 : _root_.Int).toNat = 8 := by decide
  rw [H]

theorem malloc_mem_contents_fresh (m : Mem.mem) (sz : ptrofs) :
    PMap.get m.nextblock (malloc_mem m sz).mem_contents =
      Mem.setN (encode_val Mptr (Vptrofs sz)) (-size_chunk Mptr)
        (ZMap.init memval.Undef) := by
  simp only [malloc_mem, Mem.storeMem, Mem.storeContents, Mem.alloc,
    Mem.allocContents]
  rw [PMap.gss, PMap.gss]

theorem malloc_mem_contents_old (m : Mem.mem) (sz : ptrofs)
    (b : block) (H : b ≠ m.nextblock) :
    PMap.get b (malloc_mem m sz).mem_contents =
      PMap.get b m.mem_contents := by
  simp only [malloc_mem, Mem.storeMem, Mem.storeContents, Mem.alloc,
    Mem.allocContents]
  rw [PMap.gso b m.nextblock _ _ H, PMap.gso b m.nextblock _ _ H]

theorem malloc_mem_access_fresh (m : Mem.mem) (sz : ptrofs) :
    PMap.get m.nextblock (malloc_mem m sz).mem_access =
      Mem.allocAccess (-size_chunk Mptr) (Ptrofs.unsigned sz) := by
  simp only [malloc_mem, Mem.storeMem, Mem.alloc, Mem.allocAccessMap]
  rw [PMap.gss]

theorem malloc_mem_access_old (m : Mem.mem) (sz : ptrofs)
    (b : block) (H : b ≠ m.nextblock) :
    PMap.get b (malloc_mem m sz).mem_access =
      PMap.get b m.mem_access := by
  simp only [malloc_mem, Mem.storeMem, Mem.alloc, Mem.allocAccessMap]
  rw [PMap.gso b m.nextblock _ _ H]

@[rocq_alias ClightPlusMemIAproof_malloc.simF_malloc]
theorem simF_malloc :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemA.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (Ist (genv := genv))
      (fid MemName.malloc) := by
  cStartMemIA
  irename: (Ist genv _) => IST
  letI hNormMaskTake :
      (X : Type 1) →
        HNormBool ((msk_scp MemA.scopes (msk_true («Σ» := «Σ»))) _ (subevent X (coreE.Take X)) ||
          SB.msk_default («Σ» := «Σ») _ (subevent X (coreE.Take X))) true := fun X =>
    { HNormBool_equal := by
        simp [msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq, subevent_ag_cris_eq] }
  letI hNormMaskAssume :
      (P : iProp «Σ») →
        HNormBool ((msk_scp MemA.scopes (msk_true («Σ» := «Σ»))) _ (subevent EventUnit.{0} (agE.Assume
          P)) ||
          SB.msk_default («Σ» := «Σ») _ (subevent EventUnit.{0} (agE.Assume P))) true := fun P =>
    { HNormBool_equal := by
        simp [msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq, subevent_ag_cris_eq] }
  cNormS
  iapply wsim_take_src_fspec
  iintro %sz
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold MemA.malloc_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨%Hst_src, %HPRE⟩
  rcases HPRE with ⟨Hvarg, Hszpos⟩
  rw [← Hst_src, Hvarg]
  simp only [Any.upcast_downcast]
  clear Hst_src Hvarg
  iunfold Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT⟩
  cNormT
  iapply wsim_tau_tgt
  cNormT
  unfold MemI.malloc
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
    have Hstore := malloc_store_eq mem_tgt sz Hszpos
    have Hconv := unsigned_to_int64 sz
    simp [Archi.ptr64, Vptrofs, Hconv]
    cNormT
    have Hvpt : Vlong (Ptrofs.to_int64 sz) = Vptrofs sz := by
      simp [Vptrofs, Archi.ptr64]
    rw [Hvpt]
    have Hnext : (Mem.alloc mem_tgt (-size_chunk Mptr)
        (Ptrofs.unsigned sz)).2 = mem_tgt.nextblock := rfl
    rw [Hnext, Hstore]
    cNormT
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
                _root_.Int.ofNat
                  (List.replicate (Ptrofs.unsigned sz).toNat
                    memval.Undef).length →
              p mem_tgt.nextblock ofs = Iris.Discrete.CMRA.unit := by
          intro ofs RANGE
          have Hcnt := SIM_CNT mem_tgt.nextblock ofs (by omega)
          cases Hcnt with
          | sim_empty => assumption
          | sim_cnt_readable =>
              have Hnone := mem_tgt.nextblock_noaccess mem_tgt.nextblock
                ofs Cur (by simp [Plt])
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
          cases Hconc
          simp_all [Pending, Shot]
        have Hupd := alloc_update
          (p := p) (a := a) (s := s) (c := c)
          (blk := mem_tgt.nextblock) (z := (0 : _root_.Int))
          (mvl := List.replicate (Ptrofs.unsigned sz).toNat memval.Undef)
          (tg := Dynamic) (qp := (1 : Iris.Std.Qp)) (qa := (1 : Iris.Std.Qp))
          (sz := Ptrofs.unsigned sz)
          (Qprange := le_rfl) (Qarange := le_rfl)
          (UP := UP) (UA := UA) (BS := BS) (BC := BC)
        let mem_src' : memUR :=
          (((● p • __points_to mem_tgt.nextblock 0
                (List.replicate (Ptrofs.unsigned sz).toNat memval.Undef) 1,
              ● a • __allocated_with mem_tgt.nextblock Dynamic 1),
            update s (some mem_tgt.nextblock)
              (some (Shot (Ptrofs.unsigned sz)))), c)
        let mem_post : memUR :=
          (((◯ __points_to mem_tgt.nextblock 0
                (List.replicate (Ptrofs.unsigned sz).toNat memval.Undef) 1,
              ◯ __allocated_with mem_tgt.nextblock Dynamic 1),
            __has_size (some mem_tgt.nextblock) (Ptrofs.unsigned sz)),
              Iris.Discrete.CMRA.unit)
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
        iexists (((Vptr mem_tgt.nextblock Ptrofs.zero : val)↑) : Any.t.{0})
        cNormS
        iapply wsim_choose_src
        iexists (((Vptr mem_tgt.nextblock Ptrofs.zero : val)↑) : Any.t.{0})
        cNormS
        iapply wsim_guarantee_src
        isplitl [MEM_POST]
        · simp only [MemA.malloc_spec, fspec_simple, fspec_mk]
          isplitl []
          · ipure_intro
            trivial
          · have Hszmax :
                Ptrofs.unsigned sz ≤ Ptrofs.max_unsigned := by
              have H := Ptrofs.unsigned_range sz
              unfold Ptrofs.modulus at H
              unfold Ptrofs.max_unsigned wordMaxUnsigned
              omega
            let m : metadata :=
              { blk := some mem_tgt.nextblock
                sz := Ptrofs.unsigned sz
                SZPOS := fun _ => Hszpos }
            iexists m
            iexists (Vptr mem_tgt.nextblock Ptrofs.zero)
            isplitl []
            · ipure_intro
              exact ⟨rfl, rfl⟩
            · have HpostSplit :
                  (ULift.up mem_post : ClightMemRA) =
                    ((ULift.up (_points_to mem_tgt.nextblock 0
                        (List.replicate (Ptrofs.unsigned sz).toNat
                          memval.Undef) 1) : ClightMemRA) •
                      ULift.up (_allocated_with mem_tgt.nextblock Dynamic 1)) •
                      ULift.up (_has_size (some mem_tgt.nextblock)
                        (Ptrofs.unsigned sz)) := by
                  apply ULift.ext
                  exact mem_split mem_tgt.nextblock 0
                    (List.replicate (Ptrofs.unsigned sz).toNat
                      memval.Undef) 1 Dynamic 1 (Ptrofs.unsigned sz)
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
              ihave SZ_DUP := _has_size_dup (some mem_tgt.nextblock)
                (Ptrofs.unsigned sz) $$ SZ_POST
              icases SZ_DUP with ⟨SZ_POINT, SZ_POST⟩
              ihave SZ_DUP := _has_size_dup (some mem_tgt.nextblock)
                (Ptrofs.unsigned sz) $$ SZ_POST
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
                      exact ⟨rfl, rfl, Hszmax⟩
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
                    exact ⟨rfl, rfl, Hszmax⟩
        · have Hsim_mem' :
              sim_mem mem_src' (malloc_mem mem_tgt sz) := by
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
                rw [malloc_mem_access_fresh, malloc_mem_contents_fresh,
                  Hp, Iris.Discrete.CMRA.unit_left_id]
                have Hlen :
                    _root_.Int.ofNat
                        (List.replicate (Ptrofs.unsigned sz).toNat
                          memval.Undef).length = Ptrofs.unsigned sz := by
                  simp only [List.length_replicate,
                    Int.ofNat_eq_natCast]
                  exact Int.toNat_of_nonneg
                    (Ptrofs.unsigned_range sz).1
                have Houtside :
                    ofs ≥ -size_chunk Mptr +
                      _root_.Int.ofNat
                        (encode_val Mptr (Vptrofs sz)).length := by
                  rw [encode_val_length, ← size_chunk_conv]
                  omega
                rw [Mem.setN_outside
                  (encode_val Mptr (Vptrofs sz))
                  (ZMap.init memval.Undef) (-size_chunk Mptr) ofs
                  (Or.inr Houtside), ZMap.gi]
                by_cases Hin : ofs < Ptrofs.unsigned sz
                · unfold __points_to
                  rw [if_pos]
                  · have Hidx : ofs.toNat <
                        (Ptrofs.unsigned sz).toNat :=
                      (Int.toNat_lt_toNat
                        Hszpos).mpr Hin
                    simp only [sub_zero]
                    rw [repeat_nth_some memval.Undef
                      (Ptrofs.unsigned sz).toNat ofs.toNat Hidx]
                    apply sim_cnt.sim_cnt_readable (p := Freeable)
                    · rfl
                    · simp [Q1]
                    · have Hlo : -size_chunk Mptr ≤ ofs := by
                        have Hchunk := size_chunk_pos Mptr
                        omega
                      simp [Mem.allocAccess, Hlo, Hin]
                    · exact perm_F_any Readable
                    · intro _
                      exact perm_F_any Writable
                  · refine ⟨rfl, Hofs, ?_⟩
                    rw [zero_add, Hlen]
                    exact Hin
                · have Hrange : ¬((0 : _root_.Int) ≤ ofs ∧
                      ofs < 0 + _root_.Int.ofNat
                        (List.replicate (Ptrofs.unsigned sz).toNat
                          memval.Undef).length) := by
                    rw [zero_add, Hlen]
                    exact fun H => Hin H.2
                  rw [points_to_outbound mem_tgt.nextblock 0
                    (List.replicate (Ptrofs.unsigned sz).toNat
                      memval.Undef) 1 ofs Hrange]
                  exact sim_cnt.sim_empty _ _ _ rfl
              · rw [points_to_diff_blk mem_tgt.nextblock b 0
                    (List.replicate (Ptrofs.unsigned sz).toNat
                      memval.Undef) 1 ofs (Ne.symm hb)]
                rw [Iris.Discrete.CMRA.unit_right_id]
                rw [malloc_mem_access_old mem_tgt sz b hb,
                  malloc_mem_contents_old mem_tgt sz b hb]
                exact SIM_CNT0
            · intro ob
              cases ob with
              | none => exact SIM_CONC none
              | some b =>
                  change sim_concrete (c (some b))
                    (PTree.get b mem_tgt.mem_concrete)
                  exact SIM_CONC (some b)
            · intro ob
              cases ob with
              | none => exact SIM_ALLOC none
              | some b =>
                  by_cases hb : b = mem_tgt.nextblock
                  · subst b
                    simp only
                    rw [discreteFunLookupOp, UA, Iris.Discrete.CMRA.unit_left_id,
                      update_same_blk, malloc_mem_access_fresh,
                      malloc_mem_contents_fresh]
                    unfold __allocated_with
                    rw [if_pos rfl]
                    refine ⟨?_, ?_, ?_⟩
                    · apply sim_allocated.sim_allocated_nonempty
                        (q := (1 : Iris.Std.Qp)) (tag := Dynamic)
                        (sz := Ptrofs.unsigned sz)
                        (init := -size_chunk Mptr) (minp := Freeable)
                      · rfl
                      · rfl
                      · intro _
                        constructor
                        · rw [← encode_val_length Mptr (Vptrofs sz),
                            Mem.getN_setN_same]
                          rw [encode_val_length]
                          exact malloc_header_encoding sz
                        · rfl
                      · intro H
                        contradiction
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
                      change Ple mem_tgt.nextblock.succ
                        mem_tgt.nextblock at Hfresh
                      simp [Ple, Pos.succ_toNat] at Hfresh
                      omega
                    · simp [Shot]
                  · have HOLD := SIM_ALLOC (some b)
                    simp only
                    rw [discreteFunLookupOp,
                      allocated_with_diff_blk mem_tgt.nextblock b Dynamic 1
                        (Ne.symm hb), Iris.Discrete.CMRA.unit_right_id]
                    rw [update_diff_blk s (some mem_tgt.nextblock) (some b)
                      (some (Shot (Ptrofs.unsigned sz))) (by
                        intro H
                        exact (Ne.symm hb) (Option.some.inj H))]
                    rw [malloc_mem_access_old mem_tgt sz b hb,
                      malloc_mem_contents_old mem_tgt sz b hb]
                    refine ⟨HOLD.1, ?_, HOLD.2.2⟩
                    intro Hfresh
                    apply HOLD.2.1
                    change Ple mem_tgt.nextblock.succ b at Hfresh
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
                exact ⟨Iris.Discrete.DFrac.own (1 : Iris.Std.Qp), Agree.toAgree Dynamic, rfl⟩
              · rw [points_to_diff_blk mem_tgt.nextblock b 0
                    (List.replicate (Ptrofs.unsigned sz).toNat
                      memval.Undef) 1 ofs (Ne.symm hb),
                  Iris.Discrete.CMRA.unit_right_id] at PRES
                rw [allocated_with_diff_blk mem_tgt.nextblock b Dynamic 1
                    (Ne.symm hb), Iris.Discrete.CMRA.unit_right_id]
                rw [update_diff_blk s (some mem_tgt.nextblock) (some b)
                  (some (Shot (Ptrofs.unsigned sz))) (by
                    intro H
                    exact (Ne.symm hb) (Option.some.inj H))] at SRES
                exact SIM_CA b ofs q mv sz0 RANGE PRES SRES
          cNormS
          iapply wsim_ret
          iunfold ist_with_eq
          isplitl []
          · ipure_intro
            rfl
          · iunfold Ist
            iexists (malloc_mem mem_tgt sz)
            iexists mem_src'
            isplitl [MEM]
            · iexact MEM
            · isplitl []
              · ipure_intro
                exact Hsim_mem'
              · isplitl [MEMOWN]
                · iexact MEMOWN
                · iexact INIT

end ClightPlusMemIAproof_malloc

end

end ClightPlus
