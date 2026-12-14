/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
public import ClightPlus.Mem.IA.ClightPlusMemIAproofFree
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import ClightPlus.Mem.ClightPlusMemRAUpdate
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # U/N heap-free memory proof

Lean port of `mem/UN/ClightPlusMemUNproof_free.v`.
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
set_option maxHeartbeats 16000000

noncomputable section

namespace ClightPlusMemUNproof_free

open ClightPlusMemIAproof_free

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

variable (SpMem : specmap.{0} «Σ»)

@[rocq_alias ClightPlusMemUNproof_free.simF_free]
theorem simF_free :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (MemUNProof.Ist (genv := genv))
      (fid MemName.free) := by
  cStartMemUNFunSim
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
  iunfold MemA.free_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨%Hst_src, ASM⟩
  icases ASM as (m mvs vaddr) ⟨%HPRE, P, A⟩
  rcases HPRE with ⟨Hvarg, LEN⟩
  rw [← Hst_src, Hvarg]
  simp only [Any.upcast_downcast]
  ihave %Hnotnull := point_notnull vaddr m 1 mvs $$ P
  iunfold MemUNProof.Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEMS, MEM, %Hsim_mem, MEMOWN, INIT⟩
  unfold MemN.free MemI.free_mode FailureMode.cget
  simp only [FailureMode.unwrap_N]
  cNormS
  cNormT
  iapply wsim_tau_tgt
  cNormS
  cNormT
  unfold MemI.free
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
      cases Hblk : m.blk with
      | none =>
          iunfold points_to in P
          ieval (rewrite [Seal.sealing_eq]) in P
          ieval (simp [Hblk]) in P
          icases P with %Hfalse
          contradiction
      | some b =>
          iunfold is_alive in A
          ieval (rewrite [Seal.sealing_eq]) in A
          iunfold has_offset in A
          ieval (simp [Hblk]) in A
          icases A with ⟨ALLOC_ASM, OFF_A⟩
          iunfold points_to in P
          ieval (rewrite [Seal.sealing_eq]) in P
          ieval (simp [Hblk]) in P
          icases P as (ofs) ⟨CNT_ASM, OFF_P, %R⟩
          ihave %Hofs := _has_offset_unique vaddr m Ptrofs.zero ofs $$
            [OFF_A OFF_P]
          · isplitl [OFF_A]
            · iexact OFF_A
            · iexact OFF_P
          subst ofs
          iunfold _has_offset in OFF_A OFF_P
          ieval (rewrite [Seal.sealing_eq]) in OFF_A OFF_P
          icases OFF_A with ⟨SZ_A, OFF_A⟩
          icases OFF_P with ⟨SZ_P, OFF_P⟩
          cases Hsim_mem with
          | sim_mem_intro _ p a s c SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
            ihave %HvalidAlloc := own_valid_2
              (clightmemGS.clightmem_name «Σ»)
              (ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA)
              (ULift.up (_allocated_with b Dynamic 1) : ClightMemRA)
              $$ [MEMOWN ALLOC_ASM]
            · isplitl [MEMOWN]
              · iexact MEMOWN
              · iexact ALLOC_ASM
            ihave %HvalidSize := own_valid_2
              (clightmemGS.clightmem_name «Σ»)
              (ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA)
              (ULift.up (_has_size m.blk m.sz) : ClightMemRA)
              $$ [MEMOWN SZ_P]
            · isplitl [MEMOWN]
              · iexact MEMOWN
              · iexact SZ_P
            have HvalidSize' : Valid
                (op (α := memUR) (((● p, ● a), s), c)
                  (_has_size (some b) m.sz)) := by
              simpa [Hblk] using! HvalidSize
            have HALLOC :
                a b = some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) Dynamic) := by
              let x : memUR := (((● p, ● a), s), c)
              let y : memUR := _allocated_with b Dynamic 1
              have HvalidAlloc' : Valid
                  (op (α := memUR) x y) := HvalidAlloc
              dsimp [x, y] at HvalidAlloc'
              unfold _allocated_with at HvalidAlloc'
              change memValid (op (α := memUR)
                (((● p, ● a), s), c)
                ((((Iris.Discrete.CMRA.unit : _pointstoRA),
                   Iris.Discrete.Auth.frag (__allocated_with b Dynamic 1)),
                  (Iris.Discrete.CMRA.unit : _blocksizeRA)),
                 (Iris.Discrete.CMRA.unit : _blockaddressRA))) at HvalidAlloc'
              change memValid
                ((((● p) • (Iris.Discrete.CMRA.unit : _pointstoRA),
                   (● a) • Iris.Discrete.Auth.frag (__allocated_with b Dynamic 1)),
                  s • (Iris.Discrete.CMRA.unit : _blocksizeRA)),
                 c • (Iris.Discrete.CMRA.unit : _blockaddressRA)) at HvalidAlloc'
              have Hboth := Iris.Discrete.Auth.both_valid_discrete.mp
                HvalidAlloc'.1.1.1.2
              have Hinc := discreteFunIncludedSpec1
                (__allocated_with b Dynamic 1) a b Hboth.1
              have Hfrag : __allocated_with b Dynamic 1 b =
                  some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) Dynamic) := by
                simp [__allocated_with]
              rw [Hfrag] at Hinc
              exact one_frac_agree Dynamic (a b) (Hboth.2 b) Hinc
            have HSIZE_OR :
                s (some b) = some (Shot m.sz) ∨
                  s (some b) =
                    (Iris.Discrete.CMRA.unit : Option (oneshotR _root_.Int)) := by
              let x : memUR := (((● p, ● a), s), c)
              let y : memUR := _has_size (some b) m.sz
              have HvalidSize'' : Valid
                  (op (α := memUR) x y) := HvalidSize'
              dsimp [x, y] at HvalidSize''
              unfold _has_size at HvalidSize''
              change memValid (op (α := memUR)
                (((● p, ● a), s), c)
                ((((Iris.Discrete.CMRA.unit : _pointstoRA),
                   (Iris.Discrete.CMRA.unit : _allocatedRA)),
                  __has_size (some b) m.sz),
                 (Iris.Discrete.CMRA.unit : _blockaddressRA))) at HvalidSize''
              change memValid
                ((((● p) • (Iris.Discrete.CMRA.unit : _pointstoRA),
                   (● a) • (Iris.Discrete.CMRA.unit : _allocatedRA)),
                  s • __has_size (some b) m.sz),
                 c • (Iris.Discrete.CMRA.unit : _blockaddressRA)) at HvalidSize''
              have HsizeValid :
                  ✓ (s (some b) • some (Shot m.sz)) := by
                simpa [__has_size] using HvalidSize''.1.1.2 (some b)
              exact oneshot_valid_eq (s (some b)) m.sz HsizeValid
            have HSIZE : s (some b) = some (Shot m.sz) := by
              rcases HSIZE_OR with HSIZE | HSIZE
              · exact HSIZE
              · exact ((SIM_ALLOC (some b)).2.2 HSIZE).elim
            have Hszpos : 0 < m.sz := m.SZPOS (by simp [Hblk])
            have SIM_ALLOC_b := (SIM_ALLOC (some b)).1
            cases SIM_ALLOC_b with
            | sim_allocated_empty RES =>
                simp_all
            | sim_allocated_nonempty q tag size init minp
                RES SRES DYNAMIC COMMON Qwf Qnonempty Qfree
                PERMinrange PERMoutrange =>
              have Hfrac := RES.symm.trans HALLOC
              have Hmk := Option.some.inj Hfrac
              have Hq : q = (1 : Iris.Std.Qp) :=
                Iris.Discrete.DFrac.own.inj (congrArg Prod.fst Hmk)
              have Htag : tag = Dynamic :=
                Agree.toAgree_inj (congrArg Prod.snd Hmk)
              have Hshot := Option.some.inj (SRES.symm.trans HSIZE)
              have Hsize : size = m.sz :=
                Agree.toAgree_inj (Csum.inr.inj Hshot)
              subst q
              subst tag
              subst size
              have HD := DYNAMIC rfl
              have Hinit : init = -size_chunk Mptr := HD.2
              have Hminp : minp = Freeable := Qfree rfl
              subst init
              subst minp
              have Hrange : Mem.range_perm mem_tgt b (-size_chunk Mptr)
                  m.sz Cur Freeable := by
                intro ofs Hlo Hhi
                obtain ⟨perm, HPERM, Horder⟩ :=
                  PERMinrange ofs ⟨Hlo, Hhi⟩
                unfold Mem.perm Mem.perm_order'
                rw [HPERM]
                exact Horder
              have HvalidPointer :
                  Mem.valid_pointer mem_tgt b
                    (Ptrofs.unsigned Ptrofs.zero) = true := by
                have Hzero : Ptrofs.unsigned Ptrofs.zero = 0 := by
                  rw [Ptrofs.zero]
                  apply Ptrofs.unsigned_repr
                  constructor
                  · omega
                  · have Hmod := wordModulus_pos Ptrofs.wordsize
                    unfold Ptrofs.max_unsigned wordMaxUnsigned
                    omega
                rw [Hzero]
                apply (Mem.valid_pointer_nonempty_perm mem_tgt b 0).mpr
                apply Mem.perm_implies mem_tgt b 0 Cur Freeable Nonempty
                · apply Hrange
                  · have Hchunk := size_chunk_pos Mptr
                    omega
                  · exact Hszpos
                · exact perm_any_N Freeable
              ihave %HaddrFacts : iprop(⌜Mem.to_ptr vaddr mem_tgt =
                    some (Vptr b Ptrofs.zero) ∧
                  m.sz ≤ Ptrofs.max_unsigned⌝) $$ [MEMOWN OFF_A]
              · cases vaddr with
                | Vundef =>
                    ieval (simp) in OFF_A
                    icases OFF_A with %Hfalse
                    contradiction
                | Vint i =>
                    ieval (simp [Archi.ptr64]) in OFF_A
                    icases OFF_A with %Hfalse
                    contradiction
                | Vlong i =>
                    ieval (simp [Archi.ptr64, Hblk]) in OFF_A
                    icases OFF_A as (base) ⟨BASE, %HOFF⟩
                    ihave %HvalidBase := own_valid_2
                      (clightmemGS.clightmem_name «Σ»)
                      (ULift.up ((((● p, ● a), s), c) : memUR) :
                        ClightMemRA)
                      (ULift.up (_has_base (some b) base) : ClightMemRA)
                      $$ [MEMOWN BASE]
                    · isplitl [MEMOWN]
                      · iexact MEMOWN
                      · iexact BASE
                    ipure_intro
                    have Hi : i ≠ Int64.zero := by
                      intro Hi
                      subst i
                      apply Hnotnull
                      simp [Vnullptr, Archi.ptr64]
                    have Hieq : Int64.eq i Int64.zero = false := by
                      unfold Int64.eq wordEq
                      simp only [decide_eq_false_iff_not]
                      intro Heq
                      apply Hi
                      exact word_ext i Int64.zero Heq
                    have Hbound : Ptrofs.unsigned base +
                        Ptrofs.unsigned Ptrofs.zero ≤
                          Ptrofs.max_unsigned := by
                      have Hbase := Ptrofs.unsigned_range base
                      have Hzero := Ptrofs.unsigned_range Ptrofs.zero
                      omega
                    have Haddr := ptr_arith i base Ptrofs.zero HOFF.1
                      Hbound
                    have Hconc := base_captured p a s c mem_tgt SIM_CONC
                      b base HvalidBase
                    have Hto := to_ptr_long_valid mem_tgt b base
                      Ptrofs.zero i Hieq Hconc Haddr.symm HvalidPointer
                    have Hszmax : m.sz ≤ Ptrofs.max_unsigned := by
                      have Hbase := (Ptrofs.unsigned_range base).1
                      omega
                    exact ⟨Hto, Hszmax⟩
                | Vfloat f =>
                    ieval (simp) in OFF_A
                    icases OFF_A with %Hfalse
                    contradiction
                | Vsingle f =>
                    ieval (simp) in OFF_A
                    icases OFF_A with %Hfalse
                    contradiction
                | Vptr b' o =>
                    ieval (simp [Hblk]) in OFF_A
                    icases OFF_A with %HOFF
                    have Hb : b' = b := HOFF.1
                    have Ho : o = Ptrofs.zero := HOFF.2.1.symm
                    subst b'
                    subst o
                    ipure_intro
                    exact ⟨rfl, HOFF.2.2⟩
              rcases HaddrFacts with ⟨HtoPtr, Hszmax⟩
              have HvalidHeader :
                  Mem.valid_access mem_tgt Mptr b (-size_chunk Mptr)
                    Readable := by
                constructor
                · intro ofs Hlo Hhi
                  apply Mem.perm_implies mem_tgt b ofs Cur Freeable
                    Readable
                  · apply Hrange ofs Hlo
                    have Hchunk := size_chunk_pos Mptr
                    omega
                  · exact perm_F_any Readable
                · simp [align_chunk, Mptr, Archi.ptr64, size_chunk]
              have Hload := dynamic_header_load mem_tgt b m.sz
                HvalidHeader HD.1 (by omega) Hszmax
              have Hfree : Mem.free mem_tgt b (-size_chunk Mptr) m.sz =
                  some (Mem.unchecked_free mem_tgt b (-size_chunk Mptr)
                    m.sz) := by
                simp [Mem.free, Hrange]
              have Hbase : Ptrofs.unsigned Ptrofs.zero = 0 := by
                rw [Ptrofs.zero]
                apply Ptrofs.unsigned_repr
                constructor
                · omega
                · have Hmod := wordModulus_pos Ptrofs.wordsize
                  unfold Ptrofs.max_unsigned wordMaxUnsigned
                  omega
              ihave %HvalidCnt := own_valid_2
                (clightmemGS.clightmem_name «Σ»)
                (ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA)
                (ULift.up (_points_to b (Ptrofs.unsigned Ptrofs.zero)
                  mvs 1) : ClightMemRA) $$ [MEMOWN CNT_ASM]
              · isplitl [MEMOWN]
                · iexact MEMOWN
                · iexact CNT_ASM
              have UP : ∀ ofs0 : _root_.Int,
                  Ptrofs.unsigned Ptrofs.zero ≤ ofs0 ∧
                      ofs0 < Ptrofs.unsigned Ptrofs.zero +
                        _root_.Int.ofNat mvs.length →
                    p b ofs0 = __points_to b
                      (Ptrofs.unsigned Ptrofs.zero) mvs 1 b ofs0 := by
                intro ofs0 RANGE
                let x : memUR := (((● p, ● a), s), c)
                let y : memUR :=
                  _points_to b (Ptrofs.unsigned Ptrofs.zero) mvs 1
                have HvalidCnt' : Valid
                    (op (α := memUR) x y) := HvalidCnt
                dsimp [x, y] at HvalidCnt'
                unfold _points_to at HvalidCnt'
                change memValid (op (α := memUR)
                  (((● p, ● a), s), c)
                  (((Iris.Discrete.Auth.frag
                      (__points_to b (Ptrofs.unsigned Ptrofs.zero) mvs 1),
                     (Iris.Discrete.CMRA.unit : _allocatedRA)),
                    (Iris.Discrete.CMRA.unit : _blocksizeRA)),
                   (Iris.Discrete.CMRA.unit : _blockaddressRA))) at HvalidCnt'
                change memValid
                  ((((● p) • Iris.Discrete.Auth.frag
                        (__points_to b (Ptrofs.unsigned Ptrofs.zero) mvs 1),
                     (● a) • (Iris.Discrete.CMRA.unit : _allocatedRA)),
                    s • (Iris.Discrete.CMRA.unit : _blocksizeRA)),
                   c • (Iris.Discrete.CMRA.unit : _blockaddressRA)) at HvalidCnt'
                have Hraw := HvalidCnt'.1
                have HPauth := Hraw.1.1.1
                have Hboth := Iris.Discrete.Auth.both_valid_discrete.mp HPauth
                have Hincb := discreteFunIncludedSpec1
                  (__points_to b (Ptrofs.unsigned Ptrofs.zero) mvs 1)
                  p b Hboth.1
                have Hinc := discreteFunIncludedSpec1
                  (__points_to b (Ptrofs.unsigned Ptrofs.zero) mvs 1 b)
                  (p b) ofs0 Hincb
                have Hhi : ofs0 < Ptrofs.unsigned Ptrofs.zero +
                    (mvs.length : _root_.Int) := RANGE.2
                have Hidx : _root_.Int.toNat
                    (ofs0 - Ptrofs.unsigned Ptrofs.zero) < mvs.length := by
                  rw [_root_.Int.toNat_lt (by omega)]
                  omega
                obtain ⟨mv, Hmv⟩ : ∃ mv,
                    mvs[_root_.Int.toNat
                      (ofs0 - Ptrofs.unsigned Ptrofs.zero)]? = some mv := by
                  cases Hmv : mvs[_root_.Int.toNat
                      (ofs0 - Ptrofs.unsigned Ptrofs.zero)]? with
                  | none =>
                      exact False.elim
                        (Nat.not_le_of_lt Hidx
                          (List.getElem?_eq_none_iff.mp Hmv))
                  | some mv => exact ⟨mv, rfl⟩
                have Hfrag :
                    __points_to b (Ptrofs.unsigned Ptrofs.zero) mvs 1
                        b ofs0 =
                      some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) mv) := by
                  rw [__points_to, if_pos ⟨rfl, RANGE⟩, Hmv]
                rw [Hfrag] at Hinc
                exact (one_frac_agree mv (p b ofs0)
                  (Hboth.2 b ofs0) Hinc).trans Hfrag.symm
              let p' : __pointstoRA := update p b (fun ofs0 =>
                if Ptrofs.unsigned Ptrofs.zero ≤ ofs0 ∧
                    ofs0 < Ptrofs.unsigned Ptrofs.zero +
                      _root_.Int.ofNat mvs.length then Iris.Discrete.CMRA.unit
                else p b ofs0)
              let a' : __allocatedRA := update a b Iris.Discrete.CMRA.unit
              let mem_pre : memUR :=
                (((((● p) • Iris.Discrete.Auth.frag
                      (__points_to b (Ptrofs.unsigned Ptrofs.zero) mvs 1),
                    (● a) • Iris.Discrete.Auth.frag
                      (__allocated_with b Dynamic 1)), s), c) : memUR)
              let mem_src' : memUR := (((● p', ● a'), s), c)
              have Hupd := free_update p a s c b
                (Ptrofs.unsigned Ptrofs.zero) mvs Dynamic
                (1 : Iris.Std.Qp) (1 : Iris.Std.Qp) UP HALLOC
              have Hupd' : Iris.Discrete.Update (α := memUR) mem_pre mem_src' := by
                simpa [mem_pre, mem_src', p', a'] using Hupd
              ihave MEMALL : own (clightmemGS.clightmem_name «Σ»)
                  (((ULift.up ((((● p, ● a), s), c) : memUR) :
                      ClightMemRA) •
                    ULift.up (_points_to b (Ptrofs.unsigned Ptrofs.zero)
                      mvs 1)) •
                    ULift.up (_allocated_with b Dynamic 1))
                  $$ [MEMOWN CNT_ASM ALLOC_ASM]
              · ieval (rewrite [own_op, own_op])
                isplitl [MEMOWN CNT_ASM]
                · isplitl [MEMOWN]
                  · iexact MEMOWN
                  · iexact CNT_ASM
                · iexact ALLOC_ASM
              have Hop : ∀ (_p _p' : _pointstoRA)
                  (_a _a' : _allocatedRA) (_s _s' : _blocksizeRA)
                  (_c _c' : _blockaddressRA),
                  op (α := memUR)
                      (((_p, _a), _s), _c) (((_p', _a'), _s'), _c') =
                    (((_p • _p', _a • _a'), _s • _s'), _c • _c') := by
                intros
                rfl
              have Hpre :
                  (((ULift.up ((((● p, ● a), s), c) : memUR) :
                        ClightMemRA) •
                      (ULift.up (_points_to b
                        (Ptrofs.unsigned Ptrofs.zero) mvs 1) :
                        ClightMemRA)) •
                    (ULift.up (_allocated_with b Dynamic 1) :
                      ClightMemRA)) =
                      (ULift.up mem_pre : ClightMemRA) := by
                apply ULift.ext
                change op (α := memUR)
                  (op (α := memUR)
                    (((● p, ● a), s), c)
                    (_points_to b (Ptrofs.unsigned Ptrofs.zero) mvs 1))
                  (_allocated_with b Dynamic 1) = mem_pre
                unfold _points_to _allocated_with mem_pre
                rw [Hop, Hop]
                simp only [Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]
              ieval (rewrite [Hpre]) in MEMALL
              have HupdLift :
                  (ULift.up mem_pre : ClightMemRA) ~~>₀
                    (ULift.up mem_src' : ClightMemRA) := by
                exact ulift_update Hupd'
              imod (own_update (clightmemGS.clightmem_name «Σ»)
                HupdLift) $$ MEMALL with MEMOWN
              have Hsim_mem' : sim_mem mem_src'
                  (Mem.unchecked_free mem_tgt b (-size_chunk Mptr)
                    m.sz) := by
                unfold mem_src'
                constructor
                · intro b0 ofs0 Hofs0
                  unfold p'
                  by_cases Hb : b0 = b
                  · subst b0
                    rw [update_same_blk]
                    simp only [Mem.unchecked_free]
                    unfold Mem.freeAccessMap
                    rw [PMap.gss]
                    unfold Mem.freeAccessAt
                    have Hcond :
                        (Ptrofs.unsigned Ptrofs.zero ≤ ofs0 ∧
                            ofs0 < Ptrofs.unsigned Ptrofs.zero +
                              _root_.Int.ofNat mvs.length) ↔
                          (0 ≤ ofs0 ∧ ofs0 < m.sz) := by
                      rw [Hbase, LEN]
                      simp
                    by_cases Hin : 0 ≤ ofs0 ∧ ofs0 < m.sz
                    · rw [if_pos (Hcond.mpr Hin)]
                      have Hphysical :
                          -size_chunk Mptr ≤ ofs0 ∧ ofs0 < m.sz := by
                        constructor
                        · have Hchunk := size_chunk_pos Mptr
                          omega
                        · exact Hin.2
                      simp [Mem.inInterval, Hphysical]
                      exact sim_cnt.sim_empty _ _ _ rfl
                    · rw [if_neg (fun H => Hin (Hcond.mp H))]
                      have Hphysical :
                          ¬(-size_chunk Mptr ≤ ofs0 ∧ ofs0 < m.sz) := by
                        intro H
                        exact Hin ⟨Hofs0, H.2⟩
                      simp [Mem.inInterval, Hphysical]
                      exact SIM_CNT b ofs0 Hofs0
                  · rw [update_diff_blk p b b0 _ (Ne.symm Hb)]
                    simp only [Mem.unchecked_free]
                    unfold Mem.freeAccessMap
                    rw [PMap.gso b0 b
                      (Mem.freeAccessAt mem_tgt b (-size_chunk Mptr) m.sz)
                      mem_tgt.mem_access Hb]
                    exact SIM_CNT b0 ofs0 Hofs0
                · intro ob
                  simpa only [Mem.unchecked_free] using SIM_CONC ob
                · intro ob
                  unfold a'
                  cases ob with
                  | none => exact SIM_ALLOC none
                  | some b0 =>
                      simp only
                      by_cases Hb : b0 = b
                      · subst b0
                        rw [update_same_blk]
                        refine ⟨sim_allocated.sim_allocated_empty
                          (res := Iris.Discrete.CMRA.unit)
                          (sres := s (some b))
                          (perm := PMap.get b
                            (Mem.unchecked_free mem_tgt b
                              (-size_chunk Mptr) m.sz).mem_access)
                          (cnt := PMap.get b
                            (Mem.unchecked_free mem_tgt b
                              (-size_chunk Mptr) m.sz).mem_contents)
                          rfl, ?_⟩
                        simpa only [Mem.unchecked_free] using
                          (SIM_ALLOC (some b)).2
                      · rw [update_diff_blk a b b0 Iris.Discrete.CMRA.unit (Ne.symm Hb)]
                        simpa only [Mem.unchecked_free, Mem.freeAccessMap,
                          PMap.gso b0 b
                            (Mem.freeAccessAt mem_tgt b
                              (-size_chunk Mptr) m.sz)
                            mem_tgt.mem_access Hb] using
                          SIM_ALLOC (some b0)
                · intro b0 ofs0 q mv sz RANGE PRES SRES0
                  unfold p' at PRES
                  unfold a'
                  by_cases Hb : b0 = b
                  · subst b0
                    have Hshot := Option.some.inj
                      (HSIZE.symm.trans SRES0)
                    have Hsz : m.sz = sz :=
                      Agree.toAgree_inj (Csum.inr.inj Hshot)
                    rw [update_same_blk] at PRES
                    rw [if_pos] at PRES
                    · cases PRES
                    · rw [Hbase, LEN, Hsz]
                      simpa using RANGE
                  · rw [update_diff_blk p b b0 _ (Ne.symm Hb)] at PRES
                    rw [update_diff_blk a b b0 Iris.Discrete.CMRA.unit (Ne.symm Hb)]
                    exact SIM_CA b0 ofs0 q mv sz RANGE PRES SRES0
              cases vaddr with
              | Vundef =>
                  ieval (simp) in OFF_A
                  icases OFF_A with %Hfalse
                  contradiction
              | Vint i =>
                  ieval (simp [Archi.ptr64]) in OFF_A
                  icases OFF_A with %Hfalse
                  contradiction
              | Vfloat f =>
                  ieval (simp) in OFF_A
                  icases OFF_A with %Hfalse
                  contradiction
              | Vsingle f =>
                  ieval (simp) in OFF_A
                  icases OFF_A with %Hfalse
                  contradiction
              | Vlong i =>
                  have Hieq : Int64.eq i Int64.zero = false := by
                    simpa [Archi.ptr64] using
                      free_isnull_false (Vlong i) Hnotnull
                  simp only [Archi.ptr64, Hieq] at ⊢
                  cNormS
                  cNormT
                  simp only [HtoPtr] at ⊢
                  cNormS
                  cNormT
                  have Hload' : Mem.load Mptr mem_tgt b
                      (Ptrofs.unsigned Ptrofs.zero - size_chunk Mptr) =
                        some (Vlong (Int64.repr m.sz)) := by
                    simpa [Hbase] using Hload
                  simp only [Hload'] at ⊢
                  cNormS
                  cNormT
                  have Hrepr : Int64.unsigned (Int64.repr m.sz) = m.sz := by
                    apply Int64.unsigned_repr
                    constructor
                    · omega
                    · simpa [Int64.max_unsigned, Ptrofs.max_unsigned,
                        Ptrofs.wordsize, wordMaxUnsigned, Archi.ptr64] using Hszmax
                  have Hzlt : Coqlib.proj_sumbool
                      (Coqlib.zlt 0 m.sz) = true := by
                    cases Hdec : Coqlib.zlt 0 m.sz with
                    | isTrue H => rfl
                    | isFalse H => exact False.elim (H Hszpos)
                  have Hcond : Coqlib.proj_sumbool
                      (Coqlib.zlt 0
                        (match Archi.ptr64,
                            Vlong (Int64.repr m.sz) with
                        | true, Vlong i => Int64.unsigned i
                        | false, Vint i => Int.unsigned i
                        | _, _ => -1)) = true := by
                    rw [Archi.ptr64]
                    simp only
                    rw [Hrepr]
                    exact Hzlt
                  letI hNormPositiveS : CProgNormS
                      (SModTr.trans (Γ := Γ) (β := β)
                        SpMem
                        (if Coqlib.proj_sumbool
                            (Coqlib.zlt 0
                              (match Archi.ptr64,
                                  Vlong (Int64.repr m.sz) with
                              | true, Vlong i => Int64.unsigned i
                              | false, Vint i => Int.unsigned i
                              | _, _ => -1)) = true
                          then
                            mem' <- (Mem.free mem_tgt b
                              (Ptrofs.unsigned Ptrofs.zero -
                                size_chunk Mptr)
                              (Ptrofs.unsigned Ptrofs.zero +
                                Int64.unsigned (Int64.repr m.sz))!) ;;
                            cput MemI.v_mem mem' ;;; Ret Vundef
                          else FailureMode.fail .N))
                      (SModTr.trans (Γ := Γ) (β := β)
                        SpMem
                        (mem' <- (Mem.free mem_tgt b
                            (Ptrofs.unsigned Ptrofs.zero - size_chunk Mptr)
                            (Ptrofs.unsigned Ptrofs.zero +
                              Int64.unsigned (Int64.repr m.sz))!) ;;
                          cput MemI.v_mem mem' ;;; Ret Vundef)) :=
                    ⟨congrArg
                      (SModTr.trans (Γ := Γ) (β := β)
                        SpMem)
                      (if_pos Hcond)⟩
                  letI hNormPositive : CProgNormT
                      (SModTr.trans (Γ := Γ) (β := β)
                        (∅ : specmap «Σ»)
                        (if Coqlib.proj_sumbool
                            (Coqlib.zlt 0
                              (match Archi.ptr64,
                                  Vlong (Int64.repr m.sz) with
                              | true, Vlong i => Int64.unsigned i
                              | false, Vint i => Int.unsigned i
                              | _, _ => -1)) = true
                          then
                            mem' <- (Mem.free mem_tgt b
                              (Ptrofs.unsigned Ptrofs.zero -
                                size_chunk Mptr)
                              (Ptrofs.unsigned Ptrofs.zero +
                                Int64.unsigned (Int64.repr m.sz))?) ;;
                            cput MemI.v_mem mem' ;;; Ret Vundef
                          else triggerUB))
                      (SModTr.trans (Γ := Γ) (β := β)
                        (∅ : specmap «Σ»)
                        (mem' <- (Mem.free mem_tgt b
                            (Ptrofs.unsigned Ptrofs.zero - size_chunk Mptr)
                            (Ptrofs.unsigned Ptrofs.zero +
                              Int64.unsigned (Int64.repr m.sz))?) ;;
                          cput MemI.v_mem mem' ;;; Ret Vundef)) :=
                    ⟨congrArg
                      (SModTr.trans (Γ := Γ) (β := β)
                        (∅ : specmap «Σ»))
                      (if_pos Hcond)⟩
                  replace_s
                  · exact congrArg
                      (fun it =>
                        x <- SB.sandbox (msk_scp MemN.scopes msk_true) it ;;
                        SB.sandbox (msk_scp MemN.scopes msk_true)
                          (vret <- SModTr.trans (Γ := Γ) (β := β) SpMem
                              (Ret (x↑ : Any.t)) ;;
                            Vis (subevent Any.t (coreE.Choose Any.t)) fun ret =>
                              Vis (subevent EventUnit (agE.Guarantee
                                (MemA.free_spec.postcond u vret ret))) fun _ => Ret ret))
                      hNormPositiveS.eq
                  · replace_t
                    · exact congrArg
                        (fun it =>
                          x <- SB.sandbox MemI.mask it ;;
                          SB.sandbox MemI.mask
                            (SModTr.trans (Γ := Γ) (β := β)
                              (∅ : specmap «Σ») (Ret (x↑ : Any.t))))
                        hNormPositive.eq
                    · cNormT
                      have Hfree' : Mem.free mem_tgt b
                          (Ptrofs.unsigned Ptrofs.zero - size_chunk Mptr)
                          (Ptrofs.unsigned Ptrofs.zero +
                            Int64.unsigned (Int64.repr m.sz)) =
                            some (Mem.unchecked_free mem_tgt b
                              (-size_chunk Mptr) m.sz) := by
                        simpa [Hbase, Hrepr] using Hfree
                      simp only [Hfree'] at ⊢
                      cNormS
                      cNormT
                      cNormS
                      cNormT
                      cNormS
                      cNormS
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
                          iexists (((Vundef : val)↑) : Any.t.{0})
                          cNormS
                          iapply wsim_guarantee_src
                          isplitl []
                          · simp only [MemA.free_spec, fspec_simple, fspec_mk]
                            isplitl []
                            · ipure_intro
                              trivial
                            · ipure_intro
                              trivial
                          · cNormS
                            iapply wsim_ret
                            iunfold ist_with_eq
                            isplitl []
                            · ipure_intro
                              rfl
                            · iunfold MemUNProof.Ist
                              iexists (Mem.unchecked_free mem_tgt b
                                (-size_chunk Mptr) m.sz)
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
              | Vptr b' ofs' =>
                  ieval (simp [Hblk]) in OFF_A
                  icases OFF_A with %HOFF
                  have Hb' : b' = b := HOFF.1
                  have Hofs' : ofs' = Ptrofs.zero := HOFF.2.1.symm
                  subst b'
                  subst ofs'
                  simp only [Archi.ptr64] at ⊢
                  cNormS
                  cNormT
                  simp only [Mem.to_ptr] at ⊢
                  cNormS
                  cNormT
                  have Hload' : Mem.load Mptr mem_tgt b
                      (Ptrofs.unsigned Ptrofs.zero - size_chunk Mptr) =
                        some (Vlong (Int64.repr m.sz)) := by
                    simpa [Hbase] using Hload
                  simp only [Hload'] at ⊢
                  cNormS
                  cNormT
                  have Hrepr : Int64.unsigned (Int64.repr m.sz) = m.sz := by
                    apply Int64.unsigned_repr
                    constructor
                    · omega
                    · simpa [Int64.max_unsigned, Ptrofs.max_unsigned,
                        Ptrofs.wordsize, wordMaxUnsigned, Archi.ptr64] using Hszmax
                  have Hzlt : Coqlib.proj_sumbool
                      (Coqlib.zlt 0 m.sz) = true := by
                    cases Hdec : Coqlib.zlt 0 m.sz with
                    | isTrue H => rfl
                    | isFalse H => exact False.elim (H Hszpos)
                  have Hcond : Coqlib.proj_sumbool
                      (Coqlib.zlt 0
                        (match Archi.ptr64,
                            Vlong (Int64.repr m.sz) with
                        | true, Vlong i => Int64.unsigned i
                        | false, Vint i => Int.unsigned i
                        | _, _ => -1)) = true := by
                    rw [Archi.ptr64]
                    simp only
                    rw [Hrepr]
                    exact Hzlt
                  letI hNormPositiveS : CProgNormS
                      (SModTr.trans (Γ := Γ) (β := β)
                        SpMem
                        (if Coqlib.proj_sumbool
                            (Coqlib.zlt 0
                              (match Archi.ptr64,
                                  Vlong (Int64.repr m.sz) with
                              | true, Vlong i => Int64.unsigned i
                              | false, Vint i => Int.unsigned i
                              | _, _ => -1)) = true
                          then
                            mem' <- (Mem.free mem_tgt b
                              (Ptrofs.unsigned Ptrofs.zero -
                                size_chunk Mptr)
                              (Ptrofs.unsigned Ptrofs.zero +
                                Int64.unsigned (Int64.repr m.sz))!) ;;
                            cput MemI.v_mem mem' ;;; Ret Vundef
                          else FailureMode.fail .N))
                      (SModTr.trans (Γ := Γ) (β := β)
                        SpMem
                        (mem' <- (Mem.free mem_tgt b
                            (Ptrofs.unsigned Ptrofs.zero - size_chunk Mptr)
                            (Ptrofs.unsigned Ptrofs.zero +
                              Int64.unsigned (Int64.repr m.sz))!) ;;
                          cput MemI.v_mem mem' ;;; Ret Vundef)) :=
                    ⟨congrArg
                      (SModTr.trans (Γ := Γ) (β := β)
                        SpMem)
                      (if_pos Hcond)⟩
                  letI hNormPositive : CProgNormT
                      (SModTr.trans (Γ := Γ) (β := β)
                        (∅ : specmap «Σ»)
                        (if Coqlib.proj_sumbool
                            (Coqlib.zlt 0
                              (match Archi.ptr64,
                                  Vlong (Int64.repr m.sz) with
                              | true, Vlong i => Int64.unsigned i
                              | false, Vint i => Int.unsigned i
                              | _, _ => -1)) = true
                          then
                            mem' <- (Mem.free mem_tgt b
                              (Ptrofs.unsigned Ptrofs.zero -
                                size_chunk Mptr)
                              (Ptrofs.unsigned Ptrofs.zero +
                                Int64.unsigned (Int64.repr m.sz))?) ;;
                            cput MemI.v_mem mem' ;;; Ret Vundef
                          else triggerUB))
                      (SModTr.trans (Γ := Γ) (β := β)
                        (∅ : specmap «Σ»)
                        (mem' <- (Mem.free mem_tgt b
                            (Ptrofs.unsigned Ptrofs.zero - size_chunk Mptr)
                            (Ptrofs.unsigned Ptrofs.zero +
                              Int64.unsigned (Int64.repr m.sz))?) ;;
                          cput MemI.v_mem mem' ;;; Ret Vundef)) :=
                    ⟨congrArg
                      (SModTr.trans (Γ := Γ) (β := β)
                        (∅ : specmap «Σ»))
                      (if_pos Hcond)⟩
                  replace_s
                  · exact congrArg
                      (fun it =>
                        x <- SB.sandbox (msk_scp MemN.scopes msk_true) it ;;
                        SB.sandbox (msk_scp MemN.scopes msk_true)
                          (vret <- SModTr.trans (Γ := Γ) (β := β) SpMem
                              (Ret (x↑ : Any.t)) ;;
                            Vis (subevent Any.t (coreE.Choose Any.t)) fun ret =>
                              Vis (subevent EventUnit (agE.Guarantee
                                (MemA.free_spec.postcond u vret ret))) fun _ => Ret ret))
                      hNormPositiveS.eq
                  · replace_t
                    · exact congrArg
                        (fun it =>
                          x <- SB.sandbox MemI.mask it ;;
                          SB.sandbox MemI.mask
                            (SModTr.trans (Γ := Γ) (β := β)
                              (∅ : specmap «Σ») (Ret (x↑ : Any.t))))
                        hNormPositive.eq
                    · cNormT
                      have Hfree' : Mem.free mem_tgt b
                          (Ptrofs.unsigned Ptrofs.zero - size_chunk Mptr)
                          (Ptrofs.unsigned Ptrofs.zero +
                            Int64.unsigned (Int64.repr m.sz)) =
                            some (Mem.unchecked_free mem_tgt b
                              (-size_chunk Mptr) m.sz) := by
                        simpa [Hbase, Hrepr] using Hfree
                      simp only [Hfree'] at ⊢
                      cNormS
                      cNormT
                      cNormS
                      cNormT
                      cNormS
                      cNormS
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
                          iexists (((Vundef : val)↑) : Any.t.{0})
                          cNormS
                          iapply wsim_guarantee_src
                          isplitl []
                          · simp only [MemA.free_spec, fspec_simple, fspec_mk]
                            isplitl []
                            · ipure_intro
                              trivial
                            · ipure_intro
                              trivial
                          · cNormS
                            iapply wsim_ret
                            iunfold ist_with_eq
                            isplitl []
                            · ipure_intro
                              rfl
                            · iunfold MemUNProof.Ist
                              iexists (Mem.unchecked_free mem_tgt b
                                (-size_chunk Mptr) m.sz)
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

end ClightPlusMemUNproof_free

end
end ClightPlus
