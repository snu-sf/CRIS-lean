/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import ClightPlus.Mem.ClightPlusMemPointerPermissions

public import ClightPlus.Mem.IA.Start
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Concrete-to-abstract non-null test proof

Lean port of `mem/ClightPlusMemIAproof_nonnull.v`.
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

namespace ClightPlusMemIAproof_nonnull

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

@[rocq_alias ClightPlusMemIAproof_nonnull.Ist]
def Ist (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(∃ mem_tgt : Mem.mem, ∃ mem_src : memUR,
    (MemI.v_mem ↦tgt (((mem_tgt : Mem.mem)↑) : Any.t.{0})) ∗
    ⌜sim_mem mem_src mem_tgt⌝ ∗
    own (clightmemGS.clightmem_name «Σ») (ULift.up mem_src : ClightMemRA) ∗
    ((uninit ((1 : Iris.Std.Qp) / 2) ∗
        genv_permissions_uncaptured genv genv Pos.P1 ∗
        (Vnullptr ≃[m_null] Vnullptr)) ∨ init))

variable (SpMem : specmap.{0} «Σ»)

theorem long_not_zero
    (i : int64) (base ofs : ptrofs) (m : metadata)
    (HOFF : ofs = Ptrofs.sub (Ptrofs.of_int64 i) base)
    (HNE : Ptrofs.unsigned base ≠ 0)
    (HMAX : Ptrofs.unsigned base + m.sz ≤ Ptrofs.max_unsigned)
    (HW : weak_valid m ofs) :
    Int64.eq i Int64.zero = false := by
  apply Bool.eq_false_iff.mpr
  intro HEQ
  have Hi : i = Int64.zero := by
    unfold Int64.eq wordEq at HEQ
    exact word_ext i Int64.zero (of_decide_eq_true HEQ)
  subst i
  have Hofzero : Ptrofs.of_int64 Int64.zero = Ptrofs.zero := by
    apply word_ext
    simp only [Ptrofs.of_int64, Int64.zero, Ptrofs.zero, Int64.repr,
      Ptrofs.repr, wordRepr, Int64.unsigned, Int64.intval]
    rw [_root_.Int.zero_emod, _root_.Int.zero_emod]
  have Hsub : Ptrofs.sub Ptrofs.zero base =
      Ptrofs.repr (-Ptrofs.unsigned base) := by
    apply word_ext
    simp [Ptrofs.sub, Ptrofs.zero, Ptrofs.repr, Ptrofs.unsigned,
      Ptrofs.intval, wordSub, wordRepr]
  unfold weak_valid at HW
  rw [HOFF, Hofzero, Hsub] at HW
  exact weak_valid_nil_paddr_base base m.sz HW HNE HMAX

theorem ptr64_val_cases (v : val) (H : is_ptr_val v = true) :
    (∃ i, v = Vlong i) ∨ ∃ b ofs, v = Vptr b ofs := by
  cases v <;> simp [is_ptr_val, Archi.ptr64] at H ⊢

theorem cmpu_zero_ne (i : int64)
    (Hne : Int64.eq i Int64.zero = false) :
    Int64.cmpu Cne Int64.zero i = true := by
  change wordEq i Int64.zero = false at Hne
  have Hne' : wordEq Int64.zero i = false := by
    simpa [wordEq, eq_comm] using Hne
  unfold Int64.cmpu wordCmpu
  rw [Hne']
  rfl

theorem allocated_perm
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM_ALLOC : ∀ ob,
      match ob with
      | some b =>
          sim_allocated (a b) (s (some b))
              (PMap.get b mem_tgt.mem_access)
              (PMap.get b mem_tgt.mem_contents) ∧
            (Ple mem_tgt.nextblock b → s (some b) = some Pending) ∧
            s (some b) ≠ Iris.Discrete.CMRA.unit
      | none => s none = some (Shot 0))
    (b : block) (tg : tag) (q : Iris.Std.Qp) (sz z : _root_.Int)
    (HvalidAlloc : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_allocated_with b tg q)))
    (HvalidSize : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_has_size (some b) sz)))
    (Hszpos : 0 < sz)
    (Hz : 0 ≤ z ∧ z < sz) :
    Mem.perm mem_tgt b z Cur Nonempty := by
  exact ClightPlusMemIAproof_cmpptr.allocated_perm
    p a s c mem_tgt SIM_ALLOC b tg q sz z HvalidAlloc HvalidSize Hszpos Hz

theorem allocated_weak_valid_pointer
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM_ALLOC : ∀ ob,
      match ob with
      | some b =>
          sim_allocated (a b) (s (some b))
              (PMap.get b mem_tgt.mem_access)
              (PMap.get b mem_tgt.mem_contents) ∧
            (Ple mem_tgt.nextblock b → s (some b) = some Pending) ∧
            s (some b) ≠ Iris.Discrete.CMRA.unit
      | none => s none = some (Shot 0))
    (b : block) (tg : tag) (q : Iris.Std.Qp) (sz : _root_.Int)
    (ofs : ptrofs)
    (HvalidAlloc : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_allocated_with b tg q)))
    (HvalidSize : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_has_size (some b) sz)))
    (Hszpos : 0 < sz)
    (Hweak : Ptrofs.unsigned ofs ≤ sz) :
    Mem.weak_valid_pointer mem_tgt b (Ptrofs.unsigned ofs) = true := by
  exact ClightPlusMemIAproof_cmpptr.allocated_weak_valid_pointer
    p a s c mem_tgt SIM_ALLOC b tg q sz ofs HvalidAlloc HvalidSize Hszpos Hweak

@[rocq_alias ClightPlusMemIAproof_nonnull.simF_non_null]
theorem simF_non_null :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemA.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (Ist (genv := genv))
      (fid MemName.non_null) := by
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
  iintro %u
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold MemA.non_null_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨%Hst_src, ASM⟩
  rcases u with ⟨vaddr, m, q, tg, ofs⟩
  icases ASM with ⟨%HPRE, LIVE⟩
  rcases HPRE with ⟨Hvarg, Hwv⟩
  rw [← Hst_src, Hvarg]
  simp only [Any.upcast_downcast]
  clear Hst_src Hvarg
  iunfold Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT⟩
  cNormT
  iapply wsim_tau_tgt
  cNormT
  unfold MemI.non_null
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
      rcases ptr64_val_cases vaddr Hptr with
          ⟨i, rfl⟩ | ⟨b', o, rfl⟩
      · iunfold _has_offset in OFF_SEM
        ieval (rewrite [Seal.sealing_eq]) in OFF_SEM
        ieval (simp [Archi.ptr64, Hblk]) in OFF_SEM
        icases OFF_SEM with ⟨SZ, OFF_SEM⟩
        icases OFF_SEM as (base) ⟨BASE, %HOFF⟩
        have Hne := long_not_zero i base ofs m HOFF.1 HOFF.2.1
          HOFF.2.2 Hwv
        have Hcmp := cmpu_zero_ne i Hne
        simp only [Archi.ptr64, if_true, Hcmp]
        cNormT
        ihave LIVE_POST : iprop(is_alive m tg q
            (Val.subl (Vlong i) (Vptrofs ofs))) $$ [ALLOC OFF_POST]
        · iapply (live_offset_exchage_rev (Vlong i) m tg q ofs)
          iunfold has_offset
          ieval (simp [Hblk])
          isplitl [ALLOC]
          · iexact ALLOC
          · iexact OFF_POST
        cNormS
        iapply wsim_choose_src
        iexists ((true↑) : Any.t.{0})
        cNormS
        iapply wsim_choose_src
        iexists ((true↑) : Any.t.{0})
        cNormS
        iapply wsim_guarantee_src
        isplitl [LIVE_POST]
        · simp only [MemA.non_null_spec, fspec_simple, fspec_mk]
          isplitl []
          · ipure_intro
            trivial
          · isplitl []
            · ipure_intro
              trivial
            · iexact LIVE_POST
        · cNormS
          cNormT
          iapply wsim_ret
          iunfold ist_with_eq
          isplitl []
          · ipure_intro
            rfl
          · iunfold Ist
            iexists mem_tgt
            iexists mem_src
            isplitl [MEM]
            · iexact MEM
            · isplitl []
              · ipure_intro
                exact Hsim_mem
              · isplitl [MEMOWN]
                · iexact MEMOWN
                · iexact INIT
      · iunfold _has_offset in OFF_SEM
        ieval (rewrite [Seal.sealing_eq]) in OFF_SEM
        ieval (simp [Hblk]) in OFF_SEM
        icases OFF_SEM with ⟨SZ, %HOFF⟩
        have Hb : b' = b := HOFF.1
        have Ho : o = ofs := HOFF.2.1.symm
        subst b'
        subst o
        ihave %Hweak : iprop(⌜Mem.weak_valid_pointer mem_tgt b
            (Ptrofs.unsigned ofs) = true⌝) $$ [MEMOWN ALLOC SZ]
        · cases Hsim_mem with
          | sim_mem_intro _ p a s conc SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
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
            have Hszpos : 0 < m.sz := m.SZPOS (by simp [Hblk])
            exact allocated_weak_valid_pointer p a s conc mem_tgt
              SIM_ALLOC b tg q m.sz ofs HA HS Hszpos Hwv
        simp only [Hweak, if_true]
        cNormT
        ihave LIVE_POST : iprop(is_alive m tg q
            (Val.subl (Vptr b ofs) (Vptrofs ofs))) $$ [ALLOC OFF_POST]
        · iapply (live_offset_exchage_rev (Vptr b ofs) m tg q ofs)
          iunfold has_offset
          ieval (simp [Hblk])
          isplitl [ALLOC]
          · iexact ALLOC
          · iexact OFF_POST
        cNormS
        iapply wsim_choose_src
        iexists ((true↑) : Any.t.{0})
        cNormS
        iapply wsim_choose_src
        iexists ((true↑) : Any.t.{0})
        cNormS
        iapply wsim_guarantee_src
        isplitl [LIVE_POST]
        · simp only [MemA.non_null_spec, fspec_simple, fspec_mk]
          isplitl []
          · ipure_intro
            trivial
          · isplitl []
            · ipure_intro
              trivial
            · iexact LIVE_POST
        · cNormS
          cNormT
          iapply wsim_ret
          iunfold ist_with_eq
          isplitl []
          · ipure_intro
            rfl
          · iunfold Ist
            iexists mem_tgt
            iexists mem_src
            isplitl [MEM]
            · iexact MEM
            · isplitl []
              · ipure_intro
                exact Hsim_mem
              · isplitl [MEMOWN]
                · iexact MEMOWN
                · iexact INIT

end ClightPlusMemIAproof_nonnull

end

end ClightPlus
