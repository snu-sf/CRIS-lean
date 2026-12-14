/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.IA.Start
public import ClightPlus.Mem.ClightPlusMemRAUpdate
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Concrete-to-abstract stack-free memory proof

Lean port of `mem/ClightPlusMemIAproof_sfree.v`.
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
set_option maxHeartbeats 10000000

noncomputable section

namespace ClightPlusMemIAproof_sfree

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

@[rocq_alias ClightPlusMemIAproof_sfree.Ist]
def Ist (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(∃ mem_tgt : Mem.mem, ∃ mem_src : memUR,
    (MemI.v_mem ↦tgt (((mem_tgt : Mem.mem)↑) : Any.t.{0})) ∗
    ⌜sim_mem mem_src mem_tgt⌝ ∗
    own (clightmemGS.clightmem_name «Σ») (ULift.up mem_src : ClightMemRA) ∗
    ((uninit ((1 : Iris.Std.Qp) / 2) ∗
        genv_permissions_uncaptured genv genv Pos.P1 ∗
        (Vnullptr ≃[m_null] Vnullptr)) ∨ init))

variable (SpMem : specmap.{0} «Σ»)

@[rocq_alias ClightPlusMemIAproof_sfree.simF_sfree]
theorem simF_sfree :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemA.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (Ist (genv := genv))
      (fid MemName.sfree) := by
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
  iunfold MemA.sfree_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨%Hst_src, ASM⟩
  icases ASM as (m mvs vaddr) ⟨%HPRE, P, A⟩
  rcases HPRE with ⟨Hvarg, LEN⟩
  rw [← Hst_src, Hvarg]
  simp only [Any.upcast_downcast]
  iunfold Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT⟩
  cNormT
  iapply wsim_tau_tgt
  cNormT
  unfold MemI.sfree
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
        iunfold _has_offset in OFF_A
        ieval (rewrite [Seal.sealing_eq]) in OFF_A
        icases OFF_A with ⟨SZ_A, AOFF⟩
        iunfold points_to in P
        ieval (rewrite [Seal.sealing_eq]) in P
        ieval (simp [Hblk]) in P
        icases P as (ofs) ⟨CNT_ASM, OFF_P, %R⟩
        iunfold _has_offset in OFF_P
        ieval (rewrite [Seal.sealing_eq]) in OFF_P
        icases OFF_P with ⟨SZ_PRE, A0⟩
        cases Hsim_mem with
        | sim_mem_intro _ p a s c SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
          ihave %HvalidAlloc := own_valid_2
            (clightmemGS.clightmem_name «Σ»)
            (ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA)
            (ULift.up (_allocated_with b Local 1) : ClightMemRA)
            $$ [MEMOWN ALLOC_ASM]
          · isplitl [MEMOWN]
            · iexact MEMOWN
            · iexact ALLOC_ASM
          ihave %HvalidSize := own_valid_2
            (clightmemGS.clightmem_name «Σ»)
            (ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA)
            (ULift.up (_has_size m.blk m.sz) : ClightMemRA)
            $$ [MEMOWN SZ_PRE]
          · isplitl [MEMOWN]
            · iexact MEMOWN
            · iexact SZ_PRE
          have HALLOC :
              a b = some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) Local) := by
            let x : memUR := (((● p, ● a), s), c)
            let y : memUR := _allocated_with b Local 1
            have HvalidAlloc' : Valid
                (op (α := memUR) x y) := by
              exact HvalidAlloc
            dsimp [x, y] at HvalidAlloc'
            unfold _allocated_with at HvalidAlloc'
            change memValid (op (α := memUR)
              (((● p, ● a), s), c)
              ((((Iris.Discrete.CMRA.unit : _pointstoRA),
                 Iris.Discrete.Auth.frag (__allocated_with b Local 1)),
                (Iris.Discrete.CMRA.unit : _blocksizeRA)),
               (Iris.Discrete.CMRA.unit : _blockaddressRA))) at HvalidAlloc'
            change memValid
              ((((● p) • (Iris.Discrete.CMRA.unit : _pointstoRA),
                 (● a) • Iris.Discrete.Auth.frag (__allocated_with b Local 1)),
                s • (Iris.Discrete.CMRA.unit : _blocksizeRA)),
               c • (Iris.Discrete.CMRA.unit : _blockaddressRA)) at HvalidAlloc'
            have Hraw := HvalidAlloc'.1
            have HAauth := Hraw.1.1.2
            have Hboth := Iris.Discrete.Auth.both_valid_discrete.mp HAauth
            have Hinc := discreteFunIncludedSpec1
              (__allocated_with b Local 1) a b Hboth.1
            have Hfrag : __allocated_with b Local 1 b =
                some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) Local) := by
              simp [__allocated_with]
            rw [Hfrag] at Hinc
            exact one_frac_agree Local (a b) (Hboth.2 b) Hinc
          have HvalidSize' :
              ✓ ((ULift.up ((((● p, ● a), s), c) : memUR) :
                  ClightMemRA) •
                ULift.up (_has_size (some b) m.sz) : ClightMemRA) := by
            simpa [Hblk] using HvalidSize
          have HSIZE_OR :
              s (some b) = some (Shot m.sz) ∨
                s (some b) =
                  (Iris.Discrete.CMRA.unit : Option (oneshotR _root_.Int)) := by
            let x : memUR := (((● p, ● a), s), c)
            let y : memUR := _has_size (some b) m.sz
            have HvalidSize'' : Valid
                (op (α := memUR) x y) := by
              exact HvalidSize'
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
            have Hraw := HvalidSize''.1
            have HsizeValid :
                ✓ (s (some b) • some (Shot m.sz)) := by
              simpa [__has_size] using Hraw.1.2 (some b)
            exact oneshot_valid_eq (s (some b)) m.sz HsizeValid
          have HSIZE : s (some b) = some (Shot m.sz) := by
            rcases HSIZE_OR with HSIZE | HSIZE
            · exact HSIZE
            · exact ((SIM_ALLOC (some b)).2.2 HSIZE).elim
          have Hrange :
              Mem.range_perm mem_tgt b 0 m.sz Cur Freeable := by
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
                have Htag : tag = Local :=
                  Iris.Discrete.Agree.toAgree_inj (congrArg Prod.snd Hmk)
                have Hshot := Option.some.inj (SRES.symm.trans HSIZE)
                have Hsize : size = m.sz :=
                  Iris.Discrete.Agree.toAgree_inj (Csum.inr.inj Hshot)
                subst q
                subst tag
                subst size
                have Hinit : init = 0 := COMMON (by simp)
                have Hminp : minp = Freeable := Qfree rfl
                subst init
                subst minp
                intro ofs0 Hlo Hhi
                obtain ⟨perm, HPERM, Horder⟩ :=
                  PERMinrange ofs0 ⟨Hlo, Hhi⟩
                unfold Mem.perm Mem.perm_order'
                rw [HPERM]
                exact Horder
          have Hfree : Mem.free mem_tgt b 0 m.sz =
              some (Mem.unchecked_free mem_tgt b 0 m.sz) := by
            simp [Mem.free, Hrange]
          letI hFreeNorm : COptionNorm (Mem.free mem_tgt b 0 m.sz)
              (some (Mem.unchecked_free mem_tgt b 0 m.sz)) := ⟨Hfree⟩
          simp only [Hfree]
          cNormT
          cNormT
          iapply wsim_sput_tgt
          isplitl [MEM]
          · iexact MEM
          · iintro MEM
            cNormT
            ihave %HvalidCnt := own_valid_2
              (clightmemGS.clightmem_name «Σ»)
              (ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA)
              (ULift.up (_points_to b (Ptrofs.unsigned ofs) mvs 1) :
                ClightMemRA) $$ [MEMOWN CNT_ASM]
            · isplitl [MEMOWN]
              · iexact MEMOWN
              · iexact CNT_ASM
            have UP : ∀ ofs0 : _root_.Int,
                Ptrofs.unsigned ofs ≤ ofs0 ∧
                    ofs0 < Ptrofs.unsigned ofs +
                      _root_.Int.ofNat mvs.length →
                  p b ofs0 = __points_to b (Ptrofs.unsigned ofs) mvs 1
                    b ofs0 := by
              intro ofs0 RANGE
              let x : memUR := (((● p, ● a), s), c)
              let y : memUR :=
                _points_to b (Ptrofs.unsigned ofs) mvs 1
              have HvalidCnt' : Valid
                  (op (α := memUR) x y) := by
                exact HvalidCnt
              dsimp [x, y] at HvalidCnt'
              unfold _points_to at HvalidCnt'
              change memValid (op (α := memUR)
                (((● p, ● a), s), c)
                (((Iris.Discrete.Auth.frag
                    (__points_to b (Ptrofs.unsigned ofs) mvs 1),
                   (Iris.Discrete.CMRA.unit : _allocatedRA)),
                  (Iris.Discrete.CMRA.unit : _blocksizeRA)),
                 (Iris.Discrete.CMRA.unit : _blockaddressRA))) at HvalidCnt'
              change memValid
                ((((● p) • Iris.Discrete.Auth.frag
                      (__points_to b (Ptrofs.unsigned ofs) mvs 1),
                   (● a) • (Iris.Discrete.CMRA.unit : _allocatedRA)),
                  s • (Iris.Discrete.CMRA.unit : _blocksizeRA)),
                 c • (Iris.Discrete.CMRA.unit : _blockaddressRA)) at HvalidCnt'
              have Hraw := HvalidCnt'.1
              have HPauth := Hraw.1.1.1
              have Hboth := Iris.Discrete.Auth.both_valid_discrete.mp HPauth
              have Hincb := discreteFunIncludedSpec1
                (__points_to b (Ptrofs.unsigned ofs) mvs 1) p b Hboth.1
              have Hinc := discreteFunIncludedSpec1
                (__points_to b (Ptrofs.unsigned ofs) mvs 1 b)
                (p b) ofs0 Hincb
              have Hhi : ofs0 < Ptrofs.unsigned ofs +
                  (mvs.length : _root_.Int) := by
                exact RANGE.2
              have Hidx : _root_.Int.toNat
                  (ofs0 - Ptrofs.unsigned ofs) < mvs.length := by
                rw [_root_.Int.toNat_lt (by omega)]
                omega
              obtain ⟨mv, Hmv⟩ : ∃ mv,
                  mvs[_root_.Int.toNat
                    (ofs0 - Ptrofs.unsigned ofs)]? = some mv := by
                cases Hmv : mvs[_root_.Int.toNat
                    (ofs0 - Ptrofs.unsigned ofs)]? with
                | none =>
                    exact False.elim
                      (Nat.not_le_of_lt Hidx
                        (List.getElem?_eq_none_iff.mp Hmv))
                | some mv => exact ⟨mv, rfl⟩
              have Hfrag :
                  __points_to b (Ptrofs.unsigned ofs) mvs 1 b ofs0 =
                    some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) mv) := by
                rw [__points_to, if_pos ⟨rfl, RANGE⟩, Hmv]
              rw [Hfrag] at Hinc
              exact (one_frac_agree mv (p b ofs0)
                (Hboth.2 b ofs0) Hinc).trans Hfrag.symm
            let p' : __pointstoRA := update p b (fun ofs0 =>
              if Ptrofs.unsigned ofs ≤ ofs0 ∧
                  ofs0 < Ptrofs.unsigned ofs +
                    _root_.Int.ofNat mvs.length then Iris.Discrete.CMRA.unit
              else p b ofs0)
            let a' : __allocatedRA := update a b Iris.Discrete.CMRA.unit
            let mem_pre : memUR :=
              (((((● p) • Iris.Discrete.Auth.frag
                    (__points_to b (Ptrofs.unsigned ofs) mvs 1),
                  (● a) • Iris.Discrete.Auth.frag
                    (__allocated_with b Local 1)), s), c) : memUR)
            let mem_src' : memUR := (((● p', ● a'), s), c)
            have Hupd := free_update p a s c b (Ptrofs.unsigned ofs)
              mvs Local (1 : Iris.Std.Qp) (1 : Iris.Std.Qp) UP HALLOC
            have Hupd' : Iris.Discrete.Update (α := memUR) mem_pre mem_src' := by
              simpa [mem_pre, mem_src', p', a'] using Hupd
            ihave MEMALL : own (clightmemGS.clightmem_name «Σ»)
                (((ULift.up ((((● p, ● a), s), c) : memUR) :
                    ClightMemRA) •
                  ULift.up (_points_to b (Ptrofs.unsigned ofs) mvs 1)) •
                  ULift.up (_allocated_with b Local 1))
                $$ [MEMOWN CNT_ASM ALLOC_ASM]
            ·
              ieval (rewrite [own_op, own_op])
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
                    (ULift.up (_points_to b (Ptrofs.unsigned ofs) mvs 1) :
                      ClightMemRA)) •
                  (ULift.up (_allocated_with b Local 1) : ClightMemRA)) =
                    (ULift.up mem_pre : ClightMemRA) := by
              apply ULift.ext
              change op (α := memUR)
                (op (α := memUR)
                  (((● p, ● a), s), c)
                  (_points_to b (Ptrofs.unsigned ofs) mvs 1))
                (_allocated_with b Local 1) = mem_pre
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
            cNormS
            iapply wsim_choose_src
            iexists (((()↑) : Any.t.{0}))
            cNormS
            iapply wsim_choose_src
            iexists (((()↑) : Any.t.{0}))
            cNormS
            iapply wsim_guarantee_src
            isplitl []
            · simp only [MemA.sfree_spec, fspec_simple, fspec_mk]
              isplitl []
              · ipure_intro
                trivial
              · ipure_intro
                trivial
            · have Hbase : Ptrofs.unsigned ofs = 0 := by
                have HofsRange := Ptrofs.unsigned_range ofs
                have Hlen : (mvs.length : _root_.Int) = m.sz := by
                  exact LEN
                omega
              have Hsim_mem' :
                  sim_mem mem_src'
                    (Mem.unchecked_free mem_tgt b 0 m.sz) := by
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
                        (Ptrofs.unsigned ofs ≤ ofs0 ∧
                            ofs0 < Ptrofs.unsigned ofs +
                              _root_.Int.ofNat mvs.length) ↔
                          (0 ≤ ofs0 ∧ ofs0 < m.sz) := by
                      rw [Hbase, LEN]
                      simp
                    by_cases Hin : 0 ≤ ofs0 ∧ ofs0 < m.sz
                    · rw [if_pos (Hcond.mpr Hin)]
                      simp [Mem.inInterval, Hin]
                      exact sim_cnt.sim_empty _ _ _ rfl
                    · rw [if_neg (fun H => Hin (Hcond.mp H))]
                      simp [Mem.inInterval, Hin]
                      exact SIM_CNT b ofs0 Hofs0
                  · rw [update_diff_blk p b b0 _ (Ne.symm Hb)]
                    simp only [Mem.unchecked_free]
                    unfold Mem.freeAccessMap
                    rw [PMap.gso b0 b
                      (Mem.freeAccessAt mem_tgt b 0 m.sz)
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
                            (Mem.unchecked_free mem_tgt b 0 m.sz).mem_access)
                          (cnt := PMap.get b
                            (Mem.unchecked_free mem_tgt b 0 m.sz).mem_contents)
                          rfl, ?_⟩
                        simpa only [Mem.unchecked_free] using
                          (SIM_ALLOC (some b)).2
                      · rw [update_diff_blk a b b0 Iris.Discrete.CMRA.unit (Ne.symm Hb)]
                        simpa only [Mem.unchecked_free, Mem.freeAccessMap,
                          PMap.gso b0 b
                            (Mem.freeAccessAt mem_tgt b 0 m.sz)
                            mem_tgt.mem_access Hb] using
                          SIM_ALLOC (some b0)
                · intro b0 ofs0 q mv sz RANGE PRES SRES
                  unfold p' at PRES
                  unfold a'
                  by_cases Hb : b0 = b
                  · subst b0
                    have Hshot := Option.some.inj (HSIZE.symm.trans SRES)
                    have Hsz : m.sz = sz :=
                      Iris.Discrete.Agree.toAgree_inj (Csum.inr.inj Hshot)
                    rw [update_same_blk] at PRES
                    rw [if_pos] at PRES
                    · cases PRES
                    · rw [Hbase, LEN, Hsz]
                      simpa using RANGE
                  · rw [update_diff_blk p b b0 _ (Ne.symm Hb)] at PRES
                    rw [update_diff_blk a b b0 Iris.Discrete.CMRA.unit (Ne.symm Hb)]
                    exact SIM_CA b0 ofs0 q mv sz RANGE PRES SRES
              cNormS
              iapply wsim_ret
              iunfold ist_with_eq
              isplitl []
              · ipure_intro
                rfl
              · iunfold Ist
                iexists (Mem.unchecked_free mem_tgt b 0 m.sz)
                iexists mem_src'
                isplitl [MEM]
                · iexact MEM
                · isplitl []
                  · ipure_intro
                    exact Hsim_mem'
                  · isplitl [MEMOWN]
                    · iexact MEMOWN
                    · iexact INIT

end ClightPlusMemIAproof_sfree

end
end ClightPlus
