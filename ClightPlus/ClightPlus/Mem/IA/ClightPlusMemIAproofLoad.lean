/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.IA.Start
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Concrete-to-abstract memory-load proof

Lean port of `mem/ClightPlusMemIAproof_load.v`.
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

namespace ClightPlusMemIAproof_load

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

@[rocq_alias ClightPlusMemIAproof_load.Ist]
def Ist (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(∃ mem_tgt : Mem.mem, ∃ mem_src : memUR,
    (MemI.v_mem ↦tgt (((mem_tgt : Mem.mem)↑) : Any.t.{0})) ∗
    ⌜sim_mem mem_src mem_tgt⌝ ∗
    own (clightmemGS.clightmem_name «Σ») (ULift.up mem_src : ClightMemRA) ∗
    ((uninit ((1 : Iris.Std.Qp) / 2) ∗
        genv_permissions_uncaptured genv genv Pos.P1 ∗
        (Vnullptr ≃[m_null] Vnullptr)) ∨ init))

variable (SpMem : specmap.{0} «Σ»)

theorem sim_concrete_cases
    {cres : Option (oneshotR ptrofsO)}
    {conc : Option _root_.Int} (H : sim_concrete cres conc) :
    (∃ base, cres = some (Shot base) ∧
      conc = some (Ptrofs.unsigned base)) ∨
    (cres = some Pending ∧ conc = none) := by
  cases H with
  | sim_captured base RES =>
      exact Or.inl ⟨base, RES, rfl⟩
  | sim_logical RES =>
      exact Or.inr ⟨RES, rfl⟩

theorem points_to_included
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (b : block) (base : _root_.Int) (mvs : List memval) (q : Iris.Std.Qp)
    (Hvalid : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_points_to b base mvs q))) :
    __points_to b base mvs q ≼ p := by
  let x : memUR := (((● p, ● a), s), c)
  let y : memUR := _points_to b base mvs q
  have Hvalid' : Valid
      (op (α := memUR) x y) := by
    exact Hvalid
  dsimp [x, y] at Hvalid'
  unfold _points_to at Hvalid'
  change memValid (op (α := memUR)
    (((● p, ● a), s), c)
    (((Iris.Discrete.Auth.frag (__points_to b base mvs q),
       (Iris.Discrete.CMRA.unit : _allocatedRA)),
      (Iris.Discrete.CMRA.unit : _blocksizeRA)),
     (Iris.Discrete.CMRA.unit : _blockaddressRA))) at Hvalid'
  change memValid
    ((((● p) • Iris.Discrete.Auth.frag (__points_to b base mvs q),
       (● a) • (Iris.Discrete.CMRA.unit : _allocatedRA)),
      s • (Iris.Discrete.CMRA.unit : _blocksizeRA)),
     c • (Iris.Discrete.CMRA.unit : _blockaddressRA)) at Hvalid'
  exact (Iris.Discrete.Auth.both_valid_discrete.mp Hvalid'.1.1.1.1).1

theorem points_to_lookup
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM_CNT : ∀ b ofs, 0 ≤ ofs →
      sim_cnt (p b ofs)
        (PMap.get b mem_tgt.mem_access ofs)
        (ZMap.get ofs (PMap.get b mem_tgt.mem_contents)))
    (b : block) (base : _root_.Int) (mvs : List memval) (q : Iris.Std.Qp)
    (Hbase : 0 ≤ base)
    (Hvalid : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_points_to b base mvs q)))
    (idx : Nat) (mv : memval) (Hidx : idx < mvs.length)
    (Hmv : mvs[idx]? = some mv) :
    ZMap.get (base + (idx : _root_.Int))
      (PMap.get b mem_tgt.mem_contents) = mv := by
  have HincAll := points_to_included p a s c b base mvs q Hvalid
  have Hincb := discreteFunIncludedSpec1
    (__points_to b base mvs q) p b HincAll
  have Hinc := discreteFunIncludedSpec1
    (__points_to b base mvs q b) (p b)
      (base + (idx : _root_.Int)) Hincb
  have Hrange : base ≤ base + (idx : _root_.Int) ∧
      base + (idx : _root_.Int) <
        base + (mvs.length : _root_.Int) := by
    constructor <;> omega
  have Hfrag :
      __points_to b base mvs q b
          (base + (idx : _root_.Int)) =
        some (DFracAgree.Frac.mk q mv) := by
    rw [__points_to, if_pos ⟨rfl, Hrange⟩]
    have Hsub : base + (idx : _root_.Int) - base =
        (idx : _root_.Int) := by
      omega
    rw [Hsub]
    simp only [Int.toNat_natCast]
    rw [Hmv]
  rw [Hfrag] at Hinc
  have Hsim := SIM_CNT b (base + (idx : _root_.Int)) (by omega)
  cases Hsim <;> simp_all
  case sim_cnt_readable =>
    rename_i q' p' Qwf Qread Qwrite PERM RES
    rcases GMap.Some_included.mp Hinc with Heq | Hin
    · have Hval := Iris.Discrete.Agree.toAgree_inj (congrArg Prod.snd Heq)
      exact Hval.symm
    · exact (DFracAgree.Frac.included_L.mp Hin).2.symm
  case sim_empty =>
    rename_i RES
    rcases Hinc with ⟨z, Hz⟩
    cases z <;> contradiction

theorem points_to_valid_access
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM_CNT : ∀ b ofs, 0 ≤ ofs →
      sim_cnt (p b ofs)
        (PMap.get b mem_tgt.mem_access ofs)
        (ZMap.get ofs (PMap.get b mem_tgt.mem_contents)))
    (chunk : memory_chunk) (b : block) (base : _root_.Int)
    (mvs : List memval) (q : Iris.Std.Qp)
    (Hbase : 0 ≤ base)
    (Hlength : mvs.length = size_chunk_nat chunk)
    (Halign : size_chunk chunk ∣ base)
    (Hvalid : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_points_to b base mvs q))) :
    Mem.valid_access mem_tgt chunk b base Readable := by
  constructor
  · intro ofs Hlo Hhi
    have HincAll := points_to_included p a s c b base mvs q Hvalid
    have Hincb := discreteFunIncludedSpec1
      (__points_to b base mvs q) p b HincAll
    have Hinc := discreteFunIncludedSpec1
      (__points_to b base mvs q b) (p b) ofs Hincb
    have Hrange : base ≤ ofs ∧
        ofs < base + (mvs.length : _root_.Int) := by
      constructor
      · exact Hlo
      · rw [Hlength]
        have Hconv := size_chunk_conv chunk
        rw [Int.ofNat_eq_natCast] at Hconv
        rw [← Hconv]
        exact Hhi
    have Hidx : _root_.Int.toNat (ofs - base) < mvs.length := by
      rw [_root_.Int.toNat_lt (by omega)]
      omega
    obtain ⟨mv, Hmv⟩ : ∃ mv,
        mvs[_root_.Int.toNat (ofs - base)]? = some mv := by
      cases Hmv : mvs[_root_.Int.toNat (ofs - base)]? with
      | none =>
          exact False.elim
            (Nat.not_le_of_lt Hidx (List.getElem?_eq_none_iff.mp Hmv))
      | some mv => exact ⟨mv, rfl⟩
    have Hfrag :
        __points_to b base mvs q b ofs =
          some (DFracAgree.Frac.mk q mv) := by
      rw [__points_to, if_pos ⟨rfl, Hrange⟩, Hmv]
    rw [Hfrag] at Hinc
    have Hsim := SIM_CNT b ofs (by omega)
    cases Hsim <;> simp_all
    case sim_cnt_readable =>
      rename_i q' p' Qwf Qread Qwrite PERM RES
      unfold Mem.perm Mem.perm_order'
      rw [PERM]
      exact Qread
    case sim_empty =>
      rename_i RES
      rcases Hinc with ⟨z, Hz⟩
      cases z <;> contradiction
  · exact dvd_trans (align_size_chunk_divides chunk) Halign

theorem points_to_getN
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM_CNT : ∀ b ofs, 0 ≤ ofs →
      sim_cnt (p b ofs)
        (PMap.get b mem_tgt.mem_access ofs)
        (ZMap.get ofs (PMap.get b mem_tgt.mem_contents)))
    (chunk : memory_chunk) (b : block) (base : _root_.Int)
    (mvs : List memval) (q : Iris.Std.Qp)
    (Hbase : 0 ≤ base)
    (Hlength : mvs.length = size_chunk_nat chunk)
    (Hvalid : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_points_to b base mvs q))) :
    mvs = Mem.getN (size_chunk_nat chunk) base
      (PMap.get b mem_tgt.mem_contents) := by
  apply nth_error_ext
  intro idx
  by_cases Hidx : idx < mvs.length
  · cases Hmv : mvs[idx]? with
    | none =>
        exact False.elim
          (Nat.not_le_of_lt Hidx (List.getElem?_eq_none_iff.mp Hmv))
    | some mv =>
        have Hsize : idx < size_chunk_nat chunk := by omega
        rw [nth_error_getN _ _ _ idx Hsize]
        congr 1
        simpa only [Int.ofNat_eq_natCast] using
          (points_to_lookup p a s c mem_tgt SIM_CNT b base mvs q
            Hbase Hvalid idx mv Hidx Hmv).symm
  · have Hnone : mvs[idx]? = none :=
      List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt Hidx)
    rw [Hnone]
    symm
    apply List.getElem?_eq_none_iff.mpr
    rw [Mem.getN_length]
    omega

theorem points_to_load
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM_CNT : ∀ b ofs, 0 ≤ ofs →
      sim_cnt (p b ofs)
        (PMap.get b mem_tgt.mem_access ofs)
        (ZMap.get ofs (PMap.get b mem_tgt.mem_contents)))
    (chunk : memory_chunk) (b : block) (base : _root_.Int)
    (mvs : List memval) (q : Iris.Std.Qp)
    (Hbase : 0 ≤ base)
    (Hlength : mvs.length = size_chunk_nat chunk)
    (Hchange : Mem.change_check chunk mvs = false)
    (Hchunk : chunk ≠ Many64)
    (Halign : size_chunk chunk ∣ base)
    (Hvalid : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_points_to b base mvs q))) :
    Mem.load chunk mem_tgt b base = some (decode_val chunk mvs) := by
  have Hva := points_to_valid_access p a s c mem_tgt SIM_CNT chunk b base
    mvs q Hbase Hlength Halign Hvalid
  have Hget := points_to_getN p a s c mem_tgt SIM_CNT chunk b base
    mvs q Hbase Hlength Hvalid
  unfold Mem.load
  simp only [if_pos Hva]
  rw [← Hget]
  rw [pure_memval_good_decode mvs chunk mem_tgt Hchange Hchunk]

theorem base_captured
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM_CONC : ∀ ob,
      match ob with
      | some b => sim_concrete (c (some b))
          (PTree.get b mem_tgt.mem_concrete)
      | none => c none = some (Shot Ptrofs.zero))
    (b : block) (base : ptrofs)
    (Hvalid : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_has_base (some b) base))) :
    PTree.get b mem_tgt.mem_concrete =
      some (Ptrofs.unsigned base) := by
  let x : memUR := (((● p, ● a), s), c)
  let y : memUR := _has_base (some b) base
  have Hvalid' : Valid
      (op (α := memUR) x y) := by
    exact Hvalid
  dsimp [x, y] at Hvalid'
  unfold _has_base at Hvalid'
  change memValid (op (α := memUR)
    (((● p, ● a), s), c)
    ((((Iris.Discrete.CMRA.unit : _pointstoRA), (Iris.Discrete.CMRA.unit : _allocatedRA)),
      (Iris.Discrete.CMRA.unit : _blocksizeRA)), __has_base (some b) base)) at Hvalid'
  change memValid
    (((((● p) • (Iris.Discrete.CMRA.unit : _pointstoRA),
       (● a) • (Iris.Discrete.CMRA.unit : _allocatedRA)),
      s • (Iris.Discrete.CMRA.unit : _blocksizeRA)),
     c • __has_base (some b) base)) at Hvalid'
  have Hraw := Hvalid'.1
  have HC : ✓ (c (some b) • some (Shot base)) := by
    have HC0 := Hraw.2 (some b)
    simpa [__has_base] using HC0
  have HCeq := oneshot_valid_eq (c (some b)) base HC
  rcases sim_concrete_cases (SIM_CONC (some b)) with
      ⟨base', HCRES, HCONC⟩ | ⟨HCRES, HCONC⟩
  · rcases HCeq with HCeq | HCeq
    · rw [HCRES] at HCeq
      have Hshot := Option.some.inj HCeq
      have Hbase : base' = base :=
        Iris.Discrete.Agree.toAgree_inj (Csum.inr.inj Hshot)
      subst base'
      exact HCONC
    · rw [HCRES] at HCeq
      contradiction
  · rcases HCeq with HCeq | HCeq
    · rw [HCRES] at HCeq
      simp [Pending, Shot] at HCeq
    · rw [HCRES] at HCeq
      contradiction

theorem ptr_arith (i : int64) (a ofs : ptrofs)
    (HOFS : ofs = Ptrofs.sub (Ptrofs.of_int64 i) a)
    (BOUND : Ptrofs.unsigned a + Ptrofs.unsigned ofs ≤
      Ptrofs.max_unsigned) :
    Ptrofs.unsigned a + Ptrofs.unsigned ofs = Int64.unsigned i := by
  have Hmod : Ptrofs.modulus = Int64.modulus := by
    simp [Ptrofs.modulus, Ptrofs.wordsize, Int64.modulus,
      Archi.ptr64, wordModulus]
  have HI := Int64.unsigned_range i
  have HA := Ptrofs.unsigned_range a
  have Hiofs : Ptrofs.unsigned (Ptrofs.of_int64 i) =
      Int64.unsigned i := by
    unfold Ptrofs.of_int64
    apply Ptrofs.unsigned_repr
    constructor
    · exact HI.1
    · have Hmaxeq :
          Ptrofs.max_unsigned = Ptrofs.modulus - 1 := rfl
      rw [Hmaxeq, Hmod]
      omega
  have Hsub : Ptrofs.sub (Ptrofs.of_int64 i) a =
      Ptrofs.repr
        (Ptrofs.unsigned (Ptrofs.of_int64 i) - Ptrofs.unsigned a) := by
    unfold Ptrofs.sub wordSub Ptrofs.unsigned Ptrofs.intval Ptrofs.repr
    rfl
  rw [HOFS, Hsub, Ptrofs.unsigned_repr_eq, Hiofs] at BOUND ⊢
  by_cases Hle : Ptrofs.unsigned a ≤ Int64.unsigned i
  · have Hdiff :
        (Int64.unsigned i - Ptrofs.unsigned a) % Ptrofs.modulus =
          Int64.unsigned i - Ptrofs.unsigned a := by
      apply _root_.Int.emod_eq_of_lt
      · omega
      · rw [Hmod]
        omega
    rw [Hdiff]
    omega
  · have Hdiff :
        (Int64.unsigned i - Ptrofs.unsigned a) % Ptrofs.modulus =
          Ptrofs.modulus + Int64.unsigned i - Ptrofs.unsigned a := by
      rw [_root_.Int.emod_eq_add_self_emod]
      have Heq :
          Int64.unsigned i - Ptrofs.unsigned a + Ptrofs.modulus =
            Ptrofs.modulus + Int64.unsigned i - Ptrofs.unsigned a := by
        omega
      rw [Heq]
      apply _root_.Int.emod_eq_of_lt
      · omega
      · rw [Hmod]
        omega
    rw [Hdiff] at BOUND
    have Hmaxeq : Ptrofs.max_unsigned = Ptrofs.modulus - 1 := rfl
    rw [Hmaxeq, Hmod] at BOUND
    omega

@[rocq_alias ClightPlusMemIAproof_load.simF_load]
theorem simF_load :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemA.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (Ist (genv := genv))
      (fid MemName.load) := by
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
  iunfold MemA.load_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨%Hst_src, ASM⟩
  rcases u with ⟨chunk, vaddr, m, tg, q0, ofs, q1, mvs⟩
  icases ASM with ⟨%HPRE, LIVE, POINTS_TO⟩
  rcases HPRE with ⟨Hvarg, Hlength, Hchange, Hchunk, Halign⟩
  rw [← Hst_src, Hvarg]
  simp only [Any.upcast_downcast]
  iunfold Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT⟩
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

end ClightPlusMemIAproof_load

end

end ClightPlus
