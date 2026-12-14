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

/-! # Concrete-to-abstract memory-copy proof

Lean port of `mem/ClightPlusMemIAproof_memcpy.v`.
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

namespace ClightPlusMemIAproof_memcpy

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

@[rocq_alias ClightPlusMemIAproof_memcpy.Ist]
def Ist (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(∃ mem_tgt : Mem.mem, ∃ mem_src : memUR,
    (MemI.v_mem ↦tgt (((mem_tgt : Mem.mem)↑) : Any.t.{0})) ∗
    ⌜sim_mem mem_src mem_tgt⌝ ∗
    own (clightmemGS.clightmem_name «Σ») (ULift.up mem_src : ClightMemRA) ∗
    ((uninit ((1 : Iris.Std.Qp) / 2) ∗
        genv_permissions_uncaptured genv genv Pos.P1 ∗
        (Vnullptr ≃[m_null] Vnullptr)) ∨ init))

variable (SpMem : specmap.{0} «Σ»)

theorem points_to_auth_valid
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (b : block) (base : _root_.Int) (mvs : List memval) (q : Iris.Std.Qp)
    (Hvalid : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_points_to b base mvs q))) :
    __points_to b base mvs q ≼ p ∧ ✓ p := by
  unfold _points_to at Hvalid
  change memValid
    ((((● p) • Iris.Discrete.Auth.frag (__points_to b base mvs q),
       (● a) • (Iris.Discrete.CMRA.unit : _allocatedRA)),
      s • (Iris.Discrete.CMRA.unit : _blocksizeRA)),
     c • (Iris.Discrete.CMRA.unit : _blockaddressRA)) at Hvalid
  exact Iris.Discrete.Auth.both_valid_discrete.mp Hvalid.1.1.1.1

theorem points_to_included
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (b : block) (base : _root_.Int) (mvs : List memval) (q : Iris.Std.Qp)
    (Hvalid : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_points_to b base mvs q))) :
    __points_to b base mvs q ≼ p :=
  (points_to_auth_valid p a s c b base mvs q Hvalid).1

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
        (idx : _root_.Int) := by omega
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

theorem points_to_getN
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
        (_points_to b base mvs q))) :
    mvs = Mem.getN mvs.length base
      (PMap.get b mem_tgt.mem_contents) := by
  apply nth_error_ext
  intro idx
  by_cases Hidx : idx < mvs.length
  · cases Hmv : mvs[idx]? with
    | none =>
        exact False.elim
          (Nat.not_le_of_lt Hidx (List.getElem?_eq_none_iff.mp Hmv))
    | some mv =>
        rw [nth_error_getN _ _ _ idx Hidx]
        congr 1
        simpa only [Int.ofNat_eq_natCast] using!
          (points_to_lookup p a s c mem_tgt SIM_CNT b base mvs q
            Hbase Hvalid idx mv Hidx Hmv).symm
  · have Hnone : mvs[idx]? = none :=
      List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt Hidx)
    rw [Hnone]
    symm
    apply List.getElem?_eq_none_iff.mpr
    rw [Mem.getN_length]
    omega

theorem points_to_range_readable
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
        (_points_to b base mvs q))) :
    Mem.range_perm mem_tgt b base
      (base + _root_.Int.ofNat mvs.length) Cur Readable := by
  intro ofs Hlo Hhi
  have Hauth := points_to_auth_valid p a s c b base mvs q Hvalid
  have Hincb := discreteFunIncludedSpec1
    (__points_to b base mvs q) p b Hauth.1
  have Hinc := discreteFunIncludedSpec1
    (__points_to b base mvs q b) (p b) ofs Hincb
  have Hrange : base ≤ ofs ∧
      ofs < base + _root_.Int.ofNat mvs.length := ⟨Hlo, Hhi⟩
  have Hidx : _root_.Int.toNat (ofs - base) < mvs.length := by
    rw [_root_.Int.toNat_lt (by omega)]
    simp only [Int.ofNat_eq_natCast] at Hrange ⊢
    omega
  obtain ⟨mv, Hmv⟩ : ∃ mv,
      mvs[_root_.Int.toNat (ofs - base)]? = some mv := by
    cases Hmv : mvs[_root_.Int.toNat (ofs - base)]? with
    | none =>
        exact False.elim
          (Nat.not_le_of_lt Hidx (List.getElem?_eq_none_iff.mp Hmv))
    | some mv => exact ⟨mv, rfl⟩
  have Hfrag : __points_to b base mvs q b ofs =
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

theorem points_to_range_writable
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM_CNT : ∀ b ofs, 0 ≤ ofs →
      sim_cnt (p b ofs)
        (PMap.get b mem_tgt.mem_access ofs)
        (ZMap.get ofs (PMap.get b mem_tgt.mem_contents)))
    (b : block) (base : _root_.Int) (mvs : List memval)
    (Hbase : 0 ≤ base)
    (Hvalid : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_points_to b base mvs 1))) :
    Mem.range_perm mem_tgt b base
      (base + _root_.Int.ofNat mvs.length) Cur Writable := by
  intro ofs Hlo Hhi
  have Hauth := points_to_auth_valid p a s c b base mvs 1 Hvalid
  have Hincb := discreteFunIncludedSpec1
    (__points_to b base mvs 1) p b Hauth.1
  have Hinc := discreteFunIncludedSpec1
    (__points_to b base mvs 1 b) (p b) ofs Hincb
  have Hrange : base ≤ ofs ∧
      ofs < base + _root_.Int.ofNat mvs.length := ⟨Hlo, Hhi⟩
  have Hidx : _root_.Int.toNat (ofs - base) < mvs.length := by
    rw [_root_.Int.toNat_lt (by omega)]
    simp only [Int.ofNat_eq_natCast] at Hrange ⊢
    omega
  obtain ⟨mv, Hmv⟩ : ∃ mv,
      mvs[_root_.Int.toNat (ofs - base)]? = some mv := by
    cases Hmv : mvs[_root_.Int.toNat (ofs - base)]? with
    | none =>
        exact False.elim
          (Nat.not_le_of_lt Hidx (List.getElem?_eq_none_iff.mp Hmv))
    | some mv => exact ⟨mv, rfl⟩
  have Hfrag : __points_to b base mvs 1 b ofs =
      some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) mv) := by
    rw [__points_to, if_pos ⟨rfl, Hrange⟩, Hmv]
  rw [Hfrag] at Hinc
  have Hsim := SIM_CNT b ofs (by omega)
  cases Hsim <;> simp_all
  case sim_cnt_readable =>
    rename_i q' p' Qwf Qread Qwrite PERM RES
    have Hle := (some_to_frac_inc (1 : Iris.Std.Qp) q' mv
      (ZMap.get ofs (PMap.get b mem_tgt.mem_contents)) Hinc).1
    have Hq : q' = Q1 :=
      (Iris.Std.Qp.le_po).antisymm Qwf (by simpa [Q1] using! Hle)
    unfold Mem.perm Mem.perm_order'
    rw [PERM]
    exact Qwrite (by rw [Hq])
  case sim_empty =>
    rename_i RES
    rcases Hinc with ⟨z, Hz⟩
    cases z <;> contradiction

theorem points_to_full
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (b : block) (base : _root_.Int) (mvs : List memval)
    (Hvalid : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_points_to b base mvs 1))) :
    ∀ ofs, base ≤ ofs ∧ ofs < base + _root_.Int.ofNat mvs.length →
      p b ofs = __points_to b base mvs 1 b ofs := by
  intro ofs RANGE
  have Hauth := points_to_auth_valid p a s c b base mvs 1 Hvalid
  have Hincb := discreteFunIncludedSpec1
    (__points_to b base mvs 1) p b Hauth.1
  have Hinc := discreteFunIncludedSpec1
    (__points_to b base mvs 1 b) (p b) ofs Hincb
  have Hidx : _root_.Int.toNat (ofs - base) < mvs.length := by
    rw [_root_.Int.toNat_lt (by omega)]
    simp only [Int.ofNat_eq_natCast] at RANGE ⊢
    omega
  obtain ⟨mv, Hmv⟩ : ∃ mv,
      mvs[_root_.Int.toNat (ofs - base)]? = some mv := by
    cases Hmv : mvs[_root_.Int.toNat (ofs - base)]? with
    | none =>
        exact False.elim
          (Nat.not_le_of_lt Hidx (List.getElem?_eq_none_iff.mp Hmv))
    | some mv => exact ⟨mv, rfl⟩
  have Hfrag : __points_to b base mvs 1 b ofs =
      some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) mv) := by
    rw [__points_to, if_pos ⟨rfl, RANGE⟩, Hmv]
  rw [Hfrag] at Hinc ⊢
  exact one_frac_agree mv (p b ofs) (Hauth.2 b ofs) Hinc

theorem points_to_loadbytes
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM_CNT : ∀ b ofs, 0 ≤ ofs →
      sim_cnt (p b ofs)
        (PMap.get b mem_tgt.mem_access ofs)
        (ZMap.get ofs (PMap.get b mem_tgt.mem_contents)))
    (b : block) (base sz : _root_.Int) (mvs : List memval) (q : Iris.Std.Qp)
    (Hbase : 0 ≤ base) (Hsz : 0 ≤ sz)
    (Hlength : mvs.length = sz.toNat)
    (Hvalid : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_points_to b base mvs q))) :
    Mem.loadbytes mem_tgt b base sz = some mvs := by
  have HlenZ : _root_.Int.ofNat mvs.length = sz := by
    rw [Hlength]
    exact _root_.Int.toNat_of_nonneg Hsz
  have Hrange : Mem.range_perm mem_tgt b base (base + sz)
      Cur Readable := by
    rw [← HlenZ]
    exact points_to_range_readable p a s c mem_tgt SIM_CNT b base mvs q
      Hbase Hvalid
  have Hget := points_to_getN p a s c mem_tgt SIM_CNT b base mvs q
    Hbase Hvalid
  unfold Mem.loadbytes
  rw [if_pos Hrange]
  rw [← Hlength, ← Hget]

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
  unfold _has_base at Hvalid
  change memValid
    ((((● p) • (Iris.Discrete.CMRA.unit : _pointstoRA),
       (● a) • (Iris.Discrete.CMRA.unit : _allocatedRA)),
      s • (Iris.Discrete.CMRA.unit : _blocksizeRA)),
     c • __has_base (some b) base) at Hvalid
  have HC : ✓ (c (some b) • some (Shot base)) := by
    simpa [__has_base] using! Hvalid.1.2 (some b)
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
    · have Hmaxeq : Ptrofs.max_unsigned = Ptrofs.modulus - 1 := rfl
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

theorem to_ptr_long_valid
    (mem : Mem.mem) (b : block) (base ofs : ptrofs) (i : int64)
    (Hneq : Int64.eq i Int64.zero = false)
    (Hconc : PTree.get b mem.mem_concrete =
      some (Ptrofs.unsigned base))
    (Haddr : Int64.unsigned i =
      Ptrofs.unsigned base + Ptrofs.unsigned ofs)
    (Hvalid : Mem.valid_pointer mem b (Ptrofs.unsigned ofs) = true) :
    Mem.to_ptr (Vlong i) mem = some (Vptr b ofs) := by
  have HP2I : Mem.ptr2int b (Ptrofs.unsigned ofs) mem =
      some (Int64.unsigned i) := by
    unfold Mem.ptr2int
    rw [Hconc]
    simp [Haddr]
  have Hrange : 0 ≤ Ptrofs.unsigned ofs ∧
      Ptrofs.unsigned ofs ≤ Ptrofs.max_unsigned := by
    have H := Ptrofs.unsigned_range ofs
    have Hmax : Ptrofs.max_unsigned = Ptrofs.modulus - 1 := rfl
    rw [Hmax]
    omega
  have HD := Mem.ptr2int_to_denormalize b (Ptrofs.unsigned ofs) mem
    (Int64.unsigned i) HP2I Hrange Hvalid
  unfold Mem.to_ptr
  simp [Archi.ptr64, Hneq, HD, Ptrofs.repr_unsigned]

theorem points_to_to_ptr
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM_CNT : ∀ b ofs, 0 ≤ ofs →
      sim_cnt (p b ofs)
        (PMap.get b mem_tgt.mem_access ofs)
        (ZMap.get ofs (PMap.get b mem_tgt.mem_contents)))
    (SIM_CONC : ∀ ob,
      match ob with
      | some b => sim_concrete (c (some b))
          (PTree.get b mem_tgt.mem_concrete)
      | none => c none = some (Shot Ptrofs.zero))
    (vaddr : val) (m : metadata) (b : block) (ofs : ptrofs)
    (mvs : List memval) (q : Iris.Std.Qp)
    (Hblk : m.blk = some b)
    (Hbound : Ptrofs.unsigned ofs + _root_.Int.ofNat mvs.length ≤ m.sz)
    (Hlenpos : 0 < _root_.Int.ofNat mvs.length)
    (Hpoints_to_is_ptr : is_ptr_val vaddr = true)
    (Hpoint_notnull : vaddr ≠ Vnullptr)
    (HvalidCnt : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_points_to b (Ptrofs.unsigned ofs) mvs q))) :
    iprop(own (clightmemGS.clightmem_name «Σ»)
        (ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA) ∗
      _has_offset («Σ» := «Σ») vaddr m ofs) ⊢
      iprop(⌜Mem.to_ptr vaddr mem_tgt = some (Vptr b ofs)⌝) := by
  iintro ⟨MEMOWN, OFF_P⟩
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
      have Hsum : Ptrofs.unsigned base + Ptrofs.unsigned ofs ≤
          Ptrofs.max_unsigned := by
        have Hlen0 : 0 ≤ _root_.Int.ofNat mvs.length := by omega
        omega
      have Haddr := ptr_arith i base ofs HOFF.1 Hsum
      have Hconc := base_captured p a s c mem_tgt SIM_CONC b base
        HvalidBase'
      have HreadRange := points_to_range_readable p a s c mem_tgt SIM_CNT
        b (Ptrofs.unsigned ofs) mvs q (Ptrofs.unsigned_range ofs).1
        HvalidCnt
      have Hread : Mem.perm mem_tgt b (Ptrofs.unsigned ofs) Cur Readable :=
        HreadRange (Ptrofs.unsigned ofs) (by omega) (by omega)
      have Hnonempty : Mem.perm mem_tgt b (Ptrofs.unsigned ofs)
          Cur Nonempty :=
        Mem.perm_implies mem_tgt b (Ptrofs.unsigned ofs) Cur Readable
          Nonempty Hread (perm_any_N Readable)
      have HvalidPointer :
          Mem.valid_pointer mem_tgt b (Ptrofs.unsigned ofs) = true :=
        (Mem.valid_pointer_nonempty_perm mem_tgt b
          (Ptrofs.unsigned ofs)).mpr Hnonempty
      exact to_ptr_long_valid mem_tgt b base ofs i Hieq Hconc Haddr.symm
        HvalidPointer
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
      simp [Mem.to_ptr]

theorem points_to_ranges_compatible
    (b_src b_dst : block) (base_src base_dst : _root_.Int)
    (mvs_src mvs_dst : List memval) (qp : Iris.Std.Qp)
    (Hlen : mvs_src.length = mvs_dst.length)
    (Hlenpos : 0 < _root_.Int.ofNat mvs_src.length)
    (Hvalid : Valid
      (op (α := memUR)
        (_points_to b_src base_src mvs_src qp)
        (_points_to b_dst base_dst mvs_dst 1))) :
    base_src + _root_.Int.ofNat mvs_src.length ≤ base_dst ∨
      base_dst + _root_.Int.ofNat mvs_dst.length ≤ base_src ∨
      b_src ≠ b_dst := by
  have Hauth : ✓
      ((Iris.Discrete.Auth.frag
          (__points_to b_src base_src mvs_src qp) : _pointstoRA) •
        Iris.Discrete.Auth.frag
          (__points_to b_dst base_dst mvs_dst 1)) := by
    simpa [_points_to, Iris.Discrete.CMRA.unit_left_id] using! Hvalid.1.1.1.1
  have Hfrag : ✓
      (__points_to b_src base_src mvs_src qp •
        __points_to b_dst base_dst mvs_dst 1) :=
    Iris.Discrete.Auth.frag_op_valid.mp Hauth
  have Hdstpos : 0 < _root_.Int.ofNat mvs_dst.length := by
    rw [← Hlen]
    exact Hlenpos
  have Hcontra (x : _root_.Int)
      (HSrange : base_src ≤ x ∧
        x < base_src + _root_.Int.ofNat mvs_src.length)
      (HDrange : base_dst ≤ x ∧
        x < base_dst + _root_.Int.ofNat mvs_dst.length)
      (Hb : b_src = b_dst) : False := by
    subst b_dst
    have HSidx : _root_.Int.toNat (x - base_src) < mvs_src.length := by
      rw [_root_.Int.toNat_lt (by omega)]
      simp only [Int.ofNat_eq_natCast] at HSrange ⊢
      omega
    obtain ⟨mv_src, HmvSrc⟩ : ∃ mv_src,
        mvs_src[_root_.Int.toNat (x - base_src)]? = some mv_src := by
      cases HmvSrc : mvs_src[_root_.Int.toNat (x - base_src)]? with
      | none =>
          exact False.elim
            (Nat.not_le_of_lt HSidx
              (List.getElem?_eq_none_iff.mp HmvSrc))
      | some mv_src => exact ⟨mv_src, rfl⟩
    have HDidx : _root_.Int.toNat (x - base_dst) < mvs_dst.length := by
      rw [_root_.Int.toNat_lt (by omega)]
      simp only [Int.ofNat_eq_natCast] at HDrange ⊢
      omega
    obtain ⟨mv_dst, HmvDst⟩ : ∃ mv_dst,
        mvs_dst[_root_.Int.toNat (x - base_dst)]? = some mv_dst := by
      cases HmvDst : mvs_dst[_root_.Int.toNat (x - base_dst)]? with
      | none =>
          exact False.elim
            (Nat.not_le_of_lt HDidx
              (List.getElem?_eq_none_iff.mp HmvDst))
      | some mv_dst => exact ⟨mv_dst, rfl⟩
    have HS : __points_to b_src base_src mvs_src qp b_src x =
        some (DFracAgree.Frac.mk qp mv_src) := by
      rw [__points_to, if_pos ⟨rfl, HSrange⟩, HmvSrc]
    have HD : __points_to b_src base_dst mvs_dst 1 b_src x =
        some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) mv_dst) := by
      rw [__points_to, if_pos ⟨rfl, HDrange⟩, HmvDst]
    have Hv := Hfrag b_src x
    change ✓ ((__points_to b_src base_src mvs_src qp b_src x) •
      (__points_to b_src base_dst mvs_dst 1 b_src x)) at Hv
    rw [HS, HD] at Hv
    have Hv' : ✓ (DFracAgree.Frac.mk qp mv_src •
        DFracAgree.Frac.mk (1 : Iris.Std.Qp) mv_dst) := by
      exact Hv
    have Hproper :=
      (DFracAgree.Frac.op_valid qp mv_src (1 : Iris.Std.Qp) mv_dst).mp Hv'
    have Hle : qp + (1 : Iris.Std.Qp) ≤ (1 : Iris.Std.Qp) := Hproper.1
    exact (Iris.Std.Qp.not_add_le_r qp 1) Hle
  by_cases Hb : b_src = b_dst
  · subst b_dst
    by_cases HsrcFirst :
        base_src + _root_.Int.ofNat mvs_src.length ≤ base_dst
    · exact Or.inl HsrcFirst
    · right
      by_cases HdstFirst :
          base_dst + _root_.Int.ofNat mvs_dst.length ≤ base_src
      · exact Or.inl HdstFirst
      · exfalso
        by_cases Hlt : base_src < base_dst
        · exact Hcontra base_dst
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
        · exact Hcontra base_src
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
  · exact Or.inr (Or.inr Hb)

def store_points (p : __pointstoRA) (b : block)
    (base : _root_.Int) (mvs : List memval) : __pointstoRA :=
  update p b (fun ofs =>
    if base ≤ ofs ∧ ofs < base + _root_.Int.ofNat mvs.length then
      match mvs[_root_.Int.toNat (ofs - base)]? with
      | some mv => some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) mv)
      | none => Iris.Discrete.CMRA.unit
    else p b ofs)

theorem sim_cnt_store
    (old old_frag new : memval)
    (res : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO))
    (perm : perm_kind → Option permission)
    (Hsim : sim_cnt res perm old)
    (Hfull : res = some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) old_frag)) :
    sim_cnt (some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) new)) perm new := by
  cases Hsim <;> simp_all
  case sim_cnt_readable =>
    rename_i q p Qwf Qread Qwrite PERM RES
    have Hq : q = (1 : Iris.Std.Qp) :=
      Iris.Discrete.DFrac.own.inj (congrArg Prod.fst Hfull)
    refine sim_cnt.sim_cnt_readable
      (res := some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) new))
      (q := (1 : Iris.Std.Qp)) (mv := new) (perm := perm) (p := p)
      rfl ?_ PERM Qread ?_
    · simp [Q1]
    · intro _
      exact Qwrite (by simpa [Q1] using! Hq)

theorem sim_mem_store
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM_CNT : ∀ b ofs, 0 ≤ ofs →
      sim_cnt (p b ofs)
        (PMap.get b mem_tgt.mem_access ofs)
        (ZMap.get ofs (PMap.get b mem_tgt.mem_contents)))
    (SIM_CONC : ∀ ob,
      match ob with
      | some b => sim_concrete (c (some b))
          (PTree.get b mem_tgt.mem_concrete)
      | none => c none = some (Shot Ptrofs.zero))
    (SIM_ALLOC : ∀ ob,
      match ob with
      | some b =>
          sim_allocated (a b) (s (some b))
              (PMap.get b mem_tgt.mem_access)
              (PMap.get b mem_tgt.mem_contents) ∧
            (Ple mem_tgt.nextblock b → s (some b) = some Pending) ∧
            s (some b) ≠ Iris.Discrete.CMRA.unit
      | none => s none = some (Shot 0))
    (SIM_CA : ∀ b ofs q mv sz,
      0 ≤ ofs ∧ ofs < sz →
      p b ofs = some (q, mv) →
      s (some b) = some (Shot sz) →
      ∃ q2 tg, a b = some (q2, tg))
    (b : block) (base : _root_.Int) (old new : List memval)
    (Hbase : 0 ≤ base) (HEQ : old.length = new.length)
    (HFULL : ∀ ofs,
      base ≤ ofs ∧ ofs < base + _root_.Int.ofNat old.length →
        p b ofs = __points_to b base old 1 b ofs) :
    sim_mem
      (((● store_points p b base new, ● a), s), c)
      (Mem.storeMem mem_tgt b base new) := by
  constructor
  · intro b0 ofs Hofs
    by_cases Hb : b0 = b
    · subst b0
      unfold store_points
      rw [update_same_blk]
      simp only [Mem.storeMem, Mem.storeContents, PMap.gss]
      by_cases Hin : base ≤ ofs ∧
          ofs < base + _root_.Int.ofNat new.length
      · rw [if_pos Hin]
        have HidxNew : _root_.Int.toNat (ofs - base) < new.length := by
          rw [_root_.Int.toNat_lt (by omega)]
          simp only [Int.ofNat_eq_natCast] at Hin ⊢
          omega
        obtain ⟨newmv, Hnew⟩ : ∃ newmv,
            new[_root_.Int.toNat (ofs - base)]? = some newmv := by
          cases Hnew : new[_root_.Int.toNat (ofs - base)]? with
          | none =>
              exact False.elim
                (Nat.not_le_of_lt HidxNew
                  (List.getElem?_eq_none_iff.mp Hnew))
          | some newmv => exact ⟨newmv, rfl⟩
        rw [Hnew]
        have HoldRange : base ≤ ofs ∧
            ofs < base + _root_.Int.ofNat old.length := by
          rw [HEQ]
          exact Hin
        have HidxOld : _root_.Int.toNat (ofs - base) < old.length := by
          rw [_root_.Int.toNat_lt (by omega)]
          simp only [Int.ofNat_eq_natCast] at HoldRange ⊢
          omega
        obtain ⟨oldmv, Hold⟩ : ∃ oldmv,
            old[_root_.Int.toNat (ofs - base)]? = some oldmv := by
          cases Hold : old[_root_.Int.toNat (ofs - base)]? with
          | none =>
              exact False.elim
                (Nat.not_le_of_lt HidxOld
                  (List.getElem?_eq_none_iff.mp Hold))
          | some oldmv => exact ⟨oldmv, rfl⟩
        have HfragOld : __points_to b base old 1 b ofs =
            some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) oldmv) := by
          rw [__points_to, if_pos ⟨rfl, HoldRange⟩, Hold]
        have Hpold := HFULL ofs HoldRange
        rw [HfragOld] at Hpold
        have Hsim := sim_cnt_store
          (ZMap.get ofs (PMap.get b mem_tgt.mem_contents)) oldmv newmv
          (p b ofs)
          (PMap.get b mem_tgt.mem_access ofs) (SIM_CNT b ofs Hofs) Hpold
        have Hcontent := setN_inside ofs new base
          (PMap.get b mem_tgt.mem_contents) newmv Hin Hnew
        rw [Hcontent]
        exact Hsim
      · rw [if_neg Hin]
        have Hout : ofs < base ∨
            ofs ≥ base + _root_.Int.ofNat new.length := by omega
        rw [Mem.setN_outside new (PMap.get b mem_tgt.mem_contents)
          base ofs Hout]
        exact SIM_CNT b ofs Hofs
    · unfold store_points
      rw [update_diff_blk p b b0 _ (Ne.symm Hb)]
      simp only [Mem.storeMem, Mem.storeContents]
      rw [PMap.gso b0 b _ mem_tgt.mem_contents Hb]
      exact SIM_CNT b0 ofs Hofs
  · intro ob
    simpa [Mem.storeMem] using! SIM_CONC ob
  · intro ob
    cases ob with
    | none => simpa [Mem.storeMem] using! SIM_ALLOC none
    | some b0 =>
        rcases SIM_ALLOC (some b0) with ⟨HALLOC, HNEXT, HSIZE⟩
        refine ⟨?_, ?_, HSIZE⟩
        · by_cases Hb : b0 = b
          · subst b0
            simp only [Mem.storeMem, Mem.storeContents, PMap.gss]
            cases HALLOC with
            | sim_allocated_empty RES =>
                exact sim_allocated.sim_allocated_empty
                  (res := a b) (sres := s (some b))
                  (perm := PMap.get b mem_tgt.mem_access)
                  (cnt := Mem.setN new base
                    (PMap.get b mem_tgt.mem_contents)) RES
            | sim_allocated_nonempty q tag sz init minp RES SRES DYNAMIC
                COMMON Qwf Qnonempty Qfree PERMinrange PERMoutrange =>
                refine sim_allocated.sim_allocated_nonempty
                  (res := a b) (sres := s (some b))
                  (perm := PMap.get b mem_tgt.mem_access)
                  (cnt := Mem.setN new base
                    (PMap.get b mem_tgt.mem_contents))
                  (q := q) (tag := tag)
                  (sz := sz) (init := init) (minp := minp)
                  RES SRES ?_ COMMON Qwf Qnonempty Qfree
                  PERMinrange PERMoutrange
                intro HDynamic
                have HD := DYNAMIC HDynamic
                constructor
                · rw [Mem.getN_setN_outside]
                  · exact HD.1
                  · left
                    rw [← size_chunk_conv]
                    omega
                · exact HD.2
          · simp only [Mem.storeMem, Mem.storeContents]
            rw [PMap.gso b0 b _ mem_tgt.mem_contents Hb]
            exact HALLOC
        · simpa [Mem.storeMem] using! HNEXT
  · intro b0 ofs q mv sz RANGE PRES SRES
    by_cases Hb : b0 = b
    · subst b0
      unfold store_points at PRES
      rw [update_same_blk] at PRES
      by_cases Hin : base ≤ ofs ∧
          ofs < base + _root_.Int.ofNat new.length
      · rw [if_pos Hin] at PRES
        have HoldRange : base ≤ ofs ∧
            ofs < base + _root_.Int.ofNat old.length := by
          rw [HEQ]
          exact Hin
        have HidxOld : _root_.Int.toNat (ofs - base) < old.length := by
          rw [_root_.Int.toNat_lt (by omega)]
          simp only [Int.ofNat_eq_natCast] at HoldRange ⊢
          omega
        obtain ⟨oldmv, Hold⟩ : ∃ oldmv,
            old[_root_.Int.toNat (ofs - base)]? = some oldmv := by
          cases Hold : old[_root_.Int.toNat (ofs - base)]? with
          | none =>
              exact False.elim
                (Nat.not_le_of_lt HidxOld
                  (List.getElem?_eq_none_iff.mp Hold))
          | some oldmv => exact ⟨oldmv, rfl⟩
        have HfragOld : __points_to b base old 1 b ofs =
            some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) oldmv) := by
          rw [__points_to, if_pos ⟨rfl, HoldRange⟩, Hold]
        have Hpold := HFULL ofs HoldRange
        rw [HfragOld] at Hpold
        exact SIM_CA b ofs (Iris.Discrete.DFrac.own 1) (Agree.toAgree oldmv)
          sz RANGE Hpold SRES
      · rw [if_neg Hin] at PRES
        exact SIM_CA b ofs q mv sz RANGE PRES SRES
    · unfold store_points at PRES
      rw [update_diff_blk p b b0 _ (Ne.symm Hb)] at PRES
      exact SIM_CA b0 ofs q mv sz RANGE PRES SRES

theorem store_points_self
    (p : __pointstoRA) (b : block) (base : _root_.Int)
    (mvs : List memval)
    (HFULL : ∀ ofs,
      base ≤ ofs ∧ ofs < base + _root_.Int.ofNat mvs.length →
        p b ofs = __points_to b base mvs 1 b ofs) :
    store_points p b base mvs = p := by
  funext b0 ofs
  by_cases Hb : b0 = b
  · subst b0
    unfold store_points
    rw [update_same_blk]
    by_cases Hin : base ≤ ofs ∧
        ofs < base + _root_.Int.ofNat mvs.length
    · rw [if_pos Hin, HFULL ofs Hin]
      rw [__points_to, if_pos ⟨rfl, Hin⟩]
      have Hidx : _root_.Int.toNat (ofs - base) < mvs.length := by
        rw [_root_.Int.toNat_lt (by omega)]
        simp only [Int.ofNat_eq_natCast] at Hin ⊢
        omega
      cases Hmv : mvs[_root_.Int.toNat (ofs - base)]? with
      | none =>
          exact False.elim
            (Nat.not_le_of_lt Hidx (List.getElem?_eq_none_iff.mp Hmv))
      | some mv => rfl
    · rw [if_neg Hin]
  · unfold store_points
    rw [update_diff_blk p b b0 _ (Ne.symm Hb)]

theorem sim_mem_store_self
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM_CNT : ∀ b ofs, 0 ≤ ofs →
      sim_cnt (p b ofs)
        (PMap.get b mem_tgt.mem_access ofs)
        (ZMap.get ofs (PMap.get b mem_tgt.mem_contents)))
    (SIM_CONC : ∀ ob,
      match ob with
      | some b => sim_concrete (c (some b))
          (PTree.get b mem_tgt.mem_concrete)
      | none => c none = some (Shot Ptrofs.zero))
    (SIM_ALLOC : ∀ ob,
      match ob with
      | some b =>
          sim_allocated (a b) (s (some b))
              (PMap.get b mem_tgt.mem_access)
              (PMap.get b mem_tgt.mem_contents) ∧
            (Ple mem_tgt.nextblock b → s (some b) = some Pending) ∧
            s (some b) ≠ Iris.Discrete.CMRA.unit
      | none => s none = some (Shot 0))
    (SIM_CA : ∀ b ofs q mv sz,
      0 ≤ ofs ∧ ofs < sz →
      p b ofs = some (q, mv) →
      s (some b) = some (Shot sz) →
      ∃ q2 tg, a b = some (q2, tg))
    (b : block) (base : _root_.Int) (mvs : List memval)
    (Hbase : 0 ≤ base)
    (HFULL : ∀ ofs,
      base ≤ ofs ∧ ofs < base + _root_.Int.ofNat mvs.length →
        p b ofs = __points_to b base mvs 1 b ofs) :
    sim_mem (((● p, ● a), s), c)
      (Mem.storeMem mem_tgt b base mvs) := by
  have Hsim := sim_mem_store p a s c mem_tgt SIM_CNT SIM_CONC SIM_ALLOC
    SIM_CA b base mvs mvs Hbase rfl HFULL
  rw [store_points_self p b base mvs HFULL] at Hsim
  exact Hsim

@[rocq_alias ClightPlusMemIAproof_memcpy.simF_memcpy]
theorem simF_memcpy :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemA.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (Ist (genv := genv))
      (fid MemName.memcpy) := by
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
    iunfold Ist in IST
    icases IST as (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT⟩
    cNormT
    iapply wsim_tau_tgt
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
      cNormT
      cNormS
      iapply wsim_choose_src
      iexists (((Vundef : val)↑) : Any.t.{0})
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
                cNormT
                iapply wsim_sget_tgt
                isplitl [MEM]
                · iexact MEM
                · iintro MEM
                  cNormT
                  rw [HtoPtrDst, HtoPtrSrc]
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
                  cNormT
                  rw [Hload]
                  cNormT
                  rw [Hstore]
                  cNormT
                  let mem_tgt' := Mem.storeMem mem_tgt b_dst
                    (Ptrofs.unsigned ofs_dst) mvs_src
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
                      ((((Iris.Discrete.Auth.authFull (F := Iris.Discrete.PNat) p) •
                            Iris.Discrete.Auth.frag (F := Iris.Discrete.PNat)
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
                          (((((● p) • Iris.Discrete.Auth.frag (F := Iris.Discrete.PNat)
                                    (__points_to b_dst
                                      (Ptrofs.unsigned ofs_dst) mvs_dst 1),
                                  (Iris.Discrete.Auth.authFull (F := Iris.Discrete.PNat) a) •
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
                    cNormT
                    cNormS
                    iapply wsim_choose_src
                    iexists (((Vundef : val)↑) : Any.t.{0})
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
                      · iunfold Ist
                        iexists mem_tgt'
                        iexists mem_src'
                        isplitl [MEM]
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
      iunfold Ist in IST
      icases IST as (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT⟩
      cNormT
      iapply wsim_tau_tgt
      cNormT
      unfold MemI.memcpy
      by_cases Hzero : sz = 0
      · simp only [Hzero, ↓reduceIte] at ⊢
        cNormT
        cNormS
        iapply wsim_choose_src
        iexists (((Vundef : val)↑) : Any.t.{0})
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
              cNormT
              iapply wsim_sget_tgt
              isplitl [MEM]
              · iexact MEM
              · iintro MEM
                cNormT
                rw [HtoPtr]
                cNormT
                have Hguard : ¬ (((¬ al = 1 ∧ ¬ al = 2) ∧
                    ¬ al = 4) ∧ ¬ al = 8) := by
                  tauto
                simp [Hsz, HalSz, HalDst, Hguard]
                cNormT
                rw [Hload]
                cNormT
                rw [Hstore]
                cNormT
                let mem_tgt' := Mem.storeMem mem_tgt b
                  (Ptrofs.unsigned ofs_dst) mvs_dst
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
                  cNormT
                  cNormS
                  iapply wsim_choose_src
                  iexists (((Vundef : val)↑) : Any.t.{0})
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
                    · iunfold Ist
                      iexists mem_tgt'
                      iexists ((((● p, ● a), s), c) : memUR)
                      isplitl [MEM]
                      · iexact MEM
                      · isplitl []
                        · ipure_intro
                          exact Hsim_mem'
                        · isplitl [MEMOWN]
                          · iexact MEMOWN
                          · iexact INIT
    · exact PEmpty.elim u

end ClightPlusMemIAproof_memcpy

end
end ClightPlus
