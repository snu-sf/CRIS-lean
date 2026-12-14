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

/-! # Concrete-to-abstract memory-store proof

Lean port of `mem/ClightPlusMemIAproof_store.v`.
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

namespace ClightPlusMemIAproof_store

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

@[rocq_alias ClightPlusMemIAproof_store.Ist]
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

theorem points_to_valid_access_write
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM_CNT : ∀ b ofs, 0 ≤ ofs →
      sim_cnt (p b ofs)
        (PMap.get b mem_tgt.mem_access ofs)
        (ZMap.get ofs (PMap.get b mem_tgt.mem_contents)))
    (chunk : memory_chunk) (b : block) (base : _root_.Int)
    (mvs : List memval)
    (Hbase : 0 ≤ base)
    (Hlength : mvs.length = size_chunk_nat chunk)
    (Halign : size_chunk chunk ∣ base)
    (Hvalid : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_points_to b base mvs 1))) :
    Mem.valid_access mem_tgt chunk b base Writable := by
  constructor
  · intro ofs Hlo Hhi
    have Hauth := points_to_auth_valid p a s c b base mvs 1 Hvalid
    have Hincb := discreteFunIncludedSpec1
      (__points_to b base mvs 1) p b Hauth.1
    have Hinc := discreteFunIncludedSpec1
      (__points_to b base mvs 1 b) (p b) ofs Hincb
    have Hrange : base ≤ ofs ∧
        ofs < base + _root_.Int.ofNat mvs.length := by
      constructor
      · exact Hlo
      · rw [Hlength, ← size_chunk_conv]
        exact Hhi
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
  · exact dvd_trans (align_size_chunk_divides chunk) Halign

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
    simpa [__has_base] using! HC0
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

@[rocq_alias ClightPlusMemIAproof_store.simF_store]
theorem simF_store :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemA.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (Ist (genv := genv))
      (fid MemName.store) := by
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
  iunfold MemA.store_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨%Hst_src, ASM⟩
  rcases u with ⟨chunk, vaddr, m, ofs, tg, q, v_new⟩
  icases ASM as (mvs_old) ⟨%HPRE, LIVE, POINTS_TO⟩
  rcases HPRE with ⟨Hvarg, Hlength, Halign⟩
  rw [← Hst_src, Hvarg]
  simp only [Any.upcast_downcast]
  iunfold Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT⟩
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
                ((((Iris.Discrete.Auth.authFull (F := Iris.Discrete.PNat) p) •
                      Iris.Discrete.Auth.frag (F := Iris.Discrete.PNat)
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
                    (((((● p) • Iris.Discrete.Auth.frag (F := Iris.Discrete.PNat)
                              (__points_to b (Ptrofs.unsigned ofs) mvs_old 1),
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

end ClightPlusMemIAproof_store

end

end ClightPlus
