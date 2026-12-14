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

/-! # Concrete-to-abstract pointer-subtraction proof

Lean port of `mem/ClightPlusMemIAproof_subptr.v`.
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

namespace ClightPlusMemIAproof_subptr

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

@[rocq_alias ClightPlusMemIAproof_subptr.Ist]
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

theorem of_int64_sub (i j : int64) :
    Ptrofs.of_int64 (Int64.sub i j) =
      Ptrofs.sub (Ptrofs.of_int64 i) (Ptrofs.of_int64 j) := by
  apply word_ext
  simp only [Ptrofs.of_int64, Int64.sub, Ptrofs.sub, wordSub,
    Ptrofs.repr, wordRepr, Int64.unsigned, Int64.intval,
    Ptrofs.wordsize, Archi.ptr64, if_true]
  rw [_root_.Int.emod_emod]
  let M := wordModulus 64
  change _root_.Int.ModEq M (i.intval - j.intval)
    (i.intval % M - j.intval % M)
  unfold _root_.Int.ModEq
  rw [_root_.Int.sub_emod]

theorem offsets_sub_eq (i j : int64) (base oi oj : ptrofs)
    (HI : oi = Ptrofs.sub (Ptrofs.of_int64 i) base)
    (HJ : oj = Ptrofs.sub (Ptrofs.of_int64 j) base) :
    Ptrofs.of_int64 (Int64.sub i j) = Ptrofs.sub oi oj := by
  rw [of_int64_sub, HI, HJ]
  symm
  simpa only [Ptrofs.sub_add_opp] using
    (Ptrofs.sub_shifted (Ptrofs.of_int64 i)
      (Ptrofs.of_int64 j) (Ptrofs.neg base))

theorem of_int64_repr_add (base ofs : ptrofs) :
    Ptrofs.of_int64
        (Int64.repr (Ptrofs.unsigned base + Ptrofs.unsigned ofs)) =
      Ptrofs.add base ofs := by
  apply word_ext
  simp only [Ptrofs.of_int64, Int64.repr, Ptrofs.add, wordAdd,
    Ptrofs.repr, wordRepr, Int64.unsigned, Int64.intval,
    Ptrofs.unsigned, Ptrofs.intval, Ptrofs.wordsize, Archi.ptr64, if_true]
  rw [_root_.Int.emod_emod]

theorem ptr_offset_repr (base ofs : ptrofs) :
    ofs = Ptrofs.sub
      (Ptrofs.of_int64
        (Int64.repr (Ptrofs.unsigned base + Ptrofs.unsigned ofs))) base := by
  rw [of_int64_repr_add]
  rw [Ptrofs.sub_add_l, Ptrofs.sub_idem, Ptrofs.add_zero_l]

theorem mixed_sub_left (i : int64) (base ofs oi : ptrofs)
    (HI : oi = Ptrofs.sub (Ptrofs.of_int64 i) base) :
    Ptrofs.of_int64 (Int64.sub
        (Int64.repr (Ptrofs.unsigned base + Ptrofs.unsigned ofs)) i) =
      Ptrofs.sub ofs oi :=
  offsets_sub_eq _ _ base ofs oi (ptr_offset_repr base ofs) HI

theorem mixed_sub_right (i : int64) (base oi ofs : ptrofs)
    (HI : oi = Ptrofs.sub (Ptrofs.of_int64 i) base) :
    Ptrofs.of_int64 (Int64.sub i
        (Int64.repr (Ptrofs.unsigned base + Ptrofs.unsigned ofs))) =
      Ptrofs.sub oi ofs :=
  offsets_sub_eq _ _ base oi ofs HI (ptr_offset_repr base ofs)

theorem to_int_ptr
    (mem : Mem.mem) (b : block) (base ofs : ptrofs)
    (Hconc : PTree.get b mem.mem_concrete =
      some (Ptrofs.unsigned base)) :
    to_int_val mem (Vptr b ofs) =
      Vlong (Int64.repr
        (Ptrofs.unsigned base + Ptrofs.unsigned ofs)) := by
  unfold to_int_val option_to_val Mem.to_int Mem.ptr2int_v Mem.ptr2int
  simp [Hconc, Archi.ptr64]

theorem denormalize_same_block_offset
    (mem : Mem.mem) (b : block) (base ofs : ptrofs)
    (addr z : _root_.Int)
    (Hconc : PTree.get b mem.mem_concrete =
      some (Ptrofs.unsigned base))
    (Haddr : addr = Ptrofs.unsigned base + Ptrofs.unsigned ofs)
    (HD : Mem.denormalize addr mem = some (b, z)) :
    Ptrofs.repr z = ofs := by
  unfold Mem.denormalize at HD
  obtain ⟨b0, a, Hget, Haux⟩ :=
    PTree.gselectf (fun b _ => Mem.denormalize_aux addr mem b)
      mem.mem_concrete (b, z) HD
  unfold Mem.denormalize_aux at Haux
  simp only [Hget] at Haux
  cases HC : (Mem.is_valid mem b0 &&
      Mem.addr_is_in_block mem.mem_concrete mem.mem_access addr b0) with
  | false => simp [HC] at Haux
  | true =>
      simp [HC] at Haux
      rcases Prod.mk.inj Haux with ⟨Hb, Hz⟩
      subst b0
      have Ha : a = Ptrofs.unsigned base :=
        Option.some.inj (Hget.symm.trans Hconc)
      subst a
      have Hz' : z = Ptrofs.unsigned ofs := by omega
      rw [Hz', Ptrofs.repr_unsigned]

theorem ptr_int_pointer_branch
    (mem : Mem.mem) (b : block) (base ofs oi : ptrofs) (i : int64)
    (Hneq : Int64.eq i Int64.zero = false)
    (Hconc : PTree.get b mem.mem_concrete =
      some (Ptrofs.unsigned base))
    (Haddr : Int64.unsigned i =
      Ptrofs.unsigned base + Ptrofs.unsigned oi) :
    Cop._sem_ptr_sub (to_ptr_val mem (Vptr b ofs))
        (to_ptr_val mem (Vlong i)) = none ∨
      Cop._sem_ptr_sub (to_ptr_val mem (Vptr b ofs))
        (to_ptr_val mem (Vlong i)) =
          some (Ptrofs.sub ofs oi) := by
  unfold to_ptr_val option_to_val Mem.to_ptr
  simp only [Archi.ptr64, if_true, Hneq]
  cases HD : Mem.denormalize (Int64.unsigned i) mem with
  | none =>
      simp [Cop._sem_ptr_sub]
  | some p =>
      rcases p with ⟨b', z⟩
      by_cases Hb : b = b'
      · subst b'
        have Hrepr := denormalize_same_block_offset mem b base oi
          (Int64.unsigned i) z Hconc Haddr HD
        simp [Cop._sem_ptr_sub, Hrepr]
      · simp [Cop._sem_ptr_sub, Hb]

theorem int_ptr_pointer_branch
    (mem : Mem.mem) (b : block) (base oi ofs : ptrofs) (i : int64)
    (Hneq : Int64.eq i Int64.zero = false)
    (Hconc : PTree.get b mem.mem_concrete =
      some (Ptrofs.unsigned base))
    (Haddr : Int64.unsigned i =
      Ptrofs.unsigned base + Ptrofs.unsigned oi) :
    Cop._sem_ptr_sub (to_ptr_val mem (Vlong i))
        (to_ptr_val mem (Vptr b ofs)) = none ∨
      Cop._sem_ptr_sub (to_ptr_val mem (Vlong i))
        (to_ptr_val mem (Vptr b ofs)) =
          some (Ptrofs.sub oi ofs) := by
  unfold to_ptr_val option_to_val Mem.to_ptr
  simp only [Archi.ptr64, if_true, Hneq]
  cases HD : Mem.denormalize (Int64.unsigned i) mem with
  | none =>
      simp [Cop._sem_ptr_sub]
  | some p =>
      rcases p with ⟨b', z⟩
      by_cases Hb : b' = b
      · subst b'
        have Hrepr := denormalize_same_block_offset mem b base oi
          (Int64.unsigned i) z Hconc Haddr HD
        simp [Cop._sem_ptr_sub, Hrepr]
      · simp [Cop._sem_ptr_sub, Hb]

theorem sem_sub_ptr_long
    (mem : Mem.mem) (b : block) (base ofs oi : ptrofs) (i : int64)
    (Hneq : Int64.eq i Int64.zero = false)
    (Hconc : PTree.get b mem.mem_concrete =
      some (Ptrofs.unsigned base))
    (Haddr : Int64.unsigned i =
      Ptrofs.unsigned base + Ptrofs.unsigned oi)
    (HI : oi = Ptrofs.sub (Ptrofs.of_int64 i) base) :
    Cop._sem_ptr_sub_join_common (Vptr b ofs) (Vlong i) mem =
      some (Ptrofs.sub ofs oi) := by
  have Hptr := ptr_int_pointer_branch mem b base ofs oi i
    Hneq Hconc Haddr
  have Hint :
      Cop._sem_ptr_sub (to_int_val mem (Vptr b ofs))
          (to_int_val mem (Vlong i)) =
        some (Ptrofs.sub ofs oi) := by
    rw [to_int_ptr mem b base ofs Hconc]
    unfold to_int_val option_to_val Mem.to_int
    simp only [Cop._sem_ptr_sub, Archi.ptr64, if_true,
      Option.some.injEq]
    exact mixed_sub_left i base ofs oi HI
  unfold Cop._sem_ptr_sub_join_common Cop._sem_ptr_sub_join
  rcases Hptr with Hptr | Hptr <;>
    simp [Hptr, Hint, Ptrofs.eq_true]

theorem sem_sub_long_ptr
    (mem : Mem.mem) (b : block) (base oi ofs : ptrofs) (i : int64)
    (Hneq : Int64.eq i Int64.zero = false)
    (Hconc : PTree.get b mem.mem_concrete =
      some (Ptrofs.unsigned base))
    (Haddr : Int64.unsigned i =
      Ptrofs.unsigned base + Ptrofs.unsigned oi)
    (HI : oi = Ptrofs.sub (Ptrofs.of_int64 i) base) :
    Cop._sem_ptr_sub_join_common (Vlong i) (Vptr b ofs) mem =
      some (Ptrofs.sub oi ofs) := by
  have Hptr := int_ptr_pointer_branch mem b base oi ofs i
    Hneq Hconc Haddr
  have Hint :
      Cop._sem_ptr_sub (to_int_val mem (Vlong i))
          (to_int_val mem (Vptr b ofs)) =
        some (Ptrofs.sub oi ofs) := by
    rw [to_int_ptr mem b base ofs Hconc]
    unfold to_int_val option_to_val Mem.to_int
    simp only [Cop._sem_ptr_sub, Archi.ptr64, if_true,
      Option.some.injEq]
    exact mixed_sub_right i base oi ofs HI
  unfold Cop._sem_ptr_sub_join_common Cop._sem_ptr_sub_join
  rcases Hptr with Hptr | Hptr <;>
    simp [Hptr, Hint, Ptrofs.eq_true]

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
  have Hbne : Ptrofs.unsigned base ≠ 0 := by
    exact HNE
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
  exact weak_valid_nil_paddr_base base m.sz HW Hbne HMAX

theorem ptr64_val_cases (v : val) (H : is_ptr_val v = true) :
    (∃ i, v = Vlong i) ∨ ∃ b ofs, v = Vptr b ofs := by
  cases v <;> simp [is_ptr_val, Archi.ptr64] at H ⊢

theorem size_condition (size : _root_.Int)
    (H0 : 0 < size) (H1 : size ≤ Ptrofs.max_signed) :
    (Coqlib.proj_sumbool (Coqlib.zlt 0 size) &&
      Coqlib.proj_sumbool
        (Coqlib.zle size Ptrofs.max_signed)) = true := by
  cases Hlt : Coqlib.zlt 0 size with
  | isFalse h => exact False.elim (h H0)
  | isTrue h =>
      cases Hle : Coqlib.zle size Ptrofs.max_signed with
      | isFalse h => exact False.elim (h H1)
      | isTrue h => rfl

theorem divs_sub_repr (ofs0 ofs1 : ptrofs) (size : _root_.Int)
    (HD : Ptrofs.min_signed ≤
        Ptrofs.unsigned ofs0 - Ptrofs.unsigned ofs1 ∧
      Ptrofs.unsigned ofs0 - Ptrofs.unsigned ofs1 ≤
        Ptrofs.max_signed)
    (HS : Ptrofs.min_signed ≤ size ∧ size ≤ Ptrofs.max_signed) :
    Ptrofs.divs (Ptrofs.sub ofs0 ofs1) (Ptrofs.repr size) =
      Ptrofs.repr (_root_.Int.tdiv
        (Ptrofs.unsigned ofs0 - Ptrofs.unsigned ofs1) size) := by
  let d := Ptrofs.unsigned ofs0 - Ptrofs.unsigned ofs1
  have Hsub : Ptrofs.sub ofs0 ofs1 = Ptrofs.repr d := by
    unfold Ptrofs.sub wordSub Ptrofs.repr d
    rfl
  have Hsd := Ptrofs.signed_repr d HD
  have Hss := Ptrofs.signed_repr size HS
  unfold Ptrofs.signed Ptrofs.repr at Hsd Hss
  rw [Hsub]
  unfold Ptrofs.divs wordDivs Ptrofs.repr
  rw [Hsd, Hss]

@[rocq_alias ClightPlusMemIAproof_subptr.simF_sub_ptr]
theorem simF_sub_ptr :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemA.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (Ist (genv := genv))
      (fid MemName.sub_ptr) := by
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
  iunfold MemA.sub_ptr_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨%Hst_src, ASM⟩
  rcases u with ⟨size, vaddr0, vaddr1, m, ofs0, ofs1, q0, q1, tg⟩
  icases ASM with ⟨%HPRE, LIVE0, LIVE1⟩
  rcases HPRE with
    ⟨Hvarg, Hsize0, Hsize1, Hdiff0, Hdiff1, Hwv0, Hwv1⟩
  rw [← Hst_src, Hvarg]
  simp only [Any.upcast_downcast]
  iunfold Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT⟩
  cNormT
  iapply wsim_tau_tgt
  cNormT
  unfold MemI.sub_ptr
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
    ihave %Hptr0 := live_is_ptr_ofs vaddr0 m tg q0 ofs0 $$ LIVE0
    ihave %Hptr1 := live_is_ptr_ofs vaddr1 m tg q1 ofs1 $$ LIVE1
    ihave HAS0 := live_offset_exchage vaddr0 m tg q0 ofs0 $$ LIVE0
    ihave HAS1 := live_offset_exchage vaddr1 m tg q1 ofs1 $$ LIVE1
    cases Hblk : m.blk with
    | none =>
        iunfold has_offset in HAS0
        ieval (simp [Hblk]) in HAS0
        icases HAS0 with %Hfalse
        contradiction
    | some b =>
        iunfold has_offset in HAS0 HAS1
        ieval (simp [Hblk]) in HAS0 HAS1
        icases HAS0 with ⟨ALLOC0, OFF0⟩
        icases HAS1 with ⟨ALLOC1, OFF1⟩
        ihave OFF0S := _has_offset_dup vaddr0 m ofs0 $$ OFF0
        icases OFF0S with ⟨OFF0_SEM, OFF0_POST⟩
        ihave OFF1S := _has_offset_dup vaddr1 m ofs1 $$ OFF1
        icases OFF1S with ⟨OFF1_SEM, OFF1_POST⟩
        ihave %Hsem : iprop(⌜Cop._sem_ptr_sub_join_common
            vaddr0 vaddr1 mem_tgt = some (Ptrofs.sub ofs0 ofs1)⌝)
            $$ [MEMOWN OFF0_SEM OFF1_SEM]
        · cases Hsim_mem with
          | sim_mem_intro _ p a s c SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
              rcases ptr64_val_cases vaddr0 Hptr0 with
                  ⟨i0, rfl⟩ | ⟨b0, o0, rfl⟩
              · rcases ptr64_val_cases vaddr1 Hptr1 with
                    ⟨i1, rfl⟩ | ⟨b1, o1, rfl⟩
                · iunfold _has_offset in OFF0_SEM OFF1_SEM
                  ieval (rewrite [Seal.sealing_eq]) in OFF0_SEM OFF1_SEM
                  ieval (simp [Archi.ptr64, Hblk]) in OFF0_SEM OFF1_SEM
                  icases OFF0_SEM with ⟨SZ0, OFF0_SEM⟩
                  icases OFF0_SEM as (base0) ⟨BASE0, %HOFF0⟩
                  icases OFF1_SEM with ⟨SZ1, OFF1_SEM⟩
                  icases OFF1_SEM as (base1) ⟨BASE1, %HOFF1⟩
                  ihave %Hbase : iprop(⌜base0 = base1⌝) $$ [BASE0 BASE1]
                  · iapply (_has_base_unique (some b) base0 base1)
                    rw [show ULift.up
                        (_has_base (some b) base0 • _has_base (some b) base1) =
                      (ULift.up (_has_base (some b) base0) : ClightMemRA) •
                        ULift.up (_has_base (some b) base1) by rfl, own_op]
                    isplitl [BASE0]
                    · iexact BASE0
                    · iexact BASE1
                  subst base1
                  ipure_intro
                  simpa [Cop._sem_ptr_sub_join_common, Cop._sem_ptr_sub,
                    Archi.ptr64] using
                    (offsets_sub_eq i0 i1 base0 ofs0 ofs1
                      HOFF0.1 HOFF1.1)
                · iunfold _has_offset in OFF0_SEM OFF1_SEM
                  ieval (rewrite [Seal.sealing_eq]) in OFF0_SEM OFF1_SEM
                  ieval (simp [Archi.ptr64, Hblk]) in OFF0_SEM OFF1_SEM
                  icases OFF0_SEM with ⟨SZ0, OFF0_SEM⟩
                  icases OFF0_SEM as (base0) ⟨BASE0, %HOFF0⟩
                  icases OFF1_SEM with ⟨SZ1, %HOFF1⟩
                  have Hb1 : b1 = b := HOFF1.1
                  have Ho1 : o1 = ofs1 := HOFF1.2.1.symm
                  subst b1
                  subst o1
                  ihave %HvalidBase := own_valid_2
                    (clightmemGS.clightmem_name «Σ»)
                    (ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA)
                    (ULift.up (_has_base (some b) base0) : ClightMemRA) $$
                      [MEMOWN BASE0]
                  · isplitl [MEMOWN]
                    · iexact MEMOWN
                    · iexact BASE0
                  have HvalidBase' : Valid
                      (op (α := memUR) (((● p, ● a), s), c)
                        (_has_base (some b) base0)) := by
                    exact HvalidBase
                  ipure_intro
                  have Hsum : Ptrofs.unsigned base0 +
                      Ptrofs.unsigned ofs0 ≤ Ptrofs.max_unsigned := by
                    unfold weak_valid at Hwv0
                    omega
                  have Haddr := ptr_arith i0 base0 ofs0 HOFF0.1 Hsum
                  have Hconc := base_captured p a s c mem_tgt SIM_CONC
                    b base0 HvalidBase'
                  have Hneq := long_not_zero i0 base0 ofs0 m
                    HOFF0.1 HOFF0.2.1 HOFF0.2.2 Hwv0
                  exact sem_sub_long_ptr mem_tgt b base0 ofs0 ofs1 i0
                    Hneq Hconc Haddr.symm HOFF0.1
              · rcases ptr64_val_cases vaddr1 Hptr1 with
                    ⟨i1, rfl⟩ | ⟨b1, o1, rfl⟩
                · iunfold _has_offset in OFF0_SEM OFF1_SEM
                  ieval (rewrite [Seal.sealing_eq]) in OFF0_SEM OFF1_SEM
                  ieval (simp [Archi.ptr64, Hblk]) in OFF0_SEM OFF1_SEM
                  icases OFF0_SEM with ⟨SZ0, %HOFF0⟩
                  icases OFF1_SEM with ⟨SZ1, OFF1_SEM⟩
                  icases OFF1_SEM as (base1) ⟨BASE1, %HOFF1⟩
                  have Hb0 : b0 = b := HOFF0.1
                  have Ho0 : o0 = ofs0 := HOFF0.2.1.symm
                  subst b0
                  subst o0
                  ihave %HvalidBase := own_valid_2
                    (clightmemGS.clightmem_name «Σ»)
                    (ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA)
                    (ULift.up (_has_base (some b) base1) : ClightMemRA) $$
                      [MEMOWN BASE1]
                  · isplitl [MEMOWN]
                    · iexact MEMOWN
                    · iexact BASE1
                  have HvalidBase' : Valid
                      (op (α := memUR) (((● p, ● a), s), c)
                        (_has_base (some b) base1)) := by
                    exact HvalidBase
                  ipure_intro
                  have Hsum : Ptrofs.unsigned base1 +
                      Ptrofs.unsigned ofs1 ≤ Ptrofs.max_unsigned := by
                    unfold weak_valid at Hwv1
                    omega
                  have Haddr := ptr_arith i1 base1 ofs1 HOFF1.1 Hsum
                  have Hconc := base_captured p a s c mem_tgt SIM_CONC
                    b base1 HvalidBase'
                  have Hneq := long_not_zero i1 base1 ofs1 m
                    HOFF1.1 HOFF1.2.1 HOFF1.2.2 Hwv1
                  exact sem_sub_ptr_long mem_tgt b base1 ofs0 ofs1 i1
                    Hneq Hconc Haddr.symm HOFF1.1
                · iunfold _has_offset in OFF0_SEM OFF1_SEM
                  ieval (rewrite [Seal.sealing_eq]) in OFF0_SEM OFF1_SEM
                  ieval (simp [Hblk]) in OFF0_SEM OFF1_SEM
                  icases OFF0_SEM with ⟨SZ0, %HOFF0⟩
                  icases OFF1_SEM with ⟨SZ1, %HOFF1⟩
                  have Hb0 : b0 = b := HOFF0.1
                  have Hb1 : b1 = b := HOFF1.1
                  have Ho0 : o0 = ofs0 := HOFF0.2.1.symm
                  have Ho1 : o1 = ofs1 := HOFF1.2.1.symm
                  subst b0
                  subst b1
                  subst o0
                  subst o1
                  ipure_intro
                  simp [Cop._sem_ptr_sub_join_common, Cop._sem_ptr_sub]
        · have Hcond := size_condition size Hsize0 Hsize1
          rw [Hsem, Hcond]
          cNormT
          ihave LIVE0_POST : iprop(is_alive m tg q0
              (Val.subl vaddr0 (Vptrofs ofs0))) $$ [ALLOC0 OFF0_POST]
          · iapply (live_offset_exchage_rev vaddr0 m tg q0 ofs0)
            iunfold has_offset
            ieval (simp [Hblk])
            isplitl [ALLOC0]
            · iexact ALLOC0
            · iexact OFF0_POST
          ihave LIVE1_POST : iprop(is_alive m tg q1
              (Val.subl vaddr1 (Vptrofs ofs1))) $$ [ALLOC1 OFF1_POST]
          · iapply (live_offset_exchage_rev vaddr1 m tg q1 ofs1)
            iunfold has_offset
            ieval (simp [Hblk])
            isplitl [ALLOC1]
            · iexact ALLOC1
            · iexact OFF1_POST
          have HsizeSigned : Ptrofs.min_signed ≤ size ∧
              size ≤ Ptrofs.max_signed := by
            constructor
            · have Hmin : Ptrofs.min_signed < 0 := by
                simp [Ptrofs.min_signed, Ptrofs.wordsize, Archi.ptr64,
                  wordMinSigned, wordHalfModulus, wordModulus]
              omega
            · exact Hsize1
          have Hdiv := divs_sub_repr ofs0 ofs1 size
            ⟨Hdiff0, Hdiff1⟩ HsizeSigned
          cNormS
          iapply wsim_choose_src
          iexists (((Vptrofs (Ptrofs.divs (Ptrofs.sub ofs0 ofs1)
            (Ptrofs.repr size)))↑) : Any.t.{0})
          cNormS
          iapply wsim_choose_src
          iexists (((Vptrofs (Ptrofs.divs (Ptrofs.sub ofs0 ofs1)
            (Ptrofs.repr size)))↑) : Any.t.{0})
          cNormS
          iapply wsim_guarantee_src
          isplitl [LIVE0_POST LIVE1_POST]
          · simp only [MemA.sub_ptr_spec, fspec_simple, fspec_mk]
            isplitl []
            · ipure_intro
              trivial
            · isplitl []
              · ipure_intro
                rw [Hdiv]
              · isplitl [LIVE0_POST]
                · iexact LIVE0_POST
                · iexact LIVE1_POST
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

end ClightPlusMemIAproof_subptr

end

end ClightPlus
