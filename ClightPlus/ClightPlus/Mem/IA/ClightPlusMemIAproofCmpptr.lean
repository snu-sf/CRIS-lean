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

/-! # Concrete-to-abstract pointer-comparison proof

Lean port of `mem/ClightPlusMemIAproof_cmpptr.v`.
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

namespace ClightPlusMemIAproof_cmpptr

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

@[rocq_alias ClightPlusMemIAproof_cmpptr.Ist]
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
  unfold _has_base at Hvalid
  change memValid
    ((((● p) • (Iris.Discrete.CMRA.unit : _pointstoRA),
       (● a) • (Iris.Discrete.CMRA.unit : _allocatedRA)),
      s • (Iris.Discrete.CMRA.unit : _blocksizeRA)),
     c • __has_base (some b) base) at Hvalid
  have HC : ✓ (c (some b) • some (Shot base)) := by
    simpa [__has_base] using Hvalid.1.2 (some b)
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

theorem cmp_int64_base (c : comparison) (i0 i1 : int64)
    (u0 u1 base : _root_.Int)
    (H0 : Int64.unsigned i0 = base + u0)
    (H1 : Int64.unsigned i1 = base + u1) :
    Int64.cmpu c i0 i1 = MemA.cmp_ofs c u0 u1 := by
  cases c <;>
    unfold Int64.cmpu wordCmpu wordEq wordLtu MemA.cmp_ofs <;>
    apply Bool.eq_iff_iff.mpr <;>
    simp [Int64.unsigned, Int64.intval] at H0 H1 ⊢ <;>
    omega

theorem cmp_ptrofs (c : comparison) (o0 o1 : ptrofs) :
    Ptrofs.cmpu c o0 o1 =
      MemA.cmp_ofs c (Ptrofs.unsigned o0) (Ptrofs.unsigned o1) := by
  cases c <;>
    unfold Ptrofs.cmpu wordCmpu wordEq wordLtu MemA.cmp_ofs <;>
    apply Bool.eq_iff_iff.mpr <;>
    simp [Ptrofs.unsigned, Ptrofs.intval] <;>
    first | exact decide_eq_true_iff.symm | exact decide_eq_false_iff_not.symm

theorem cmp_null_long (mem : Mem.mem) (c : comparison) (i : int64)
    (Hne : Int64.eq i Int64.zero = false) (Hc : c = Ceq ∨ c = Cne) :
    cmplu_join_common mem c Vnullptr (Vlong i) =
      some (match c with | Ceq => false | _ => true) := by
  have Hne0 : wordEq i Int64.zero = false := Hne
  have Hne' : wordEq Int64.zero i = false := by
    simpa [wordEq, eq_comm] using Hne0
  rcases Hc with rfl | rfl <;>
    simp [cmplu_join_common, Val.cmplu_bool, Vnullptr, Archi.ptr64,
      Int64.cmpu, wordCmpu, Hne']

theorem cmp_long_null (mem : Mem.mem) (c : comparison) (i : int64)
    (Hne : Int64.eq i Int64.zero = false) (Hc : c = Ceq ∨ c = Cne) :
    cmplu_join_common mem c (Vlong i) Vnullptr =
      some (match c with | Ceq => false | _ => true) := by
  have Hne0 : wordEq i Int64.zero = false := Hne
  rcases Hc with rfl | rfl <;>
    simp [cmplu_join_common, Val.cmplu_bool, Vnullptr, Archi.ptr64,
      Int64.cmpu, wordCmpu, Hne0]

theorem cmp_null_ptr (mem : Mem.mem) (c : comparison)
    (b : block) (ofs : ptrofs)
    (Hweak : Mem.weak_valid_pointer mem b (Ptrofs.unsigned ofs) = true)
    (Hc : c = Ceq ∨ c = Cne) :
    cmplu_join_common mem c Vnullptr (Vptr b ofs) =
      some (match c with | Ceq => false | _ => true) := by
  have Hw : Val.valWeakValidPtr (Mem.valid_pointer mem) b
      (Ptrofs.unsigned ofs) = true := by
    simpa [Val.valWeakValidPtr, Mem.weak_valid_pointer] using Hweak
  rcases Hc with rfl | rfl <;>
    simp [cmplu_join_common, Val.cmplu_bool, Val.cmp_different_blocks,
      Vnullptr, Archi.ptr64, Int64.eq_true, Hw]

theorem cmp_ptr_null (mem : Mem.mem) (c : comparison)
    (b : block) (ofs : ptrofs)
    (Hweak : Mem.weak_valid_pointer mem b (Ptrofs.unsigned ofs) = true)
    (Hc : c = Ceq ∨ c = Cne) :
    cmplu_join_common mem c (Vptr b ofs) Vnullptr =
      some (match c with | Ceq => false | _ => true) := by
  have Hw : Val.valWeakValidPtr (Mem.valid_pointer mem) b
      (Ptrofs.unsigned ofs) = true := by
    simpa [Val.valWeakValidPtr, Mem.weak_valid_pointer] using Hweak
  rcases Hc with rfl | rfl <;>
    simp [cmplu_join_common, Val.cmplu_bool, Val.cmp_different_blocks,
      Vnullptr, Archi.ptr64, Int64.eq_true, Hw]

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

theorem denormalize_addr_in_block
    (mem : Mem.mem) (addr : _root_.Int) (b : block) (z : _root_.Int)
    (HD : Mem.denormalize addr mem = some (b, z)) :
    Mem.addr_in_block mem.mem_concrete mem.mem_access addr b := by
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
      have HA := (Bool.and_eq_true_iff.mp HC).2
      simp [HC] at Haux
      have Hb : b0 = b := (Prod.mk.inj Haux).1
      subst b0
      exact (Mem.addr_in_block_iff _ _ _ _).mpr HA

theorem captured_valid_addr_in_block
    (mem : Mem.mem) (b : block) (base ofs : ptrofs)
    (Hconc : PTree.get b mem.mem_concrete =
      some (Ptrofs.unsigned base))
    (Hvalid : Mem.valid_pointer mem b (Ptrofs.unsigned ofs) = true) :
    Mem.addr_in_block mem.mem_concrete mem.mem_access
      (Ptrofs.unsigned base + Ptrofs.unsigned ofs) b := by
  apply Mem.conditions_of_addr_in_block mem b (Ptrofs.unsigned base)
    (Ptrofs.unsigned base + Ptrofs.unsigned ofs) Hconc
  · have Hperm := (Mem.valid_pointer_nonempty_perm mem b
      (Ptrofs.unsigned ofs)).mp Hvalid
    simpa only [add_sub_cancel_left] using
      Mem.perm_cur_max mem b (Ptrofs.unsigned ofs) Nonempty Hperm
  · have Hr := Ptrofs.unsigned_range ofs
    have Hmax : Ptrofs.max_unsigned = Ptrofs.modulus - 1 := rfl
    constructor
    · omega
    · rw [Hmax]
      omega

theorem long_ptr_pointer_branch_same
    (mem : Mem.mem) (b : block) (base oi ofs : ptrofs)
    (i : int64) (c : comparison)
    (Hneq : Int64.eq i Int64.zero = false)
    (Hconc : PTree.get b mem.mem_concrete =
      some (Ptrofs.unsigned base))
    (Haddr : Int64.unsigned i =
      Ptrofs.unsigned base + Ptrofs.unsigned oi)
    (HweakOi : Mem.weak_valid_pointer mem b
      (Ptrofs.unsigned oi) = true)
    (HweakOfs : Mem.weak_valid_pointer mem b
      (Ptrofs.unsigned ofs) = true) :
    Val.cmplu_bool (Mem.valid_pointer mem) c
        (to_ptr_val mem (Vlong i)) (to_ptr_val mem (Vptr b ofs)) = none ∨
      Val.cmplu_bool (Mem.valid_pointer mem) c
        (to_ptr_val mem (Vlong i)) (to_ptr_val mem (Vptr b ofs)) =
          some (MemA.cmp_ofs c (Ptrofs.unsigned oi)
            (Ptrofs.unsigned ofs)) := by
  unfold to_ptr_val option_to_val Mem.to_ptr
  simp only [Archi.ptr64, if_true, Hneq]
  cases HD : Mem.denormalize (Int64.unsigned i) mem with
  | none =>
      left
      simp [Val.cmplu_bool]
  | some p =>
      rcases p with ⟨b', z⟩
      by_cases Hb : b' = b
      · subst b'
        have Hrepr := denormalize_same_block_offset mem b base oi
          (Int64.unsigned i) z Hconc Haddr HD
        right
        have Hwoi : Val.valWeakValidPtr (Mem.valid_pointer mem) b
            (Ptrofs.unsigned oi) = true := by
          simpa [Val.valWeakValidPtr, Mem.weak_valid_pointer] using HweakOi
        have Hwofs : Val.valWeakValidPtr (Mem.valid_pointer mem) b
            (Ptrofs.unsigned ofs) = true := by
          simpa [Val.valWeakValidPtr, Mem.weak_valid_pointer] using HweakOfs
        simp [Val.cmplu_bool, Archi.ptr64, Hrepr, Hwoi, Hwofs,
          cmp_ptrofs]
      · cases c with
        | Clt =>
            left
            simp [Val.cmplu_bool, Archi.ptr64, Hb,
              Val.cmp_different_blocks]
        | Cle =>
            left
            simp [Val.cmplu_bool, Archi.ptr64, Hb,
              Val.cmp_different_blocks]
        | Cgt =>
            left
            simp [Val.cmplu_bool, Archi.ptr64, Hb,
              Val.cmp_different_blocks]
        | Cge =>
            left
            simp [Val.cmplu_bool, Archi.ptr64, Hb,
              Val.cmp_different_blocks]
        | Ceq =>
            by_cases HV0 : Mem.valid_pointer mem b'
              (Ptrofs.unsigned (Ptrofs.repr z)) = true
            · by_cases HV1 : Mem.valid_pointer mem b
                (Ptrofs.unsigned ofs) = true
              · right
                have Hoi : Ptrofs.unsigned oi ≠ Ptrofs.unsigned ofs := by
                  intro Heq
                  have Hden := denormalize_addr_in_block mem
                    (Int64.unsigned i) b' z HD
                  have Hcap := captured_valid_addr_in_block mem b base ofs
                    Hconc HV1
                  have Hcap' : Mem.addr_in_block mem.mem_concrete
                      mem.mem_access (Int64.unsigned i) b := by
                    rw [Haddr, Heq]
                    exact Hcap
                  exact Hb (mem.no_concrete_overlap (Int64.unsigned i)
                    b' b Hden Hcap')
                simp [Val.cmplu_bool, Archi.ptr64, Hb, HV0, HV1,
                  Val.cmp_different_blocks, MemA.cmp_ofs, Hoi]
              · left
                simp [Val.cmplu_bool, Archi.ptr64, Hb, HV1]
            · left
              simp [Val.cmplu_bool, Archi.ptr64, Hb, HV0]
        | Cne =>
            by_cases HV0 : Mem.valid_pointer mem b'
              (Ptrofs.unsigned (Ptrofs.repr z)) = true
            · by_cases HV1 : Mem.valid_pointer mem b
                (Ptrofs.unsigned ofs) = true
              · right
                have Hoi : Ptrofs.unsigned oi ≠ Ptrofs.unsigned ofs := by
                  intro Heq
                  have Hden := denormalize_addr_in_block mem
                    (Int64.unsigned i) b' z HD
                  have Hcap := captured_valid_addr_in_block mem b base ofs
                    Hconc HV1
                  have Hcap' : Mem.addr_in_block mem.mem_concrete
                      mem.mem_access (Int64.unsigned i) b := by
                    rw [Haddr, Heq]
                    exact Hcap
                  exact Hb (mem.no_concrete_overlap (Int64.unsigned i)
                    b' b Hden Hcap')
                simp [Val.cmplu_bool, Archi.ptr64, Hb, HV0, HV1,
                  Val.cmp_different_blocks, MemA.cmp_ofs, Hoi]
              · left
                simp [Val.cmplu_bool, Archi.ptr64, Hb, HV1]
            · left
              simp [Val.cmplu_bool, Archi.ptr64, Hb, HV0]

theorem ptr_long_pointer_branch_same
    (mem : Mem.mem) (b : block) (base ofs oi : ptrofs)
    (i : int64) (c : comparison)
    (Hneq : Int64.eq i Int64.zero = false)
    (Hconc : PTree.get b mem.mem_concrete =
      some (Ptrofs.unsigned base))
    (Haddr : Int64.unsigned i =
      Ptrofs.unsigned base + Ptrofs.unsigned oi)
    (HweakOfs : Mem.weak_valid_pointer mem b
      (Ptrofs.unsigned ofs) = true)
    (HweakOi : Mem.weak_valid_pointer mem b
      (Ptrofs.unsigned oi) = true) :
    Val.cmplu_bool (Mem.valid_pointer mem) c
        (to_ptr_val mem (Vptr b ofs)) (to_ptr_val mem (Vlong i)) = none ∨
      Val.cmplu_bool (Mem.valid_pointer mem) c
        (to_ptr_val mem (Vptr b ofs)) (to_ptr_val mem (Vlong i)) =
          some (MemA.cmp_ofs c (Ptrofs.unsigned ofs)
            (Ptrofs.unsigned oi)) := by
  unfold to_ptr_val option_to_val Mem.to_ptr
  simp only [Archi.ptr64, if_true, Hneq]
  cases HD : Mem.denormalize (Int64.unsigned i) mem with
  | none =>
      left
      simp [Val.cmplu_bool]
  | some p =>
      rcases p with ⟨b', z⟩
      by_cases Hb : b' = b
      · subst b'
        have Hrepr := denormalize_same_block_offset mem b base oi
          (Int64.unsigned i) z Hconc Haddr HD
        right
        have Hwofs : Val.valWeakValidPtr (Mem.valid_pointer mem) b
            (Ptrofs.unsigned ofs) = true := by
          simpa [Val.valWeakValidPtr, Mem.weak_valid_pointer] using HweakOfs
        have Hwoi : Val.valWeakValidPtr (Mem.valid_pointer mem) b
            (Ptrofs.unsigned oi) = true := by
          simpa [Val.valWeakValidPtr, Mem.weak_valid_pointer] using HweakOi
        simp [Val.cmplu_bool, Archi.ptr64, Hrepr, Hwofs, Hwoi,
          cmp_ptrofs]
      · have Hb' : b ≠ b' := Ne.symm Hb
        cases c with
        | Clt =>
            left
            simp [Val.cmplu_bool, Archi.ptr64, Hb',
              Val.cmp_different_blocks]
        | Cle =>
            left
            simp [Val.cmplu_bool, Archi.ptr64, Hb',
              Val.cmp_different_blocks]
        | Cgt =>
            left
            simp [Val.cmplu_bool, Archi.ptr64, Hb',
              Val.cmp_different_blocks]
        | Cge =>
            left
            simp [Val.cmplu_bool, Archi.ptr64, Hb',
              Val.cmp_different_blocks]
        | Ceq =>
            by_cases HV0 : Mem.valid_pointer mem b
              (Ptrofs.unsigned ofs) = true
            · by_cases HV1 : Mem.valid_pointer mem b'
                (Ptrofs.unsigned (Ptrofs.repr z)) = true
              · right
                have Hoi : Ptrofs.unsigned ofs ≠ Ptrofs.unsigned oi := by
                  intro Heq
                  have Hden := denormalize_addr_in_block mem
                    (Int64.unsigned i) b' z HD
                  have Hcap := captured_valid_addr_in_block mem b base ofs
                    Hconc HV0
                  have Hcap' : Mem.addr_in_block mem.mem_concrete
                      mem.mem_access (Int64.unsigned i) b := by
                    rw [Haddr, ← Heq]
                    exact Hcap
                  exact Hb (mem.no_concrete_overlap (Int64.unsigned i)
                    b' b Hden Hcap')
                simp [Val.cmplu_bool, Archi.ptr64, Hb', HV0, HV1,
                  Val.cmp_different_blocks, MemA.cmp_ofs, Hoi]
              · left
                simp [Val.cmplu_bool, Archi.ptr64, Hb', HV1]
            · left
              simp [Val.cmplu_bool, Archi.ptr64, Hb', HV0]
        | Cne =>
            by_cases HV0 : Mem.valid_pointer mem b
              (Ptrofs.unsigned ofs) = true
            · by_cases HV1 : Mem.valid_pointer mem b'
                (Ptrofs.unsigned (Ptrofs.repr z)) = true
              · right
                have Hoi : Ptrofs.unsigned ofs ≠ Ptrofs.unsigned oi := by
                  intro Heq
                  have Hden := denormalize_addr_in_block mem
                    (Int64.unsigned i) b' z HD
                  have Hcap := captured_valid_addr_in_block mem b base ofs
                    Hconc HV0
                  have Hcap' : Mem.addr_in_block mem.mem_concrete
                      mem.mem_access (Int64.unsigned i) b := by
                    rw [Haddr, ← Heq]
                    exact Hcap
                  exact Hb (mem.no_concrete_overlap (Int64.unsigned i)
                    b' b Hden Hcap')
                simp [Val.cmplu_bool, Archi.ptr64, Hb', HV0, HV1,
                  Val.cmp_different_blocks, MemA.cmp_ofs, Hoi]
              · left
                simp [Val.cmplu_bool, Archi.ptr64, Hb', HV1]
            · left
              simp [Val.cmplu_bool, Archi.ptr64, Hb', HV0]

theorem cmplu_long_ptr_same
    (mem : Mem.mem) (b : block) (base oi ofs : ptrofs)
    (i : int64) (c : comparison)
    (Hneq : Int64.eq i Int64.zero = false)
    (Hconc : PTree.get b mem.mem_concrete =
      some (Ptrofs.unsigned base))
    (Haddr : Int64.unsigned i =
      Ptrofs.unsigned base + Ptrofs.unsigned oi)
    (Hsum : Ptrofs.unsigned base + Ptrofs.unsigned ofs ≤
      Ptrofs.max_unsigned)
    (HweakOi : Mem.weak_valid_pointer mem b
      (Ptrofs.unsigned oi) = true)
    (HweakOfs : Mem.weak_valid_pointer mem b
      (Ptrofs.unsigned ofs) = true) :
    cmplu_join_common mem c (Vlong i) (Vptr b ofs) =
      some (MemA.cmp_ofs c (Ptrofs.unsigned oi)
        (Ptrofs.unsigned ofs)) := by
  have Hptr := long_ptr_pointer_branch_same mem b base oi ofs i c
    Hneq Hconc Haddr HweakOi HweakOfs
  have Hsum0 : 0 ≤ Ptrofs.unsigned base + Ptrofs.unsigned ofs := by
    have Hb := (Ptrofs.unsigned_range base).1
    have Ho := (Ptrofs.unsigned_range ofs).1
    omega
  have Hsum64 : Ptrofs.unsigned base + Ptrofs.unsigned ofs ≤
      Int64.max_unsigned := by
    simpa [Int64.max_unsigned, Ptrofs.max_unsigned, wordMaxUnsigned,
      Int64.modulus, Ptrofs.modulus, Ptrofs.wordsize, Archi.ptr64]
      using Hsum
  have Hrepr := Int64.unsigned_repr
    (Ptrofs.unsigned base + Ptrofs.unsigned ofs) ⟨Hsum0, Hsum64⟩
  have Hint : Val.cmplu_bool (Mem.valid_pointer mem) c
      (to_int_val mem (Vlong i)) (to_int_val mem (Vptr b ofs)) =
        some (MemA.cmp_ofs c (Ptrofs.unsigned oi)
          (Ptrofs.unsigned ofs)) := by
    rw [to_int_ptr mem b base ofs Hconc]
    unfold to_int_val option_to_val Mem.to_int
    simp only [Val.cmplu_bool, Option.some.injEq]
    exact cmp_int64_base c i
      (Int64.repr (Ptrofs.unsigned base + Ptrofs.unsigned ofs))
      (Ptrofs.unsigned oi) (Ptrofs.unsigned ofs)
      (Ptrofs.unsigned base) Haddr Hrepr
  unfold cmplu_join_common
  simp only [Hneq]
  unfold cmplu_join
  rcases Hptr with Hptr | Hptr <;>
    simp [Hptr, Hint, bool_optjoin, opt_join, bool_join]

theorem cmplu_ptr_long_same
    (mem : Mem.mem) (b : block) (base ofs oi : ptrofs)
    (i : int64) (c : comparison)
    (Hneq : Int64.eq i Int64.zero = false)
    (Hconc : PTree.get b mem.mem_concrete =
      some (Ptrofs.unsigned base))
    (Haddr : Int64.unsigned i =
      Ptrofs.unsigned base + Ptrofs.unsigned oi)
    (Hsum : Ptrofs.unsigned base + Ptrofs.unsigned ofs ≤
      Ptrofs.max_unsigned)
    (HweakOfs : Mem.weak_valid_pointer mem b
      (Ptrofs.unsigned ofs) = true)
    (HweakOi : Mem.weak_valid_pointer mem b
      (Ptrofs.unsigned oi) = true) :
    cmplu_join_common mem c (Vptr b ofs) (Vlong i) =
      some (MemA.cmp_ofs c (Ptrofs.unsigned ofs)
        (Ptrofs.unsigned oi)) := by
  have Hptr := ptr_long_pointer_branch_same mem b base ofs oi i c
    Hneq Hconc Haddr HweakOfs HweakOi
  have Hsum0 : 0 ≤ Ptrofs.unsigned base + Ptrofs.unsigned ofs := by
    have Hb := (Ptrofs.unsigned_range base).1
    have Ho := (Ptrofs.unsigned_range ofs).1
    omega
  have Hsum64 : Ptrofs.unsigned base + Ptrofs.unsigned ofs ≤
      Int64.max_unsigned := by
    simpa [Int64.max_unsigned, Ptrofs.max_unsigned, wordMaxUnsigned,
      Int64.modulus, Ptrofs.modulus, Ptrofs.wordsize, Archi.ptr64]
      using Hsum
  have Hrepr := Int64.unsigned_repr
    (Ptrofs.unsigned base + Ptrofs.unsigned ofs) ⟨Hsum0, Hsum64⟩
  have Hint : Val.cmplu_bool (Mem.valid_pointer mem) c
      (to_int_val mem (Vptr b ofs)) (to_int_val mem (Vlong i)) =
        some (MemA.cmp_ofs c (Ptrofs.unsigned ofs)
          (Ptrofs.unsigned oi)) := by
    rw [to_int_ptr mem b base ofs Hconc]
    unfold to_int_val option_to_val Mem.to_int
    simp only [Val.cmplu_bool, Option.some.injEq]
    exact cmp_int64_base c
      (Int64.repr (Ptrofs.unsigned base + Ptrofs.unsigned ofs)) i
      (Ptrofs.unsigned ofs) (Ptrofs.unsigned oi)
      (Ptrofs.unsigned base) Hrepr Haddr
  unfold cmplu_join_common
  simp only [Hneq]
  unfold cmplu_join
  rcases Hptr with Hptr | Hptr <;>
    simp [Hptr, Hint, bool_optjoin, opt_join, bool_join]

theorem to_ptr_long_valid
    (mem : Mem.mem) (b : block) (base ofs : ptrofs) (i : int64)
    (Hneq : Int64.eq i Int64.zero = false)
    (Hconc : PTree.get b mem.mem_concrete =
      some (Ptrofs.unsigned base))
    (Haddr : Int64.unsigned i =
      Ptrofs.unsigned base + Ptrofs.unsigned ofs)
    (Hvalid : Mem.valid_pointer mem b (Ptrofs.unsigned ofs) = true) :
    to_ptr_val mem (Vlong i) = Vptr b ofs := by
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
  unfold to_ptr_val option_to_val Mem.to_ptr
  simp [Archi.ptr64, Hneq, HD, Ptrofs.repr_unsigned]

theorem captured_valid_address_ne
    (mem : Mem.mem) (b0 b1 : block)
    (base0 base1 ofs0 ofs1 : ptrofs)
    (Hblock : b0 ≠ b1)
    (Hconc0 : PTree.get b0 mem.mem_concrete =
      some (Ptrofs.unsigned base0))
    (Hconc1 : PTree.get b1 mem.mem_concrete =
      some (Ptrofs.unsigned base1))
    (Hvalid0 : Mem.valid_pointer mem b0 (Ptrofs.unsigned ofs0) = true)
    (Hvalid1 : Mem.valid_pointer mem b1 (Ptrofs.unsigned ofs1) = true) :
    Ptrofs.unsigned base0 + Ptrofs.unsigned ofs0 ≠
      Ptrofs.unsigned base1 + Ptrofs.unsigned ofs1 := by
  intro Heq
  have Haddr0 := captured_valid_addr_in_block mem b0 base0 ofs0
    Hconc0 Hvalid0
  have Haddr1 := captured_valid_addr_in_block mem b1 base1 ofs1
    Hconc1 Hvalid1
  apply Hblock
  apply mem.no_concrete_overlap
    (Ptrofs.unsigned base0 + Ptrofs.unsigned ofs0) b0 b1 Haddr0
  rw [Heq]
  exact Haddr1

theorem captured_valid_sum_range
    (mem : Mem.mem) (b : block) (base ofs : ptrofs)
    (Hconc : PTree.get b mem.mem_concrete =
      some (Ptrofs.unsigned base))
    (Hvalid : Mem.valid_pointer mem b (Ptrofs.unsigned ofs) = true) :
    0 ≤ Ptrofs.unsigned base + Ptrofs.unsigned ofs ∧
      Ptrofs.unsigned base + Ptrofs.unsigned ofs ≤ Int64.max_unsigned := by
  have Haddr := captured_valid_addr_in_block mem b base ofs Hconc Hvalid
  have Hbound := mem.valid_address_bounded b
    (Ptrofs.unsigned base + Ptrofs.unsigned ofs) Haddr
  have Hb := (Ptrofs.unsigned_range base).1
  have Ho := (Ptrofs.unsigned_range ofs).1
  constructor
  · omega
  · have Hmax : Ptrofs.max_unsigned = Ptrofs.modulus - 1 := rfl
    have Hle : Ptrofs.unsigned base + Ptrofs.unsigned ofs ≤
        Ptrofs.max_unsigned := by
      rw [Hmax]
      omega
    have Hmaxeq : Ptrofs.max_unsigned = Int64.max_unsigned := by
      simp [Ptrofs.max_unsigned, Int64.max_unsigned, wordMaxUnsigned,
        Ptrofs.wordsize, Archi.ptr64]
    rw [← Hmaxeq]
    exact Hle

theorem captured_valid_repr_ne
    (mem : Mem.mem) (b0 b1 : block)
    (base0 base1 ofs0 ofs1 : ptrofs)
    (Hblock : b0 ≠ b1)
    (Hconc0 : PTree.get b0 mem.mem_concrete =
      some (Ptrofs.unsigned base0))
    (Hconc1 : PTree.get b1 mem.mem_concrete =
      some (Ptrofs.unsigned base1))
    (Hvalid0 : Mem.valid_pointer mem b0 (Ptrofs.unsigned ofs0) = true)
    (Hvalid1 : Mem.valid_pointer mem b1 (Ptrofs.unsigned ofs1) = true) :
    Int64.repr (Ptrofs.unsigned base0 + Ptrofs.unsigned ofs0) ≠
      Int64.repr (Ptrofs.unsigned base1 + Ptrofs.unsigned ofs1) := by
  have Hne := captured_valid_address_ne mem b0 b1 base0 base1 ofs0 ofs1
    Hblock Hconc0 Hconc1 Hvalid0 Hvalid1
  have Hr0 := captured_valid_sum_range mem b0 base0 ofs0 Hconc0 Hvalid0
  have Hr1 := captured_valid_sum_range mem b1 base1 ofs1 Hconc1 Hvalid1
  intro Heq
  apply Hne
  have Hu := congrArg Int64.unsigned Heq
  simpa [Int64.unsigned_repr _ Hr0, Int64.unsigned_repr _ Hr1] using Hu

theorem captured_valid_long_repr_ne
    (mem : Mem.mem) (b0 b1 : block)
    (base0 base1 ofs0 ofs1 : ptrofs) (i0 : int64)
    (Hblock : b0 ≠ b1)
    (Hconc0 : PTree.get b0 mem.mem_concrete =
      some (Ptrofs.unsigned base0))
    (Hconc1 : PTree.get b1 mem.mem_concrete =
      some (Ptrofs.unsigned base1))
    (Haddr0 : Int64.unsigned i0 =
      Ptrofs.unsigned base0 + Ptrofs.unsigned ofs0)
    (Hvalid0 : Mem.valid_pointer mem b0 (Ptrofs.unsigned ofs0) = true)
    (Hvalid1 : Mem.valid_pointer mem b1 (Ptrofs.unsigned ofs1) = true) :
    i0 ≠ Int64.repr
      (Ptrofs.unsigned base1 + Ptrofs.unsigned ofs1) := by
  have Hreprne := captured_valid_repr_ne mem b0 b1
    base0 base1 ofs0 ofs1 Hblock Hconc0 Hconc1 Hvalid0 Hvalid1
  have Hi0 : Int64.repr
      (Ptrofs.unsigned base0 + Ptrofs.unsigned ofs0) = i0 := by
    rw [← Haddr0, Int64.repr_unsigned]
  intro Heq
  exact Hreprne (Hi0.trans Heq)

theorem captured_valid_repr_long_ne
    (mem : Mem.mem) (b0 b1 : block)
    (base0 base1 ofs0 ofs1 : ptrofs) (i1 : int64)
    (Hblock : b0 ≠ b1)
    (Hconc0 : PTree.get b0 mem.mem_concrete =
      some (Ptrofs.unsigned base0))
    (Hconc1 : PTree.get b1 mem.mem_concrete =
      some (Ptrofs.unsigned base1))
    (Haddr1 : Int64.unsigned i1 =
      Ptrofs.unsigned base1 + Ptrofs.unsigned ofs1)
    (Hvalid0 : Mem.valid_pointer mem b0 (Ptrofs.unsigned ofs0) = true)
    (Hvalid1 : Mem.valid_pointer mem b1 (Ptrofs.unsigned ofs1) = true) :
    Int64.repr (Ptrofs.unsigned base0 + Ptrofs.unsigned ofs0) ≠ i1 := by
  have Hreprne := captured_valid_repr_ne mem b0 b1
    base0 base1 ofs0 ofs1 Hblock Hconc0 Hconc1 Hvalid0 Hvalid1
  have Hi1 : Int64.repr
      (Ptrofs.unsigned base1 + Ptrofs.unsigned ofs1) = i1 := by
    rw [← Haddr1, Int64.repr_unsigned]
  intro Heq
  exact Hreprne (Heq.trans Hi1.symm)

theorem cmplu_long_long_disjoint
    (mem : Mem.mem) (c : comparison)
    (b0 b1 : block) (base0 base1 ofs0 ofs1 : ptrofs)
    (i0 i1 : int64)
    (Hblock : b0 ≠ b1)
    (Hconc0 : PTree.get b0 mem.mem_concrete =
      some (Ptrofs.unsigned base0))
    (Hconc1 : PTree.get b1 mem.mem_concrete =
      some (Ptrofs.unsigned base1))
    (Haddr0 : Int64.unsigned i0 =
      Ptrofs.unsigned base0 + Ptrofs.unsigned ofs0)
    (Haddr1 : Int64.unsigned i1 =
      Ptrofs.unsigned base1 + Ptrofs.unsigned ofs1)
    (Hvalid0 : Mem.valid_pointer mem b0 (Ptrofs.unsigned ofs0) = true)
    (Hvalid1 : Mem.valid_pointer mem b1 (Ptrofs.unsigned ofs1) = true)
    (Hc : c = Ceq ∨ c = Cne) :
    cmplu_join_common mem c (Vlong i0) (Vlong i1) =
      some (match c with | Ceq => false | _ => true) := by
  have Haddrne := captured_valid_address_ne mem b0 b1
    base0 base1 ofs0 ofs1 Hblock Hconc0 Hconc1 Hvalid0 Hvalid1
  have Hine : i0 ≠ i1 := by
    intro Heq
    subst i1
    apply Haddrne
    omega
  have Hintval : i0.intval ≠ i1.intval := by
    intro Heq
    exact Hine (word_ext i0 i1 Heq)
  rcases Hc with rfl | rfl <;>
    simp [cmplu_join_common, Val.cmplu_bool, Int64.cmpu, wordCmpu,
      wordEq, Hintval]

theorem cmplu_ptr_ptr_disjoint
    (mem : Mem.mem) (c : comparison)
    (b0 b1 : block) (ofs0 ofs1 : ptrofs)
    (Hblock : b0 ≠ b1)
    (Hvalid0 : Mem.valid_pointer mem b0 (Ptrofs.unsigned ofs0) = true)
    (Hvalid1 : Mem.valid_pointer mem b1 (Ptrofs.unsigned ofs1) = true)
    (Hc : c = Ceq ∨ c = Cne) :
    cmplu_join_common mem c (Vptr b0 ofs0) (Vptr b1 ofs1) =
      some (match c with | Ceq => false | _ => true) := by
  rcases Hc with rfl | rfl <;>
    simp [cmplu_join_common, Val.cmplu_bool, Archi.ptr64, Hblock,
      Hvalid0, Hvalid1, Val.cmp_different_blocks]

theorem cmplu_long_ptr_disjoint
    (mem : Mem.mem) (c : comparison)
    (b0 b1 : block) (base0 ofs0 ofs1 : ptrofs) (i0 : int64)
    (Hblock : b0 ≠ b1)
    (Hneq : Int64.eq i0 Int64.zero = false)
    (Hconc0 : PTree.get b0 mem.mem_concrete =
      some (Ptrofs.unsigned base0))
    (Hconc1 :
      (∃ base1, PTree.get b1 mem.mem_concrete =
        some (Ptrofs.unsigned base1)) ∨
      PTree.get b1 mem.mem_concrete = none)
    (Haddr0 : Int64.unsigned i0 =
      Ptrofs.unsigned base0 + Ptrofs.unsigned ofs0)
    (Hvalid0 : Mem.valid_pointer mem b0 (Ptrofs.unsigned ofs0) = true)
    (Hvalid1 : Mem.valid_pointer mem b1 (Ptrofs.unsigned ofs1) = true)
    (Hc : c = Ceq ∨ c = Cne) :
    cmplu_join_common mem c (Vlong i0) (Vptr b1 ofs1) =
      some (match c with | Ceq => false | _ => true) := by
  have HptrCast := to_ptr_long_valid mem b0 base0 ofs0 i0
    Hneq Hconc0 Haddr0 Hvalid0
  have Hptr : Val.cmplu_bool (Mem.valid_pointer mem) c
      (to_ptr_val mem (Vlong i0)) (to_ptr_val mem (Vptr b1 ofs1)) =
        some (match c with | Ceq => false | _ => true) := by
    rw [HptrCast]
    rcases Hc with rfl | rfl <;>
      simp [to_ptr_val, option_to_val, Mem.to_ptr, Val.cmplu_bool,
        Archi.ptr64, Hblock, Hvalid0, Hvalid1,
        Val.cmp_different_blocks]
  have Hint : Val.cmplu_bool (Mem.valid_pointer mem) c
      (to_int_val mem (Vlong i0)) (to_int_val mem (Vptr b1 ofs1)) = none ∨
    Val.cmplu_bool (Mem.valid_pointer mem) c
      (to_int_val mem (Vlong i0)) (to_int_val mem (Vptr b1 ofs1)) =
        some (match c with | Ceq => false | _ => true) := by
    rcases Hconc1 with ⟨base1, Hconc1⟩ | Hconc1
    · right
      rw [to_int_ptr mem b1 base1 ofs1 Hconc1]
      have Hne := captured_valid_long_repr_ne mem b0 b1
        base0 base1 ofs0 ofs1 i0 Hblock Hconc0 Hconc1 Haddr0
        Hvalid0 Hvalid1
      have Hintval : i0.intval ≠
          (Int64.repr
            (Ptrofs.unsigned base1 + Ptrofs.unsigned ofs1)).intval := by
        intro Heq
        exact Hne (word_ext _ _ Heq)
      rcases Hc with rfl | rfl <;>
        simp [to_int_val, option_to_val, Mem.to_int, Val.cmplu_bool,
          Int64.cmpu, wordCmpu, wordEq, Hintval]
    · left
      unfold to_int_val option_to_val Mem.to_int Mem.ptr2int_v Mem.ptr2int
      simp [Hconc1, Val.cmplu_bool]
  rcases Hc with rfl | rfl
  all_goals
    unfold cmplu_join_common
    simp only [Hneq, Bool.false_eq_true, if_false]
    unfold cmplu_join
    rcases Hint with Hint | Hint
    · rw [Hptr, Hint]
      rfl
    · rw [Hptr, Hint]
      rfl

theorem cmplu_ptr_long_disjoint
    (mem : Mem.mem) (c : comparison)
    (b0 b1 : block) (ofs0 base1 ofs1 : ptrofs) (i1 : int64)
    (Hblock : b0 ≠ b1)
    (Hneq : Int64.eq i1 Int64.zero = false)
    (Hconc0 :
      (∃ base0, PTree.get b0 mem.mem_concrete =
        some (Ptrofs.unsigned base0)) ∨
      PTree.get b0 mem.mem_concrete = none)
    (Hconc1 : PTree.get b1 mem.mem_concrete =
      some (Ptrofs.unsigned base1))
    (Haddr1 : Int64.unsigned i1 =
      Ptrofs.unsigned base1 + Ptrofs.unsigned ofs1)
    (Hvalid0 : Mem.valid_pointer mem b0 (Ptrofs.unsigned ofs0) = true)
    (Hvalid1 : Mem.valid_pointer mem b1 (Ptrofs.unsigned ofs1) = true)
    (Hc : c = Ceq ∨ c = Cne) :
    cmplu_join_common mem c (Vptr b0 ofs0) (Vlong i1) =
      some (match c with | Ceq => false | _ => true) := by
  have HptrCast := to_ptr_long_valid mem b1 base1 ofs1 i1
    Hneq Hconc1 Haddr1 Hvalid1
  have Hptr : Val.cmplu_bool (Mem.valid_pointer mem) c
      (to_ptr_val mem (Vptr b0 ofs0)) (to_ptr_val mem (Vlong i1)) =
        some (match c with | Ceq => false | _ => true) := by
    rw [HptrCast]
    rcases Hc with rfl | rfl <;>
      simp [to_ptr_val, option_to_val, Mem.to_ptr, Val.cmplu_bool,
        Archi.ptr64, Hblock, Hvalid0, Hvalid1,
        Val.cmp_different_blocks]
  have Hint : Val.cmplu_bool (Mem.valid_pointer mem) c
      (to_int_val mem (Vptr b0 ofs0)) (to_int_val mem (Vlong i1)) = none ∨
    Val.cmplu_bool (Mem.valid_pointer mem) c
      (to_int_val mem (Vptr b0 ofs0)) (to_int_val mem (Vlong i1)) =
        some (match c with | Ceq => false | _ => true) := by
    rcases Hconc0 with ⟨base0, Hconc0⟩ | Hconc0
    · right
      rw [to_int_ptr mem b0 base0 ofs0 Hconc0]
      have Hne := captured_valid_repr_long_ne mem b0 b1
        base0 base1 ofs0 ofs1 i1 Hblock Hconc0 Hconc1 Haddr1
        Hvalid0 Hvalid1
      have Hintval :
          (Int64.repr
            (Ptrofs.unsigned base0 + Ptrofs.unsigned ofs0)).intval ≠
          i1.intval := by
        intro Heq
        exact Hne (word_ext _ _ Heq)
      rcases Hc with rfl | rfl <;>
        simp [to_int_val, option_to_val, Mem.to_int, Val.cmplu_bool,
          Int64.cmpu, wordCmpu, wordEq, Hintval]
    · left
      unfold to_int_val option_to_val Mem.to_int Mem.ptr2int_v Mem.ptr2int
      simp [Hconc0, Val.cmplu_bool]
  rcases Hc with rfl | rfl
  all_goals
    unfold cmplu_join_common
    simp only [Hneq, Bool.false_eq_true, if_false]
    unfold cmplu_join
    rcases Hint with Hint | Hint
    · rw [Hptr, Hint]
      rfl
    · rw [Hptr, Hint]
      rfl

@[rocq_alias ClightPlusMemIAproof_cmpptr.simF_cmp_ptr]
theorem simF_cmp_ptr :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemA.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (Ist (genv := genv))
      (fid MemName.cmp_ptr) := by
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
  cNormS
  iapply wsim_take_src_fspec
  iintro %u
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  rcases u with c | u
  · iunfold MemA.cmp_ptr_spec, add_fspec, MemA.cmp_ptr_spec0,
      fspec_simple, fspec_mk in ASM
    icases ASM with ⟨%Hst_src, %Hvarg⟩
    rw [← Hst_src, Hvarg]
    simp only [Any.upcast_downcast]
    clear Hst_src Hvarg
    iunfold Ist in IST
    icases IST as (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT⟩
    cNormT
    iapply wsim_tau_tgt
    cNormT
    unfold MemI.cmp_ptr
    cNormT
    iapply wsim_sget_tgt
    isplitl [MEM]
    · iexact MEM
    · iintro MEM
      cNormT
      simp only [Archi.ptr64, if_true]
      have Hcmp : cmplu_join_common mem_tgt c Vnullptr Vnullptr =
          some (match c with | Ceq | Cle | Cge => true | _ => false) := by
        cases c <;>
          simp [cmplu_join_common, Val.cmplu_bool, Vnullptr, Archi.ptr64,
            Int64.cmpu, wordCmpu, wordEq, wordLtu]
      rw [Hcmp]
      cNormT
      cNormS
      iapply wsim_choose_src
      iexists (Any.upcast (T := Bool) (match c with
        | Ceq | Cle | Cge => true
        | _ => false))
      cNormS
      iapply wsim_choose_src
      iexists (Any.upcast (T := Bool) (match c with
        | Ceq | Cle | Cge => true
        | _ => false))
      cNormS
      iapply wsim_guarantee_src
      isplitl []
      · simp only [MemA.cmp_ptr_spec, add_fspec, MemA.cmp_ptr_spec0,
          fspec_simple, fspec_mk]
        ipure_intro
        constructor
        · trivial
        · cases c <;> rfl
      · cNormS
        cNormT
        iapply wsim_ret
        iunfold ist_with_eq
        isplitl []
        · ipure_intro
          cases c <;> rfl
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
  · rcases u with u | u
    · iunfold MemA.cmp_ptr_spec, add_fspec, MemA.cmp_ptr_spec1,
        fspec_simple, fspec_mk in ASM
      icases ASM with ⟨%Hst_src, ASM⟩
      rcases u with ⟨c, vaddr, m, tg, q, ofs⟩
      icases ASM with ⟨%HPRE, LIVE⟩
      rcases HPRE with ⟨Hvarg, Hwv, Hc⟩
      rw [← Hst_src, Hvarg]
      simp only [Any.upcast_downcast]
      clear Hst_src Hvarg
      iunfold Ist in IST
      icases IST as (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT⟩
      cNormT
      iapply wsim_tau_tgt
      cNormT
      unfold MemI.cmp_ptr
      cNormT
      iapply wsim_sget_tgt
      isplitl [MEM]
      · iexact MEM
      · iintro MEM
        cNormT
        simp only [Archi.ptr64, if_true]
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
            ihave %Hsem : iprop(⌜cmplu_join_common mem_tgt c
                Vnullptr vaddr =
              some (match c with | Ceq => false | _ => true)⌝)
                $$ [MEMOWN ALLOC OFF_SEM]
            · cases Hsim_mem with
              | sim_mem_intro _ p a s conc SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
                  rcases ptr64_val_cases vaddr Hptr with
                      ⟨i, rfl⟩ | ⟨b', o, rfl⟩
                  · iunfold _has_offset in OFF_SEM
                    ieval (rewrite [Seal.sealing_eq]) in OFF_SEM
                    ieval (simp [Archi.ptr64, Hblk]) in OFF_SEM
                    icases OFF_SEM with ⟨SZ, OFF_SEM⟩
                    icases OFF_SEM as (base) ⟨BASE, %HOFF⟩
                    ipure_intro
                    have Hbase : Ptrofs.unsigned base ≠ 0 := HOFF.2.1
                    have Hne := long_not_zero i base ofs m HOFF.1 Hbase
                      HOFF.2.2 Hwv
                    exact cmp_null_long mem_tgt c i Hne Hc
                  · iunfold _has_offset in OFF_SEM
                    ieval (rewrite [Seal.sealing_eq]) in OFF_SEM
                    ieval (simp [Hblk]) in OFF_SEM
                    icases OFF_SEM with ⟨SZ, %HOFF⟩
                    have Hb : b' = b := HOFF.1
                    have Ho : o = ofs := HOFF.2.1.symm
                    subst b'
                    subst o
                    ihave %HvalidAlloc := own_valid_2
                      (clightmemGS.clightmem_name «Σ»)
                      (ULift.up ((((● p, ● a), s), conc) : memUR) :
                        ClightMemRA)
                      (ULift.up (_allocated_with b tg q) : ClightMemRA)
                        $$ [MEMOWN ALLOC]
                    · isplitl [MEMOWN]
                      · iexact MEMOWN
                      · iexact ALLOC
                    ihave %HvalidSize := own_valid_2
                      (clightmemGS.clightmem_name «Σ»)
                      (ULift.up ((((● p, ● a), s), conc) : memUR) :
                        ClightMemRA)
                      (ULift.up (_has_size (some b) m.sz) : ClightMemRA)
                        $$ [MEMOWN SZ]
                    · isplitl [MEMOWN]
                      · iexact MEMOWN
                      · iexact SZ
                    ipure_intro
                    have HvalidAlloc' : Valid
                        (op (α := memUR) (((● p, ● a), s), conc)
                          (_allocated_with b tg q)) := HvalidAlloc
                    have HvalidSize' : Valid
                        (op (α := memUR) (((● p, ● a), s), conc)
                          (_has_size (some b) m.sz)) := HvalidSize
                    have Hszpos : 0 < m.sz := m.SZPOS (by simp [Hblk])
                    have Hweak := allocated_weak_valid_pointer p a s conc
                      mem_tgt SIM_ALLOC b tg q m.sz ofs HvalidAlloc'
                      HvalidSize' Hszpos Hwv
                    exact cmp_null_ptr mem_tgt c b ofs Hweak Hc
            rw [Hsem]
            cNormT
            ihave LIVE_POST : iprop(is_alive m tg q
                (Val.subl vaddr (Vptrofs ofs))) $$ [ALLOC OFF_POST]
            · iapply (live_offset_exchage_rev vaddr m tg q ofs)
              iunfold has_offset
              ieval (simp [Hblk])
              isplitl [ALLOC]
              · iexact ALLOC
              · iexact OFF_POST
            cNormS
            iapply wsim_choose_src
            iexists (Any.upcast (T := Bool)
              (match c with | Ceq => false | _ => true))
            cNormS
            iapply wsim_choose_src
            iexists (Any.upcast (T := Bool)
              (match c with | Ceq => false | _ => true))
            cNormS
            iapply wsim_guarantee_src
            isplitl [LIVE_POST]
            · simp only [MemA.cmp_ptr_spec, add_fspec,
                MemA.cmp_ptr_spec1, fspec_simple, fspec_mk]
              isplitl []
              · ipure_intro
                trivial
              · isplitl []
                · ipure_intro
                  cases c <;> rfl
                · iexact LIVE_POST
            · cNormS
              cNormT
              iapply wsim_ret
              iunfold ist_with_eq
              isplitl []
              · ipure_intro
                cases c <;> rfl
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
    · rcases u with u | u
      · iunfold MemA.cmp_ptr_spec, add_fspec, MemA.cmp_ptr_spec2,
          fspec_simple, fspec_mk in ASM
        icases ASM with ⟨%Hst_src, ASM⟩
        rcases u with ⟨c, vaddr, m, tg, q, ofs⟩
        icases ASM with ⟨%HPRE, LIVE⟩
        rcases HPRE with ⟨Hvarg, Hwv, Hc⟩
        rw [← Hst_src, Hvarg]
        simp only [Any.upcast_downcast]
        clear Hst_src Hvarg
        iunfold Ist in IST
        icases IST as (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT⟩
        cNormT
        iapply wsim_tau_tgt
        cNormT
        unfold MemI.cmp_ptr
        cNormT
        iapply wsim_sget_tgt
        isplitl [MEM]
        · iexact MEM
        · iintro MEM
          cNormT
          simp only [Archi.ptr64, if_true]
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
              ihave %Hsem : iprop(⌜cmplu_join_common mem_tgt c
                  vaddr Vnullptr =
                some (match c with | Ceq => false | _ => true)⌝)
                  $$ [MEMOWN ALLOC OFF_SEM]
              · cases Hsim_mem with
                | sim_mem_intro _ p a s conc SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
                    rcases ptr64_val_cases vaddr Hptr with
                        ⟨i, rfl⟩ | ⟨b', o, rfl⟩
                    · iunfold _has_offset in OFF_SEM
                      ieval (rewrite [Seal.sealing_eq]) in OFF_SEM
                      ieval (simp [Archi.ptr64, Hblk]) in OFF_SEM
                      icases OFF_SEM with ⟨SZ, OFF_SEM⟩
                      icases OFF_SEM as (base) ⟨BASE, %HOFF⟩
                      ipure_intro
                      have Hbase : Ptrofs.unsigned base ≠ 0 := HOFF.2.1
                      have Hne := long_not_zero i base ofs m HOFF.1 Hbase
                        HOFF.2.2 Hwv
                      exact cmp_long_null mem_tgt c i Hne Hc
                    · iunfold _has_offset in OFF_SEM
                      ieval (rewrite [Seal.sealing_eq]) in OFF_SEM
                      ieval (simp [Hblk]) in OFF_SEM
                      icases OFF_SEM with ⟨SZ, %HOFF⟩
                      have Hb : b' = b := HOFF.1
                      have Ho : o = ofs := HOFF.2.1.symm
                      subst b'
                      subst o
                      ihave %HvalidAlloc := own_valid_2
                        (clightmemGS.clightmem_name «Σ»)
                        (ULift.up ((((● p, ● a), s), conc) : memUR) :
                          ClightMemRA)
                        (ULift.up (_allocated_with b tg q) : ClightMemRA)
                          $$ [MEMOWN ALLOC]
                      · isplitl [MEMOWN]
                        · iexact MEMOWN
                        · iexact ALLOC
                      ihave %HvalidSize := own_valid_2
                        (clightmemGS.clightmem_name «Σ»)
                        (ULift.up ((((● p, ● a), s), conc) : memUR) :
                          ClightMemRA)
                        (ULift.up (_has_size (some b) m.sz) : ClightMemRA)
                          $$ [MEMOWN SZ]
                      · isplitl [MEMOWN]
                        · iexact MEMOWN
                        · iexact SZ
                      ipure_intro
                      have HvalidAlloc' : Valid
                          (op (α := memUR) (((● p, ● a), s), conc)
                            (_allocated_with b tg q)) := HvalidAlloc
                      have HvalidSize' : Valid
                          (op (α := memUR) (((● p, ● a), s), conc)
                            (_has_size (some b) m.sz)) := HvalidSize
                      have Hszpos : 0 < m.sz := m.SZPOS (by simp [Hblk])
                      have Hweak := allocated_weak_valid_pointer p a s conc
                        mem_tgt SIM_ALLOC b tg q m.sz ofs HvalidAlloc'
                        HvalidSize' Hszpos Hwv
                      exact cmp_ptr_null mem_tgt c b ofs Hweak Hc
              rw [Hsem]
              cNormT
              ihave LIVE_POST : iprop(is_alive m tg q
                  (Val.subl vaddr (Vptrofs ofs))) $$ [ALLOC OFF_POST]
              · iapply (live_offset_exchage_rev vaddr m tg q ofs)
                iunfold has_offset
                ieval (simp [Hblk])
                isplitl [ALLOC]
                · iexact ALLOC
                · iexact OFF_POST
              cNormS
              iapply wsim_choose_src
              iexists (Any.upcast (T := Bool)
                (match c with | Ceq => false | _ => true))
              cNormS
              iapply wsim_choose_src
              iexists (Any.upcast (T := Bool)
                (match c with | Ceq => false | _ => true))
              cNormS
              iapply wsim_guarantee_src
              isplitl [LIVE_POST]
              · simp only [MemA.cmp_ptr_spec, add_fspec,
                  MemA.cmp_ptr_spec2, fspec_simple, fspec_mk]
                isplitl []
                · ipure_intro
                  trivial
                · isplitl []
                  · ipure_intro
                    cases c <;> rfl
                  · iexact LIVE_POST
              · cNormS
                cNormT
                iapply wsim_ret
                iunfold ist_with_eq
                isplitl []
                · ipure_intro
                  cases c <;> rfl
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
      · rcases u with u | u
        · iunfold MemA.cmp_ptr_spec, add_fspec, MemA.cmp_ptr_spec3,
            fspec_simple, fspec_mk in ASM
          icases ASM with ⟨%Hst_src, ASM⟩
          rcases u with
            ⟨c, vaddr0, vaddr1, m, ofs0, ofs1, q0, q1, tg⟩
          icases ASM with ⟨%HPRE, LIVE0, LIVE1⟩
          rcases HPRE with ⟨Hvarg, Hwv0, Hwv1⟩
          rw [← Hst_src, Hvarg]
          simp only [Any.upcast_downcast]
          clear Hst_src Hvarg
          iunfold Ist in IST
          icases IST as (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT⟩
          cNormT
          iapply wsim_tau_tgt
          cNormT
          unfold MemI.cmp_ptr
          cNormT
          iapply wsim_sget_tgt
          isplitl [MEM]
          · iexact MEM
          · iintro MEM
            cNormT
            simp only [Archi.ptr64, if_true]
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
                ihave %Hsem : iprop(⌜cmplu_join_common mem_tgt c
                    vaddr0 vaddr1 = some (MemA.cmp_ofs c
                      (Ptrofs.unsigned ofs0) (Ptrofs.unsigned ofs1))⌝)
                    $$ [MEMOWN ALLOC0 ALLOC1 OFF0_SEM OFF1_SEM]
                · cases Hsim_mem with
                  | sim_mem_intro _ p a s conc SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
                      rcases ptr64_val_cases vaddr0 Hptr0 with
                          ⟨i0, rfl⟩ | ⟨b0, o0, rfl⟩
                      · rcases ptr64_val_cases vaddr1 Hptr1 with
                            ⟨i1, rfl⟩ | ⟨b1, o1, rfl⟩
                        · iunfold _has_offset in OFF0_SEM OFF1_SEM
                          ieval (rewrite [Seal.sealing_eq]) in OFF0_SEM OFF1_SEM
                          ieval (simp [Archi.ptr64, Hblk]) in
                            OFF0_SEM OFF1_SEM
                          icases OFF0_SEM with ⟨SZ0, OFF0_SEM⟩
                          icases OFF0_SEM as (base0) ⟨BASE0, %HOFF0⟩
                          icases OFF1_SEM with ⟨SZ1, OFF1_SEM⟩
                          icases OFF1_SEM as (base1) ⟨BASE1, %HOFF1⟩
                          ihave %Hbase := _has_base_unique (some b)
                            base0 base1 $$ [BASE0 BASE1]
                          · rw [show ULift.up
                                (_has_base (some b) base0 •
                                  _has_base (some b) base1) =
                              (ULift.up (_has_base (some b) base0) :
                                  ClightMemRA) •
                                ULift.up (_has_base (some b) base1) by rfl,
                              own_op]
                            isplitl [BASE0]
                            · iexact BASE0
                            · iexact BASE1
                          subst base1
                          ipure_intro
                          have Hsum0 : Ptrofs.unsigned base0 +
                              Ptrofs.unsigned ofs0 ≤ Ptrofs.max_unsigned := by
                            unfold weak_valid at Hwv0
                            omega
                          have Hsum1 : Ptrofs.unsigned base0 +
                              Ptrofs.unsigned ofs1 ≤ Ptrofs.max_unsigned := by
                            unfold weak_valid at Hwv1
                            omega
                          have Haddr0 := ptr_arith i0 base0 ofs0
                            HOFF0.1 Hsum0
                          have Haddr1 := ptr_arith i1 base0 ofs1
                            HOFF1.1 Hsum1
                          simp only [cmplu_join_common, Val.cmplu_bool,
                            Option.some.injEq]
                          exact cmp_int64_base c i0 i1
                            (Ptrofs.unsigned ofs0) (Ptrofs.unsigned ofs1)
                            (Ptrofs.unsigned base0) Haddr0.symm Haddr1.symm
                        · iunfold _has_offset in OFF0_SEM OFF1_SEM
                          ieval (rewrite [Seal.sealing_eq]) in OFF0_SEM OFF1_SEM
                          ieval (simp [Archi.ptr64, Hblk]) in
                            OFF0_SEM OFF1_SEM
                          icases OFF0_SEM with ⟨SZ0, OFF0_SEM⟩
                          icases OFF0_SEM as (base) ⟨BASE, %HOFF0⟩
                          icases OFF1_SEM with ⟨SZ1, %HOFF1⟩
                          have Hb1 : b1 = b := HOFF1.1
                          have Ho1 : o1 = ofs1 := HOFF1.2.1.symm
                          subst b1
                          subst o1
                          ihave %HvalidAlloc0 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_allocated_with b tg q0) :
                              ClightMemRA) $$ [MEMOWN ALLOC0]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact ALLOC0
                          ihave %HvalidSize0 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_size (some b) m.sz) :
                              ClightMemRA) $$ [MEMOWN SZ0]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact SZ0
                          ihave %HvalidAlloc1 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_allocated_with b tg q1) :
                              ClightMemRA) $$ [MEMOWN ALLOC1]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact ALLOC1
                          ihave %HvalidSize1 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_size (some b) m.sz) :
                              ClightMemRA) $$ [MEMOWN SZ1]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact SZ1
                          ihave %HvalidBase := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_base (some b) base) :
                              ClightMemRA) $$ [MEMOWN BASE]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact BASE
                          ipure_intro
                          have HA0 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_allocated_with b tg q0)) := HvalidAlloc0
                          have HS0 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_size (some b) m.sz)) := HvalidSize0
                          have HA1 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_allocated_with b tg q1)) := HvalidAlloc1
                          have HS1 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_size (some b) m.sz)) := HvalidSize1
                          have HB : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_base (some b) base)) := HvalidBase
                          have Hszpos : 0 < m.sz := m.SZPOS (by simp [Hblk])
                          have Hw0 := allocated_weak_valid_pointer p a s conc
                            mem_tgt SIM_ALLOC b tg q0 m.sz ofs0 HA0 HS0
                            Hszpos Hwv0
                          have Hw1 := allocated_weak_valid_pointer p a s conc
                            mem_tgt SIM_ALLOC b tg q1 m.sz ofs1 HA1 HS1
                            Hszpos Hwv1
                          have Hsum0 : Ptrofs.unsigned base +
                              Ptrofs.unsigned ofs0 ≤ Ptrofs.max_unsigned := by
                            unfold weak_valid at Hwv0
                            omega
                          have Hsum1 : Ptrofs.unsigned base +
                              Ptrofs.unsigned ofs1 ≤ Ptrofs.max_unsigned := by
                            unfold weak_valid at Hwv1
                            omega
                          have Haddr0 := ptr_arith i0 base ofs0
                            HOFF0.1 Hsum0
                          have Hconc := base_captured p a s conc mem_tgt
                            SIM_CONC b base HB
                          have Hne := long_not_zero i0 base ofs0 m
                            HOFF0.1 HOFF0.2.1 HOFF0.2.2 Hwv0
                          exact cmplu_long_ptr_same mem_tgt b base ofs0
                            ofs1 i0 c Hne Hconc Haddr0.symm Hsum1 Hw0 Hw1
                      · rcases ptr64_val_cases vaddr1 Hptr1 with
                            ⟨i1, rfl⟩ | ⟨b1, o1, rfl⟩
                        · iunfold _has_offset in OFF0_SEM OFF1_SEM
                          ieval (rewrite [Seal.sealing_eq]) in OFF0_SEM OFF1_SEM
                          ieval (simp [Archi.ptr64, Hblk]) in
                            OFF0_SEM OFF1_SEM
                          icases OFF0_SEM with ⟨SZ0, %HOFF0⟩
                          icases OFF1_SEM with ⟨SZ1, OFF1_SEM⟩
                          icases OFF1_SEM as (base) ⟨BASE, %HOFF1⟩
                          have Hb0 : b0 = b := HOFF0.1
                          have Ho0 : o0 = ofs0 := HOFF0.2.1.symm
                          subst b0
                          subst o0
                          ihave %HvalidAlloc0 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_allocated_with b tg q0) :
                              ClightMemRA) $$ [MEMOWN ALLOC0]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact ALLOC0
                          ihave %HvalidSize0 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_size (some b) m.sz) :
                              ClightMemRA) $$ [MEMOWN SZ0]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact SZ0
                          ihave %HvalidAlloc1 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_allocated_with b tg q1) :
                              ClightMemRA) $$ [MEMOWN ALLOC1]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact ALLOC1
                          ihave %HvalidSize1 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_size (some b) m.sz) :
                              ClightMemRA) $$ [MEMOWN SZ1]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact SZ1
                          ihave %HvalidBase := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_base (some b) base) :
                              ClightMemRA) $$ [MEMOWN BASE]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact BASE
                          ipure_intro
                          have HA0 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_allocated_with b tg q0)) := HvalidAlloc0
                          have HS0 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_size (some b) m.sz)) := HvalidSize0
                          have HA1 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_allocated_with b tg q1)) := HvalidAlloc1
                          have HS1 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_size (some b) m.sz)) := HvalidSize1
                          have HB : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_base (some b) base)) := HvalidBase
                          have Hszpos : 0 < m.sz := m.SZPOS (by simp [Hblk])
                          have Hw0 := allocated_weak_valid_pointer p a s conc
                            mem_tgt SIM_ALLOC b tg q0 m.sz ofs0 HA0 HS0
                            Hszpos Hwv0
                          have Hw1 := allocated_weak_valid_pointer p a s conc
                            mem_tgt SIM_ALLOC b tg q1 m.sz ofs1 HA1 HS1
                            Hszpos Hwv1
                          have Hsum0 : Ptrofs.unsigned base +
                              Ptrofs.unsigned ofs0 ≤ Ptrofs.max_unsigned := by
                            unfold weak_valid at Hwv0
                            omega
                          have Hsum1 : Ptrofs.unsigned base +
                              Ptrofs.unsigned ofs1 ≤ Ptrofs.max_unsigned := by
                            unfold weak_valid at Hwv1
                            omega
                          have Haddr1 := ptr_arith i1 base ofs1
                            HOFF1.1 Hsum1
                          have Hconc := base_captured p a s conc mem_tgt
                            SIM_CONC b base HB
                          have Hne := long_not_zero i1 base ofs1 m
                            HOFF1.1 HOFF1.2.1 HOFF1.2.2 Hwv1
                          exact cmplu_ptr_long_same mem_tgt b base ofs0
                            ofs1 i1 c Hne Hconc Haddr1.symm Hsum0 Hw0 Hw1
                        · iunfold _has_offset in OFF0_SEM OFF1_SEM
                          ieval (rewrite [Seal.sealing_eq]) in OFF0_SEM OFF1_SEM
                          ieval (simp [Hblk]) in
                            OFF0_SEM OFF1_SEM
                          icases OFF0_SEM with ⟨SZ0, %HOFF0⟩
                          icases OFF1_SEM with ⟨SZ1, %HOFF1⟩
                          have Hb0 : b0 = b := HOFF0.1
                          have Ho0 : o0 = ofs0 := HOFF0.2.1.symm
                          have Hb1 : b1 = b := HOFF1.1
                          have Ho1 : o1 = ofs1 := HOFF1.2.1.symm
                          subst b0
                          subst o0
                          subst b1
                          subst o1
                          ihave %HvalidAlloc0 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_allocated_with b tg q0) :
                              ClightMemRA) $$ [MEMOWN ALLOC0]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact ALLOC0
                          ihave %HvalidSize0 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_size (some b) m.sz) :
                              ClightMemRA) $$ [MEMOWN SZ0]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact SZ0
                          ihave %HvalidAlloc1 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_allocated_with b tg q1) :
                              ClightMemRA) $$ [MEMOWN ALLOC1]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact ALLOC1
                          ihave %HvalidSize1 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_size (some b) m.sz) :
                              ClightMemRA) $$ [MEMOWN SZ1]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact SZ1
                          ipure_intro
                          have HA0 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_allocated_with b tg q0)) := HvalidAlloc0
                          have HS0 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_size (some b) m.sz)) := HvalidSize0
                          have HA1 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_allocated_with b tg q1)) := HvalidAlloc1
                          have HS1 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_size (some b) m.sz)) := HvalidSize1
                          have Hszpos : 0 < m.sz := m.SZPOS (by simp [Hblk])
                          have Hw0 := allocated_weak_valid_pointer p a s conc
                            mem_tgt SIM_ALLOC b tg q0 m.sz ofs0 HA0 HS0
                            Hszpos Hwv0
                          have Hw1 := allocated_weak_valid_pointer p a s conc
                            mem_tgt SIM_ALLOC b tg q1 m.sz ofs1 HA1 HS1
                            Hszpos Hwv1
                          have Hwo0 : Val.valWeakValidPtr
                              (Mem.valid_pointer mem_tgt) b
                              (Ptrofs.unsigned ofs0) = true := by
                            simpa [Val.valWeakValidPtr,
                              Mem.weak_valid_pointer] using Hw0
                          have Hwo1 : Val.valWeakValidPtr
                              (Mem.valid_pointer mem_tgt) b
                              (Ptrofs.unsigned ofs1) = true := by
                            simpa [Val.valWeakValidPtr,
                              Mem.weak_valid_pointer] using Hw1
                          simp [cmplu_join_common, Val.cmplu_bool,
                            Archi.ptr64, Hwo0, Hwo1, cmp_ptrofs]
                rw [Hsem]
                cNormT
                ihave LIVE0_POST : iprop(is_alive m tg q0
                    (Val.subl vaddr0 (Vptrofs ofs0)))
                    $$ [ALLOC0 OFF0_POST]
                · iapply (live_offset_exchage_rev vaddr0 m tg q0 ofs0)
                  iunfold has_offset
                  ieval (simp [Hblk])
                  isplitl [ALLOC0]
                  · iexact ALLOC0
                  · iexact OFF0_POST
                ihave LIVE1_POST : iprop(is_alive m tg q1
                    (Val.subl vaddr1 (Vptrofs ofs1)))
                    $$ [ALLOC1 OFF1_POST]
                · iapply (live_offset_exchage_rev vaddr1 m tg q1 ofs1)
                  iunfold has_offset
                  ieval (simp [Hblk])
                  isplitl [ALLOC1]
                  · iexact ALLOC1
                  · iexact OFF1_POST
                cNormS
                iapply wsim_choose_src
                iexists (Any.upcast (MemA.cmp_ofs c
                  (Ptrofs.unsigned ofs0) (Ptrofs.unsigned ofs1)))
                cNormS
                iapply wsim_choose_src
                iexists (Any.upcast (MemA.cmp_ofs c
                  (Ptrofs.unsigned ofs0) (Ptrofs.unsigned ofs1)))
                cNormS
                iapply wsim_guarantee_src
                isplitl [LIVE0_POST LIVE1_POST]
                · simp only [MemA.cmp_ptr_spec, add_fspec,
                    MemA.cmp_ptr_spec3, fspec_simple, fspec_mk]
                  isplitl []
                  · ipure_intro
                    trivial
                  · isplitl []
                    · ipure_intro
                      trivial
                    · isplitl [LIVE0_POST]
                      · iexact LIVE0_POST
                      · iexact LIVE1_POST
                · cNormS
                  cNormT
                  iapply wsim_ret
                  iunfold ist_with_eq
                  isplitl []
                  · ipure_intro
                    cases c <;> rfl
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
        · rcases u with u | u
          · iunfold MemA.cmp_ptr_spec, add_fspec, MemA.cmp_ptr_spec4,
              fspec_simple, fspec_mk in ASM
            icases ASM with ⟨%Hst_src, ASM⟩
            rcases u with
              ⟨c, vaddr0, vaddr1, m0, m1, ofs0, ofs1,
                q0, q1, tg0, tg1⟩
            icases ASM with ⟨%HPRE, LIVE0, LIVE1⟩
            rcases HPRE with
              ⟨Hvarg, Hdis, Hvalid0, Hvalid1, Hc⟩
            rw [← Hst_src, Hvarg]
            simp only [Any.upcast_downcast]
            clear Hst_src Hvarg
            iunfold Ist in IST
            icases IST as
              (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT⟩
            cNormT
            iapply wsim_tau_tgt
            cNormT
            unfold MemI.cmp_ptr
            cNormT
            iapply wsim_sget_tgt
            isplitl [MEM]
            · iexact MEM
            · iintro MEM
              cNormT
              simp only [Archi.ptr64, if_true]
              ihave %Hptr0 := live_is_ptr_ofs vaddr0 m0 tg0 q0 ofs0
                $$ LIVE0
              ihave %Hptr1 := live_is_ptr_ofs vaddr1 m1 tg1 q1 ofs1
                $$ LIVE1
              ihave HAS0 := live_offset_exchage vaddr0 m0 tg0 q0 ofs0
                $$ LIVE0
              ihave HAS1 := live_offset_exchage vaddr1 m1 tg1 q1 ofs1
                $$ LIVE1
              cases Hblk0 : m0.blk with
              | none =>
                  iunfold has_offset in HAS0
                  ieval (simp [Hblk0]) in HAS0
                  icases HAS0 with %Hfalse
                  contradiction
              | some b0 =>
                cases Hblk1 : m1.blk with
                | none =>
                    iunfold has_offset in HAS1
                    ieval (simp [Hblk1]) in HAS1
                    icases HAS1 with %Hfalse
                    contradiction
                | some b1 =>
                  have Hblock : b0 ≠ b1 := by
                    intro Heq
                    apply Hdis
                    rw [Hblk0, Hblk1, Heq]
                  iunfold has_offset in HAS0 HAS1
                  ieval (simp [Hblk0]) in HAS0
                  ieval (simp [Hblk1]) in HAS1
                  icases HAS0 with ⟨ALLOC0, OFF0⟩
                  icases HAS1 with ⟨ALLOC1, OFF1⟩
                  ihave OFF0S := _has_offset_dup vaddr0 m0 ofs0 $$ OFF0
                  icases OFF0S with ⟨OFF0_SEM, OFF0_POST⟩
                  ihave OFF1S := _has_offset_dup vaddr1 m1 ofs1 $$ OFF1
                  icases OFF1S with ⟨OFF1_SEM, OFF1_POST⟩
                  ihave %Hsem : iprop(⌜cmplu_join_common mem_tgt c
                      vaddr0 vaddr1 =
                        some (match c with | Ceq => false | _ => true)⌝)
                      $$ [MEMOWN ALLOC0 ALLOC1 OFF0_SEM OFF1_SEM]
                  · cases Hsim_mem with
                    | sim_mem_intro _ p a s conc SIM_CNT SIM_CONC
                        SIM_ALLOC SIM_CA =>
                      rcases ptr64_val_cases vaddr0 Hptr0 with
                          ⟨i0, rfl⟩ | ⟨bp0, op0, rfl⟩
                      · rcases ptr64_val_cases vaddr1 Hptr1 with
                            ⟨i1, rfl⟩ | ⟨bp1, op1, rfl⟩
                        · iunfold _has_offset in OFF0_SEM OFF1_SEM
                          ieval (rewrite [Seal.sealing_eq]) in
                            OFF0_SEM OFF1_SEM
                          ieval (simp [Archi.ptr64, Hblk0]) in OFF0_SEM
                          ieval (simp [Archi.ptr64, Hblk1]) in OFF1_SEM
                          icases OFF0_SEM with ⟨SZ0, OFF0_SEM⟩
                          icases OFF0_SEM as (base0) ⟨BASE0, %HOFF0⟩
                          icases OFF1_SEM with ⟨SZ1, OFF1_SEM⟩
                          icases OFF1_SEM as (base1) ⟨BASE1, %HOFF1⟩
                          ihave %HvalidAlloc0 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_allocated_with b0 tg0 q0) :
                              ClightMemRA) $$ [MEMOWN ALLOC0]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact ALLOC0
                          ihave %HvalidSize0 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_size (some b0) m0.sz) :
                              ClightMemRA) $$ [MEMOWN SZ0]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact SZ0
                          ihave %HvalidAlloc1 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_allocated_with b1 tg1 q1) :
                              ClightMemRA) $$ [MEMOWN ALLOC1]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact ALLOC1
                          ihave %HvalidSize1 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_size (some b1) m1.sz) :
                              ClightMemRA) $$ [MEMOWN SZ1]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact SZ1
                          ihave %HvalidBase0 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_base (some b0) base0) :
                              ClightMemRA) $$ [MEMOWN BASE0]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact BASE0
                          ihave %HvalidBase1 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_base (some b1) base1) :
                              ClightMemRA) $$ [MEMOWN BASE1]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact BASE1
                          ipure_intro
                          have HA0 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_allocated_with b0 tg0 q0)) := HvalidAlloc0
                          have HS0 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_size (some b0) m0.sz)) := HvalidSize0
                          have HA1 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_allocated_with b1 tg1 q1)) := HvalidAlloc1
                          have HS1 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_size (some b1) m1.sz)) := HvalidSize1
                          have HB0 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_base (some b0) base0)) := HvalidBase0
                          have HB1 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_base (some b1) base1)) := HvalidBase1
                          have Hv0 := allocated_valid_pointer p a s conc
                            mem_tgt SIM_ALLOC b0 tg0 q0 m0.sz ofs0
                            HA0 HS0 Hvalid0
                          have Hv1 := allocated_valid_pointer p a s conc
                            mem_tgt SIM_ALLOC b1 tg1 q1 m1.sz ofs1
                            HA1 HS1 Hvalid1
                          have Hsum0 : Ptrofs.unsigned base0 +
                              Ptrofs.unsigned ofs0 ≤ Ptrofs.max_unsigned := by
                            unfold valid at Hvalid0
                            omega
                          have Hsum1 : Ptrofs.unsigned base1 +
                              Ptrofs.unsigned ofs1 ≤ Ptrofs.max_unsigned := by
                            unfold valid at Hvalid1
                            omega
                          have Haddr0 := ptr_arith i0 base0 ofs0
                            HOFF0.1 Hsum0
                          have Haddr1 := ptr_arith i1 base1 ofs1
                            HOFF1.1 Hsum1
                          have Hconc0 := base_captured p a s conc mem_tgt
                            SIM_CONC b0 base0 HB0
                          have Hconc1 := base_captured p a s conc mem_tgt
                            SIM_CONC b1 base1 HB1
                          exact cmplu_long_long_disjoint mem_tgt c b0 b1
                            base0 base1 ofs0 ofs1 i0 i1 Hblock Hconc0
                            Hconc1 Haddr0.symm Haddr1.symm Hv0 Hv1 Hc
                        · iunfold _has_offset in OFF0_SEM OFF1_SEM
                          ieval (rewrite [Seal.sealing_eq]) in
                            OFF0_SEM OFF1_SEM
                          ieval (simp [Archi.ptr64, Hblk0]) in OFF0_SEM
                          ieval (simp [Hblk1]) in OFF1_SEM
                          icases OFF0_SEM with ⟨SZ0, OFF0_SEM⟩
                          icases OFF0_SEM as (base0) ⟨BASE0, %HOFF0⟩
                          icases OFF1_SEM with ⟨SZ1, %HOFF1⟩
                          have Hbp1 : bp1 = b1 := HOFF1.1
                          have Hop1 : op1 = ofs1 := HOFF1.2.1.symm
                          subst bp1
                          subst op1
                          ihave %HvalidAlloc0 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_allocated_with b0 tg0 q0) :
                              ClightMemRA) $$ [MEMOWN ALLOC0]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact ALLOC0
                          ihave %HvalidSize0 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_size (some b0) m0.sz) :
                              ClightMemRA) $$ [MEMOWN SZ0]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact SZ0
                          ihave %HvalidAlloc1 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_allocated_with b1 tg1 q1) :
                              ClightMemRA) $$ [MEMOWN ALLOC1]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact ALLOC1
                          ihave %HvalidSize1 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_size (some b1) m1.sz) :
                              ClightMemRA) $$ [MEMOWN SZ1]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact SZ1
                          ihave %HvalidBase0 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_base (some b0) base0) :
                              ClightMemRA) $$ [MEMOWN BASE0]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact BASE0
                          ipure_intro
                          have HA0 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_allocated_with b0 tg0 q0)) := HvalidAlloc0
                          have HS0 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_size (some b0) m0.sz)) := HvalidSize0
                          have HA1 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_allocated_with b1 tg1 q1)) := HvalidAlloc1
                          have HS1 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_size (some b1) m1.sz)) := HvalidSize1
                          have HB0 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_base (some b0) base0)) := HvalidBase0
                          have Hv0 := allocated_valid_pointer p a s conc
                            mem_tgt SIM_ALLOC b0 tg0 q0 m0.sz ofs0
                            HA0 HS0 Hvalid0
                          have Hv1 := allocated_valid_pointer p a s conc
                            mem_tgt SIM_ALLOC b1 tg1 q1 m1.sz ofs1
                            HA1 HS1 Hvalid1
                          have Hsum0 : Ptrofs.unsigned base0 +
                              Ptrofs.unsigned ofs0 ≤ Ptrofs.max_unsigned := by
                            unfold valid at Hvalid0
                            omega
                          have Haddr0 := ptr_arith i0 base0 ofs0
                            HOFF0.1 Hsum0
                          have Hconc0 := base_captured p a s conc mem_tgt
                            SIM_CONC b0 base0 HB0
                          have Hweak0 : weak_valid m0 ofs0 := by
                            unfold weak_valid
                            exact le_of_lt Hvalid0
                          have Hne0 := long_not_zero i0 base0 ofs0 m0
                            HOFF0.1 HOFF0.2.1 HOFF0.2.2 Hweak0
                          have HconcCases1 :
                              (∃ base1, PTree.get b1 mem_tgt.mem_concrete =
                                some (Ptrofs.unsigned base1)) ∨
                              PTree.get b1 mem_tgt.mem_concrete = none := by
                            rcases sim_concrete_cases (SIM_CONC (some b1))
                                with ⟨base1, _, Hconc1⟩ | ⟨_, Hconc1⟩
                            · exact Or.inl ⟨base1, Hconc1⟩
                            · exact Or.inr Hconc1
                          exact cmplu_long_ptr_disjoint mem_tgt c b0 b1
                            base0 ofs0 ofs1 i0 Hblock Hne0 Hconc0
                            HconcCases1 Haddr0.symm Hv0 Hv1 Hc
                      · rcases ptr64_val_cases vaddr1 Hptr1 with
                            ⟨i1, rfl⟩ | ⟨bp1, op1, rfl⟩
                        · iunfold _has_offset in OFF0_SEM OFF1_SEM
                          ieval (rewrite [Seal.sealing_eq]) in
                            OFF0_SEM OFF1_SEM
                          ieval (simp [Hblk0]) in OFF0_SEM
                          ieval (simp [Archi.ptr64, Hblk1]) in OFF1_SEM
                          icases OFF0_SEM with ⟨SZ0, %HOFF0⟩
                          icases OFF1_SEM with ⟨SZ1, OFF1_SEM⟩
                          icases OFF1_SEM as (base1) ⟨BASE1, %HOFF1⟩
                          have Hbp0 : bp0 = b0 := HOFF0.1
                          have Hop0 : op0 = ofs0 := HOFF0.2.1.symm
                          subst bp0
                          subst op0
                          ihave %HvalidAlloc0 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_allocated_with b0 tg0 q0) :
                              ClightMemRA) $$ [MEMOWN ALLOC0]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact ALLOC0
                          ihave %HvalidSize0 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_size (some b0) m0.sz) :
                              ClightMemRA) $$ [MEMOWN SZ0]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact SZ0
                          ihave %HvalidAlloc1 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_allocated_with b1 tg1 q1) :
                              ClightMemRA) $$ [MEMOWN ALLOC1]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact ALLOC1
                          ihave %HvalidSize1 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_size (some b1) m1.sz) :
                              ClightMemRA) $$ [MEMOWN SZ1]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact SZ1
                          ihave %HvalidBase1 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_base (some b1) base1) :
                              ClightMemRA) $$ [MEMOWN BASE1]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact BASE1
                          ipure_intro
                          have HA0 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_allocated_with b0 tg0 q0)) := HvalidAlloc0
                          have HS0 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_size (some b0) m0.sz)) := HvalidSize0
                          have HA1 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_allocated_with b1 tg1 q1)) := HvalidAlloc1
                          have HS1 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_size (some b1) m1.sz)) := HvalidSize1
                          have HB1 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_base (some b1) base1)) := HvalidBase1
                          have Hv0 := allocated_valid_pointer p a s conc
                            mem_tgt SIM_ALLOC b0 tg0 q0 m0.sz ofs0
                            HA0 HS0 Hvalid0
                          have Hv1 := allocated_valid_pointer p a s conc
                            mem_tgt SIM_ALLOC b1 tg1 q1 m1.sz ofs1
                            HA1 HS1 Hvalid1
                          have Hsum1 : Ptrofs.unsigned base1 +
                              Ptrofs.unsigned ofs1 ≤ Ptrofs.max_unsigned := by
                            unfold valid at Hvalid1
                            omega
                          have Haddr1 := ptr_arith i1 base1 ofs1
                            HOFF1.1 Hsum1
                          have Hconc1 := base_captured p a s conc mem_tgt
                            SIM_CONC b1 base1 HB1
                          have Hweak1 : weak_valid m1 ofs1 := by
                            unfold weak_valid
                            exact le_of_lt Hvalid1
                          have Hne1 := long_not_zero i1 base1 ofs1 m1
                            HOFF1.1 HOFF1.2.1 HOFF1.2.2 Hweak1
                          have HconcCases0 :
                              (∃ base0, PTree.get b0 mem_tgt.mem_concrete =
                                some (Ptrofs.unsigned base0)) ∨
                              PTree.get b0 mem_tgt.mem_concrete = none := by
                            rcases sim_concrete_cases (SIM_CONC (some b0))
                                with ⟨base0, _, Hconc0⟩ | ⟨_, Hconc0⟩
                            · exact Or.inl ⟨base0, Hconc0⟩
                            · exact Or.inr Hconc0
                          exact cmplu_ptr_long_disjoint mem_tgt c b0 b1
                            ofs0 base1 ofs1 i1 Hblock Hne1 HconcCases0
                            Hconc1 Haddr1.symm Hv0 Hv1 Hc
                        · iunfold _has_offset in OFF0_SEM OFF1_SEM
                          ieval (rewrite [Seal.sealing_eq]) in
                            OFF0_SEM OFF1_SEM
                          ieval (simp [Hblk0]) in OFF0_SEM
                          ieval (simp [Hblk1]) in OFF1_SEM
                          icases OFF0_SEM with ⟨SZ0, %HOFF0⟩
                          icases OFF1_SEM with ⟨SZ1, %HOFF1⟩
                          have Hbp0 : bp0 = b0 := HOFF0.1
                          have Hop0 : op0 = ofs0 := HOFF0.2.1.symm
                          have Hbp1 : bp1 = b1 := HOFF1.1
                          have Hop1 : op1 = ofs1 := HOFF1.2.1.symm
                          subst bp0
                          subst op0
                          subst bp1
                          subst op1
                          ihave %HvalidAlloc0 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_allocated_with b0 tg0 q0) :
                              ClightMemRA) $$ [MEMOWN ALLOC0]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact ALLOC0
                          ihave %HvalidSize0 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_size (some b0) m0.sz) :
                              ClightMemRA) $$ [MEMOWN SZ0]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact SZ0
                          ihave %HvalidAlloc1 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_allocated_with b1 tg1 q1) :
                              ClightMemRA) $$ [MEMOWN ALLOC1]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact ALLOC1
                          ihave %HvalidSize1 := own_valid_2
                            (clightmemGS.clightmem_name «Σ»)
                            (ULift.up ((((● p, ● a), s), conc) : memUR) :
                              ClightMemRA)
                            (ULift.up (_has_size (some b1) m1.sz) :
                              ClightMemRA) $$ [MEMOWN SZ1]
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact SZ1
                          ipure_intro
                          have HA0 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_allocated_with b0 tg0 q0)) := HvalidAlloc0
                          have HS0 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_size (some b0) m0.sz)) := HvalidSize0
                          have HA1 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_allocated_with b1 tg1 q1)) := HvalidAlloc1
                          have HS1 : Valid
                              (op (α := memUR)
                                (((● p, ● a), s), conc)
                                (_has_size (some b1) m1.sz)) := HvalidSize1
                          have Hv0 := allocated_valid_pointer p a s conc
                            mem_tgt SIM_ALLOC b0 tg0 q0 m0.sz ofs0
                            HA0 HS0 Hvalid0
                          have Hv1 := allocated_valid_pointer p a s conc
                            mem_tgt SIM_ALLOC b1 tg1 q1 m1.sz ofs1
                            HA1 HS1 Hvalid1
                          exact cmplu_ptr_ptr_disjoint mem_tgt c b0 b1
                            ofs0 ofs1 Hblock Hv0 Hv1 Hc
                  rw [Hsem]
                  cNormT
                  ihave LIVE0_POST : iprop(is_alive m0 tg0 q0
                      (Val.subl vaddr0 (Vptrofs ofs0)))
                      $$ [ALLOC0 OFF0_POST]
                  · iapply (live_offset_exchage_rev vaddr0 m0 tg0 q0 ofs0)
                    iunfold has_offset
                    ieval (simp [Hblk0])
                    isplitl [ALLOC0]
                    · iexact ALLOC0
                    · iexact OFF0_POST
                  ihave LIVE1_POST : iprop(is_alive m1 tg1 q1
                      (Val.subl vaddr1 (Vptrofs ofs1)))
                      $$ [ALLOC1 OFF1_POST]
                  · iapply (live_offset_exchage_rev vaddr1 m1 tg1 q1 ofs1)
                    iunfold has_offset
                    ieval (simp [Hblk1])
                    isplitl [ALLOC1]
                    · iexact ALLOC1
                    · iexact OFF1_POST
                  cNormS
                  iapply wsim_choose_src
                  iexists (Any.upcast (T := Bool)
                    (match c with | Ceq => false | _ => true))
                  cNormS
                  iapply wsim_choose_src
                  iexists (Any.upcast (T := Bool)
                    (match c with | Ceq => false | _ => true))
                  cNormS
                  iapply wsim_guarantee_src
                  isplitl [LIVE0_POST LIVE1_POST]
                  · simp only [MemA.cmp_ptr_spec, add_fspec,
                      MemA.cmp_ptr_spec4, fspec_simple, fspec_mk]
                    isplitl []
                    · ipure_intro
                      trivial
                    · isplitl []
                      · ipure_intro
                        cases c <;> rfl
                      · isplitl [LIVE0_POST]
                        · iexact LIVE0_POST
                        · iexact LIVE1_POST
                  · cNormS
                    cNormT
                    iapply wsim_ret
                    iunfold ist_with_eq
                    isplitl []
                    · ipure_intro
                      cases c <;> rfl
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
          · exact PEmpty.elim u

end ClightPlusMemIAproof_cmpptr

end

end ClightPlus
