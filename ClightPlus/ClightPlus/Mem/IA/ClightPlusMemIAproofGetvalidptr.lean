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

/-! # Concrete-to-abstract valid-pointer conversion proof

Lean port of `mem/ClightPlusMemIAproof_getvalidptr.v`.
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

namespace ClightPlusMemIAproof_getvalidptr

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

@[rocq_alias ClightPlusMemIAproof_getvalidptr.Ist]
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

theorem allocated_valid_pointer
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
    (Hvalid : Ptrofs.unsigned ofs < sz) :
    Mem.valid_pointer mem_tgt b (Ptrofs.unsigned ofs) = true := by
  exact ClightPlusMemIAproof_cmpptr.allocated_valid_pointer
    p a s c mem_tgt SIM_ALLOC b tg q sz ofs HvalidAlloc HvalidSize Hvalid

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

@[rocq_alias ClightPlusMemIAproof_getvalidptr.simF_get_valid_ptr]
theorem simF_get_valid_ptr :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemA.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (Ist (genv := genv))
      (fid MemName.get_valid_ptr) := by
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
  iunfold MemA.get_valid_ptr_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨%Hst_src, ASM⟩
  rcases u with ⟨vaddr, m, q, tg, ofs⟩
  icases ASM with ⟨%HPRE, LIVE⟩
  rcases HPRE with ⟨Hvarg, Hvalid⟩
  rw [← Hst_src, Hvarg]
  simp only [Any.upcast_downcast]
  clear Hst_src Hvarg
  iunfold Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT⟩
  cNormT
  iapply wsim_tau_tgt
  cNormT
  unfold MemI.get_valid_ptr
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
      ihave %Hfacts : iprop(⌜Mem.to_ptr vaddr mem_tgt =
          some (Vptr b ofs) ∧
          Mem.perm mem_tgt b (Ptrofs.unsigned ofs) Cur Nonempty⌝)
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
            ihave %HvalidBase := own_valid_2
              (clightmemGS.clightmem_name «Σ»)
              (ULift.up ((((● p, ● a), s), conc) : memUR) : ClightMemRA)
              (ULift.up (_has_base (some b) base) : ClightMemRA)
                $$ [MEMOWN BASE]
            · isplitl [MEMOWN]
              · iexact MEMOWN
              · iexact BASE
            ipure_intro
            have HA : Valid
                (op (α := memUR) (((● p, ● a), s), conc)
                  (_allocated_with b tg q)) := HvalidAlloc
            have HS : Valid
                (op (α := memUR) (((● p, ● a), s), conc)
                  (_has_size (some b) m.sz)) := HvalidSize
            have HB : Valid
                (op (α := memUR) (((● p, ● a), s), conc)
                  (_has_base (some b) base)) := HvalidBase
            have Hv := allocated_valid_pointer p a s conc mem_tgt
              SIM_ALLOC b tg q m.sz ofs HA HS Hvalid
            have Hsum : Ptrofs.unsigned base + Ptrofs.unsigned ofs ≤
                Ptrofs.max_unsigned := by
              unfold valid at Hvalid
              omega
            have Haddr := ptr_arith i base ofs HOFF.1 Hsum
            have Hconc := base_captured p a s conc mem_tgt SIM_CONC
              b base HB
            have Hweak : weak_valid m ofs := by
              unfold weak_valid
              exact le_of_lt Hvalid
            have Hne := long_not_zero i base ofs m HOFF.1 HOFF.2.1
              HOFF.2.2 Hweak
            have Hto := to_ptr_long_valid mem_tgt b base ofs i Hne
              Hconc Haddr.symm Hv
            exact ⟨Hto, (Mem.valid_pointer_nonempty_perm mem_tgt b
              (Ptrofs.unsigned ofs)).mp Hv⟩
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
            have Hv := allocated_valid_pointer p a s conc mem_tgt
              SIM_ALLOC b tg q m.sz ofs HA HS Hvalid
            exact ⟨rfl, (Mem.valid_pointer_nonempty_perm mem_tgt b
              (Ptrofs.unsigned ofs)).mp Hv⟩
      rcases Hfacts with ⟨Hto, Hperm⟩
      simp only [Hto]
      cNormT
      cForceT
      isplitl []
      · ipure_intro
        exact Hperm
      · cNormT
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
        iexists (((b, ofs)↑) : Any.t.{0})
        cNormS
        iapply wsim_choose_src
        iexists (((b, ofs)↑) : Any.t.{0})
        cNormS
        iapply wsim_guarantee_src
        isplitl [LIVE_POST]
        · simp only [MemA.get_valid_ptr_spec, fspec_simple, fspec_mk]
          isplitl []
          · ipure_intro
            trivial
          · isplitl []
            · ipure_intro
              exact ⟨b, rfl, Hblk.symm⟩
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

end ClightPlusMemIAproof_getvalidptr

end

end ClightPlus
