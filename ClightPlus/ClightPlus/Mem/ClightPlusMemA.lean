/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.Tactics
public import ClightPlus.Compiler.ClightPlusFungen
public import ClightPlus.CompCert.Globalenvs
public import ClightPlus.Mem.ClightPlusMemHeader
public import ClightPlus.Mem.ClightPlusMemRA
public import CRIS.IrisCompat.Algebra.Auth
public import CRIS.IrisCompat.Algebra.Csum
public import CRIS.IrisCompat.Algebra.QpFrac
public import Mathlib.Data.Int.ModEq
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Abstract ClightPlus memory

Lean port of `mem/ClightPlusMemA.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.style.nameCheck false
set_option linter.iris.style.nameCheck false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 256

noncomputable section

/-- Zero-sized allocation is disallowed because it has no guaranteed base address. -/
@[rocq_alias metadata]
structure metadata : Type where
  blk : Option block
  sz : _root_.Int
  SZPOS : blk ≠ none → 0 < sz

abbrev ClightMemRA : Type 1 := ULift.{1,0} memUR

@[rocq_alias initR]
abbrev initR : Type 1 := ULift.{1,0} (Csum (Iris.Std.Qp × Iris.Discrete.Agree Unit) (Iris.Discrete.Agree Unit))

@[rocq_alias uninit_r]
def uninit_r (q : Iris.Std.Qp) : initR :=
  ULift.up (Csum.inl (q, Agree.toAgree ()))

@[rocq_alias init_r]
def init_r : initR :=
  ULift.up (Csum.inr (Agree.toAgree ()))

@[rocq_alias clightmemGpreS]
class clightmemGpreS («Σ» : GRA.{1}) where
  clightmem_memRA_inG : inG ClightMemRA «Σ»
  clightmem_initRA_inG : inG initR «Σ»

attribute [reducible, instance]
  clightmemGpreS.clightmem_memRA_inG
  clightmemGpreS.clightmem_initRA_inG

@[rocq_alias clightmemGS]
class clightmemGS («Σ» : GRA.{1}) extends clightmemGpreS «Σ» where
  clightmem_name : CRIS.GName
  clightinit_name : CRIS.GName

@[reducible, rocq_alias clightmemΓ]
noncomputable def clightmemΓ : HRA.{1} where
  len := 2
  lookup
    | 0 => ⟨ClightMemRA, inferInstance⟩
    | 1 => ⟨initR, inferInstance⟩

@[rocq_alias subG_clightmemGpreS]
instance subG_clightmemGpreS («Σ» : GRA.{1})
    [subG clightmemΓ.toGRA «Σ»] : clightmemGpreS «Σ» where
  clightmem_memRA_inG :=
    inG_ofSubGIndex («Σ₁» := clightmemΓ.toGRA) («Σ₂» := «Σ») 0
  clightmem_initRA_inG :=
    inG_ofSubGIndex («Σ₁» := clightmemΓ.toGRA) («Σ₂» := «Σ») 1

@[reducible]
noncomputable def subG_clightmemGpreSH (Γ : HRA.{1}) («Σ» : GRA.{1})
    [subHG Γ «Σ»] [subG clightmemΓ.toGRA Γ.toGRA] : clightmemGpreS «Σ» where
  clightmem_memRA_inG :=
    let _ : inG ClightMemRA Γ.toGRA :=
      inG_ofSubGIndex («Σ₁» := clightmemΓ.toGRA) («Σ₂» := Γ.toGRA) 0
    in_subG_general Γ «Σ»
  clightmem_initRA_inG :=
    let _ : inG initR Γ.toGRA :=
      inG_ofSubGIndex («Σ₁» := clightmemΓ.toGRA) («Σ₂» := Γ.toGRA) 1
    in_subG_general Γ «Σ»

section Pred

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

@[rocq_alias get_align]
def get_align (sz : Nat) : _root_.Int :=
  if sz < 2 then 1
  else if sz ≤ 4 then 2
  else if sz < 8 then 4
  else 8

@[rocq_alias uninit]
def uninit (q : Iris.Std.Qp) : iProp «Σ» :=
  own (clightmemGS.clightinit_name «Σ») (uninit_r q)

@[rocq_alias init]
def init : iProp «Σ» :=
  own (clightmemGS.clightinit_name «Σ») init_r

@[rocq_alias _has_offset]
def _has_offset (vaddr : val) (m : metadata) (ofs : ptrofs) : iProp «Σ» :=
  let body : iProp «Σ» :=
    match vaddr with
    | Vptr b ofs' =>
        iprop(⌜some b = m.blk ∧ ofs = ofs' ∧ m.sz ≤ Ptrofs.max_unsigned⌝)
    | Vint i =>
        if Archi.ptr64 then iprop(⌜False⌝)
        else
          iprop(∃ a,
            own (clightmemGS.clightmem_name «Σ») (ULift.up (_has_base m.blk a)) ∗
            ⌜ofs = Ptrofs.sub (Ptrofs.of_int i) a ∧
              (Ptrofs.unsigned a = 0 → m.blk = none) ∧
              Ptrofs.unsigned a + m.sz ≤ Ptrofs.max_unsigned⌝)
    | Vlong i =>
        if !Archi.ptr64 then iprop(⌜False⌝)
        else
          iprop(∃ a,
            own (clightmemGS.clightmem_name «Σ») (ULift.up (_has_base m.blk a)) ∗
            ⌜ofs = Ptrofs.sub (Ptrofs.of_int64 i) a ∧
              (Ptrofs.unsigned a = 0 → m.blk = none) ∧
              Ptrofs.unsigned a + m.sz ≤ Ptrofs.max_unsigned⌝)
    | _ => iprop(⌜False⌝)
  Seal.sealing "ClightPlusMemA"
    iprop(own (clightmemGS.clightmem_name «Σ») (ULift.up (_has_size m.blk m.sz)) ∗
      body)

@[rocq_alias equiv_prov]
def equiv_prov (vaddr vaddr' : val) (m : metadata) : iProp «Σ» :=
  Seal.sealing "ClightPlusMemA"
    iprop(∃ ofs, _has_offset vaddr m ofs ∗ _has_offset vaddr' m ofs)

@[rocq_alias points_to]
def points_to (vaddr : val) (m : metadata) (mvs : List memval) (q : Iris.Std.Qp) :
    iProp «Σ» :=
  Seal.sealing "ClightPlusMemA"
    (match m.blk with
    | none => iprop(⌜False⌝)
    | some b =>
        iprop(∃ ofs,
          own (clightmemGS.clightmem_name «Σ»)
              (ULift.up (_points_to b (Ptrofs.unsigned ofs) mvs q)) ∗
          _has_offset vaddr m ofs ∗
          ⌜Ptrofs.unsigned ofs + _root_.Int.ofNat mvs.length ≤ m.sz⌝))

@[rocq_alias has_offset]
def has_offset (vaddr : val) (m : metadata) (ofs : ptrofs) (tg : tag) (q : Iris.Std.Qp) :
    iProp «Σ» :=
  match m.blk with
  | none => iprop(⌜False⌝)
  | some b =>
      iprop(own (clightmemGS.clightmem_name «Σ») (ULift.up (_allocated_with b tg q)) ∗
        _has_offset vaddr m ofs)

@[rocq_alias is_alive]
def is_alive (m : metadata) (tg : tag) (q : Iris.Std.Qp) (vaddr : val) : iProp «Σ» :=
  Seal.sealing "ClightPlusMemA" (has_offset vaddr m Ptrofs.zero tg q)

@[rocq_alias m_null]
def m_null : metadata :=
  Seal.sealing "ClightPlusMemA"
    { blk := none
      sz := 0
      SZPOS := by simp }

@[rocq_alias disjoint]
def disjoint (m m0 : metadata) : Prop := m.blk ≠ m0.blk

@[rocq_alias valid]
def valid (m : metadata) (ofs : ptrofs) : Prop :=
  Ptrofs.unsigned ofs < m.sz

@[rocq_alias weak_valid]
def weak_valid (m : metadata) (ofs : ptrofs) : Prop :=
  Ptrofs.unsigned ofs ≤ m.sz

@[rocq_alias genv_points_to]
def genv_points_to (genv : GEnv.t.{0}) (m : metadata) (b : block) (q : Iris.Std.Qp)
    (p : _root_.Int) : List init_data → iProp «Σ»
  | [] => iprop(emp)
  | i :: il' =>
      let omvl : Option (List memval) :=
        match i with
        | Init_int8 n => some (encode_val Mint8unsigned (Vint n))
        | Init_int16 n => some (encode_val Mint16unsigned (Vint n))
        | Init_int32 n => some (encode_val Mint32 (Vint n))
        | Init_int64 n => some (encode_val Mint64 (Vlong n))
        | Init_float32 n => some (encode_val Mfloat32 (Vsingle n))
        | Init_float64 n => some (encode_val Mfloat64 (Vfloat n))
        | Init_space z => some (List.replicate z.toNat (memval.Byte Byte.zero))
        | Init_addrof symb ofs =>
            match (CEnv.load_genvenv genv).id2blk
                (Clightdefs.string_of_ident symb) with
            | some b' => some (encode_val Mptr (Vptr (Pos.of_succ_nat b') ofs))
            | none => none
      match omvl with
      | some mvl =>
          iprop(points_to (Vptr b (Ptrofs.repr p)) m mvl q ∗
            genv_points_to genv m b q (p + init_data_size i) il')
      | none => iprop(⌜False⌝)

@[rocq_alias genv_permissions_uncaptured]
def genv_permissions_uncaptured (genvenv : GEnv.t.{0}) :
    GEnv.t.{0} → block → iProp «Σ»
  | [], _ => iprop(emp)
  | (_, g) :: genv', b =>
      match Any.downcast (T := globdef Clight.fundef Ctypes.type) g with
      | none => iprop(⌜False⌝)
      | some (Gfun _f) =>
          iprop(∃ m, is_alive m Unfreeable ((1 : Iris.Std.Qp) / 2) (Vptr b Ptrofs.zero) ∗
            genv_permissions_uncaptured genvenv genv' (Pos.succ b))
      | some (Gvar v) =>
          let contents (m : metadata) : iProp «Σ» :=
            match Genv.perm_globvar v with
            | Freeable | Writable =>
                genv_points_to genvenv m b (1 : Iris.Std.Qp) 0 v.gvar_init
            | Readable =>
                genv_points_to genvenv m b ((1 : Iris.Std.Qp) / 2) 0 v.gvar_init
            | Nonempty => iprop(emp)
          iprop((∃ m,
            is_alive m Unfreeable ((1 : Iris.Std.Qp) / 2) (Vptr b Ptrofs.zero) ∗
            contents m) ∗
            genv_permissions_uncaptured genvenv genv' (Pos.succ b))

@[rocq_alias genv_permissions]
def genv_permissions («public» : List String) (genvenv : GEnv.t.{0}) :
    GEnv.t.{0} → block → iProp «Σ»
  | [], _ => iprop(emp)
  | (name, g) :: genv', b =>
      match Any.downcast (T := globdef Clight.fundef Ctypes.type) g with
      | none => iprop(⌜False⌝)
      | some (Gfun _f) =>
          let publicEquiv (m : metadata) : iProp «Σ» :=
            if name ∈ «public» then
              iprop(∃ i, equiv_prov (Vptr b Ptrofs.zero) (Vptrofs i) m)
            else iprop(emp)
          iprop((∃ m,
            is_alive m Unfreeable ((1 : Iris.Std.Qp) / 2) (Vptr b Ptrofs.zero) ∗
            publicEquiv m) ∗
            genv_permissions «public» genvenv genv' (Pos.succ b))
      | some (Gvar v) =>
          let publicEquiv (m : metadata) : iProp «Σ» :=
            if name ∈ «public» then
              iprop(∃ i, equiv_prov (Vptr b Ptrofs.zero) (Vptrofs i) m)
            else iprop(emp)
          let contents (m : metadata) : iProp «Σ» :=
            match Genv.perm_globvar v with
            | Freeable | Writable =>
                genv_points_to genvenv m b (1 : Iris.Std.Qp) 0 v.gvar_init
            | Readable =>
                genv_points_to genvenv m b ((1 : Iris.Std.Qp) / 2) 0 v.gvar_init
            | Nonempty => iprop(emp)
          iprop((∃ m,
            is_alive m Unfreeable ((1 : Iris.Std.Qp) / 2) (Vptr b Ptrofs.zero) ∗
            publicEquiv m ∗ contents m) ∗
            genv_permissions «public» genvenv genv' (Pos.succ b))

end Pred

notation:10 vaddr " ⊨ " m " # " ofs => _has_offset vaddr m ofs
notation:20 vaddr " ↦[" m "," q "] " mvs => points_to vaddr m mvs q
notation:10 vaddr " ⊨[" m "," tg "," q "] " ofs => has_offset vaddr m ofs tg q
notation:10 "live[" m "," tg "," q "] " vaddr => is_alive m tg q vaddr
notation:20 m " #^ " m0 => disjoint m m0
notation:20 vaddr " ≃[" m "] " vaddr2 => equiv_prov vaddr vaddr2 m

section AUX

@[rocq_alias ptrofs_int64_neg]
theorem ptrofs_int64_neg (i : int64) (H : Archi.ptr64 = true) :
    Ptrofs.neg (Ptrofs.of_int64 i) = Ptrofs.of_int64 (Int64.neg i) := by
  apply word_ext
  simp only [Ptrofs.neg, Ptrofs.of_int64, Int64.neg, wordNeg,
    Ptrofs.repr, wordRepr, Ptrofs.wordsize, H, if_true,
    Int64.intval, Int64.unsigned, wordModulus]
  rw [Int.emod_emod]
  exact (Int.ModEq.neg (Int.mod_modEq i.intval (2 ^ 64))).eq

@[rocq_alias int64_ptrofs_neg]
theorem int64_ptrofs_neg (p : ptrofs) (H : Archi.ptr64 = true) :
    Int64.neg (Ptrofs.to_int64 p) = Ptrofs.to_int64 (Ptrofs.neg p) := by
  apply word_ext
  simp only [Ptrofs.neg, Ptrofs.to_int64, Int64.neg, wordNeg,
    Int64.repr, wordRepr, Ptrofs.wordsize, H, if_true,
    Ptrofs.intval, Ptrofs.unsigned, wordModulus]
  rw [Int.emod_emod]
  exact (Int.ModEq.neg (Int.mod_modEq p.intval (2 ^ 64))).eq

@[rocq_alias ptrofs_int64_add]
theorem ptrofs_int64_add (i : int64) (k : ptrofs)
    (H : Archi.ptr64 = true) :
    Ptrofs.add (Ptrofs.of_int64 i) k =
      Ptrofs.of_int64 (Int64.add i (Ptrofs.to_int64 k)) := by
  apply word_ext
  simp [Ptrofs.add, Ptrofs.of_int64, Int64.add, Ptrofs.to_int64,
    wordAdd, Ptrofs.repr, Int64.repr, wordRepr, Ptrofs.wordsize, H,
    Int64.intval, Int64.unsigned, Ptrofs.intval, Ptrofs.unsigned,
    wordModulus]

@[rocq_alias weak_valid_nil_paddr_base]
theorem weak_valid_nil_paddr_base (a : ptrofs) (sz : _root_.Int)
    (H : Ptrofs.unsigned (Ptrofs.repr (-Ptrofs.unsigned a)) ≤ sz)
    (Hne : Ptrofs.unsigned a ≠ 0)
    (Hmax : Ptrofs.unsigned a + sz ≤ Ptrofs.max_unsigned) : False := by
  let M := wordModulus Ptrofs.wordsize
  have HM : 0 < M := wordModulus_pos _
  have HaRange := a.intrange
  have Ha0 : 0 ≤ a.intval := by omega
  have HaM : a.intval < M := by exact HaRange.2
  simp only [Ptrofs.unsigned, Ptrofs.intval, Ptrofs.repr, wordRepr] at H Hne
  change a.intval + sz ≤ M - 1 at Hmax
  have Ha : 0 < a.intval := by omega
  have Hmod : -a.intval % M = M - a.intval := by
    rw [Int.neg_emod_eq_sub_emod]
    apply Int.emod_eq_of_lt <;> omega
  rw [Hmod] at H
  omega

@[rocq_alias paddr_no_overflow_cond]
theorem paddr_no_overflow_cond (i : int64) (a : ptrofs) (sz : _root_.Int)
    (H : Ptrofs.unsigned (Ptrofs.sub (Ptrofs.of_int64 i) a) ≤ sz)
    (Hmax : Ptrofs.unsigned a + sz ≤ Ptrofs.max_unsigned) :
    0 ≤ Int64.unsigned i - Ptrofs.unsigned a ∧
      Int64.unsigned i - Ptrofs.unsigned a ≤ sz := by
  let M := wordModulus Ptrofs.wordsize
  have Hws : Ptrofs.wordsize = 64 := by
    simp [Ptrofs.wordsize, Archi.ptr64]
  have HM : 0 < M := wordModulus_pos _
  have HiRange := i.intrange
  have HaRange := a.intrange
  have Hi0 : 0 ≤ i.intval := by omega
  have Ha0 : 0 ≤ a.intval := by omega
  have HiM : i.intval < M := by
    simpa [M, Hws, wordModulus] using HiRange.2
  have HaM : a.intval < M := HaRange.2
  simp only [Ptrofs.unsigned, Ptrofs.intval, Ptrofs.sub, Ptrofs.of_int64,
    wordSub, Ptrofs.repr, wordRepr, Int64.unsigned, Int64.intval] at H Hmax ⊢
  rw [Int.emod_eq_of_lt Hi0 HiM] at H
  change a.intval + sz ≤ M - 1 at Hmax
  let D := i.intval - a.intval
  have HDlow : -M < D := by dsimp [D]; omega
  have HDhigh : D < M := by dsimp [D]; omega
  have HD0 : 0 ≤ D := by
    by_contra Hnot
    have HDneg : D < 0 := by omega
    have Hmod : D % M = D + M := by
      rw [← Int.add_emod_right D M]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    change D % M ≤ sz at H
    rw [Hmod] at H
    dsimp [D] at H
    omega
  have Hmod : D % M = D := Int.emod_eq_of_lt HD0 HDhigh
  change D % M ≤ sz at H
  rw [Hmod] at H
  dsimp [D] at HD0 H ⊢
  exact ⟨HD0, H⟩

@[rocq_alias paddr_no_overflow_cond_lt]
theorem paddr_no_overflow_cond_lt (i : int64) (a : ptrofs) (sz : _root_.Int)
    (H : Ptrofs.unsigned (Ptrofs.sub (Ptrofs.of_int64 i) a) < sz)
    (Hmax : Ptrofs.unsigned a + sz ≤ Ptrofs.max_unsigned) :
    0 ≤ Int64.unsigned i - Ptrofs.unsigned a ∧
      Int64.unsigned i - Ptrofs.unsigned a < sz := by
  let M := wordModulus Ptrofs.wordsize
  have Hws : Ptrofs.wordsize = 64 := by
    simp [Ptrofs.wordsize, Archi.ptr64]
  have HM : 0 < M := wordModulus_pos _
  have HiRange := i.intrange
  have HaRange := a.intrange
  have Hi0 : 0 ≤ i.intval := by omega
  have Ha0 : 0 ≤ a.intval := by omega
  have HiM : i.intval < M := by
    simpa [M, Hws, wordModulus] using HiRange.2
  have HaM : a.intval < M := HaRange.2
  simp only [Ptrofs.unsigned, Ptrofs.intval, Ptrofs.sub, Ptrofs.of_int64,
    wordSub, Ptrofs.repr, wordRepr, Int64.unsigned, Int64.intval] at H Hmax ⊢
  rw [Int.emod_eq_of_lt Hi0 HiM] at H
  change a.intval + sz ≤ M - 1 at Hmax
  let D := i.intval - a.intval
  have HDlow : -M < D := by dsimp [D]; omega
  have HDhigh : D < M := by dsimp [D]; omega
  have HD0 : 0 ≤ D := by
    by_contra Hnot
    have HDneg : D < 0 := by omega
    have Hmod : D % M = D + M := by
      rw [← Int.add_emod_right D M]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    change D % M < sz at H
    rw [Hmod] at H
    dsimp [D] at H
    omega
  have Hmod : D % M = D := Int.emod_eq_of_lt HD0 HDhigh
  change D % M < sz at H
  rw [Hmod] at H
  dsimp [D] at HD0 H ⊢
  exact ⟨HD0, H⟩

@[rocq_alias lxor_size]
theorem lxor_size (a b : _root_.Int)
    (HA : 0 ≤ a ∧ a ≤ Ptrofs.max_unsigned)
    (HB : 0 ≤ b ∧ b ≤ Ptrofs.max_unsigned) :
    0 ≤ _root_.Int.xor a b ∧
      _root_.Int.xor a b ≤ Ptrofs.max_unsigned := by
  rcases Int.eq_ofNat_of_zero_le HA.1 with ⟨an, rfl⟩
  rcases Int.eq_ofNat_of_zero_le HB.1 with ⟨bn, rfl⟩
  have Han : an < 2 ^ 64 := by
    simp [Ptrofs.max_unsigned, wordMaxUnsigned, wordModulus,
      Ptrofs.wordsize, Archi.ptr64] at HA
    omega
  have Hbn : bn < 2 ^ 64 := by
    simp [Ptrofs.max_unsigned, wordMaxUnsigned, wordModulus,
      Ptrofs.wordsize, Archi.ptr64] at HB
    omega
  have Hxor := Nat.xor_lt_two_pow Han Hbn
  change 0 ≤ Int.ofNat (an ^^^ bn) ∧
    Int.ofNat (an ^^^ bn) ≤ Ptrofs.max_unsigned
  constructor
  · exact Int.natCast_nonneg _
  · simp [Ptrofs.max_unsigned, wordMaxUnsigned, wordModulus,
      Ptrofs.wordsize, Archi.ptr64]
    omega

@[rocq_alias int64_ptrofs_xor_comm]
theorem int64_ptrofs_xor_comm (p1 p2 : ptrofs) :
    Int64.xor (Ptrofs.to_int64 p1) (Ptrofs.to_int64 p2) =
      Ptrofs.to_int64 (Ptrofs.xor p1 p2) := by
  apply word_ext
  have Hws : Ptrofs.wordsize = 64 := by
    simp [Ptrofs.wordsize, Archi.ptr64]
  have Hp10 : 0 ≤ p1.intval := p1.intrange.1
  have Hp20 : 0 ≤ p2.intval := p2.intrange.1
  have Hp1M : p1.intval < wordModulus 64 := by
    simpa [Hws, wordModulus] using! p1.intrange.2
  have Hp2M : p2.intval < wordModulus 64 := by
    simpa [Hws, wordModulus] using! p2.intrange.2
  have Hp1Bounds : 0 ≤ p1.intval ∧ p1.intval ≤ Ptrofs.max_unsigned := by
    constructor
    · exact Hp10
    · change p1.intval ≤ wordModulus Ptrofs.wordsize - 1
      have := p1.intrange.2
      simp only [wordModulus] at this ⊢
      omega
  have Hp2Bounds : 0 ≤ p2.intval ∧ p2.intval ≤ Ptrofs.max_unsigned := by
    constructor
    · exact Hp20
    · change p2.intval ≤ wordModulus Ptrofs.wordsize - 1
      have := p2.intrange.2
      simp only [wordModulus] at this ⊢
      omega
  have Hxor := lxor_size p1.intval p2.intval Hp1Bounds Hp2Bounds
  simp only [Int64.xor, Ptrofs.to_int64, Ptrofs.xor, wordXor,
    Int64.repr, wordRepr, Ptrofs.unsigned, Ptrofs.intval]
  simp only [Int.emod_eq_of_lt Hp10 Hp1M,
    Int.emod_eq_of_lt Hp20 Hp2M, Hws]
  have HxorLt : _root_.Int.xor p1.intval p2.intval < wordModulus 64 := by
    simp [Ptrofs.max_unsigned, wordMaxUnsigned, wordModulus,
      Ptrofs.wordsize, Archi.ptr64] at Hxor
    simp only [wordModulus]
    omega
  simp only [Int.emod_eq_of_lt Hxor.1 HxorLt]

end AUX

section RULES

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

@[rocq_alias discrete_fun_op]
theorem discrete_fun_op {A : Type _} {B : A → Type _} [∀ a, UCMRA (B a)]
    (f g : DiscreteFun B) :
    f • g = fun a => f a • g a := rfl

private theorem uninit_init_contra_sep (q : Iris.Std.Qp) :
    (iprop(uninit q ∗ init) : iProp «Σ») ⊢ iprop(False) := by
  unfold uninit init
  refine BIBase.Entails.trans
    (own_valid_2 (clightmemGS.clightinit_name «Σ»)
      (uninit_r q) init_r) ?_
  apply pure_mono
  intro H
  exact H

@[rocq_alias uninit_init_contra]
theorem uninit_init_contra (q : Iris.Std.Qp) :
    ⊢@{iProp «Σ»} iprop(uninit q -∗ init -∗ False) := by
  iintro P P'
  iapply (uninit_init_contra_sep q)
  isplitl [P]
  · iexact P
  · iexact P'

private theorem uninit_r_op (q1 q2 : Iris.Std.Qp) :
    uninit_r (q1 + q2) = uninit_r q1 • uninit_r q2 := by
  apply ULift.ext
  change Csum.inl (q1 + q2, Agree.toAgree ()) =
    Csum.inl
      ((q1, Agree.toAgree ()) • (q2, Agree.toAgree ()))
  congr 2
  exact (Agree.agree_idemp _).symm

@[rocq_alias uninit_sum]
theorem uninit_sum (q1 q2 : Iris.Std.Qp) :
    ⊢@{iProp «Σ»} iprop(uninit q1 -∗ uninit q2 -∗ uninit (q1 + q2)) := by
  iintro P P'
  unfold uninit
  rw [uninit_r_op, own_op]
  isplitl [P]
  · iexact P
  · iexact P'

@[rocq_alias uninit_split]
theorem uninit_split (q1 q2 : Iris.Std.Qp) :
    ⊢@{iProp «Σ»} iprop(uninit (q1 + q2) -∗ uninit q1 ∗ uninit q2) := by
  iintro P
  iunfold uninit in P
  iunfold uninit
  ieval (rewrite [uninit_r_op, own_op]) at P
  iexact P

private theorem uninit_r_update : uninit_r 1 ~~>₀ init_r := by
  apply ulift_update
  let : Exclusive (1 : Iris.Std.Qp) := {
    exclusive_l := fun y H => UFraction.one_whole.2 ⟨y, H⟩
  }
  apply Iris.Discrete.Update.exclusive
  exact Iris.Agree.toAgree_valid

@[rocq_alias update_to_init]
theorem update_to_init :
    (uninit (1 : Iris.Std.Qp) : iProp «Σ») ⊢ |==> init := by
  unfold uninit init
  exact own_update (clightmemGS.clightinit_name «Σ») uninit_r_update

@[rocq_alias init_core_id]
instance init_core_id : CoreId (init_r : initR) := by
  unfold init_r
  infer_instance

@[rocq_alias init_persistent]
instance init_persistent : Persistent (init : iProp «Σ») := by
  unfold init
  infer_instance

@[rocq_alias _has_size_core_id]
instance _has_size_core_id (b : Option block) (s : _root_.Int) :
    CoreId (_has_size b s) := by
  constructor
  change Iris.Discrete.Prod.pcore (_has_size b s) = some (_has_size b s)
  apply (Iris.Discrete.Prod.pcore_some_iff _ _).mpr
  constructor
  · apply (Iris.Discrete.Prod.pcore_some_iff _ _).mpr
    constructor
    · apply (Iris.Discrete.Prod.pcore_some_iff _ _).mpr
      exact ⟨Iris.Discrete.CMRA.pcore_unit, Iris.Discrete.CMRA.pcore_unit⟩
    · have Hfun : ∀ b', CoreId (__has_size b s b') := by
        intro b'
        rcases b with _ | b <;> rcases b' with _ | b'
        · change CoreId (some (Shot s))
          unfold Shot
          infer_instance
        · change CoreId (none : Option (oneshotR _root_.Int))
          infer_instance
        · change CoreId (none : Option (oneshotR _root_.Int))
          infer_instance
        · simp only [__has_size]
          by_cases H : b' = b
          · rw [if_pos H]
            unfold Shot
            infer_instance
          · rw [if_neg H]
            infer_instance
      exact (discreteFun_core_id (__has_size b s) Hfun).core_id
  · exact Iris.Discrete.CMRA.pcore_unit

@[rocq_alias _has_size_core]
theorem _has_size_core (b : Option block) (s : _root_.Int) :
    core (_has_size b s) = _has_size b s :=
  Iris.Discrete.CMRA.core_eq_self _

@[rocq_alias _has_size_persistent]
instance _has_size_persistent (b : Option block) (s : _root_.Int) :
    Persistent
      (own (clightmemGS.clightmem_name «Σ») (ULift.up (_has_size b s)) :
        iProp «Σ») := by
  infer_instance

@[rocq_alias _has_size_dup]
theorem _has_size_dup (b : Option block) (s : _root_.Int) :
    (own (clightmemGS.clightmem_name «Σ») (ULift.up (_has_size b s)) :
      iProp «Σ») ⊢
      iprop(own (clightmemGS.clightmem_name «Σ») (ULift.up (_has_size b s)) ∗
        own (clightmemGS.clightmem_name «Σ») (ULift.up (_has_size b s))) := by
  iintro #H
  isplitl
  · iexact H
  · iexact H

@[rocq_alias _has_size_unique]
theorem _has_size_unique (b : Option block) (s0 s1 : _root_.Int) :
    (own (clightmemGS.clightmem_name «Σ»)
      (ULift.up (_has_size b s0 • _has_size b s1)) : iProp «Σ») ⊢
      iprop(⌜s0 = s1⌝) := by
  refine BIBase.Entails.trans
    (own_valid (clightmemGS.clightmem_name «Σ»)
      (ULift.up (_has_size b s0 • _has_size b s1))) ?_
  apply pure_mono
  intro H
  change memValid (_has_size b s0 • _has_size b s1) at H
  have Hs := H.1.1.2
  have Hb := Hs b
  change ✓ (__has_size b s0 b • __has_size b s1 b) at Hb
  rcases b with _ | b
  · change ✓ (some (Shot s0) • some (Shot s1)) at Hb
    exact Agree.toAgree_op_valid.mp Hb
  · simp only [__has_size] at Hb
    exact Agree.toAgree_op_valid.mp Hb

@[rocq_alias _has_base_core_id]
instance _has_base_core_id (b : Option block) (s : ptrofs) :
    CoreId (_has_base b s) := by
  constructor
  change Iris.Discrete.Prod.pcore (_has_base b s) = some (_has_base b s)
  apply (Iris.Discrete.Prod.pcore_some_iff _ _).mpr
  constructor
  · apply (Iris.Discrete.Prod.pcore_some_iff _ _).mpr
    constructor
    · apply (Iris.Discrete.Prod.pcore_some_iff _ _).mpr
      exact ⟨Iris.Discrete.CMRA.pcore_unit, Iris.Discrete.CMRA.pcore_unit⟩
    · exact Iris.Discrete.CMRA.pcore_unit
  · have Hfun : ∀ b', CoreId (__has_base b s b') := by
      intro b'
      rcases b with _ | b <;> rcases b' with _ | b'
      · change CoreId (some (Shot s))
        unfold Shot
        infer_instance
      · change CoreId (none : Option (oneshotR ptrofsO))
        infer_instance
      · change CoreId (none : Option (oneshotR ptrofsO))
        infer_instance
      · simp only [__has_base]
        by_cases H : b' = b
        · rw [if_pos H]
          unfold Shot
          infer_instance
        · rw [if_neg H]
          infer_instance
    exact (discreteFun_core_id (__has_base b s) Hfun).core_id

@[rocq_alias _has_base_core]
theorem _has_base_core (b : Option block) (s : ptrofs) :
    core (_has_base b s) = _has_base b s :=
  Iris.Discrete.CMRA.core_eq_self _

@[rocq_alias _has_base_persistent]
instance _has_base_persistent (b : Option block) (s : ptrofs) :
    Persistent
      (own (clightmemGS.clightmem_name «Σ») (ULift.up (_has_base b s)) :
        iProp «Σ») := by
  infer_instance

@[rocq_alias _has_base_dup]
theorem _has_base_dup (b : Option block) (s : ptrofs) :
    (own (clightmemGS.clightmem_name «Σ») (ULift.up (_has_base b s)) :
      iProp «Σ») ⊢
      iprop(own (clightmemGS.clightmem_name «Σ») (ULift.up (_has_base b s)) ∗
        own (clightmemGS.clightmem_name «Σ») (ULift.up (_has_base b s))) := by
  iintro #H
  isplitl
  · iexact H
  · iexact H

@[rocq_alias _has_base_unique]
theorem _has_base_unique (b : Option block) (s0 s1 : ptrofs) :
    (own (clightmemGS.clightmem_name «Σ»)
      (ULift.up (_has_base b s0 • _has_base b s1)) : iProp «Σ») ⊢
      iprop(⌜s0 = s1⌝) := by
  refine BIBase.Entails.trans
    (own_valid (clightmemGS.clightmem_name «Σ»)
      (ULift.up (_has_base b s0 • _has_base b s1))) ?_
  apply pure_mono
  intro H
  change memValid (_has_base b s0 • _has_base b s1) at H
  have Hs := H.1.2
  have Hb := Hs b
  change ✓ (__has_base b s0 b • __has_base b s1 b) at Hb
  rcases b with _ | b
  · change ✓ (some (Shot s0) • some (Shot s1)) at Hb
    exact Agree.toAgree_op_valid.mp Hb
  · simp only [__has_base] at Hb
    exact Agree.toAgree_op_valid.mp Hb

@[rocq_alias _has_offset_slide]
theorem _has_offset_slide (vaddr : val) (m : metadata) (ofs k : ptrofs) :
    (_has_offset vaddr m ofs : iProp «Σ») ⊢
      _has_offset (Val.addl vaddr (Vptrofs k)) m (Ptrofs.add ofs k) := by
  iintro A
  iunfold _has_offset in A
  iunfold _has_offset
  ieval (rewrite [Seal.sealing_eq]) in A
  ieval (rewrite [Seal.sealing_eq])
  icases A with ⟨S, A⟩
  isplitl [S]
  · iexact S
  · cases vaddr with
    | Vundef =>
        ieval (simp) in A
        icases A with %H
        contradiction
    | Vint i =>
        ieval (simp [Archi.ptr64]) in A
        icases A with %H
        contradiction
    | Vlong i =>
        ieval (simp [Archi.ptr64]) in A
        ieval (simp [Archi.ptr64, Vptrofs, Val.addl])
        icases A with ⟨%a, B, %H⟩
        iexists a
        isplitl [B]
        · iexact B
        · ipure_intro
          rcases H with ⟨Hofs, Hbase, Hmax⟩
          exact ⟨by
            rw [Hofs, ← Ptrofs.sub_add_l,
              ptrofs_int64_add i k (by simp [Archi.ptr64])],
            Hbase, Hmax⟩
    | Vfloat f =>
        ieval (simp) in A
        icases A with %H
        contradiction
    | Vsingle f =>
        ieval (simp) in A
        icases A with %H
        contradiction
    | Vptr b ofs' =>
        ieval (simp) in A
        ieval (simp [Archi.ptr64, Vptrofs, Val.addl])
        icases A with %H
        ipure_intro
        rcases H with ⟨Hblk, Hofs, Hmax⟩
        exact ⟨Hblk, by
          rw [← Hofs,
            Ptrofs.of_int64_to_int64 k (by simp [Archi.ptr64])], Hmax⟩

@[rocq_alias _has_offset_slide_rev]
theorem _has_offset_slide_rev (vaddr : val) (m : metadata) (ofs k : ptrofs) :
    (_has_offset (Val.addl vaddr (Vptrofs k)) m (Ptrofs.add ofs k) :
      iProp «Σ») ⊢ _has_offset vaddr m ofs := by
  iintro A
  iunfold _has_offset in A
  iunfold _has_offset
  ieval (rewrite [Seal.sealing_eq]) in A
  ieval (rewrite [Seal.sealing_eq])
  icases A with ⟨S, A⟩
  isplitl [S]
  · iexact S
  · cases vaddr with
    | Vundef =>
        ieval (simp [Val.addl]) in A
        icases A with %H
        contradiction
    | Vint i =>
        ieval (simp [Val.addl]) in A
        icases A with %H
        contradiction
    | Vlong i =>
        ieval (simp [Archi.ptr64, Vptrofs, Val.addl]) in A
        ieval (simp [Archi.ptr64])
        icases A with ⟨%a, B, %H⟩
        iexists a
        isplitl [B]
        · iexact B
        · ipure_intro
          rcases H with ⟨Hofs, Hbase, Hmax⟩
          have X : Ptrofs.add ofs k =
              Ptrofs.add (Ptrofs.sub (Ptrofs.of_int64 i) a) k := by
            rw [Hofs, ← ptrofs_int64_add i k (by simp [Archi.ptr64]),
              Ptrofs.sub_add_l]
          have X' := congrArg (fun x => Ptrofs.add x (Ptrofs.neg k)) X
          have Hofs' : ofs = Ptrofs.sub (Ptrofs.of_int64 i) a := by
            simpa only [Ptrofs.add_assoc, Ptrofs.add_neg_zero,
              Ptrofs.add_zero] using X'
          exact ⟨Hofs', Hbase, Hmax⟩
    | Vfloat f =>
        ieval (simp [Val.addl]) in A
        icases A with %H
        contradiction
    | Vsingle f =>
        ieval (simp [Val.addl]) in A
        icases A with %H
        contradiction
    | Vptr b ofs' =>
        ieval (simp [Archi.ptr64, Vptrofs, Val.addl]) in A
        ieval (simp)
        icases A with %H
        ipure_intro
        rcases H with ⟨Hblk, Hofs, Hmax⟩
        rw [Ptrofs.of_int64_to_int64 k (by simp [Archi.ptr64])] at Hofs
        have X' := congrArg (fun x => Ptrofs.add x (Ptrofs.neg k)) Hofs
        have Hofs' : ofs = ofs' := by
          simpa only [Ptrofs.add_assoc, Ptrofs.add_neg_zero,
            Ptrofs.add_zero] using X'
        exact ⟨Hblk, Hofs', Hmax⟩

@[rocq_alias _has_offset_unique]
theorem _has_offset_unique (vaddr : val) (m : metadata) (ofs0 ofs1 : ptrofs) :
    (iprop(_has_offset vaddr m ofs0 ∗ _has_offset vaddr m ofs1) :
      iProp «Σ») ⊢ iprop(⌜ofs0 = ofs1⌝) := by
  iintro ⟨A, B⟩
  iunfold _has_offset in A B
  ieval (rewrite [Seal.sealing_eq]) in A B
  icases A with ⟨_S, A⟩
  icases B with ⟨_S', B⟩
  cases vaddr with
  | Vundef =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | Vint i =>
      ieval (simp [Archi.ptr64]) in A
      icases A with %H
      contradiction
  | Vlong i =>
      ieval (simp [Archi.ptr64]) in A B
      icases A with ⟨%a, A, %HA⟩
      icases B with ⟨%a0, B, %HB⟩
      ihave %Heq : iprop(⌜a = a0⌝) $$ [A B]
      · iapply (_has_base_unique m.blk a a0)
        rw [show ULift.up (_has_base m.blk a • _has_base m.blk a0) =
          (ULift.up (_has_base m.blk a) : ClightMemRA) •
            ULift.up (_has_base m.blk a0) by rfl, own_op]
        isplitl [A]
        · iexact A
        · iexact B
      ipure_intro
      rcases HA with ⟨HA, _, _⟩
      rcases HB with ⟨HB, _, _⟩
      rw [HA, HB, Heq]
  | Vfloat f =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | Vsingle f =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | Vptr b ofs =>
      ieval (simp) in A B
      icases A with %HA
      icases B with %HB
      ipure_intro
      exact HA.2.1.trans HB.2.1.symm

@[rocq_alias _has_offset_persistent]
instance _has_offset_persistent (vaddr : val) (m : metadata) (ofs : ptrofs) :
    Persistent (_has_offset vaddr m ofs : iProp «Σ») := by
  unfold _has_offset
  rw [Seal.sealing_eq]
  cases vaddr <;> simp [Archi.ptr64] <;> infer_instance

@[rocq_alias _has_offset_dup]
theorem _has_offset_dup (vaddr : val) (m : metadata) (ofs : ptrofs) :
    (_has_offset vaddr m ofs : iProp «Σ») ⊢
      iprop(_has_offset vaddr m ofs ∗ _has_offset vaddr m ofs) := by
  iintro #H
  isplitl
  · iexact H
  · iexact H

@[rocq_alias _has_offset_nooverflow]
theorem _has_offset_nooverflow (p : val) (ofs : ptrofs) (m : metadata) :
    (_has_offset p m ofs : iProp «Σ») ⊢
      iprop(⌜m.sz ≤ Ptrofs.max_unsigned⌝) := by
  iintro A
  iunfold _has_offset in A
  ieval (rewrite [Seal.sealing_eq]) in A
  icases A with ⟨_S, A⟩
  cases p with
  | Vundef =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | Vint i =>
      ieval (simp [Archi.ptr64]) in A
      icases A with %H
      contradiction
  | Vlong i =>
      ieval (simp [Archi.ptr64]) in A
      icases A with ⟨%a, _B, %H⟩
      ipure_intro
      have Ha := a.intrange.1
      rcases H with ⟨_, _, Hmax⟩
      unfold Ptrofs.unsigned Ptrofs.intval at Hmax
      omega
  | Vfloat f =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | Vsingle f =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | Vptr b ofs' =>
      ieval (simp) in A
      icases A with %H
      ipure_intro
      exact H.2.2

@[rocq_alias _offset_slide]
theorem _offset_slide (vaddr : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp)
    (ofs k : ptrofs) :
    (has_offset vaddr m ofs tg q : iProp «Σ») ⊢
      has_offset (Val.addl vaddr (Vptrofs k)) m (Ptrofs.add ofs k) tg q := by
  iintro A
  iunfold has_offset in A
  iunfold has_offset
  cases Hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      ieval (simp)
      icases A with ⟨ALLOC, A⟩
      isplitl [ALLOC]
      · iexact ALLOC
      · iapply (_has_offset_slide vaddr m ofs k)
        iexact A

@[rocq_alias _offset_slide_rev]
theorem _offset_slide_rev (vaddr : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp)
    (ofs k : ptrofs) :
    (has_offset (Val.addl vaddr (Vptrofs k)) m (Ptrofs.add ofs k) tg q :
      iProp «Σ») ⊢ has_offset vaddr m ofs tg q := by
  iintro A
  iunfold has_offset in A
  iunfold has_offset
  cases Hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      ieval (simp)
      icases A with ⟨ALLOC, A⟩
      isplitl [ALLOC]
      · iexact ALLOC
      · iapply (_has_offset_slide_rev vaddr m ofs k)
        iexact A

@[rocq_alias _offset_unique]
theorem _offset_unique (vaddr : val) (m : metadata)
    (tg0 tg1 : tag) (q0 q1 : Iris.Std.Qp) (ofs0 ofs1 : ptrofs) :
    (iprop(has_offset vaddr m ofs0 tg0 q0 ∗
      has_offset vaddr m ofs1 tg1 q1) : iProp «Σ») ⊢
      iprop(⌜ofs0 = ofs1⌝) := by
  iintro ⟨A, B⟩
  iunfold has_offset in A B
  cases Hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A B
      icases A with ⟨_ALLOC, A⟩
      icases B with ⟨_ALLOC', B⟩
      iapply (_has_offset_unique vaddr m ofs0 ofs1)
      isplitl [A]
      · iexact A
      · iexact B

@[rocq_alias _offset_trivial]
theorem _offset_trivial (b : block) (m : metadata) (tg : tag) (q : Iris.Std.Qp)
    (ofs0 ofs1 : ptrofs) :
    (has_offset (Vptr b ofs0) m ofs1 tg q : iProp «Σ») ⊢
      iprop(⌜m.blk = some b ∧ ofs0 = ofs1⌝) := by
  iintro A
  iunfold has_offset in A
  cases Hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b' =>
      ieval (simp) in A
      icases A with ⟨_ALLOC, A⟩
      iunfold _has_offset in A
      ieval (rewrite [Seal.sealing_eq]) in A
      icases A with ⟨_S, A⟩
      ieval (simp) in A
      icases A with %H
      ipure_intro
      exact ⟨Hblk.symm.trans H.1.symm, H.2.1.symm⟩

private theorem has_size_unique_sep (b0 b1 : Option block)
    (s0 s1 : _root_.Int) (H : b0 = b1) :
    (iprop(
      own (clightmemGS.clightmem_name «Σ») (ULift.up (_has_size b0 s0)) ∗
      own (clightmemGS.clightmem_name «Σ») (ULift.up (_has_size b1 s1))) :
      iProp «Σ») ⊢ iprop(⌜s0 = s1⌝) := by
  subst b1
  iintro ⟨A, B⟩
  iapply (_has_size_unique b0 s0 s1)
  rw [show ULift.up (_has_size b0 s0 • _has_size b0 s1) =
    (ULift.up (_has_size b0 s0) : ClightMemRA) •
      ULift.up (_has_size b0 s1) by rfl, own_op]
  isplitl [A]
  · iexact A
  · iexact B

private theorem own_valid_6_mem (r1 r2 r3 r4 r5 r6 : memUR) :
    (iprop(
      own (clightmemGS.clightmem_name «Σ») (ULift.up r1) ∗
      own (clightmemGS.clightmem_name «Σ») (ULift.up r2) ∗
      own (clightmemGS.clightmem_name «Σ») (ULift.up r3) ∗
      own (clightmemGS.clightmem_name «Σ») (ULift.up r4) ∗
      own (clightmemGS.clightmem_name «Σ») (ULift.up r5) ∗
      own (clightmemGS.clightmem_name «Σ») (ULift.up r6)) :
      iProp «Σ») ⊢
      iprop(⌜✓ (ULift.up (r1 • (r2 • (r3 • (r4 • (r5 • r6))))) :
        ClightMemRA)⌝) := by
  let γ := clightmemGS.clightmem_name «Σ»
  have Hop :
      (own γ (ULift.up (r1 • (r2 • (r3 • (r4 • (r5 • r6))))) :
        ClightMemRA) : iProp «Σ») =
        iprop(own γ (ULift.up r1) ∗ own γ (ULift.up r2) ∗
          own γ (ULift.up r3) ∗ own γ (ULift.up r4) ∗
          own γ (ULift.up r5) ∗ own γ (ULift.up r6)) := by
    rw [show (ULift.up (r1 • (r2 • (r3 • (r4 • (r5 • r6))))) :
        ClightMemRA) =
      ULift.up r1 • (ULift.up r2 • (ULift.up r3 •
        (ULift.up r4 • (ULift.up r5 • ULift.up r6)))) by rfl]
    rw [own_op γ (ULift.up r1), own_op γ (ULift.up r2),
      own_op γ (ULift.up r3), own_op γ (ULift.up r4),
      own_op γ (ULift.up r5)]
  exact BIBase.Entails.trans (BIBase.Entails.of_eq Hop.symm)
    (own_valid γ (ULift.up (r1 • (r2 • (r3 • (r4 • (r5 • r6)))))))

private theorem allocatedPart_op (x y : memUR) :
    allocatedPart (x • y) = allocatedPart x • allocatedPart y := rfl

private theorem sizePart_op (x y : memUR) :
    sizePart (x • y) = sizePart x • sizePart y := rfl

private theorem addressPart_op (x y : memUR) :
    addressPart (x • y) = addressPart x • addressPart y := rfl

private theorem pointstoPart_op (x y : memUR) :
    pointstoPart (x • y) = pointstoPart x • pointstoPart y := rfl

private theorem allocation_resource_facts (b b0 : block) (tg0 tg1 : tag)
    (q0 q1 : Iris.Std.Qp) (s0 s1 : _root_.Int) (a a0 : ptrofs) (Hne : b ≠ b0) :
    let R : memUR :=
      _allocated_with b tg0 q0 •
        (_has_size (some b) s0 •
          (_has_base (some b) a •
            (_allocated_with b0 tg1 q1 •
              (_has_size (some b0) s1 • _has_base (some b0) a0))))
    (∃ dq0, Iris.Discrete.View.frag (allocatedPart R) b =
      some (dq0, Agree.toAgree tg0)) ∧
    sizePart R (some b) = some (Shot s0) ∧
    addressPart R (some b) = some (Shot a) ∧
    (∃ dq1, Iris.Discrete.View.frag (allocatedPart R) b0 =
      some (dq1, Agree.toAgree tg1)) ∧
    sizePart R (some b0) = some (Shot s1) ∧
    addressPart R (some b0) = some (Shot a0) := by
  dsimp
  constructor
  · refine ⟨Iris.Discrete.DFrac.own q0, ?_⟩
    simp only [allocatedPart_op]
    simp only [allocatedPart, _allocated_with, _has_size, _has_base,
      Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]
    rw [← Iris.Discrete.Auth.frag_op]
    change (__allocated_with b tg0 q0 • __allocated_with b0 tg1 q1) b =
      some (Iris.Discrete.DFrac.own q0, Agree.toAgree tg0)
    rw [discreteFunLookupOp]
    simp [__allocated_with, Hne]
    rfl
  · constructor
    · simp only [sizePart_op]
      simp only [sizePart, _allocated_with, _has_size, _has_base,
        Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]
      rw [discreteFunLookupOp]
      simp [__has_size, Hne] <;> rfl
    · constructor
      · simp only [addressPart_op]
        simp only [addressPart, _allocated_with, _has_size, _has_base,
          Iris.Discrete.CMRA.unit_left_id]
        rw [discreteFunLookupOp]
        simp [__has_base, Hne] <;> rfl
      · constructor
        · refine ⟨Iris.Discrete.DFrac.own q1, ?_⟩
          simp only [allocatedPart_op]
          simp only [allocatedPart, _allocated_with, _has_size, _has_base,
            Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]
          rw [← Iris.Discrete.Auth.frag_op]
          change (__allocated_with b tg0 q0 • __allocated_with b0 tg1 q1) b0 =
            some (Iris.Discrete.DFrac.own q1, Agree.toAgree tg1)
          rw [discreteFunLookupOp]
          simp [__allocated_with, Ne.symm Hne]
          rfl
        · constructor
          · simp only [sizePart_op]
            simp only [sizePart, _allocated_with, _has_size, _has_base,
              Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]
            rw [discreteFunLookupOp]
            simp [__has_size, Ne.symm Hne] <;> rfl
          · simp only [addressPart_op]
            simp only [addressPart, _allocated_with, _has_size, _has_base,
              Iris.Discrete.CMRA.unit_left_id]
            rw [discreteFunLookupOp]
            simp [__has_base, Ne.symm Hne] <;> rfl

private theorem point_resource_facts (b b0 : block)
    (z0 z1 : _root_.Int) (mvs0 mvs1 : List memval) (mv0 mv1 : memval)
    (q0 q1 : Iris.Std.Qp) (s0 s1 : _root_.Int) (a a0 : ptrofs)
    (Hne : b ≠ b0)
    (Hlen0 : 0 < _root_.Int.ofNat mvs0.length)
    (Hlen1 : 0 < _root_.Int.ofNat mvs1.length)
    (Hget0 : mvs0[0]? = some mv0) (Hget1 : mvs1[0]? = some mv1) :
    let R : memUR :=
      _points_to b z0 mvs0 q0 •
        (_has_size (some b) s0 •
          (_has_base (some b) a •
            (_points_to b0 z1 mvs1 q1 •
              (_has_size (some b0) s1 • _has_base (some b0) a0))))
    (∃ dq0, Iris.Discrete.View.frag (pointstoPart R) b z0 =
      some (dq0, Agree.toAgree mv0)) ∧
    sizePart R (some b) = some (Shot s0) ∧
    addressPart R (some b) = some (Shot a) ∧
    (∃ dq1, Iris.Discrete.View.frag (pointstoPart R) b0 z1 =
      some (dq1, Agree.toAgree mv1)) ∧
    sizePart R (some b0) = some (Shot s1) ∧
    addressPart R (some b0) = some (Shot a0) := by
  dsimp
  constructor
  · refine ⟨Iris.Discrete.DFrac.own q0, ?_⟩
    simp only [pointstoPart_op]
    simp only [pointstoPart, _points_to, _has_size, _has_base,
      Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]
    rw [← Iris.Discrete.Auth.frag_op]
    change (__points_to b z0 mvs0 q0 • __points_to b0 z1 mvs1 q1)
        b z0 = some (Iris.Discrete.DFrac.own q0, Agree.toAgree mv0)
    rw [discreteFunLookupOp, discreteFunLookupOp]
    change OptionCMRA.optOp (__points_to b z0 mvs0 q0 b z0)
        (__points_to b0 z1 mvs1 q1 b z0) =
      some (Iris.Discrete.DFrac.own q0, Agree.toAgree mv0)
    unfold __points_to
    have Hself : b = b ∧ z0 ≤ z0 ∧
        z0 < z0 + _root_.Int.ofNat mvs0.length := by
      exact ⟨rfl, le_rfl, by omega⟩
    have Hother : ¬(b = b0 ∧ z1 ≤ z0 ∧
        z0 < z1 + _root_.Int.ofNat mvs1.length) := by
      intro H
      exact Hne H.1
    rw [if_pos Hself, if_neg Hother]
    simp only [Int.sub_self, Int.toNat_zero]
    rw [Hget0]
    rfl
  · constructor
    · simp only [sizePart_op]
      simp only [sizePart, _points_to, _has_size, _has_base,
        Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]
      rw [discreteFunLookupOp]
      simp [__has_size, Hne] <;> rfl
    · constructor
      · simp only [addressPart_op]
        simp only [addressPart, _points_to, _has_size, _has_base,
          Iris.Discrete.CMRA.unit_left_id]
        rw [discreteFunLookupOp]
        simp [__has_base, Hne] <;> rfl
      · constructor
        · refine ⟨Iris.Discrete.DFrac.own q1, ?_⟩
          simp only [pointstoPart_op]
          simp only [pointstoPart, _points_to, _has_size, _has_base,
            Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]
          rw [← Iris.Discrete.Auth.frag_op]
          change (__points_to b z0 mvs0 q0 • __points_to b0 z1 mvs1 q1)
              b0 z1 = some (Iris.Discrete.DFrac.own q1, Agree.toAgree mv1)
          rw [discreteFunLookupOp, discreteFunLookupOp]
          change OptionCMRA.optOp (__points_to b z0 mvs0 q0 b0 z1)
              (__points_to b0 z1 mvs1 q1 b0 z1) =
            some (Iris.Discrete.DFrac.own q1, Agree.toAgree mv1)
          unfold __points_to
          have Hother : ¬(b0 = b ∧ z0 ≤ z1 ∧
              z1 < z0 + _root_.Int.ofNat mvs0.length) := by
            intro H
            exact Hne H.1.symm
          have Hself : b0 = b0 ∧ z1 ≤ z1 ∧
              z1 < z1 + _root_.Int.ofNat mvs1.length := by
            exact ⟨rfl, le_rfl, by omega⟩
          rw [if_neg Hother, if_pos Hself]
          simp only [Int.sub_self, Int.toNat_zero]
          rw [Hget1]
          rfl
        · constructor
          · simp only [sizePart_op]
            simp only [sizePart, _points_to, _has_size, _has_base,
              Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]
            rw [discreteFunLookupOp]
            simp [__has_size, Ne.symm Hne] <;> rfl
          · simp only [addressPart_op]
            simp only [addressPart, _points_to, _has_size, _has_base,
              Iris.Discrete.CMRA.unit_left_id]
            rw [discreteFunLookupOp]
            simp [__has_base, Ne.symm Hne] <;> rfl

private theorem metadata_eq_of_fields (m0 m1 : metadata)
    (Hblk : m0.blk = m1.blk) (Hsz : m0.sz = m1.sz) : m0 = m1 := by
  cases m0
  cases m1
  simp_all

@[rocq_alias _offset_unique_meta]
theorem _offset_unique_meta (vaddr : val) (m0 m1 : metadata)
    (tg0 tg1 : tag) (q0 q1 : Iris.Std.Qp) (ofs0 ofs1 : ptrofs) :
    (iprop(has_offset vaddr m0 ofs0 tg0 q0 ∗
      has_offset vaddr m1 ofs1 tg1 q1 ∗
      ⌜valid m0 ofs0 ∧ valid m1 ofs1⌝) : iProp «Σ») ⊢
      iprop(⌜m0 = m1⌝) := by
  iintro ⟨A, B, %HV⟩
  iunfold has_offset in A B
  cases Hblk0 : m0.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
    cases Hblk1 : m1.blk with
    | none =>
        ieval (simp) in B
        icases B with %H
        contradiction
    | some b0 =>
      ieval (simp) in A B
      icases A with ⟨Aa, A⟩
      icases B with ⟨Ba, B⟩
      iunfold _has_offset in A B
      ieval (rewrite [Seal.sealing_eq]) in A B
      icases A with ⟨As, A⟩
      icases B with ⟨Bs, B⟩
      cases vaddr with
      | Vundef =>
          ieval (simp) in A
          icases A with %H
          contradiction
      | Vint i =>
          ieval (simp [Archi.ptr64]) in A
          icases A with %H
          contradiction
      | Vlong i =>
          ieval (simp [Archi.ptr64]) in A B
          icases A with ⟨%a, Ac, %HA⟩
          icases B with ⟨%a0, Bc, %HB⟩
          by_cases Heq : b = b0
          · subst b0
            have Hblk : m0.blk = m1.blk := Hblk0.trans Hblk1.symm
            ihave %Hsz : iprop(⌜m0.sz = m1.sz⌝) $$ [As Bs]
            · iapply (has_size_unique_sep m0.blk m1.blk m0.sz m1.sz Hblk)
              isplitl [As]
              · iexact As
              · iexact Bs
            ipure_intro
            exact metadata_eq_of_fields m0 m1 Hblk Hsz
          · ihave %Hvalid : iprop(⌜✓ (ULift.up
                (_allocated_with b tg0 q0 •
                  (_has_size m0.blk m0.sz •
                    (_has_base m0.blk a •
                      (_allocated_with b0 tg1 q1 •
                        (_has_size m1.blk m1.sz • _has_base m1.blk a0))))) :
                ClightMemRA)⌝) $$ [Aa As Ac Ba Bs Bc]
            · iapply (own_valid_6_mem
                (_allocated_with b tg0 q0) (_has_size m0.blk m0.sz)
                (_has_base m0.blk a) (_allocated_with b0 tg1 q1)
                (_has_size m1.blk m1.sz) (_has_base m1.blk a0))
              iframe
            ipure_intro
            unfold valid at HV
            change memValid
              (_allocated_with b tg0 q0 •
                (_has_size m0.blk m0.sz •
                  (_has_base m0.blk a •
                    (_allocated_with b0 tg1 q1 •
                      (_has_size m1.blk m1.sz • _has_base m1.blk a0))))) at Hvalid
            let R : memUR :=
              _allocated_with b tg0 q0 •
                (_has_size (some b) m0.sz •
                  (_has_base (some b) a •
                    (_allocated_with b0 tg1 q1 •
                      (_has_size (some b0) m1.sz • _has_base (some b0) a0))))
            have HR : memValid R := by
              simpa [R, Hblk0, Hblk1] using Hvalid
            have Hsz0 : 0 < m0.sz := m0.SZPOS (by simp [Hblk0])
            have Hsz1 : 0 < m1.sz := m1.SZPOS (by simp [Hblk1])
            have HF := allocation_resource_facts b b0 tg0 tg1 q0 q1
              m0.sz m1.sz a a0 Heq
            dsimp only at HF
            have Hsep := HR.2.1 b b0 tg0 tg1 m0.sz m1.sz a a0
              Hsz0 Hsz1 Heq HF.1 HF.2.1 HF.2.2.1 HF.2.2.2.1
              HF.2.2.2.2.1 HF.2.2.2.2.2
            have Hcond0 := paddr_no_overflow_cond_lt i a m0.sz (by
              rw [← HA.1]
              exact HV.1) HA.2.2
            have Hcond1 := paddr_no_overflow_cond_lt i a0 m1.sz (by
              rw [← HB.1]
              exact HV.2) HB.2.2
            exfalso
            rcases Hsep with Hsep | Hsep <;> omega
      | Vfloat f =>
          ieval (simp) in A
          icases A with %H
          contradiction
      | Vsingle f =>
          ieval (simp) in A
          icases A with %H
          contradiction
      | Vptr b' ofs =>
          ieval (simp) in A B
          icases A with %HA
          icases B with %HB
          have Hblk : m0.blk = m1.blk := HA.1.symm.trans HB.1
          ihave %Hsz : iprop(⌜m0.sz = m1.sz⌝) $$ [As Bs]
          · iapply (has_size_unique_sep m0.blk m1.blk m0.sz m1.sz Hblk)
            isplitl [As]
            · iexact As
            · iexact Bs
          ipure_intro
          exact metadata_eq_of_fields m0 m1 Hblk Hsz

private theorem val_subl_vptrofs_eq_addl_neg (vaddr : val) (k : ptrofs) :
    Val.subl vaddr (Vptrofs k) =
      Val.addl vaddr (Vptrofs (Ptrofs.neg k)) := by
  simp only [Vptrofs, Archi.ptr64, if_true]
  rw [Val.subl_addl_opp]
  congr 2
  exact int64_ptrofs_neg k (by simp [Archi.ptr64])

@[rocq_alias live_offset_exchage]
theorem live_offset_exchage (vaddr : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp)
    (k : ptrofs) :
    (is_alive m tg q (Val.subl vaddr (Vptrofs k)) : iProp «Σ») ⊢
      has_offset vaddr m k tg q := by
  iintro A
  iunfold is_alive in A
  ieval (rewrite [Seal.sealing_eq]) in A
  iapply (_offset_slide_rev vaddr m tg q k (Ptrofs.neg k))
  rw [Ptrofs.add_neg_zero, ← val_subl_vptrofs_eq_addl_neg]
  iexact A

@[rocq_alias live_offset_exchage_rev]
theorem live_offset_exchage_rev (vaddr : val) (m : metadata) (tg : tag)
    (q : Iris.Std.Qp) (k : ptrofs) :
    (has_offset vaddr m k tg q : iProp «Σ») ⊢
      is_alive m tg q (Val.subl vaddr (Vptrofs k)) := by
  iintro A
  iunfold is_alive
  ieval (rewrite [Seal.sealing_eq])
  rw [val_subl_vptrofs_eq_addl_neg, ← Ptrofs.add_neg_zero k]
  iapply (_offset_slide vaddr m tg q k (Ptrofs.neg k))
  iexact A

@[rocq_alias live_slide]
theorem live_slide (vaddr : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp)
    (k : ptrofs) :
    (is_alive m tg q vaddr : iProp «Σ») ⊢
      is_alive m tg q
        (Val.subl (Val.addl vaddr (Vptrofs k)) (Vptrofs k)) := by
  iintro A
  iunfold is_alive in A
  ieval (rewrite [Seal.sealing_eq]) in A
  ihave A := _offset_slide vaddr m tg q Ptrofs.zero k $$ A
  ieval (rewrite [Ptrofs.add_zero_l]) in A
  iapply (live_offset_exchage_rev (Val.addl vaddr (Vptrofs k)) m tg q k)
  iexact A

@[rocq_alias live_slide_rev]
theorem live_slide_rev (vaddr : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp)
    (k : ptrofs) :
    (is_alive m tg q
      (Val.subl (Val.addl vaddr (Vptrofs k)) (Vptrofs k)) : iProp «Σ») ⊢
      is_alive m tg q vaddr := by
  iintro A
  ihave A := live_offset_exchage (Val.addl vaddr (Vptrofs k)) m tg q k $$ A
  ihave A' : iprop(has_offset (Val.addl vaddr (Vptrofs k)) m
      (Ptrofs.add Ptrofs.zero k) tg q) $$ [A]
  · ieval (rewrite [Ptrofs.add_zero_l])
    iexact A
  ihave A := _offset_slide_rev vaddr m tg q Ptrofs.zero k $$ A'
  iunfold is_alive
  ieval (rewrite [Seal.sealing_eq])
  iexact A

@[rocq_alias live_unique]
theorem live_unique (vaddr : val) (m : metadata) (tg0 tg1 : tag)
    (q0 q1 : Iris.Std.Qp) (ofs0 ofs1 : ptrofs) :
    (iprop(
      is_alive m tg0 q0 (Val.subl vaddr (Vptrofs ofs0)) ∗
      is_alive m tg1 q1 (Val.subl vaddr (Vptrofs ofs1))) : iProp «Σ») ⊢
      iprop(⌜ofs0 = ofs1⌝) := by
  iintro ⟨A, B⟩
  ihave A := live_offset_exchage vaddr m tg0 q0 ofs0 $$ A
  ihave B := live_offset_exchage vaddr m tg1 q1 ofs1 $$ B
  iapply (_offset_unique vaddr m tg0 tg1 q0 q1 ofs0 ofs1)
  isplitl [A]
  · iexact A
  · iexact B

@[rocq_alias live_trivial]
theorem live_trivial (b : block) (m : metadata) (tg : tag) (q : Iris.Std.Qp)
    (ofs0 ofs1 : ptrofs) :
    (is_alive m tg q (Val.subl (Vptr b ofs0) (Vptrofs ofs1)) :
      iProp «Σ») ⊢ iprop(⌜m.blk = some b ∧ ofs0 = ofs1⌝) := by
  iintro A
  ihave A := live_offset_exchage (Vptr b ofs0) m tg q ofs1 $$ A
  iapply (_offset_trivial b m tg q ofs0 ofs1)
  iexact A

@[rocq_alias live_unique_meta]
theorem live_unique_meta (vaddr : val) (m0 m1 : metadata) (tg0 tg1 : tag)
    (q0 q1 : Iris.Std.Qp) (ofs0 ofs1 : ptrofs) :
    (iprop(
      is_alive m0 tg0 q0 (Val.subl vaddr (Vptrofs ofs0)) ∗
      is_alive m1 tg1 q1 (Val.subl vaddr (Vptrofs ofs1)) ∗
      ⌜valid m0 ofs0 ∧ valid m1 ofs1⌝) : iProp «Σ») ⊢
      iprop(⌜m0 = m1⌝) := by
  iintro ⟨A, B, %H⟩
  ihave A := live_offset_exchage vaddr m0 tg0 q0 ofs0 $$ A
  ihave B := live_offset_exchage vaddr m1 tg1 q1 ofs1 $$ B
  iapply (_offset_unique_meta vaddr m0 m1 tg0 tg1 q0 q1 ofs0 ofs1)
  isplitl [A]
  · iexact A
  · isplitl [B]
    · iexact B
    · ipure_intro
      exact H

@[rocq_alias _points_to_ownership]
theorem _points_to_ownership (b : block) (ofs : _root_.Int)
    (mvs : List memval) (q0 q1 : Iris.Std.Qp) :
    _points_to b ofs mvs (q0 + q1) =
      _points_to b ofs mvs q0 • _points_to b ofs mvs q1 := by
  unfold _points_to
  refine Eq.trans ?_ (memUR_op
    (Iris.Discrete.Auth.frag (__points_to b ofs mvs q0))
    (Iris.Discrete.Auth.frag (__points_to b ofs mvs q1))
    (Iris.Discrete.CMRA.unit : _allocatedRA) (Iris.Discrete.CMRA.unit : _allocatedRA)
    (Iris.Discrete.CMRA.unit : _blocksizeRA) (Iris.Discrete.CMRA.unit : _blocksizeRA)
    (Iris.Discrete.CMRA.unit : _blockaddressRA) (Iris.Discrete.CMRA.unit : _blockaddressRA))
  congr 3
  rw [← Iris.Discrete.Auth.frag_op]
  congr 1
  funext b'
  funext ofs'
  rw [discreteFunLookupOp, discreteFunLookupOp]
  unfold __points_to
  split
  · split
    · rw [← OptionCMRA.some_op, ← Iris.Discrete.DFracAgree.Frac.mk_op]
    · rfl
  · rfl

@[rocq_alias points_to_ownership]
theorem points_to_ownership (vaddr : val) (mvs : List memval)
    (m : metadata) (q0 q1 : Iris.Std.Qp) :
    (points_to vaddr m mvs (q0 + q1) : iProp «Σ») ⊣⊢
      iprop(points_to vaddr m mvs q0 ∗ points_to vaddr m mvs q1) := by
  unfold points_to
  simp only [Seal.sealing_eq]
  isplit
  · iintro A
    cases Hblk : m.blk with
    | none =>
        ieval (simp) in A
        icases A with %H
        contradiction
    | some b =>
        ieval (simp) in A
        icases A with ⟨%ofs, B, A, %Hbound⟩
        ieval (rewrite [_points_to_ownership, show
          ULift.up (_points_to b (Ptrofs.unsigned ofs) mvs q0 •
              _points_to b (Ptrofs.unsigned ofs) mvs q1) =
            (ULift.up (_points_to b (Ptrofs.unsigned ofs) mvs q0) :
              ClightMemRA) •
            ULift.up (_points_to b (Ptrofs.unsigned ofs) mvs q1) by rfl,
          own_op]) in B
        icases B with ⟨B0, B1⟩
        ihave A' := _has_offset_dup vaddr m ofs $$ A
        icases A' with ⟨A0, A1⟩
        isplitl [B0 A0]
        · iexists ofs
          isplitl [B0]
          · iexact B0
          · isplitl [A0]
            · iexact A0
            · ipure_intro
              exact Hbound
        · iexists ofs
          isplitl [B1]
          · iexact B1
          · isplitl [A1]
            · iexact A1
            · ipure_intro
              exact Hbound
  · iintro ⟨B, A⟩
    cases Hblk : m.blk with
    | none =>
        ieval (simp) in B
        icases B with %H
        contradiction
    | some b =>
        ieval (simp) in A B
        icases A with ⟨%ofs, A, A', %Hbound1⟩
        icases B with ⟨%ofs0, B, B', %Hbound0⟩
        ihave %Hofs : iprop(⌜ofs0 = ofs⌝) $$ [B' A']
        · iapply (_has_offset_unique vaddr m ofs0 ofs)
          isplitl [B']
          · iexact B'
          · iexact A'
        subst ofs0
        iexists ofs
        isplitl [B A]
        · ieval (rewrite [_points_to_ownership, show
            ULift.up (_points_to b (Ptrofs.unsigned ofs) mvs q0 •
                _points_to b (Ptrofs.unsigned ofs) mvs q1) =
              (ULift.up (_points_to b (Ptrofs.unsigned ofs) mvs q0) :
                ClightMemRA) •
              ULift.up (_points_to b (Ptrofs.unsigned ofs) mvs q1) by rfl,
            own_op])
          isplitl [B]
          · iexact B
          · iexact A
        · isplitl [A']
          · iexact A'
          · ipure_intro
            exact Hbound1

@[rocq_alias _allocated_with_ownership]
theorem _allocated_with_ownership (b : block) (tg : tag) (q0 q1 : Iris.Std.Qp) :
    _allocated_with b tg (q0 + q1) =
      _allocated_with b tg q0 • _allocated_with b tg q1 := by
  unfold _allocated_with
  refine Eq.trans ?_ (memUR_op
    (Iris.Discrete.CMRA.unit : _pointstoRA) (Iris.Discrete.CMRA.unit : _pointstoRA)
    (Iris.Discrete.Auth.frag (__allocated_with b tg q0))
    (Iris.Discrete.Auth.frag (__allocated_with b tg q1))
    (Iris.Discrete.CMRA.unit : _blocksizeRA) (Iris.Discrete.CMRA.unit : _blocksizeRA)
    (Iris.Discrete.CMRA.unit : _blockaddressRA) (Iris.Discrete.CMRA.unit : _blockaddressRA))
  congr 3
  rw [← Iris.Discrete.Auth.frag_op]
  congr 1
  funext b'
  rw [discreteFunLookupOp]
  unfold __allocated_with
  split
  · rw [← OptionCMRA.some_op, ← Iris.Discrete.DFracAgree.Frac.mk_op]
  · rfl

@[rocq_alias _offset_ownership]
theorem _offset_ownership (vaddr : val) (m : metadata) (tg : tag)
    (q0 q1 : Iris.Std.Qp) (ofs : ptrofs) :
    (has_offset vaddr m ofs tg (q0 + q1) : iProp «Σ») ⊣⊢
      iprop(has_offset vaddr m ofs tg q0 ∗
        has_offset vaddr m ofs tg q1) := by
  unfold has_offset
  isplit
  · iintro A
    cases Hblk : m.blk with
    | none =>
        ieval (simp) in A
        icases A with %H
        contradiction
    | some b =>
        ieval (simp) in A
        icases A with ⟨B, A⟩
        ieval (rewrite [_allocated_with_ownership, show
          ULift.up (_allocated_with b tg q0 • _allocated_with b tg q1) =
            (ULift.up (_allocated_with b tg q0) : ClightMemRA) •
              ULift.up (_allocated_with b tg q1) by rfl,
          own_op]) in B
        icases B with ⟨B0, B1⟩
        ihave A' := _has_offset_dup vaddr m ofs $$ A
        icases A' with ⟨A0, A1⟩
        isplitl [B0 A0]
        · isplitl [B0]
          · iexact B0
          · iexact A0
        · isplitl [B1]
          · iexact B1
          · iexact A1
  · iintro ⟨A, B⟩
    cases Hblk : m.blk with
    | none =>
        ieval (simp) in A
        icases A with %H
        contradiction
    | some b =>
        ieval (simp) in A B
        icases A with ⟨A0, A1⟩
        icases B with ⟨B0, _B1⟩
        isplitl [A0 B0]
        · ieval (rewrite [_allocated_with_ownership, show
            ULift.up (_allocated_with b tg q0 • _allocated_with b tg q1) =
              (ULift.up (_allocated_with b tg q0) : ClightMemRA) •
                ULift.up (_allocated_with b tg q1) by rfl,
            own_op])
          isplitl [A0]
          · iexact A0
          · iexact B0
        · iexact A1

@[rocq_alias live_ownership]
theorem live_ownership (vaddr : val) (m : metadata) (tg : tag)
    (q0 q1 : Iris.Std.Qp) :
    (is_alive m tg (q0 + q1) vaddr : iProp «Σ») ⊣⊢
      iprop(is_alive m tg q0 vaddr ∗ is_alive m tg q1 vaddr) := by
  unfold is_alive
  simp only [Seal.sealing_eq]
  exact _offset_ownership vaddr m tg q0 q1 Ptrofs.zero

@[rocq_alias _points_to_nil]
theorem _points_to_nil (blk : block) (ofs : _root_.Int) (q : Iris.Std.Qp)
    (_b : block) (_ofs : _root_.Int) :
    __points_to blk ofs [] q _b _ofs = Iris.Discrete.CMRA.unit := by
  simp [__points_to]
  change (none : Option (Iris.Discrete.DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)) = none
  rfl

@[rocq_alias points_to_nil]
theorem points_to_nil (blk : block) (ofs : _root_.Int) (q : Iris.Std.Qp) :
    __points_to blk ofs [] q = Iris.Discrete.CMRA.unit := by
  funext _b _ofs
  exact _points_to_nil blk ofs q _b _ofs

@[rocq_alias _points_to_content]
theorem _points_to_content (b : block) (ofs : _root_.Int)
    (mvs0 mvs1 : List memval) (q : Iris.Std.Qp) :
    _points_to b ofs (mvs0 ++ mvs1) q =
      _points_to b ofs mvs0 q •
        _points_to b (ofs + _root_.Int.ofNat mvs0.length) mvs1 q := by
  unfold _points_to
  refine Eq.trans ?_ (memUR_op
    (Iris.Discrete.Auth.frag (__points_to b ofs mvs0 q))
    (Iris.Discrete.Auth.frag
      (__points_to b (ofs + _root_.Int.ofNat mvs0.length) mvs1 q))
    (Iris.Discrete.CMRA.unit : _allocatedRA) (Iris.Discrete.CMRA.unit : _allocatedRA)
    (Iris.Discrete.CMRA.unit : _blocksizeRA) (Iris.Discrete.CMRA.unit : _blocksizeRA)
    (Iris.Discrete.CMRA.unit : _blockaddressRA) (Iris.Discrete.CMRA.unit : _blockaddressRA))
  congr 3
  rw [← Iris.Discrete.Auth.frag_op]
  congr 1
  have option_op_none_right
      (x : Option (Iris.Discrete.DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)) :
      x • none = x := by
    change OptionCMRA.optOp x none = x
    exact OptionCMRA.optOp_none_r x
  have option_op_none_left
      (x : Option (Iris.Discrete.DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)) :
      (none : Option (Iris.Discrete.DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)) • x = x := by
    change OptionCMRA.optOp none x = x
    exact OptionCMRA.optOp_none_l x
  funext b' ofs'
  rw [discreteFunLookupOp, discreteFunLookupOp]
  unfold __points_to
  simp only [List.length_append]
  by_cases hb : b' = b
  · subst b'
    simp only [eq_self, _root_.true_and]
    have hn0 : 0 ≤ (_root_.Int.ofNat mvs0.length) :=
      Int.natCast_nonneg _
    have hn1 : 0 ≤ (_root_.Int.ofNat mvs1.length) :=
      Int.natCast_nonneg _
    have hn0cast : (mvs0.length : _root_.Int) =
        _root_.Int.ofNat mvs0.length := rfl
    have hn1cast : (mvs1.length : _root_.Int) =
        _root_.Int.ofNat mvs1.length := rfl
    have hlen :
        _root_.Int.ofNat (mvs0.length + mvs1.length) =
          _root_.Int.ofNat mvs0.length +
            _root_.Int.ofNat mvs1.length :=
      Int.natCast_add _ _
    by_cases hlo : ofs ≤ ofs'
    · by_cases hmid : ofs' < ofs + _root_.Int.ofNat mvs0.length
      · have htotal :
            ofs' < ofs + _root_.Int.ofNat (mvs0.length + mvs1.length) := by
          omega
        have hsecond : ¬(ofs + _root_.Int.ofNat mvs0.length ≤ ofs' ∧
            ofs' < ofs + _root_.Int.ofNat mvs0.length +
              _root_.Int.ofNat mvs1.length) := by
          omega
        rw [if_pos ⟨hlo, htotal⟩, if_pos ⟨hlo, hmid⟩,
          if_neg hsecond, option_op_none_right]
        rw [List.getElem?_append_left]
        apply (Int.toNat_lt (by omega)).2
        omega
      · by_cases htotal :
          ofs' < ofs + _root_.Int.ofNat (mvs0.length + mvs1.length)
        · have hmidle :
              ofs + _root_.Int.ofNat mvs0.length ≤ ofs' := by
            omega
          have htotal' :
              ofs' < ofs + _root_.Int.ofNat mvs0.length +
                _root_.Int.ofNat mvs1.length := by
            omega
          have hfirst : ¬(ofs ≤ ofs' ∧
              ofs' < ofs + _root_.Int.ofNat mvs0.length) := by
            omega
          rw [if_pos ⟨hlo, htotal⟩, if_neg hfirst,
            if_pos ⟨hmidle, htotal'⟩,
            option_op_none_left]
          rw [List.getElem?_append_right]
          · have Hind :
                (ofs' - ofs).toNat - mvs0.length =
                  (ofs' - (ofs + _root_.Int.ofNat mvs0.length)).toNat := by
              have Harith :
                  ofs' - (ofs + _root_.Int.ofNat mvs0.length) =
                    (ofs' - ofs) - _root_.Int.ofNat mvs0.length := by
                omega
              rw [Harith]
              exact (Int.toNat_sub' (ofs' - ofs) mvs0.length).symm
            rw [Hind]
          · apply Int.ofNat_le.mp
            have hnonneg : 0 ≤ ofs' - ofs := by omega
            have htoNat :
                _root_.Int.ofNat (ofs' - ofs).toNat = ofs' - ofs :=
              Int.toNat_of_nonneg hnonneg
            omega
        · have htotal' : ¬(ofs' < ofs + _root_.Int.ofNat mvs0.length +
              _root_.Int.ofNat mvs1.length) := by
            omega
          have hfirst : ¬(ofs ≤ ofs' ∧
              ofs' < ofs + _root_.Int.ofNat mvs0.length) := by
            omega
          have hsecond : ¬(ofs + _root_.Int.ofNat mvs0.length ≤ ofs' ∧
              ofs' < ofs + _root_.Int.ofNat mvs0.length +
                _root_.Int.ofNat mvs1.length) := by
            omega
          rw [if_neg (fun h => htotal h.2), if_neg hfirst,
            if_neg hsecond]
          rfl
    · have hfirst : ¬(ofs ≤ ofs' ∧
          ofs' < ofs + _root_.Int.ofNat mvs0.length) := by
        omega
      have htotal : ¬(ofs ≤ ofs' ∧
          ofs' < ofs + _root_.Int.ofNat (mvs0.length + mvs1.length)) := by
        omega
      have hsecond : ¬(ofs + _root_.Int.ofNat mvs0.length ≤ ofs' ∧
          ofs' < ofs + _root_.Int.ofNat mvs0.length +
            _root_.Int.ofNat mvs1.length) := by
        omega
      rw [if_neg htotal, if_neg hfirst, if_neg hsecond]
      rfl
  · rw [if_neg (by aesop), if_neg (by aesop), if_neg (by aesop)]
    rfl

@[rocq_alias points_to_split]
theorem points_to_split (vaddr : val) (mvs0 mvs1 : List memval)
    (m : metadata) (q : Iris.Std.Qp) :
    (points_to vaddr m (mvs0 ++ mvs1) q : iProp «Σ») ⊢
      iprop(points_to vaddr m mvs0 q ∗
        points_to
          (Val.addl vaddr
            (Vptrofs (Ptrofs.repr (_root_.Int.ofNat mvs0.length))))
          m mvs1 q) := by
  unfold points_to
  simp only [Seal.sealing_eq]
  iintro A
  cases Hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      icases A with ⟨%ofs, POINTS_TO, #HAS_OFFSET, %Hbound⟩
      ieval (rewrite [_points_to_content, show
        ULift.up (_points_to b (Ptrofs.unsigned ofs) mvs0 q •
            _points_to b
              (Ptrofs.unsigned ofs + _root_.Int.ofNat mvs0.length)
              mvs1 q) =
          (ULift.up (_points_to b (Ptrofs.unsigned ofs) mvs0 q) :
            ClightMemRA) •
          ULift.up (_points_to b
            (Ptrofs.unsigned ofs + _root_.Int.ofNat mvs0.length)
            mvs1 q) by rfl,
        own_op]) in POINTS_TO
      icases POINTS_TO with ⟨POINTS_TO0, POINTS_TO1⟩
      ihave %Hmax := _has_offset_nooverflow vaddr ofs m $$ HAS_OFFSET
      have Hrange := Ptrofs.unsigned_range ofs
      have hlen :
          _root_.Int.ofNat (mvs0.length + mvs1.length) =
            _root_.Int.ofNat mvs0.length +
              _root_.Int.ofNat mvs1.length :=
        Int.natCast_add _ _
      have hcast0 : (mvs0.length : _root_.Int) =
          _root_.Int.ofNat mvs0.length := rfl
      have hcast1 : (mvs1.length : _root_.Int) =
          _root_.Int.ofNat mvs1.length := rfl
      have Hbound0 :
          Ptrofs.unsigned ofs + _root_.Int.ofNat mvs0.length ≤ m.sz := by
        omega
      have Hsum :
          Ptrofs.unsigned ofs + _root_.Int.ofNat mvs0.length ≤
            Ptrofs.max_unsigned := by
        omega
      have Hadd :
          Ptrofs.unsigned
              (Ptrofs.add ofs
                (Ptrofs.repr (_root_.Int.ofNat mvs0.length))) =
            Ptrofs.unsigned ofs + _root_.Int.ofNat mvs0.length := by
        have HreprLen :
            Ptrofs.unsigned
                (Ptrofs.repr (_root_.Int.ofNat mvs0.length)) =
              _root_.Int.ofNat mvs0.length := by
          apply Ptrofs.unsigned_repr
          constructor
          · exact Int.natCast_nonneg _
          · omega
        rw [Ptrofs.add_unsigned, HreprLen]
        apply Ptrofs.unsigned_repr
        exact ⟨by omega, Hsum⟩
      isplitl [POINTS_TO0]
      · iexists ofs
        isplitl [POINTS_TO0]
        · iexact POINTS_TO0
        · isplitl
          · iexact HAS_OFFSET
          · ipure_intro
            exact Hbound0
      · iexists (Ptrofs.add ofs
          (Ptrofs.repr (_root_.Int.ofNat mvs0.length)))
        isplitl [POINTS_TO1]
        · ieval (rewrite [Hadd])
          iexact POINTS_TO1
        · isplitl
          · iapply (_has_offset_slide vaddr m ofs
              (Ptrofs.repr (_root_.Int.ofNat mvs0.length)))
            iexact HAS_OFFSET
          · ipure_intro
            rw [Hadd]
            omega

@[rocq_alias points_to_collect]
theorem points_to_collect (vaddr : val) (mvs0 mvs1 : List memval)
    (m : metadata) (q : Iris.Std.Qp) :
    ⊢@{iProp «Σ»} iprop(
      points_to vaddr m mvs0 q -∗
      points_to
        (Val.addl vaddr
          (Vptrofs (Ptrofs.repr (_root_.Int.ofNat mvs0.length))))
        m mvs1 q -∗
      points_to vaddr m (mvs0 ++ mvs1) q) := by
  unfold points_to
  simp only [Seal.sealing_eq]
  iintro P0 P1
  cases Hblk : m.blk with
  | none =>
      ieval (simp) in P0
      icases P0 with %H
      contradiction
  | some b =>
      ieval (simp) in P0 P1
      icases P0 with ⟨%ofs0, POINTS_TO0, #HAS_OFFSET0, %Hbound0⟩
      icases P1 with ⟨%ofs1, POINTS_TO1, #HAS_OFFSET1, %Hbound1⟩
      let k := Ptrofs.repr (_root_.Int.ofNat mvs0.length)
      ihave #HAS_OFFSET2 :=
        _has_offset_slide vaddr m ofs0 k $$ HAS_OFFSET0
      ihave %Hofs : iprop(⌜ofs1 = Ptrofs.add ofs0 k⌝) $$
          [HAS_OFFSET1 HAS_OFFSET2]
      · iapply (_has_offset_unique
          (Val.addl vaddr (Vptrofs k)) m ofs1 (Ptrofs.add ofs0 k))
        isplitl
        · iexact HAS_OFFSET1
        · iexact HAS_OFFSET2
      subst ofs1
      ihave %Hmax := _has_offset_nooverflow vaddr ofs0 m $$ HAS_OFFSET0
      have Hrange := Ptrofs.unsigned_range ofs0
      have hlen :
          _root_.Int.ofNat (mvs0.length + mvs1.length) =
            _root_.Int.ofNat mvs0.length +
              _root_.Int.ofNat mvs1.length :=
        Int.natCast_add _ _
      have hcast0 : (mvs0.length : _root_.Int) =
          _root_.Int.ofNat mvs0.length := rfl
      have hcast1 : (mvs1.length : _root_.Int) =
          _root_.Int.ofNat mvs1.length := rfl
      have Hsum :
          Ptrofs.unsigned ofs0 + _root_.Int.ofNat mvs0.length ≤
            Ptrofs.max_unsigned := by
        omega
      have HreprLen :
          Ptrofs.unsigned
              (Ptrofs.repr (_root_.Int.ofNat mvs0.length)) =
            _root_.Int.ofNat mvs0.length := by
        apply Ptrofs.unsigned_repr
        constructor
        · exact Int.natCast_nonneg _
        · omega
      have Hadd :
          Ptrofs.unsigned (Ptrofs.add ofs0 k) =
            Ptrofs.unsigned ofs0 + _root_.Int.ofNat mvs0.length := by
        dsimp only [k]
        rw [Ptrofs.add_unsigned, HreprLen]
        apply Ptrofs.unsigned_repr
        exact ⟨by omega, Hsum⟩
      iexists ofs0
      isplitl [POINTS_TO0 POINTS_TO1]
      · ieval (rewrite [_points_to_content, show
          ULift.up (_points_to b (Ptrofs.unsigned ofs0) mvs0 q •
              _points_to b
                (Ptrofs.unsigned ofs0 + _root_.Int.ofNat mvs0.length)
                mvs1 q) =
            (ULift.up (_points_to b (Ptrofs.unsigned ofs0) mvs0 q) :
              ClightMemRA) •
            ULift.up (_points_to b
              (Ptrofs.unsigned ofs0 + _root_.Int.ofNat mvs0.length)
              mvs1 q) by rfl,
          own_op])
        isplitl [POINTS_TO0]
        · iexact POINTS_TO0
        · ieval (rewrite [Hadd]) in POINTS_TO1
          iexact POINTS_TO1
      · isplitl
        · iexact HAS_OFFSET0
        · ipure_intro
          rw [Hadd] at Hbound1
          rw [List.length_append]
          omega

@[rocq_alias points_to_cs]
theorem points_to_cs (vaddr : val) (mvs0 mvs1 : List memval)
    (m : metadata) (q : Iris.Std.Qp) :
    (points_to vaddr m (mvs0 ++ mvs1) q : iProp «Σ») ⊣⊢
      iprop(points_to vaddr m mvs0 q ∗
        points_to
          (Val.addl vaddr
            (Vptrofs (Ptrofs.repr (_root_.Int.ofNat mvs0.length))))
          m mvs1 q) := by
  isplit
  · iapply (points_to_split vaddr mvs0 mvs1 m q)
  · iintro ⟨A, B⟩
    ihave H := points_to_collect vaddr mvs0 mvs1 m q $$ A
    ihave H := H $$ B
    iexact H

@[rocq_alias points_to_unique_meta]
theorem points_to_unique_meta (vaddr : val) (m0 m1 : metadata)
    (q0 q1 : Iris.Std.Qp) (mvs0 mvs1 : List memval) :
    (iprop(points_to vaddr m0 mvs0 q0 ∗
      points_to vaddr m1 mvs1 q1 ∗
      ⌜0 < mvs0.length ∧ 0 < mvs1.length⌝) : iProp «Σ») ⊢
      iprop(⌜m0 = m1⌝) := by
  iintro ⟨A, B, %X⟩
  iunfold points_to in A B
  ieval (rewrite [Seal.sealing_eq]) in A B
  cases Hblk0 : m0.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
    cases Hblk1 : m1.blk with
    | none =>
        ieval (simp) in B
        icases B with %H
        contradiction
    | some b0 =>
      ieval (simp) in A B
      icases A with ⟨%ofs, Ap, As, %Hbound0⟩
      icases B with ⟨%ofs0, Bp, Bs, %Hbound1⟩
      iunfold _has_offset in As Bs
      ieval (rewrite [Seal.sealing_eq]) in As Bs
      icases As with ⟨As, A⟩
      icases Bs with ⟨Bs, B⟩
      cases vaddr with
      | Vundef =>
          ieval (simp) in A
          icases A with %H
          contradiction
      | Vint i =>
          ieval (simp [Archi.ptr64]) in A
          icases A with %H
          contradiction
      | Vlong i =>
          ieval (simp [Archi.ptr64]) in A B
          icases A with ⟨%a, Ab, %HA⟩
          icases B with ⟨%a0, Bb, %HB⟩
          by_cases Heq : b = b0
          · subst b0
            have Hblk : m0.blk = m1.blk := Hblk0.trans Hblk1.symm
            ihave %Hsz : iprop(⌜m0.sz = m1.sz⌝) $$ [As Bs]
            · iapply (has_size_unique_sep m0.blk m1.blk m0.sz m1.sz Hblk)
              isplitl [As]
              · iexact As
              · iexact Bs
            ipure_intro
            exact metadata_eq_of_fields m0 m1 Hblk Hsz
          · ihave %Hvalid : iprop(⌜✓ (ULift.up
                (_points_to b (Ptrofs.unsigned ofs) mvs0 q0 •
                  (_has_size m0.blk m0.sz •
                    (_has_base m0.blk a •
                      (_points_to b0 (Ptrofs.unsigned ofs0) mvs1 q1 •
                        (_has_size m1.blk m1.sz • _has_base m1.blk a0))))) :
                ClightMemRA)⌝) $$ [Ap As Ab Bp Bs Bb]
            · iapply (own_valid_6_mem
                (_points_to b (Ptrofs.unsigned ofs) mvs0 q0)
                (_has_size m0.blk m0.sz) (_has_base m0.blk a)
                (_points_to b0 (Ptrofs.unsigned ofs0) mvs1 q1)
                (_has_size m1.blk m1.sz) (_has_base m1.blk a0))
              iframe
            ipure_intro
            change memValid
              (_points_to b (Ptrofs.unsigned ofs) mvs0 q0 •
                (_has_size m0.blk m0.sz •
                  (_has_base m0.blk a •
                    (_points_to b0 (Ptrofs.unsigned ofs0) mvs1 q1 •
                      (_has_size m1.blk m1.sz • _has_base m1.blk a0))))) at Hvalid
            let R : memUR :=
              _points_to b (Ptrofs.unsigned ofs) mvs0 q0 •
                (_has_size (some b) m0.sz •
                  (_has_base (some b) a •
                    (_points_to b0 (Ptrofs.unsigned ofs0) mvs1 q1 •
                      (_has_size (some b0) m1.sz • _has_base (some b0) a0))))
            have HR : memValid R := by
              simpa [R, Hblk0, Hblk1] using Hvalid
            let mv0 : memval := mvs0[0]'(X.1)
            let mv1 : memval := mvs1[0]'(X.2)
            have Hget0 : mvs0[0]? = some mv0 := by
              apply List.getElem?_eq_some_iff.mpr
              exact ⟨X.1, rfl⟩
            have Hget1 : mvs1[0]? = some mv1 := by
              apply List.getElem?_eq_some_iff.mpr
              exact ⟨X.2, rfl⟩
            have Hlen0 : 0 < _root_.Int.ofNat mvs0.length :=
              Int.natCast_pos.mpr X.1
            have Hlen1 : 0 < _root_.Int.ofNat mvs1.length :=
              Int.natCast_pos.mpr X.2
            have hcast0 : (mvs0.length : _root_.Int) =
                _root_.Int.ofNat mvs0.length := rfl
            have hcast1 : (mvs1.length : _root_.Int) =
                _root_.Int.ofNat mvs1.length := rfl
            have Hz0 : 0 ≤ Ptrofs.unsigned ofs ∧
                Ptrofs.unsigned ofs < m0.sz := by
              have Hrange := Ptrofs.unsigned_range ofs
              constructor
              · exact Hrange.1
              · omega
            have Hz1 : 0 ≤ Ptrofs.unsigned ofs0 ∧
                Ptrofs.unsigned ofs0 < m1.sz := by
              have Hrange := Ptrofs.unsigned_range ofs0
              constructor
              · exact Hrange.1
              · omega
            have HF := point_resource_facts b b0
              (Ptrofs.unsigned ofs) (Ptrofs.unsigned ofs0)
              mvs0 mvs1 mv0 mv1 q0 q1 m0.sz m1.sz a a0 Heq
              Hlen0 Hlen1 Hget0 Hget1
            dsimp only at HF
            have Hsep := HR.2.2 b b0 mv0 mv1
              (Ptrofs.unsigned ofs) (Ptrofs.unsigned ofs0)
              m0.sz m1.sz a a0 Hz0 Hz1 Heq HF.1 HF.2.1 HF.2.2.1
              HF.2.2.2.1 HF.2.2.2.2.1 HF.2.2.2.2.2
            have Hrel0 :
                Ptrofs.unsigned
                    (Ptrofs.sub (Ptrofs.of_int64 i) a) < m0.sz := by
              rw [← HA.1]
              exact Hz0.2
            have Hrel1 :
                Ptrofs.unsigned
                    (Ptrofs.sub (Ptrofs.of_int64 i) a0) < m1.sz := by
              rw [← HB.1]
              exact Hz1.2
            have Hcond0 := paddr_no_overflow_cond_lt i a m0.sz
              Hrel0 HA.2.2
            have Hcond1 := paddr_no_overflow_cond_lt i a0 m1.sz
              Hrel1 HB.2.2
            exfalso
            rcases Hsep with Hsep | Hsep <;> omega
      | Vfloat f =>
          ieval (simp) in A
          icases A with %H
          contradiction
      | Vsingle f =>
          ieval (simp) in A
          icases A with %H
          contradiction
      | Vptr b' ofs' =>
          ieval (simp) in A B
          icases A with %HA
          icases B with %HB
          have Hblk : m0.blk = m1.blk := HA.1.symm.trans HB.1
          ihave %Hsz : iprop(⌜m0.sz = m1.sz⌝) $$ [As Bs]
          · iapply (has_size_unique_sep m0.blk m1.blk m0.sz m1.sz Hblk)
            isplitl [As]
            · iexact As
            · iexact Bs
          ipure_intro
          exact metadata_eq_of_fields m0 m1 Hblk Hsz

@[rocq_alias equiv_refl_point]
theorem equiv_refl_point (m : metadata) (p : val) (q : Iris.Std.Qp)
    (mvs : List memval) :
    (points_to p m mvs q : iProp «Σ») ⊢
      iprop(points_to p m mvs q ∗ equiv_prov p p m) := by
  unfold points_to equiv_prov
  simp only [Seal.sealing_eq]
  iintro A
  cases Hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      icases A with ⟨%ofs, B, #A, %Hbound⟩
      isplitl [B]
      · iexists ofs
        isplitl [B]
        · iexact B
        · isplitl
          · iexact A
          · ipure_intro
            exact Hbound
      · iexists ofs
        isplitl
        · iexact A
        · iexact A

@[rocq_alias _equiv_refl_offset]
theorem _equiv_refl_offset (m : metadata) (p : val) (tg : tag)
    (q : Iris.Std.Qp) (ofs : ptrofs) :
    (has_offset p m ofs tg q : iProp «Σ») ⊢
      iprop(has_offset p m ofs tg q ∗ equiv_prov p p m) := by
  unfold has_offset equiv_prov
  simp only [Seal.sealing_eq]
  iintro A
  cases Hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      icases A with ⟨ALLOC, #A⟩
      isplitl [ALLOC]
      · isplitl [ALLOC]
        · iexact ALLOC
        · iexact A
      · iexists ofs
        isplitl
        · iexact A
        · iexact A

@[rocq_alias equiv_refl_live]
theorem equiv_refl_live (m : metadata) (p : val) (tg : tag) (q : Iris.Std.Qp) :
    (is_alive m tg q p : iProp «Σ») ⊢
      iprop(is_alive m tg q p ∗ equiv_prov p p m) := by
  unfold is_alive
  simp only [Seal.sealing_eq]
  exact _equiv_refl_offset m p tg q Ptrofs.zero

@[rocq_alias _equiv_trivial_offset]
theorem _equiv_trivial_offset (m : metadata) (p : val) (tg : tag)
    (q : Iris.Std.Qp) (ofs : ptrofs) (b : block) (BLK : m.blk = some b) :
    (has_offset p m ofs tg q : iProp «Σ») ⊢
      iprop(has_offset (Vptr b ofs) m ofs tg q ∗
        equiv_prov p (Vptr b ofs) m) := by
  iintro A
  iunfold has_offset in A
  cases Hblk : m.blk with
  | none =>
      simp [BLK] at Hblk
  | some b' =>
      ieval (simp) in A
      icases A with ⟨ALLOC, #OFF⟩
      ihave %Hmax := _has_offset_nooverflow p ofs m $$ OFF
      have Hb : b' = b := by
        simpa [Hblk] using BLK
      subst b'
      ihave OFF' := _has_offset_dup p m ofs $$ OFF
      icases OFF' with ⟨OFF0, OFF1⟩
      iunfold _has_offset in OFF0
      ieval (rewrite [Seal.sealing_eq]) in OFF0
      icases OFF0 with ⟨SIZE, _BODY⟩
      ihave #PTR_OFF : iprop(_has_offset (Vptr b ofs) m ofs) $$
          [SIZE]
      · iunfold _has_offset
        ieval (rewrite [Seal.sealing_eq])
        isplitl
        · iexact SIZE
        · ipure_intro
          exact ⟨BLK.symm, rfl, Hmax⟩
      isplitl [ALLOC]
      · iunfold has_offset
        ieval (simp [BLK])
        isplitl [ALLOC]
        · iexact ALLOC
        · iexact PTR_OFF
      · iunfold equiv_prov
        ieval (rewrite [Seal.sealing_eq])
        iexists ofs
        isplitl
        · iexact OFF1
        · iexact PTR_OFF

@[rocq_alias live_trivial_offset]
theorem live_trivial_offset (m : metadata) (p : val) (tg : tag)
    (q : Iris.Std.Qp) (b : block) (BLK : m.blk = some b) :
    (is_alive m tg q p : iProp «Σ») ⊢
      iprop(is_alive m tg q (Vptr b Ptrofs.zero) ∗
        equiv_prov p (Vptr b Ptrofs.zero) m) := by
  unfold is_alive
  simp only [Seal.sealing_eq]
  exact _equiv_trivial_offset m p tg q Ptrofs.zero b BLK

@[rocq_alias equiv_refl_equiv]
theorem equiv_refl_equiv (m : metadata) (p q : val) :
    (equiv_prov p q m : iProp «Σ») ⊢ equiv_prov p p m := by
  unfold equiv_prov
  simp only [Seal.sealing_eq]
  iintro A
  icases A with ⟨%ofs, #A, _B⟩
  iexists ofs
  isplitl
  · iexact A
  · iexact A

@[rocq_alias equiv_sym]
theorem equiv_sym (p q : val) (m : metadata) :
    (equiv_prov p q m : iProp «Σ») ⊢ equiv_prov q p m := by
  unfold equiv_prov
  simp only [Seal.sealing_eq]
  iintro A
  icases A with ⟨%ofs, #A, #B⟩
  iexists ofs
  isplitl
  · iexact B
  · iexact A

@[rocq_alias equiv_trans]
theorem equiv_trans (p q r : val) (m : metadata) :
    (iprop(equiv_prov p q m ∗ equiv_prov q r m) : iProp «Σ») ⊢
      equiv_prov p r m := by
  unfold equiv_prov
  simp only [Seal.sealing_eq]
  iintro ⟨A, B⟩
  icases A with ⟨%ofs1, A, A'⟩
  icases B with ⟨%ofs2, B, B'⟩
  ihave %Hofs : iprop(⌜ofs1 = ofs2⌝) $$ [A' B]
  · iapply (_has_offset_unique q m ofs1 ofs2)
    isplitl [A']
    · iexact A'
    · iexact B
  subst ofs2
  iexists ofs1
  isplitl [A]
  · iexact A
  · iexact B'

@[rocq_alias equiv_persistent]
instance equiv_persistent (p q : val) (m : metadata) :
    Persistent (equiv_prov p q m : iProp «Σ») := by
  unfold equiv_prov
  rw [Seal.sealing_eq]
  infer_instance

@[rocq_alias equiv_dup]
theorem equiv_dup (p q : val) (m : metadata) :
    (equiv_prov p q m : iProp «Σ») ⊢
      iprop(equiv_prov p q m ∗ equiv_prov p q m) := by
  iintro #A
  isplitl
  · iexact A
  · iexact A

@[rocq_alias equiv_slide]
theorem equiv_slide (p q : val) (m : metadata) (k : ptrofs) :
    (equiv_prov p q m : iProp «Σ») ⊢
      equiv_prov (Val.addl p (Vptrofs k))
        (Val.addl q (Vptrofs k)) m := by
  unfold equiv_prov
  simp only [Seal.sealing_eq]
  iintro A
  icases A with ⟨%ofs, A, A'⟩
  iexists (Ptrofs.add ofs k)
  isplitl [A]
  · iapply (_has_offset_slide p m ofs k)
    iexact A
  · iapply (_has_offset_slide q m ofs k)
    iexact A'

@[rocq_alias equiv_slide_rev]
theorem equiv_slide_rev (p q : val) (m : metadata) (k : ptrofs) :
    (equiv_prov (Val.addl p (Vptrofs k))
      (Val.addl q (Vptrofs k)) m : iProp «Σ») ⊢ equiv_prov p q m := by
  unfold equiv_prov
  simp only [Seal.sealing_eq]
  iintro A
  icases A with ⟨%ofs, A, A'⟩
  let ofs' := Ptrofs.add ofs (Ptrofs.neg k)
  have Hofs : ofs = Ptrofs.add ofs' k := by
    dsimp only [ofs']
    rw [Ptrofs.add_assoc, Ptrofs.add_commut (Ptrofs.neg k) k,
      Ptrofs.add_neg_zero, Ptrofs.add_zero]
  ieval (rewrite [Hofs]) in A A'
  iexists ofs'
  isplitl [A]
  · iapply (_has_offset_slide_rev p m ofs' k)
    iexact A
  · iapply (_has_offset_slide_rev q m ofs' k)
    iexact A'

@[rocq_alias _ii_offset_eq]
theorem _ii_offset_eq (i j : ptrofs) (ofs : ptrofs) (m : metadata) :
    (iprop(_has_offset (Vptrofs i) m ofs ∗
      _has_offset (Vptrofs j) m ofs) : iProp «Σ») ⊢
      iprop(⌜i = j⌝) := by
  iintro ⟨A, B⟩
  iunfold _has_offset in A B
  ieval (rewrite [Seal.sealing_eq]) in A B
  icases A with ⟨_As, A⟩
  icases B with ⟨_Bs, B⟩
  ieval (simp [Vptrofs, Archi.ptr64]) in A B
  icases A with ⟨%ofsa, Ab, %HA⟩
  icases B with ⟨%ofsb, Bb, %HB⟩
  ihave %Hbase : iprop(⌜ofsa = ofsb⌝) $$ [Ab Bb]
  · iapply (_has_base_unique m.blk ofsa ofsb)
    ieval (rewrite [show
      ULift.up (_has_base m.blk ofsa • _has_base m.blk ofsb) =
        (ULift.up (_has_base m.blk ofsa) : ClightMemRA) •
          ULift.up (_has_base m.blk ofsb) by rfl,
      own_op])
    isplitl [Ab]
    · iexact Ab
    · iexact Bb
  subst ofsb
  ipure_intro
  have Hptr64 : Archi.ptr64 = true := by simp [Archi.ptr64]
  have HconvI := Ptrofs.of_int64_to_int64 i Hptr64
  have HconvJ := Ptrofs.of_int64_to_int64 j Hptr64
  have Hsub : Ptrofs.sub i ofsa = Ptrofs.sub j ofsa := by
    rw [← HconvI, ← HconvJ]
    exact HA.1.symm.trans HB.1
  have Heq : Ptrofs.eq (Ptrofs.sub i ofsa) (Ptrofs.sub j ofsa) = true := by
    rw [Hsub]
    exact Ptrofs.eq_true _
  rw [Ptrofs.sub_add_opp, Ptrofs.sub_add_opp,
    Ptrofs.translate_eq] at Heq
  exact Ptrofs.same_if_eq i j Heq

@[rocq_alias has_base_size_equiv_null]
theorem has_base_size_equiv_null :
    ⊢@{iProp «Σ»} iprop(
      own (clightmemGS.clightmem_name «Σ»)
          (ULift.up (_has_size none 0)) -∗
      own (clightmemGS.clightmem_name «Σ»)
          (ULift.up (_has_base none Ptrofs.zero)) -∗
      equiv_prov Vnullptr Vnullptr m_null) := by
  iintro #A #B
  ihave #OFF : iprop(_has_offset Vnullptr m_null Ptrofs.zero) $$ [A B]
  · iunfold _has_offset
    ieval (rewrite [Seal.sealing_eq])
    ieval (simp only [m_null, Seal.sealing_eq])
    isplitl
    · iexact A
    · ieval (simp [Vnullptr, Archi.ptr64])
      iexists Ptrofs.zero
      isplitl
      · iexact B
      · ipure_intro
        constructor
        · apply word_ext
          simp [Ptrofs.sub, Ptrofs.of_int64, Ptrofs.zero,
            Int64.zero, Ptrofs.repr, Int64.repr, Int64.unsigned,
            Int64.intval, wordSub, wordRepr]
        · have HM := wordModulus_pos Ptrofs.wordsize
          simp only [Ptrofs.unsigned, Ptrofs.intval, Ptrofs.zero,
            Ptrofs.repr, wordRepr, Ptrofs.max_unsigned,
            wordMaxUnsigned]
          rw [Int.zero_emod]
          omega
  iunfold equiv_prov
  ieval (rewrite [Seal.sealing_eq])
  iexists Ptrofs.zero
  isplitl
  · iexact OFF
  · iexact OFF

@[rocq_alias equiv_ii_eq]
theorem equiv_ii_eq (i j : ptrofs) (m : metadata) :
    (equiv_prov (Vptrofs i) (Vptrofs j) m : iProp «Σ») ⊢
      iprop(⌜i = j⌝) := by
  iintro A
  iunfold equiv_prov in A
  ieval (rewrite [Seal.sealing_eq]) in A
  icases A with ⟨%ofs, A⟩
  iapply (_ii_offset_eq i j ofs m)
  iexact A

@[rocq_alias capture_unique]
theorem capture_unique (p : val) (m : metadata) (i j : ptrofs) :
    (iprop(equiv_prov p (Vptrofs i) m ∗
      equiv_prov p (Vptrofs j) m) : iProp «Σ») ⊢
      iprop(⌜i = j⌝) := by
  iintro ⟨A, B⟩
  ihave A := equiv_sym p (Vptrofs i) m $$ A
  ihave C : iprop(equiv_prov (Vptrofs i) (Vptrofs j) m) $$ [A B]
  · iapply (equiv_trans (Vptrofs i) p (Vptrofs j) m)
    isplitl [A]
    · iexact A
    · iexact B
  iapply (equiv_ii_eq i j m)
  iexact C

@[rocq_alias equiv_point_comm]
theorem equiv_point_comm (p q : val) (f : Iris.Std.Qp) (m : metadata)
    (mvs : List memval) :
    ⊢@{iProp «Σ»} iprop(
      equiv_prov p q m -∗ points_to p m mvs f -∗ points_to q m mvs f) := by
  iintro A B
  iunfold equiv_prov in A
  ieval (rewrite [Seal.sealing_eq]) in A
  icases A with ⟨%ofs, A, A'⟩
  iunfold points_to in B
  ieval (rewrite [Seal.sealing_eq]) in B
  iunfold points_to
  ieval (rewrite [Seal.sealing_eq])
  cases hblk : m.blk with
  | none =>
      ieval (simp) in B
      iexact B
  | some b =>
      ieval (simp only) in B
      ieval (simp only)
      icases B with ⟨%ofs0, P, B, %Hrange⟩
      ihave %Hofs : iprop(⌜ofs = ofs0⌝) $$ [A B]
      · iapply (_has_offset_unique p m ofs ofs0)
        isplitl [A]
        · iexact A
        · iexact B
      subst ofs0
      iexists ofs
      isplitl [P]
      · iexact P
      · isplitl [A']
        · iexact A'
        · ipure_intro
          exact Hrange

@[rocq_alias _equiv_offset_comm]
theorem _equiv_offset_comm (p q : val) (tg : tag) (f : Iris.Std.Qp)
    (m : metadata) (ofs : ptrofs) :
    ⊢@{iProp «Σ»} iprop(
      equiv_prov p q m -∗ has_offset p m ofs tg f -∗
        has_offset q m ofs tg f) := by
  iintro A B
  iunfold equiv_prov in A
  ieval (rewrite [Seal.sealing_eq]) in A
  icases A with ⟨%ofs0, A, A'⟩
  iunfold has_offset in B
  iunfold has_offset
  cases hblk : m.blk with
  | none =>
      ieval (simp) in B
      iexact B
  | some b =>
      ieval (simp only) in B
      ieval (simp only)
      icases B with ⟨ALLOC, B⟩
      ihave %Hofs : iprop(⌜ofs0 = ofs⌝) $$ [A B]
      · iapply (_has_offset_unique p m ofs0 ofs)
        isplitl [A]
        · iexact A
        · iexact B
      subst ofs
      isplitl [ALLOC]
      · iexact ALLOC
      · iexact A'

@[rocq_alias equiv_live_comm]
theorem equiv_live_comm (p q : val) (tg : tag) (f : Iris.Std.Qp) (m : metadata) :
    ⊢@{iProp «Σ»} iprop(
      equiv_prov p q m -∗ is_alive m tg f p -∗ is_alive m tg f q) := by
  iintro A B
  iunfold is_alive in B
  ieval (rewrite [Seal.sealing_eq]) in B
  iunfold is_alive
  ieval (rewrite [Seal.sealing_eq])
  ihave C := _equiv_offset_comm p q tg f m Ptrofs.zero $$ A
  ihave C := C $$ B
  iexact C

@[rocq_alias equiv_live_comm_ofs]
theorem equiv_live_comm_ofs (p q : val) (tg : tag) (f : Iris.Std.Qp)
    (m : metadata) (k : ptrofs) :
    (iprop(equiv_prov p q m ∗
      is_alive m tg f (Val.subl p (Vptrofs k))) : iProp «Σ») ⊢
      is_alive m tg f (Val.subl q (Vptrofs k)) := by
  iintro ⟨A, B⟩
  ihave B := live_offset_exchage p m tg f k $$ B
  ihave C := _equiv_offset_comm p q tg f m k $$ A
  ihave C := C $$ B
  iapply (live_offset_exchage_rev q m tg f k)
  iexact C

@[rocq_alias null_equiv]
theorem null_equiv (p : val) :
    (equiv_prov Vnullptr p m_null : iProp «Σ») ⊢
      iprop(⌜p = Vnullptr⌝) := by
  iintro A
  iunfold equiv_prov in A
  ieval (rewrite [Seal.sealing_eq]) in A
  icases A with ⟨%ofs, A0, A1⟩
  cases p with
  | Vundef =>
      iunfold _has_offset in A1
      ieval (rewrite [Seal.sealing_eq]) in A1
      ieval (simp [m_null, Seal.sealing_eq]) in A1
      icases A1 with ⟨_S, %H⟩
      contradiction
  | Vint i =>
      iunfold _has_offset in A1
      ieval (rewrite [Seal.sealing_eq]) in A1
      ieval (simp [Archi.ptr64]) in A1
      icases A1 with ⟨_S, %H⟩
      contradiction
  | Vlong i =>
      have Hptr64 : Archi.ptr64 = true := by simp [Archi.ptr64]
      have Hnull : Vnullptr = Vptrofs Ptrofs.zero := by
        simp [Vnullptr, Vptrofs, Archi.ptr64, Ptrofs.to_int64,
          Ptrofs.zero, Int64.zero, Ptrofs.repr, Int64.repr,
          Ptrofs.unsigned, Ptrofs.intval, wordRepr]
      have Hi : Vlong i = Vptrofs (Ptrofs.of_int64 i) := by
        simp only [Vptrofs, Archi.ptr64, if_true]
        rw [Ptrofs.to_int64_of_int64 i Hptr64]
      ieval (rewrite [Hnull]) in A0
      ieval (rewrite [Hi]) in A1
      ihave %H : iprop(⌜Ptrofs.zero = Ptrofs.of_int64 i⌝) $$ [A0 A1]
      · iapply (_ii_offset_eq Ptrofs.zero (Ptrofs.of_int64 i) ofs m_null)
        isplitl [A0]
        · iexact A0
        · iexact A1
      ipure_intro
      calc
        Vlong i = Vptrofs (Ptrofs.of_int64 i) := Hi
        _ = Vptrofs Ptrofs.zero := congrArg Vptrofs H.symm
        _ = Vnullptr := Hnull.symm
  | Vfloat f =>
      iunfold _has_offset in A1
      ieval (rewrite [Seal.sealing_eq]) in A1
      ieval (simp) in A1
      icases A1 with ⟨_S, %H⟩
      contradiction
  | Vsingle f =>
      iunfold _has_offset in A1
      ieval (rewrite [Seal.sealing_eq]) in A1
      ieval (simp) in A1
      icases A1 with ⟨_S, %H⟩
      contradiction
  | Vptr b ofs' =>
      iunfold _has_offset in A1
      ieval (rewrite [Seal.sealing_eq]) in A1
      ieval (simp [m_null, Seal.sealing_eq]) in A1
      icases A1 with ⟨_S, %H⟩
      contradiction

@[rocq_alias equiv_notundef]
theorem equiv_notundef (p q : val) (m : metadata) :
    (equiv_prov p q m : iProp «Σ») ⊢ iprop(⌜p ≠ Vundef⌝) := by
  iintro A
  iunfold equiv_prov in A
  ieval (rewrite [Seal.sealing_eq]) in A
  icases A with ⟨%ofs, A, _B⟩
  cases p with
  | Vundef =>
      iunfold _has_offset in A
      ieval (rewrite [Seal.sealing_eq]) in A
      ieval (simp) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vint i => ipure_intro; simp
  | Vlong i => ipure_intro; simp
  | Vfloat f => ipure_intro; simp
  | Vsingle f => ipure_intro; simp
  | Vptr b ofs' => ipure_intro; simp

@[rocq_alias point_notnull]
theorem point_notnull (vaddr : val) (m : metadata) (q : Iris.Std.Qp)
    (mvs : List memval) :
    (points_to vaddr m mvs q : iProp «Σ») ⊢
      iprop(⌜vaddr ≠ Vnullptr⌝) := by
  iintro A
  iunfold points_to in A
  ieval (rewrite [Seal.sealing_eq]) in A
  cases hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      icases A with ⟨%ofs, _POINTS, A, %Hpoint⟩
      iunfold _has_offset in A
      ieval (rewrite [Seal.sealing_eq]) in A
      cases vaddr with
      | Vundef =>
          ieval (simp) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vint i =>
          ieval (simp [Archi.ptr64]) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vlong i =>
          ieval (simp [Archi.ptr64]) in A
          icases A with ⟨_S, %a, _BASE, %HA⟩
          ipure_intro
          intro Heq
          have Hi : i = Int64.zero := by
            simpa [Vnullptr, Archi.ptr64] using Heq
          subst i
          have Ha0 : Ptrofs.unsigned a ≠ 0 := by
            intro Hz
            have Hnone := HA.2.1 Hz
            rw [hblk] at Hnone
            contradiction
          have Hofs : Ptrofs.unsigned ofs =
              (-Ptrofs.unsigned a) % Ptrofs.modulus := by
            rw [HA.1]
            simp only [Ptrofs.sub, Ptrofs.of_int64, Int64.zero,
              Int64.unsigned, Int64.intval, Int64.repr,
              Ptrofs.repr, wordSub, wordRepr,
              Ptrofs.unsigned, Ptrofs.intval, Ptrofs.modulus,
              wordModulus, Int.zero_emod, Int.zero_sub]
          have HM : 0 < Ptrofs.modulus :=
            wordModulus_pos Ptrofs.wordsize
          have HM0 : 0 ≤ Ptrofs.modulus := by omega
          have Harange := Ptrofs.unsigned_range a
          have Harepr : Ptrofs.unsigned a % Ptrofs.modulus =
              Ptrofs.unsigned a :=
            Int.emod_eq_of_lt Harange.1 Harange.2
          have Hndvd : ¬Ptrofs.modulus ∣ Ptrofs.unsigned a := by
            intro Hdvd
            have Hz := Int.emod_eq_zero_of_dvd Hdvd
            rw [Harepr] at Hz
            exact Ha0 Hz
          rw [Int.neg_emod, if_neg Hndvd,
            Int.natAbs_of_nonneg HM0, Harepr] at Hofs
          have Hlen : 0 ≤ (mvs.length : _root_.Int) :=
            _root_.Int.natCast_nonneg mvs.length
          have Hbase := HA.2.2
          change Ptrofs.unsigned a + m.sz ≤ Ptrofs.modulus - 1 at Hbase
          omega
      | Vfloat f =>
          ieval (simp) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vsingle f =>
          ieval (simp) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vptr b' ofs' =>
          ipure_intro
          simp [Vnullptr, Archi.ptr64]

@[rocq_alias point_notundef]
theorem point_notundef (p : val) (q : Iris.Std.Qp) (m : metadata)
    (mvs : List memval) :
    (points_to p m mvs q : iProp «Σ») ⊢ iprop(⌜p ≠ Vundef⌝) := by
  iintro A
  iunfold points_to in A
  ieval (rewrite [Seal.sealing_eq]) in A
  cases hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      icases A with ⟨%ofs, _POINTS, A, %_Hbound⟩
      cases p with
      | Vundef =>
          iunfold _has_offset in A
          ieval (rewrite [Seal.sealing_eq]) in A
          ieval (simp) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vint i => ipure_intro; simp
      | Vlong i => ipure_intro; simp
      | Vfloat f => ipure_intro; simp
      | Vsingle f => ipure_intro; simp
      | Vptr b' ofs' => ipure_intro; simp

@[rocq_alias _offset_notundef]
theorem _offset_notundef (p : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp)
    (ofs : ptrofs) :
    (has_offset p m ofs tg q : iProp «Σ») ⊢ iprop(⌜p ≠ Vundef⌝) := by
  iintro A
  iunfold has_offset in A
  cases hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      icases A with ⟨_ALLOC, A⟩
      cases p with
      | Vundef =>
          iunfold _has_offset in A
          ieval (rewrite [Seal.sealing_eq]) in A
          ieval (simp) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vint i => ipure_intro; simp
      | Vlong i => ipure_intro; simp
      | Vfloat f => ipure_intro; simp
      | Vsingle f => ipure_intro; simp
      | Vptr b' ofs' => ipure_intro; simp

@[rocq_alias live_notundef]
theorem live_notundef (p : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp) :
    (is_alive m tg q p : iProp «Σ») ⊢ iprop(⌜p ≠ Vundef⌝) := by
  iintro A
  iunfold is_alive in A
  ieval (rewrite [Seal.sealing_eq]) in A
  iapply (_offset_notundef p m tg q Ptrofs.zero)
  iexact A

@[rocq_alias live_notundef_ofs]
theorem live_notundef_ofs (p : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp)
    (ofs : ptrofs) :
    (is_alive m tg q (Val.subl p (Vptrofs ofs)) : iProp «Σ») ⊢
      iprop(⌜p ≠ Vundef⌝) := by
  iintro A
  ihave A := live_offset_exchage p m tg q ofs $$ A
  iapply (_offset_notundef p m tg q ofs)
  iexact A

@[rocq_alias _offset_ptr]
theorem _offset_ptr {eff : CRIS.iEvent} [K : coreE -< eff]
    (v : val) (m : metadata) (ofs : ptrofs) :
    (_has_offset v m ofs : iProp «Σ») ⊢
      iprop(⌜cast_to_ptr (eff := eff) v = Ret v⌝) := by
  iintro A
  iunfold _has_offset in A
  ieval (rewrite [Seal.sealing_eq]) in A
  cases v with
  | Vundef =>
      ieval (simp) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vint i =>
      ieval (simp [Archi.ptr64]) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vlong i =>
      ipure_intro
      simp [cast_to_ptr, Archi.ptr64]
  | Vfloat f =>
      ieval (simp) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vsingle f =>
      ieval (simp) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vptr b ofs' =>
      ipure_intro
      simp [cast_to_ptr]

@[rocq_alias _offset_cast_ptr]
theorem _offset_cast_ptr {eff : CRIS.iEvent} [K : coreE -< eff]
    (v : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp) (ofs : ptrofs) :
    (has_offset v m ofs tg q : iProp «Σ») ⊢
      iprop(⌜cast_to_ptr (eff := eff) v = Ret v⌝) := by
  iintro A
  iunfold has_offset in A
  cases hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      icases A with ⟨_ALLOC, A⟩
      iapply (_offset_ptr (eff := eff) v m ofs)
      iexact A

@[rocq_alias live_cast_ptr]
theorem live_cast_ptr {eff : CRIS.iEvent} [K : coreE -< eff]
    (v : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp) :
    (is_alive m tg q v : iProp «Σ») ⊢
      iprop(⌜cast_to_ptr (eff := eff) v = Ret v⌝) := by
  iintro A
  iunfold is_alive in A
  ieval (rewrite [Seal.sealing_eq]) in A
  iapply (_offset_cast_ptr (eff := eff)
    v m tg q Ptrofs.zero)
  iexact A

@[rocq_alias live_cast_ptr_ofs]
theorem live_cast_ptr_ofs {eff : CRIS.iEvent} [K : coreE -< eff]
    (v : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp) (ofs : ptrofs) :
    (is_alive m tg q (Val.subl v (Vptrofs ofs)) : iProp «Σ») ⊢
      iprop(⌜cast_to_ptr (eff := eff) v = Ret v⌝) := by
  iintro A
  ihave A := live_offset_exchage v m tg q ofs $$ A
  iapply (_offset_cast_ptr (eff := eff) v m tg q ofs)
  iexact A

@[rocq_alias point_cast_ptr]
theorem point_cast_ptr {eff : CRIS.iEvent} [K : coreE -< eff]
    (v : val) (m : metadata) (q : Iris.Std.Qp) (mvs : List memval) :
    (points_to v m mvs q : iProp «Σ») ⊢
      iprop(⌜cast_to_ptr (eff := eff) v = Ret v⌝) := by
  iintro A
  iunfold points_to in A
  ieval (rewrite [Seal.sealing_eq]) in A
  cases hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      icases A with ⟨%ofs, _POINTS, A, %_Hbound⟩
      iapply (_offset_ptr (eff := eff) v m ofs)
      iexact A

@[rocq_alias ptrofs_cast_ptr]
theorem ptrofs_cast_ptr {eff : CRIS.iEvent} [K : coreE -< eff]
    (i : ptrofs) :
    cast_to_ptr (eff := eff) (Vptrofs i) = Ret (Vptrofs i) := by
  simp [cast_to_ptr, Vptrofs, Archi.ptr64]

@[rocq_alias points_to_is_ptr]
theorem points_to_is_ptr (v : val) (m : metadata) (q : Iris.Std.Qp)
    (mvs : List memval) :
    (points_to v m mvs q : iProp «Σ») ⊢
      iprop(⌜is_ptr_val v = true⌝) := by
  iintro A
  iunfold points_to in A
  ieval (rewrite [Seal.sealing_eq]) in A
  cases hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      icases A with ⟨%ofs, _POINTS, A, %_Hbound⟩
      iunfold _has_offset in A
      ieval (rewrite [Seal.sealing_eq]) in A
      cases v with
      | Vundef =>
          ieval (simp) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vint i =>
          ieval (simp [Archi.ptr64]) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vlong i =>
          ipure_intro
          simp [is_ptr_val, Archi.ptr64]
      | Vfloat f =>
          ieval (simp) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vsingle f =>
          ieval (simp) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vptr b' ofs' =>
          ipure_intro
          simp [is_ptr_val]

@[rocq_alias _offset_is_ptr]
theorem _offset_is_ptr (v : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp)
    (ofs : ptrofs) :
    (has_offset v m ofs tg q : iProp «Σ») ⊢
      iprop(⌜is_ptr_val v = true⌝) := by
  iintro A
  iunfold has_offset in A
  cases hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      icases A with ⟨_ALLOC, A⟩
      iunfold _has_offset in A
      ieval (rewrite [Seal.sealing_eq]) in A
      cases v with
      | Vundef =>
          ieval (simp) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vint i =>
          ieval (simp [Archi.ptr64]) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vlong i =>
          ipure_intro
          simp [is_ptr_val, Archi.ptr64]
      | Vfloat f =>
          ieval (simp) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vsingle f =>
          ieval (simp) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vptr b' ofs' =>
          ipure_intro
          simp [is_ptr_val]

@[rocq_alias live_is_ptr]
theorem live_is_ptr (v : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp) :
    (is_alive m tg q v : iProp «Σ») ⊢
      iprop(⌜is_ptr_val v = true⌝) := by
  iintro A
  iunfold is_alive in A
  ieval (rewrite [Seal.sealing_eq]) in A
  iapply (_offset_is_ptr v m tg q Ptrofs.zero)
  iexact A

@[rocq_alias live_is_ptr_ofs]
theorem live_is_ptr_ofs (v : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp)
    (ofs : ptrofs) :
    (is_alive m tg q (Val.subl v (Vptrofs ofs)) : iProp «Σ») ⊢
      iprop(⌜is_ptr_val v = true⌝) := by
  iintro A
  ihave A := live_offset_exchage v m tg q ofs $$ A
  iapply (_offset_is_ptr v m tg q ofs)
  iexact A

@[rocq_alias _decode_encode_ptr_ofs]
theorem _decode_encode_ptr_ofs (v : val) (m : metadata) (tg : tag)
    (q : Iris.Std.Qp) (ofs : ptrofs) :
    (has_offset v m ofs tg q : iProp «Σ») ⊢
      iprop(⌜decode_val Mptr (encode_val Mptr v) = v⌝) := by
  have Hgen := decode_encode_val_general v Mint64 Mint64
  iintro A
  iunfold has_offset in A
  cases hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      icases A with ⟨_ALLOC, A⟩
      iunfold _has_offset in A
      ieval (rewrite [Seal.sealing_eq]) in A
      cases v with
      | Vundef =>
          ieval (simp) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vint i =>
          ieval (simp [Archi.ptr64]) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vlong i =>
          ipure_intro
          simpa [Mptr, Archi.ptr64, decode_encode_val] using Hgen
      | Vfloat f =>
          ieval (simp) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vsingle f =>
          ieval (simp) in A
          icases A with ⟨_S, %H⟩
          contradiction
      | Vptr b' ofs' =>
          ipure_intro
          simpa [Mptr, Archi.ptr64, decode_encode_val] using Hgen

@[rocq_alias decode_encode_ptr_live]
theorem decode_encode_ptr_live (v : val) (m : metadata) (tg : tag)
    (q : Iris.Std.Qp) :
    (is_alive m tg q v : iProp «Σ») ⊢
      iprop(⌜decode_val Mptr (encode_val Mptr v) = v⌝) := by
  iintro A
  iunfold is_alive in A
  ieval (rewrite [Seal.sealing_eq]) in A
  iapply (_decode_encode_ptr_ofs v m tg q Ptrofs.zero)
  iexact A

@[rocq_alias decode_encode_ptr_live_ofs]
theorem decode_encode_ptr_live_ofs (v : val) (m : metadata) (tg : tag)
    (q : Iris.Std.Qp) (ofs : ptrofs) :
    (is_alive m tg q (Val.subl v (Vptrofs ofs)) : iProp «Σ») ⊢
      iprop(⌜decode_val Mptr (encode_val Mptr v) = v⌝) := by
  iintro A
  ihave A := live_offset_exchage v m tg q ofs $$ A
  iapply (_decode_encode_ptr_ofs v m tg q ofs)
  iexact A

@[rocq_alias decode_encode_ptr_equiv]
theorem decode_encode_ptr_equiv (p : val) (m : metadata) (q : val) :
    (equiv_prov p q m : iProp «Σ») ⊢
      iprop(⌜decode_val Mptr (encode_val Mptr p) = p⌝) := by
  have Hgen := decode_encode_val_general p Mint64 Mint64
  iintro A
  iunfold equiv_prov in A
  ieval (rewrite [Seal.sealing_eq]) in A
  icases A with ⟨%ofs, A, _B⟩
  iunfold _has_offset in A
  ieval (rewrite [Seal.sealing_eq]) in A
  cases p with
  | Vundef =>
      ieval (simp) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vint i =>
      ieval (simp [Archi.ptr64]) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vlong i =>
      ipure_intro
      simpa [Mptr, Archi.ptr64, decode_encode_val] using Hgen
  | Vfloat f =>
      ieval (simp) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vsingle f =>
      ieval (simp) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vptr b ofs' =>
      ipure_intro
      simpa [Mptr, Archi.ptr64, decode_encode_val] using Hgen

@[rocq_alias __add_null_r]
theorem __add_null_r (v : val) (m : metadata) (ofs : ptrofs) :
    (_has_offset v m ofs : iProp «Σ») ⊢
      iprop(⌜Val.addl v (Vptrofs Ptrofs.zero) = v⌝) := by
  have HVzero : Vptrofs Ptrofs.zero = Vlong Int64.zero := by
    simp [Vptrofs, Archi.ptr64, Ptrofs.to_int64, Ptrofs.zero,
      Int64.zero, Ptrofs.repr, Int64.repr, Ptrofs.unsigned,
      Ptrofs.intval, wordRepr]
  have Hconv : Ptrofs.of_int64 Int64.zero = Ptrofs.zero := by
    apply word_ext
    simp [Ptrofs.of_int64, Int64.zero, Int64.unsigned, Int64.intval,
      Int64.repr, Ptrofs.zero, Ptrofs.repr, wordRepr]
  iintro A
  iunfold _has_offset in A
  ieval (rewrite [Seal.sealing_eq]) in A
  cases v with
  | Vundef =>
      ieval (simp) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vint i =>
      ieval (simp [Archi.ptr64]) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vlong i =>
      ipure_intro
      rw [HVzero]
      simp [Val.addl, Int64.add_zero]
  | Vfloat f =>
      ieval (simp) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vsingle f =>
      ieval (simp) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vptr b ofs' =>
      ipure_intro
      rw [HVzero]
      simp only [Val.addl, Archi.ptr64, if_true,
        Hconv, Ptrofs.add_zero]

@[rocq_alias _add_null_r]
theorem _add_null_r (v : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp)
    (ofs : ptrofs) :
    (has_offset v m ofs tg q : iProp «Σ») ⊢
      iprop(⌜Val.addl v (Vptrofs Ptrofs.zero) = v⌝) := by
  iintro A
  iunfold has_offset in A
  cases hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      icases A with ⟨_ALLOC, A⟩
      iapply (__add_null_r v m ofs)
      iexact A

@[rocq_alias live_add_null_r]
theorem live_add_null_r (v : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp) :
    (is_alive m tg q v : iProp «Σ») ⊢
      iprop(⌜Val.addl v (Vptrofs Ptrofs.zero) = v⌝) := by
  iintro A
  iunfold is_alive in A
  ieval (rewrite [Seal.sealing_eq]) in A
  iapply (_add_null_r v m tg q Ptrofs.zero)
  iexact A

@[rocq_alias points_to_add_null_r]
theorem points_to_add_null_r (v : val) (m : metadata)
    (mvs : List memval) (q : Iris.Std.Qp) :
    (points_to v m mvs q : iProp «Σ») ⊢
      iprop(⌜Val.addl v (Vptrofs Ptrofs.zero) = v⌝) := by
  iintro A
  iunfold points_to in A
  ieval (rewrite [Seal.sealing_eq]) in A
  cases hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      icases A with ⟨%ofs, _POINTS, A, %_Hbound⟩
      iapply (__add_null_r v m ofs)
      iexact A

@[rocq_alias live_add_null_r_ofs]
theorem live_add_null_r_ofs (v : val) (m : metadata) (tg : tag)
    (q : Iris.Std.Qp) (ofs : ptrofs) :
    (is_alive m tg q (Val.subl v (Vptrofs ofs)) : iProp «Σ») ⊢
      iprop(⌜Val.addl v (Vptrofs Ptrofs.zero) = v⌝) := by
  iintro A
  ihave A := live_offset_exchage v m tg q ofs $$ A
  iapply (_add_null_r v m tg q ofs)
  iexact A

@[rocq_alias __sub_null_r]
theorem __sub_null_r (v : val) (m : metadata) (ofs : ptrofs) :
    (_has_offset v m ofs : iProp «Σ») ⊢
      iprop(⌜Val.subl v (Vptrofs Ptrofs.zero) = v⌝) := by
  have HVzero : Vptrofs Ptrofs.zero = Vlong Int64.zero := by
    simp [Vptrofs, Archi.ptr64, Ptrofs.to_int64, Ptrofs.zero,
      Int64.zero, Ptrofs.repr, Int64.repr, Ptrofs.unsigned,
      Ptrofs.intval, wordRepr]
  have Hconv : Ptrofs.of_int64 Int64.zero = Ptrofs.zero := by
    apply word_ext
    simp [Ptrofs.of_int64, Int64.zero, Int64.unsigned, Int64.intval,
      Int64.repr, Ptrofs.zero, Ptrofs.repr, wordRepr]
  iintro A
  iunfold _has_offset in A
  ieval (rewrite [Seal.sealing_eq]) in A
  cases v with
  | Vundef =>
      ieval (simp) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vint i =>
      ieval (simp [Archi.ptr64]) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vlong i =>
      ipure_intro
      rw [HVzero]
      simp [Val.subl, Int64.sub_zero_l]
  | Vfloat f =>
      ieval (simp) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vsingle f =>
      ieval (simp) in A
      icases A with ⟨_S, %H⟩
      contradiction
  | Vptr b ofs' =>
      ipure_intro
      rw [HVzero]
      simp only [Val.subl, Archi.ptr64, if_true,
        Hconv, Ptrofs.sub_zero_l]

@[rocq_alias _sub_null_r]
theorem _sub_null_r (v : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp)
    (ofs : ptrofs) :
    (has_offset v m ofs tg q : iProp «Σ») ⊢
      iprop(⌜Val.subl v (Vptrofs Ptrofs.zero) = v⌝) := by
  iintro A
  iunfold has_offset in A
  cases hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      icases A with ⟨_ALLOC, A⟩
      iapply (__sub_null_r v m ofs)
      iexact A

@[rocq_alias live_sub_null_r]
theorem live_sub_null_r (v : val) (m : metadata) (tg : tag) (q : Iris.Std.Qp) :
    (is_alive m tg q v : iProp «Σ») ⊢
      iprop(⌜Val.subl v (Vptrofs Ptrofs.zero) = v⌝) := by
  iintro A
  iunfold is_alive in A
  ieval (rewrite [Seal.sealing_eq]) in A
  iapply (_sub_null_r v m tg q Ptrofs.zero)
  iexact A

@[rocq_alias points_to_sub_null_r]
theorem points_to_sub_null_r (v : val) (m : metadata)
    (mvs : List memval) (q : Iris.Std.Qp) :
    (points_to v m mvs q : iProp «Σ») ⊢
      iprop(⌜Val.subl v (Vptrofs Ptrofs.zero) = v⌝) := by
  iintro A
  iunfold points_to in A
  ieval (rewrite [Seal.sealing_eq]) in A
  cases hblk : m.blk with
  | none =>
      ieval (simp) in A
      icases A with %H
      contradiction
  | some b =>
      ieval (simp) in A
      icases A with ⟨%ofs, _POINTS, A, %_Hbound⟩
      iapply (__sub_null_r v m ofs)
      iexact A

@[rocq_alias live_sub_null_r_ofs]
theorem live_sub_null_r_ofs (v : val) (m : metadata) (tg : tag)
    (q : Iris.Std.Qp) (ofs : ptrofs) :
    (is_alive m tg q (Val.subl v (Vptrofs ofs)) : iProp «Σ») ⊢
      iprop(⌜Val.subl v (Vptrofs Ptrofs.zero) = v⌝) := by
  iintro A
  ihave A := live_offset_exchage v m tg q ofs $$ A
  iapply (_sub_null_r v m tg q ofs)
  iexact A

end RULES

namespace MemA

section SPEC

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

@[rocq_alias MemA.scopes]
def scopes : List String := ["Mem"]

@[rocq_alias MemA.init_mem_spec]
def init_mem_spec (genv : GEnv.t.{0}) : fspec.{0} «Σ» :=
  fspec_simple (fun «public» =>
    ((fun varg => iprop(⌜varg = («public»↑ : Any.t.{0}) ∧ GEnv.wf genv⌝ ∗
      uninit ((1 : Iris.Std.Qp) / 2))),
     (fun vret => iprop(⌜vret = ((()↑) : Any.t.{0})⌝ ∗
      genv_permissions «public» genv genv Pos.P1 ∗
      equiv_prov Vnullptr Vnullptr m_null))))

/-- Input: `Int`; output: `block`. -/
@[rocq_alias MemA.salloc_spec]
def salloc_spec : fspec.{0} «Σ» :=
  fspec_simple (fun n =>
    ((fun varg => iprop(⌜varg = (n↑ : Any.t.{0}) ∧
      0 < n ∧ n ≤ Ptrofs.max_unsigned⌝)),
     (fun vret => iprop(∃ m : metadata, ∃ vaddr : val, ∃ b : block,
      ⌜vret = (b↑ : Any.t.{0}) ∧ m.blk = some b ∧ m.sz = n⌝ ∗
      points_to vaddr m
        (List.replicate n.toNat memval.Undef) 1 ∗
      is_alive m Local 1 vaddr))))

/-- Input: `Option block × Int`; output: `Unit`. -/
@[rocq_alias MemA.sfree_spec]
def sfree_spec : fspec.{0} «Σ» :=
  fspec_simple (X := Unit) (fun _ =>
    ((fun varg => iprop(∃ m : metadata, ∃ mvs : List memval, ∃ vaddr : val,
      ⌜varg = ((m.blk, m.sz)↑ : Any.t.{0}) ∧
        _root_.Int.ofNat mvs.length = m.sz⌝ ∗
      points_to vaddr m mvs 1 ∗
      is_alive m Local 1 vaddr)),
     (fun vret => iprop(⌜vret = ((()↑) : Any.t.{0})⌝))))

/-- Input: `memory_chunk × val`; output: `val`. -/
@[rocq_alias MemA.load_spec]
def load_spec : fspec.{0} «Σ» :=
  fspec_simple
    (X := memory_chunk × val × metadata × tag × Iris.Std.Qp × ptrofs × Iris.Std.Qp × List memval)
    (fun (chunk, vaddr, m, tg, q0, ofs, q1, mvs) =>
      ((fun varg => iprop(⌜varg = ((chunk, vaddr)↑ : Any.t.{0}) ∧
          mvs.length = size_chunk_nat chunk ∧
          Mem.change_check chunk mvs = false ∧ chunk ≠ Many64 ∧
          size_chunk chunk ∣ Ptrofs.unsigned ofs⌝ ∗
        is_alive m tg q0 (Val.subl vaddr (Vptrofs ofs)) ∗
        points_to vaddr m mvs q1)),
       (fun vret => iprop(∃ v : val,
          ⌜vret = (v↑ : Any.t.{0}) ∧ decode_val chunk mvs = v⌝ ∗
          is_alive m tg q0 (Val.subl vaddr (Vptrofs ofs)) ∗
          points_to vaddr m mvs q1))))

/-- Input: `val × Int`; output: `List memval`.

Used only in the network semantics in the baseline. -/
@[rocq_alias MemA.loadbytes_spec]
def loadbytes_spec : fspec.{0} «Σ» :=
  fspec_simple (X := val × _root_.Int × metadata × Iris.Std.Qp × List memval)
    (fun (vaddr, sz, m, q, mvs) =>
      ((fun varg => iprop(⌜varg = ((vaddr, sz)↑ : Any.t.{0}) ∧
          _root_.Int.ofNat mvs.length = sz⌝ ∗
        points_to vaddr m mvs q)),
       (fun vret => iprop(⌜vret = (mvs↑ : Any.t.{0})⌝ ∗
        points_to vaddr m mvs q))))

/-- Input: `memory_chunk × val × val`; output: `Unit`. -/
@[rocq_alias MemA.store_spec]
def store_spec : fspec.{0} «Σ» :=
  fspec_simple
    (fun (chunk, vaddr, m, ofs, tg, q, v_new) =>
      ((fun varg => iprop(∃ mvs_old : List memval,
          ⌜varg = ((chunk, vaddr, v_new)↑ : Any.t.{0}) ∧
            mvs_old.length = size_chunk_nat chunk ∧
            size_chunk chunk ∣ Ptrofs.unsigned ofs⌝ ∗
          is_alive m tg q (Val.subl vaddr (Vptrofs ofs)) ∗
          points_to vaddr m mvs_old 1)),
       (fun vret => iprop(∃ mvs_new : List memval,
          ⌜vret = ((()↑) : Any.t.{0}) ∧ encode_val chunk v_new = mvs_new⌝ ∗
          is_alive m tg q (Val.subl vaddr (Vptrofs ofs)) ∗
          points_to vaddr m mvs_new 1))))

/-- Input: `val × List memval`; output: `Unit`.

Deprecated in the baseline. -/
@[rocq_alias MemA.storebytes_spec]
def storebytes_spec : fspec.{0} «Σ» :=
  fspec_simple (X := val × metadata × Iris.Std.Qp × List memval)
    (fun (vaddr, m, q, mvs_new) =>
      ((fun varg => iprop(∃ mvs_old : List memval,
          ⌜varg = ((vaddr, mvs_new)↑ : Any.t.{0}) ∧
            mvs_old.length = mvs_new.length⌝ ∗
          points_to vaddr m mvs_old q)),
       (fun vret => iprop(⌜vret = ((()↑) : Any.t.{0})⌝ ∗
          points_to vaddr m mvs_new q))))

@[rocq_alias MemA.cmp_ofs]
def cmp_ofs (c : comparison) (ofs0 ofs1 : _root_.Int) : Bool :=
  match c with
  | Ceq => decide (ofs0 = ofs1)
  | Cne => !decide (ofs0 = ofs1)
  | Clt => decide (ofs0 < ofs1)
  | Cle => decide (ofs0 ≤ ofs1)
  | Cgt => decide (ofs0 > ofs1)
  | Cge => decide (ofs0 ≥ ofs1)

@[rocq_alias MemA.cmp_ptr_spec0]
def cmp_ptr_spec0 : fspec.{0} «Σ» :=
  fspec_simple (fun c =>
    ((fun varg => iprop(⌜varg = ((c, Vnullptr, Vnullptr)↑ : Any.t.{0})⌝)),
     (fun vret => iprop(⌜vret =
       ((match c with
         | Ceq | Cle | Cge => true
         | _ => false)↑ : Any.t.{0})⌝))))

@[rocq_alias MemA.cmp_ptr_spec1]
def cmp_ptr_spec1 : fspec.{0} «Σ» :=
  fspec_simple
    (fun (c, vaddr, m, tg, q, ofs) =>
      ((fun varg => iprop(⌜varg = ((c, Vnullptr, vaddr)↑ : Any.t.{0}) ∧
          weak_valid m ofs ∧ (c = Ceq ∨ c = Cne)⌝ ∗
        is_alive m tg q (Val.subl vaddr (Vptrofs ofs)))),
       (fun vret => iprop(⌜vret =
          ((match c with | Ceq => false | _ => true)↑ : Any.t.{0})⌝ ∗
        is_alive m tg q (Val.subl vaddr (Vptrofs ofs))))))

@[rocq_alias MemA.cmp_ptr_spec2]
def cmp_ptr_spec2 : fspec.{0} «Σ» :=
  fspec_simple
    (fun (c, vaddr, m, tg, q, ofs) =>
      ((fun varg => iprop(⌜varg = ((c, vaddr, Vnullptr)↑ : Any.t.{0}) ∧
          weak_valid m ofs ∧ (c = Ceq ∨ c = Cne)⌝ ∗
        is_alive m tg q (Val.subl vaddr (Vptrofs ofs)))),
       (fun vret => iprop(⌜vret =
          ((match c with | Ceq => false | _ => true)↑ : Any.t.{0})⌝ ∗
        is_alive m tg q (Val.subl vaddr (Vptrofs ofs))))))

@[rocq_alias MemA.cmp_ptr_spec3]
def cmp_ptr_spec3 : fspec.{0} «Σ» :=
  fspec_simple
    (fun (c, vaddr0, vaddr1, m, ofs0, ofs1, q0, q1, tg) =>
      ((fun varg => iprop(⌜varg = ((c, vaddr0, vaddr1)↑ : Any.t.{0}) ∧
          weak_valid m ofs0 ∧ weak_valid m ofs1⌝ ∗
        is_alive m tg q0 (Val.subl vaddr0 (Vptrofs ofs0)) ∗
        is_alive m tg q1 (Val.subl vaddr1 (Vptrofs ofs1)))),
       (fun vret => iprop(⌜vret =
          (cmp_ofs c (Ptrofs.unsigned ofs0) (Ptrofs.unsigned ofs1)↑ : Any.t.{0})⌝ ∗
        is_alive m tg q0 (Val.subl vaddr0 (Vptrofs ofs0)) ∗
        is_alive m tg q1 (Val.subl vaddr1 (Vptrofs ofs1))))))

@[rocq_alias MemA.cmp_ptr_spec4]
def cmp_ptr_spec4 : fspec.{0} «Σ» :=
  fspec_simple
    (fun (c, vaddr0, vaddr1, m0, m1, ofs0, ofs1, q0, q1, tg0, tg1) =>
      ((fun varg => iprop(⌜varg = ((c, vaddr0, vaddr1)↑ : Any.t.{0}) ∧
          disjoint m0 m1 ∧ valid m0 ofs0 ∧ valid m1 ofs1 ∧
          (c = Ceq ∨ c = Cne)⌝ ∗
        is_alive m0 tg0 q0 (Val.subl vaddr0 (Vptrofs ofs0)) ∗
        is_alive m1 tg1 q1 (Val.subl vaddr1 (Vptrofs ofs1)))),
       (fun vret => iprop(⌜vret =
          ((match c with | Ceq => false | _ => true)↑ : Any.t.{0})⌝ ∗
        is_alive m0 tg0 q0 (Val.subl vaddr0 (Vptrofs ofs0)) ∗
        is_alive m1 tg1 q1 (Val.subl vaddr1 (Vptrofs ofs1))))))

@[rocq_alias MemA.cmp_ptr_spec]
def cmp_ptr_spec : fspec.{0} «Σ» :=
  add_fspec cmp_ptr_spec0
    (add_fspec cmp_ptr_spec1
      (add_fspec cmp_ptr_spec2
        (add_fspec cmp_ptr_spec3
          (add_fspec cmp_ptr_spec4 fspec_top))))

/-- Input: `val`; output: `block × ptrofs`. -/
@[rocq_alias MemA.get_valid_ptr_spec]
def get_valid_ptr_spec : fspec.{0} «Σ» :=
  fspec_simple
    (fun (vaddr, m, q, tg, ofs) =>
      ((fun varg => iprop(⌜varg = (vaddr↑ : Any.t.{0}) ∧ valid m ofs⌝ ∗
        is_alive m tg q (Val.subl vaddr (Vptrofs ofs)))),
       (fun vret => iprop(⌜∃ b : block,
          vret = ((b, ofs)↑ : Any.t.{0}) ∧ some b = m.blk⌝ ∗
        is_alive m tg q (Val.subl vaddr (Vptrofs ofs))))))

/-- Input: `Int × val × val`; output: `val`. -/
@[rocq_alias MemA.sub_ptr_spec]
def sub_ptr_spec : fspec.{0} «Σ» :=
  fspec_simple
    (fun (size, vaddr0, vaddr1, m, ofs0, ofs1, q0, q1, tg) =>
      ((fun varg => iprop(⌜varg = ((size, vaddr0, vaddr1)↑ : Any.t.{0}) ∧
          0 < size ∧ size ≤ Ptrofs.max_signed ∧
          Ptrofs.min_signed ≤ Ptrofs.unsigned ofs0 - Ptrofs.unsigned ofs1 ∧
          Ptrofs.unsigned ofs0 - Ptrofs.unsigned ofs1 ≤ Ptrofs.max_signed ∧
          weak_valid m ofs0 ∧ weak_valid m ofs1⌝ ∗
        is_alive m tg q0 (Val.subl vaddr0 (Vptrofs ofs0)) ∗
        is_alive m tg q1 (Val.subl vaddr1 (Vptrofs ofs1)))),
       (fun vret => iprop(⌜vret =
          ((Vptrofs (Ptrofs.repr (_root_.Int.tdiv
            (Ptrofs.unsigned ofs0 - Ptrofs.unsigned ofs1) size)))↑ : Any.t.{0})⌝ ∗
        is_alive m tg q0 (Val.subl vaddr0 (Vptrofs ofs0)) ∗
        is_alive m tg q1 (Val.subl vaddr1 (Vptrofs ofs1))))))

/-- Input: `val`; output: `Bool`. -/
@[rocq_alias MemA.non_null_spec]
def non_null_spec : fspec.{0} «Σ» :=
  fspec_simple
    (fun (vaddr, m, q, tg, ofs) =>
      ((fun varg => iprop(⌜varg = (vaddr↑ : Any.t.{0}) ∧ weak_valid m ofs⌝ ∗
        is_alive m tg q (Val.subl vaddr (Vptrofs ofs)))),
       (fun vret => iprop(⌜vret = (true↑ : Any.t.{0})⌝ ∗
        is_alive m tg q (Val.subl vaddr (Vptrofs ofs))))))

/-- Heap allocation, with a Clight-compatible argument and result. -/
@[rocq_alias MemA.malloc_spec]
def malloc_spec : fspec.{0} «Σ» :=
  fspec_simple (fun n =>
    ((fun varg => iprop(⌜varg = (([Vptrofs n] : List val)↑ : Any.t.{0}) ∧
      Ptrofs.unsigned n > 0⌝)),
     (fun vret => iprop(∃ m : metadata, ∃ vaddr : val,
      ⌜vret = (vaddr↑ : Any.t.{0}) ∧ m.sz = Ptrofs.unsigned n⌝ ∗
      points_to vaddr m
        (List.replicate (Ptrofs.unsigned n).toNat memval.Undef) 1 ∗
      is_alive m Dynamic 1 vaddr))))

@[rocq_alias MemA.free_spec]
def free_spec : fspec.{0} «Σ» :=
  fspec_simple (X := Unit) (fun _ =>
    ((fun varg => iprop(∃ m : metadata, ∃ mvs : List memval, ∃ vaddr : val,
      ⌜varg = (([vaddr] : List val)↑ : Any.t.{0}) ∧
        _root_.Int.ofNat mvs.length = m.sz⌝ ∗
      points_to vaddr m mvs 1 ∗
      is_alive m Dynamic 1 vaddr)),
     (fun vret => iprop(⌜vret = (Vundef↑ : Any.t.{0})⌝))))

@[rocq_alias MemA.memcpy_spec0]
def memcpy_spec0 : fspec.{0} «Σ» :=
  fspec_simple
    (X := val × val × tag × tag × Iris.Std.Qp × Iris.Std.Qp × Iris.Std.Qp × ptrofs × ptrofs ×
      metadata × metadata × List memval)
    (fun (vaddr, vaddr', tg, tg', qp, q, q', ofs_src, ofs_dst,
        m_src, m_dst, mvs_src) =>
      ((fun varg => iprop(∃ al : _root_.Int, ∃ sz : _root_.Int,
          ∃ mvs_dst : List memval,
          ⌜varg = ((al, sz, [vaddr, vaddr'])↑ : Any.t.{0}) ∧
            mvs_src.length = mvs_dst.length ∧ mvs_dst.length = sz.toNat ∧
            (al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8) ∧
            al ∣ Ptrofs.unsigned ofs_src ∧ al ∣ Ptrofs.unsigned ofs_dst ∧
            0 ≤ sz ∧ al ∣ sz⌝ ∗
          is_alive m_src tg' q'
            (Val.subl vaddr' (Vptrofs ofs_src)) ∗
          is_alive m_dst tg q
            (Val.subl vaddr (Vptrofs ofs_dst)) ∗
          points_to vaddr' m_src mvs_src qp ∗
          points_to vaddr m_dst mvs_dst 1)),
       (fun vret => iprop(⌜vret = (Vundef↑ : Any.t.{0})⌝ ∗
          is_alive m_src tg' q'
            (Val.subl vaddr' (Vptrofs ofs_src)) ∗
          is_alive m_dst tg q
            (Val.subl vaddr (Vptrofs ofs_dst)) ∗
          points_to vaddr' m_src mvs_src qp ∗
          points_to vaddr m_dst mvs_src 1))))

@[rocq_alias MemA.memcpy_spec1]
def memcpy_spec1 : fspec.{0} «Σ» :=
  fspec_simple (X := val × metadata × tag × Iris.Std.Qp × ptrofs × List memval)
    (fun (vaddr, m_dst, tg, q, ofs_dst, mvs_dst) =>
      ((fun varg => iprop(∃ al : _root_.Int, ∃ sz : _root_.Int,
          ⌜varg = ((al, sz, [vaddr, vaddr])↑ : Any.t.{0}) ∧
            mvs_dst.length = sz.toNat ∧
            (al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8) ∧
            al ∣ Ptrofs.unsigned ofs_dst ∧ 0 ≤ sz ∧ al ∣ sz⌝ ∗
          is_alive m_dst tg q
            (Val.subl vaddr (Vptrofs ofs_dst)) ∗
          points_to vaddr m_dst mvs_dst 1)),
       (fun vret => iprop(⌜vret = (Vundef↑ : Any.t.{0})⌝ ∗
          is_alive m_dst tg q
            (Val.subl vaddr (Vptrofs ofs_dst)) ∗
          points_to vaddr m_dst mvs_dst 1))))

@[rocq_alias MemA.memcpy_spec]
def memcpy_spec : fspec.{0} «Σ» :=
  add_fspec memcpy_spec0 (add_fspec memcpy_spec1 fspec_top)

@[rocq_alias MemA.capture_spec0]
def capture_spec0 : fspec.{0} «Σ» :=
  fspec_simple (X := Unit) (fun _ =>
    ((fun varg => iprop(⌜varg = (([Vnullptr] : List val)↑ : Any.t.{0})⌝)),
     (fun vret => iprop(⌜vret = (Vnullptr↑ : Any.t.{0})⌝))))

@[rocq_alias MemA.capture_spec1]
def capture_spec1 : fspec.{0} «Σ» :=
  fspec_simple
    (fun (vaddr, m, q, ofs, tg) =>
      ((fun varg => iprop(⌜varg = (([vaddr] : List val)↑ : Any.t.{0})⌝ ∗
        is_alive m tg q (Val.subl vaddr (Vptrofs ofs)))),
       (fun vret => iprop(∃ i : ptrofs,
          ⌜vret = (Vptrofs i↑ : Any.t.{0})⌝ ∗
          is_alive m tg q (Val.subl vaddr (Vptrofs ofs)) ∗
          equiv_prov vaddr (Vptrofs i) m))))

@[rocq_alias MemA.capture_spec]
def capture_spec : fspec.{0} «Σ» :=
  add_fspec capture_spec0 (add_fspec capture_spec1 fspec_top)

@[rocq_alias MemA.realloc_spec]
def realloc_spec : fspec.{0} «Σ» :=
  fspec_simple (fun n =>
    ((fun varg => iprop(∃ m : metadata, ∃ mvs : List memval, ∃ vaddr : val,
      ⌜varg = (([vaddr, Vptrofs n] : List val)↑ : Any.t.{0}) ∧
        _root_.Int.ofNat mvs.length = m.sz⌝ ∗
      points_to vaddr m mvs 1 ∗
      is_alive m Dynamic 1 vaddr)),
     (fun vret => iprop(∃ m : metadata, ∃ vaddr : val,
      ⌜vret = (vaddr↑ : Any.t.{0}) ∧ m.sz = Ptrofs.unsigned n⌝ ∗
      points_to vaddr m
        (List.replicate (Ptrofs.unsigned n).toNat memval.Undef) 1 ∗
      is_alive m Dynamic 1 vaddr))))

section MEMINIT

variable (genv : GEnv.t.{0})

@[rocq_alias MemA.store_init_data]
def store_init_data (res : __pointstoRA) (b : block) (p : _root_.Int)
    (optq : Option Iris.Std.Qp) (id : init_data) : Option __pointstoRA :=
  match id with
  | Init_int8 n =>
      if align_chunk Mint8unsigned ∣ p then
        match optq with
        | some q => some (__points_to b p (encode_val Mint8unsigned (Vint n)) q • res)
        | none => some res
      else none
  | Init_int16 n =>
      if align_chunk Mint16unsigned ∣ p then
        match optq with
        | some q => some (__points_to b p (encode_val Mint16unsigned (Vint n)) q • res)
        | none => some res
      else none
  | Init_int32 n =>
      if align_chunk Mint32 ∣ p then
        match optq with
        | some q => some (__points_to b p (encode_val Mint32 (Vint n)) q • res)
        | none => some res
      else none
  | Init_int64 n =>
      if align_chunk Mint64 ∣ p then
        match optq with
        | some q => some (__points_to b p (encode_val Mint64 (Vlong n)) q • res)
        | none => some res
      else none
  | Init_float32 n =>
      if align_chunk Mfloat32 ∣ p then
        match optq with
        | some q => some (__points_to b p (encode_val Mfloat32 (Vsingle n)) q • res)
        | none => some res
      else none
  | Init_float64 n =>
      if align_chunk Mfloat64 ∣ p then
        match optq with
        | some q => some (__points_to b p (encode_val Mfloat64 (Vfloat n)) q • res)
        | none => some res
      else none
  | Init_space z =>
      match optq with
      | some q => some (__points_to b p
          (List.replicate z.toNat (memval.Byte Byte.zero)) q • res)
      | none => some res
  | Init_addrof symb ofs =>
      match (CEnv.load_genvenv genv).id2blk (Clightdefs.string_of_ident symb) with
      | some b' =>
          if align_chunk Mptr ∣ p then
            match optq with
            | some q => some (__points_to b p
                (encode_val Mptr (Vptr (Pos.of_succ_nat b') ofs)) q • res)
            | none => some res
          else none
      | none => none

@[rocq_alias MemA.store_init_data_list]
def store_init_data_list :
    __pointstoRA → block → _root_.Int → Option Iris.Std.Qp → List init_data →
      Option __pointstoRA
  | res, _, _, _, [] => some res
  | res, b, p, optq, id :: idl' =>
      (store_init_data genv res b p optq id).bind (fun res' =>
        store_init_data_list res' b (p + init_data_size id) optq idl')

@[rocq_alias MemA.alloc_global]
def alloc_global
    (res : __pointstoRA × __allocatedRA × _blocksizeRA) (b : block)
    (gd : globdef Clight.fundef Ctypes.type) :
    Option (__pointstoRA × __allocatedRA × _blocksizeRA) :=
  let (p, a, s) := res
  match gd with
  | Gfun _ =>
      some (p, a • __allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2),
        s • __has_size (some b) 1)
  | Gvar v =>
      let optq : Option Iris.Std.Qp :=
        match Genv.perm_globvar v with
        | Freeable | Writable => some 1
        | Readable => some ((1 : Iris.Std.Qp) / 2)
        | Nonempty => none
      match store_init_data_list genv (Iris.Discrete.CMRA.unit : __pointstoRA)
          b 0 optq v.gvar_init with
      | some res' =>
          some (p • res', a • __allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2),
            s • __has_size (some b) (init_data_list_size v.gvar_init))
      | none => none

@[rocq_alias MemA.alloc_globals]
def alloc_globals :
    (__pointstoRA × __allocatedRA × _blocksizeRA) → block → GEnv.t.{0} →
      Option (__pointstoRA × __allocatedRA × _blocksizeRA)
  | res, _, [] => some res
  | res, b, (_, t) :: gl' =>
      match Any.downcast t with
      | some gd =>
          match alloc_global genv res b gd with
          | some res' => alloc_globals res' (Pos.succ b) gl'
          | none => none
      | none =>
          let (p, a, s) := res
          let pendingSize : _blocksizeRA := fun ob =>
            match ob with
            | some _b => if _b = b then some Pending else Iris.Discrete.CMRA.unit
            | none => Iris.Discrete.CMRA.unit
          alloc_globals (p, a, s • pendingSize) (Pos.succ b) gl'

@[rocq_alias MemA.res_init]
def res_init : memUR :=
  match alloc_globals genv
      ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
        __pointstoRA × __allocatedRA × _blocksizeRA)
      Pos.P1 genv with
  | some (p, a, s) =>
      let sizeTail : _blocksizeRA := fun ob =>
        match ob with
        | some b =>
            if b.toNat < (Pos.of_succ_nat genv.length).toNat then
              none
            else some Pending
        | none => some (Shot 0)
      let addressInit : _blockaddressRA := fun ob =>
        match ob with
        | some _ => some Pending
        | none => some (Shot Ptrofs.zero)
      (((Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat)) p,
          Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat)) a),
        s • sizeTail),
       addressInit)
  | none =>
      let sizeInit : _blocksizeRA := fun ob =>
        match ob with
        | some _ => some Pending
        | none => some (Shot 0)
      let addressInit : _blockaddressRA := fun ob =>
        match ob with
        | some _ => some Pending
        | none => some (Shot Ptrofs.zero)
      (((Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat))
            (Iris.Discrete.CMRA.unit : __pointstoRA),
          Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat))
            (Iris.Discrete.CMRA.unit : __allocatedRA)),
        sizeInit),
       addressInit)

@[rocq_alias MemA.user_init]
def user_init : memUR :=
  match alloc_globals genv
      ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
        __pointstoRA × __allocatedRA × _blocksizeRA)
      Pos.P1 genv with
  | some (p, a, s) =>
      (((Iris.Discrete.Auth.frag p, Iris.Discrete.Auth.frag a), s),
        (Iris.Discrete.CMRA.unit : _blockaddressRA))
  | none => Iris.Discrete.CMRA.unit

end MEMINIT

@[rocq_alias MemA.sp]
def sp (genv : GEnv.t.{0}) : specmap.{0} «Σ» :=
  (PartialMap.ofList
    [(fname.funid (fn_name MemName.init_mem),
        (init_mem_spec («Σ» := «Σ») genv : fspec_rel.{0} «Σ»)),
     (fname.funid (fn_name MemName.salloc),
        (salloc_spec («Σ» := «Σ») : fspec_rel.{0} «Σ»)),
     (fname.funid (fn_name MemName.sfree),
        (sfree_spec («Σ» := «Σ») : fspec_rel.{0} «Σ»)),
     (fname.funid (fn_name MemName.load),
        (load_spec («Σ» := «Σ») : fspec_rel.{0} «Σ»)),
     (fname.funid (fn_name MemName.store),
        (store_spec («Σ» := «Σ») : fspec_rel.{0} «Σ»)),
     (fname.funid (fn_name MemName.sub_ptr),
        (sub_ptr_spec («Σ» := «Σ») : fspec_rel.{0} «Σ»)),
     (fname.funid (fn_name MemName.cmp_ptr),
        (cmp_ptr_spec («Σ» := «Σ») : fspec_rel.{0} «Σ»)),
     (fname.funid (fn_name MemName.get_valid_ptr),
        (get_valid_ptr_spec («Σ» := «Σ») : fspec_rel.{0} «Σ»)),
     (fname.funid (fn_name MemName.non_null),
        (non_null_spec («Σ» := «Σ») : fspec_rel.{0} «Σ»)),
     (fname.funid (fn_name MemName.malloc),
        (malloc_spec («Σ» := «Σ») : fspec_rel.{0} «Σ»)),
     (fname.funid (fn_name MemName.free),
        (free_spec («Σ» := «Σ») : fspec_rel.{0} «Σ»)),
     (fname.funid (fn_name MemName.memcpy),
        (memcpy_spec («Σ» := «Σ») : fspec_rel.{0} «Σ»)),
     (fname.funid (fn_name MemName.capture),
        (capture_spec («Σ» := «Σ») : fspec_rel.{0} «Σ»))],
   false)

@[rocq_alias MemA.fnsems_mema]
def fnsems_mema (genv : GEnv.t.{0}) : fnsemmap.{0} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name MemName.init_mem),
        some (msk_scp scopes msk_true,
          (fsp_some (init_mem_spec («Σ» := «Σ») genv), fbody_trivial))),
     (fname.funid (fn_name MemName.salloc),
        some (msk_scp scopes msk_true,
          (fsp_some (salloc_spec («Σ» := «Σ»)), fbody_trivial))),
     (fname.funid (fn_name MemName.sfree),
        some (msk_scp scopes msk_true,
          (fsp_some (sfree_spec («Σ» := «Σ»)), fbody_trivial))),
     (fname.funid (fn_name MemName.load),
        some (msk_scp scopes msk_true,
          (fsp_some (load_spec («Σ» := «Σ»)), fbody_trivial))),
     (fname.funid (fn_name MemName.store),
        some (msk_scp scopes msk_true,
          (fsp_some (store_spec («Σ» := «Σ»)), fbody_trivial))),
     (fname.funid (fn_name MemName.sub_ptr),
        some (msk_scp scopes msk_true,
          (fsp_some (sub_ptr_spec («Σ» := «Σ»)), fbody_trivial))),
     (fname.funid (fn_name MemName.cmp_ptr),
        some (msk_scp scopes msk_true,
          (fsp_some (cmp_ptr_spec («Σ» := «Σ»)), fbody_trivial))),
     (fname.funid (fn_name MemName.get_valid_ptr),
        some (msk_scp scopes msk_true,
          (fsp_some (get_valid_ptr_spec («Σ» := «Σ»)), fbody_trivial))),
     (fname.funid (fn_name MemName.non_null),
        some (msk_scp scopes msk_true,
          (fsp_some (non_null_spec («Σ» := «Σ»)), fbody_trivial))),
     (fname.funid (fn_name MemName.malloc),
        some (msk_scp scopes msk_true,
          (fsp_some (malloc_spec («Σ» := «Σ»)), fbody_trivial))),
     (fname.funid (fn_name MemName.free),
        some (msk_scp scopes msk_true,
          (fsp_some (free_spec («Σ» := «Σ»)), fbody_trivial))),
     (fname.funid (fn_name MemName.memcpy),
        some (msk_scp scopes msk_true,
          (fsp_some (memcpy_spec («Σ» := «Σ»)), fbody_trivial))),
     (fname.funid (fn_name MemName.capture),
        some (msk_scp scopes msk_true,
          (fsp_some (capture_spec («Σ» := «Σ»)), fbody_trivial)))]

private theorem fnsems_mema_lookup_mask (genv : GEnv.t.{0})
    {fno : fname} {x : fnsem_type.{0} «Σ»} :
    PartialMap.get? (fnsems_mema genv) fno = some (some x) →
      x.1 = msk_scp scopes msk_true := by
  intro hx
  unfold fnsems_mema at hx
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  change PartialMap.get? (∅ : fnsemmap.{0} «Σ») fno = some (some x) at hx
  rw [Iris.Std.lookup_empty] at hx
  cases hx

@[rocq_alias MemA.Mod]
def Mod (genv : GEnv.t.{0}) : SMod.t.{0} «Σ» :=
  { scopes := scopes
    fnsems := fnsems_mema genv
    initial_st := ∅
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get?
          (fnsems_mema («Σ» := «Σ») genv) fno with
      | none =>
          simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none =>
              simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := fnsems_mema_lookup_mask
                genv hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                simp [msk_scp] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
              · intro k hmaskEvent
                simp [msk_scp] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{0}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

@[rocq_alias MemA.InitCond]
def InitCond (genv : GEnv.t.{0}) : iProp «Σ» :=
  iprop(uninit ((1 : Iris.Std.Qp) / 2) ∗
    own (clightmemGS.clightmem_name «Σ»)
      (ULift.up (res_init genv) : ClightMemRA) ∗
    genv_permissions_uncaptured genv genv Pos.P1)

@[rocq_alias MemA.t]
def t (genv : GEnv.t.{0}) (Sp : specmap.{0} «Σ») : CRIS.Mod.t.{0} «Σ» :=
  SMod.to_mod (Γ := Γ) (β := β) Sp (Mod genv)

@[rocq_alias MemA.InitRes]
def InitRes (genv : GEnv.t.{0}) : GRAUR «Σ» :=
  let r0 : GRAUR «Σ» :=
    iRes_singleton base_γ
      (ULift.up (res_init genv))
  let r1 : GRAUR «Σ» :=
    iRes_singleton base_γ
      (ULift.up (_has_size none 0))
  let r2 : GRAUR «Σ» :=
    iRes_singleton base_γ
      (ULift.up (_has_base none Ptrofs.zero))
  let r3 : GRAUR «Σ» :=
    iRes_singleton base_γ (uninit_r 1)
  let r4 : GRAUR «Σ» :=
    iRes_singleton base_γ
      (ULift.up (user_init genv))
  Iris.Discrete.CMRA.op (Iris.Discrete.CMRA.op (Iris.Discrete.CMRA.op (Iris.Discrete.CMRA.op r0 r1) r2) r3) r4

end SPEC

end MemA

set_option allowUnsafeReducibility true in
attribute [irreducible] _points_to _allocated_with _has_size _has_base equiv_prov

end

end ClightPlus
