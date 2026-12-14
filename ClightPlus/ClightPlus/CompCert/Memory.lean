/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Coqlib
public import ClightPlus.CompCert.Intv
public import ClightPlus.CompCert.Maps
public import ClightPlus.CompCert.Memtype
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # CompCert concrete memory

Dependency-directed port of `CompCert-intptr/common/Memory.v`. The concrete
record retains CompCert-intptr's logical/concrete-address invariants.
-/

namespace ClightPlus

-- Allow the block key of PMap and PTree to reduce to Pos during unification.
set_option backward.isDefEq.respectTransparency.types false

def uniqueness {A : Type} (P : A → Prop) : Prop :=
  ∀ x y, P x → P y → x = y

namespace Mem

@[rocq_alias Mem.perm_order']
def perm_order' (po : Option permission) (p : permission) : Prop :=
  match po with
  | some p' => perm_order p' p
  | none => False

@[rocq_alias Mem.perm_order'']
def perm_order'' (po1 po2 : Option permission) : Prop :=
  match po1, po2 with
  | some p1, some p2 => perm_order p1 p2
  | _, none => True
  | none, some _ => False

def permOrderBool : permission → permission → Bool
  | Freeable, _ => true
  | Writable, Writable | Writable, Readable | Writable, Nonempty => true
  | Readable, Readable | Readable, Nonempty => true
  | Nonempty, Nonempty => true
  | _, _ => false

def permOrderOptionBool (po : Option permission) (p : permission) : Bool :=
  match po with
  | some p' => permOrderBool p' p
  | none => false

@[rocq_alias Mem.in_range]
inductive in_range (z : _root_.Int) (r : _root_.Int × _root_.Int) : Prop where
  | in_range_intro (FST : r.1 ≤ z) (SND : r.2 > z) : in_range z r

@[rocq_alias Mem.in_rangeb]
def in_rangeb (z : _root_.Int) (r : _root_.Int × _root_.Int) : Bool :=
  decide (r.1 ≤ z) && decide (z < r.2)

@[rocq_alias Mem.addr_in_block]
inductive addr_in_block
    (conc : PTree.t _root_.Int)
    (acc : PMap.t (_root_.Int → perm_kind → Option permission))
    (addr : _root_.Int) (blk : block) : Prop where
  | addr_in_block_intro (caddr : _root_.Int)
      (CONCRETE : PTree.get blk conc = some caddr)
      (PERM : ∃ perm, PMap.get blk acc (addr - caddr) Max = some perm)
      (POS : 0 ≤ addr - caddr ∧ addr - caddr < Ptrofs.modulus) :
      addr_in_block conc acc addr blk

@[rocq_alias Mem.addr_is_in_block]
def addr_is_in_block
    (conc : PTree.t _root_.Int)
    (acc : PMap.t (_root_.Int → perm_kind → Option permission))
    (addr : _root_.Int) (blk : block) : Bool :=
  match PTree.get blk conc with
  | some caddr =>
      match PMap.get blk acc (addr - caddr) Max with
      | some _ => decide (0 ≤ addr - caddr) && decide (addr - caddr < Ptrofs.modulus)
      | none => false
  | none => false

@[rocq_alias Mem.addr_in_block_iff]
theorem addr_in_block_iff
    (conc : PTree.t _root_.Int)
    (acc : PMap.t (_root_.Int → perm_kind → Option permission))
    (addr : _root_.Int) (blk : block) :
    addr_in_block conc acc addr blk ↔
      addr_is_in_block conc acc addr blk = true := by
  constructor
  · intro H
    cases H with
    | addr_in_block_intro caddr HC HP HR =>
        rcases HP with ⟨p, HP⟩
        simp [addr_is_in_block, HC, HP]
        omega
  · intro H
    cases HC : PTree.get blk conc with
    | none => simp [addr_is_in_block, HC] at H
    | some caddr =>
        cases HP : PMap.get blk acc (addr - caddr) Max with
        | none => simp [addr_is_in_block, HC, HP] at H
        | some p =>
            simp [addr_is_in_block, HC, HP] at H
            exact addr_in_block.addr_in_block_intro caddr HC ⟨p, HP⟩
              ⟨by omega, H.2⟩

@[rocq_alias Mem._valid_pointer]
def _valid_pointer
    (acc : PMap.t (_root_.Int → perm_kind → Option permission))
    (blk : block) (ofs : _root_.Int) (k : perm_kind) : Prop :=
  perm_order' (PMap.get blk acc ofs k) Nonempty

@[rocq_alias Mem._weak_valid_pointer]
def _weak_valid_pointer
    (acc : PMap.t (_root_.Int → perm_kind → Option permission))
    (blk : block) (ofs : _root_.Int) (k : perm_kind) : Prop :=
  _valid_pointer acc blk ofs k ∨ _valid_pointer acc blk (ofs - 1) k

@[rocq_alias Mem.mem']
structure mem' : Type where
  mem_contents : PMap.t (ZMap.t memval)
  mem_access : PMap.t (_root_.Int → perm_kind → Option permission)
  mem_concrete : PTree.t _root_.Int
  nextblock : block
  access_max : ∀ b ofs,
    perm_order'' (PMap.get b mem_access ofs Max) (PMap.get b mem_access ofs Cur)
  nextblock_noaccess : ∀ b ofs k,
    ¬Plt b nextblock → PMap.get b mem_access ofs k = none
  contents_default : ∀ b, (PMap.get b mem_contents).1 = memval.Undef
  nextblocks_logical : ∀ b, ¬Plt b nextblock → PTree.get b mem_concrete = none
  valid_address_bounded : ∀ bo addr,
    addr_in_block mem_concrete mem_access addr bo → addr < Ptrofs.modulus - 1
  no_concrete_overlap : ∀ addr,
    uniqueness (addr_in_block mem_concrete mem_access addr)
  concrete_align : ∀ b zero_addr,
    PTree.get b mem_concrete = some zero_addr →
    ∀ ofs chunk,
      (∀ o, ofs ≤ o → o < ofs + size_chunk chunk →
        perm_order' (PMap.get b mem_access o Max) Nonempty) →
      align_chunk chunk ∣ zero_addr
  weak_valid_address_range : ∀ b zero_addr ofs,
    PTree.get b mem_concrete = some zero_addr →
    0 ≤ ofs → ofs < Ptrofs.modulus →
    _weak_valid_pointer mem_access b ofs Max →
    in_range (zero_addr + ofs) (1, Ptrofs.modulus)

@[rocq_alias Mem.mem]
abbrev mem := mem'

@[rocq_alias Mem.valid_block]
def valid_block (m : mem) (b : block) : Prop := Plt b m.nextblock

@[rocq_alias Mem.is_valid]
def is_valid (m : mem) (b : block) : Bool := Pos.ltb b m.nextblock

@[rocq_alias Mem.valid_block_iff_is_valid]
theorem valid_block_iff_is_valid (m : mem) (b : block) :
    valid_block m b ↔ is_valid m b = true := by
  simp [valid_block, is_valid, Pos.ltb, Plt]

@[rocq_alias Mem.concrete_valid]
theorem concrete_valid (m : mem) (b : block) (addr : _root_.Int)
    (CONC : PTree.get b m.mem_concrete = some addr) :
    valid_block m b := by
  by_contra H
  have Hnone := m.nextblocks_logical b H
  rw [CONC] at Hnone
  contradiction

@[rocq_alias Mem.perm]
def perm (m : mem) (b : block) (ofs : _root_.Int)
    (k : perm_kind) (p : permission) : Prop :=
  perm_order' (PMap.get b m.mem_access ofs k) p

@[rocq_alias Mem.range_perm]
def range_perm (m : mem) (b : block) (lo hi : _root_.Int)
    (k : perm_kind) (p : permission) : Prop :=
  ∀ ofs, lo ≤ ofs → ofs < hi → perm m b ofs k p

@[rocq_alias Mem.valid_access]
def valid_access (m : mem) (chunk : memory_chunk) (b : block)
    (ofs : _root_.Int) (p : permission) : Prop :=
  range_perm m b ofs (ofs + size_chunk chunk) Cur p ∧ align_chunk chunk ∣ ofs

@[rocq_alias Mem.valid_access_implies]
theorem valid_access_implies (m : mem) (chunk : memory_chunk) (b : block)
    (ofs : _root_.Int) (p1 p2 : permission)
    (VALID : valid_access m chunk b ofs p1)
    (ORDER : perm_order p1 p2) : valid_access m chunk b ofs p2 := by
  rcases VALID with ⟨RANGE, ALIGN⟩
  refine ⟨?_, ALIGN⟩
  intro i LOWER UPPER
  have HPERM := RANGE i LOWER UPPER
  unfold perm perm_order' at HPERM ⊢
  cases ACCESS : PMap.get b m.mem_access i Cur with
  | none => simp [ACCESS] at HPERM
  | some p =>
      simp only [ACCESS] at HPERM ⊢
      exact perm_order_trans p p1 p2 HPERM ORDER

noncomputable def range_perm_dec (m : mem) (b : block) (lo hi : _root_.Int)
    (k : perm_kind) (p : permission) : Decidable (range_perm m b lo hi k p) :=
  Classical.propDecidable _

noncomputable def valid_access_dec (m : mem) (chunk : memory_chunk) (b : block)
    (ofs : _root_.Int) (p : permission) : Decidable (valid_access m chunk b ofs p) :=
  Classical.propDecidable _

@[rocq_alias Mem.valid_pointer]
def valid_pointer (m : mem) (b : block) (ofs : _root_.Int) : Bool :=
  permOrderOptionBool (PMap.get b m.mem_access ofs Cur) Nonempty

@[rocq_alias Mem.valid_pointer_nonempty_perm]
theorem valid_pointer_nonempty_perm (m : mem) (b : block)
    (ofs : _root_.Int) :
    valid_pointer m b ofs = true ↔ perm m b ofs Cur Nonempty := by
  unfold valid_pointer perm perm_order'
  cases H : PMap.get b m.mem_access ofs Cur with
  | none => simp [permOrderOptionBool]
  | some p =>
      cases p <;> simp [permOrderOptionBool, permOrderBool]
      all_goals constructor

@[rocq_alias Mem.valid_pointer_valid_access]
theorem valid_pointer_valid_access (m : mem) (b : block)
    (ofs : _root_.Int) :
    valid_pointer m b ofs = true ↔
      valid_access m Mint8unsigned b ofs Nonempty := by
  rw [valid_pointer_nonempty_perm]
  constructor
  · intro PERM
    constructor
    · intro ofs' LOW HIGH
      have SAME : ofs' = ofs := by
        simp only [size_chunk] at HIGH
        omega
      rw [SAME]
      exact PERM
    · simp only [align_chunk]
      exact one_dvd ofs
  · intro ACCESS
    exact ACCESS.1 ofs (le_refl ofs) (by simp [size_chunk])

@[rocq_alias Mem.weak_valid_pointer]
def weak_valid_pointer (m : mem) (b : block) (ofs : _root_.Int) : Bool :=
  valid_pointer m b ofs || valid_pointer m b (ofs - 1)

@[rocq_alias Mem.weak_valid_pointer_spec]
theorem weak_valid_pointer_spec (m : mem) (b : block)
    (ofs : _root_.Int) :
    weak_valid_pointer m b ofs = true ↔
      valid_pointer m b ofs = true ∨
        valid_pointer m b (ofs - 1) = true := by
  simp [weak_valid_pointer]

@[rocq_alias Mem.valid_pointer_implies]
theorem valid_pointer_implies (m : mem) (b : block)
    (ofs : _root_.Int) (VALID : valid_pointer m b ofs = true) :
    weak_valid_pointer m b ofs = true := by
  exact (weak_valid_pointer_spec m b ofs).mpr (Or.inl VALID)

@[rocq_alias Mem.valid_not_valid_diff]
theorem valid_not_valid_diff (m : mem) (b b' : block)
    (H : valid_block m b) (H' : ¬valid_block m b') : b ≠ b' := by
  intro Heq
  subst b'
  exact H' H

@[rocq_alias Mem.perm_implies]
theorem perm_implies (m : mem) (b : block) (ofs : _root_.Int)
    (k : perm_kind) (p1 p2 : permission)
    (H : perm m b ofs k p1) (Hord : perm_order p1 p2) :
    perm m b ofs k p2 := by
  unfold perm perm_order' at H ⊢
  cases hacc : PMap.get b m.mem_access ofs k with
  | none => simp [hacc] at H
  | some p =>
      simp only [hacc] at H ⊢
      exact perm_order_trans p p1 p2 H Hord

@[rocq_alias Mem.perm_cur_max]
theorem perm_cur_max (m : mem) (b : block) (ofs : _root_.Int) (p : permission)
    (H : perm m b ofs Cur p) : perm m b ofs Max p := by
  unfold perm perm_order' at H ⊢
  have Hmax := m.access_max b ofs
  cases hmax : PMap.get b m.mem_access ofs Max <;>
    cases hcur : PMap.get b m.mem_access ofs Cur <;>
    simp [hmax, hcur, perm_order''] at H Hmax ⊢
  exact perm_order_trans _ _ _ Hmax H

@[rocq_alias Mem.captured_valid_in_block]
theorem captured_valid_in_block (m : mem) (b : block)
    (caddr : _root_.Int) (ofs : ptrofs)
    (CAPTURED : PTree.get b m.mem_concrete = some caddr)
    (VLD : valid_pointer m b (Ptrofs.unsigned ofs) = true) :
    addr_in_block m.mem_concrete m.mem_access
      (caddr + Ptrofs.unsigned ofs) b := by
  refine addr_in_block.addr_in_block_intro caddr CAPTURED ?_ ?_
  · have PERM := (valid_pointer_nonempty_perm m b
      (Ptrofs.unsigned ofs)).mp VLD
    have MAXPERM :=
      perm_cur_max m b (Ptrofs.unsigned ofs) Nonempty PERM
    unfold perm perm_order' at MAXPERM
    cases ACCESS : PMap.get b m.mem_access (Ptrofs.unsigned ofs) Max with
    | none => simp [ACCESS] at MAXPERM
    | some p' =>
        refine ⟨p', ?_⟩
        simpa only [add_sub_cancel_left] using ACCESS
  · simpa only [add_sub_cancel_left] using Ptrofs.unsigned_range ofs

@[rocq_alias Mem.weak_valid_pointer_weak_valid']
theorem weak_valid_pointer_weak_valid' (m : mem) (b : block)
    (ofs : _root_.Int) (WVLD : weak_valid_pointer m b ofs = true) :
    _weak_valid_pointer m.mem_access b ofs Max := by
  rcases (weak_valid_pointer_spec m b ofs).mp WVLD with WVLD | WVLD
  · exact Or.inl (perm_cur_max m b ofs Nonempty
      ((valid_pointer_nonempty_perm m b ofs).mp WVLD))
  · exact Or.inr (perm_cur_max m b (ofs - 1) Nonempty
      ((valid_pointer_nonempty_perm m b (ofs - 1)).mp WVLD))

@[rocq_alias Mem.weak_valid_pointer_weak_valid]
theorem weak_valid_pointer_weak_valid (m : mem) (b : block)
    (ofs : ptrofs)
    (WVLD : weak_valid_pointer m b (Ptrofs.unsigned ofs) = true) :
    _weak_valid_pointer m.mem_access b (Ptrofs.unsigned ofs) Max :=
  weak_valid_pointer_weak_valid' m b (Ptrofs.unsigned ofs) WVLD

@[rocq_alias Mem.perm_cur]
theorem perm_cur (m : mem) (b : block) (ofs : _root_.Int)
    (k : perm_kind) (p : permission) (H : perm m b ofs Cur p) :
    perm m b ofs k p := by
  cases k
  · exact perm_cur_max m b ofs p H
  · exact H

@[rocq_alias Mem.perm_max]
theorem perm_max (m : mem) (b : block) (ofs : _root_.Int)
    (k : perm_kind) (p : permission) (H : perm m b ofs k p) :
    perm m b ofs Max p := by
  cases k
  · exact H
  · exact perm_cur_max m b ofs p H

@[rocq_alias Mem.perm_valid_block]
theorem perm_valid_block (m : mem) (b : block) (ofs : _root_.Int)
    (k : perm_kind) (p : permission) (H : perm m b ofs k p) :
    valid_block m b := by
  by_contra Hvalid
  have Hnone := m.nextblock_noaccess b ofs k Hvalid
  unfold perm perm_order' at H
  rw [Hnone] at H
  exact H

@[rocq_alias Mem.range_perm_implies]
theorem range_perm_implies (m : mem) (b : block) (lo hi : _root_.Int)
    (k : perm_kind) (p1 p2 : permission)
    (H : range_perm m b lo hi k p1) (Hord : perm_order p1 p2) :
    range_perm m b lo hi k p2 := by
  intro ofs Hlo Hhi
  exact perm_implies m b ofs k p1 p2 (H ofs Hlo Hhi) Hord

@[rocq_alias Mem.range_perm_cur]
theorem range_perm_cur (m : mem) (b : block) (lo hi : _root_.Int)
    (k : perm_kind) (p : permission) (H : range_perm m b lo hi Cur p) :
    range_perm m b lo hi k p := by
  intro ofs Hlo Hhi
  exact perm_cur m b ofs k p (H ofs Hlo Hhi)

@[rocq_alias Mem.range_perm_max]
theorem range_perm_max (m : mem) (b : block) (lo hi : _root_.Int)
    (k : perm_kind) (p : permission) (H : range_perm m b lo hi k p) :
    range_perm m b lo hi Max p := by
  intro ofs Hlo Hhi
  exact perm_max m b ofs k p (H ofs Hlo Hhi)

@[rocq_alias Mem.logical_nextblock]
theorem logical_nextblock (m : mem) : PTree.get m.nextblock m.mem_concrete = none := by
  apply m.nextblocks_logical
  simp [Plt]

def allocAccess (lo hi ofs : _root_.Int) (_k : perm_kind) : Option permission :=
  if decide (lo ≤ ofs) && decide (ofs < hi) then some Freeable else none

theorem allocAccess_max (lo hi ofs : _root_.Int) :
    perm_order'' (allocAccess lo hi ofs Max) (allocAccess lo hi ofs Cur) := by
  unfold allocAccess
  split
  · exact perm_refl Freeable
  · trivial

@[rocq_alias Mem.empty]
def empty : mem where
  mem_contents := PMap.init (ZMap.init memval.Undef)
  mem_access := PMap.init (fun _ _ => none)
  mem_concrete := PTree.empty _root_.Int
  nextblock := Pos.xH
  access_max := by
    intro b ofs
    simp only [PMap.gi]
    trivial
  nextblock_noaccess := by
    intro b ofs k H
    rw [PMap.gi]
  contents_default := by
    intro b
    rw [PMap.gi]
    rfl
  nextblocks_logical := by
    intro b H
    exact PTree.gempty b
  valid_address_bounded := by
    intro bo addr H
    cases H with
    | addr_in_block_intro caddr HC HP HR =>
        rw [PTree.gempty] at HC
        contradiction
  no_concrete_overlap := by
    intro addr b1 b2 H1 H2
    cases H1 with
    | addr_in_block_intro caddr HC HP HR =>
        rw [PTree.gempty] at HC
        contradiction
  concrete_align := by
    intro b zero_addr HC
    rw [PTree.gempty] at HC
    contradiction
  weak_valid_address_range := by
    intro b zero_addr ofs HC
    rw [PTree.gempty] at HC
    contradiction

def allocContents (m : mem) : PMap.t (ZMap.t memval) :=
  PMap.set m.nextblock (ZMap.init memval.Undef) m.mem_contents

def allocAccessMap (m : mem) (lo hi : _root_.Int) :
    PMap.t (_root_.Int → perm_kind → Option permission) :=
  PMap.set m.nextblock (allocAccess lo hi) m.mem_access

theorem concrete_ne_nextblock (m : mem) (b : block) (addr : _root_.Int)
    (H : PTree.get b m.mem_concrete = some addr) : b ≠ m.nextblock := by
  intro Heq
  subst b
  rw [logical_nextblock] at H
  contradiction

theorem addr_in_block_alloc_old (m : mem) (lo hi addr : _root_.Int) (bo : block)
    (H : addr_in_block m.mem_concrete (allocAccessMap m lo hi) addr bo) :
    addr_in_block m.mem_concrete m.mem_access addr bo := by
  cases H with
  | addr_in_block_intro caddr HC HP HR =>
      have Hne := concrete_ne_nextblock m bo caddr HC
      rcases HP with ⟨p, HP⟩
      refine addr_in_block.addr_in_block_intro caddr HC ⟨p, ?_⟩ HR
      unfold allocAccessMap at HP
      rw [PMap.gso bo m.nextblock (allocAccess lo hi) m.mem_access Hne] at HP
      exact HP

@[rocq_alias Mem.alloc]
def alloc (m : mem) (lo hi : _root_.Int) : mem × block :=
  ({
    mem_contents := allocContents m
    mem_access := allocAccessMap m lo hi
    mem_concrete := m.mem_concrete
    nextblock := m.nextblock.succ
    access_max := by
      intro b ofs
      by_cases H : b = m.nextblock
      · subst b
        unfold allocAccessMap
        rw [PMap.gss]
        exact allocAccess_max lo hi ofs
      · unfold allocAccessMap
        rw [PMap.gso b m.nextblock (allocAccess lo hi) m.mem_access H]
        exact m.access_max b ofs
    nextblock_noaccess := by
      intro b ofs k Hfresh
      by_cases H : b = m.nextblock
      · subst b
        exact False.elim (Hfresh (Plt_succ m.nextblock))
      · unfold allocAccessMap
        rw [PMap.gso b m.nextblock (allocAccess lo hi) m.mem_access H]
        apply m.nextblock_noaccess
        intro Hold
        exact Hfresh (Plt_trans_succ Hold)
    contents_default := by
      intro b
      by_cases H : b = m.nextblock
      · subst b
        unfold allocContents
        rw [PMap.gss]
        rfl
      · unfold allocContents
        rw [PMap.gso b m.nextblock (ZMap.init memval.Undef) m.mem_contents H]
        exact m.contents_default b
    nextblocks_logical := by
      intro b Hfresh
      apply m.nextblocks_logical
      intro Hold
      exact Hfresh (Plt_trans_succ Hold)
    valid_address_bounded := by
      intro bo addr H
      exact m.valid_address_bounded bo addr (addr_in_block_alloc_old m lo hi addr bo H)
    no_concrete_overlap := by
      intro addr b1 b2 H1 H2
      exact m.no_concrete_overlap addr b1 b2
        (addr_in_block_alloc_old m lo hi addr b1 H1)
        (addr_in_block_alloc_old m lo hi addr b2 H2)
    concrete_align := by
      intro b zero_addr HC ofs chunk HR
      have Hne := concrete_ne_nextblock m b zero_addr HC
      apply m.concrete_align b zero_addr HC ofs chunk
      intro o Hlo Hhi
      have Hnew := HR o Hlo Hhi
      unfold allocAccessMap at Hnew
      rw [PMap.gso b m.nextblock (allocAccess lo hi) m.mem_access Hne] at Hnew
      exact Hnew
    weak_valid_address_range := by
      intro b zero_addr ofs HC Hlo Hhi HW
      have Hne := concrete_ne_nextblock m b zero_addr HC
      apply m.weak_valid_address_range b zero_addr ofs HC Hlo Hhi
      unfold _weak_valid_pointer _valid_pointer at HW ⊢
      unfold allocAccessMap at HW
      simp only [PMap.gso b m.nextblock (allocAccess lo hi) m.mem_access Hne] at HW
      exact HW
  }, m.nextblock)

@[rocq_alias Mem.nextblock_alloc]
theorem nextblock_alloc (m1 : mem) (lo hi : _root_.Int)
    (m2 : mem) (b : block) (ALLOC : alloc m1 lo hi = (m2, b)) :
    m2.nextblock = Pos.succ m1.nextblock := by
  unfold alloc at ALLOC
  injection ALLOC with HM HB
  subst m2
  rfl

@[rocq_alias Mem.concrete_alloc]
theorem concrete_alloc (m1 : mem) (lo hi : _root_.Int)
    (m2 : mem) (b : block) (ALLOC : alloc m1 lo hi = (m2, b)) :
    m1.mem_concrete = m2.mem_concrete := by
  unfold alloc at ALLOC
  injection ALLOC with HM HB
  subst m2
  rfl

@[rocq_alias Mem.alloc_result]
theorem alloc_result (m1 : mem) (lo hi : _root_.Int)
    (m2 : mem) (b : block) (ALLOC : alloc m1 lo hi = (m2, b)) :
    b = m1.nextblock := by
  unfold alloc at ALLOC
  injection ALLOC with HM HB
  exact HB.symm

@[rocq_alias Mem.valid_block_alloc]
theorem valid_block_alloc (m1 : mem) (lo hi : _root_.Int)
    (m2 : mem) (b : block) (ALLOC : alloc m1 lo hi = (m2, b))
    (b' : block) (VALID : valid_block m1 b') : valid_block m2 b' := by
  unfold valid_block at VALID ⊢
  rw [nextblock_alloc m1 lo hi m2 b ALLOC]
  exact Plt_trans_succ VALID

@[rocq_alias Mem.fresh_block_alloc]
theorem fresh_block_alloc (m1 : mem) (lo hi : _root_.Int)
    (m2 : mem) (b : block) (ALLOC : alloc m1 lo hi = (m2, b)) :
    ¬valid_block m1 b := by
  rw [alloc_result m1 lo hi m2 b ALLOC]
  unfold valid_block Plt
  exact Nat.lt_irrefl m1.nextblock.toNat

@[rocq_alias Mem.valid_new_block]
theorem valid_new_block (m1 : mem) (lo hi : _root_.Int)
    (m2 : mem) (b : block) (ALLOC : alloc m1 lo hi = (m2, b)) :
    valid_block m2 b := by
  unfold valid_block
  rw [alloc_result m1 lo hi m2 b ALLOC]
  rw [nextblock_alloc m1 lo hi m2 b ALLOC]
  exact Plt_succ m1.nextblock

@[rocq_alias Mem.valid_block_alloc_inv]
theorem valid_block_alloc_inv (m1 : mem) (lo hi : _root_.Int)
    (m2 : mem) (b : block) (ALLOC : alloc m1 lo hi = (m2, b))
    (b' : block) (VALID : valid_block m2 b') :
    b' = b ∨ valid_block m1 b' := by
  unfold valid_block Plt at VALID ⊢
  rw [nextblock_alloc m1 lo hi m2 b ALLOC] at VALID
  rw [alloc_result m1 lo hi m2 b ALLOC]
  have Hle : b'.toNat ≤ m1.nextblock.toNat := by
    simp only [Pos.succ_toNat] at VALID
    omega
  rcases Nat.lt_or_eq_of_le Hle with Hlt | Heq
  · exact Or.inr Hlt
  · exact Or.inl (Pos.Pos_toNat_inj Heq)

@[rocq_alias Mem.perm_alloc_1]
theorem perm_alloc_1 (m1 : mem) (lo hi : _root_.Int) (m2 : mem)
    (b : block) (ALLOC : alloc m1 lo hi = (m2, b))
    (b' : block) (ofs : _root_.Int) (k : perm_kind) (p : permission)
    (PERM : perm m1 b' ofs k p) : perm m2 b' ofs k p := by
  have Hfresh : b' ≠ m1.nextblock := by
    intro HEQ
    subst b'
    have Hnone := m1.nextblock_noaccess m1.nextblock ofs k
      (by unfold Plt; exact Nat.lt_irrefl m1.nextblock.toNat)
    unfold perm perm_order' at PERM
    rw [Hnone] at PERM
    exact PERM.elim
  unfold alloc at ALLOC
  injection ALLOC with HM HB
  subst m2
  unfold perm allocAccessMap
  rw [PMap.gso b' m1.nextblock (allocAccess lo hi) m1.mem_access Hfresh]
  exact PERM

@[rocq_alias Mem.perm_alloc_2]
theorem perm_alloc_2 (m1 : mem) (lo hi : _root_.Int) (m2 : mem)
    (b : block) (ALLOC : alloc m1 lo hi = (m2, b))
    (ofs : _root_.Int) (k : perm_kind) (RANGE : lo ≤ ofs ∧ ofs < hi) :
    perm m2 b ofs k Freeable := by
  have H : perm (alloc m1 lo hi).1 (alloc m1 lo hi).2 ofs k Freeable := by
    simp only [alloc]
    unfold perm allocAccessMap
    rw [PMap.gss]
    simp [allocAccess, RANGE.1, RANGE.2, perm_order']
    exact perm_order.perm_refl Freeable
  rw [ALLOC] at H
  exact H

@[rocq_alias Mem.perm_alloc_inv]
theorem perm_alloc_inv (m1 : mem) (lo hi : _root_.Int) (m2 : mem)
    (b : block) (ALLOC : alloc m1 lo hi = (m2, b))
    (b' : block) (ofs : _root_.Int) (k : perm_kind) (p : permission)
    (PERM : perm m2 b' ofs k p) :
    if b' = b then lo ≤ ofs ∧ ofs < hi else perm m1 b' ofs k p := by
  unfold alloc at ALLOC
  injection ALLOC with MEMORY BLOCK
  subst m2
  subst b
  unfold perm allocAccessMap at PERM
  by_cases SAME : b' = m1.nextblock
  · rw [if_pos SAME]
    subst b'
    rw [PMap.gss] at PERM
    by_cases HLO : lo ≤ ofs
    · by_cases HHI : ofs < hi
      · exact ⟨HLO, HHI⟩
      · simp [allocAccess, HLO, HHI, perm_order'] at PERM
    · simp [allocAccess, HLO, perm_order'] at PERM
  · rw [if_neg SAME]
    rw [PMap.gso b' m1.nextblock (allocAccess lo hi)
      m1.mem_access SAME] at PERM
    exact PERM

@[rocq_alias Mem.perm_alloc_3]
theorem perm_alloc_3 (m1 : mem) (lo hi : _root_.Int) (m2 : mem)
    (b : block) (ALLOC : alloc m1 lo hi = (m2, b))
    (ofs : _root_.Int) (k : perm_kind) (p : permission)
    (PERM : perm m2 b ofs k p) : lo ≤ ofs ∧ ofs < hi := by
  have HB : b = m1.nextblock := alloc_result m1 lo hi m2 b ALLOC
  have HM : m2 = (alloc m1 lo hi).1 := by
    rw [ALLOC]
  subst m2
  subst b
  unfold perm alloc allocAccessMap at PERM
  rw [PMap.gss] at PERM
  by_cases Hlo : lo ≤ ofs
  · by_cases Hhi : ofs < hi
    · exact ⟨Hlo, Hhi⟩
    · simp [allocAccess, Hlo, Hhi, perm_order'] at PERM
  · simp [allocAccess, Hlo, perm_order'] at PERM

@[rocq_alias Mem.perm_alloc_4]
theorem perm_alloc_4 (m1 : mem) (lo hi : _root_.Int) (m2 : mem)
    (b : block) (ALLOC : alloc m1 lo hi = (m2, b))
    (b' : block) (ofs : _root_.Int) (k : perm_kind) (p : permission)
    (PERM : perm m2 b' ofs k p) (NE : b' ≠ b) :
    perm m1 b' ofs k p := by
  have HB : b = m1.nextblock := alloc_result m1 lo hi m2 b ALLOC
  have HNE : b' ≠ m1.nextblock := by
    intro HEQ
    apply NE
    exact HEQ.trans HB.symm
  unfold alloc at ALLOC
  injection ALLOC with HM HB'
  subst m2
  unfold perm allocAccessMap at PERM
  rw [PMap.gso b' m1.nextblock (allocAccess lo hi) m1.mem_access HNE] at PERM
  exact PERM

@[rocq_alias Mem.capture]
inductive capture (m1 : mem) (b : block) (addr : _root_.Int) (m2 : mem) : Prop where
  | capture_intro
      (VALID : valid_block m1 b)
      (CONTENTS : m1.mem_contents = m2.mem_contents)
      (ACCESS : m1.mem_access = m2.mem_access)
      (NEXTBLOCK : m1.nextblock = m2.nextblock)
      (CAPTURED : PTree.get b m1.mem_concrete = none →
        m2.mem_concrete = PTree.set b addr m1.mem_concrete)
      (PREVADDR : ∀ previous_addr,
        PTree.get b m1.mem_concrete = some previous_addr →
        previous_addr = addr ∧ m1.mem_concrete = m2.mem_concrete) :
      capture m1 b addr m2

@[rocq_alias Mem.capture_concrete]
theorem capture_concrete (m1 : mem) (b : block) (addr : _root_.Int)
    (m2 : mem) (CAPTURED : capture m1 b addr m2) :
    PTree.get b m2.mem_concrete = some addr := by
  cases CAPTURED with
  | capture_intro VALID CONTENTS ACCESS NEXTBLOCK CAPTURED PREVADDR =>
      cases Hconc : PTree.get b m1.mem_concrete with
      | none =>
          rw [CAPTURED Hconc, PTree.gss]
      | some previous_addr =>
          obtain ⟨Haddr, Htrees⟩ := PREVADDR previous_addr Hconc
          rw [← Htrees, Hconc, Haddr]

@[rocq_alias Mem.capture_list]
inductive capture_list : mem → List block → List _root_.Int → mem → Prop where
  | capture_list_nil (m1 : mem) : capture_list m1 [] [] m1
  | capture_list_cons (m1 : mem) (b : block) (addr : _root_.Int) (m2 : mem)
      (bs : List block) (addrs : List _root_.Int) (m3 : mem)
      (CAP : capture m1 b addr m2)
      (CAPLIST : capture_list m2 bs addrs m3) :
      capture_list m1 (b :: bs) (addr :: addrs) m3

@[rocq_alias Mem.capture_list_prevaddr]
theorem capture_list_prevaddr (m1 : mem) (b : block)
    (addr : _root_.Int) (bl : List block) (addrl : List _root_.Int)
    (m2 : mem) (PREVADDR : PTree.get b m1.mem_concrete = some addr)
    (CAPTURED : capture_list m1 bl addrl m2) :
    PTree.get b m2.mem_concrete = some addr := by
  induction CAPTURED with
  | capture_list_nil => exact PREVADDR
  | capture_list_cons m1 captured captured_addr mMid bs addrs mFinal
      CAP CAPLIST IH =>
      apply IH
      cases CAP with
      | capture_intro VALID CONTENTS ACCESS NEXTBLOCK CAPTURE PREVIOUS =>
          cases OLD : PTree.get captured m1.mem_concrete with
          | some old_addr =>
              have SAME := (PREVIOUS old_addr OLD).2
              rw [← SAME]
              exact PREVADDR
          | none =>
              by_cases EQ : b = captured
              · subst captured
                rw [OLD] at PREVADDR
                contradiction
              · rw [CAPTURE OLD, PTree.gso b captured captured_addr
                  m1.mem_concrete EQ]
                exact PREVADDR

@[rocq_alias Mem.capture_list_concrete]
theorem capture_list_concrete (m1 : mem) (bl : List block)
    (addrl : List _root_.Int) (m2 : mem)
    (CAPTURED : capture_list m1 bl addrl m2) :
    ∀ b, b ∈ bl →
      ∃ addr, PTree.get b m2.mem_concrete = some addr ∧ addr ∈ addrl := by
  induction CAPTURED with
  | capture_list_nil =>
      intro b MEM
      simp at MEM
  | capture_list_cons m1 captured captured_addr mMid bs addrs mFinal
      CAP CAPLIST IH =>
      intro b MEM
      rcases List.mem_cons.mp MEM with EQ | MEM
      · subst b
        refine ⟨captured_addr, ?_, List.mem_cons_self⟩
        apply capture_list_prevaddr mMid captured captured_addr bs addrs mFinal
        · exact capture_concrete m1 captured captured_addr mMid CAP
        · exact CAPLIST
      · obtain ⟨addr, CONCRETE, MEMBER⟩ := IH b MEM
        exact ⟨addr, CONCRETE, List.mem_cons_of_mem captured_addr MEMBER⟩

@[rocq_alias Mem.capture_list_nextblock]
theorem capture_list_nextblock (m1 : mem) (bl : List block)
    (addrs : List _root_.Int) (m2 : mem)
    (CAP : capture_list m1 bl addrs m2) : m1.nextblock = m2.nextblock := by
  induction CAP with
  | capture_list_nil => rfl
  | capture_list_cons m1 b addr mMid bs addrs mFinal CAP CAPLIST IH =>
      cases CAP with
      | capture_intro VALID CONTENTS ACCESS NEXTBLOCK CAPTURED PREVADDR =>
          exact NEXTBLOCK.trans IH

@[rocq_alias Mem.valid_block_list]
def valid_block_list (m : mem) (bs : List block) : Prop :=
  ∀ b, b ∈ bs → valid_block m b

@[rocq_alias Mem.capture_oom]
def capture_oom (m : mem) (b : block) : Prop :=
  valid_block m b ∧ ∀ addr m', ¬capture m b addr m'

@[rocq_alias Mem.is_concrete]
def is_concrete (m : mem) (b : block) : Bool :=
  match PTree.get b m.mem_concrete with
  | some _ => true
  | none => false

@[rocq_alias Mem.nonempty_alloc]
noncomputable def nonempty_alloc (m : mem) (b : block)
    (lo hi : _root_.Int) : Option mem :=
  letI := Classical.propDecidable (perm m b lo Max Nonempty)
  if HP : perm m b lo Max Nonempty then
    let acc :=
      if is_concrete m b then m.mem_access
      else PMap.set b
        (fun ofs _ =>
          if decide (lo ≤ ofs) && decide (ofs < hi) then some Nonempty else none)
        m.mem_access
    some {
      mem_contents := m.mem_contents
      mem_access := acc
      mem_concrete := m.mem_concrete
      nextblock := m.nextblock
      access_max := by
        intro b0 ofs
        by_cases HC : is_concrete m b = true
        · simpa [acc, HC] using m.access_max b0 ofs
        · by_cases HEQ : b0 = b
          · subst b0
            by_cases HRANGE : lo ≤ ofs ∧ ofs < hi
            · simp [acc, HC, PMap.gss, HRANGE, perm_order'']
              exact perm_refl Nonempty
            · simp [acc, HC, PMap.gss, HRANGE, perm_order'']
          · simpa [acc, HC, PMap.gso b0 b _ m.mem_access HEQ] using
              m.access_max b0 ofs
      nextblock_noaccess := by
        intro b0 ofs k HINVALID
        by_cases HC : is_concrete m b = true
        · simpa [acc, HC] using m.nextblock_noaccess b0 ofs k HINVALID
        · by_cases HEQ : b0 = b
          · subst b0
            exact False.elim
              (HINVALID (perm_valid_block m b lo Max Nonempty HP))
          · simpa [acc, HC, PMap.gso b0 b _ m.mem_access HEQ] using
              m.nextblock_noaccess b0 ofs k HINVALID
      contents_default := m.contents_default
      nextblocks_logical := m.nextblocks_logical
      valid_address_bounded := by
        intro bo addr INBLOCK
        apply m.valid_address_bounded bo addr
        cases INBLOCK with
        | addr_in_block_intro caddr CONCRETE PERM RANGE =>
            refine addr_in_block.addr_in_block_intro caddr CONCRETE ?_ RANGE
            rcases PERM with ⟨p, PERM⟩
            refine ⟨p, ?_⟩
            by_cases HC : is_concrete m b = true
            · simpa [acc, HC] using PERM
            · have HNE : bo ≠ b := by
                intro HEQ
                subst bo
                unfold is_concrete at HC
                rw [CONCRETE] at HC
                contradiction
              simpa [acc, HC, PMap.gso bo b _ m.mem_access HNE] using PERM
      no_concrete_overlap := by
        intro addr b1 b2 IN1 IN2
        have old_of_new : ∀ bo,
            addr_in_block m.mem_concrete acc addr bo →
              addr_in_block m.mem_concrete m.mem_access addr bo := by
          intro bo INBLOCK
          cases INBLOCK with
          | addr_in_block_intro caddr CONCRETE PERM RANGE =>
              refine addr_in_block.addr_in_block_intro caddr CONCRETE ?_ RANGE
              rcases PERM with ⟨p, PERM⟩
              refine ⟨p, ?_⟩
              by_cases HC : is_concrete m b = true
              · simpa [acc, HC] using PERM
              · have HNE : bo ≠ b := by
                  intro HEQ
                  subst bo
                  unfold is_concrete at HC
                  rw [CONCRETE] at HC
                  contradiction
                simpa [acc, HC, PMap.gso bo b _ m.mem_access HNE] using PERM
        exact m.no_concrete_overlap addr b1 b2
          (old_of_new b1 IN1) (old_of_new b2 IN2)
      concrete_align := by
        intro b0 zero_addr CONCRETE ofs chunk RANGE
        apply m.concrete_align b0 zero_addr CONCRETE ofs chunk
        intro o HLO HHI
        have HPERM := RANGE o HLO HHI
        by_cases HC : is_concrete m b = true
        · simpa [acc, HC] using HPERM
        · have HNE : b0 ≠ b := by
            intro HEQ
            subst b0
            unfold is_concrete at HC
            rw [CONCRETE] at HC
            contradiction
          simpa [acc, HC, PMap.gso b0 b _ m.mem_access HNE] using HPERM
      weak_valid_address_range := by
        intro b0 zero_addr ofs CONCRETE HLO HHI HVALID
        apply m.weak_valid_address_range b0 zero_addr ofs CONCRETE HLO HHI
        by_cases HC : is_concrete m b = true
        · simpa [acc, HC] using HVALID
        · have HNE : b0 ≠ b := by
            intro HEQ
            subst b0
            unfold is_concrete at HC
            rw [CONCRETE] at HC
            contradiction
          unfold _weak_valid_pointer _valid_pointer at HVALID ⊢
          simpa [acc, HC, PMap.gso b0 b _ m.mem_access HNE] using HVALID
    }
  else none

@[rocq_alias Mem.nonempty_alloc_concrete]
theorem nonempty_alloc_concrete (lo hi : _root_.Int) (b : block)
    (m m' : mem) (NA : nonempty_alloc m b lo hi = some m') :
    m.mem_concrete = m'.mem_concrete := by
  unfold nonempty_alloc at NA
  by_cases HP : perm m b lo Max Nonempty
  · rw [dif_pos HP] at NA
    by_cases HC : is_concrete m b = true
    · simp only [HC, if_true] at NA
      injection NA with HM
      subst m'
      rfl
    · have HC' : is_concrete m b = false := Bool.eq_false_of_not_eq_true HC
      simp only [HC', Bool.false_eq_true, if_false] at NA
      injection NA with HM
      subst m'
      rfl
  · rw [dif_neg HP] at NA
    contradiction

@[rocq_alias Mem.nonempty_alloc_nextblock]
theorem nonempty_alloc_nextblock (lo hi : _root_.Int) (b : block)
    (m m' : mem) (NA : nonempty_alloc m b lo hi = some m') :
    m.nextblock = m'.nextblock := by
  unfold nonempty_alloc at NA
  by_cases HP : perm m b lo Max Nonempty
  · rw [dif_pos HP] at NA
    by_cases HC : is_concrete m b = true
    · simp only [HC, if_true] at NA
      injection NA with HM
      subst m'
      rfl
    · have HC' : is_concrete m b = false := Bool.eq_false_of_not_eq_true HC
      simp only [HC', Bool.false_eq_true, if_false] at NA
      injection NA with HM
      subst m'
      rfl
  · rw [dif_neg HP] at NA
    contradiction

@[rocq_alias Mem.ptr2int]
def ptr2int (b : block) (o : _root_.Int) (m : mem) : Option _root_.Int :=
  (PTree.get b m.mem_concrete).map (· + o)

@[rocq_alias Mem.ptr2int_weak_valid_aux]
theorem ptr2int_weak_valid_aux (b : block) (ofs : _root_.Int)
    (m : mem) (addr : _root_.Int)
    (PTR2INT : ptr2int b ofs m = some addr)
    (WVLD : _weak_valid_pointer m.mem_access b ofs Max)
    (RANGE : 0 ≤ ofs ∧ ofs ≤ Ptrofs.max_unsigned) :
    ∃ caddr, in_range addr (1, Ptrofs.modulus) ∧
      PTree.get b m.mem_concrete = some caddr ∧ addr = caddr + ofs := by
  unfold ptr2int at PTR2INT
  cases HC : PTree.get b m.mem_concrete with
  | none => simp [HC] at PTR2INT
  | some caddr =>
      simp [HC] at PTR2INT
      subst addr
      refine ⟨caddr, ?_, rfl, rfl⟩
      apply m.weak_valid_address_range b caddr ofs HC RANGE.1
      · unfold Ptrofs.max_unsigned wordMaxUnsigned at RANGE
        unfold Ptrofs.modulus
        omega
      · exact WVLD

@[rocq_alias Mem.ptr2int_weak_valid]
theorem ptr2int_weak_valid (b : block) (ofs : _root_.Int)
    (m : mem) (addr : _root_.Int)
    (PTR2INT : ptr2int b ofs m = some addr)
    (WVLD : weak_valid_pointer m b ofs = true)
    (RANGE : 0 ≤ ofs ∧ ofs ≤ Ptrofs.max_unsigned) :
    in_range addr (1, Ptrofs.modulus) := by
  obtain ⟨caddr, INRANGE, CONC, OFS⟩ :=
    ptr2int_weak_valid_aux b ofs m addr PTR2INT
      (weak_valid_pointer_weak_valid' m b ofs WVLD) RANGE
  exact INRANGE

@[rocq_alias Mem.ptr2int_weak_valid']
theorem ptr2int_weak_valid' (b : block) (ofs : _root_.Int)
    (m : mem) (addr : _root_.Int)
    (PTR2INT : ptr2int b ofs m = some addr)
    (WVLD : weak_valid_pointer m b ofs = true)
    (RANGE : 0 ≤ ofs ∧ ofs ≤ Ptrofs.max_unsigned) :
    ∃ caddr, in_range addr (1, Ptrofs.modulus) ∧
      PTree.get b m.mem_concrete = some caddr ∧
      addr = caddr + ofs := by
  exact ptr2int_weak_valid_aux b ofs m addr PTR2INT
    (weak_valid_pointer_weak_valid' m b ofs WVLD) RANGE

@[rocq_alias Mem.ptr2int_not_nullptr32]
theorem ptr2int_not_nullptr32 (z : _root_.Int) (m : mem)
    (b : block) (ofs : _root_.Int) (BIT : Archi.ptr64 = false)
    (PTR2INT : ptr2int b ofs m = some z)
    (WVLD : weak_valid_pointer m b ofs = true)
    (RANGE : 0 ≤ ofs ∧ ofs ≤ Ptrofs.max_unsigned) :
    Int.eq (Int.repr z) Int.zero = false := by
  simp [Archi.ptr64] at BIT

@[rocq_alias Mem.ptr2int_not_nullptr64]
theorem ptr2int_not_nullptr64 (z : _root_.Int) (m : mem)
    (b : block) (ofs : _root_.Int) (BIT : Archi.ptr64 = true)
    (PTR2INT : ptr2int b ofs m = some z)
    (WVLD : weak_valid_pointer m b ofs = true)
    (RANGE : 0 ≤ ofs ∧ ofs ≤ Ptrofs.max_unsigned) :
    Int64.eq (Int64.repr z) Int64.zero = false := by
  obtain ⟨caddr, INRANGE, CONC, OFS⟩ :=
    ptr2int_weak_valid' b ofs m z PTR2INT WVLD RANGE
  cases INRANGE with
  | in_range_intro LOWER UPPER =>
      have RANGE64 : 0 ≤ z ∧ z ≤ Int64.max_unsigned := by
        have MODULUS := Ptrofs.modulus_eq64 BIT
        unfold Int64.max_unsigned wordMaxUnsigned
        change 0 ≤ z ∧ z ≤ Int64.modulus - 1
        rw [← MODULUS]
        omega
      have NE : Int64.repr z ≠ Int64.zero := by
        intro EQ
        have UEQ := congrArg Int64.unsigned EQ
        rw [Int64.unsigned_repr z RANGE64, Int64.unsigned_zero] at UEQ
        omega
      unfold Int64.eq wordEq
      simp only [decide_eq_false_iff_not]
      intro EQ
      exact NE (word_ext _ _ EQ)

@[rocq_alias Mem.ptr2int_not_nullptr64_max]
theorem ptr2int_not_nullptr64_max (z : _root_.Int) (m : mem)
    (b : block) (ofs : _root_.Int) (BIT : Archi.ptr64 = true)
    (PTR2INT : ptr2int b ofs m = some z)
    (WVLD : _weak_valid_pointer m.mem_access b ofs Max)
    (RANGE : 0 ≤ ofs ∧ ofs ≤ Ptrofs.max_unsigned) :
    Int64.eq (Int64.repr z) Int64.zero = false := by
  obtain ⟨caddr, INRANGE, CONC, OFS⟩ :=
    ptr2int_weak_valid_aux b ofs m z PTR2INT WVLD RANGE
  cases INRANGE with
  | in_range_intro LOWER UPPER =>
      have RANGE64 : 0 ≤ z ∧ z ≤ Int64.max_unsigned := by
        have MODULUS := Ptrofs.modulus_eq64 BIT
        unfold Int64.max_unsigned wordMaxUnsigned
        change 0 ≤ z ∧ z ≤ Int64.modulus - 1
        rw [← MODULUS]
        omega
      have NE : Int64.repr z ≠ Int64.zero := by
        intro EQ
        have UEQ := congrArg Int64.unsigned EQ
        rw [Int64.unsigned_repr z RANGE64, Int64.unsigned_zero] at UEQ
        omega
      unfold Int64.eq wordEq
      simp only [decide_eq_false_iff_not]
      intro EQ
      exact NE (word_ext _ _ EQ)

@[rocq_alias Mem.ptr2int_v]
def ptr2int_v (ptr : val) (m : mem) : Option val :=
  match ptr with
  | Vptr b ofs =>
      match ptr2int b (Ptrofs.unsigned ofs) m with
      | some z => some (if Archi.ptr64 then Vlong (Int64.repr z) else Vint (Int.repr z))
      | none => none
  | _ => none

@[rocq_alias Mem.denormalize_aux]
def denormalize_aux (i : _root_.Int) (m : mem) (b : block) : Option (block × _root_.Int) :=
  match PTree.get b m.mem_concrete with
  | some caddr =>
      if is_valid m b && addr_is_in_block m.mem_concrete m.mem_access i b
      then some (b, i - caddr) else none
  | none => none

@[rocq_alias Mem.denormalize]
def denormalize (i : _root_.Int) (m : mem) : Option (block × _root_.Int) :=
  PTree.select (fun b _ => denormalize_aux i m b) m.mem_concrete

@[rocq_alias Mem.conditions_of_addr_in_block]
theorem conditions_of_addr_in_block (m : mem) (b : block)
    (caddr addr : _root_.Int)
    (CONC : PTree.get b m.mem_concrete = some caddr)
    (PERM : perm m b (addr - caddr) Max Nonempty)
    (RANGE : 0 ≤ addr - caddr ∧
      addr - caddr ≤ Ptrofs.max_unsigned) :
    addr_in_block m.mem_concrete m.mem_access addr b := by
  unfold perm perm_order' at PERM
  cases HP : PMap.get b m.mem_access (addr - caddr) Max with
  | none =>
      rw [HP] at PERM
      contradiction
  | some p =>
      refine addr_in_block.addr_in_block_intro caddr CONC ⟨p, HP⟩
        ⟨RANGE.1, ?_⟩
      unfold Ptrofs.max_unsigned wordMaxUnsigned at RANGE
      unfold Ptrofs.modulus
      omega

private theorem denormalize_aux_some (i : _root_.Int) (m : mem)
    (b : block) (p : block × _root_.Int)
    (H : denormalize_aux i m b = some p) :
    addr_in_block m.mem_concrete m.mem_access i b ∧
      ∃ caddr, PTree.get b m.mem_concrete = some caddr ∧
        p = (b, i - caddr) := by
  unfold denormalize_aux at H
  cases HC : PTree.get b m.mem_concrete with
  | none => simp [HC] at H
  | some caddr =>
      cases HV : is_valid m b <;>
        cases HA : addr_is_in_block m.mem_concrete m.mem_access i b <;>
        simp [HC, HV, HA] at H
      subst p
      exact ⟨(addr_in_block_iff _ _ _ _).mpr HA,
        ⟨caddr, rfl, rfl⟩⟩

@[rocq_alias Mem.denormalize_info]
theorem denormalize_info (z : _root_.Int) (m : mem) (b : block)
    (ofs : _root_.Int)
    (DENO : denormalize z m = some (b, ofs)) :
    ∃ caddr,
      valid_block m b ∧
      PTree.get b m.mem_concrete = some caddr ∧
      ofs = z - caddr ∧
      perm m b ofs Max Nonempty ∧
      (0 ≤ ofs ∧ ofs ≤ Ptrofs.max_unsigned) ∧
      (1 ≤ z ∧ z < Ptrofs.max_unsigned) := by
  obtain ⟨b0, caddr0, CONCRETE0, AUX⟩ := PTree.gselectf
    (fun b _ => denormalize_aux z m b) m.mem_concrete (b, ofs) DENO
  have INFO := denormalize_aux_some z m b0 (b, ofs) AUX
  rcases INFO with ⟨INBLOCK, caddr, CONCRETE, PAIR⟩
  have BLOCK : b = b0 := congrArg Prod.fst PAIR
  have OFFSET : ofs = z - caddr := congrArg Prod.snd PAIR
  subst b0
  have CADDR : caddr = caddr0 :=
    Option.some.inj (CONCRETE.symm.trans CONCRETE0)
  subst caddr0
  cases INBLOCK with
  | addr_in_block_intro caddr' CONCRETE' ACCESS RANGE =>
      have CADDR' : caddr' = caddr :=
        Option.some.inj (CONCRETE'.symm.trans CONCRETE)
      subst caddr'
      rcases ACCESS with ⟨p, ACCESS⟩
      have PERM : perm m b ofs Max Nonempty := by
        unfold perm perm_order'
        rw [OFFSET, ACCESS]
        exact perm_any_N p
      have VALID : valid_block m b :=
        perm_valid_block m b ofs Max Nonempty PERM
      have OFFSET_RANGE :
          0 ≤ ofs ∧ ofs ≤ Ptrofs.max_unsigned := by
        rw [OFFSET]
        constructor
        · exact RANGE.1
        · unfold Ptrofs.max_unsigned wordMaxUnsigned
          unfold Ptrofs.modulus at RANGE
          omega
      have ADDRESS_RANGE := m.weak_valid_address_range b caddr ofs
        CONCRETE OFFSET_RANGE.1
        (by
          unfold Ptrofs.max_unsigned wordMaxUnsigned at OFFSET_RANGE
          unfold Ptrofs.modulus
          omega)
        (Or.inl PERM)
      have ADDRESS_UPPER := m.valid_address_bounded b z
        (addr_in_block.addr_in_block_intro caddr CONCRETE
          ⟨p, by simpa only [OFFSET] using ACCESS⟩
          ⟨by simpa only [OFFSET] using RANGE.1,
            by simpa only [OFFSET] using RANGE.2⟩)
      cases ADDRESS_RANGE with
      | in_range_intro LOWER UPPER =>
          refine ⟨caddr, VALID, CONCRETE, OFFSET, PERM,
            OFFSET_RANGE, ?_⟩
          constructor
          · omega
          · simpa only [Ptrofs.max_unsigned, wordMaxUnsigned] using!
              ADDRESS_UPPER

@[rocq_alias Mem.denormalize_in_range]
theorem denormalize_in_range (z : _root_.Int) (m : mem)
    (b : block) (ofs : _root_.Int)
    (DENO : denormalize z m = some (b, ofs)) :
    0 ≤ ofs ∧ ofs < Ptrofs.modulus := by
  obtain ⟨caddr, VALID, CONCRETE, OFFSET, PERM, RANGE, ADDRESS⟩ :=
    denormalize_info z m b ofs DENO
  have MAX : Ptrofs.max_unsigned = Ptrofs.modulus - 1 := rfl
  constructor
  · exact RANGE.1
  · rw [MAX] at RANGE
    omega

@[rocq_alias Mem.denormalize_paddr_in_range]
theorem denormalize_paddr_in_range (z : _root_.Int) (m : mem)
    (b : block) (ofs : _root_.Int)
    (DENO : denormalize z m = some (b, ofs)) :
    in_range z (1, Ptrofs.modulus - 1) := by
  obtain ⟨caddr, VALID, CONCRETE, OFFSET, PERM, RANGE, ADDRESS⟩ :=
    denormalize_info z m b ofs DENO
  refine in_range.in_range_intro ADDRESS.1 ?_
  simpa only [Ptrofs.max_unsigned, wordMaxUnsigned] using! ADDRESS.2

@[rocq_alias Mem.denormalize_not_in_range]
theorem denormalize_not_in_range (m : mem) (z : _root_.Int)
    (NOTRANGE : ¬in_range z (1, Ptrofs.modulus - 1)) :
    denormalize z m = none := by
  cases DENO : denormalize z m with
  | none => rfl
  | some pair =>
      rcases pair with ⟨b, ofs⟩
      exact (NOTRANGE
        (denormalize_paddr_in_range z m b ofs DENO)).elim

@[rocq_alias Mem.denormalize_nullptr]
theorem denormalize_nullptr (m : mem) : denormalize 0 m = none := by
  apply denormalize_not_in_range m 0
  intro RANGE
  cases RANGE with
  | in_range_intro LOWER UPPER => omega

@[rocq_alias Mem.ptr2int_to_denormalize_max]
theorem ptr2int_to_denormalize_max (b : block) (ofs : _root_.Int)
    (m : mem) (z : _root_.Int)
    (P2I : ptr2int b ofs m = some z)
    (RANGE : 0 ≤ ofs ∧ ofs ≤ Ptrofs.max_unsigned)
    (VLD : perm m b ofs Max Nonempty) :
    denormalize z m = some (b, ofs) := by
  obtain ⟨caddr, INRANGE, CONC, OFS⟩ :=
    ptr2int_weak_valid_aux b ofs m z P2I (Or.inl VLD) RANGE
  have PERM : perm m b (z - caddr) Max Nonempty := by
    have Hdiff : z - caddr = ofs := by omega
    rw [Hdiff]
    exact VLD
  have RANGE' : 0 ≤ z - caddr ∧
      z - caddr ≤ Ptrofs.max_unsigned := by
    have Hdiff : z - caddr = ofs := by omega
    rw [Hdiff]
    exact RANGE
  have INBLK := conditions_of_addr_in_block m b caddr z CONC PERM RANGE'
  have VBLK := perm_valid_block m b ofs Max Nonempty VLD
  have HV : is_valid m b = true := (valid_block_iff_is_valid m b).mp VBLK
  have HA : addr_is_in_block m.mem_concrete m.mem_access z b = true :=
    (addr_in_block_iff _ _ _ _).mp INBLK
  have HAUX : denormalize_aux z m b = some (b, ofs) := by
    unfold denormalize_aux
    rw [CONC]
    simp only [HV, HA, Bool.true_and, if_true]
    congr
    omega
  unfold denormalize
  cases HD : PTree.select (fun b _ => denormalize_aux z m b)
      m.mem_concrete with
  | none =>
      have Hnone := PTree.gselectnf
        (fun b _ => denormalize_aux z m b) m.mem_concrete HD
      exfalso
      apply Hnone
      exact ⟨b, caddr, CONC, by simp [HAUX]⟩
  | some p0 =>
      obtain ⟨b0, caddr0, HCONC0, HAUX0⟩ := PTree.gselectf
        (fun b _ => denormalize_aux z m b) m.mem_concrete p0 HD
      have HSOUND := denormalize_aux_some z m b0 p0 HAUX0
      have Hb : b0 = b :=
        m.no_concrete_overlap z b0 b HSOUND.1 INBLK
      subst b0
      obtain ⟨caddr1, HCONC1, Hp0⟩ := HSOUND.2
      have Hcaddr : caddr1 = caddr :=
        Option.some.inj (HCONC1.symm.trans CONC)
      subst caddr1
      have Hdiff : z - caddr = ofs := by omega
      rw [Hdiff] at Hp0
      subst p0
      rfl

@[rocq_alias Mem.ptr2int_to_denormalize]
theorem ptr2int_to_denormalize (b : block) (ofs : _root_.Int)
    (m : mem) (z : _root_.Int)
    (P2I : ptr2int b ofs m = some z)
    (RANGE : 0 ≤ ofs ∧ ofs ≤ Ptrofs.max_unsigned)
    (VLD : valid_pointer m b ofs = true) :
    denormalize z m = some (b, ofs) := by
  apply ptr2int_to_denormalize_max b ofs m z P2I RANGE
  exact perm_cur_max m b ofs Nonempty
    ((valid_pointer_nonempty_perm m b ofs).mp VLD)

@[rocq_alias Mem.denormalized_not_nullptr32]
theorem denormalized_not_nullptr32 (z : _root_.Int) (m : mem)
    (b : block) (ofs : _root_.Int) (BIT : Archi.ptr64 = false)
    (DENO : denormalize z m = some (b, ofs)) :
    Int.eq (Int.repr z) Int.zero = false := by
  simp [Archi.ptr64] at BIT

@[rocq_alias Mem.denormalized_not_nullptr64]
theorem denormalized_not_nullptr64 (z : _root_.Int) (m : mem)
    (b : block) (ofs : _root_.Int) (BIT : Archi.ptr64 = true)
    (DENO : denormalize z m = some (b, ofs)) :
    Int64.eq (Int64.repr z) Int64.zero = false := by
  obtain ⟨caddr, VALID, CONCRETE, OFFSET, PERM, RANGE, ADDRESS⟩ :=
    denormalize_info z m b ofs DENO
  have RANGE64 : 0 ≤ z ∧ z ≤ Int64.max_unsigned := by
    have MODULUS := Ptrofs.modulus_eq64 BIT
    have UPPER : z < Ptrofs.modulus - 1 := by
      simpa only [Ptrofs.max_unsigned, wordMaxUnsigned] using! ADDRESS.2
    unfold Int64.max_unsigned wordMaxUnsigned
    change 0 ≤ z ∧ z ≤ Int64.modulus - 1
    rw [← MODULUS]
    omega
  have NE : Int64.repr z ≠ Int64.zero := by
    intro EQ
    have UEQ := congrArg Int64.unsigned EQ
    rw [Int64.unsigned_repr z RANGE64, Int64.unsigned_zero] at UEQ
    omega
  unfold Int64.eq wordEq
  simp only [decide_eq_false_iff_not]
  intro EQ
  exact NE (word_ext _ _ EQ)

@[rocq_alias Mem.to_valid]
def to_valid (v : val) (m : mem) : Option val :=
  match v with
  | Vint n =>
      if !Archi.ptr64 then
        (denormalize (Int.unsigned n) m).map (fun p => Vptr p.1 (Ptrofs.repr p.2))
      else none
  | Vlong n =>
      if Archi.ptr64 then
        (denormalize (Int64.unsigned n) m).map (fun p => Vptr p.1 (Ptrofs.repr p.2))
      else none
  | _ => none

@[rocq_alias Mem.to_int]
def to_int (v : val) (m : mem) : Option val :=
  match v with
  | Vptr b ofs => ptr2int_v (Vptr b ofs) m
  | Vint n => some (Vint n)
  | Vlong n => some (Vlong n)
  | _ => none

@[rocq_alias Mem.denormalize_to_val]
def denormalize_to_val (z : _root_.Int) (m : mem) : Option val :=
  (denormalize z m).map (fun p => Vptr p.1 (Ptrofs.repr p.2))

@[rocq_alias Mem.to_ptr]
def to_ptr (v : val) (m : mem) : Option val :=
  match v with
  | Vptr b ofs => some (Vptr b ofs)
  | Vint n =>
      if !Archi.ptr64 then
        if Int.eq n Int.zero then some Vnullptr
        else (denormalize (Int.unsigned n) m).map (fun p => Vptr p.1 (Ptrofs.repr p.2))
      else none
  | Vlong n =>
      if Archi.ptr64 then
        if Int64.eq n Int64.zero then some Vnullptr
        else (denormalize (Int64.unsigned n) m).map (fun p => Vptr p.1 (Ptrofs.repr p.2))
      else none
  | _ => none

def inInterval (lo hi ofs : _root_.Int) : Bool :=
  decide (lo ≤ ofs) && decide (ofs < hi)

def freeAccessAt (m : mem) (b : block) (lo hi ofs : _root_.Int)
    (k : perm_kind) : Option permission :=
  if inInterval lo hi ofs then none else PMap.get b m.mem_access ofs k

def freeAccessMap (m : mem) (b : block) (lo hi : _root_.Int) :
    PMap.t (_root_.Int → perm_kind → Option permission) :=
  PMap.set b (freeAccessAt m b lo hi) m.mem_access

theorem freeAccessMap_order_old (m : mem) (b : block) (lo hi : _root_.Int)
    (b' : block) (ofs : _root_.Int) (k : perm_kind) (p : permission)
    (H : perm_order' (PMap.get b' (freeAccessMap m b lo hi) ofs k) p) :
    perm_order' (PMap.get b' m.mem_access ofs k) p := by
  by_cases Hb : b' = b
  · subst b'
    unfold freeAccessMap at H
    rw [PMap.gss] at H
    unfold freeAccessAt at H
    split at H
    · exact False.elim H
    · exact H
  · unfold freeAccessMap at H
    rw [PMap.gso b' b (freeAccessAt m b lo hi) m.mem_access Hb] at H
    exact H

theorem addr_in_block_free_old (m : mem) (b : block) (lo hi addr : _root_.Int)
    (bo : block) (H : addr_in_block m.mem_concrete (freeAccessMap m b lo hi) addr bo) :
    addr_in_block m.mem_concrete m.mem_access addr bo := by
  cases H with
  | addr_in_block_intro caddr HC HP HR =>
      rcases HP with ⟨p, HP⟩
      refine addr_in_block.addr_in_block_intro caddr HC ?_ HR
      have Hold := freeAccessMap_order_old m b lo hi bo (addr - caddr) Max p
        (by rw [HP]; exact perm_refl p)
      cases hacc : PMap.get bo m.mem_access (addr - caddr) Max with
      | none => simp [perm_order', hacc] at Hold
      | some p' => exact ⟨p', rfl⟩

@[rocq_alias Mem.unchecked_free]
def unchecked_free (m : mem) (b : block) (lo hi : _root_.Int) : mem where
  mem_contents := m.mem_contents
  mem_access := freeAccessMap m b lo hi
  mem_concrete := m.mem_concrete
  nextblock := m.nextblock
  access_max := by
    intro b' ofs
    by_cases Hb : b' = b
    · subst b'
      unfold freeAccessMap
      rw [PMap.gss]
      unfold freeAccessAt
      split
      · trivial
      · exact m.access_max b ofs
    · unfold freeAccessMap
      rw [PMap.gso b' b (freeAccessAt m b lo hi) m.mem_access Hb]
      exact m.access_max b' ofs
  nextblock_noaccess := by
    intro b' ofs k Hvalid
    by_cases Hb : b' = b
    · subst b'
      unfold freeAccessMap
      rw [PMap.gss]
      unfold freeAccessAt
      split
      · rfl
      · exact m.nextblock_noaccess b ofs k Hvalid
    · unfold freeAccessMap
      rw [PMap.gso b' b (freeAccessAt m b lo hi) m.mem_access Hb]
      exact m.nextblock_noaccess b' ofs k Hvalid
  contents_default := m.contents_default
  nextblocks_logical := m.nextblocks_logical
  valid_address_bounded := by
    intro bo addr H
    exact m.valid_address_bounded bo addr (addr_in_block_free_old m b lo hi addr bo H)
  no_concrete_overlap := by
    intro addr b1 b2 H1 H2
    exact m.no_concrete_overlap addr b1 b2
      (addr_in_block_free_old m b lo hi addr b1 H1)
      (addr_in_block_free_old m b lo hi addr b2 H2)
  concrete_align := by
    intro b' zero_addr HC ofs chunk HR
    apply m.concrete_align b' zero_addr HC ofs chunk
    intro o Hlo Hhi
    exact freeAccessMap_order_old m b lo hi b' o Max Nonempty (HR o Hlo Hhi)
  weak_valid_address_range := by
    intro b' zero_addr ofs HC Hlo Hhi HW
    apply m.weak_valid_address_range b' zero_addr ofs HC Hlo Hhi
    rcases HW with HW | HW
    · exact Or.inl (freeAccessMap_order_old m b lo hi b' ofs Max Nonempty HW)
    · exact Or.inr (freeAccessMap_order_old m b lo hi b' (ofs - 1) Max Nonempty HW)

@[rocq_alias Mem.free]
noncomputable def free (m : mem) (b : block) (lo hi : _root_.Int) : Option mem :=
  letI := range_perm_dec m b lo hi Cur Freeable
  if range_perm m b lo hi Cur Freeable then some (unchecked_free m b lo hi) else none

@[rocq_alias Mem.free_list]
noncomputable def free_list :
    mem → List ((block × _root_.Int) × _root_.Int) → Option mem
  | m, [] => some m
  | m, ((b, lo), hi) :: l =>
      (free m b lo hi).bind (fun m' => free_list m' l)

@[rocq_alias Mem.getN]
def getN : Nat → _root_.Int → ZMap.t memval → List memval
  | 0, _, _ => []
  | n + 1, p, c => ZMap.get p c :: getN n (p + 1) c

@[rocq_alias Mem.getN_length]
theorem getN_length (c : ZMap.t memval) (n : Nat) (p : _root_.Int) :
    (getN n p c).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      simp [getN, ih]

@[rocq_alias Mem.val2chunk]
def val2chunk : val → memory_chunk
  | Vint _ => Mint32
  | Vlong _ => Mint64
  | Vptr _ _ => Mptr
  | _ => if Archi.ptr64 then Many64 else Many32

@[rocq_alias Mem._decode_normalize_mv]
def decodeNormalizeMv (m : mem) : memval → memval
  | mv@(memval.Fragment v _ n) =>
      match to_int v m with
      | some v' =>
          match (rev_if_be_mv (encode_val (val2chunk v') v'))[n]? with
          | some b => b
          | none => mv
      | none => mv
  | mv => mv

@[rocq_alias Mem.is_intptr_mv]
def is_intptr_mv : memval → Bool
  | memval.Fragment v q _ =>
      match v with
      | Vint _ => !Archi.ptr64 && decide (q = Q32)
      | Vlong _ => Archi.ptr64 && decide (q = Q64)
      | _ => false
  | _ => false

@[rocq_alias Mem.qarchi]
def qarchi : quantity := if Archi.ptr64 then Q64 else Q32

@[rocq_alias Mem.is_ptrlike_mv]
def is_ptrlike_mv (mv : memval) : Bool :=
  is_intptr_mv mv || is_ptr_mv mv || is_byte_mv mv

@[rocq_alias Mem.is_mixed_mvs]
def is_mixed_mvs (mvs : List memval) : Bool :=
  mvs.all is_ptrlike_mv && !(mvs.all is_ptr_mv)

@[rocq_alias Mem.is_mixed_mvs_old]
def is_mixed_mvs_old (mvs : List memval) : Bool :=
  mvs.all is_ptrlike_mv && !(mvs.all is_byte_mv) &&
    !(mvs.all is_ptr_mv) && !(mvs.all is_intptr_mv)

@[rocq_alias Mem.normalize_check]
def normalize_check (chunk : memory_chunk) (mvs : List memval) : Bool :=
  match chunk with
  | Mint64 | Many64 => Archi.ptr64 && is_mixed_mvs mvs
  | Mint32 | Many32 => !Archi.ptr64 && is_mixed_mvs mvs
  | _ => false

@[rocq_alias Mem.normalize_mvs]
def normalize_mvs (chunk : memory_chunk) (m : mem) (mvs : List memval) : List memval :=
  if normalize_check chunk mvs then mvs.map (decodeNormalizeMv m) else mvs

@[rocq_alias Mem.inj_bytes_all_bytes]
theorem inj_bytes_all_bytes (bl : List byte) (LEN : 0 < bl.length) :
    (inj_bytes bl).all is_byte_mv = true := by
  induction bl with
  | nil => simp at LEN
  | cons b bl IH =>
      simp [inj_bytes, is_byte_mv]

@[rocq_alias Mem.inj_bytes_all_bytes']
theorem inj_bytes_all_bytes' (bl : List byte) :
    (inj_bytes bl).all is_byte_mv = true := by
  induction bl with
  | nil => rfl
  | cons b bl IH =>
      change (inj_bytes bl).all is_byte_mv = true
      exact IH

@[rocq_alias Mem.inj_bytes_no_fragment]
theorem inj_bytes_no_fragment (v : val) (q : quantity) (n : Nat)
    (bl : List byte) (LEN : 0 < bl.length) :
    memval.Fragment v q n ∉ inj_bytes bl := by
  intro IN
  have ALL := inj_bytes_all_bytes bl LEN
  have HEAD : is_byte_mv (memval.Fragment v q n) = true :=
    (List.all_eq_true.mp ALL) _ IN
  contradiction

@[rocq_alias Mem.inj_bytes_no_fragment']
theorem inj_bytes_no_fragment' (v : val) (q : quantity) (n : Nat)
    (bl : List byte) : memval.Fragment v q n ∉ inj_bytes bl := by
  intro IN
  have ALL := inj_bytes_all_bytes' bl
  have HEAD : is_byte_mv (memval.Fragment v q n) = true :=
    (List.all_eq_true.mp ALL) _ IN
  contradiction

@[rocq_alias Mem.normalize_mvs_not_ptr]
theorem normalize_mvs_not_ptr (chunk : memory_chunk) (m : mem)
    (bytes : List memval) (NOTP : chunk ≠ Mptr)
    (NOANY : chunk ≠ Many64) : normalize_mvs chunk m bytes = bytes := by
  cases chunk with
  | Mint8signed => rfl
  | Mint8unsigned => rfl
  | Mint16signed => rfl
  | Mint16unsigned => rfl
  | Mint32 =>
      unfold normalize_mvs normalize_check
      simp only [Archi.ptr64, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, if_false]
  | Mint64 =>
      apply False.elim
      apply NOTP
      simp [Mptr, Archi.ptr64]
  | Mfloat32 => rfl
  | Mfloat64 => rfl
  | Many32 =>
      unfold normalize_mvs normalize_check
      simp only [Archi.ptr64, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, if_false]
  | Many64 => exact False.elim (NOANY rfl)

@[rocq_alias Mem.intptr_normalize_mvs_same_aux]
theorem intptr_normalize_mvs_same_aux (mv : memval)
    (NPTR : is_intptr_mv mv = true) (m1 m2 : mem) :
    decodeNormalizeMv m1 mv = decodeNormalizeMv m2 mv := by
  cases mv with
  | Undef => contradiction
  | Byte b => contradiction
  | Fragment v q n =>
      cases v with
      | Vundef => contradiction
      | Vint i => rfl
      | Vlong i => rfl
      | Vfloat x => contradiction
      | Vsingle x => contradiction
      | Vptr b ofs => contradiction

@[rocq_alias Mem.intptr_normalize_mvs_same_aux2]
theorem intptr_normalize_mvs_same_aux2 (mvs : List memval)
    (NPTR : mvs.all is_intptr_mv = true) (m1 m2 : mem) :
    mvs.map (decodeNormalizeMv m1) =
      mvs.map (decodeNormalizeMv m2) := by
  induction mvs with
  | nil => rfl
  | cons mv mvs IH =>
      simp only [List.all_cons, Bool.and_eq_true] at NPTR
      rcases NPTR with ⟨HEAD, TAIL⟩
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨intptr_normalize_mvs_same_aux mv HEAD m1 m2, IH TAIL⟩

@[rocq_alias Mem.intptr_normalize_mvs_same]
theorem intptr_normalize_mvs_same (mvs : List memval)
    (NPTR : mvs.all is_intptr_mv = true) (chunk : memory_chunk)
    (m1 m2 : mem) : normalize_mvs chunk m1 mvs =
      normalize_mvs chunk m2 mvs := by
  unfold normalize_mvs
  split
  next NORMALIZE => exact intptr_normalize_mvs_same_aux2 mvs NPTR m1 m2
  next NO_NORMALIZE => rfl

@[rocq_alias Mem._decode_normalize_mv_byte]
theorem _decode_normalize_mv_byte (m : mem) (b : byte) :
    decodeNormalizeMv m (memval.Byte b) = memval.Byte b := by
  rfl

@[rocq_alias Mem._decode_normalize_mv_byte_map]
theorem _decode_normalize_mv_byte_map (m : mem) (bytes : List memval)
    (BYTES : bytes.all is_byte_mv = true) :
    bytes.map (decodeNormalizeMv m) = bytes := by
  induction bytes with
  | nil => rfl
  | cons mv bytes IH =>
      simp only [List.all_cons, Bool.and_eq_true] at BYTES
      rcases BYTES with ⟨HMV, HTAIL⟩
      cases mv with
      | Undef => contradiction
      | Byte b =>
          simp only [List.map_cons, decodeNormalizeMv, List.cons.injEq,
            true_and]
          exact IH HTAIL
      | Fragment v q n => contradiction

@[rocq_alias Mem.bytes_mixed]
theorem bytes_mixed (bytes : List memval) (LEN : 0 < bytes.length)
    (BYTES : bytes.all is_byte_mv = true) :
    is_mixed_mvs bytes = true := by
  have HPTRLIKE : bytes.all is_ptrlike_mv = true := by
    clear LEN
    induction bytes with
    | nil => rfl
    | cons mv bytes IH =>
        simp only [List.all_cons, Bool.and_eq_true] at BYTES ⊢
        rcases BYTES with ⟨HMV, HTAIL⟩
        constructor
        · cases mv with
          | Undef => contradiction
          | Byte b => rfl
          | Fragment v q n => contradiction
        · exact IH HTAIL
  have HNOTPTR : bytes.all is_ptr_mv = false := by
    cases bytes with
    | nil => simp at LEN
    | cons mv bytes =>
        simp only [List.all_cons, Bool.and_eq_true] at BYTES
        have HBYTE := BYTES.1
        cases mv with
        | Undef => contradiction
        | Byte b => rfl
        | Fragment v q n => contradiction
  unfold is_mixed_mvs
  rw [HPTRLIKE, HNOTPTR]
  rfl

@[rocq_alias Mem.normalize_mvs_pure]
theorem normalize_mvs_pure (chunk : memory_chunk) (m : mem)
    (bytes : List memval)
    (PURE : is_mixed_mvs bytes = false ∨ bytes.all is_byte_mv = true) :
    normalize_mvs chunk m bytes = bytes := by
  cases bytes with
  | nil =>
      unfold normalize_mvs normalize_check is_mixed_mvs
      cases chunk <;>
        simp only [List.all_nil, Bool.not_true, Bool.and_false,
          Archi.ptr64, Bool.false_eq_true, if_false]
  | cons mv bytes =>
      rcases PURE with HMIXED | HBYTES
      · unfold normalize_mvs normalize_check
        rw [HMIXED]
        cases chunk <;>
          simp only [Bool.and_false, Bool.false_eq_true, if_false]
      · have HMIXED := bytes_mixed (mv :: bytes) (by simp) HBYTES
        unfold normalize_mvs normalize_check
        cases chunk <;>
          simp only [Archi.ptr64, Bool.not_true, Bool.false_and,
            Bool.true_and, HMIXED, Bool.false_eq_true, if_false, if_true]
        all_goals exact _decode_normalize_mv_byte_map m (mv :: bytes) HBYTES

@[rocq_alias Mem.chunk_normalize_mvs]
theorem chunk_normalize_mvs (chunk : memory_chunk) (m : mem)
    (bytes : List memval)
    (CHUNK : ¬(chunk = Mint64 ∨ chunk = Mint32 ∨
      chunk = Many64 ∨ chunk = Many32)) :
    normalize_mvs chunk m bytes = bytes := by
  unfold normalize_mvs normalize_check
  cases chunk with
  | Mint8signed => rfl
  | Mint8unsigned => rfl
  | Mint16signed => rfl
  | Mint16unsigned => rfl
  | Mint32 => exact (CHUNK (Or.inr (Or.inl rfl))).elim
  | Mint64 => exact (CHUNK (Or.inl rfl)).elim
  | Mfloat32 => rfl
  | Mfloat64 => rfl
  | Many32 => exact (CHUNK (Or.inr (Or.inr (Or.inr rfl)))).elim
  | Many64 => exact (CHUNK (Or.inr (Or.inr (Or.inl rfl)))).elim

@[rocq_alias Mem.chunk_normalize_mvs64]
theorem chunk_normalize_mvs64 (chunk : memory_chunk) (m : mem)
    (bytes : List memval) (SF : Archi.ptr64 = true)
    (CHUNK : ¬(chunk = Mint64 ∨ chunk = Many64)) :
    normalize_mvs chunk m bytes = bytes := by
  unfold normalize_mvs normalize_check
  cases chunk with
  | Mint8signed => rfl
  | Mint8unsigned => rfl
  | Mint16signed => rfl
  | Mint16unsigned => rfl
  | Mint32 =>
      rw [SF]
      rfl
  | Mint64 => exact (CHUNK (Or.inl rfl)).elim
  | Mfloat32 => rfl
  | Mfloat64 => rfl
  | Many32 =>
      rw [SF]
      rfl
  | Many64 => exact (CHUNK (Or.inr rfl)).elim

@[rocq_alias Mem._normalize_mv_same_concrete]
theorem _normalize_mv_same_concrete (m m' : mem) (byte : memval)
    (SAME : m.mem_concrete = m'.mem_concrete) :
    decodeNormalizeMv m byte = decodeNormalizeMv m' byte := by
  cases byte with
  | Undef => rfl
  | Byte b => rfl
  | Fragment v q n =>
      cases v <;>
        simp [decodeNormalizeMv, to_int, ptr2int_v, ptr2int, SAME]

@[rocq_alias Mem.normalize_mvs_same_concrete]
theorem normalize_mvs_same_concrete (m m' : mem) (chunk : memory_chunk)
    (bytes : List memval) (SAME : m.mem_concrete = m'.mem_concrete) :
    normalize_mvs chunk m bytes = normalize_mvs chunk m' bytes := by
  have HMAP : bytes.map (decodeNormalizeMv m) =
      bytes.map (decodeNormalizeMv m') := by
    induction bytes with
    | nil => rfl
    | cons byte bytes IH =>
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨_normalize_mv_same_concrete m m' byte SAME, IH⟩
  unfold normalize_mvs
  split
  next H => exact HMAP
  next H => rfl

@[rocq_alias Mem.change_check]
def change_check (chunk : memory_chunk) (mvs : List memval) : Bool :=
  normalize_check chunk mvs && !(mvs.all is_byte_mv) &&
    match proj_value qarchi mvs with
    | Vundef => !(undef_in_bytes mvs)
    | _ => false

@[rocq_alias Mem.bytes_all_undef_not_change]
theorem bytes_all_undef_not_change (l : List memval)
    (chunk : memory_chunk) (LEN : l ≠ [])
    (UNDEFS : bytes_all_undef l = true) :
    change_check chunk l = false := by
  have NOT_PTRLIKE : l.all is_ptrlike_mv = false := by
    cases l with
    | nil => exact False.elim (LEN rfl)
    | cons mv tail =>
        simp only [bytes_all_undef, List.all_cons,
          Bool.and_eq_true] at UNDEFS
        rcases UNDEFS with ⟨HEAD, TAIL⟩
        cases mv <;> simp_all [is_ptrlike_mv, is_intptr_mv,
          is_ptr_mv, is_byte_mv]
  cases chunk <;>
    simp [change_check, normalize_check, is_mixed_mvs,
      qarchi, Archi.ptr64, NOT_PTRLIKE]

@[rocq_alias Mem.encode_val_change_check_false]
theorem encode_val_change_check_false (chunk : memory_chunk) (v : val) :
    change_check chunk (encode_val chunk v) = false := by
  cases chunk <;> cases v <;>
    simp [change_check, normalize_check, is_mixed_mvs,
      is_ptrlike_mv, is_intptr_mv, is_ptr_mv, is_byte_mv,
      encode_val, inj_value, inj_value_rec, inj_bytes,
      size_quantity_nat, encode_int, rev_if_be,
      bytes_of_int, qarchi, Archi.ptr64, Archi.big_endian,
      proj_value, undef_in_bytes]
  case Many64.Vlong i =>
    have H := check_inj_value Q64 (Vlong i)
    simp only [size_quantity_nat, inj_value, inj_value_rec] at H
    rw [H]
    rfl

@[rocq_alias Mem.proj_bytes_undef]
theorem proj_bytes_undef (bl : List memval) (IN : memval.Undef ∈ bl) :
    proj_bytes bl = none := by
  induction bl with
  | nil => simp at IN
  | cons mv bl ih =>
      rcases List.mem_cons.mp IN with rfl | IN
      · rfl
      · cases mv <;> simp_all [proj_bytes]

@[rocq_alias Mem.load]
noncomputable def load (chunk : memory_chunk) (m : mem) (b : block)
    (ofs : _root_.Int) : Option val :=
  letI := valid_access_dec m chunk b ofs Readable
  if valid_access m chunk b ofs Readable then
    some (decode_val chunk
      (normalize_mvs chunk m (getN (size_chunk_nat chunk) ofs (PMap.get b m.mem_contents))))
  else none

@[rocq_alias Mem.valid_access_load]
theorem valid_access_load (m : mem) (chunk : memory_chunk) (b : block)
    (ofs : _root_.Int)
    (VALID : valid_access m chunk b ofs Readable) :
    ∃ v, load chunk m b ofs = some v := by
  refine ⟨decode_val chunk
    (normalize_mvs chunk m
      (getN (size_chunk_nat chunk) ofs (PMap.get b m.mem_contents))), ?_⟩
  unfold load
  rw [if_pos VALID]

@[rocq_alias Mem.load_valid_access]
theorem load_valid_access (m : mem) (chunk : memory_chunk) (b : block)
    (ofs : _root_.Int) (v : val)
    (LOAD : load chunk m b ofs = some v) :
    valid_access m chunk b ofs Readable := by
  unfold load at LOAD
  split at LOAD
  next HVALID => exact HVALID
  next HINVALID => contradiction

@[rocq_alias Mem.load_result]
theorem load_result (m : mem) (chunk : memory_chunk) (b : block)
    (ofs : _root_.Int) (v : val)
    (LOAD : load chunk m b ofs = some v) :
    v = decode_val chunk
      (normalize_mvs chunk m
        (getN (size_chunk_nat chunk) ofs (PMap.get b m.mem_contents))) := by
  unfold load at LOAD
  split at LOAD
  next HVALID => exact Option.some.inj LOAD.symm
  next HINVALID => contradiction

@[rocq_alias Mem.load_type]
theorem load_type (m : mem) (chunk : memory_chunk) (b : block)
    (ofs : _root_.Int) (v : val) (LOAD : load chunk m b ofs = some v) :
    Val.has_type v (type_of_chunk chunk) := by
  rw [load_result m chunk b ofs v LOAD]
  exact decode_val_type chunk _

@[rocq_alias Mem.load_rettype]
theorem load_rettype (m : mem) (chunk : memory_chunk) (b : block)
    (ofs : _root_.Int) (v : val) (LOAD : load chunk m b ofs = some v) :
    Val.has_rettype v (rettype_of_chunk chunk) := by
  rw [load_result m chunk b ofs v LOAD]
  exact decode_val_rettype chunk _

@[rocq_alias Mem.load_cast]
theorem load_cast (m : mem) (chunk : memory_chunk) (b : block)
    (ofs : _root_.Int) (v : val) (LOAD : load chunk m b ofs = some v) :
    match chunk with
    | Mint8signed => v = Val.sign_ext 8 v
    | Mint8unsigned => v = Val.zero_ext 8 v
    | Mint16signed => v = Val.sign_ext 16 v
    | Mint16unsigned => v = Val.zero_ext 16 v
    | _ => True := by
  cases chunk with
  | Mint8signed =>
      have RESULT := load_result m Mint8signed b ofs v LOAD
      subst v
      exact decode_val_cast Mint8signed _
  | Mint8unsigned =>
      have RESULT := load_result m Mint8unsigned b ofs v LOAD
      subst v
      exact decode_val_cast Mint8unsigned _
  | Mint16signed =>
      have RESULT := load_result m Mint16signed b ofs v LOAD
      subst v
      exact decode_val_cast Mint16signed _
  | Mint16unsigned =>
      have RESULT := load_result m Mint16unsigned b ofs v LOAD
      subst v
      exact decode_val_cast Mint16unsigned _
  | Mint32 => trivial
  | Mint64 => trivial
  | Mfloat32 => trivial
  | Mfloat64 => trivial
  | Many32 => trivial
  | Many64 => trivial

@[rocq_alias Mem.load_alloc_same]
theorem load_alloc_same (m1 : mem) (lo hi : _root_.Int)
    (m2 : mem) (b : block) (ALLOC : alloc m1 lo hi = (m2, b))
    (chunk : memory_chunk) (ofs : _root_.Int) (v : val)
    (LOAD : load chunk m2 b ofs = some v) : v = Vundef := by
  have CONTENTS :
      PMap.get b m2.mem_contents = ZMap.init memval.Undef := by
    unfold alloc at ALLOC
    injection ALLOC with HM HB
    rw [← HM, ← HB]
    exact PMap.gss _ _ _
  rw [load_result m2 chunk b ofs v LOAD]
  rw [CONTENTS]
  rcases size_chunk_nat_pos chunk with ⟨n, SIZE⟩
  rw [SIZE]
  simp only [getN, ZMap.gi]
  have NORMALIZE :
      normalize_mvs chunk m2
          (memval.Undef :: getN n (ofs + 1) (ZMap.init memval.Undef)) =
        memval.Undef :: getN n (ofs + 1) (ZMap.init memval.Undef) := by
    unfold normalize_mvs
    apply if_neg
    intro CHECK
    unfold normalize_check is_mixed_mvs at CHECK
    cases chunk <;>
      simp [is_ptrlike_mv, is_intptr_mv, is_ptr_mv, is_byte_mv] at CHECK
  rw [NORMALIZE]
  exact Memdata.decode_val_undef _ _

@[rocq_alias Mem.loadv]
noncomputable def loadv (chunk : memory_chunk) (m : mem) (addr : val) : Option val :=
  match to_ptr addr m with
  | some (Vptr b ofs) => load chunk m b (Ptrofs.unsigned ofs)
  | _ => none

@[rocq_alias Mem.loadbytes]
noncomputable def loadbytes (m : mem) (b : block) (ofs n : _root_.Int) :
    Option (List memval) :=
  letI := range_perm_dec m b ofs (ofs + n) Cur Readable
  if range_perm m b ofs (ofs + n) Cur Readable then
    some (getN n.toNat ofs (PMap.get b m.mem_contents))
  else none

@[rocq_alias Mem.loadbytes_alloc_unchanged]
theorem loadbytes_alloc_unchanged (m1 : mem) (lo hi : _root_.Int)
    (m2 : mem) (b : block) (ALLOC : alloc m1 lo hi = (m2, b))
    (b' : block) (ofs n : _root_.Int) (VALID : valid_block m1 b') :
    loadbytes m2 b' ofs n = loadbytes m1 b' ofs n := by
  have DIFFERENT : b' ≠ b := by
    intro SAME
    subst b'
    exact fresh_block_alloc m1 lo hi m2 b ALLOC VALID
  by_cases SOURCE_RANGE :
      range_perm m1 b' ofs (ofs + n) Cur Readable
  · have TARGET_RANGE :
        range_perm m2 b' ofs (ofs + n) Cur Readable := by
      intro i LOWER UPPER
      exact perm_alloc_1 m1 lo hi m2 b ALLOC b' i Cur Readable
        (SOURCE_RANGE i LOWER UPPER)
    unfold loadbytes
    rw [if_pos TARGET_RANGE, if_pos SOURCE_RANGE]
    congr 1
    unfold alloc at ALLOC
    injection ALLOC with MEMORY BLOCK
    subst m2
    subst b
    unfold allocContents
    rw [PMap.gso b' m1.nextblock (ZMap.init memval.Undef)
      m1.mem_contents DIFFERENT]
  · have TARGET_NOT_RANGE :
        ¬range_perm m2 b' ofs (ofs + n) Cur Readable := by
      intro TARGET_RANGE
      apply SOURCE_RANGE
      intro i LOWER UPPER
      exact perm_alloc_4 m1 lo hi m2 b ALLOC b' i Cur Readable
        (TARGET_RANGE i LOWER UPPER) DIFFERENT
    unfold loadbytes
    rw [if_neg TARGET_NOT_RANGE, if_neg SOURCE_RANGE]

@[rocq_alias Mem.loadbytes_alloc_same]
theorem loadbytes_alloc_same (m1 : mem) (lo hi : _root_.Int)
    (m2 : mem) (b : block) (ALLOC : alloc m1 lo hi = (m2, b))
    (n ofs : _root_.Int) (bytes : List memval) (byte : memval)
    (LOAD : loadbytes m2 b ofs n = some bytes)
    (IN : byte ∈ bytes) :
    byte = memval.Undef := by
  unfold loadbytes at LOAD
  split at LOAD
  next RANGE =>
    injection LOAD with HBYTES
    subst bytes
    unfold alloc at ALLOC
    injection ALLOC with HM HB
    subst m2
    subst b
    simp only [allocContents, PMap.gss] at IN
    clear RANGE
    generalize n.toNat = count at IN
    induction count generalizing ofs with
    | zero =>
        change byte ∈ [] at IN
        contradiction
    | succ count IH =>
        simp only [getN, ZMap.gi, List.mem_cons] at IN
        rcases IN with rfl | IN
        · rfl
        · exact IH (ofs + 1) IN
  next NORANGE => contradiction

@[rocq_alias Mem.range_perm_loadbytes]
theorem range_perm_loadbytes (m : mem) (b : block)
    (ofs len : _root_.Int)
    (RANGE : range_perm m b ofs (ofs + len) Cur Readable) :
    ∃ bytes, loadbytes m b ofs len = some bytes := by
  refine ⟨getN len.toNat ofs (PMap.get b m.mem_contents), ?_⟩
  unfold loadbytes
  rw [if_pos RANGE]

@[rocq_alias Mem.loadbytes_range_perm]
theorem loadbytes_range_perm (m : mem) (b : block) (ofs len : _root_.Int)
    (bytes : List memval) (LOAD : loadbytes m b ofs len = some bytes) :
    range_perm m b ofs (ofs + len) Cur Readable := by
  unfold loadbytes at LOAD
  split at LOAD
  next HR => exact HR
  next HN => contradiction

@[rocq_alias Mem.loadbytes_load]
theorem loadbytes_load (chunk : memory_chunk) (m : mem) (b : block)
    (ofs : _root_.Int) (bytes : List memval)
    (LOAD : loadbytes m b ofs (size_chunk chunk) = some bytes)
    (ALIGN : align_chunk chunk ∣ ofs) :
    load chunk m b ofs =
      some (decode_val chunk (normalize_mvs chunk m bytes)) := by
  have HR := loadbytes_range_perm m b ofs (size_chunk chunk) bytes LOAD
  unfold loadbytes at LOAD
  rw [if_pos HR] at LOAD
  injection LOAD with HBYTES
  subst bytes
  unfold load
  rw [if_pos ⟨HR, ALIGN⟩]
  simp only [size_chunk_nat]

@[rocq_alias Mem.load_loadbytes]
theorem load_loadbytes (chunk : memory_chunk) (m : mem) (b : block)
    (ofs : _root_.Int) (v : val)
    (LOAD : load chunk m b ofs = some v) :
    ∃ bytes,
      loadbytes m b ofs (size_chunk chunk) = some bytes ∧
      v = decode_val chunk (normalize_mvs chunk m bytes) := by
  have VALID := load_valid_access m chunk b ofs v LOAD
  have RESULT := load_result m chunk b ofs v LOAD
  let bytes :=
    getN (size_chunk_nat chunk) ofs (PMap.get b m.mem_contents)
  refine ⟨bytes, ?_, RESULT⟩
  unfold loadbytes
  rw [if_pos VALID.1]
  rfl

@[rocq_alias Mem.loadbytes_length]
theorem loadbytes_length (m : mem) (b : block) (ofs n : _root_.Int)
    (bytes : List memval) (LOAD : loadbytes m b ofs n = some bytes) :
    bytes.length = n.toNat := by
  unfold loadbytes at LOAD
  split at LOAD
  next HR =>
    injection LOAD with HBYTES
    subst bytes
    exact getN_length (PMap.get b m.mem_contents) n.toNat ofs
  next HN => contradiction

@[rocq_alias Mem.loadbytes_empty]
theorem loadbytes_empty (m : mem) (b : block) (ofs n : _root_.Int)
    (NONPOS : n ≤ 0) : loadbytes m b ofs n = some [] := by
  have HR : range_perm m b ofs (ofs + n) Cur Readable := by
    intro q Hlo Hhi
    omega
  have Hto : n.toNat = 0 := Int.toNat_of_nonpos NONPOS
  unfold loadbytes
  rw [if_pos HR, Hto]
  rfl

@[rocq_alias Mem.getN_concat]
theorem getN_concat (c : ZMap.t memval) (n1 n2 : Nat) (p : _root_.Int) :
    getN (n1 + n2) p c =
      getN n1 p c ++ getN n2 (p + _root_.Int.ofNat n1) c := by
  induction n1 generalizing p with
  | zero => simp [getN]
  | succ n1 IH =>
      simp only [Nat.succ_add, getN, List.cons_append]
      rw [IH]
      congr 2
      congr 1
      simp only [Int.ofNat_eq_natCast, Nat.cast_succ]
      omega

@[rocq_alias Mem.loadbytes_concat]
theorem loadbytes_concat (m : mem) (b : block) (ofs n1 n2 : _root_.Int)
    (bytes1 bytes2 : List memval)
    (LOAD1 : loadbytes m b ofs n1 = some bytes1)
    (LOAD2 : loadbytes m b (ofs + n1) n2 = some bytes2)
    (NONNEG1 : 0 ≤ n1) (NONNEG2 : 0 ≤ n2) :
    loadbytes m b ofs (n1 + n2) = some (bytes1 ++ bytes2) := by
  have HR1 := loadbytes_range_perm m b ofs n1 bytes1 LOAD1
  have HR2 := loadbytes_range_perm m b (ofs + n1) n2 bytes2 LOAD2
  have HRSUM : range_perm m b ofs (ofs + (n1 + n2)) Cur Readable := by
    intro q Hlo Hhi
    by_cases Hmid : q < ofs + n1
    · exact HR1 q Hlo Hmid
    · apply HR2 q
      · omega
      · omega
  have Hto1 : _root_.Int.ofNat n1.toNat = n1 := Int.toNat_of_nonneg NONNEG1
  have Htoadd : (n1 + n2).toNat = n1.toNat + n2.toNat :=
    Int.toNat_add NONNEG1 NONNEG2
  unfold loadbytes at LOAD1 LOAD2 ⊢
  rw [if_pos HR1] at LOAD1
  rw [if_pos HR2] at LOAD2
  rw [if_pos HRSUM]
  injection LOAD1 with HBYTES1
  injection LOAD2 with HBYTES2
  subst bytes1
  subst bytes2
  rw [Htoadd, getN_concat]
  rw [Hto1]

@[rocq_alias Mem.loadbytes_split]
theorem loadbytes_split (m : mem) (b : block)
    (ofs n1 n2 : _root_.Int) (bytes : List memval)
    (LOAD : loadbytes m b ofs (n1 + n2) = some bytes)
    (NONNEG1 : 0 ≤ n1) (NONNEG2 : 0 ≤ n2) :
    ∃ bytes1 bytes2,
      loadbytes m b ofs n1 = some bytes1 ∧
      loadbytes m b (ofs + n1) n2 = some bytes2 ∧
      bytes = bytes1 ++ bytes2 := by
  have RANGE := loadbytes_range_perm m b ofs (n1 + n2) bytes LOAD
  have RANGE1 : range_perm m b ofs (ofs + n1) Cur Readable := by
    intro i LO HI
    exact RANGE i LO (by omega)
  have RANGE2 : range_perm m b (ofs + n1)
      (ofs + n1 + n2) Cur Readable := by
    intro i LO HI
    exact RANGE i (by omega) (by omega)
  rcases range_perm_loadbytes m b ofs n1 RANGE1 with
    ⟨bytes1, LOAD1⟩
  rcases range_perm_loadbytes m b (ofs + n1) n2 RANGE2 with
    ⟨bytes2, LOAD2⟩
  have CONCAT := loadbytes_concat m b ofs n1 n2 bytes1 bytes2
    LOAD1 LOAD2 NONNEG1 NONNEG2
  exact ⟨bytes1, bytes2, LOAD1, LOAD2,
    Option.some.inj (LOAD.symm.trans CONCAT)⟩

@[rocq_alias Mem.load_int64_split]
theorem load_int64_split (m : mem) (b : block)
    (ofs : _root_.Int) (v : val)
    (LOAD : load Mint64 m b ofs = some v)
    (PTR32 : Archi.ptr64 = false) :
    ∃ v1 v2,
      load Mint32 m b ofs = some (if Archi.big_endian then v1 else v2) ∧
      load Mint32 m b (ofs + 4) =
        some (if Archi.big_endian then v2 else v1) ∧
      Val.lessdef v (Val.longofwords v1 v2) := by
  have VALID := load_valid_access m Mint64 b ofs v LOAD
  rcases VALID with ⟨RANGE, ALIGN⟩
  change (8 : _root_.Int) ∣ ofs at ALIGN
  rcases load_loadbytes Mint64 m b ofs v LOAD with
    ⟨bytes, LB, EQ⟩
  change loadbytes m b ofs (4 + 4) = some bytes at LB
  rcases loadbytes_split m b ofs 4 4 bytes LB (by omega) (by omega) with
    ⟨bytes1, bytes2, LB1, LB2, APP⟩
  have ALIGN1 : (4 : _root_.Int) ∣ ofs := by
    apply dvd_trans (b := (8 : _root_.Int))
    · exact ⟨2, rfl⟩
    · exact ALIGN
  have ALIGN2 : (4 : _root_.Int) ∣ ofs + 4 := by
    rcases ALIGN1 with ⟨k, HK⟩
    refine ⟨k + 1, ?_⟩
    omega
  have L1 := loadbytes_load Mint32 m b ofs bytes1 LB1 ALIGN1
  have L2 := loadbytes_load Mint32 m b (ofs + 4) bytes2 LB2 ALIGN2
  let v1 := decode_val Mint32
    (if Archi.big_endian then normalize_mvs Mint32 m bytes1
     else normalize_mvs Mint32 m bytes2)
  let v2 := decode_val Mint32
    (if Archi.big_endian then normalize_mvs Mint32 m bytes2
     else normalize_mvs Mint32 m bytes1)
  refine ⟨v1, v2, ?_, ?_, ?_⟩
  · cases HBE : Archi.big_endian with
    | false =>
        simpa only [v1, v2, HBE, Bool.false_eq_true, if_false] using L1
    | true =>
        simpa only [v1, v2, HBE, if_true] using L1
  · cases HBE : Archi.big_endian with
    | false =>
        simpa only [v1, v2, HBE, Bool.false_eq_true, if_false] using L2
    | true =>
        simpa only [v1, v2, HBE, if_true] using L2
  · rw [EQ, APP]
    have LEN1 := loadbytes_length m b ofs 4 bytes1 LB1
    have LEN2 := loadbytes_length m b (ofs + 4) 4 bytes2 LB2
    change bytes1.length = 4 at LEN1
    change bytes2.length = 4 at LEN2
    have N64 : normalize_mvs Mint64 m (bytes1 ++ bytes2) =
        bytes1 ++ bytes2 := by
      unfold normalize_mvs normalize_check
      rw [PTR32]
      rfl
    rw [N64]
    cases PB : proj_bytes (bytes1 ++ bytes2) with
    | none =>
        have UNDEF : decode_val Mint64 (bytes1 ++ bytes2) = Vundef := by
          unfold decode_val
          rw [PB, PTR32]
          rfl
        rw [UNDEF]
        exact Val.lessdef_undef _
    | some bl =>
        have APPPROJ := proj_bytes_append bytes2 bytes1
        rw [PB] at APPPROJ
        cases PB1 : proj_bytes bytes1 with
        | none =>
            rw [PB1] at APPPROJ
            contradiction
        | some bl1 =>
            cases PB2 : proj_bytes bytes2 with
            | none =>
                rw [PB1, PB2] at APPPROJ
                contradiction
            | some bl2 =>
                have ALL1 : bytes1.all is_byte_mv = true := by
                  rw [inj_proj_bytes bytes1 bl1 PB1]
                  exact inj_bytes_all_bytes' bl1
                have ALL2 : bytes2.all is_byte_mv = true := by
                  rw [inj_proj_bytes bytes2 bl2 PB2]
                  exact inj_bytes_all_bytes' bl2
                have N1 := normalize_mvs_pure Mint32 m bytes1 (Or.inr ALL1)
                have N2 := normalize_mvs_pure Mint32 m bytes2 (Or.inr ALL2)
                simpa only [v1, v2, N1, N2] using
                  decode_val_int64 bytes1 bytes2 LEN1 LEN2 PTR32

@[rocq_alias Mem.addressing_int64_split]
theorem addressing_int64_split (i : Ptrofs.int)
    (PTR32 : Archi.ptr64 = false)
    (DIV8 : (8 : _root_.Int) ∣ Ptrofs.unsigned i) :
    Ptrofs.unsigned
        (Ptrofs.add i (Ptrofs.of_int (Int.repr 4))) =
      Ptrofs.unsigned i + 4 := by
  rw [Ptrofs.add_unsigned]
  have AGREE := Ptrofs.agree32_of_int PTR32 (Int.repr 4)
  unfold Ptrofs.agree32 at AGREE
  rw [AGREE]
  have I4 : Int.unsigned (Int.repr 4) = 4 := by
    apply Int.unsigned_repr
    change 0 ≤ (4 : _root_.Int) ∧ (4 : _root_.Int) ≤ 4294967295
    omega
  rw [I4]
  apply Ptrofs.unsigned_repr
  have DIVMOD : (8 : _root_.Int) ∣ Ptrofs.modulus := by
    rw [Ptrofs.modulus_eq32 PTR32]
    exact ⟨536870912, by decide⟩
  have BOUND := Coqlib.Zdivide_interval
    (Ptrofs.unsigned i) Ptrofs.modulus 8 (by omega)
      (Ptrofs.unsigned_range i) DIV8 DIVMOD
  constructor
  · omega
  · change Ptrofs.unsigned i + 4 ≤ Ptrofs.modulus - 1
    omega

@[rocq_alias Mem.loadv_int64_split]
theorem loadv_int64_split (m : mem) (a v : val)
    (LOAD : loadv Mint64 m a = some v)
    (PTR32 : Archi.ptr64 = false) :
    ∃ v1 v2,
      loadv Mint32 m a = some (if Archi.big_endian then v1 else v2) ∧
      loadv Mint32 m (Val.add a (Vint (Int.repr 4))) =
        some (if Archi.big_endian then v2 else v1) ∧
      Val.lessdef v (Val.longofwords v1 v2) := by
  cases a with
  | Vundef =>
      simp only [loadv, to_ptr] at LOAD
      contradiction
  | Vint n =>
      have ARCH64 : Archi.ptr64 = true := by
        unfold Archi.ptr64
        rfl
      unfold loadv to_ptr at LOAD
      rw [ARCH64] at LOAD
      contradiction
  | Vlong n =>
      unfold loadv to_ptr at LOAD
      rw [PTR32] at LOAD
      contradiction
  | Vfloat f =>
      simp only [loadv, to_ptr] at LOAD
      contradiction
  | Vsingle f =>
      simp only [loadv, to_ptr] at LOAD
      contradiction
  | Vptr b i =>
      change load Mint64 m b (Ptrofs.unsigned i) = some v at LOAD
      rcases load_int64_split m b (Ptrofs.unsigned i) v LOAD PTR32 with
        ⟨v1, v2, L1, L2, LESS⟩
      have VALID := load_valid_access m Mint64 b (Ptrofs.unsigned i) v LOAD
      have DIV8 : (8 : _root_.Int) ∣ Ptrofs.unsigned i := VALID.2
      have NV := addressing_int64_split i PTR32 DIV8
      refine ⟨v1, v2, ?_, ?_, LESS⟩
      · exact L1
      · unfold Val.add
        rw [PTR32]
        change load Mint32 m b
            (Ptrofs.unsigned (Ptrofs.add i (Ptrofs.of_int (Int.repr 4)))) =
          some (if Archi.big_endian then v2 else v1)
        rw [NV]
        exact L2

@[rocq_alias Mem.nextblock_capture]
theorem nextblock_capture {m1 m2 : mem} {b : block} {addr : _root_.Int}
    (CAPTURE : capture m1 b addr m2) :
    m2.nextblock = m1.nextblock := by
  cases CAPTURE with
  | capture_intro _ _ _ NEXTBLOCK _ _ => exact NEXTBLOCK.symm

@[rocq_alias Mem.loadbytes_capture_unchanged]
theorem loadbytes_capture_unchanged {m1 m2 : mem} {b : block}
    {addr : _root_.Int} (CAPTURE : capture m1 b addr m2)
    (b1 : block) (ofs1 n : _root_.Int) :
    loadbytes m2 b1 ofs1 n = loadbytes m1 b1 ofs1 n := by
  cases CAPTURE with
  | capture_intro _ CONTENTS ACCESS _ _ _ =>
      unfold loadbytes range_perm perm
      by_cases H1 : ∀ ofs, ofs1 ≤ ofs → ofs < ofs1 + n →
          perm_order' (PMap.get b1 m1.mem_access ofs Cur) Readable
      · have H2 : ∀ ofs, ofs1 ≤ ofs → ofs < ofs1 + n →
            perm_order' (PMap.get b1 m2.mem_access ofs Cur) Readable := by
          intro ofs Hlo Hhi
          simpa only [← ACCESS] using H1 ofs Hlo Hhi
        simp only [if_pos H1, if_pos H2, CONTENTS]
      · have H2 : ¬ ∀ ofs, ofs1 ≤ ofs → ofs < ofs1 + n →
            perm_order' (PMap.get b1 m2.mem_access ofs Cur) Readable := by
          intro HH
          apply H1
          intro ofs Hlo Hhi
          simpa only [ACCESS] using HH ofs Hlo Hhi
        simp only [if_neg H1, if_neg H2]

@[rocq_alias Mem.concrete_other]
theorem concrete_other {m1 m2 : mem} {b : block} {addr : _root_.Int}
    (CAPTURE : capture m1 b addr m2) (blk : block) (H : blk ≠ b) :
    PTree.get blk m1.mem_concrete = PTree.get blk m2.mem_concrete := by
  cases CAPTURE with
  | capture_intro _ _ _ _ CAPTURED PREVADDR =>
      cases Hget : PTree.get b m1.mem_concrete with
      | none =>
          rw [CAPTURED Hget, PTree.gso blk b addr m1.mem_concrete H]
      | some previous_addr =>
          exact congrArg (PTree.get blk) (PREVADDR previous_addr Hget).2

@[rocq_alias Mem.loadbytes_no_perm]
def loadbytes_no_perm (m : mem) (b : block) (ofs n : _root_.Int) : List memval :=
  getN n.toNat ofs (PMap.get b m.mem_contents)

@[rocq_alias Mem.setN]
def setN : List memval → _root_.Int → ZMap.t memval → ZMap.t memval
  | [], _, c => c
  | v :: vl, p, c => setN vl (p + 1) (ZMap.set p v c)

@[rocq_alias Mem.setN_default]
theorem setN_default (vl : List memval) (p : _root_.Int) (c : ZMap.t memval) :
    (setN vl p c).1 = c.1 := by
  induction vl generalizing p c with
  | nil => rfl
  | cons v vl ih =>
      simp only [setN]
      rw [ih]
      rfl

@[rocq_alias Mem.setN_other]
theorem setN_other (vl : List memval) (c : ZMap.t memval)
    (p q : _root_.Int)
    (H : ∀ r, p ≤ r ∧ r < p + _root_.Int.ofNat vl.length → r ≠ q) :
    ZMap.get q (setN vl p c) = ZMap.get q c := by
  induction vl generalizing p c with
  | nil => rfl
  | cons a vl IH =>
      simp only [setN]
      calc
        ZMap.get q (setN vl (p + 1) (ZMap.set p a c)) =
            ZMap.get q (ZMap.set p a c) := by
          apply IH
          intro r RANGE
          apply H r
          simp only [List.length_cons, Nat.cast_succ,
            Int.ofNat_eq_natCast] at RANGE ⊢
          omega
        _ = ZMap.get q c := by
          apply ZMap.gso
          exact Ne.symm (H p (by
            simp only [List.length_cons, Nat.cast_succ,
              Int.ofNat_eq_natCast]
            omega))

@[rocq_alias Mem.setN_outside]
theorem setN_outside (vl : List memval) (c : ZMap.t memval)
    (p q : _root_.Int)
    (H : q < p ∨ q ≥ p + _root_.Int.ofNat vl.length) :
    ZMap.get q (setN vl p c) = ZMap.get q c := by
  induction vl generalizing p c with
  | nil => rfl
  | cons v vl ih =>
      simp only [setN]
      rw [ih]
      · apply ZMap.gso
        simp only [List.length_cons, Int.ofNat_eq_natCast, Nat.cast_add,
          Nat.cast_one] at H
        omega
      · simp only [List.length_cons, Int.ofNat_eq_natCast, Nat.cast_add,
          Nat.cast_one] at H ⊢
        omega

@[rocq_alias Mem.getN_setN_same]
theorem getN_setN_same (vl : List memval) (p : _root_.Int)
    (c : ZMap.t memval) :
    getN vl.length p (setN vl p c) = vl := by
  induction vl generalizing p c with
  | nil => rfl
  | cons v vl ih =>
      simp only [List.length_cons, getN, setN]
      have Hhead := setN_outside vl (ZMap.set p v c) (p + 1) p
        (Or.inl (by omega))
      rw [Hhead, ZMap.gss, ih]

@[rocq_alias Mem.getN_exten]
theorem getN_exten (c1 c2 : ZMap.t memval) (n : Nat)
    (p : _root_.Int)
    (H : ∀ i, p ≤ i ∧ i < p + _root_.Int.ofNat n →
      ZMap.get i c1 = ZMap.get i c2) :
    getN n p c1 = getN n p c2 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      simp only [getN, List.cons.injEq]
      constructor
      · apply H
        simp only [Nat.cast_succ, Int.ofNat_eq_natCast]
        omega
      · apply ih
        intro i RANGE
        apply H i
        simp only [Nat.cast_succ, Int.ofNat_eq_natCast] at RANGE ⊢
        omega

@[rocq_alias Mem.getN_setN_outside]
theorem getN_setN_outside (vl : List memval) (q : _root_.Int)
    (c : ZMap.t memval) (n : Nat) (p : _root_.Int)
    (H : p + _root_.Int.ofNat n ≤ q ∨
      q + _root_.Int.ofNat vl.length ≤ p) :
    getN n p (setN vl q c) = getN n p c := by
  apply getN_exten
  intro i RANGE
  apply setN_outside
  rcases H with H | H
  · left
    omega
  · right
    omega

@[rocq_alias Mem.getN_setN_disjoint]
theorem getN_setN_disjoint (vl : List memval) (q : _root_.Int)
    (c : ZMap.t memval) (n : Nat) (p : _root_.Int)
    (DISJOINT : Intv.disjoint
      (p, p + _root_.Int.ofNat n)
      (q, q + _root_.Int.ofNat vl.length)) :
    getN n p (setN vl q c) = getN n p c := by
  apply getN_exten
  intro i READ_RANGE
  apply setN_other
  intro r STORED_RANGE SAME
  subst r
  exact False.elim (DISJOINT i READ_RANGE STORED_RANGE)

def storeContents (m : mem) (b : block) (ofs : _root_.Int) (bytes : List memval) :
    PMap.t (ZMap.t memval) :=
  PMap.set b (setN bytes ofs (PMap.get b m.mem_contents)) m.mem_contents

theorem storeContents_default (m : mem) (b : block) (ofs : _root_.Int)
    (bytes : List memval) (b' : block) :
    (PMap.get b' (storeContents m b ofs bytes)).1 = memval.Undef := by
  by_cases H : b' = b
  · subst b'
    unfold storeContents
    rw [PMap.gss, setN_default]
    exact m.contents_default b
  · unfold storeContents
    rw [PMap.gso b' b _ m.mem_contents H]
    exact m.contents_default b'

def storeMem (m : mem) (b : block) (ofs : _root_.Int) (bytes : List memval) : mem where
  mem_contents := storeContents m b ofs bytes
  mem_access := m.mem_access
  mem_concrete := m.mem_concrete
  nextblock := m.nextblock
  access_max := m.access_max
  nextblock_noaccess := m.nextblock_noaccess
  contents_default := storeContents_default m b ofs bytes
  nextblocks_logical := m.nextblocks_logical
  valid_address_bounded := m.valid_address_bounded
  no_concrete_overlap := m.no_concrete_overlap
  concrete_align := m.concrete_align
  weak_valid_address_range := m.weak_valid_address_range

@[rocq_alias Mem.store]
noncomputable def store (chunk : memory_chunk) (m : mem) (b : block)
    (ofs : _root_.Int) (v : val) : Option mem :=
  letI := valid_access_dec m chunk b ofs Writable
  if valid_access m chunk b ofs Writable then
    some (storeMem m b ofs (encode_val chunk v))
  else none

@[rocq_alias Mem.concrete_store]
theorem concrete_store (chunk : memory_chunk) (m₁ m₂ : mem)
    (b : block) (ofs : _root_.Int) (v : val)
    (STORE : store chunk m₁ b ofs v = some m₂) :
    m₁.mem_concrete = m₂.mem_concrete := by
  unfold store at STORE
  split at STORE
  · simp only [Option.some.injEq] at STORE
    subst m₂
    rfl
  · contradiction

@[rocq_alias Mem.valid_access_store]
noncomputable def valid_access_store (m1 : mem) (chunk : memory_chunk)
    (b : block) (ofs : _root_.Int) (v : val)
    (VALID : valid_access m1 chunk b ofs Writable) :
    {m2 : mem // store chunk m1 b ofs v = some m2} := by
  refine ⟨storeMem m1 b ofs (encode_val chunk v), ?_⟩
  unfold store
  split
  · rfl
  · contradiction

@[rocq_alias Mem.store_access]
theorem store_access (chunk : memory_chunk) (m1 : mem) (b : block)
    (ofs : _root_.Int) (v : val) (m2 : mem)
    (STORE : store chunk m1 b ofs v = some m2) :
    m2.mem_access = m1.mem_access := by
  unfold store at STORE
  split at STORE
  · simp only [Option.some.injEq] at STORE
    subst m2
    rfl
  · contradiction

@[rocq_alias Mem.store_mem_contents]
theorem store_mem_contents (chunk : memory_chunk) (m1 : mem)
    (b : block) (ofs : _root_.Int) (v : val) (m2 : mem)
    (STORE : store chunk m1 b ofs v = some m2) :
    m2.mem_contents =
      PMap.set b
        (setN (encode_val chunk v) ofs (PMap.get b m1.mem_contents))
        m1.mem_contents := by
  unfold store at STORE
  split at STORE
  · simp only [Option.some.injEq] at STORE
    subst m2
    rfl
  · contradiction

@[rocq_alias Mem.nextblock_store]
theorem nextblock_store (chunk : memory_chunk) (m1 : mem) (b : block)
    (ofs : _root_.Int) (v : val) (m2 : mem)
    (STORE : store chunk m1 b ofs v = some m2) :
    m2.nextblock = m1.nextblock := by
  unfold store at STORE
  split at STORE
  · simp only [Option.some.injEq] at STORE
    subst m2
    rfl
  · contradiction

@[rocq_alias Mem.store_valid_block_1]
theorem store_valid_block_1 (chunk : memory_chunk) (m1 : mem) (b : block)
    (ofs : _root_.Int) (v : val) (m2 : mem)
    (STORE : store chunk m1 b ofs v = some m2) (b' : block)
    (VALID : valid_block m1 b') : valid_block m2 b' := by
  unfold valid_block at VALID ⊢
  rw [nextblock_store chunk m1 b ofs v m2 STORE]
  exact VALID

@[rocq_alias Mem.store_valid_block_2]
theorem store_valid_block_2 (chunk : memory_chunk) (m1 : mem) (b : block)
    (ofs : _root_.Int) (v : val) (m2 : mem)
    (STORE : store chunk m1 b ofs v = some m2) (b' : block)
    (VALID : valid_block m2 b') : valid_block m1 b' := by
  unfold valid_block at VALID ⊢
  rw [nextblock_store chunk m1 b ofs v m2 STORE] at VALID
  exact VALID

@[rocq_alias Mem.perm_store_1]
theorem perm_store_1 (chunk : memory_chunk) (m1 : mem) (b : block)
    (ofs : _root_.Int) (v : val) (m2 : mem)
    (STORE : store chunk m1 b ofs v = some m2)
    (b' : block) (ofs' : _root_.Int) (k : perm_kind) (p : permission)
    (PERM : perm m1 b' ofs' k p) : perm m2 b' ofs' k p := by
  unfold perm at PERM ⊢
  rw [store_access chunk m1 b ofs v m2 STORE]
  exact PERM

@[rocq_alias Mem.perm_store_2]
theorem perm_store_2 (chunk : memory_chunk) (m1 : mem) (b : block)
    (ofs : _root_.Int) (v : val) (m2 : mem)
    (STORE : store chunk m1 b ofs v = some m2)
    (b' : block) (ofs' : _root_.Int) (k : perm_kind) (p : permission)
    (PERM : perm m2 b' ofs' k p) : perm m1 b' ofs' k p := by
  unfold perm at PERM ⊢
  rw [store_access chunk m1 b ofs v m2 STORE] at PERM
  exact PERM

@[rocq_alias Mem.store_valid_access_1]
theorem store_valid_access_1 (chunk : memory_chunk) (m1 : mem)
    (b : block) (ofs : _root_.Int) (v : val) (m2 : mem)
    (STORE : store chunk m1 b ofs v = some m2)
    (chunk' : memory_chunk) (b' : block) (ofs' : _root_.Int)
    (p : permission) (VALID : valid_access m1 chunk' b' ofs' p) :
    valid_access m2 chunk' b' ofs' p := by
  rcases VALID with ⟨PERM, ALIGN⟩
  refine ⟨?_, ALIGN⟩
  intro i LO HI
  exact perm_store_1 chunk m1 b ofs v m2 STORE b' i Cur p
    (PERM i LO HI)

@[rocq_alias Mem.store_valid_access_2]
theorem store_valid_access_2 (chunk : memory_chunk) (m1 : mem)
    (b : block) (ofs : _root_.Int) (v : val) (m2 : mem)
    (STORE : store chunk m1 b ofs v = some m2)
    (chunk' : memory_chunk) (b' : block) (ofs' : _root_.Int)
    (p : permission) (VALID : valid_access m2 chunk' b' ofs' p) :
    valid_access m1 chunk' b' ofs' p := by
  rcases VALID with ⟨PERM, ALIGN⟩
  refine ⟨?_, ALIGN⟩
  intro i LO HI
  exact perm_store_2 chunk m1 b ofs v m2 STORE b' i Cur p
    (PERM i LO HI)

@[rocq_alias Mem.store_valid_access_3]
theorem store_valid_access_3 (chunk : memory_chunk) (m1 : mem)
    (b : block) (ofs : _root_.Int) (v : val) (m2 : mem)
    (STORE : store chunk m1 b ofs v = some m2) :
    valid_access m1 chunk b ofs Writable := by
  unfold store at STORE
  split at STORE
  next HVALID => exact HVALID
  next HINVALID => contradiction

@[rocq_alias Mem.loadbytes_store_same]
theorem loadbytes_store_same (chunk : memory_chunk) (m1 : mem) (b : block)
    (ofs : _root_.Int) (v : val) (m2 : mem)
    (STORE : store chunk m1 b ofs v = some m2) :
    loadbytes m2 b ofs (size_chunk chunk) = some (encode_val chunk v) := by
  have HVALID : valid_access m1 chunk b ofs Writable := by
    unfold store at STORE
    split at STORE
    next H => exact H
    next H => contradiction
  have HR : range_perm m2 b ofs (ofs + size_chunk chunk) Cur Readable := by
    intro q Hlo Hhi
    apply perm_implies m2 b q Cur Writable Readable
    · exact perm_store_1 chunk m1 b ofs v m2 STORE b q Cur Writable
        (HVALID.1 q Hlo Hhi)
    · exact perm_W_R
  have HCONT := congrArg
    (fun om : Option mem => Option.map (fun mm => mm.mem_contents) om) STORE
  unfold store at HCONT
  rw [if_pos HVALID] at HCONT
  simp only [Option.map_some, Option.some.injEq] at HCONT
  unfold loadbytes
  rw [if_pos HR]
  rw [← HCONT]
  unfold storeMem storeContents
  rw [PMap.gss]
  have HLEN : (size_chunk chunk).toNat = (encode_val chunk v).length := by
    rw [encode_val_length]
    rfl
  rw [HLEN, getN_setN_same]

@[rocq_alias Mem.store_pure_memval_check]
theorem store_pure_memval_check (chunk : memory_chunk) (m1 : mem)
    (b : block) (ofs : _root_.Int) (v : val) (m2 : mem)
    (STORE : store chunk m1 b ofs v = some m2)
    (bytes : List memval)
    (LOAD : loadbytes m2 b ofs (size_chunk chunk) = some bytes) :
    change_check chunk bytes = false := by
  have CANONICAL := loadbytes_store_same chunk m1 b ofs v m2 STORE
  have BYTES : bytes = encode_val chunk v :=
    Option.some.inj (LOAD.symm.trans CANONICAL)
  subst bytes
  exact encode_val_change_check_false chunk v

@[rocq_alias Mem.loadbytes_store_other]
theorem loadbytes_store_other (chunk : memory_chunk) (m1 : mem)
    (b : block) (ofs : _root_.Int) (v : val) (m2 : mem)
    (STORE : store chunk m1 b ofs v = some m2)
    (b' : block) (ofs' n : _root_.Int)
    (OTHER : b' ≠ b ∨ n ≤ 0 ∨ ofs' + n ≤ ofs ∨
      ofs + size_chunk chunk ≤ ofs') :
    loadbytes m2 b' ofs' n = loadbytes m1 b' ofs' n := by
  by_cases NONPOS : n ≤ 0
  · rw [loadbytes_empty m2 b' ofs' n NONPOS,
      loadbytes_empty m1 b' ofs' n NONPOS]
  · have POS : 0 < n := lt_of_not_ge NONPOS
    by_cases SOURCE_RANGE :
        range_perm m1 b' ofs' (ofs' + n) Cur Readable
    · have TARGET_RANGE :
          range_perm m2 b' ofs' (ofs' + n) Cur Readable := by
        intro i LOWER UPPER
        exact perm_store_1 chunk m1 b ofs v m2 STORE
          b' i Cur Readable (SOURCE_RANGE i LOWER UPPER)
      unfold loadbytes
      rw [if_pos TARGET_RANGE, if_pos SOURCE_RANGE]
      congr 1
      rw [store_mem_contents chunk m1 b ofs v m2 STORE]
      by_cases SAME_BLOCK : b' = b
      · subst b'
        rw [PMap.gss]
        apply getN_setN_outside
        have CAST : _root_.Int.ofNat n.toNat = n :=
          _root_.Int.toNat_of_nonneg (le_of_lt POS)
        rw [CAST, encode_val_length, ← size_chunk_conv]
        rcases OTHER with DIFFERENT | NONPOS' | BEFORE | AFTER
        · exact False.elim (DIFFERENT rfl)
        · exact False.elim (NONPOS NONPOS')
        · exact Or.inl BEFORE
        · exact Or.inr AFTER
      · rw [PMap.gso b' b _ m1.mem_contents SAME_BLOCK]
    · have TARGET_NOT_RANGE :
          ¬range_perm m2 b' ofs' (ofs' + n) Cur Readable := by
        intro TARGET_RANGE
        apply SOURCE_RANGE
        intro i LOWER UPPER
        exact perm_store_2 chunk m1 b ofs v m2 STORE
          b' i Cur Readable (TARGET_RANGE i LOWER UPPER)
      unfold loadbytes
      rw [if_neg TARGET_NOT_RANGE, if_neg SOURCE_RANGE]

private theorem decode_encode_val_same (v : val) (chunk : memory_chunk) :
    decode_val chunk (encode_val chunk v) = Val.load_result chunk v := by
  have H := decode_encode_val_general v chunk chunk
  cases v <;> cases chunk <;>
    simpa [decode_encode_val, Val.load_result, Archi.ptr64] using H

private theorem normalize_encode_val_of_ne_many64 (chunk : memory_chunk)
    (m : mem) (v : val) (HCHUNK : chunk ≠ Many64) :
    normalize_mvs chunk m (encode_val chunk v) = encode_val chunk v := by
  cases chunk with
  | Mint8signed =>
      exact chunk_normalize_mvs Mint8signed m (encode_val Mint8signed v)
        (by simp)
  | Mint8unsigned =>
      exact chunk_normalize_mvs Mint8unsigned m (encode_val Mint8unsigned v)
        (by simp)
  | Mint16signed =>
      exact chunk_normalize_mvs Mint16signed m (encode_val Mint16signed v)
        (by simp)
  | Mint16unsigned =>
      exact chunk_normalize_mvs Mint16unsigned m (encode_val Mint16unsigned v)
        (by simp)
  | Mint32 =>
      exact chunk_normalize_mvs64 Mint32 m (encode_val Mint32 v)
        (by simp [Archi.ptr64]) (by simp)
  | Mint64 =>
      apply normalize_mvs_pure
      cases v with
      | Vundef =>
          simp [encode_val, is_mixed_mvs, is_ptrlike_mv, is_intptr_mv,
            is_ptr_mv, is_byte_mv]
      | Vint i =>
          simp [encode_val, is_mixed_mvs, is_ptrlike_mv, is_intptr_mv,
            is_ptr_mv, is_byte_mv]
      | Vlong i =>
          simp [encode_val, is_mixed_mvs, is_ptrlike_mv, is_intptr_mv,
            is_ptr_mv, is_byte_mv, inj_bytes]
      | Vfloat f =>
          simp [encode_val, is_mixed_mvs, is_ptrlike_mv, is_intptr_mv,
            is_ptr_mv, is_byte_mv]
      | Vsingle f =>
          simp [encode_val, is_mixed_mvs, is_ptrlike_mv, is_intptr_mv,
            is_ptr_mv, is_byte_mv]
      | Vptr b ofs =>
          simp [encode_val, is_mixed_mvs, is_ptrlike_mv, is_intptr_mv,
            is_ptr_mv, is_byte_mv, inj_value, inj_value_rec,
            size_quantity_nat, Archi.ptr64]
  | Mfloat32 =>
      exact chunk_normalize_mvs Mfloat32 m (encode_val Mfloat32 v)
        (by simp)
  | Mfloat64 =>
      exact chunk_normalize_mvs Mfloat64 m (encode_val Mfloat64 v)
        (by simp)
  | Many32 =>
      exact chunk_normalize_mvs64 Many32 m (encode_val Many32 v)
        (by simp [Archi.ptr64]) (by simp)
  | Many64 => contradiction

private theorem map_decodeNormalizeMv_vlong (m : mem) (i : int64) :
    List.map (decodeNormalizeMv m) (inj_value Q64 (Vlong i)) =
      encode_val Mint64 (Vlong i) := by
  simp [inj_value, size_quantity_nat, inj_value_rec, decodeNormalizeMv,
    to_int, val2chunk, encode_val, rev_if_be_mv, Archi.big_endian,
    encode_int, rev_if_be, bytes_of_int, inj_bytes]

private theorem decode_normalize_encode_many64 (m : mem) (v : val) :
    decode_val Many64 (normalize_mvs Many64 m (encode_val Many64 v)) =
      Val.load_result Many64 v := by
  cases v with
  | Vundef =>
      have HNORM := normalize_mvs_pure Many64 m
        (encode_val Many64 Vundef) (Or.inl (by
          simp [encode_val, is_mixed_mvs, is_ptrlike_mv, is_intptr_mv,
            is_ptr_mv, is_byte_mv, inj_value, inj_value_rec,
            size_quantity_nat]))
      rw [HNORM]
      exact decode_encode_val_same Vundef Many64
  | Vint i =>
      have HNORM := normalize_mvs_pure Many64 m
        (encode_val Many64 (Vint i)) (Or.inl (by
          simp [encode_val, is_mixed_mvs, is_ptrlike_mv, is_intptr_mv,
            is_ptr_mv, is_byte_mv, inj_value, inj_value_rec,
            size_quantity_nat, Archi.ptr64]))
      rw [HNORM]
      exact decode_encode_val_same (Vint i) Many64
  | Vlong i =>
      have HMIXED : is_mixed_mvs (encode_val Many64 (Vlong i)) = true := by
        simp [encode_val, is_mixed_mvs, is_ptrlike_mv, is_intptr_mv,
          is_ptr_mv, is_byte_mv, inj_value, inj_value_rec,
          size_quantity_nat, Archi.ptr64]
      unfold normalize_mvs normalize_check
      rw [HMIXED]
      simp only [Archi.ptr64, Bool.true_and, if_true, encode_val]
      rw [map_decodeNormalizeMv_vlong]
      simpa [encode_val, decode_val, proj_inj_bytes, Val.load_result] using
        decode_encode_int_8 i
  | Vfloat f =>
      have HNORM := normalize_mvs_pure Many64 m
        (encode_val Many64 (Vfloat f)) (Or.inl (by
          simp [encode_val, is_mixed_mvs, is_ptrlike_mv, is_intptr_mv,
            is_ptr_mv, is_byte_mv, inj_value, inj_value_rec,
            size_quantity_nat]))
      rw [HNORM]
      exact decode_encode_val_same (Vfloat f) Many64
  | Vsingle f =>
      have HNORM := normalize_mvs_pure Many64 m
        (encode_val Many64 (Vsingle f)) (Or.inl (by
          simp [encode_val, is_mixed_mvs, is_ptrlike_mv, is_intptr_mv,
            is_ptr_mv, is_byte_mv, inj_value, inj_value_rec,
            size_quantity_nat]))
      rw [HNORM]
      exact decode_encode_val_same (Vsingle f) Many64
  | Vptr b ofs =>
      have HNORM := normalize_mvs_pure Many64 m
        (encode_val Many64 (Vptr b ofs)) (Or.inl (by
          simp [encode_val, is_mixed_mvs, is_ptrlike_mv, is_intptr_mv,
            is_ptr_mv, is_byte_mv, inj_value, inj_value_rec,
            size_quantity_nat, Archi.ptr64]))
      rw [HNORM]
      exact decode_encode_val_same (Vptr b ofs) Many64

private theorem decode_normalize_encode_same (chunk : memory_chunk)
    (m : mem) (v : val) :
    decode_val chunk (normalize_mvs chunk m (encode_val chunk v)) =
      Val.load_result chunk v := by
  by_cases HCHUNK : chunk = Many64
  · subst chunk
    exact decode_normalize_encode_many64 m v
  · rw [normalize_encode_val_of_ne_many64 chunk m v HCHUNK]
    exact decode_encode_val_same v chunk

@[rocq_alias Mem.load_store_same]
theorem load_store_same (chunk : memory_chunk) (m1 : mem) (b : block)
    (ofs : _root_.Int) (v : val) (m2 : mem)
    (STORE : store chunk m1 b ofs v = some m2) :
    load chunk m2 b ofs = some (Val.load_result chunk v) := by
  have LOADBYTES := loadbytes_store_same chunk m1 b ofs v m2 STORE
  have HVALID := store_valid_access_3 chunk m1 b ofs v m2 STORE
  have LOAD := loadbytes_load chunk m2 b ofs (encode_val chunk v)
    LOADBYTES HVALID.2
  rw [LOAD]
  exact congrArg some (decode_normalize_encode_same chunk m2 v)

@[rocq_alias Mem.load_store_similar_2]
theorem load_store_similar_2 (chunk : memory_chunk) (m1 : mem) (b : block)
    (ofs : _root_.Int) (v : val) (m2 : mem)
    (STORE : store chunk m1 b ofs v = some m2)
    (chunk' : memory_chunk)
    (SIZE : size_chunk chunk' = size_chunk chunk)
    (ALIGN : align_chunk chunk' ≤ align_chunk chunk)
    (TYPE : type_of_chunk chunk' = type_of_chunk chunk) :
    load chunk' m2 b ofs = some (Val.load_result chunk' v) := by
  cases chunk <;> cases chunk' <;>
    simp only [size_chunk, type_of_chunk] at SIZE TYPE <;>
    try contradiction
  all_goals first
    | exact load_store_same _ _ _ _ _ _ STORE
    | {
        apply load_store_same
        unfold store at STORE ⊢
        simp only [valid_access, size_chunk, align_chunk] at STORE ⊢
        simp only [encode_val_int8_signed_unsigned,
          encode_val_int16_signed_unsigned] at STORE ⊢
        exact STORE
      }

@[rocq_alias Mem.load_store_other]
theorem load_store_other (chunk : memory_chunk) (m1 : mem) (b : block)
    (ofs : _root_.Int) (v : val) (m2 : mem)
    (STORE : store chunk m1 b ofs v = some m2)
    (chunk' : memory_chunk) (b' : block) (ofs' : _root_.Int)
    (OTHER : b' ≠ b ∨ ofs' + size_chunk chunk' ≤ ofs ∨
      ofs + size_chunk chunk ≤ ofs') :
    load chunk' m2 b' ofs' = load chunk' m1 b' ofs' := by
  by_cases VALID1 : valid_access m1 chunk' b' ofs' Readable
  · have VALID2 : valid_access m2 chunk' b' ofs' Readable :=
      store_valid_access_1 chunk m1 b ofs v m2 STORE
        chunk' b' ofs' Readable VALID1
    unfold load
    rw [if_pos VALID2, if_pos VALID1]
    have SLICES :
        getN (size_chunk_nat chunk') ofs' (PMap.get b' m2.mem_contents) =
          getN (size_chunk_nat chunk') ofs' (PMap.get b' m1.mem_contents) := by
      rw [store_mem_contents chunk m1 b ofs v m2 STORE]
      rw [PMap.gsspec]
      split
      next BLOCK =>
        subst b'
        apply getN_setN_outside
        rcases OTHER with CONTRA | BEFORE | AFTER
        · exact False.elim (CONTRA rfl)
        · left
          simpa only [← size_chunk_conv] using BEFORE
        · right
          simpa only [encode_val_length, ← size_chunk_conv] using AFTER
      next _ => rfl
    rw [SLICES]
    rw [normalize_mvs_same_concrete m2 m1 chunk'
      (getN (size_chunk_nat chunk') ofs' (PMap.get b' m1.mem_contents))
      (concrete_store chunk m1 m2 b ofs v STORE).symm]
  · have VALID2 : ¬ valid_access m2 chunk' b' ofs' Readable := by
      intro HVALID
      exact VALID1 (store_valid_access_2 chunk m1 b ofs v m2 STORE
        chunk' b' ofs' Readable HVALID)
    unfold load
    rw [if_neg VALID2, if_neg VALID1]

@[rocq_alias Mem.store_similar_chunks]
theorem store_similar_chunks (chunk1 chunk2 : memory_chunk)
    (v1 v2 : val) (m : mem) (b : block) (ofs : _root_.Int)
    (ENC : encode_val chunk1 v1 = encode_val chunk2 v2)
    (ALIGN : align_chunk chunk1 = align_chunk chunk2) :
    store chunk1 m b ofs v1 = store chunk2 m b ofs v2 := by
  have SIZE : size_chunk chunk1 = size_chunk chunk2 := by
    rw [size_chunk_conv chunk1, size_chunk_conv chunk2]
    congr 1
    rw [← encode_val_length chunk1 v1, ← encode_val_length chunk2 v2, ENC]
  have VALID :
      valid_access m chunk1 b ofs Writable ↔
        valid_access m chunk2 b ofs Writable := by
    simp only [valid_access]
    rw [SIZE, ALIGN]
  unfold store
  by_cases H : valid_access m chunk1 b ofs Writable
  · rw [if_pos H, if_pos (VALID.mp H)]
    congr 1
    unfold storeMem
    simp only [ENC]
  · rw [if_neg H, if_neg (mt VALID.mpr H)]

@[rocq_alias Mem.store_signed_unsigned_8]
theorem store_signed_unsigned_8 (m : mem) (b : block)
    (ofs : _root_.Int) (v : val) :
    store Mint8signed m b ofs v = store Mint8unsigned m b ofs v := by
  apply store_similar_chunks
  · exact encode_val_int8_signed_unsigned v
  · rfl

@[rocq_alias Mem.store_signed_unsigned_16]
theorem store_signed_unsigned_16 (m : mem) (b : block)
    (ofs : _root_.Int) (v : val) :
    store Mint16signed m b ofs v = store Mint16unsigned m b ofs v := by
  apply store_similar_chunks
  · exact encode_val_int16_signed_unsigned v
  · rfl

@[rocq_alias Mem.storev]
noncomputable def storev (chunk : memory_chunk) (m : mem) (addr v : val) : Option mem :=
  match addr with
  | Vptr b ofs => store chunk m b (Ptrofs.unsigned ofs) v
  | Vint n =>
      if !Archi.ptr64 then
        (denormalize (Int.unsigned n) m).bind (fun p => store chunk m p.1 p.2 v)
      else none
  | Vlong n =>
      if Archi.ptr64 then
        (denormalize (Int64.unsigned n) m).bind (fun p => store chunk m p.1 p.2 v)
      else none
  | _ => none

@[rocq_alias Mem.storev_concrete]
theorem storev_concrete (chunk : memory_chunk) (m : mem) (addr v : val) (m' : mem)
    (STORE : storev chunk m addr v = some m') :
    m.mem_concrete = m'.mem_concrete := by
  cases addr <;> simp only [storev] at STORE
  case Vptr b ofs =>
    exact concrete_store chunk m m' b (Ptrofs.unsigned ofs) v STORE
  case Vint n =>
    split at STORE
    next _ =>
      cases HDEN : denormalize (Int.unsigned n) m with
      | none => simp [HDEN] at STORE
      | some p =>
          simp only [HDEN, Option.bind_some] at STORE
          exact concrete_store chunk m m' p.1 p.2 v STORE
    next _ => contradiction
  case Vlong n =>
    split at STORE
    next _ =>
      cases HDEN : denormalize (Int64.unsigned n) m with
      | none => simp [HDEN] at STORE
      | some p =>
          simp only [HDEN, Option.bind_some] at STORE
          exact concrete_store chunk m m' p.1 p.2 v STORE
    next _ => contradiction
  all_goals simp at STORE

@[rocq_alias Mem.storebytes]
noncomputable def storebytes (m : mem) (b : block) (ofs : _root_.Int)
    (bytes : List memval) : Option mem :=
  let hi := ofs + Int.ofNat bytes.length
  letI := range_perm_dec m b ofs hi Cur Writable
  if range_perm m b ofs hi Cur Writable then some (storeMem m b ofs bytes) else none

@[rocq_alias Mem.storebytes_no_perm]
def storebytes_no_perm (m : mem) (b : block) (ofs : _root_.Int)
    (bytes : List memval) : mem :=
  storeMem m b ofs bytes

@[rocq_alias Mem.storebytes_concrete]
theorem storebytes_concrete (m : mem) (b : block) (ofs : _root_.Int)
    (bytes : List memval) (m' : mem)
    (STORE : storebytes m b ofs bytes = some m') :
    m.mem_concrete = m'.mem_concrete := by
  dsimp only [storebytes] at STORE
  split at STORE
  next _ =>
    injection STORE with HM
    subst m'
    rfl
  next _ => contradiction

@[rocq_alias Mem.range_perm_storebytes]
noncomputable def range_perm_storebytes (m₁ : mem) (b : block)
    (ofs : _root_.Int) (bytes : List memval)
    (PERM : range_perm m₁ b ofs (ofs + _root_.Int.ofNat bytes.length) Cur Writable) :
    { m₂ : mem // storebytes m₁ b ofs bytes = some m₂ } := by
  refine ⟨storeMem m₁ b ofs bytes, ?_⟩
  unfold storebytes
  rw [if_pos PERM]

@[rocq_alias Mem.storebytes_store]
theorem storebytes_store (m₁ : mem) (b : block) (ofs : _root_.Int)
    (chunk : memory_chunk) (v : val) (m₂ : mem)
    (STORE : storebytes m₁ b ofs (encode_val chunk v) = some m₂)
    (ALIGN : align_chunk chunk ∣ ofs) :
    store chunk m₁ b ofs v = some m₂ := by
  have STORE' := STORE
  dsimp only [storebytes] at STORE'
  have PERM' : range_perm m₁ b ofs
      (ofs + _root_.Int.ofNat (encode_val chunk v).length) Cur Writable := by
    split at STORE'
    next H =>
      exact H
    next _ => contradiction
  have PERM : range_perm m₁ b ofs (ofs + size_chunk chunk) Cur Writable := by
    simpa only [encode_val_length, size_chunk_conv] using PERM'
  have ACCESS : valid_access m₁ chunk b ofs Writable := ⟨PERM, ALIGN⟩
  dsimp only [storebytes] at STORE
  rw [if_pos PERM'] at STORE
  unfold store
  rw [if_pos ACCESS]
  exact STORE

@[rocq_alias Mem.store_storebytes]
theorem store_storebytes (m₁ : mem) (b : block) (ofs : _root_.Int)
    (chunk : memory_chunk) (v : val) (m₂ : mem)
    (STORE : store chunk m₁ b ofs v = some m₂) :
    storebytes m₁ b ofs (encode_val chunk v) = some m₂ := by
  have ACCESS := store_valid_access_3 chunk m₁ b ofs v m₂ STORE
  have PERM : range_perm m₁ b ofs
      (ofs + _root_.Int.ofNat (encode_val chunk v).length) Cur Writable := by
    simpa only [encode_val_length, size_chunk_conv] using ACCESS.1
  dsimp only [store] at STORE
  rw [if_pos ACCESS] at STORE
  unfold storebytes
  rw [if_pos PERM]
  exact STORE

section STOREBYTES

variable (m₁ : mem) (b : block) (ofs : _root_.Int) (bytes : List memval) (m₂ : mem)
variable (STORE : storebytes m₁ b ofs bytes = some m₂)

include STORE

@[rocq_alias Mem.storebytes_access]
theorem storebytes_access : m₂.mem_access = m₁.mem_access := by
  dsimp only [storebytes] at STORE
  split at STORE
  next _ =>
    injection STORE with HM
    subst m₂
    rfl
  next _ => contradiction

@[rocq_alias Mem.storebytes_mem_contents]
theorem storebytes_mem_contents :
    m₂.mem_contents =
      PMap.set b (setN bytes ofs (PMap.get b m₁.mem_contents)) m₁.mem_contents := by
  dsimp only [storebytes] at STORE
  split at STORE
  next _ =>
    injection STORE with HM
    subst m₂
    rfl
  next _ => contradiction

@[rocq_alias Mem.perm_storebytes_1]
theorem perm_storebytes_1 (b' : block) (ofs' : _root_.Int) (k : perm_kind)
    (p : permission) (PERM : perm m₁ b' ofs' k p) : perm m₂ b' ofs' k p := by
  unfold perm at PERM ⊢
  rw [storebytes_access m₁ b ofs bytes m₂ STORE]
  exact PERM

@[rocq_alias Mem.perm_storebytes_2]
theorem perm_storebytes_2 (b' : block) (ofs' : _root_.Int) (k : perm_kind)
    (p : permission) (PERM : perm m₂ b' ofs' k p) : perm m₁ b' ofs' k p := by
  unfold perm at PERM ⊢
  rw [storebytes_access m₁ b ofs bytes m₂ STORE] at PERM
  exact PERM

@[rocq_alias Mem.concrete_storebytes]
theorem concrete_storebytes : m₁.mem_concrete = m₂.mem_concrete :=
  storebytes_concrete m₁ b ofs bytes m₂ STORE

@[rocq_alias Mem.storebytes_valid_access_1]
theorem storebytes_valid_access_1 (chunk' : memory_chunk) (b' : block)
    (ofs' : _root_.Int) (p : permission)
    (ACCESS : valid_access m₁ chunk' b' ofs' p) :
    valid_access m₂ chunk' b' ofs' p := by
  constructor
  · intro i HLO HHI
    exact perm_storebytes_1 m₁ b ofs bytes m₂ STORE b' i Cur p
      (ACCESS.1 i HLO HHI)
  · exact ACCESS.2

@[rocq_alias Mem.storebytes_valid_access_2]
theorem storebytes_valid_access_2 (chunk' : memory_chunk) (b' : block)
    (ofs' : _root_.Int) (p : permission)
    (ACCESS : valid_access m₂ chunk' b' ofs' p) :
    valid_access m₁ chunk' b' ofs' p := by
  constructor
  · intro i HLO HHI
    exact perm_storebytes_2 m₁ b ofs bytes m₂ STORE b' i Cur p (ACCESS.1 i HLO HHI)
  · exact ACCESS.2

@[rocq_alias Mem.nextblock_storebytes]
theorem nextblock_storebytes : m₂.nextblock = m₁.nextblock := by
  dsimp only [storebytes] at STORE
  split at STORE
  next _ =>
    injection STORE with HM
    subst m₂
    rfl
  next _ => contradiction

@[rocq_alias Mem.storebytes_valid_block_1]
theorem storebytes_valid_block_1 (b' : block) (VALID : valid_block m₁ b') :
    valid_block m₂ b' := by
  unfold valid_block Plt at VALID ⊢
  rw [nextblock_storebytes m₁ b ofs bytes m₂ STORE]
  exact VALID

@[rocq_alias Mem.storebytes_valid_block_2]
theorem storebytes_valid_block_2 (b' : block) (VALID : valid_block m₂ b') :
    valid_block m₁ b' := by
  unfold valid_block Plt at VALID ⊢
  rw [nextblock_storebytes m₁ b ofs bytes m₂ STORE] at VALID
  exact VALID

@[rocq_alias Mem.storebytes_range_perm]
theorem storebytes_range_perm :
    range_perm m₁ b ofs (ofs + _root_.Int.ofNat bytes.length) Cur Writable := by
  dsimp only [storebytes] at STORE
  split at STORE
  next H => exact H
  next _ => contradiction

end STOREBYTES

@[rocq_alias Mem.loadbytes_storebytes_same]
theorem loadbytes_storebytes_same (m₁ : mem) (b : block)
    (ofs : _root_.Int) (bytes : List memval) (m₂ : mem)
    (STORE : storebytes m₁ b ofs bytes = some m₂) :
    loadbytes m₂ b ofs (_root_.Int.ofNat bytes.length) = some bytes := by
  have STORED_RANGE :=
    storebytes_range_perm m₁ b ofs bytes m₂ STORE
  have READABLE_RANGE : range_perm m₂ b ofs
      (ofs + _root_.Int.ofNat bytes.length) Cur Readable := by
    intro i LOWER UPPER
    have WRITABLE := STORED_RANGE i LOWER UPPER
    have READABLE := perm_implies m₁ b i Cur Writable Readable
      WRITABLE perm_W_R
    exact perm_storebytes_1 m₁ b ofs bytes m₂ STORE
      b i Cur Readable READABLE
  unfold loadbytes
  rw [if_pos READABLE_RANGE]
  congr 1
  rw [storebytes_mem_contents m₁ b ofs bytes m₂ STORE, PMap.gss]
  simpa using
    getN_setN_same bytes ofs (PMap.get b m₁.mem_contents)

@[rocq_alias Mem.loadbytes_storebytes_disjoint]
theorem loadbytes_storebytes_disjoint (m₁ : mem) (b : block)
    (ofs : _root_.Int) (bytes : List memval) (m₂ : mem)
    (STORE : storebytes m₁ b ofs bytes = some m₂)
    (b' : block) (ofs' len : _root_.Int) (NONNEG : 0 ≤ len)
    (DISJOINT : b' ≠ b ∨ Intv.disjoint
      (ofs', ofs' + len)
      (ofs, ofs + _root_.Int.ofNat bytes.length)) :
    loadbytes m₂ b' ofs' len = loadbytes m₁ b' ofs' len := by
  by_cases SOURCE_RANGE :
      range_perm m₁ b' ofs' (ofs' + len) Cur Readable
  · have TARGET_RANGE :
        range_perm m₂ b' ofs' (ofs' + len) Cur Readable := by
      intro i LOWER UPPER
      exact perm_storebytes_1 m₁ b ofs bytes m₂ STORE
        b' i Cur Readable (SOURCE_RANGE i LOWER UPPER)
    unfold loadbytes
    rw [if_pos TARGET_RANGE, if_pos SOURCE_RANGE]
    congr 1
    rw [storebytes_mem_contents m₁ b ofs bytes m₂ STORE]
    by_cases SAME_BLOCK : b' = b
    · subst b'
      rw [PMap.gss]
      apply getN_setN_disjoint
      have LEN_CAST : _root_.Int.ofNat len.toNat = len :=
        _root_.Int.toNat_of_nonneg NONNEG
      rw [LEN_CAST]
      rcases DISJOINT with DIFFERENT | SEPARATED
      · exact False.elim (DIFFERENT rfl)
      · exact SEPARATED
    · rw [PMap.gso b' b _ m₁.mem_contents SAME_BLOCK]
  · have TARGET_NOT_RANGE :
        ¬range_perm m₂ b' ofs' (ofs' + len) Cur Readable := by
      intro TARGET_RANGE
      apply SOURCE_RANGE
      intro i LOWER UPPER
      exact perm_storebytes_2 m₁ b ofs bytes m₂ STORE
        b' i Cur Readable (TARGET_RANGE i LOWER UPPER)
    unfold loadbytes
    rw [if_neg TARGET_NOT_RANGE, if_neg SOURCE_RANGE]

@[rocq_alias Mem.loadbytes_storebytes_other]
theorem loadbytes_storebytes_other (m₁ : mem) (b : block)
    (ofs : _root_.Int) (bytes : List memval) (m₂ : mem)
    (STORE : storebytes m₁ b ofs bytes = some m₂)
    (b' : block) (ofs' len : _root_.Int) (NONNEG : 0 ≤ len)
    (OTHER : b' ≠ b ∨ ofs' + len ≤ ofs ∨
      ofs + _root_.Int.ofNat bytes.length ≤ ofs') :
    loadbytes m₂ b' ofs' len = loadbytes m₁ b' ofs' len := by
  by_cases SOURCE_RANGE :
      range_perm m₁ b' ofs' (ofs' + len) Cur Readable
  · have TARGET_RANGE :
        range_perm m₂ b' ofs' (ofs' + len) Cur Readable := by
      intro i LOWER UPPER
      exact perm_storebytes_1 m₁ b ofs bytes m₂ STORE
        b' i Cur Readable (SOURCE_RANGE i LOWER UPPER)
    unfold loadbytes
    rw [if_pos TARGET_RANGE, if_pos SOURCE_RANGE]
    congr 1
    rw [storebytes_mem_contents m₁ b ofs bytes m₂ STORE]
    by_cases SAME_BLOCK : b' = b
    · subst b'
      rw [PMap.gss]
      apply getN_setN_outside
      have LEN_CAST : _root_.Int.ofNat len.toNat = len :=
        _root_.Int.toNat_of_nonneg NONNEG
      rw [LEN_CAST]
      rcases OTHER with DIFFERENT | BEFORE | AFTER
      · exact False.elim (DIFFERENT rfl)
      · exact Or.inl BEFORE
      · exact Or.inr AFTER
    · rw [PMap.gso b' b _ m₁.mem_contents SAME_BLOCK]
  · have TARGET_NOT_RANGE :
        ¬range_perm m₂ b' ofs' (ofs' + len) Cur Readable := by
      intro TARGET_RANGE
      apply SOURCE_RANGE
      intro i LOWER UPPER
      exact perm_storebytes_2 m₁ b ofs bytes m₂ STORE
        b' i Cur Readable (TARGET_RANGE i LOWER UPPER)
    unfold loadbytes
    rw [if_neg TARGET_NOT_RANGE, if_neg SOURCE_RANGE]

@[rocq_alias Mem.load_storebytes_other]
theorem load_storebytes_other (m₁ : mem) (b : block)
    (ofs : _root_.Int) (bytes : List memval) (m₂ : mem)
    (STORE : storebytes m₁ b ofs bytes = some m₂)
    (chunk : memory_chunk) (b' : block) (ofs' : _root_.Int)
    (OTHER : b' ≠ b ∨ ofs' + size_chunk chunk ≤ ofs ∨
      ofs + _root_.Int.ofNat bytes.length ≤ ofs') :
    load chunk m₂ b' ofs' = load chunk m₁ b' ofs' := by
  by_cases SOURCE_VALID : valid_access m₁ chunk b' ofs' Readable
  · have TARGET_VALID : valid_access m₂ chunk b' ofs' Readable :=
      storebytes_valid_access_1 m₁ b ofs bytes m₂ STORE
        chunk b' ofs' Readable SOURCE_VALID
    unfold load
    rw [if_pos TARGET_VALID, if_pos SOURCE_VALID]
    have SLICES :
        getN (size_chunk_nat chunk) ofs'
            (PMap.get b' m₂.mem_contents) =
          getN (size_chunk_nat chunk) ofs'
            (PMap.get b' m₁.mem_contents) := by
      rw [storebytes_mem_contents m₁ b ofs bytes m₂ STORE]
      by_cases SAME_BLOCK : b' = b
      · subst b'
        rw [PMap.gss]
        apply getN_setN_outside
        rcases OTHER with DIFFERENT | BEFORE | AFTER
        · exact False.elim (DIFFERENT rfl)
        · exact Or.inl (by
            simpa only [← size_chunk_conv] using BEFORE)
        · exact Or.inr AFTER
      · rw [PMap.gso b' b _ m₁.mem_contents SAME_BLOCK]
    rw [SLICES]
    rw [normalize_mvs_same_concrete m₂ m₁ chunk
      (getN (size_chunk_nat chunk) ofs'
        (PMap.get b' m₁.mem_contents))
      (storebytes_concrete m₁ b ofs bytes m₂ STORE).symm]
  · have TARGET_NOT_VALID :
        ¬valid_access m₂ chunk b' ofs' Readable := by
      intro TARGET_VALID
      exact SOURCE_VALID (storebytes_valid_access_2 m₁ b ofs bytes m₂
        STORE chunk b' ofs' Readable TARGET_VALID)
    unfold load
    rw [if_neg TARGET_NOT_VALID, if_neg SOURCE_VALID]

@[rocq_alias Mem.setN_concat]
theorem setN_concat (bytes1 bytes2 : List memval) (ofs : _root_.Int)
    (c : ZMap.t memval) :
    setN (bytes1 ++ bytes2) ofs c =
      setN bytes2 (ofs + _root_.Int.ofNat bytes1.length)
        (setN bytes1 ofs c) := by
  induction bytes1 generalizing ofs c with
  | nil => simp only [List.nil_append, List.length_nil, setN, Int.ofNat_eq_natCast,
      Nat.cast_zero, _root_.Int.add_zero]
  | cons byte bytes1 IH =>
      simp only [List.cons_append, setN, List.length_cons]
      rw [IH]
      congr 1
      simp
      omega

@[rocq_alias Mem.storebytes_concat]
theorem storebytes_concat (m : mem) (b : block) (ofs : _root_.Int)
    (bytes1 : List memval) (m1 : mem) (bytes2 : List memval) (m2 : mem)
    (STORE1 : storebytes m b ofs bytes1 = some m1)
    (STORE2 : storebytes m1 b
      (ofs + _root_.Int.ofNat bytes1.length) bytes2 = some m2) :
    storebytes m b ofs (bytes1 ++ bytes2) = some m2 := by
  have RANGE1 := storebytes_range_perm m b ofs bytes1 m1 STORE1
  have RANGE2_M1 := storebytes_range_perm m1 b
    (ofs + _root_.Int.ofNat bytes1.length) bytes2 m2 STORE2
  have RANGE2 : range_perm m b
      (ofs + _root_.Int.ofNat bytes1.length)
      (ofs + _root_.Int.ofNat bytes1.length +
        _root_.Int.ofNat bytes2.length) Cur Writable := by
    intro q LOWER UPPER
    exact perm_storebytes_2 m b ofs bytes1 m1 STORE1 b q Cur Writable
      (RANGE2_M1 q LOWER UPPER)
  have RANGE : range_perm m b ofs
      (ofs + _root_.Int.ofNat (bytes1 ++ bytes2).length) Cur Writable := by
    intro q LOWER UPPER
    by_cases MIDDLE : q < ofs + _root_.Int.ofNat bytes1.length
    · exact RANGE1 q LOWER MIDDLE
    · apply RANGE2 q
      · omega
      · simp only [List.length_append] at UPPER
        simp at UPPER ⊢
        omega
  dsimp only [storebytes] at STORE1 STORE2 ⊢
  rw [if_pos RANGE1] at STORE1
  rw [if_pos RANGE2_M1] at STORE2
  rw [if_pos RANGE]
  injection STORE1 with HM1
  subst m1
  injection STORE2 with HM2
  subst m2
  congr 1
  simp only [storeMem, storeContents, mem'.mk.injEq, and_self]
  rw [PMap.gss, ← setN_concat, PMap.set2]
  exact ⟨rfl, trivial⟩

@[rocq_alias Mem.storebytes_split]
theorem storebytes_split (m : mem) (b : block) (ofs : _root_.Int)
    (bytes1 bytes2 : List memval) (m2 : mem)
    (STORE : storebytes m b ofs (bytes1 ++ bytes2) = some m2) :
    ∃ m1,
      storebytes m b ofs bytes1 = some m1 ∧
      storebytes m1 b (ofs + _root_.Int.ofNat bytes1.length) bytes2 =
        some m2 := by
  have TOTAL := storebytes_range_perm m b ofs (bytes1 ++ bytes2) m2 STORE
  have RANGE1 : range_perm m b ofs
      (ofs + _root_.Int.ofNat bytes1.length) Cur Writable := by
    intro q LOWER UPPER
    apply TOTAL q LOWER
    simp only [List.length_append]
    simp
    simp only [Int.ofNat_eq_natCast] at UPPER
    omega
  rcases range_perm_storebytes m b ofs bytes1 RANGE1 with ⟨m1, STORE1⟩
  have RANGE2 : range_perm m1 b
      (ofs + _root_.Int.ofNat bytes1.length)
      (ofs + _root_.Int.ofNat bytes1.length +
        _root_.Int.ofNat bytes2.length) Cur Writable := by
    intro q LOWER UPPER
    apply perm_storebytes_1 m b ofs bytes1 m1 STORE1 b q Cur Writable
    apply TOTAL q
    · simp only [Int.ofNat_eq_natCast] at LOWER
      omega
    · simp only [List.length_append]
      simp
      simp only [Int.ofNat_eq_natCast] at UPPER
      omega
  rcases range_perm_storebytes m1 b
      (ofs + _root_.Int.ofNat bytes1.length) bytes2 RANGE2 with
    ⟨m2', STORE2⟩
  have CONCAT := storebytes_concat m b ofs bytes1 m1 bytes2 m2'
    STORE1 STORE2
  have SAME : m2 = m2' := Option.some.inj (STORE.symm.trans CONCAT)
  subst m2'
  exact ⟨m1, STORE1, STORE2⟩

@[rocq_alias Mem.store_int64_split]
theorem store_int64_split (m : mem) (b : block) (ofs : _root_.Int)
    (v : val) (m' : mem)
    (STORE : store Mint64 m b ofs v = some m')
    (PTR32 : Archi.ptr64 = false) :
    ∃ m1,
      store Mint32 m b ofs
          (if Archi.big_endian then Val.hiword v else Val.loword v) =
        some m1 ∧
      store Mint32 m1 b (ofs + 4)
          (if Archi.big_endian then Val.loword v else Val.hiword v) =
        some m' := by
  have ACCESS := store_valid_access_3 Mint64 m b ofs v m' STORE
  have ALIGN8 : (8 : _root_.Int) ∣ ofs := by
    simpa only [align_chunk] using ACCESS.2
  have STORE_BYTES := store_storebytes m b ofs Mint64 v m' STORE
  rw [encode_val_int64 v PTR32] at STORE_BYTES
  rcases storebytes_split m b ofs
      (encode_val Mint32
        (if Archi.big_endian then Val.hiword v else Val.loword v))
      (encode_val Mint32
        (if Archi.big_endian then Val.loword v else Val.hiword v))
      m' STORE_BYTES with
    ⟨m1, STORE_BYTES1, STORE_BYTES2⟩
  simp only [encode_val_length, size_chunk_nat, size_chunk] at STORE_BYTES2
  have ALIGN4 : (4 : _root_.Int) ∣ ofs :=
    dvd_trans (by exact ⟨2, rfl⟩) ALIGN8
  refine ⟨m1, ?_, ?_⟩
  · apply storebytes_store m b ofs Mint32
      (if Archi.big_endian then Val.hiword v else Val.loword v) m1
      STORE_BYTES1
    simpa only [align_chunk] using ALIGN4
  · apply storebytes_store m1 b (ofs + 4) Mint32
      (if Archi.big_endian then Val.loword v else Val.hiword v) m'
      STORE_BYTES2
    change (4 : _root_.Int) ∣ ofs + 4
    exact _root_.Int.dvd_add ALIGN4 (dvd_refl 4)

@[rocq_alias Mem.storev_int64_split]
theorem storev_int64_split (m : mem) (a v : val) (m' : mem)
    (STORE : storev Mint64 m a v = some m')
    (PTR32 : Archi.ptr64 = false) :
    ∃ m1,
      storev Mint32 m a
          (if Archi.big_endian then Val.hiword v else Val.loword v) =
        some m1 ∧
      storev Mint32 m1 (Val.add a (Vint (Int.repr 4)))
          (if Archi.big_endian then Val.loword v else Val.hiword v) =
        some m' := by
  cases a with
  | Vundef =>
      simp only [storev] at STORE
      contradiction
  | Vint n =>
      have ARCH64 : Archi.ptr64 = true := by
        unfold Archi.ptr64
        rfl
      unfold storev at STORE
      rw [ARCH64] at STORE
      contradiction
  | Vlong n =>
      unfold storev at STORE
      rw [PTR32] at STORE
      contradiction
  | Vfloat f =>
      simp only [storev] at STORE
      contradiction
  | Vsingle f =>
      simp only [storev] at STORE
      contradiction
  | Vptr b i =>
      change store Mint64 m b (Ptrofs.unsigned i) v = some m' at STORE
      rcases store_int64_split m b (Ptrofs.unsigned i) v m' STORE PTR32 with
        ⟨m1, STORE1, STORE2⟩
      have ACCESS := store_valid_access_3 Mint64 m b
        (Ptrofs.unsigned i) v m' STORE
      have DIV8 : (8 : _root_.Int) ∣ Ptrofs.unsigned i := ACCESS.2
      have OFFSET := addressing_int64_split i PTR32 DIV8
      refine ⟨m1, STORE1, ?_⟩
      unfold Val.add
      rw [PTR32]
      change store Mint32 m1 b
          (Ptrofs.unsigned (Ptrofs.add i (Ptrofs.of_int (Int.repr 4))))
          (if Archi.big_endian then Val.loword v else Val.hiword v) =
        some m'
      rw [OFFSET]
      exact STORE2

theorem inInterval_spec (lo hi ofs : _root_.Int) :
    inInterval lo hi ofs = true ↔ lo ≤ ofs ∧ ofs < hi := by
  simp [inInterval]

@[rocq_alias Mem.range_perm_free]
noncomputable def range_perm_free (m1 : mem) (bf : block)
    (lo hi : _root_.Int)
    (FREEABLE : range_perm m1 bf lo hi Cur Freeable) :
    { m2 : mem // free m1 bf lo hi = some m2 } := by
  refine ⟨unchecked_free m1 bf lo hi, ?_⟩
  unfold free
  split
  next H => rfl
  next H => exact (H FREEABLE).elim

@[rocq_alias Mem.free_range_perm]
theorem free_range_perm (m1 : mem) (bf : block) (lo hi : _root_.Int)
    (m2 : mem) (FREE : free m1 bf lo hi = some m2) :
    range_perm m1 bf lo hi Cur Freeable := by
  unfold free at FREE
  split at FREE
  next H => exact H
  next H => contradiction

@[rocq_alias Mem.free_result]
theorem free_result (m1 : mem) (bf : block) (lo hi : _root_.Int)
    (m2 : mem) (FREE : free m1 bf lo hi = some m2) :
    m2 = unchecked_free m1 bf lo hi := by
  unfold free at FREE
  split at FREE
  next H => exact (Option.some.inj FREE).symm
  next H => contradiction

@[rocq_alias Mem.concrete_free]
theorem concrete_free (m1 : mem) (bf : block) (lo hi : _root_.Int)
    (m2 : mem) (FREE : free m1 bf lo hi = some m2) :
    m1.mem_concrete = m2.mem_concrete := by
  rw [free_result m1 bf lo hi m2 FREE]
  rfl

@[rocq_alias Mem.nextblock_free]
theorem nextblock_free (m1 : mem) (bf : block) (lo hi : _root_.Int)
    (m2 : mem) (FREE : free m1 bf lo hi = some m2) :
    m2.nextblock = m1.nextblock := by
  rw [free_result m1 bf lo hi m2 FREE]
  rfl

@[rocq_alias Mem.valid_block_free_1]
theorem valid_block_free_1 (m1 : mem) (bf : block) (lo hi : _root_.Int)
    (m2 : mem) (FREE : free m1 bf lo hi = some m2)
    (b : block) (VALID : valid_block m1 b) : valid_block m2 b := by
  unfold valid_block at VALID ⊢
  rw [nextblock_free m1 bf lo hi m2 FREE]
  exact VALID

@[rocq_alias Mem.valid_block_free_2]
theorem valid_block_free_2 (m1 : mem) (bf : block) (lo hi : _root_.Int)
    (m2 : mem) (FREE : free m1 bf lo hi = some m2)
    (b : block) (VALID : valid_block m2 b) : valid_block m1 b := by
  unfold valid_block at VALID ⊢
  rw [nextblock_free m1 bf lo hi m2 FREE] at VALID
  exact VALID

@[rocq_alias Mem.perm_free_1]
theorem perm_free_1 (m1 : mem) (bf : block) (lo hi : _root_.Int)
    (m2 : mem) (FREE : free m1 bf lo hi = some m2)
    (b : block) (ofs : _root_.Int) (k : perm_kind) (p : permission)
    (OUT : b ≠ bf ∨ ofs < lo ∨ hi ≤ ofs) (PERM : perm m1 b ofs k p) :
    perm m2 b ofs k p := by
  have RESULT := free_result m1 bf lo hi m2 FREE
  subst m2
  unfold perm unchecked_free freeAccessMap
  by_cases HB : b = bf
  · subst b
    rw [PMap.gss]
    unfold freeAccessAt
    cases HINTER : inInterval lo hi ofs with
    | false =>
        simp only [Bool.false_eq_true, if_false]
        exact PERM
    | true =>
        have RANGE := (inInterval_spec lo hi ofs).mp HINTER
        rcases OUT with HNE | HLO | HHI
        · exact (HNE rfl).elim
        · omega
        · omega
  · rw [PMap.gso b bf (freeAccessAt m1 bf lo hi) m1.mem_access HB]
    exact PERM

@[rocq_alias Mem.perm_free_2]
theorem perm_free_2 (m1 : mem) (bf : block) (lo hi : _root_.Int)
    (m2 : mem) (FREE : free m1 bf lo hi = some m2)
    (ofs : _root_.Int) (k : perm_kind) (p : permission)
    (RANGE : lo ≤ ofs ∧ ofs < hi) : ¬perm m2 bf ofs k p := by
  intro PERM
  have RESULT := free_result m1 bf lo hi m2 FREE
  subst m2
  unfold perm unchecked_free freeAccessMap at PERM
  rw [PMap.gss] at PERM
  unfold freeAccessAt at PERM
  rw [if_pos ((inInterval_spec lo hi ofs).mpr RANGE)] at PERM
  exact PERM

@[rocq_alias Mem.perm_free_3]
theorem perm_free_3 (m1 : mem) (bf : block) (lo hi : _root_.Int)
    (m2 : mem) (FREE : free m1 bf lo hi = some m2)
    (b : block) (ofs : _root_.Int) (k : perm_kind) (p : permission)
    (PERM : perm m2 b ofs k p) : perm m1 b ofs k p := by
  have RESULT := free_result m1 bf lo hi m2 FREE
  subst m2
  unfold perm unchecked_free freeAccessMap at PERM
  by_cases HB : b = bf
  · subst b
    rw [PMap.gss] at PERM
    unfold freeAccessAt at PERM
    cases HINTER : inInterval lo hi ofs with
    | false =>
        simp only [HINTER, Bool.false_eq_true, if_false] at PERM
        exact PERM
    | true =>
        simp only [HINTER, if_true] at PERM
        exact PERM.elim
  · rw [PMap.gso b bf (freeAccessAt m1 bf lo hi) m1.mem_access HB] at PERM
    exact PERM

@[rocq_alias Mem.valid_access_free_1]
theorem valid_access_free_1 (m1 : mem) (bf : block)
    (lo hi : _root_.Int) (m2 : mem)
    (FREE : free m1 bf lo hi = some m2)
    (chunk : memory_chunk) (b : block) (ofs : _root_.Int)
    (p : permission)
    (OUT : b ≠ bf ∨ lo ≥ hi ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs)
    (VALID : valid_access m1 chunk b ofs p) :
    valid_access m2 chunk b ofs p := by
  rcases VALID with ⟨RANGE, ALIGN⟩
  refine ⟨?_, ALIGN⟩
  intro ofs' LO HI
  apply perm_free_1 m1 bf lo hi m2 FREE b ofs' Cur p
  · rcases OUT with BLOCK | EMPTY | LEFT | RIGHT
    · exact Or.inl BLOCK
    · by_cases HLO : ofs' < lo
      · exact Or.inr (Or.inl HLO)
      · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  · exact RANGE ofs' LO HI

@[rocq_alias Mem.valid_access_free_inv_1]
theorem valid_access_free_inv_1 (m1 : mem) (bf : block)
    (lo hi : _root_.Int) (m2 : mem)
    (FREE : free m1 bf lo hi = some m2)
    (chunk : memory_chunk) (b : block) (ofs : _root_.Int)
    (p : permission) (VALID : valid_access m2 chunk b ofs p) :
    valid_access m1 chunk b ofs p := by
  rcases VALID with ⟨RANGE, ALIGN⟩
  refine ⟨?_, ALIGN⟩
  intro ofs' LO HI
  exact perm_free_3 m1 bf lo hi m2 FREE b ofs' Cur p
    (RANGE ofs' LO HI)

@[rocq_alias Mem.load_free]
theorem load_free (m1 : mem) (bf : block) (lo hi : _root_.Int)
    (m2 : mem) (FREE : free m1 bf lo hi = some m2)
    (chunk : memory_chunk) (b : block) (ofs : _root_.Int)
    (OUT : b ≠ bf ∨ lo ≥ hi ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs) :
    load chunk m2 b ofs = load chunk m1 b ofs := by
  unfold load
  by_cases VALID2 : valid_access m2 chunk b ofs Readable
  · rw [if_pos VALID2]
    have VALID1 := valid_access_free_inv_1
      m1 bf lo hi m2 FREE chunk b ofs Readable VALID2
    rw [if_pos VALID1]
    rw [free_result m1 bf lo hi m2 FREE]
    rfl
  · rw [if_neg VALID2]
    by_cases VALID1 : valid_access m1 chunk b ofs Readable
    · have FORWARD := valid_access_free_1
        m1 bf lo hi m2 FREE chunk b ofs Readable OUT VALID1
      exact (VALID2 FORWARD).elim
    · rw [if_neg VALID1]

@[rocq_alias Mem.load_free_2]
theorem load_free_2 (m1 : mem) (bf : block) (lo hi : _root_.Int)
    (m2 : mem) (FREE : free m1 bf lo hi = some m2)
    (chunk : memory_chunk) (b : block) (ofs : _root_.Int) (v : val)
    (LOAD : load chunk m2 b ofs = some v) :
    load chunk m1 b ofs = some v := by
  have TARGET_VALID := load_valid_access m2 chunk b ofs v LOAD
  have SOURCE_VALID := valid_access_free_inv_1 m1 bf lo hi m2 FREE
    chunk b ofs Readable TARGET_VALID
  unfold load at LOAD ⊢
  rw [if_pos TARGET_VALID] at LOAD
  rw [if_pos SOURCE_VALID]
  rw [free_result m1 bf lo hi m2 FREE] at LOAD
  simpa only [unchecked_free] using! LOAD

@[rocq_alias Mem.loadbytes_free]
theorem loadbytes_free (m1 : mem) (bf : block) (lo hi : _root_.Int)
    (m2 : mem) (FREE : free m1 bf lo hi = some m2)
    (b : block) (ofs n : _root_.Int)
    (OUT : b ≠ bf ∨ lo ≥ hi ∨ ofs + n ≤ lo ∨ hi ≤ ofs) :
    loadbytes m2 b ofs n = loadbytes m1 b ofs n := by
  by_cases TARGET_RANGE :
      range_perm m2 b ofs (ofs + n) Cur Readable
  · have SOURCE_RANGE :
        range_perm m1 b ofs (ofs + n) Cur Readable := by
      intro i LOWER UPPER
      exact perm_free_3 m1 bf lo hi m2 FREE b i Cur Readable
        (TARGET_RANGE i LOWER UPPER)
    unfold loadbytes
    rw [if_pos TARGET_RANGE, if_pos SOURCE_RANGE]
    rw [free_result m1 bf lo hi m2 FREE]
    rfl
  · by_cases SOURCE_RANGE :
        range_perm m1 b ofs (ofs + n) Cur Readable
    · exfalso
      apply TARGET_RANGE
      intro i LOWER UPPER
      apply perm_free_1 m1 bf lo hi m2 FREE b i Cur Readable
      · rcases OUT with DIFFERENT | EMPTY | BEFORE | AFTER
        · exact Or.inl DIFFERENT
        · by_cases LEFT : i < lo
          · exact Or.inr (Or.inl LEFT)
          · exact Or.inr (Or.inr (by omega))
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      · exact SOURCE_RANGE i LOWER UPPER
    · unfold loadbytes
      rw [if_neg TARGET_RANGE, if_neg SOURCE_RANGE]

@[rocq_alias Mem.loadbytes_free_2]
theorem loadbytes_free_2 (m1 : mem) (bf : block) (lo hi : _root_.Int)
    (m2 : mem) (FREE : free m1 bf lo hi = some m2)
    (b : block) (ofs n : _root_.Int) (bytes : List memval)
    (LOAD : loadbytes m2 b ofs n = some bytes) :
    loadbytes m1 b ofs n = some bytes := by
  have TARGET_RANGE := loadbytes_range_perm m2 b ofs n bytes LOAD
  have SOURCE_RANGE : range_perm m1 b ofs (ofs + n) Cur Readable := by
    intro i LOWER UPPER
    exact perm_free_3 m1 bf lo hi m2 FREE b i Cur Readable
      (TARGET_RANGE i LOWER UPPER)
  unfold loadbytes at LOAD ⊢
  rw [if_pos TARGET_RANGE] at LOAD
  rw [if_pos SOURCE_RANGE]
  rw [free_result m1 bf lo hi m2 FREE] at LOAD
  simpa only [unchecked_free] using LOAD

def dropAccessAt (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) (ofs : _root_.Int) (k : perm_kind) : Option permission :=
  if inInterval lo hi ofs then some p else PMap.get b m.mem_access ofs k

def dropAccessMap (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) : PMap.t (_root_.Int → perm_kind → Option permission) :=
  PMap.set b (dropAccessAt m b lo hi p) m.mem_access

theorem dropAccessMap_nonempty_old (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) (HR : range_perm m b lo hi Cur Freeable)
    (b' : block) (ofs : _root_.Int) (k : perm_kind)
    (H : perm_order' (PMap.get b' (dropAccessMap m b lo hi p) ofs k) Nonempty) :
    perm_order' (PMap.get b' m.mem_access ofs k) Nonempty := by
  by_cases Hb : b' = b
  · subst b'
    unfold dropAccessMap at H
    rw [PMap.gss] at H
    unfold dropAccessAt at H
    split at H
    next Hinter =>
      have Hbounds := inInterval_spec lo hi ofs |>.mp Hinter
      exact perm_implies m b ofs k Freeable Nonempty
        (perm_cur m b ofs k Freeable (HR ofs Hbounds.1 Hbounds.2))
        (perm_any_N Freeable)
    next => exact H
  · unfold dropAccessMap at H
    rw [PMap.gso b' b (dropAccessAt m b lo hi p) m.mem_access Hb] at H
    exact H

theorem addr_in_block_drop_old (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) (HR : range_perm m b lo hi Cur Freeable)
    (addr : _root_.Int) (bo : block)
    (H : addr_in_block m.mem_concrete (dropAccessMap m b lo hi p) addr bo) :
    addr_in_block m.mem_concrete m.mem_access addr bo := by
  cases H with
  | addr_in_block_intro caddr HC HP Hrange =>
      rcases HP with ⟨p', HP⟩
      refine addr_in_block.addr_in_block_intro caddr HC ?_ Hrange
      have Hold := dropAccessMap_nonempty_old m b lo hi p HR bo (addr - caddr) Max
        (by rw [HP]; exact perm_any_N p')
      cases hacc : PMap.get bo m.mem_access (addr - caddr) Max with
      | none => simp [perm_order', hacc] at Hold
      | some pold => exact ⟨pold, rfl⟩

def dropPermMem (m : mem) (b : block) (lo hi : _root_.Int) (p : permission)
    (HR : range_perm m b lo hi Cur Freeable) : mem where
  mem_contents := m.mem_contents
  mem_access := dropAccessMap m b lo hi p
  mem_concrete := m.mem_concrete
  nextblock := m.nextblock
  access_max := by
    intro b' ofs
    by_cases Hb : b' = b
    · subst b'
      unfold dropAccessMap
      rw [PMap.gss]
      unfold dropAccessAt
      split
      · exact perm_refl p
      · exact m.access_max b ofs
    · unfold dropAccessMap
      rw [PMap.gso b' b (dropAccessAt m b lo hi p) m.mem_access Hb]
      exact m.access_max b' ofs
  nextblock_noaccess := by
    intro b' ofs k Hvalid
    by_cases Hb : b' = b
    · subst b'
      unfold dropAccessMap
      rw [PMap.gss]
      unfold dropAccessAt
      split
      next Hinter =>
        have Hbounds := inInterval_spec lo hi ofs |>.mp Hinter
        have HF := HR ofs Hbounds.1 Hbounds.2
        exact False.elim (Hvalid (perm_valid_block m b ofs Cur Freeable HF))
      next => exact m.nextblock_noaccess b ofs k Hvalid
    · unfold dropAccessMap
      rw [PMap.gso b' b (dropAccessAt m b lo hi p) m.mem_access Hb]
      exact m.nextblock_noaccess b' ofs k Hvalid
  contents_default := m.contents_default
  nextblocks_logical := m.nextblocks_logical
  valid_address_bounded := by
    intro bo addr H
    exact m.valid_address_bounded bo addr (addr_in_block_drop_old m b lo hi p HR addr bo H)
  no_concrete_overlap := by
    intro addr b1 b2 H1 H2
    exact m.no_concrete_overlap addr b1 b2
      (addr_in_block_drop_old m b lo hi p HR addr b1 H1)
      (addr_in_block_drop_old m b lo hi p HR addr b2 H2)
  concrete_align := by
    intro b' zero_addr HC ofs chunk Hrange
    apply m.concrete_align b' zero_addr HC ofs chunk
    intro o Hlo Hhi
    exact dropAccessMap_nonempty_old m b lo hi p HR b' o Max (Hrange o Hlo Hhi)
  weak_valid_address_range := by
    intro b' zero_addr ofs HC Hlo Hhi HW
    apply m.weak_valid_address_range b' zero_addr ofs HC Hlo Hhi
    rcases HW with HW | HW
    · exact Or.inl (dropAccessMap_nonempty_old m b lo hi p HR b' ofs Max HW)
    · exact Or.inr (dropAccessMap_nonempty_old m b lo hi p HR b' (ofs - 1) Max HW)

@[rocq_alias Mem.drop_perm]
noncomputable def drop_perm (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) : Option mem :=
  letI := range_perm_dec m b lo hi Cur Freeable
  if H : range_perm m b lo hi Cur Freeable then some (dropPermMem m b lo hi p H)
  else none

@[rocq_alias Mem.range_perm_drop_1]
theorem range_perm_drop_1 (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) (m' : mem)
    (DROP : drop_perm m b lo hi p = some m') :
    range_perm m b lo hi Cur Freeable := by
  unfold drop_perm at DROP
  split at DROP
  next RANGE => exact RANGE
  next => contradiction

@[rocq_alias Mem.range_perm_drop_2]
noncomputable def range_perm_drop_2 (m : mem) (b : block)
    (lo hi : _root_.Int) (p : permission)
    (RANGE : range_perm m b lo hi Cur Freeable) :
    {m' // drop_perm m b lo hi p = some m'} := by
  unfold drop_perm
  split
  next VALID => exact ⟨dropPermMem m b lo hi p VALID, rfl⟩
  next INVALID => exact (INVALID RANGE).elim

@[rocq_alias Mem.nextblock_drop]
theorem nextblock_drop (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) (m' : mem) (DROP : drop_perm m b lo hi p = some m') :
    m'.nextblock = m.nextblock := by
  unfold drop_perm at DROP
  split at DROP
  · injection DROP with HM
    subst m'
    rfl
  · contradiction

@[rocq_alias Mem.concrete_drop]
theorem concrete_drop (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) (m' : mem) (DROP : drop_perm m b lo hi p = some m') :
    m.mem_concrete = m'.mem_concrete := by
  unfold drop_perm at DROP
  split at DROP
  · injection DROP with HM
    subst m'
    rfl
  · contradiction

@[rocq_alias Mem.drop_perm_valid_block_1]
theorem drop_perm_valid_block_1 (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) (m' : mem) (DROP : drop_perm m b lo hi p = some m')
    (b' : block) (VALID : valid_block m b') : valid_block m' b' := by
  unfold valid_block at VALID ⊢
  rw [nextblock_drop m b lo hi p m' DROP]
  exact VALID

@[rocq_alias Mem.drop_perm_valid_block_2]
theorem drop_perm_valid_block_2 (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) (m' : mem) (DROP : drop_perm m b lo hi p = some m')
    (b' : block) (VALID : valid_block m' b') : valid_block m b' := by
  unfold valid_block at VALID ⊢
  rw [nextblock_drop m b lo hi p m' DROP] at VALID
  exact VALID

@[rocq_alias Mem.perm_drop_1]
theorem perm_drop_1 (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) (m' : mem) (DROP : drop_perm m b lo hi p = some m')
    (ofs : _root_.Int) (k : perm_kind) (RANGE : lo ≤ ofs ∧ ofs < hi) :
    perm m' b ofs k p := by
  unfold drop_perm at DROP
  split at DROP
  next HR =>
    injection DROP with HM
    subst m'
    unfold perm dropPermMem dropAccessMap
    rw [PMap.gss]
    unfold dropAccessAt
    rw [if_pos ((inInterval_spec lo hi ofs).mpr RANGE)]
    exact perm_refl p
  next HNOT => contradiction

@[rocq_alias Mem.perm_drop_2]
theorem perm_drop_2 (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) (m' : mem) (DROP : drop_perm m b lo hi p = some m')
    (ofs : _root_.Int) (k : perm_kind) (p' : permission)
    (RANGE : lo ≤ ofs ∧ ofs < hi) (PERM : perm m' b ofs k p') :
    perm_order p p' := by
  unfold drop_perm at DROP
  split at DROP
  next HR =>
    injection DROP with HM
    subst m'
    unfold perm dropPermMem dropAccessMap at PERM
    rw [PMap.gss] at PERM
    unfold dropAccessAt at PERM
    rw [if_pos ((inInterval_spec lo hi ofs).mpr RANGE)] at PERM
    exact PERM
  next HNOT => contradiction

@[rocq_alias Mem.perm_drop_3]
theorem perm_drop_3 (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) (m' : mem) (DROP : drop_perm m b lo hi p = some m')
    (b' : block) (ofs : _root_.Int) (k : perm_kind) (p' : permission)
    (OUT : b' ≠ b ∨ ofs < lo ∨ hi ≤ ofs) (PERM : perm m b' ofs k p') :
    perm m' b' ofs k p' := by
  unfold drop_perm at DROP
  split at DROP
  next HR =>
    injection DROP with HM
    subst m'
    unfold perm dropPermMem dropAccessMap
    by_cases HB : b' = b
    · subst b'
      rw [PMap.gss]
      unfold dropAccessAt
      cases Hinterval : inInterval lo hi ofs with
      | false =>
          simp only [Bool.false_eq_true, if_false]
          exact PERM
      | true =>
          have RANGE := (inInterval_spec lo hi ofs).mp Hinterval
          rcases OUT with HNE | Hlo | Hhi
          · exact (HNE rfl).elim
          · omega
          · omega
    · rw [PMap.gso b' b (dropAccessAt m b lo hi p) m.mem_access HB]
      exact PERM
  next HNOT => contradiction

@[rocq_alias Mem.perm_drop_4]
theorem perm_drop_4 (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) (m' : mem) (DROP : drop_perm m b lo hi p = some m')
    (b' : block) (ofs : _root_.Int) (k : perm_kind) (p' : permission)
    (PERM : perm m' b' ofs k p') : perm m b' ofs k p' := by
  unfold drop_perm at DROP
  split at DROP
  next HR =>
    injection DROP with HM
    subst m'
    unfold perm dropPermMem dropAccessMap at PERM
    by_cases HB : b' = b
    · subst b'
      rw [PMap.gss] at PERM
      unfold dropAccessAt at PERM
      cases Hinterval : inInterval lo hi ofs with
      | false =>
          simp only [Hinterval, Bool.false_eq_true, if_false] at PERM
          exact PERM
      | true =>
          simp only [Hinterval, if_true] at PERM
          have RANGE := (inInterval_spec lo hi ofs).mp Hinterval
          have HFREE : perm m b ofs k Freeable :=
            perm_cur m b ofs k Freeable (HR ofs RANGE.1 RANGE.2)
          apply perm_implies m b ofs k Freeable p' HFREE
          exact perm_order_trans Freeable p p' (perm_F_any p) PERM
    · rw [PMap.gso b' b (dropAccessAt m b lo hi p) m.mem_access HB] at PERM
      exact PERM
  next HNOT => contradiction

@[rocq_alias Mem.valid_access_drop_1]
theorem valid_access_drop_1 (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) (m' : mem) (DROP : drop_perm m b lo hi p = some m')
    (chunk : memory_chunk) (b' : block) (ofs : _root_.Int)
    (p' : permission)
    (COND : b' ≠ b ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs ∨
      perm_order p p')
    (VALID : valid_access m chunk b' ofs p') :
    valid_access m' chunk b' ofs p' := by
  refine ⟨?_, VALID.2⟩
  intro q Hlo Hhi
  rcases COND with Hblock | Hleft | Hright | Horder
  · exact perm_drop_3 m b lo hi p m' DROP b' q Cur p'
      (Or.inl Hblock) (VALID.1 q Hlo Hhi)
  · exact perm_drop_3 m b lo hi p m' DROP b' q Cur p'
      (Or.inr (Or.inl (by omega))) (VALID.1 q Hlo Hhi)
  · exact perm_drop_3 m b lo hi p m' DROP b' q Cur p'
      (Or.inr (Or.inr (by omega))) (VALID.1 q Hlo Hhi)
  · by_cases HB : b' = b
    · subst b'
      by_cases HQ : q < lo
      · exact perm_drop_3 m b lo hi p m' DROP b q Cur p'
          (Or.inr (Or.inl HQ)) (VALID.1 q Hlo Hhi)
      · by_cases HQ' : hi ≤ q
        · exact perm_drop_3 m b lo hi p m' DROP b q Cur p'
            (Or.inr (Or.inr HQ')) (VALID.1 q Hlo Hhi)
        · apply perm_implies m' b q Cur p p'
          · exact perm_drop_1 m b lo hi p m' DROP q Cur ⟨by omega, by omega⟩
          · exact Horder
    · exact perm_drop_3 m b lo hi p m' DROP b' q Cur p'
        (Or.inl HB) (VALID.1 q Hlo Hhi)

@[rocq_alias Mem.valid_access_drop_2]
theorem valid_access_drop_2 (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) (m' : mem) (DROP : drop_perm m b lo hi p = some m')
    (chunk : memory_chunk) (b' : block) (ofs : _root_.Int)
    (p' : permission) (VALID : valid_access m' chunk b' ofs p') :
    valid_access m chunk b' ofs p' := by
  refine ⟨?_, VALID.2⟩
  intro q Hlo Hhi
  exact perm_drop_4 m b lo hi p m' DROP b' q Cur p'
    (VALID.1 q Hlo Hhi)

@[rocq_alias Mem.load_drop]
theorem load_drop (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) (m' : mem) (DROP : drop_perm m b lo hi p = some m')
    (chunk : memory_chunk) (b' : block) (ofs : _root_.Int)
    (COND : b' ≠ b ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs ∨
      perm_order p Readable) :
    load chunk m' b' ofs = load chunk m b' ofs := by
  have HCONT : m'.mem_contents = m.mem_contents := by
    unfold drop_perm at DROP
    split at DROP
    next HR =>
      injection DROP with HM
      subst m'
      rfl
    next HNOT => contradiction
  have HCONC : m.mem_concrete = m'.mem_concrete :=
    concrete_drop m b lo hi p m' DROP
  unfold load
  by_cases HVALID : valid_access m chunk b' ofs Readable
  · have HVALID' := valid_access_drop_1 m b lo hi p m' DROP
      chunk b' ofs Readable COND HVALID
    rw [if_pos HVALID', if_pos HVALID, HCONT]
    rw [← normalize_mvs_same_concrete m m' chunk
      (getN (size_chunk_nat chunk) ofs (PMap.get b' m.mem_contents)) HCONC]
  · have HVALID' : ¬valid_access m' chunk b' ofs Readable := by
      intro H
      exact HVALID (valid_access_drop_2 m b lo hi p m' DROP
        chunk b' ofs Readable H)
    rw [if_neg HVALID', if_neg HVALID]

@[rocq_alias Mem.loadbytes_drop]
theorem loadbytes_drop (m : mem) (b : block) (lo hi : _root_.Int)
    (p : permission) (m' : mem) (DROP : drop_perm m b lo hi p = some m')
    (b' : block) (ofs n : _root_.Int)
    (COND : b' ≠ b ∨ ofs + n ≤ lo ∨ hi ≤ ofs ∨ perm_order p Readable) :
    loadbytes m' b' ofs n = loadbytes m b' ofs n := by
  have HCONT : m'.mem_contents = m.mem_contents := by
    unfold drop_perm at DROP
    split at DROP
    next HR =>
      injection DROP with HM
      subst m'
      rfl
    next HNOT => contradiction
  have forward : range_perm m b' ofs (ofs + n) Cur Readable →
      range_perm m' b' ofs (ofs + n) Cur Readable := by
    intro HR q Hlo Hhi
    rcases COND with Hblock | Hleft | Hright | Horder
    · exact perm_drop_3 m b lo hi p m' DROP b' q Cur Readable
        (Or.inl Hblock) (HR q Hlo Hhi)
    · exact perm_drop_3 m b lo hi p m' DROP b' q Cur Readable
        (Or.inr (Or.inl (by omega))) (HR q Hlo Hhi)
    · exact perm_drop_3 m b lo hi p m' DROP b' q Cur Readable
        (Or.inr (Or.inr (by omega))) (HR q Hlo Hhi)
    · by_cases HB : b' = b
      · subst b'
        by_cases HQ : q < lo
        · exact perm_drop_3 m b lo hi p m' DROP b q Cur Readable
            (Or.inr (Or.inl HQ)) (HR q Hlo Hhi)
        · by_cases HQ' : hi ≤ q
          · exact perm_drop_3 m b lo hi p m' DROP b q Cur Readable
              (Or.inr (Or.inr HQ')) (HR q Hlo Hhi)
          · apply perm_implies m' b q Cur p Readable
            · exact perm_drop_1 m b lo hi p m' DROP q Cur
                ⟨by omega, by omega⟩
            · exact Horder
      · exact perm_drop_3 m b lo hi p m' DROP b' q Cur Readable
          (Or.inl HB) (HR q Hlo Hhi)
  have backward : range_perm m' b' ofs (ofs + n) Cur Readable →
      range_perm m b' ofs (ofs + n) Cur Readable := by
    intro HR q Hlo Hhi
    exact perm_drop_4 m b lo hi p m' DROP b' q Cur Readable
      (HR q Hlo Hhi)
  unfold loadbytes
  by_cases HR : range_perm m b' ofs (ofs + n) Cur Readable
  · have HR' := forward HR
    rw [if_pos HR', if_pos HR, HCONT]
  · have HR' : ¬range_perm m' b' ofs (ofs + n) Cur Readable := by
      intro H
      exact HR (backward H)
    rw [if_neg HR', if_neg HR]

@[rocq_alias Mem.denormalize_store_other]
theorem denormalize_store_other (m : mem) (z : _root_.Int)
    (b : block) (ofs : _root_.Int) (b' : block) (ofs' : _root_.Int)
    (chunk : memory_chunk) (v : val) (m' : mem)
    (DENO : denormalize z m = some (b, ofs))
    (STORE : store chunk m b' ofs' v = some m') :
    denormalize z m' = some (b, ofs) := by
  rcases denormalize_info z m b ofs DENO with
    ⟨caddr, _VALID, CONCRETE, OFFSET, PERM, RANGE, _ADDRESS⟩
  apply ptr2int_to_denormalize_max b ofs m' z
  · unfold ptr2int
    rw [← concrete_store chunk m m' b' ofs' v STORE]
    rw [CONCRETE]
    simp only [Option.map_some, Option.some.injEq]
    omega
  · exact RANGE
  · exact perm_store_1 chunk m b' ofs' v m' STORE
      b ofs Max Nonempty PERM

@[rocq_alias Mem.denormalize_storebytes_other]
theorem denormalize_storebytes_other (m : mem) (z : _root_.Int)
    (b : block) (ofs : _root_.Int) (b' : block) (ofs' : _root_.Int)
    (vl : List memval) (m' : mem)
    (DENO : denormalize z m = some (b, ofs))
    (STORE : storebytes m b' ofs' vl = some m') :
    denormalize z m' = some (b, ofs) := by
  rcases denormalize_info z m b ofs DENO with
    ⟨caddr, _VALID, CONCRETE, OFFSET, PERM, RANGE, _ADDRESS⟩
  apply ptr2int_to_denormalize_max b ofs m' z
  · unfold ptr2int
    rw [← concrete_storebytes m b' ofs' vl m' STORE]
    rw [CONCRETE]
    simp only [Option.map_some, Option.some.injEq]
    omega
  · exact RANGE
  · exact perm_storebytes_1 m b' ofs' vl m' STORE
      b ofs Max Nonempty PERM

@[rocq_alias Mem.mem_inj]
structure mem_inj (f : meminj) (m1 m2 : mem) : Prop where
  mi_perm : ∀ b1 b2 delta ofs k p,
    f b1 = some (b2, delta) →
    perm m1 b1 ofs k p →
    perm m2 b2 (ofs + delta) k p
  mi_align : ∀ b1 b2 delta chunk ofs p,
    f b1 = some (b2, delta) →
    range_perm m1 b1 ofs (ofs + size_chunk chunk) Max p →
    align_chunk chunk ∣ delta
  mi_memval : ∀ b1 ofs b2 delta,
    f b1 = some (b2, delta) →
    perm m1 b1 ofs Cur Readable →
    memval_inject f
      (ZMap.get ofs (PMap.get b1 m1.mem_contents))
      (ZMap.get (ofs + delta) (PMap.get b2 m2.mem_contents))

@[rocq_alias Mem.perm_inj]
theorem perm_inj (f : meminj) (m1 m2 : mem) (b1 : block)
    (ofs : _root_.Int) (k : perm_kind) (p : permission)
    (b2 : block) (delta : _root_.Int) (MINJ : mem_inj f m1 m2)
    (PERM : perm m1 b1 ofs k p) (MAP : f b1 = some (b2, delta)) :
    perm m2 b2 (ofs + delta) k p :=
  MINJ.mi_perm b1 b2 delta ofs k p MAP PERM

@[rocq_alias Mem.range_perm_inj]
theorem range_perm_inj (f : meminj) (m1 m2 : mem) (b1 : block)
    (lo hi : _root_.Int) (k : perm_kind) (p : permission)
    (b2 : block) (delta : _root_.Int) (MINJ : mem_inj f m1 m2)
    (RPERM : range_perm m1 b1 lo hi k p)
    (MAP : f b1 = some (b2, delta)) :
    range_perm m2 b2 (lo + delta) (hi + delta) k p := by
  intro ofs HLO HHI
  have SOURCE : perm m1 b1 (ofs - delta) k p :=
    RPERM (ofs - delta) (by omega) (by omega)
  have TARGET := perm_inj f m1 m2 b1 (ofs - delta) k p b2 delta
    MINJ SOURCE MAP
  have HOFS : ofs - delta + delta = ofs := by omega
  rw [HOFS] at TARGET
  exact TARGET

@[rocq_alias Mem.valid_access_inj]
theorem valid_access_inj (f : meminj) (m1 m2 : mem)
    (b1 b2 : block) (delta : _root_.Int) (chunk : memory_chunk)
    (ofs : _root_.Int) (p : permission) (MINJ : mem_inj f m1 m2)
    (MAP : f b1 = some (b2, delta))
    (VALID : valid_access m1 chunk b1 ofs p) :
    valid_access m2 chunk b2 (ofs + delta) p := by
  constructor
  · have RANGE := range_perm_inj f m1 m2 b1 ofs
      (ofs + size_chunk chunk) Cur p b2 delta MINJ VALID.1 MAP
    have HEND : ofs + size_chunk chunk + delta =
        ofs + delta + size_chunk chunk := by omega
    rw [HEND] at RANGE
    exact RANGE
  · exact _root_.Int.dvd_add VALID.2
      (MINJ.mi_align b1 b2 delta chunk ofs p MAP
        (range_perm_max m1 b1 ofs (ofs + size_chunk chunk)
          Cur p VALID.1))

@[rocq_alias Mem.getN_inj]
theorem getN_inj (f : meminj) (m1 m2 : mem) (b1 b2 : block)
    (delta : _root_.Int) (MINJ : mem_inj f m1 m2)
    (MAP : f b1 = some (b2, delta)) (n : Nat) (ofs : _root_.Int)
    (RPERM : range_perm m1 b1 ofs (ofs + Int.ofNat n)
      Cur Readable) :
    List.Forall₂ (memval_inject f)
      (getN n ofs (PMap.get b1 m1.mem_contents))
      (getN n (ofs + delta) (PMap.get b2 m2.mem_contents)) := by
  induction n generalizing ofs with
  | zero => exact .nil
  | succ n IH =>
      apply List.Forall₂.cons
      · apply MINJ.mi_memval b1 ofs b2 delta MAP
        exact RPERM ofs (by omega) (by simp)
      · have RANGE_TAIL : range_perm m1 b1 (ofs + 1)
            (ofs + 1 + Int.ofNat n) Cur Readable := by
          intro ofs' HLO HHI
          apply RPERM ofs' (by omega)
          have HEND : ofs + Int.ofNat (n + 1) =
              ofs + 1 + Int.ofNat n := by
            simp
            omega
          rw [HEND]
          exact HHI
        have TAIL := IH (ofs + 1) RANGE_TAIL
        have HOFS : ofs + 1 + delta = ofs + delta + 1 := by omega
        rw [← HOFS]
        exact TAIL

@[rocq_alias Mem.long_proj_long_fragment]
theorem long_proj_long_fragment (q : quantity) (l : List memval)
    (i : int64) (LONG : proj_value q l = Vlong i) :
    l.all is_long_mv = true := by
  have CHECK_ALL : ∀ (n : Nat) (mvs : List memval),
      check_value n (Vlong i) q mvs = true →
      mvs.all is_long_mv = true := by
    intro n
    induction n with
    | zero =>
        intro mvs CHECK
        cases mvs with
        | nil => rfl
        | cons mv mvs => contradiction
    | succ n IH =>
        intro mvs CHECK
        cases mvs with
        | nil => contradiction
        | cons mv mvs =>
            cases mv with
            | Undef => contradiction
            | Byte b => contradiction
            | Fragment v q0 n0 =>
                have PARTS :
                    (((Vlong i : val) = v ∧ q = q0) ∧ n = n0) ∧
                      check_value n (Vlong i) q mvs = true := by
                  simpa only [check_value, Bool.and_eq_true,
                    decide_eq_true_eq] using CHECK
                rcases PARTS with
                  ⟨⟨⟨HV, HQ⟩, HN⟩, CHECK_TAIL⟩
                subst v
                simp only [List.all_cons, is_long_mv, Bool.true_and]
                exact IH mvs CHECK_TAIL
  unfold proj_value at LONG
  cases l with
  | nil => contradiction
  | cons mv l =>
      cases mv with
      | Undef => contradiction
      | Byte b => contradiction
      | Fragment v q0 n =>
          cases HCHECK : check_value (size_quantity_nat q) v q
              (memval.Fragment v q0 n :: l) with
          | false =>
              simp only [HCHECK, Bool.false_eq_true, if_false] at LONG
              contradiction
          | true =>
              simp only [HCHECK, if_pos] at LONG
              cases LONG
              exact CHECK_ALL (size_quantity_nat q)
                (memval.Fragment (Vlong i) q0 n :: l) HCHECK

@[rocq_alias Mem.long_proj_intptr_fragment]
theorem long_proj_intptr_fragment (l : List memval) (i : int64)
    (SF : Archi.ptr64 = true) (LONG : proj_value Q64 l = Vlong i) :
    l.all is_intptr_mv = true := by
  have CHECK_ALL : ∀ (n : Nat) (mvs : List memval),
      check_value n (Vlong i) Q64 mvs = true →
      mvs.all is_intptr_mv = true := by
    intro n
    induction n with
    | zero =>
        intro mvs CHECK
        cases mvs with
        | nil => rfl
        | cons mv mvs => contradiction
    | succ n IH =>
        intro mvs CHECK
        cases mvs with
        | nil => contradiction
        | cons mv mvs =>
            cases mv with
            | Undef => contradiction
            | Byte b => contradiction
            | Fragment v q0 n0 =>
                have PARTS :
                    (((Vlong i : val) = v ∧ Q64 = q0) ∧ n = n0) ∧
                      check_value n (Vlong i) Q64 mvs = true := by
                  simpa only [check_value, Bool.and_eq_true,
                    decide_eq_true_eq] using CHECK
                rcases PARTS with
                  ⟨⟨⟨HV, HQ⟩, HN⟩, CHECK_TAIL⟩
                subst v
                subst q0
                simp only [List.all_cons, is_intptr_mv, SF,
                  decide_true, Bool.true_and]
                exact IH mvs CHECK_TAIL
  unfold proj_value at LONG
  cases l with
  | nil => contradiction
  | cons mv l =>
      cases mv with
      | Undef => contradiction
      | Byte b => contradiction
      | Fragment v q0 n =>
          cases HCHECK : check_value (size_quantity_nat Q64) v Q64
              (memval.Fragment v q0 n :: l) with
          | false =>
              simp only [HCHECK, Bool.false_eq_true, if_false] at LONG
              contradiction
          | true =>
              simp only [HCHECK, if_pos] at LONG
              cases LONG
              exact CHECK_ALL (size_quantity_nat Q64)
                (memval.Fragment (Vlong i) q0 n :: l) HCHECK

@[rocq_alias Mem.ptr_proj_ptr_fragment]
theorem ptr_proj_ptr_fragment (l : List memval) (b : block)
    (ofs : ptrofs) (PTR : proj_value Q64 l = Vptr b ofs) :
    l.all is_ptr_mv = true := by
  have CHECK_ALL : ∀ (n : Nat) (mvs : List memval),
      check_value n (Vptr b ofs) Q64 mvs = true →
      mvs.all is_ptr_mv = true := by
    intro n
    induction n with
    | zero =>
        intro mvs CHECK
        cases mvs with
        | nil => rfl
        | cons mv mvs => contradiction
    | succ n IH =>
        intro mvs CHECK
        cases mvs with
        | nil => contradiction
        | cons mv mvs =>
            cases mv with
            | Undef => contradiction
            | Byte byte => contradiction
            | Fragment v q0 n0 =>
                have PARTS :
                    (((Vptr b ofs : val) = v ∧ Q64 = q0) ∧ n = n0) ∧
                      check_value n (Vptr b ofs) Q64 mvs = true := by
                  simpa only [check_value, Bool.and_eq_true,
                    decide_eq_true_eq] using CHECK
                rcases PARTS with
                  ⟨⟨⟨HV, HQ⟩, HN⟩, CHECK_TAIL⟩
                subst v
                subst q0
                simp only [List.all_cons, is_ptr_mv, Archi.ptr64,
                  if_true, decide_true, Bool.true_and]
                exact IH mvs CHECK_TAIL
  unfold proj_value at PTR
  cases l with
  | nil => contradiction
  | cons mv l =>
      cases mv with
      | Undef => contradiction
      | Byte byte => contradiction
      | Fragment v q0 n =>
          cases HCHECK : check_value (size_quantity_nat Q64) v Q64
              (memval.Fragment v q0 n :: l) with
          | false =>
              simp only [HCHECK, Bool.false_eq_true, if_false] at PTR
              contradiction
          | true =>
              simp only [HCHECK, if_pos] at PTR
              cases PTR
              exact CHECK_ALL (size_quantity_nat Q64)
                (memval.Fragment (Vptr b ofs) q0 n :: l) HCHECK

@[rocq_alias Mem.change_check_fail_normalize_mvs_same]
theorem change_check_fail_normalize_mvs_same (chunk : memory_chunk)
    (mvs : List memval) (UNCHANGE : change_check chunk mvs = false)
    (m1 m2 : mem) :
    normalize_mvs chunk m1 mvs = normalize_mvs chunk m2 mvs := by
  unfold change_check at UNCHANGE
  rw [Bool.and_eq_false_iff] at UNCHANGE
  rcases UNCHANGE with LEFT | LAST
  · rw [Bool.and_eq_false_iff] at LEFT
    rcases LEFT with NORMAL | BYTES
    · simp [normalize_mvs, NORMAL]
    · have ALL_BYTES : mvs.all is_byte_mv = true := by
        simpa using BYTES
      rw [normalize_mvs_pure chunk m1 mvs (Or.inr ALL_BYTES)]
      rw [normalize_mvs_pure chunk m2 mvs (Or.inr ALL_BYTES)]
  · unfold qarchi at LAST
    simp only [Archi.ptr64, if_true] at LAST
    have SAME_NORMALIZATION :
        (if is_mixed_mvs mvs = true then
            mvs.map (decodeNormalizeMv m1) else mvs) =
          (if is_mixed_mvs mvs = true then
            mvs.map (decodeNormalizeMv m2) else mvs) := by
      by_cases MIX : is_mixed_mvs mvs = true
      · simp only [MIX, if_true]
        have MIXED : mvs.all is_ptrlike_mv = true ∧
            mvs.all is_ptr_mv = false := by
          unfold is_mixed_mvs at MIX
          simp only [Bool.and_eq_true] at MIX
          refine ⟨MIX.1, ?_⟩
          cases PTRS : mvs.all is_ptr_mv <;> simp_all
        rcases MIXED with ⟨PTRLIKE, NOTPTR⟩
        cases PROJ : proj_value Q64 mvs with
        | Vundef =>
            have HAS_UNDEF : undef_in_bytes mvs = true := by
              simpa [PROJ] using LAST
            unfold undef_in_bytes at HAS_UNDEF
            rw [List.any_eq_true] at HAS_UNDEF
            rcases HAS_UNDEF with ⟨mv, MEM, UNDEF⟩
            have LIKE := List.all_eq_true.mp PTRLIKE mv MEM
            cases mv <;> simp_all [is_ptrlike_mv, is_intptr_mv,
              is_ptr_mv, is_byte_mv, Archi.ptr64]
        | Vint i =>
            exfalso
            unfold proj_value at PROJ
            cases mvs with
            | nil => contradiction
            | cons mv tail =>
                cases mv with
                | Undef => contradiction
                | Byte b => contradiction
                | Fragment v q n =>
                    by_cases CHECK : check_value (size_quantity_nat Q64)
                        v Q64 (memval.Fragment v q n :: tail) = true
                    · simp only [CHECK, if_pos] at PROJ
                      subst v
                      simp [is_ptrlike_mv, is_intptr_mv, is_ptr_mv,
                        is_byte_mv, Archi.ptr64] at PTRLIKE
                    · simp only [CHECK, Bool.false_eq_true,
                        if_false] at PROJ
                      contradiction
        | Vlong i =>
            have INTPTR := long_proj_intptr_fragment mvs i
              (by simp [Archi.ptr64]) PROJ
            exact intptr_normalize_mvs_same_aux2 mvs INTPTR m1 m2
        | Vfloat f =>
            exfalso
            unfold proj_value at PROJ
            cases mvs with
            | nil => contradiction
            | cons mv tail =>
                cases mv with
                | Undef => contradiction
                | Byte b => contradiction
                | Fragment v q n =>
                    by_cases CHECK : check_value (size_quantity_nat Q64)
                        v Q64 (memval.Fragment v q n :: tail) = true
                    · simp only [CHECK, if_pos] at PROJ
                      subst v
                      simp [is_ptrlike_mv, is_intptr_mv, is_ptr_mv,
                        is_byte_mv, Archi.ptr64] at PTRLIKE
                    · simp only [CHECK, Bool.false_eq_true,
                        if_false] at PROJ
                      contradiction
        | Vsingle f =>
            exfalso
            unfold proj_value at PROJ
            cases mvs with
            | nil => contradiction
            | cons mv tail =>
                cases mv with
                | Undef => contradiction
                | Byte b => contradiction
                | Fragment v q n =>
                    by_cases CHECK : check_value (size_quantity_nat Q64)
                        v Q64 (memval.Fragment v q n :: tail) = true
                    · simp only [CHECK, if_pos] at PROJ
                      subst v
                      simp [is_ptrlike_mv, is_intptr_mv, is_ptr_mv,
                        is_byte_mv, Archi.ptr64] at PTRLIKE
                    · simp only [CHECK, Bool.false_eq_true,
                        if_false] at PROJ
                      contradiction
        | Vptr b ofs =>
            have PTRS := ptr_proj_ptr_fragment mvs b ofs PROJ
            rw [PTRS] at NOTPTR
            contradiction
      · simp [MIX]
    unfold normalize_mvs normalize_check
    cases chunk <;>
      simp only [Archi.ptr64, Bool.true_and, Bool.not_true,
        Bool.false_and, Bool.false_eq_true, if_false]
    all_goals exact SAME_NORMALIZATION

@[rocq_alias Mem.ptrlike_inject_ptrlike]
theorem ptrlike_inject_ptrlike (f : meminj) (vl1 vl2 : List memval)
    (MVINJ : List.Forall₂ (memval_inject f) vl1 vl2)
    (UNDEF : memval.Undef ∉ vl1)
    (UNDEF' : ∀ q n, memval.Fragment Vundef q n ∉ vl1) :
    vl1.all is_ptrlike_mv = vl2.all is_ptrlike_mv := by
  induction MVINJ with
  | nil => rfl
  | @cons mv1 mv2 vl1 vl2 HEAD TAIL IH =>
      have UNDEF_TAIL : memval.Undef ∉ vl1 := by
        intro IN
        exact UNDEF (List.mem_cons_of_mem _ IN)
      have UNDEF_TAIL' : ∀ q n,
          memval.Fragment Vundef q n ∉ vl1 := by
        intro q n IN
        exact UNDEF' q n (List.mem_cons_of_mem _ IN)
      have TAIL_EQ := IH UNDEF_TAIL UNDEF_TAIL'
      cases HEAD with
      | memval_inject_byte b =>
          simp only [List.all_cons, is_ptrlike_mv, is_intptr_mv,
            is_ptr_mv, is_byte_mv, Bool.false_or, Bool.or_true,
            Bool.true_and]
          exact TAIL_EQ
      | memval_inject_frag v1 v2 q n VALUE_INJECT =>
          have HEAD_EQ :
              is_ptrlike_mv (memval.Fragment v1 q n) =
                is_ptrlike_mv (memval.Fragment v2 q n) := by
            cases VALUE_INJECT with
            | inject_int i => rfl
            | inject_long i => rfl
            | inject_float x => rfl
            | inject_single x => rfl
            | inject_ptr b1 ofs1 b2 ofs2 delta MAP OFS => rfl
            | val_inject_undef v2 =>
                exact False.elim (UNDEF' q n List.mem_cons_self)
          simp only [List.all_cons]
          rw [HEAD_EQ, TAIL_EQ]
      | memval_inject_undef mv2 =>
          exact False.elim (UNDEF List.mem_cons_self)

@[rocq_alias Mem.intptr_inject_intptr]
theorem intptr_inject_intptr (f : meminj) (vl1 vl2 : List memval)
    (MVINJ : List.Forall₂ (memval_inject f) vl1 vl2)
    (UNDEF : memval.Undef ∉ vl1)
    (UNDEF' : ∀ q n, memval.Fragment Vundef q n ∉ vl1) :
    vl1.all is_intptr_mv = vl2.all is_intptr_mv := by
  induction MVINJ with
  | nil => rfl
  | @cons mv1 mv2 vl1 vl2 HEAD TAIL IH =>
      have UNDEF_TAIL : memval.Undef ∉ vl1 := by
        intro IN
        exact UNDEF (List.mem_cons_of_mem _ IN)
      have UNDEF_TAIL' : ∀ q n,
          memval.Fragment Vundef q n ∉ vl1 := by
        intro q n IN
        exact UNDEF' q n (List.mem_cons_of_mem _ IN)
      have TAIL_EQ := IH UNDEF_TAIL UNDEF_TAIL'
      cases HEAD with
      | memval_inject_byte b =>
          simp only [List.all_cons, is_intptr_mv, Bool.false_and]
      | memval_inject_frag v1 v2 q n VALUE_INJECT =>
          have HEAD_EQ :
              is_intptr_mv (memval.Fragment v1 q n) =
                is_intptr_mv (memval.Fragment v2 q n) := by
            cases VALUE_INJECT with
            | inject_int i => rfl
            | inject_long i => rfl
            | inject_float x => rfl
            | inject_single x => rfl
            | inject_ptr b1 ofs1 b2 ofs2 delta MAP OFS => rfl
            | val_inject_undef v2 =>
                exact False.elim (UNDEF' q n List.mem_cons_self)
          simp only [List.all_cons]
          rw [HEAD_EQ, TAIL_EQ]
      | memval_inject_undef mv2 =>
          exact False.elim (UNDEF List.mem_cons_self)

@[rocq_alias Mem.ptr_inject_ptr]
theorem ptr_inject_ptr (f : meminj) (vl1 vl2 : List memval)
    (MVINJ : List.Forall₂ (memval_inject f) vl1 vl2)
    (UNDEF : memval.Undef ∉ vl1)
    (UNDEF' : ∀ q n, memval.Fragment Vundef q n ∉ vl1) :
    vl1.all is_ptr_mv = vl2.all is_ptr_mv := by
  induction MVINJ with
  | nil => rfl
  | @cons mv1 mv2 vl1 vl2 HEAD TAIL IH =>
      have UNDEF_TAIL : memval.Undef ∉ vl1 := by
        intro IN
        exact UNDEF (List.mem_cons_of_mem _ IN)
      have UNDEF_TAIL' : ∀ q n,
          memval.Fragment Vundef q n ∉ vl1 := by
        intro q n IN
        exact UNDEF' q n (List.mem_cons_of_mem _ IN)
      have TAIL_EQ := IH UNDEF_TAIL UNDEF_TAIL'
      cases HEAD with
      | memval_inject_byte b =>
          simp only [List.all_cons, is_ptr_mv, Bool.false_and]
      | memval_inject_frag v1 v2 q n VALUE_INJECT =>
          have HEAD_EQ :
              is_ptr_mv (memval.Fragment v1 q n) =
                is_ptr_mv (memval.Fragment v2 q n) := by
            cases VALUE_INJECT with
            | inject_int i => rfl
            | inject_long i => rfl
            | inject_float x => rfl
            | inject_single x => rfl
            | inject_ptr b1 ofs1 b2 ofs2 delta MAP OFS => rfl
            | val_inject_undef v2 =>
                exact False.elim (UNDEF' q n List.mem_cons_self)
          simp only [List.all_cons]
          rw [HEAD_EQ, TAIL_EQ]
      | memval_inject_undef mv2 =>
          exact False.elim (UNDEF List.mem_cons_self)

@[rocq_alias Mem.byte_inject_byte]
theorem byte_inject_byte (f : meminj) (vl1 vl2 : List memval)
    (MVINJ : List.Forall₂ (memval_inject f) vl1 vl2)
    (UNDEF : memval.Undef ∉ vl1)
    (UNDEF' : ∀ q n, memval.Fragment Vundef q n ∉ vl1) :
    vl1.all is_byte_mv = vl2.all is_byte_mv := by
  induction MVINJ with
  | nil => rfl
  | @cons mv1 mv2 vl1 vl2 HEAD TAIL IH =>
      have UNDEF_TAIL : memval.Undef ∉ vl1 := by
        intro IN
        exact UNDEF (List.mem_cons_of_mem _ IN)
      have UNDEF_TAIL' : ∀ q n,
          memval.Fragment Vundef q n ∉ vl1 := by
        intro q n IN
        exact UNDEF' q n (List.mem_cons_of_mem _ IN)
      have TAIL_EQ := IH UNDEF_TAIL UNDEF_TAIL'
      cases HEAD with
      | memval_inject_byte b =>
          simp only [List.all_cons, is_byte_mv, Bool.true_and]
          exact TAIL_EQ
      | memval_inject_frag v1 v2 q n VALUE_INJECT =>
          simp only [List.all_cons, is_byte_mv, Bool.false_and]
      | memval_inject_undef mv2 =>
          exact False.elim (UNDEF List.mem_cons_self)

@[rocq_alias Mem.mix_inject_mix]
theorem mix_inject_mix (f : meminj) (vl1 vl2 : List memval)
    (MVINJ : List.Forall₂ (memval_inject f) vl1 vl2)
    (UNDEF : memval.Undef ∉ vl1)
    (UNDEF' : ∀ q n, memval.Fragment Vundef q n ∉ vl1) :
    is_mixed_mvs vl1 = is_mixed_mvs vl2 := by
  unfold is_mixed_mvs
  rw [ptrlike_inject_ptrlike f vl1 vl2 MVINJ UNDEF UNDEF',
    ptr_inject_ptr f vl1 vl2 MVINJ UNDEF UNDEF']

@[rocq_alias Mem.proj_value_undef_frag]
theorem proj_value_undef_frag (q' : quantity) (n : Nat)
    (q : quantity) (vl : List memval)
    (FRAG : memval.Fragment Vundef q' n ∈ vl) :
    proj_value q vl = Vundef := by
  have VALUE_UNDEF : ∀ (k : Nat) (v : val) (q0 : quantity)
      (mvs : List memval), check_value k v q0 mvs = true →
      memval.Fragment Vundef q' n ∈ mvs → v = Vundef := by
    intro k
    induction k with
    | zero =>
        intro v q0 mvs CHECK IN
        cases mvs with
        | nil => simp only [List.not_mem_nil] at IN
        | cons mv mvs => contradiction
    | succ k IH =>
        intro v q0 mvs CHECK IN
        cases mvs with
        | nil => simp only [List.not_mem_nil] at IN
        | cons mv mvs =>
            cases mv with
            | Undef => contradiction
            | Byte b => contradiction
            | Fragment v0 q1 n0 =>
                have PARTS :
                    ((v = v0 ∧ q0 = q1) ∧ k = n0) ∧
                      check_value k v q0 mvs = true := by
                  simpa only [check_value, Bool.and_eq_true,
                    decide_eq_true_eq] using CHECK
                rcases PARTS with
                  ⟨⟨⟨HV, HQ⟩, HN⟩, CHECK_TAIL⟩
                rcases List.mem_cons.mp IN with HEAD | IN_TAIL
                · cases HEAD
                  exact HV
                · exact IH v q0 mvs CHECK_TAIL IN_TAIL
  unfold proj_value
  cases vl with
  | nil => simp at FRAG
  | cons mv vl =>
      cases mv with
      | Undef => rfl
      | Byte b => rfl
      | Fragment v q0 n0 =>
          cases HCHECK : check_value (size_quantity_nat q) v q
              (memval.Fragment v q0 n0 :: vl) with
          | false =>
              simp only [HCHECK, Bool.false_eq_true, if_false]
          | true =>
              have HV : v = Vundef := VALUE_UNDEF
                (size_quantity_nat q) v q
                (memval.Fragment v q0 n0 :: vl) HCHECK FRAG
              simp only [HCHECK, if_pos]
              exact HV

@[rocq_alias Mem.mixed_ptrlikes]
theorem mixed_ptrlikes (mvs : List memval)
    (MIX : is_mixed_mvs mvs = true) :
    mvs.all is_ptrlike_mv = true := by
  unfold is_mixed_mvs at MIX
  rw [Bool.and_eq_true] at MIX
  exact MIX.1

@[rocq_alias Mem.normalize_result_fragments]
theorem normalize_result_fragments (mvs : List memval) (m : mem)
    (FRAG : (mvs.map (decodeNormalizeMv m)).all is_frag_mv = true) :
    mvs.map (decodeNormalizeMv m) = mvs := by
  induction mvs with
  | nil => rfl
  | cons mv mvs IH =>
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at FRAG
      rcases FRAG with ⟨HEAD, TAIL⟩
      have TAIL_EQ : mvs.map (decodeNormalizeMv m) = mvs := IH TAIL
      change decodeNormalizeMv m mv :: mvs.map (decodeNormalizeMv m) = mv :: mvs
      rw [TAIL_EQ]
      congr 1
      cases mv with
      | Undef => contradiction
      | Byte b => contradiction
      | Fragment v q n =>
          simp only [decodeNormalizeMv] at HEAD ⊢
          cases HTO : to_int v m with
          | none =>
              rfl
          | some v' =>
              simp only at HEAD ⊢
              cases HGET : (rev_if_be_mv (encode_val (val2chunk v') v'))[n]? with
              | none =>
                  rfl
              | some mv' =>
                  simp only at HEAD ⊢
                  have HEAD' : is_frag_mv mv' = true := by
                    simpa only [HTO, HGET] using HEAD
                  have HIN : mv' ∈
                      rev_if_be_mv (encode_val (val2chunk v') v') :=
                    List.mem_of_getElem? HGET
                  cases v with
                  | Vundef => contradiction
                  | Vint i =>
                      simp only [to_int, Option.some.injEq] at HTO
                      subst v'
                      cases mv' with
                      | Undef =>
                          simp only [is_frag_mv, Bool.false_eq_true] at HEAD'
                      | Byte b =>
                          simp only [is_frag_mv, Bool.false_eq_true] at HEAD'
                      | Fragment v'' q' n' =>
                          have HIN' : memval.Fragment v'' q' n' ∈
                              inj_bytes (encode_int 4 (Int.unsigned i)) := by
                            simpa only [val2chunk, encode_val, rev_if_be_mv,
                              Archi.big_endian, Bool.false_eq_true, if_false,
                              List.mem_reverse] using HIN
                          exact (inj_bytes_no_fragment' v'' q' n'
                            (encode_int 4 (Int.unsigned i)) HIN').elim
                  | Vlong i =>
                      simp only [to_int, Option.some.injEq] at HTO
                      subst v'
                      cases mv' with
                      | Undef =>
                          simp only [is_frag_mv, Bool.false_eq_true] at HEAD'
                      | Byte b =>
                          simp only [is_frag_mv, Bool.false_eq_true] at HEAD'
                      | Fragment v'' q' n' =>
                          have HIN' : memval.Fragment v'' q' n' ∈
                              inj_bytes (encode_int 8 (Int64.unsigned i)) := by
                            simpa only [val2chunk, encode_val, rev_if_be_mv,
                              Archi.big_endian, Bool.false_eq_true, if_false,
                              List.mem_reverse] using HIN
                          exact (inj_bytes_no_fragment' v'' q' n'
                            (encode_int 8 (Int64.unsigned i)) HIN').elim
                  | Vfloat f => contradiction
                  | Vsingle f => contradiction
                  | Vptr b ofs =>
                      simp only [to_int, ptr2int_v] at HTO
                      cases HPTR : ptr2int b (Ptrofs.unsigned ofs) m with
                      | none =>
                          simp only [HPTR] at HTO
                          cases HTO
                      | some z =>
                          simp only [HPTR, Archi.ptr64, if_true,
                            Option.some.injEq] at HTO
                          subst v'
                          cases mv' with
                          | Undef =>
                              simp only [is_frag_mv,
                                Bool.false_eq_true] at HEAD'
                          | Byte b =>
                              simp only [is_frag_mv,
                                Bool.false_eq_true] at HEAD'
                          | Fragment v'' q' n' =>
                              have HIN' : memval.Fragment v'' q' n' ∈
                                  inj_bytes (encode_int 8
                                    (Int64.unsigned (Int64.repr z))) := by
                                simpa only [val2chunk, encode_val,
                                  rev_if_be_mv, Archi.big_endian,
                                  Bool.false_eq_true, if_false,
                                  List.mem_reverse] using HIN
                              exact (inj_bytes_no_fragment' v'' q' n'
                                (encode_int 8
                                  (Int64.unsigned (Int64.repr z))) HIN').elim

@[rocq_alias Mem.not_bytes_proj_bytes_fail]
theorem not_bytes_proj_bytes_fail (vl : List memval)
    (MIXED : vl.all is_byte_mv = false) : proj_bytes vl = none := by
  induction vl with
  | nil => contradiction
  | cons mv vl IH =>
      cases mv with
      | Undef => rfl
      | Byte b =>
          simp only [List.all_cons, is_byte_mv, Bool.true_and] at MIXED
          change (proj_bytes vl).map (b :: ·) = none
          rw [IH MIXED]
          rfl
      | Fragment v q n => rfl

@[rocq_alias Mem.not_bytes_proj_bytes_iff]
theorem not_bytes_proj_bytes_iff (vl : List memval) :
    proj_bytes vl = none ↔ vl.all is_byte_mv = false := by
  constructor
  · intro PROJ
    induction vl with
    | nil => contradiction
    | cons mv vl IH =>
        cases mv with
        | Undef => rfl
        | Fragment v q n => rfl
        | Byte b =>
            have PROJ_TAIL : proj_bytes vl = none := by
              change (proj_bytes vl).map (b :: ·) = none at PROJ
              cases HP : proj_bytes vl with
              | none => rfl
              | some bl =>
                  have BAD : (some (b :: bl) : Option (List byte)) = none := by
                    simpa only [HP, Option.map_some] using PROJ
                  cases BAD
            simp only [List.all_cons, is_byte_mv, Bool.true_and]
            exact IH PROJ_TAIL
  · exact not_bytes_proj_bytes_fail vl

@[rocq_alias Mem.mixed_check_value]
theorem mixed_check_value (byte : memval) (bytes : List memval)
    (n : Nat) (v : val) (q : quantity)
    (MIXED : is_mixed_mvs_old (byte :: bytes) = true) :
    check_value n v q (byte :: bytes) = false := by
  have CHECK_VAL_NE (k : Nat) (v0 : val) (q0 : quantity)
      (n0 : Nat) (tail : List memval) (NE : v ≠ v0) :
      check_value (k + 1) v q
        (memval.Fragment v0 q0 n0 :: tail) = false := by
    unfold check_value
    have DEC : @decide (v = v0) (Val.eq v v0) = false :=
      (@decide_eq_false_iff_not (v = v0) (Val.eq v v0)).mpr NE
    rw [DEC]
    rfl
  have CHECK_Q_NE (k : Nat) (q0 : quantity) (n0 : Nat)
      (tail : List memval) (NE : q ≠ q0) :
      check_value (k + 1) v q
        (memval.Fragment v q0 n0 :: tail) = false := by
    unfold check_value
    have DEC_V : @decide (v = v) (Val.eq v v) = true :=
      (@decide_eq_true_iff (v = v) (Val.eq v v)).mpr rfl
    have DEC_Q : @decide (q = q0) (quantity_eq q q0) = false :=
      (@decide_eq_false_iff_not (q = q0) (quantity_eq q q0)).mpr NE
    rw [DEC_V, DEC_Q]
    rfl
  have CHECK_N_NE (k n0 : Nat) (tail : List memval)
      (NE : k ≠ n0) :
      check_value (k + 1) v q
        (memval.Fragment v q n0 :: tail) = false := by
    unfold check_value
    have DEC_V : @decide (v = v) (Val.eq v v) = true :=
      (@decide_eq_true_iff (v = v) (Val.eq v v)).mpr rfl
    have DEC_Q : @decide (q = q) (quantity_eq q q) = true :=
      (@decide_eq_true_iff (q = q) (quantity_eq q q)).mpr rfl
    have DEC_N : decide (k = n0) = false :=
      decide_eq_false_iff_not.mpr NE
    rw [DEC_V, DEC_Q, DEC_N]
    rfl
  have CHECK_HEAD_SAME (k : Nat) (tail : List memval) :
      check_value (k + 1) v q (memval.Fragment v q k :: tail) =
        check_value k v q tail := by
    change (@decide (v = v) (Val.eq v v) &&
      @decide (q = q) (quantity_eq q q) && decide (k = k) &&
        check_value k v q tail) = check_value k v q tail
    have DEC_V : @decide (v = v) (Val.eq v v) = true :=
      (@decide_eq_true_iff (v = v) (Val.eq v v)).mpr rfl
    have DEC_Q : @decide (q = q) (quantity_eq q q) = true :=
      (@decide_eq_true_iff (q = q) (quantity_eq q q)).mpr rfl
    have DEC_N : decide (k = k) = true := decide_eq_true_iff.mpr rfl
    rw [DEC_V, DEC_Q, DEC_N]
    rfl
  induction n generalizing byte bytes with
  | zero => rfl
  | succ n IH =>
      cases byte with
      | Undef => rfl
      | Byte b => rfl
      | Fragment v0 q0 n0 =>
          cases bytes with
          | nil =>
              cases v0 <;> cases q0 <;>
                simp [is_mixed_mvs_old, is_ptrlike_mv, is_intptr_mv,
                  is_ptr_mv, is_byte_mv, Archi.ptr64] at MIXED
          | cons mv bytes =>
              by_cases HV : v = v0
              · subst v0
                by_cases HQ : q = q0
                · subst q0
                  by_cases HN : n = n0
                  · subst n0
                    have MIXED_PARTS := MIXED
                    unfold is_mixed_mvs_old at MIXED_PARTS
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at MIXED_PARTS
                    rcases MIXED_PARTS with
                      ⟨⟨⟨PTRLIKE_WHOLE, NOT_BYTES_WHOLE⟩,
                        NOT_PTR_WHOLE⟩, NOT_INTPTR_WHOLE⟩
                    have PTRLIKE_TAIL :
                        (mv :: bytes).all is_ptrlike_mv = true := by
                      apply List.all_eq_true.mpr
                      intro x IN
                      exact (List.all_eq_true.mp PTRLIKE_WHOLE) x
                        (List.mem_cons_of_mem _ IN)
                    cases MIXED_TAIL : is_mixed_mvs_old (mv :: bytes) with
                    | true =>
                        have TAIL_RESULT :
                            check_value n v q (mv :: bytes) = false :=
                          IH mv bytes MIXED_TAIL
                        rw [CHECK_HEAD_SAME n (mv :: bytes)]
                        exact TAIL_RESULT
                    | false =>
                        cases BYTES_TAIL : (mv :: bytes).all is_byte_mv with
                        | true =>
                            have MV_BYTE : is_byte_mv mv = true :=
                              (List.all_eq_true.mp BYTES_TAIL) mv
                                List.mem_cons_self
                            have TAIL_RESULT :
                                check_value n v q (mv :: bytes) = false := by
                              cases mv with
                              | Undef =>
                                  simp only [is_byte_mv,
                                    Bool.false_eq_true] at MV_BYTE
                              | Byte b => cases n <;> rfl
                              | Fragment v1 q1 n1 =>
                                  simp only [is_byte_mv,
                                    Bool.false_eq_true] at MV_BYTE
                            rw [CHECK_HEAD_SAME n (mv :: bytes)]
                            exact TAIL_RESULT
                        | false =>
                            cases PTR_TAIL : (mv :: bytes).all is_ptr_mv with
                            | true =>
                                have TAIL_RESULT :
                                    check_value n v q (mv :: bytes) = false := by
                                  cases n with
                                  | zero => rfl
                                  | succ k =>
                                      cases mv with
                                      | Undef => rfl
                                      | Byte b => rfl
                                      | Fragment v1 q1 n1 =>
                                          by_cases HV1 : v = v1
                                          · subst v1
                                            by_cases HQ1 : q = q1
                                            · subst q1
                                              by_cases HN1 : k = n1
                                              · subst n1
                                                have MV_PTR :
                                                    is_ptr_mv
                                                      (memval.Fragment v q k) =
                                                        true :=
                                                  (List.all_eq_true.mp PTR_TAIL)
                                                    (memval.Fragment v q k)
                                                    List.mem_cons_self
                                                have HEAD_PTR :
                                                    is_ptr_mv
                                                      (memval.Fragment v q
                                                        (Nat.succ k)) = true := by
                                                  have PTR_INDEX :
                                                      is_ptr_mv
                                                        (memval.Fragment v q
                                                          (Nat.succ k)) =
                                                        is_ptr_mv
                                                          (memval.Fragment v q k) := by
                                                    cases v <;> rfl
                                                  rw [PTR_INDEX]
                                                  exact MV_PTR
                                                have ALL_PTR_WHOLE :
                                                    (memval.Fragment v q
                                                      (Nat.succ k) ::
                                                        memval.Fragment v q k ::
                                                          bytes).all
                                                        is_ptr_mv = true := by
                                                  apply List.all_eq_true.mpr
                                                  intro x IN
                                                  rcases List.mem_cons.mp IN with
                                                    rfl | IN
                                                  · exact HEAD_PTR
                                                  · exact (List.all_eq_true.mp
                                                      PTR_TAIL) x IN
                                                rw [NOT_PTR_WHOLE] at ALL_PTR_WHOLE
                                                contradiction
                                              · exact CHECK_N_NE k n1 bytes HN1
                                            · exact CHECK_Q_NE k q1 n1 bytes HQ1
                                          · exact CHECK_VAL_NE k v1 q1 n1 bytes HV1
                                rw [CHECK_HEAD_SAME n (mv :: bytes)]
                                exact TAIL_RESULT
                            | false =>
                                cases INTPTR_TAIL : (mv :: bytes).all
                                    is_intptr_mv with
                                | true =>
                                    have TAIL_RESULT :
                                        check_value n v q (mv :: bytes) = false := by
                                      cases n with
                                      | zero => rfl
                                      | succ k =>
                                          cases mv with
                                          | Undef => rfl
                                          | Byte b => rfl
                                          | Fragment v1 q1 n1 =>
                                              by_cases HV1 : v = v1
                                              · subst v1
                                                by_cases HQ1 : q = q1
                                                · subst q1
                                                  by_cases HN1 : k = n1
                                                  · subst n1
                                                    have MV_INTPTR :
                                                        is_intptr_mv
                                                          (memval.Fragment v q k) =
                                                            true :=
                                                      (List.all_eq_true.mp
                                                        INTPTR_TAIL)
                                                        (memval.Fragment v q k)
                                                        List.mem_cons_self
                                                    have HEAD_INTPTR :
                                                        is_intptr_mv
                                                          (memval.Fragment v q
                                                            (Nat.succ k)) =
                                                              true := by
                                                      have INTPTR_INDEX :
                                                          is_intptr_mv
                                                            (memval.Fragment v q
                                                              (Nat.succ k)) =
                                                          is_intptr_mv
                                                            (memval.Fragment v q k) := by
                                                        cases v <;> rfl
                                                      rw [INTPTR_INDEX]
                                                      exact MV_INTPTR
                                                    have ALL_INTPTR_WHOLE :
                                                        (memval.Fragment v q
                                                          (Nat.succ k) ::
                                                            memval.Fragment v q k ::
                                                              bytes).all
                                                            is_intptr_mv = true := by
                                                      apply List.all_eq_true.mpr
                                                      intro x IN
                                                      rcases List.mem_cons.mp IN with
                                                        rfl | IN
                                                      · exact HEAD_INTPTR
                                                      · exact (List.all_eq_true.mp
                                                          INTPTR_TAIL) x IN
                                                    rw [NOT_INTPTR_WHOLE] at ALL_INTPTR_WHOLE
                                                    contradiction
                                                  · exact CHECK_N_NE k n1 bytes HN1
                                                · exact CHECK_Q_NE k q1 n1 bytes HQ1
                                              · exact CHECK_VAL_NE k v1 q1 n1 bytes HV1
                                    rw [CHECK_HEAD_SAME n (mv :: bytes)]
                                    exact TAIL_RESULT
                                | false =>
                                    unfold is_mixed_mvs_old at MIXED_TAIL
                                    simp only [PTRLIKE_TAIL, BYTES_TAIL,
                                      PTR_TAIL, INTPTR_TAIL,
                                      Bool.not_false, Bool.and_true,
                                      Bool.true_eq_false] at MIXED_TAIL
                  · exact CHECK_N_NE n n0 (mv :: bytes) HN
                · exact CHECK_Q_NE n q0 n0 (mv :: bytes) HQ
              · exact CHECK_VAL_NE n v0 q0 n0 (mv :: bytes) HV

@[rocq_alias Mem.mixed_decode_val_undefs]
theorem mixed_decode_val_undefs (vl : List memval) (chunk : memory_chunk)
    (MIXED : is_mixed_mvs_old vl = true) :
    decode_val chunk vl = Vundef := by
  have MIXED_PARTS := MIXED
  unfold is_mixed_mvs_old at MIXED_PARTS
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at MIXED_PARTS
  rcases MIXED_PARTS with
    ⟨⟨⟨PTRLIKE, NOT_BYTES⟩, NOT_PTR⟩, NOT_INTPTR⟩
  have PROJ_BYTES : proj_bytes vl = none :=
    not_bytes_proj_bytes_fail vl NOT_BYTES
  have PROJ_VALUE (q : quantity) : proj_value q vl = Vundef := by
    cases vl with
    | nil =>
        unfold is_mixed_mvs_old at MIXED
        simp only [List.all_nil, Bool.not_true, Bool.and_false,
          Bool.false_eq_true] at MIXED
    | cons byte bytes =>
        cases byte with
        | Undef => rfl
        | Byte b => rfl
        | Fragment v q' n =>
            unfold proj_value
            cases HCHECK : check_value (size_quantity_nat q) v q
                (memval.Fragment v q' n :: bytes) with
            | false =>
                simp only [HCHECK, Bool.false_eq_true, if_false]
            | true =>
                have FAIL := mixed_check_value
                  (memval.Fragment v q' n) bytes
                  (size_quantity_nat q) v q MIXED
                simp only [HCHECK, Bool.true_eq_false] at FAIL
  unfold decode_val
  rw [PROJ_BYTES]
  cases chunk <;>
    simp only [Archi.ptr64, if_true, PROJ_VALUE, Val.load_result]

@[rocq_alias Mem.proj_bytes_fragment]
theorem proj_bytes_fragment (v : val) (q : quantity) (n : Nat)
    (bl : List memval) (IN : memval.Fragment v q n ∈ bl) :
    proj_bytes bl = none := by
  induction bl with
  | nil => simp at IN
  | cons mv bl IH =>
      rcases List.mem_cons.mp IN with HEAD | TAIL
      · subst mv
        rfl
      · cases mv with
        | Undef => rfl
        | Fragment v' q' n' => rfl
        | Byte b =>
            change (proj_bytes bl).map (b :: ·) = none
            rw [IH TAIL]
            rfl

@[rocq_alias Mem.in_undef_normalize_in_undef]
theorem in_undef_normalize_in_undef (chunk : memory_chunk) (m : mem)
    (vl : List memval) (IN : memval.Undef ∈ vl) :
    memval.Undef ∈ normalize_mvs chunk m vl := by
  unfold normalize_mvs
  split
  next NORMALIZE =>
    exact List.mem_map.mpr ⟨memval.Undef, IN, rfl⟩
  next NO_NORMALIZE => exact IN

@[rocq_alias Mem.in_undef_frag_normalize_in_undef]
theorem in_undef_frag_normalize_in_undef (chunk : memory_chunk)
    (m : mem) (vl : List memval) (q : quantity) (n : Nat)
    (IN : memval.Fragment Vundef q n ∈ vl) :
    memval.Fragment Vundef q n ∈ normalize_mvs chunk m vl := by
  unfold normalize_mvs
  split
  next NORMALIZE =>
    exact List.mem_map.mpr ⟨memval.Fragment Vundef q n, IN, rfl⟩
  next NO_NORMALIZE => exact IN

@[rocq_alias Mem.normalized_intptr_undef]
theorem normalized_intptr_undef (chunk : memory_chunk) (m : mem)
    (vl : List memval) (LEN : 0 < vl.length)
    (NC : normalize_check chunk vl = true)
    (IP : (vl.map (decodeNormalizeMv m)).all is_intptr_mv = true) :
    decode_val chunk (vl.map (decodeNormalizeMv m)) = Vundef := by
  have TO_INT_SHAPE (src dst : val) (TO_INT : to_int src m = some dst) :
      (∃ i, dst = Vint i) ∨ ∃ i, dst = Vlong i := by
    cases src with
    | Vundef =>
        simp only [to_int] at TO_INT
        cases TO_INT
    | Vint i =>
        have EQ : Vint i = dst := Option.some.inj TO_INT
        exact Or.inl ⟨i, EQ.symm⟩
    | Vlong i =>
        have EQ : Vlong i = dst := Option.some.inj TO_INT
        exact Or.inr ⟨i, EQ.symm⟩
    | Vfloat f =>
        simp only [to_int] at TO_INT
        cases TO_INT
    | Vsingle f =>
        simp only [to_int] at TO_INT
        cases TO_INT
    | Vptr b ofs =>
        simp only [to_int, ptr2int_v] at TO_INT
        cases HPTR : ptr2int b (Ptrofs.unsigned ofs) m with
        | none =>
            simp only [HPTR] at TO_INT
            cases TO_INT
        | some z =>
            simp only [HPTR, Archi.ptr64, if_true,
              Option.some.injEq] at TO_INT
            exact Or.inr ⟨Int64.repr z, TO_INT.symm⟩
  have ENCODED_BYTES (dst : val)
      (SHAPE : (∃ i, dst = Vint i) ∨ ∃ i, dst = Vlong i) :
      (rev_if_be_mv (encode_val (val2chunk dst) dst)).all is_byte_mv = true := by
    rcases SHAPE with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have ALL := inj_bytes_all_bytes'
        (encode_int 4 (Int.unsigned i))
      simpa only [val2chunk, encode_val, rev_if_be_mv,
        Archi.big_endian, Bool.false_eq_true, if_false,
        List.all_reverse] using ALL
    · have ALL := inj_bytes_all_bytes'
        (encode_int 8 (Int64.unsigned i))
      simpa only [val2chunk, encode_val, rev_if_be_mv,
        Archi.big_endian, Bool.false_eq_true, if_false,
        List.all_reverse] using ALL
  have NOT_BYTES :
      (vl.map (decodeNormalizeMv m)).all is_byte_mv = false := by
    cases vl with
    | nil => simp only [List.length_nil, Nat.lt_irrefl] at LEN
    | cons src rest =>
        have HEAD_IP : is_intptr_mv (decodeNormalizeMv m src) = true :=
          (List.all_eq_true.mp IP) (decodeNormalizeMv m src)
            List.mem_cons_self
        cases HMV : decodeNormalizeMv m src with
        | Undef =>
            simp only [HMV, is_intptr_mv, Bool.false_eq_true] at HEAD_IP
        | Byte b =>
            simp only [HMV, is_intptr_mv, Bool.false_eq_true] at HEAD_IP
        | Fragment v q n =>
            simp only [List.map_cons, HMV, List.all_cons,
              is_byte_mv, Bool.false_and]
  have PROJ_BYTES : proj_bytes (vl.map (decodeNormalizeMv m)) = none :=
    not_bytes_proj_bytes_fail (vl.map (decodeNormalizeMv m)) NOT_BYTES
  have PROJ_VALUE :
      proj_value Q64 (vl.map (decodeNormalizeMv m)) = Vundef := by
    cases vl with
    | nil => simp only [List.length_nil, Nat.lt_irrefl] at LEN
    | cons src rest =>
        have HEAD_IP : is_intptr_mv (decodeNormalizeMv m src) = true :=
          (List.all_eq_true.mp IP) (decodeNormalizeMv m src)
            List.mem_cons_self
        cases src with
        | Undef =>
            simp only [decodeNormalizeMv, is_intptr_mv,
              Bool.false_eq_true] at HEAD_IP
        | Byte b =>
            simp only [decodeNormalizeMv, is_intptr_mv,
              Bool.false_eq_true] at HEAD_IP
        | Fragment srcv srcq srcn =>
            simp only [decodeNormalizeMv] at HEAD_IP ⊢
            cases HTO : to_int srcv m with
            | none =>
                have SRC_IP :
                    is_intptr_mv (memval.Fragment srcv srcq srcn) = true := by
                  simpa only [HTO] using HEAD_IP
                cases srcv with
                | Vundef =>
                    simp only [is_intptr_mv,
                      Bool.false_eq_true] at SRC_IP
                | Vint i =>
                    simp only [to_int] at HTO
                    cases HTO
                | Vlong i =>
                    simp only [to_int] at HTO
                    cases HTO
                | Vfloat f =>
                    simp only [is_intptr_mv,
                      Bool.false_eq_true] at SRC_IP
                | Vsingle f =>
                    simp only [is_intptr_mv,
                      Bool.false_eq_true] at SRC_IP
                | Vptr b ofs =>
                    simp only [is_intptr_mv,
                      Bool.false_eq_true] at SRC_IP
            | some dst =>
                have DST_SHAPE := TO_INT_SHAPE srcv dst HTO
                cases HGET :
                    (rev_if_be_mv (encode_val (val2chunk dst) dst))[srcn]? with
                | some dstmv =>
                    have DST_IP : is_intptr_mv dstmv = true := by
                      simpa only [HTO, HGET] using HEAD_IP
                    have IN : dstmv ∈
                        rev_if_be_mv (encode_val (val2chunk dst) dst) :=
                      List.mem_of_getElem? HGET
                    have DST_BYTE : is_byte_mv dstmv = true :=
                      (List.all_eq_true.mp (ENCODED_BYTES dst DST_SHAPE))
                        dstmv IN
                    cases dstmv with
                    | Undef =>
                        simp only [is_intptr_mv,
                          Bool.false_eq_true] at DST_IP
                    | Byte b =>
                        simp only [is_intptr_mv,
                          Bool.false_eq_true] at DST_IP
                    | Fragment v q n =>
                        simp only [is_byte_mv,
                          Bool.false_eq_true] at DST_BYTE
                | none =>
                    have SRC_IP :
                        is_intptr_mv
                          (memval.Fragment srcv srcq srcn) = true := by
                      simpa only [HTO, HGET] using HEAD_IP
                    cases srcv with
                    | Vundef =>
                        simp only [is_intptr_mv,
                          Bool.false_eq_true] at SRC_IP
                    | Vint i =>
                        simp only [is_intptr_mv, Archi.ptr64,
                          Bool.not_true, Bool.false_and,
                          Bool.false_eq_true] at SRC_IP
                    | Vlong i =>
                        have HQ : srcq = Q64 := by
                          simpa only [is_intptr_mv, Archi.ptr64,
                            Bool.true_and, decide_eq_true_eq] using SRC_IP
                        subst srcq
                        have HDST : dst = Vlong i :=
                          (Option.some.inj HTO).symm
                        subst dst
                        have NORMALIZED_HEAD :
                            decodeNormalizeMv m
                              (memval.Fragment (Vlong i) Q64 srcn) =
                                memval.Fragment (Vlong i) Q64 srcn := by
                          simp only [decodeNormalizeMv, HTO, HGET]
                        change proj_value Q64
                          (decodeNormalizeMv m
                            (memval.Fragment (Vlong i) Q64 srcn) ::
                              rest.map (decodeNormalizeMv m)) = Vundef
                        rw [NORMALIZED_HEAD]
                        unfold proj_value
                        cases HCHECK : check_value (size_quantity_nat Q64)
                            (Vlong i) Q64
                            (memval.Fragment (Vlong i) Q64 srcn ::
                              rest.map (decodeNormalizeMv m)) with
                        | false =>
                            simp only [HCHECK, Bool.false_eq_true, if_false]
                        | true =>
                            have PARTS :
                                (((Vlong i = Vlong i ∧ Q64 = Q64) ∧
                                    7 = srcn) ∧
                                  check_value 7 (Vlong i) Q64
                                    (rest.map (decodeNormalizeMv m)) = true) := by
                              simpa only [size_quantity_nat, check_value,
                                Bool.and_eq_true, decide_eq_true_eq] using HCHECK
                            have INDEX : 7 = srcn := PARTS.1.2
                            subst srcn
                            have OUT_OF_RANGE :
                                (rev_if_be_mv
                                  (encode_val (val2chunk (Vlong i))
                                    (Vlong i))).length ≤ 7 :=
                              List.getElem?_eq_none_iff.mp HGET
                            have ENCODED_LENGTH :
                                (rev_if_be_mv
                                  (encode_val (val2chunk (Vlong i))
                                    (Vlong i))).length = 8 := by
                              simp only [val2chunk, encode_val,
                                rev_if_be_mv, Archi.big_endian,
                                Bool.false_eq_true, if_false,
                                List.length_reverse, length_inj_bytes,
                                encode_int_length]
                            omega
                    | Vfloat f =>
                        simp only [is_intptr_mv,
                          Bool.false_eq_true] at SRC_IP
                    | Vsingle f =>
                        simp only [is_intptr_mv,
                          Bool.false_eq_true] at SRC_IP
                    | Vptr b ofs =>
                        simp only [is_intptr_mv,
                          Bool.false_eq_true] at SRC_IP
  cases chunk with
  | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned |
      Mfloat32 | Mfloat64 =>
      simp only [normalize_check, Bool.false_eq_true] at NC
  | Mint32 | Many32 =>
      simp only [normalize_check, Archi.ptr64, Bool.not_true,
        Bool.false_and, Bool.false_eq_true] at NC
  | Mint64 =>
      unfold decode_val
      rw [PROJ_BYTES]
      simp only [Archi.ptr64, if_true, PROJ_VALUE, Val.load_result]
  | Many64 =>
      unfold decode_val
      rw [PROJ_BYTES]
      simp only [PROJ_VALUE, Val.load_result]

private theorem normalize_ptr_address_repr64 (z delta : _root_.Int)
    (ofs1 ofs2 : ptrofs)
    (OFS : ofs2 = Ptrofs.add ofs1 (Ptrofs.repr delta)) :
    Int64.repr (z - delta + Ptrofs.unsigned ofs2) =
      Int64.repr (z + Ptrofs.unsigned ofs1) := by
  apply word_ext
  simp only [Int64.repr, wordRepr, OFS, Ptrofs.add_unsigned,
    Ptrofs.unsigned_repr_eq]
  have BIT : Archi.ptr64 = true := by simp [Archi.ptr64]
  have MOD : Ptrofs.modulus = wordModulus 64 := by
    simpa only [Int64.modulus] using
      Ptrofs.modulus_eq64 BIT
  rw [← MOD]
  have INNER :
      (Ptrofs.unsigned ofs1 + delta % Ptrofs.modulus) %
          Ptrofs.modulus =
        (Ptrofs.unsigned ofs1 + delta) % Ptrofs.modulus :=
    _root_.Int.add_emod_emod _ _ _
  calc
    (z - delta + (Ptrofs.unsigned ofs1 + delta % Ptrofs.modulus) %
        Ptrofs.modulus) % Ptrofs.modulus =
      ((z - delta) % Ptrofs.modulus +
        ((Ptrofs.unsigned ofs1 + delta % Ptrofs.modulus) %
          Ptrofs.modulus) % Ptrofs.modulus) % Ptrofs.modulus := by
            rw [_root_.Int.add_emod]
    _ = ((z - delta) % Ptrofs.modulus +
        (Ptrofs.unsigned ofs1 + delta) % Ptrofs.modulus) %
          Ptrofs.modulus := by
            rw [_root_.Int.emod_emod, INNER]
    _ = (z - delta + (Ptrofs.unsigned ofs1 + delta)) %
          Ptrofs.modulus := (_root_.Int.add_emod _ _ _).symm
    _ = (z + Ptrofs.unsigned ofs1) % Ptrofs.modulus := by
          congr 1
          omega

private theorem decodeNormalizeMv_byte_inject
    (f : meminj) (m1 m2 : mem)
    (CONC : ∀ b1 b2 delta addr,
      f b1 = some (b2, delta) →
      valid_block m1 b1 →
      PTree.get b1 m1.mem_concrete = some addr →
      PTree.get b2 m2.mem_concrete = some (addr - delta))
    (src tgt : memval) (MVINJ : memval_inject f src tgt)
    (PTRLIKE : is_ptrlike_mv src = true) (i : byte)
    (BYTE : decodeNormalizeMv m1 src = memval.Byte i) :
    decodeNormalizeMv m2 tgt = memval.Byte i := by
  cases MVINJ with
  | memval_inject_byte b =>
      simpa only [decodeNormalizeMv, memval.Byte.injEq] using BYTE
  | memval_inject_undef mv =>
      simp only [is_ptrlike_mv, is_intptr_mv, is_ptr_mv, is_byte_mv,
        Bool.false_or, Bool.false_eq_true] at PTRLIKE
  | memval_inject_frag v1 v2 q n VINJ =>
      cases VINJ with
      | inject_int j =>
          simpa only [decodeNormalizeMv, to_int] using BYTE
      | inject_long j =>
          simpa only [decodeNormalizeMv, to_int] using BYTE
      | inject_float x =>
          simp only [is_ptrlike_mv, is_intptr_mv, is_ptr_mv, is_byte_mv,
            Bool.false_or, Bool.false_eq_true] at PTRLIKE
      | inject_single x =>
          simp only [is_ptrlike_mv, is_intptr_mv, is_ptr_mv, is_byte_mv,
            Bool.false_or, Bool.false_eq_true] at PTRLIKE
      | val_inject_undef v2 =>
          simp only [is_ptrlike_mv, is_intptr_mv, is_ptr_mv, is_byte_mv,
            Bool.false_or, Bool.false_eq_true] at PTRLIKE
      | inject_ptr b1 ofs1 b2 ofs2 delta MAP OFS =>
          unfold decodeNormalizeMv at BYTE ⊢
          simp only [to_int, ptr2int_v] at BYTE ⊢
          cases SOURCE_CONCRETE : PTree.get b1 m1.mem_concrete with
          | none =>
              have SOURCE_PTR :
                  ptr2int b1 (Ptrofs.unsigned ofs1) m1 = none := by
                simp only [ptr2int, SOURCE_CONCRETE, Option.map_none]
              simp only [SOURCE_PTR] at BYTE
              cases BYTE
          | some addr =>
              have SOURCE_VALID : valid_block m1 b1 :=
                concrete_valid m1 b1 addr SOURCE_CONCRETE
              have TARGET_CONCRETE :
                  PTree.get b2 m2.mem_concrete = some (addr - delta) :=
                CONC b1 b2 delta addr MAP SOURCE_VALID SOURCE_CONCRETE
              have SOURCE_PTR :
                  ptr2int b1 (Ptrofs.unsigned ofs1) m1 =
                    some (addr + Ptrofs.unsigned ofs1) := by
                simp only [ptr2int, SOURCE_CONCRETE, Option.map_some]
              have TARGET_PTR :
                  ptr2int b2 (Ptrofs.unsigned ofs2) m2 =
                    some (addr - delta + Ptrofs.unsigned ofs2) := by
                simp only [ptr2int, TARGET_CONCRETE, Option.map_some]
              simp only [SOURCE_PTR, TARGET_PTR, Archi.ptr64, if_true] at BYTE ⊢
              rw [normalize_ptr_address_repr64 addr delta ofs1 ofs2 OFS]
              cases HGET :
                  (rev_if_be_mv
                    (encode_val
                      (val2chunk
                        (Vlong (Int64.repr
                          (addr + Ptrofs.unsigned ofs1))))
                      (Vlong (Int64.repr
                        (addr + Ptrofs.unsigned ofs1)))))[n]? with
              | none =>
                  simp only [HGET] at BYTE
                  cases BYTE
              | some b =>
                  simp only [HGET] at BYTE ⊢
                  exact BYTE

private theorem normalized_proj_bytes_inject
    (f : meminj) (m1 m2 : mem)
    (CONC : ∀ b1 b2 delta addr,
      f b1 = some (b2, delta) →
      valid_block m1 b1 →
      PTree.get b1 m1.mem_concrete = some addr →
      PTree.get b2 m2.mem_concrete = some (addr - delta))
    (vl1 vl2 : List memval)
    (MVINJ : List.Forall₂ (memval_inject f) vl1 vl2)
    (PTRLIKES : vl1.all is_ptrlike_mv = true)
    (l : List byte)
    (BYTES : proj_bytes (vl1.map (decodeNormalizeMv m1)) = some l) :
    proj_bytes (vl2.map (decodeNormalizeMv m2)) = some l := by
  induction MVINJ generalizing l with
  | nil =>
      simp only [List.map_nil, proj_bytes, Option.some.injEq] at BYTES ⊢
      exact BYTES
  | @cons src tgt vl1 vl2 HEAD TAIL IH =>
      have PTRLIKE_PARTS :
          is_ptrlike_mv src = true ∧ vl1.all is_ptrlike_mv = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using PTRLIKES
      cases HSRC : decodeNormalizeMv m1 src with
      | Undef =>
          simp only [List.map_cons, HSRC, proj_bytes] at BYTES
          cases BYTES
      | Fragment v q n =>
          simp only [List.map_cons, HSRC, proj_bytes] at BYTES
          cases BYTES
      | Byte i =>
          have HTGT : decodeNormalizeMv m2 tgt = memval.Byte i :=
            decodeNormalizeMv_byte_inject f m1 m2 CONC src tgt HEAD
              PTRLIKE_PARTS.1 i HSRC
          simp only [List.map_cons, HSRC, HTGT, proj_bytes] at BYTES ⊢
          cases SOURCE_TAIL :
              proj_bytes (vl1.map (decodeNormalizeMv m1)) with
          | none =>
              simp only [SOURCE_TAIL, Option.map_none] at BYTES
              cases BYTES
          | some sourceBytes =>
              simp only [SOURCE_TAIL, Option.map_some,
                Option.some.injEq] at BYTES
              subst l
              rw [IH PTRLIKE_PARTS.2 sourceBytes SOURCE_TAIL]
              rfl

private theorem to_int_result_int_or_long (v dst : val) (m : mem)
    (TO_INT : to_int v m = some dst) :
    (∃ i, dst = Vint i) ∨ ∃ i, dst = Vlong i := by
  cases v with
  | Vundef =>
      simp only [to_int] at TO_INT
      cases TO_INT
  | Vint i =>
      exact Or.inl ⟨i, (Option.some.inj TO_INT).symm⟩
  | Vlong i =>
      exact Or.inr ⟨i, (Option.some.inj TO_INT).symm⟩
  | Vfloat f =>
      simp only [to_int] at TO_INT
      cases TO_INT
  | Vsingle f =>
      simp only [to_int] at TO_INT
      cases TO_INT
  | Vptr b ofs =>
      simp only [to_int, ptr2int_v] at TO_INT
      cases HPTR : ptr2int b (Ptrofs.unsigned ofs) m with
      | none =>
          simp only [HPTR] at TO_INT
          cases TO_INT
      | some z =>
          simp only [HPTR, Archi.ptr64, if_true,
            Option.some.injEq] at TO_INT
          exact Or.inr ⟨Int64.repr z, TO_INT.symm⟩

private theorem encoded_to_int_result_all_bytes (v dst : val) (m : mem)
    (TO_INT : to_int v m = some dst) :
    (rev_if_be_mv (encode_val (val2chunk dst) dst)).all is_byte_mv = true := by
  rcases to_int_result_int_or_long v dst m TO_INT with
    ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have ALL := inj_bytes_all_bytes'
      (encode_int 4 (Int.unsigned i))
    simpa only [val2chunk, encode_val, rev_if_be_mv,
      Archi.big_endian, Bool.false_eq_true, if_false,
      List.all_reverse] using ALL
  · have ALL := inj_bytes_all_bytes'
      (encode_int 8 (Int64.unsigned i))
    simpa only [val2chunk, encode_val, rev_if_be_mv,
      Archi.big_endian, Bool.false_eq_true, if_false,
      List.all_reverse] using ALL

@[rocq_alias Mem.ptr_normalize_mv_result_ptr]
theorem ptr_normalize_mv_result_ptr (m : mem) (mv : memval)
    (PTR : is_ptr_mv (decodeNormalizeMv m mv) = true) :
    is_ptr_mv mv = true := by
  cases mv with
  | Undef => contradiction
  | Byte => contradiction
  | Fragment v q n =>
      simp only [decodeNormalizeMv] at PTR
      cases HTO : to_int v m with
      | none =>
          simp only [HTO] at PTR
          exact PTR
      | some dst =>
          simp only [HTO] at PTR
          cases HGET :
              (rev_if_be_mv (encode_val (val2chunk dst) dst))[n]? with
          | none =>
              simp only [HGET] at PTR
              exact PTR
          | some mv' =>
              simp only [HGET] at PTR
              have IN : mv' ∈
                  rev_if_be_mv (encode_val (val2chunk dst) dst) :=
                List.mem_of_getElem? HGET
              have ALL := encoded_to_int_result_all_bytes v dst m HTO
              have BYTE : is_byte_mv mv' = true :=
                (List.all_eq_true.mp ALL) mv' IN
              cases mv' <;>
                simp only [is_byte_mv, is_ptr_mv, Bool.false_eq_true]
                  at BYTE PTR

@[rocq_alias Mem.ptr_normalize_mvs_result_ptr_aux]
theorem ptr_normalize_mvs_result_ptr_aux (m : mem) (mvs : List memval)
    (PTR : (mvs.map (decodeNormalizeMv m)).all is_ptr_mv = true) :
    mvs.all is_ptr_mv = true := by
  induction mvs with
  | nil => rfl
  | cons mv mvs IH =>
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at PTR ⊢
      exact ⟨ptr_normalize_mv_result_ptr m mv PTR.1, IH PTR.2⟩

@[rocq_alias Mem.ptr_normalize_mvs_result_ptr]
theorem ptr_normalize_mvs_result_ptr (chunk : memory_chunk) (m : mem)
    (mvs : List memval)
    (PTR : (normalize_mvs chunk m mvs).all is_ptr_mv = true) :
    mvs.all is_ptr_mv = true := by
  unfold normalize_mvs at PTR
  split at PTR
  · exact ptr_normalize_mvs_result_ptr_aux m mvs PTR
  · exact PTR

private theorem decodeNormalizeMv_ptrlike (m : mem) (mv : memval)
    (PTRLIKE : is_ptrlike_mv mv = true) :
    is_ptrlike_mv (decodeNormalizeMv m mv) = true := by
  cases mv with
  | Undef =>
      simp only [is_ptrlike_mv, is_intptr_mv, is_ptr_mv, is_byte_mv,
        Bool.false_or, Bool.false_eq_true] at PTRLIKE
  | Byte b =>
      rfl
  | Fragment v q n =>
      unfold decodeNormalizeMv
      cases TO_INT : to_int v m with
      | none =>
          simpa only [TO_INT] using PTRLIKE
      | some dst =>
          cases GET :
              (rev_if_be_mv (encode_val (val2chunk dst) dst))[n]? with
          | none =>
              simpa only [TO_INT, GET] using PTRLIKE
          | some dstmv =>
              have IN : dstmv ∈
                  rev_if_be_mv (encode_val (val2chunk dst) dst) :=
                List.mem_of_getElem? GET
              have BYTE : is_byte_mv dstmv = true :=
                (List.all_eq_true.mp
                  (encoded_to_int_result_all_bytes v dst m TO_INT)) dstmv IN
              cases dstmv with
              | Undef =>
                  simp only [is_byte_mv, Bool.false_eq_true] at BYTE
              | Byte b =>
                  simp only [decodeNormalizeMv, TO_INT, GET,
                    is_ptrlike_mv, is_intptr_mv, is_ptr_mv, is_byte_mv,
                    Bool.false_or, Bool.or_true]
              | Fragment v' q' n' =>
                  simp only [is_byte_mv, Bool.false_eq_true] at BYTE

private theorem normalized_all_ptrlike (m : mem) (vl : List memval)
    (PTRLIKES : vl.all is_ptrlike_mv = true) :
    (vl.map (decodeNormalizeMv m)).all is_ptrlike_mv = true := by
  induction vl with
  | nil => rfl
  | cons mv vl IH =>
      have PARTS :
          is_ptrlike_mv mv = true ∧ vl.all is_ptrlike_mv = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using PTRLIKES
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true]
      exact ⟨decodeNormalizeMv_ptrlike m mv PARTS.1, IH PARTS.2⟩

private theorem normalized_not_all_ptr (m : mem) (vl : List memval)
    (NOT_PTR : vl.all is_ptr_mv = false) :
    (vl.map (decodeNormalizeMv m)).all is_ptr_mv = false := by
  cases NORMALIZED_PTR :
      (vl.map (decodeNormalizeMv m)).all is_ptr_mv with
  | false => rfl
  | true =>
      have NORMALIZED_FRAG :
          (vl.map (decodeNormalizeMv m)).all is_frag_mv = true := by
        apply List.all_eq_true.mpr
        intro mv IN
        have PTR : is_ptr_mv mv = true :=
          (List.all_eq_true.mp NORMALIZED_PTR) mv IN
        cases mv with
        | Undef =>
            simp only [is_ptr_mv, Bool.false_eq_true] at PTR
        | Byte b =>
            simp only [is_ptr_mv, Bool.false_eq_true] at PTR
        | Fragment v q n =>
            rfl
      have NORMALIZED_EQ : vl.map (decodeNormalizeMv m) = vl :=
        normalize_result_fragments vl m NORMALIZED_FRAG
      rw [NORMALIZED_EQ] at NORMALIZED_PTR
      rw [NOT_PTR] at NORMALIZED_PTR
      contradiction

private theorem mixed_normalized_decode_undef
    (chunk : memory_chunk) (m : mem) (vl : List memval)
    (LEN : 0 < vl.length) (MIXED : is_mixed_mvs vl = true)
    (CHUNK : chunk = Mint64 ∨ chunk = Many64)
    (BYTES : proj_bytes (vl.map (decodeNormalizeMv m)) = none) :
    decode_val chunk (vl.map (decodeNormalizeMv m)) = Vundef := by
  have MIXED_PARTS :
      vl.all is_ptrlike_mv = true ∧ vl.all is_ptr_mv = false := by
    unfold is_mixed_mvs at MIXED
    simpa only [Bool.and_eq_true, Bool.not_eq_true'] using MIXED
  have NORMALIZED_PTRLIKE :
      (vl.map (decodeNormalizeMv m)).all is_ptrlike_mv = true :=
    normalized_all_ptrlike m vl MIXED_PARTS.1
  have NORMALIZED_NOT_PTR :
      (vl.map (decodeNormalizeMv m)).all is_ptr_mv = false :=
    normalized_not_all_ptr m vl MIXED_PARTS.2
  cases INTPTR :
      (vl.map (decodeNormalizeMv m)).all is_intptr_mv with
  | true =>
      have NORMALIZE_CHECK : normalize_check chunk vl = true := by
        rcases CHUNK with rfl | rfl <;>
          simp only [normalize_check, Archi.ptr64, Bool.true_and, MIXED]
      exact normalized_intptr_undef chunk m vl LEN NORMALIZE_CHECK INTPTR
  | false =>
      apply mixed_decode_val_undefs (vl.map (decodeNormalizeMv m)) chunk
      have NORMALIZED_NOT_BYTES :
          (vl.map (decodeNormalizeMv m)).all is_byte_mv = false :=
        (not_bytes_proj_bytes_iff
          (vl.map (decodeNormalizeMv m))).mp BYTES
      unfold is_mixed_mvs_old
      simp only [NORMALIZED_PTRLIKE, NORMALIZED_NOT_BYTES,
        NORMALIZED_NOT_PTR, INTPTR, Bool.not_false, Bool.and_true]

private theorem decode_val_eq_undef_of_undef (chunk : memory_chunk)
    (vl : List memval) (UNDEF : memval.Undef ∈ vl) :
    decode_val chunk vl = Vundef := by
  unfold decode_val
  rw [proj_bytes_undef vl UNDEF,
    proj_value_undef Q32 vl UNDEF,
    proj_value_undef Q64 vl UNDEF]
  cases chunk <;>
    simp only [Archi.ptr64, if_true, Val.load_result]

private theorem decode_val_eq_undef_of_undef_frag
    (chunk : memory_chunk) (vl : List memval)
    (q : quantity) (n : Nat)
    (UNDEF : memval.Fragment Vundef q n ∈ vl) :
    decode_val chunk vl = Vundef := by
  unfold decode_val
  rw [proj_bytes_fragment Vundef q n vl UNDEF,
    proj_value_undef_frag q n Q32 vl UNDEF,
    proj_value_undef_frag q n Q64 vl UNDEF]
  cases chunk <;>
    simp only [Archi.ptr64, if_true, Val.load_result]

@[rocq_alias Mem.normalize_mvs_decode_val_inject]
theorem normalize_mvs_decode_val_inject
    (f : meminj) (m1 m2 : mem) (vl1 vl2 : List memval)
    (chunk : memory_chunk) (LEN : 0 < vl1.length)
    (CONC : ∀ b1 b2 delta addr,
      f b1 = some (b2, delta) →
      valid_block m1 b1 →
      PTree.get b1 m1.mem_concrete = some addr →
      PTree.get b2 m2.mem_concrete = some (addr - delta))
    (MVINJ : List.Forall₂ (memval_inject f) vl1 vl2) :
    Val.inject f
      (decode_val chunk (normalize_mvs chunk m1 vl1))
      (decode_val chunk (normalize_mvs chunk m2 vl2)) := by
  by_cases UNDEF : memval.Undef ∈ vl1
  · have NORMALIZED_UNDEF : memval.Undef ∈ normalize_mvs chunk m1 vl1 :=
      in_undef_normalize_in_undef chunk m1 vl1 UNDEF
    rw [decode_val_eq_undef_of_undef chunk
      (normalize_mvs chunk m1 vl1) NORMALIZED_UNDEF]
    exact Val.val_inject_undef _
  by_cases UNDEF_FRAG :
      ∀ q n, memval.Fragment Vundef q n ∉ vl1
  · cases MIXED : is_mixed_mvs vl1 with
    | false =>
        have TARGET_MIXED : is_mixed_mvs vl2 = false := by
          rw [← mix_inject_mix f vl1 vl2 MVINJ UNDEF UNDEF_FRAG]
          exact MIXED
        have SOURCE_NORMALIZE : normalize_mvs chunk m1 vl1 = vl1 := by
          unfold normalize_mvs normalize_check
          cases chunk <;>
            simp only [Archi.ptr64, Bool.not_true, Bool.false_and,
              Bool.true_and, MIXED, Bool.false_eq_true, if_false]
        have TARGET_NORMALIZE : normalize_mvs chunk m2 vl2 = vl2 := by
          unfold normalize_mvs normalize_check
          cases chunk <;>
            simp only [Archi.ptr64, Bool.not_true, Bool.false_and,
              Bool.true_and, TARGET_MIXED, Bool.false_eq_true, if_false]
        rw [SOURCE_NORMALIZE, TARGET_NORMALIZE]
        exact decode_val_inject f vl1 vl2 chunk MVINJ
    | true =>
        have TARGET_MIXED : is_mixed_mvs vl2 = true := by
          rw [← mix_inject_mix f vl1 vl2 MVINJ UNDEF UNDEF_FRAG]
          exact MIXED
        by_cases CHUNK : chunk = Mint64 ∨ chunk = Many64
        · have SOURCE_NORMALIZE :
              normalize_mvs chunk m1 vl1 =
                vl1.map (decodeNormalizeMv m1) := by
            rcases CHUNK with rfl | rfl <;>
              simp only [normalize_mvs, normalize_check, Archi.ptr64,
                Bool.true_and, MIXED, if_true]
          have TARGET_NORMALIZE :
              normalize_mvs chunk m2 vl2 =
                vl2.map (decodeNormalizeMv m2) := by
            rcases CHUNK with rfl | rfl <;>
              simp only [normalize_mvs, normalize_check, Archi.ptr64,
                Bool.true_and, TARGET_MIXED, if_true]
          rw [SOURCE_NORMALIZE, TARGET_NORMALIZE]
          cases SOURCE_BYTES :
              proj_bytes (vl1.map (decodeNormalizeMv m1)) with
          | some bytes =>
              have TARGET_BYTES :
                  proj_bytes (vl2.map (decodeNormalizeMv m2)) = some bytes :=
                normalized_proj_bytes_inject f m1 m2 CONC vl1 vl2 MVINJ
                  (mixed_ptrlikes vl1 MIXED) bytes SOURCE_BYTES
              unfold decode_val
              rw [SOURCE_BYTES, TARGET_BYTES]
              rcases CHUNK with rfl | rfl <;>
                exact Val.inject_long _
          | none =>
              have SOURCE_UNDEF :
                  decode_val chunk (vl1.map (decodeNormalizeMv m1)) = Vundef :=
                mixed_normalized_decode_undef chunk m1 vl1 LEN MIXED
                  CHUNK SOURCE_BYTES
              rw [SOURCE_UNDEF]
              exact Val.val_inject_undef _
        · rw [chunk_normalize_mvs64 chunk m1 vl1
              (by simp [Archi.ptr64]) CHUNK,
            chunk_normalize_mvs64 chunk m2 vl2
              (by simp [Archi.ptr64]) CHUNK]
          exact decode_val_inject f vl1 vl2 chunk MVINJ
  · push_neg at UNDEF_FRAG
    rcases UNDEF_FRAG with ⟨q, n, FRAG⟩
    have NORMALIZED_FRAG :
        memval.Fragment Vundef q n ∈ normalize_mvs chunk m1 vl1 :=
      in_undef_frag_normalize_in_undef chunk m1 vl1 q n FRAG
    rw [decode_val_eq_undef_of_undef_frag chunk
      (normalize_mvs chunk m1 vl1) q n NORMALIZED_FRAG]
    exact Val.val_inject_undef _

@[rocq_alias Mem.load_inj]
theorem load_inj (f : meminj) (m1 m2 : mem) (chunk : memory_chunk)
    (b1 : block) (ofs : _root_.Int) (b2 : block)
    (delta : _root_.Int) (v1 : val)
    (CONC : ∀ b1 b2 delta addr,
      f b1 = some (b2, delta) →
      valid_block m1 b1 →
      PTree.get b1 m1.mem_concrete = some addr →
      PTree.get b2 m2.mem_concrete = some (addr - delta))
    (MINJ : mem_inj f m1 m2)
    (LOAD : load chunk m1 b1 ofs = some v1)
    (MAP : f b1 = some (b2, delta)) :
    ∃ v2, load chunk m2 b2 (ofs + delta) = some v2 ∧
      Val.inject f v1 v2 := by
  let v2 := decode_val chunk
    (normalize_mvs chunk m2
      (getN (size_chunk_nat chunk) (ofs + delta)
        (PMap.get b2 m2.mem_contents)))
  refine ⟨v2, ?_, ?_⟩
  · unfold load
    rw [if_pos (valid_access_inj f m1 m2 b1 b2 delta chunk ofs
      Readable MINJ MAP (load_valid_access m1 chunk b1 ofs v1 LOAD))]
  · have SOURCE_RESULT := load_result m1 chunk b1 ofs v1 LOAD
    rw [SOURCE_RESULT]
    apply normalize_mvs_decode_val_inject f m1 m2
      (getN (size_chunk_nat chunk) ofs
        (PMap.get b1 m1.mem_contents))
      (getN (size_chunk_nat chunk) (ofs + delta)
        (PMap.get b2 m2.mem_contents)) chunk
    · rw [getN_length]
      rcases size_chunk_nat_pos chunk with ⟨n, SIZE⟩
      rw [SIZE]
      omega
    · exact CONC
    · apply getN_inj f m1 m2 b1 b2 delta MINJ MAP
      have SOURCE_VALID := load_valid_access m1 chunk b1 ofs v1 LOAD
      simpa only [size_chunk_conv] using SOURCE_VALID.1

@[rocq_alias Mem.loadbytes_inj]
theorem loadbytes_inj (f : meminj) (m1 m2 : mem)
    (len : _root_.Int) (b1 : block) (ofs : _root_.Int)
    (b2 : block) (delta : _root_.Int) (bytes1 : List memval)
    (MINJ : mem_inj f m1 m2)
    (LOAD : loadbytes m1 b1 ofs len = some bytes1)
    (MAP : f b1 = some (b2, delta)) :
    ∃ bytes2,
      loadbytes m2 b2 (ofs + delta) len = some bytes2 ∧
      List.Forall₂ (memval_inject f) bytes1 bytes2 := by
  unfold loadbytes at LOAD
  split at LOAD
  next SOURCE_PERM =>
    injection LOAD with BYTES
    subst bytes1
    have TARGET_PERM : range_perm m2 b2 (ofs + delta)
        (ofs + delta + len) Cur Readable := by
      have SHIFTED := range_perm_inj f m1 m2 b1 ofs (ofs + len)
        Cur Readable b2 delta MINJ SOURCE_PERM MAP
      have END_EQ : ofs + len + delta = ofs + delta + len := by omega
      rw [END_EQ] at SHIFTED
      exact SHIFTED
    let bytes2 := getN len.toNat (ofs + delta)
      (PMap.get b2 m2.mem_contents)
    refine ⟨bytes2, ?_, ?_⟩
    · unfold loadbytes
      rw [if_pos TARGET_PERM]
    · apply getN_inj f m1 m2 b1 b2 delta MINJ MAP len.toNat ofs
      by_cases NONNEG : 0 ≤ len
      · have CONVERT : _root_.Int.ofNat len.toNat = len :=
          Int.toNat_of_nonneg NONNEG
        rw [CONVERT]
        exact SOURCE_PERM
      · have NONPOS : len ≤ 0 := le_of_not_ge NONNEG
        have NAT_ZERO : len.toNat = 0 := Int.toNat_of_nonpos NONPOS
        have CONVERT : _root_.Int.ofNat len.toNat = 0 := by
          rw [NAT_ZERO]
          exact Int.ofNat_zero
        rw [CONVERT]
        intro q LOWER UPPER
        omega
  next _ => contradiction

@[rocq_alias Mem.setN_inj]
theorem setN_inj (access : _root_.Int → Prop) (delta : _root_.Int)
    (f : meminj) (vl1 vl2 : List memval)
    (INJECT : List.Forall₂ (memval_inject f) vl1 vl2)
    (p : _root_.Int) (c1 c2 : ZMap.t memval)
    (OLD : ∀ q, access q →
      memval_inject f (ZMap.get q c1) (ZMap.get (q + delta) c2)) :
    ∀ q, access q →
      memval_inject f
        (ZMap.get q (setN vl1 p c1))
        (ZMap.get (q + delta) (setN vl2 (p + delta) c2)) := by
  induction INJECT generalizing p c1 c2 with
  | nil =>
      exact OLD
  | cons HEAD TAIL IH =>
      rename_i a b l1 l2
      simp only [setN]
      have SHIFT : p + delta + 1 = (p + 1) + delta := by omega
      rw [SHIFT]
      apply IH (p := p + 1) (c1 := ZMap.set p a c1)
        (c2 := ZMap.set (p + delta) b c2)
      intro q ACCESS
      rw [ZMap.gsspec, ZMap.gsspec]
      by_cases EQ : q = p
      · subst q
        simp only [if_pos rfl]
        exact HEAD
      · have TARGET_NE : q + delta ≠ p + delta := by omega
        simp only [if_neg EQ, if_neg TARGET_NE]
        exact OLD q ACCESS

@[rocq_alias Mem.meminj_no_overlap]
def meminj_no_overlap (f : meminj) (m : mem) : Prop :=
  ∀ b1 b1' delta1 b2 b2' delta2 ofs1 ofs2,
    b1 ≠ b2 →
    f b1 = some (b1', delta1) →
    f b2 = some (b2', delta2) →
    perm m b1 ofs1 Max Nonempty →
    perm m b2 ofs2 Max Nonempty →
    b1' ≠ b2' ∨ ofs1 + delta1 ≠ ofs2 + delta2

@[rocq_alias Mem.store_mapped_inj]
theorem store_mapped_inj (f : meminj) (chunk : memory_chunk)
    (m1 : mem) (b1 : block) (ofs : _root_.Int) (v1 : val) (n1 m2 : mem)
    (b2 : block) (delta : _root_.Int) (v2 : val)
    (MINJ : mem_inj f m1 m2)
    (STORE1 : store chunk m1 b1 ofs v1 = some n1)
    (NO_OVERLAP : meminj_no_overlap f m1)
    (MAP : f b1 = some (b2, delta))
    (VINJ : Val.inject f v1 v2) :
    ∃ n2,
      store chunk m2 b2 (ofs + delta) v2 = some n2 ∧
      mem_inj f n1 n2 := by
  have VALID : valid_access m2 chunk b2 (ofs + delta) Writable :=
    valid_access_inj f m1 m2 b1 b2 delta chunk ofs Writable MINJ MAP
      (store_valid_access_3 chunk m1 b1 ofs v1 n1 STORE1)
  rcases valid_access_store m2 chunk b2 (ofs + delta) v2 VALID with
    ⟨n2, STORE2⟩
  refine ⟨n2, STORE2, ?_⟩
  constructor
  · intro source target d q k p SOURCE_MAP SOURCE_PERM
    apply perm_store_1 chunk m2 b2 (ofs + delta) v2 n2 STORE2
    apply MINJ.mi_perm source target d q k p SOURCE_MAP
    exact perm_store_2 chunk m1 b1 ofs v1 n1 STORE1
      source q k p SOURCE_PERM
  · intro source target d chunk' q p SOURCE_MAP SOURCE_RANGE
    apply MINJ.mi_align source target d chunk' q p SOURCE_MAP
    intro q' LO HI
    exact perm_store_2 chunk m1 b1 ofs v1 n1 STORE1
      source q' Max p (SOURCE_RANGE q' LO HI)
  · intro source q target d SOURCE_MAP SOURCE_PERM
    rw [store_mem_contents chunk m1 b1 ofs v1 n1 STORE1,
      store_mem_contents chunk m2 b2 (ofs + delta) v2 n2 STORE2]
    by_cases SOURCE_EQ : source = b1
    · subst source
      rw [MAP] at SOURCE_MAP
      cases SOURCE_MAP
      rw [PMap.gss, PMap.gss]
      apply setN_inj (fun r => perm m1 b1 r Cur Readable) delta f
        (encode_val chunk v1) (encode_val chunk v2)
        (encode_val_inject f v1 v2 chunk VINJ) ofs
        (PMap.get b1 m1.mem_contents) (PMap.get b2 m2.mem_contents)
      · intro r PERM
        exact MINJ.mi_memval b1 r b2 delta MAP PERM
      · exact perm_store_2 chunk m1 b1 ofs v1 n1 STORE1
          b1 q Cur Readable SOURCE_PERM
    · rw [PMap.gso source b1 _ m1.mem_contents SOURCE_EQ]
      by_cases TARGET_EQ : target = b2
      · subst target
        rw [PMap.gss]
        rw [setN_other]
        · exact MINJ.mi_memval source q b2 d SOURCE_MAP
            (perm_store_2 chunk m1 b1 ofs v1 n1 STORE1
              source q Cur Readable SOURCE_PERM)
        · intro r RANGE
          have RANGE' :
              ofs + delta ≤ r ∧ r < ofs + delta + size_chunk chunk := by
            simpa only [encode_val_length, ← size_chunk_conv] using RANGE
          have SOURCE_OLD_PERM : perm m1 source q Cur Readable :=
            perm_store_2 chunk m1 b1 ofs v1 n1 STORE1
              source q Cur Readable SOURCE_PERM
          have SOURCE_NONEMPTY : perm m1 source q Max Nonempty :=
            perm_cur_max m1 source q Nonempty
              (perm_implies m1 source q Cur Readable Nonempty
                SOURCE_OLD_PERM (perm_any_N Readable))
          have STORED_VALID :=
            store_valid_access_3 chunk m1 b1 ofs v1 n1 STORE1
          have STORED_WRITABLE : perm m1 b1 (r - delta) Cur Writable :=
            STORED_VALID.1 (r - delta) (by omega) (by omega)
          have STORED_NONEMPTY : perm m1 b1 (r - delta) Max Nonempty :=
            perm_cur_max m1 b1 (r - delta) Nonempty
              (perm_implies m1 b1 (r - delta) Cur Writable Nonempty
                STORED_WRITABLE (perm_any_N Writable))
          rcases NO_OVERLAP source b2 d b1 b2 delta q (r - delta)
              SOURCE_EQ SOURCE_MAP MAP SOURCE_NONEMPTY STORED_NONEMPTY with
            TARGET_NE | OFFSET_NE
          · exact (TARGET_NE rfl).elim
          · intro EQ
            apply OFFSET_NE
            omega
      · rw [PMap.gso target b2 _ m2.mem_contents TARGET_EQ]
        exact MINJ.mi_memval source q target d SOURCE_MAP
          (perm_store_2 chunk m1 b1 ofs v1 n1 STORE1
            source q Cur Readable SOURCE_PERM)

@[rocq_alias Mem.storebytes_mapped_inj]
theorem storebytes_mapped_inj (f : meminj) (m1 : mem)
    (b1 : block) (ofs : _root_.Int) (bytes1 : List memval)
    (n1 m2 : mem) (b2 : block) (delta : _root_.Int)
    (bytes2 : List memval) (MINJ : mem_inj f m1 m2)
    (STORE1 : storebytes m1 b1 ofs bytes1 = some n1)
    (NO_OVERLAP : meminj_no_overlap f m1)
    (MAP : f b1 = some (b2, delta))
    (BYTES_INJECT : List.Forall₂ (memval_inject f) bytes1 bytes2) :
    ∃ n2,
      storebytes m2 b2 (ofs + delta) bytes2 = some n2 ∧
      mem_inj f n1 n2 := by
  have LENGTH : bytes1.length = bytes2.length := BYTES_INJECT.length_eq
  have SOURCE_RANGE := storebytes_range_perm m1 b1 ofs bytes1 n1 STORE1
  have TARGET_RANGE : range_perm m2 b2 (ofs + delta)
      (ofs + delta + _root_.Int.ofNat bytes2.length) Cur Writable := by
    have SHIFTED := range_perm_inj f m1 m2 b1 ofs
      (ofs + _root_.Int.ofNat bytes1.length) Cur Writable
      b2 delta MINJ SOURCE_RANGE MAP
    rw [LENGTH] at SHIFTED
    have END_EQ : ofs + _root_.Int.ofNat bytes2.length + delta =
        ofs + delta + _root_.Int.ofNat bytes2.length := by omega
    rw [END_EQ] at SHIFTED
    exact SHIFTED
  let targetStore := range_perm_storebytes m2 b2 (ofs + delta)
    bytes2 TARGET_RANGE
  rcases targetStore with ⟨n2, STORE2⟩
  refine ⟨n2, STORE2, ?_⟩
  refine {
    mi_perm := ?_
    mi_align := ?_
    mi_memval := ?_
  }
  · intro source target d q k p SOURCE_MAP SOURCE_PERM
    apply perm_storebytes_1 m2 b2 (ofs + delta) bytes2 n2 STORE2
      target (q + d) k p
    apply MINJ.mi_perm source target d q k p SOURCE_MAP
    exact perm_storebytes_2 m1 b1 ofs bytes1 n1 STORE1
      source q k p SOURCE_PERM
  · intro source target d chunk q p SOURCE_MAP SOURCE_PERM
    apply MINJ.mi_align source target d chunk q p SOURCE_MAP
    intro r LOWER UPPER
    exact perm_storebytes_2 m1 b1 ofs bytes1 n1 STORE1
      source r Max p (SOURCE_PERM r LOWER UPPER)
  · intro source q target d SOURCE_MAP SOURCE_PERM
    have SOURCE_OLD_PERM : perm m1 source q Cur Readable :=
      perm_storebytes_2 m1 b1 ofs bytes1 n1 STORE1
        source q Cur Readable SOURCE_PERM
    rw [storebytes_mem_contents m1 b1 ofs bytes1 n1 STORE1,
      storebytes_mem_contents m2 b2 (ofs + delta) bytes2 n2 STORE2]
    by_cases SOURCE_EQ : source = b1
    · subst source
      rw [MAP] at SOURCE_MAP
      cases SOURCE_MAP
      rw [PMap.gss, PMap.gss]
      apply setN_inj (fun r => perm m1 b1 r Cur Readable) delta f
        bytes1 bytes2 BYTES_INJECT ofs
        (PMap.get b1 m1.mem_contents) (PMap.get b2 m2.mem_contents)
      · intro r PERM
        exact MINJ.mi_memval b1 r b2 delta MAP PERM
      · exact SOURCE_OLD_PERM
    · rw [PMap.gso source b1 _ m1.mem_contents SOURCE_EQ]
      by_cases TARGET_EQ : target = b2
      · subst target
        rw [PMap.gss]
        rw [setN_other]
        · exact MINJ.mi_memval source q b2 d SOURCE_MAP SOURCE_OLD_PERM
        · intro r RANGE
          have SOURCE_STORED :
              perm m1 b1 (r - delta) Cur Writable :=
            SOURCE_RANGE (r - delta) (by omega) (by
              rw [LENGTH]
              omega)
          have SOURCE_NONEMPTY : perm m1 source q Max Nonempty :=
            perm_cur_max m1 source q Nonempty
              (perm_implies m1 source q Cur Readable Nonempty
                SOURCE_OLD_PERM (perm_any_N Readable))
          have STORED_NONEMPTY :
              perm m1 b1 (r - delta) Max Nonempty :=
            perm_cur_max m1 b1 (r - delta) Nonempty
              (perm_implies m1 b1 (r - delta) Cur Writable Nonempty
                SOURCE_STORED (perm_any_N Writable))
          rcases NO_OVERLAP source b2 d b1 b2 delta q (r - delta)
              SOURCE_EQ SOURCE_MAP MAP SOURCE_NONEMPTY STORED_NONEMPTY with
            TARGET_NE | OFFSET_NE
          · exact (TARGET_NE rfl).elim
          · intro EQ
            apply OFFSET_NE
            omega
      · rw [PMap.gso target b2 _ m2.mem_contents TARGET_EQ]
        exact MINJ.mi_memval source q target d SOURCE_MAP SOURCE_OLD_PERM

@[rocq_alias Mem.extends']
structure extends' (m1 m2 : mem) : Prop where
  mext_next : m1.nextblock = m2.nextblock
  mext_inj : mem_inj inject_id m1 m2
  mext_perm_inv : ∀ b ofs k p,
    perm m2 b ofs k p →
    perm m1 b ofs k p ∨ ¬perm m1 b ofs Max Nonempty
  mext_concrete : ∀ b addr,
    valid_block m1 b →
    PTree.get b m1.mem_concrete = some addr →
    PTree.get b m2.mem_concrete = some addr

@[rocq_alias Mem.extends]
abbrev «extends» := extends'

@[rocq_alias Mem.extends_refl]
theorem extends_refl (m : mem) : «extends» m m := by
  constructor
  · rfl
  · constructor
    · intro b1 b2 delta ofs k p MAP PERM
      change some (b1, (0 : Int)) = some (b2, delta) at MAP
      have HPAIR : (b1, (0 : Int)) = (b2, delta) :=
        Option.some.inj MAP
      have HB : b1 = b2 := congrArg Prod.fst HPAIR
      have HDELTA : (0 : Int) = delta := congrArg Prod.snd HPAIR
      cases HB
      cases HDELTA
      rw [_root_.Int.add_zero]
      exact PERM
    · intro b1 b2 delta chunk ofs p MAP RPERM
      change some (b1, (0 : Int)) = some (b2, delta) at MAP
      have HPAIR : (b1, (0 : Int)) = (b2, delta) :=
        Option.some.inj MAP
      have HDELTA : (0 : Int) = delta := congrArg Prod.snd HPAIR
      cases HDELTA
      exact dvd_zero (align_chunk chunk)
    · intro b1 ofs b2 delta MAP PERM
      change some (b1, (0 : Int)) = some (b2, delta) at MAP
      have HPAIR : (b1, (0 : Int)) = (b2, delta) :=
        Option.some.inj MAP
      have HB : b1 = b2 := congrArg Prod.fst HPAIR
      have HDELTA : (0 : Int) = delta := congrArg Prod.snd HPAIR
      cases HB
      cases HDELTA
      rw [_root_.Int.add_zero]
      change memval_lessdef
        (ZMap.get ofs (PMap.get b1 m.mem_contents))
        (ZMap.get ofs (PMap.get b1 m.mem_contents))
      exact memval_lessdef_refl _
  · intro b ofs k p PERM
    exact Or.inl PERM
  · intro b addr VALID CONCRETE
    exact CONCRETE

@[rocq_alias Mem.valid_block_extends]
theorem valid_block_extends (m1 m2 : mem) (b : block)
    (MEXT : «extends» m1 m2) :
    valid_block m1 b ↔ valid_block m2 b := by
  unfold valid_block
  rw [MEXT.mext_next]

@[rocq_alias Mem.range_perm_extends]
theorem range_perm_extends (m1 m1' : mem)
    (MEXT : «extends» m1 m1') (b : block) (ofs : Int)
    (chunk : memory_chunk) (k : perm_kind)
    (RPERM : ∀ o, ofs ≤ o → o < ofs + size_chunk chunk →
      ∃ p : permission, PMap.get b m1.mem_access o k = some p) :
    ∀ o, ofs ≤ o → o < ofs + size_chunk chunk →
      ∃ p : permission, PMap.get b m1'.mem_access o k = some p := by
  intro o HLO HHI
  rcases RPERM o HLO HHI with ⟨p, ACCESS⟩
  have PERM : perm m1 b o k p := by
    unfold perm perm_order'
    rw [ACCESS]
    exact perm_refl p
  have PERM' : perm m1' b (o + 0) k p :=
    MEXT.mext_inj.mi_perm b b 0 o k p rfl PERM
  rw [_root_.Int.add_zero] at PERM'
  unfold perm perm_order' at PERM'
  cases ACCESS' : PMap.get b m1'.mem_access o k with
  | none =>
      rw [ACCESS'] at PERM'
      exact False.elim PERM'
  | some p' => exact ⟨p', rfl⟩

@[rocq_alias Mem.perm_extends]
theorem perm_extends (m1 m2 : mem) (b : block) (ofs : _root_.Int)
    (k : perm_kind) (p : permission) (MEXT : «extends» m1 m2)
    (PERM : perm m1 b ofs k p) : perm m2 b ofs k p := by
  have TARGET := MEXT.mext_inj.mi_perm b b 0 ofs k p rfl PERM
  simpa only [_root_.Int.add_zero] using TARGET

@[rocq_alias Mem.perm_extends_inv]
theorem perm_extends_inv (m1 m2 : mem) (b : block) (ofs : _root_.Int)
    (k : perm_kind) (p : permission) (MEXT : «extends» m1 m2)
    (PERM : perm m2 b ofs k p) :
    perm m1 b ofs k p ∨ ¬perm m1 b ofs Max Nonempty := by
  exact MEXT.mext_perm_inv b ofs k p PERM

@[rocq_alias Mem.valid_access_extends]
theorem valid_access_extends (m1 m2 : mem) (chunk : memory_chunk)
    (b : block) (ofs : _root_.Int) (p : permission)
    (MEXT : «extends» m1 m2)
    (ACCESS : valid_access m1 chunk b ofs p) :
    valid_access m2 chunk b ofs p := by
  constructor
  · intro ofs' LOW HIGH
    exact perm_extends m1 m2 b ofs' Cur p MEXT
      (ACCESS.1 ofs' LOW HIGH)
  · exact ACCESS.2

@[rocq_alias Mem.valid_pointer_extends]
theorem valid_pointer_extends (m1 m2 : mem) (b : block)
    (ofs : _root_.Int) (MEXT : «extends» m1 m2)
    (VALID : valid_pointer m1 b ofs = true) :
    valid_pointer m2 b ofs = true := by
  rw [valid_pointer_valid_access] at VALID ⊢
  exact valid_access_extends m1 m2 Mint8unsigned b ofs Nonempty MEXT VALID

@[rocq_alias Mem.weak_valid_pointer_extends]
theorem weak_valid_pointer_extends (m1 m2 : mem) (b : block)
    (ofs : _root_.Int) (MEXT : «extends» m1 m2)
    (VALID : weak_valid_pointer m1 b ofs = true) :
    weak_valid_pointer m2 b ofs = true := by
  rw [weak_valid_pointer_spec] at VALID ⊢
  cases VALID with
  | inl VALID => exact Or.inl (valid_pointer_extends m1 m2 b ofs MEXT VALID)
  | inr VALID =>
      exact Or.inr (valid_pointer_extends m1 m2 b (ofs - 1) MEXT VALID)

@[rocq_alias Mem.denormalize_extends]
theorem denormalize_extends (m : mem) (z : _root_.Int) (m' : mem)
    (b : block) (ofs : _root_.Int) (MEXT : «extends» m m')
    (DENO : denormalize z m = some (b, ofs)) :
    denormalize z m' = some (b, ofs) := by
  rcases denormalize_info z m b ofs DENO with
    ⟨caddr, VALID, CONCRETE, OFFSET, PERM, RANGE, ADDRESS⟩
  apply ptr2int_to_denormalize_max b ofs m' z
  · unfold ptr2int
    rw [MEXT.mext_concrete b caddr VALID CONCRETE]
    simp only [Option.map_some, Option.some.injEq]
    omega
  · exact RANGE
  · exact perm_extends m m' b ofs Max Nonempty MEXT PERM

@[rocq_alias Mem.denormalize_valid_access_extends]
theorem denormalize_valid_access_extends (m : mem) (z : _root_.Int)
    (m' : mem) (b : block) (ofs : _root_.Int)
    (MEXT : «extends» m m')
    (DENO : denormalize z m = some (b, ofs))
    (chunk : memory_chunk) (p : permission)
    (ACCESS : valid_access m chunk b ofs p) :
    denormalize z m' = some (b, ofs) ∧
      valid_access m' chunk b ofs p := by
  constructor
  · exact denormalize_extends m z m' b ofs MEXT DENO
  · exact valid_access_extends m m' chunk b ofs p MEXT ACCESS

@[rocq_alias Mem.load_extends]
theorem load_extends (chunk : memory_chunk) (m1 m2 : mem) (b : block)
    (ofs : _root_.Int) (v1 : val) (MEXT : «extends» m1 m2)
    (LOAD : load chunk m1 b ofs = some v1) :
    ∃ v2, load chunk m2 b ofs = some v2 ∧ Val.lessdef v1 v2 := by
  have CONC : ∀ b1 b2 delta addr,
      inject_id b1 = some (b2, delta) →
      valid_block m1 b1 →
      PTree.get b1 m1.mem_concrete = some addr →
      PTree.get b2 m2.mem_concrete = some (addr - delta) := by
    intro b1 b2 delta addr MAP VALID CONCRETE
    change some (b1, (0 : _root_.Int)) = some (b2, delta) at MAP
    have PAIR : (b1, (0 : _root_.Int)) = (b2, delta) :=
      Option.some.inj MAP
    have BLOCK : b1 = b2 := congrArg Prod.fst PAIR
    have DELTA : (0 : _root_.Int) = delta := congrArg Prod.snd PAIR
    subst b2
    subst delta
    simpa only [_root_.Int.sub_zero] using
      MEXT.mext_concrete b1 addr VALID CONCRETE
  rcases load_inj inject_id m1 m2 chunk b ofs b 0 v1
      CONC MEXT.mext_inj LOAD rfl with ⟨v2, LOAD', INJECT⟩
  refine ⟨v2, ?_, ?_⟩
  · simpa only [_root_.Int.add_zero] using LOAD'
  · exact (val_inject_id v1 v2).1 INJECT

@[rocq_alias Mem.load_extends_backward]
theorem load_extends_backward (chunk : memory_chunk) (m1 m2 : mem)
    (b : block) (ofs : _root_.Int) (v2 : val)
    (MEXT : «extends» m1 m2)
    (LOADTGT : load chunk m2 b ofs = some v2) :
    (∃ v1, load chunk m1 b ofs = some v1 ∧ Val.lessdef v1 v2) ∨
      load chunk m1 b ofs = none := by
  cases LOADSRC : load chunk m1 b ofs with
  | none =>
      exact Or.inr rfl
  | some v1 =>
      rcases load_extends chunk m1 m2 b ofs v1 MEXT LOADSRC with
        ⟨v2', LOADTGT', LESS⟩
      have VALUE : v2' = v2 := Option.some.inj (LOADTGT'.symm.trans LOADTGT)
      subst v2'
      exact Or.inl ⟨v1, rfl, LESS⟩

@[rocq_alias Mem.to_ptr_extends]
theorem to_ptr_extends (m : mem) (v v' : val) (m' : mem) (v'' : val)
    (MEXT : «extends» m m') (LESS : Val.lessdef v v')
    (TOPTR : to_ptr v m = some v'') :
    to_ptr v' m' = some v'' := by
  cases LESS with
  | lessdef_undef _ => simp [to_ptr] at TOPTR
  | lessdef_refl _ =>
      cases v with
      | Vundef => simp [to_ptr] at TOPTR
      | Vint i => simp [to_ptr, Archi.ptr64] at TOPTR
      | Vfloat f => simp [to_ptr] at TOPTR
      | Vsingle f => simp [to_ptr] at TOPTR
      | Vptr b ofs => simpa [to_ptr] using TOPTR
      | Vlong i =>
          simp only [to_ptr, Archi.ptr64, if_true] at TOPTR ⊢
          cases NULL : Int64.eq i Int64.zero with
          | true => simpa only [NULL, if_true] using TOPTR
          | false =>
              simp only [NULL, Bool.false_eq_true, if_false] at TOPTR ⊢
              cases DENO : denormalize (Int64.unsigned i) m with
              | none => simp [DENO] at TOPTR
              | some p =>
                  rcases p with ⟨b, ofs⟩
                  have TARGET := denormalize_extends m (Int64.unsigned i)
                    m' b ofs MEXT DENO
                  simpa only [DENO, TARGET, Option.map_some] using TOPTR

@[rocq_alias Mem.to_int_extends]
theorem to_int_extends (m : mem) (v v' : val) (m' : mem) (v'' : val)
    (MEXT : «extends» m m') (LESS : Val.lessdef v v')
    (TOINT : to_int v m = some v'') :
    to_int v' m' = some v'' := by
  cases LESS with
  | lessdef_undef _ => simp [to_int] at TOINT
  | lessdef_refl _ =>
      cases v with
      | Vundef => simp [to_int] at TOINT
      | Vfloat f => simp [to_int] at TOINT
      | Vsingle f => simp [to_int] at TOINT
      | Vint i => simpa [to_int] using TOINT
      | Vlong i => simpa [to_int] using TOINT
      | Vptr b ofs =>
          change ptr2int_v (Vptr b ofs) m = some v'' at TOINT
          change ptr2int_v (Vptr b ofs) m' = some v''
          cases CONCRETE : PTree.get b m.mem_concrete with
          | none => simp [ptr2int_v, ptr2int, CONCRETE] at TOINT
          | some caddr =>
              have VALID := concrete_valid m b caddr CONCRETE
              have TARGET := MEXT.mext_concrete b caddr VALID CONCRETE
              simpa [ptr2int_v, ptr2int, CONCRETE, TARGET] using TOINT

@[rocq_alias Mem.loadv_extends]
theorem loadv_extends (chunk : memory_chunk) (m1 m2 : mem)
    (addr1 addr2 v1 : val) (MEXT : «extends» m1 m2)
    (LOAD : loadv chunk m1 addr1 = some v1)
    (LESS : Val.lessdef addr1 addr2) :
    ∃ v2, loadv chunk m2 addr2 = some v2 ∧ Val.lessdef v1 v2 := by
  unfold loadv at LOAD ⊢
  cases TOPTR : to_ptr addr1 m1 with
  | none =>
      rw [TOPTR] at LOAD
      cases LOAD
  | some ptr =>
      cases ptr with
      | Vundef =>
          rw [TOPTR] at LOAD
          cases LOAD
      | Vint i =>
          rw [TOPTR] at LOAD
          cases LOAD
      | Vlong i =>
          rw [TOPTR] at LOAD
          cases LOAD
      | Vfloat f =>
          rw [TOPTR] at LOAD
          cases LOAD
      | Vsingle f =>
          rw [TOPTR] at LOAD
          cases LOAD
      | Vptr b ofs =>
          rw [TOPTR] at LOAD
          have TARGETPTR := to_ptr_extends m1 addr1 addr2 m2
            (Vptr b ofs) MEXT LESS TOPTR
          rw [TARGETPTR]
          exact load_extends chunk m1 m2 b (Ptrofs.unsigned ofs) v1
            MEXT LOAD

@[rocq_alias Mem.loadbytes_extends]
theorem loadbytes_extends (m1 m2 : mem) (b : block)
    (ofs len : _root_.Int) (bytes1 : List memval)
    (MEXT : «extends» m1 m2)
    (LOAD : loadbytes m1 b ofs len = some bytes1) :
    ∃ bytes2, loadbytes m2 b ofs len = some bytes2 ∧
      List.Forall₂ memval_lessdef bytes1 bytes2 := by
  rcases loadbytes_inj inject_id m1 m2 len b ofs b 0 bytes1
      MEXT.mext_inj LOAD rfl with
    ⟨bytes2, TARGET, LESS⟩
  refine ⟨bytes2, ?_, ?_⟩
  · simpa only [_root_.Int.add_zero] using TARGET
  · exact LESS

@[rocq_alias Mem._weak_valid_pointer_extends]
theorem _weak_valid_pointer_extends (m1 m1' : mem)
    (MEXT : «extends» m1 m1') (b : block) (ofs : Int)
    (k : perm_kind)
    (WVLD : _weak_valid_pointer m1.mem_access b ofs k) :
    _weak_valid_pointer m1'.mem_access b ofs k := by
  unfold _weak_valid_pointer _valid_pointer at WVLD ⊢
  rcases WVLD with WVLD | WVLD
  · exact Or.inl (by
      have PERM : perm m1' b (ofs + 0) k Nonempty :=
        MEXT.mext_inj.mi_perm b b 0 ofs k Nonempty rfl WVLD
      rw [_root_.Int.add_zero] at PERM
      exact PERM)
  · exact Or.inr (by
      have PERM : perm m1' b ((ofs - 1) + 0) k Nonempty :=
        MEXT.mext_inj.mi_perm b b 0 (ofs - 1) k Nonempty rfl WVLD
      rw [_root_.Int.add_zero] at PERM
      exact PERM)

@[rocq_alias Mem.inject']
structure inject' (f : meminj) (m1 m2 : mem) : Prop where
  mi_inj : mem_inj f m1 m2
  mi_freeblocks : ∀ b, ¬valid_block m1 b → f b = none
  mi_mappedblocks : ∀ b b' delta,
    f b = some (b', delta) → valid_block m2 b'
  mi_no_overlap : meminj_no_overlap f m1
  mi_representable : ∀ b b' delta ofs,
    f b = some (b', delta) →
    (perm m1 b (Ptrofs.unsigned ofs) Max Nonempty ∨
      perm m1 b (Ptrofs.unsigned ofs - 1) Max Nonempty) →
    delta ≥ 0 ∧
      0 ≤ Ptrofs.unsigned ofs + delta ∧
      Ptrofs.unsigned ofs + delta ≤ Ptrofs.max_unsigned
  mi_perm_inv : ∀ b1 ofs b2 delta k p,
    f b1 = some (b2, delta) →
    perm m2 b2 (ofs + delta) k p →
    perm m1 b1 ofs k p ∨ ¬perm m1 b1 ofs Max Nonempty
  mi_src_concrete_public : ∀ b1 b2 delta addr,
    f b1 = some (b2, delta) →
    PTree.get b1 m1.mem_concrete = some addr →
    PTree.get b2 m2.mem_concrete = some (addr - delta)
  mi_src_concrete_private : ∀ b,
    f b = none → PTree.get b m1.mem_concrete = none

@[rocq_alias Mem.inject]
abbrev inject := inject'

@[rocq_alias Mem.valid_block_inject_1]
theorem valid_block_inject_1 (f : meminj) (m1 m2 : mem)
    (b1 b2 : block) (delta : _root_.Int)
    (MAP : f b1 = some (b2, delta)) (INJECT : inject f m1 m2) :
    valid_block m1 b1 := by
  by_contra INVALID
  have NONE := INJECT.mi_freeblocks b1 INVALID
  rw [NONE] at MAP
  contradiction

@[rocq_alias Mem.valid_block_inject_2]
theorem valid_block_inject_2 (f : meminj) (m1 m2 : mem)
    (b1 b2 : block) (delta : _root_.Int)
    (MAP : f b1 = some (b2, delta)) (INJECT : inject f m1 m2) :
    valid_block m2 b2 :=
  INJECT.mi_mappedblocks b1 b2 delta MAP

@[rocq_alias Mem.perm_inject]
theorem perm_inject (f : meminj) (m1 m2 : mem) (b1 b2 : block)
    (delta ofs : _root_.Int) (k : perm_kind) (p : permission)
    (MAP : f b1 = some (b2, delta)) (INJECT : inject f m1 m2)
    (PERM : perm m1 b1 ofs k p) : perm m2 b2 (ofs + delta) k p :=
  INJECT.mi_inj.mi_perm b1 b2 delta ofs k p MAP PERM

@[rocq_alias Mem.perm_inject_inv]
theorem perm_inject_inv (f : meminj) (m1 m2 : mem) (b1 : block)
    (ofs : _root_.Int) (b2 : block) (delta : _root_.Int)
    (k : perm_kind) (p : permission) (INJECT : inject f m1 m2)
    (MAP : f b1 = some (b2, delta))
    (PERM : perm m2 b2 (ofs + delta) k p) :
    perm m1 b1 ofs k p ∨ ¬perm m1 b1 ofs Max Nonempty :=
  INJECT.mi_perm_inv b1 ofs b2 delta k p MAP PERM

@[rocq_alias Mem.range_perm_inject]
theorem range_perm_inject (f : meminj) (m1 m2 : mem)
    (b1 b2 : block) (delta lo hi : _root_.Int)
    (k : perm_kind) (p : permission)
    (MAP : f b1 = some (b2, delta)) (INJECT : inject f m1 m2)
    (PERM : range_perm m1 b1 lo hi k p) :
    range_perm m2 b2 (lo + delta) (hi + delta) k p :=
  range_perm_inj f m1 m2 b1 lo hi k p b2 delta INJECT.mi_inj PERM MAP

@[rocq_alias Mem.valid_access_inject]
theorem valid_access_inject (f : meminj) (m1 m2 : mem)
    (chunk : memory_chunk) (b1 : block) (ofs : _root_.Int)
    (b2 : block) (delta : _root_.Int) (p : permission)
    (MAP : f b1 = some (b2, delta)) (INJECT : inject f m1 m2)
    (VALID : valid_access m1 chunk b1 ofs p) :
    valid_access m2 chunk b2 (ofs + delta) p :=
  valid_access_inj f m1 m2 b1 b2 delta chunk ofs p
    INJECT.mi_inj MAP VALID

@[rocq_alias Mem.load_inject]
theorem load_inject (f : meminj) (m1 m2 : mem)
    (chunk : memory_chunk) (b1 : block) (ofs : _root_.Int)
    (b2 : block) (delta : _root_.Int) (v1 : val)
    (INJECT : inject f m1 m2)
    (LOAD : load chunk m1 b1 ofs = some v1)
    (MAP : f b1 = some (b2, delta)) :
    ∃ v2, load chunk m2 b2 (ofs + delta) = some v2 ∧
      Val.inject f v1 v2 := by
  apply load_inj f m1 m2 chunk b1 ofs b2 delta v1
  · intro source target delta addr MAP _ SOURCE_CONCRETE
    exact INJECT.mi_src_concrete_public source target delta addr
      MAP SOURCE_CONCRETE
  · exact INJECT.mi_inj
  · exact LOAD
  · exact MAP

@[rocq_alias Mem.load_inject_backward]
theorem load_inject_backward (f : meminj) (m1 m2 : mem)
    (chunk : memory_chunk) (b1 : block) (ofs : _root_.Int)
    (b2 : block) (delta : _root_.Int) (v2 : val)
    (INJECT : inject f m1 m2)
    (LOADTGT : load chunk m2 b2 (ofs + delta) = some v2)
    (MAP : f b1 = some (b2, delta)) :
    (∃ v1, load chunk m1 b1 ofs = some v1 ∧ Val.inject f v1 v2) ∨
      load chunk m1 b1 ofs = none := by
  cases LOADSRC : load chunk m1 b1 ofs with
  | none => exact Or.inr rfl
  | some v1 =>
      rcases load_inject f m1 m2 chunk b1 ofs b2 delta v1
          INJECT LOADSRC MAP with ⟨v2', LOADTGT', VALUE⟩
      have RESULT : v2' = v2 := Option.some.inj
        (LOADTGT'.symm.trans LOADTGT)
      subst v2'
      exact Or.inl ⟨v1, rfl, VALUE⟩

@[rocq_alias Mem.loadbytes_inject]
theorem loadbytes_inject (f : meminj) (m1 m2 : mem)
    (b1 : block) (ofs len : _root_.Int) (b2 : block)
    (delta : _root_.Int) (bytes1 : List memval)
    (INJECT : inject f m1 m2)
    (LOAD : loadbytes m1 b1 ofs len = some bytes1)
    (MAP : f b1 = some (b2, delta)) :
    ∃ bytes2,
      loadbytes m2 b2 (ofs + delta) len = some bytes2 ∧
      List.Forall₂ (memval_inject f) bytes1 bytes2 :=
  loadbytes_inj f m1 m2 len b1 ofs b2 delta bytes1
    INJECT.mi_inj LOAD MAP

@[rocq_alias Mem.valid_pointer_inject]
theorem valid_pointer_inject (f : meminj) (m1 m2 : mem)
    (b1 : block) (ofs : _root_.Int) (b2 : block)
    (delta : _root_.Int) (MAP : f b1 = some (b2, delta))
    (INJECT : inject f m1 m2)
    (VALID : valid_pointer m1 b1 ofs = true) :
    valid_pointer m2 b2 (ofs + delta) = true := by
  apply (valid_pointer_valid_access m2 b2 (ofs + delta)).mpr
  apply valid_access_inject f m1 m2 Mint8unsigned b1 ofs b2 delta
    Nonempty MAP INJECT
  exact (valid_pointer_valid_access m1 b1 ofs).mp VALID

@[rocq_alias Mem.weak_valid_pointer_inject]
theorem weak_valid_pointer_inject (f : meminj) (m1 m2 : mem)
    (b1 : block) (ofs : _root_.Int) (b2 : block)
    (delta : _root_.Int) (MAP : f b1 = some (b2, delta))
    (INJECT : inject f m1 m2)
    (VALID : weak_valid_pointer m1 b1 ofs = true) :
    weak_valid_pointer m2 b2 (ofs + delta) = true := by
  rw [weak_valid_pointer_spec] at VALID ⊢
  rcases VALID with VALID | VALID
  · exact Or.inl (valid_pointer_inject f m1 m2 b1 ofs b2 delta
      MAP INJECT VALID)
  · right
    have TARGET := valid_pointer_inject f m1 m2 b1 (ofs - 1)
      b2 delta MAP INJECT VALID
    have OFFSET_EQ : ofs - 1 + delta = ofs + delta - 1 := by omega
    rw [← OFFSET_EQ]
    exact TARGET

@[rocq_alias Mem.address_inject]
theorem address_inject (f : meminj) (m1 m2 : mem)
    (b1 : block) (ofs1 : ptrofs) (b2 : block)
    (delta : _root_.Int) (p : permission)
    (INJECT : inject f m1 m2)
    (PERM : perm m1 b1 (Ptrofs.unsigned ofs1) Cur p)
    (MAP : f b1 = some (b2, delta)) :
    Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta)) =
      Ptrofs.unsigned ofs1 + delta := by
  have NONEMPTY_CUR : perm m1 b1 (Ptrofs.unsigned ofs1) Cur Nonempty :=
    perm_implies m1 b1 (Ptrofs.unsigned ofs1) Cur p Nonempty
      PERM (perm_any_N p)
  have NONEMPTY_MAX : perm m1 b1 (Ptrofs.unsigned ofs1) Max Nonempty :=
    perm_cur_max m1 b1 (Ptrofs.unsigned ofs1) Nonempty NONEMPTY_CUR
  have REPRES := INJECT.mi_representable b1 b2 delta ofs1 MAP
    (Or.inl NONEMPTY_MAX)
  have DELTA_RANGE : 0 ≤ delta ∧ delta ≤ Ptrofs.max_unsigned := by
    have URANGE := Ptrofs.unsigned_range_2 ofs1
    omega
  rw [Ptrofs.add_unsigned]
  rw [Ptrofs.unsigned_repr delta DELTA_RANGE]
  exact Ptrofs.unsigned_repr (Ptrofs.unsigned ofs1 + delta)
    ⟨REPRES.2.1, REPRES.2.2⟩

@[rocq_alias Mem.address_inject']
theorem address_inject' (f : meminj) (m1 m2 : mem)
    (chunk : memory_chunk) (b1 : block) (ofs1 : ptrofs)
    (b2 : block) (delta : _root_.Int) (INJECT : inject f m1 m2)
    (VALID : valid_access m1 chunk b1 (Ptrofs.unsigned ofs1) Nonempty)
    (MAP : f b1 = some (b2, delta)) :
    Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta)) =
      Ptrofs.unsigned ofs1 + delta := by
  apply address_inject f m1 m2 b1 ofs1 b2 delta Nonempty INJECT
  · apply VALID.1 (Ptrofs.unsigned ofs1) (le_refl _)
    have SIZE_POS := size_chunk_pos chunk
    omega
  · exact MAP

@[rocq_alias Mem.weak_valid_pointer_inject_no_overflow]
theorem weak_valid_pointer_inject_no_overflow (f : meminj)
    (m1 m2 : mem) (b : block) (ofs : ptrofs) (b' : block)
    (delta : _root_.Int) (INJECT : inject f m1 m2)
    (VALID : weak_valid_pointer m1 b (Ptrofs.unsigned ofs) = true)
    (MAP : f b = some (b', delta)) :
    0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ∧
      Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤
        Ptrofs.max_unsigned := by
  have POINTERS := (weak_valid_pointer_spec m1 b
    (Ptrofs.unsigned ofs)).mp VALID
  have PERMS :
      perm m1 b (Ptrofs.unsigned ofs) Max Nonempty ∨
        perm m1 b (Ptrofs.unsigned ofs - 1) Max Nonempty := by
    rcases POINTERS with POINTER | POINTER
    · left
      exact perm_cur_max m1 b (Ptrofs.unsigned ofs) Nonempty
        ((valid_pointer_nonempty_perm m1 b _).mp POINTER)
    · right
      exact perm_cur_max m1 b (Ptrofs.unsigned ofs - 1) Nonempty
        ((valid_pointer_nonempty_perm m1 b _).mp POINTER)
  have REPRES := INJECT.mi_representable b b' delta ofs MAP PERMS
  have DELTA_RANGE : 0 ≤ delta ∧ delta ≤ Ptrofs.max_unsigned := by
    have URANGE := Ptrofs.unsigned_range_2 ofs
    omega
  rw [Ptrofs.unsigned_repr delta DELTA_RANGE]
  exact ⟨REPRES.2.1, REPRES.2.2⟩

@[rocq_alias Mem.valid_pointer_inject_no_overflow]
theorem valid_pointer_inject_no_overflow (f : meminj)
    (m1 m2 : mem) (b : block) (ofs : ptrofs) (b' : block)
    (delta : _root_.Int) (INJECT : inject f m1 m2)
    (VALID : valid_pointer m1 b (Ptrofs.unsigned ofs) = true)
    (MAP : f b = some (b', delta)) :
    0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ∧
      Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤
        Ptrofs.max_unsigned :=
  weak_valid_pointer_inject_no_overflow f m1 m2 b ofs b' delta
    INJECT (valid_pointer_implies m1 b (Ptrofs.unsigned ofs) VALID) MAP

@[rocq_alias Mem.valid_pointer_inject_val]
theorem valid_pointer_inject_val (f : meminj) (m1 m2 : mem)
    (b : block) (ofs : ptrofs) (b' : block) (ofs' : ptrofs)
    (INJECT : inject f m1 m2)
    (VALID : valid_pointer m1 b (Ptrofs.unsigned ofs) = true)
    (VINJECT : Val.inject f (Vptr b ofs) (Vptr b' ofs')) :
    valid_pointer m2 b' (Ptrofs.unsigned ofs') = true := by
  cases VINJECT with
  | inject_ptr _ _ _ _ delta MAP OFFSET =>
      rw [OFFSET]
      rw [address_inject' f m1 m2 Mint8unsigned b ofs b' delta
        INJECT ((valid_pointer_valid_access m1 b _).mp VALID) MAP]
      exact valid_pointer_inject f m1 m2 b (Ptrofs.unsigned ofs)
        b' delta MAP INJECT VALID

@[rocq_alias Mem.weak_valid_pointer_inject_val]
theorem weak_valid_pointer_inject_val (f : meminj) (m1 m2 : mem)
    (b : block) (ofs : ptrofs) (b' : block) (ofs' : ptrofs)
    (INJECT : inject f m1 m2)
    (VALID : weak_valid_pointer m1 b (Ptrofs.unsigned ofs) = true)
    (VINJECT : Val.inject f (Vptr b ofs) (Vptr b' ofs')) :
    weak_valid_pointer m2 b' (Ptrofs.unsigned ofs') = true := by
  cases VINJECT with
  | inject_ptr _ _ _ _ delta MAP OFFSET =>
      have POINTERS := (weak_valid_pointer_spec m1 b
        (Ptrofs.unsigned ofs)).mp VALID
      have PERMS :
          perm m1 b (Ptrofs.unsigned ofs) Max Nonempty ∨
            perm m1 b (Ptrofs.unsigned ofs - 1) Max Nonempty := by
        rcases POINTERS with POINTER | POINTER
        · left
          exact perm_cur_max m1 b (Ptrofs.unsigned ofs) Nonempty
            ((valid_pointer_nonempty_perm m1 b _).mp POINTER)
        · right
          exact perm_cur_max m1 b (Ptrofs.unsigned ofs - 1) Nonempty
            ((valid_pointer_nonempty_perm m1 b _).mp POINTER)
      have REPRES := INJECT.mi_representable b b' delta ofs MAP PERMS
      have DELTA_RANGE : 0 ≤ delta ∧ delta ≤ Ptrofs.max_unsigned := by
        have URANGE := Ptrofs.unsigned_range_2 ofs
        omega
      have TRANSLATE :
          Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta)) =
            Ptrofs.unsigned ofs + delta := by
        rw [Ptrofs.add_unsigned]
        rw [Ptrofs.unsigned_repr delta DELTA_RANGE]
        exact Ptrofs.unsigned_repr (Ptrofs.unsigned ofs + delta)
          ⟨REPRES.2.1, REPRES.2.2⟩
      rw [OFFSET, TRANSLATE]
      exact weak_valid_pointer_inject f m1 m2 b (Ptrofs.unsigned ofs)
        b' delta MAP INJECT VALID

@[rocq_alias Mem.inject_no_overlap]
theorem inject_no_overlap (f : meminj) (m1 m2 : mem)
    (b1 b2 b1' b2' : block) (delta1 delta2 ofs1 ofs2 : _root_.Int)
    (INJECT : inject f m1 m2) (BLOCK_NE : b1 ≠ b2)
    (MAP1 : f b1 = some (b1', delta1))
    (MAP2 : f b2 = some (b2', delta2))
    (PERM1 : perm m1 b1 ofs1 Max Nonempty)
    (PERM2 : perm m1 b2 ofs2 Max Nonempty) :
    b1' ≠ b2' ∨ ofs1 + delta1 ≠ ofs2 + delta2 :=
  INJECT.mi_no_overlap b1 b1' delta1 b2 b2' delta2 ofs1 ofs2
    BLOCK_NE MAP1 MAP2 PERM1 PERM2

@[rocq_alias Mem.different_pointers_inject]
theorem different_pointers_inject (f : meminj) (m m' : mem)
    (b1 : block) (ofs1 : ptrofs) (b2 : block) (ofs2 : ptrofs)
    (b1' : block) (delta1 : _root_.Int)
    (b2' : block) (delta2 : _root_.Int)
    (INJECT : inject f m m') (BLOCK_NE : b1 ≠ b2)
    (VALID1 : valid_pointer m b1 (Ptrofs.unsigned ofs1) = true)
    (VALID2 : valid_pointer m b2 (Ptrofs.unsigned ofs2) = true)
    (MAP1 : f b1 = some (b1', delta1))
    (MAP2 : f b2 = some (b2', delta2)) :
    b1' ≠ b2' ∨
      Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta1)) ≠
        Ptrofs.unsigned (Ptrofs.add ofs2 (Ptrofs.repr delta2)) := by
  have PERM1_CUR := (valid_pointer_nonempty_perm m b1 _).mp VALID1
  have PERM2_CUR := (valid_pointer_nonempty_perm m b2 _).mp VALID2
  have NO_OVERLAP := inject_no_overlap f m m' b1 b2 b1' b2'
    delta1 delta2 (Ptrofs.unsigned ofs1) (Ptrofs.unsigned ofs2)
    INJECT BLOCK_NE MAP1 MAP2
    (perm_cur_max m b1 _ Nonempty PERM1_CUR)
    (perm_cur_max m b2 _ Nonempty PERM2_CUR)
  rcases NO_OVERLAP with BLOCKS | OFFSETS
  · exact Or.inl BLOCKS
  · right
    rw [address_inject f m m' b1 ofs1 b1' delta1 Nonempty
      INJECT PERM1_CUR MAP1]
    rw [address_inject f m m' b2 ofs2 b2' delta2 Nonempty
      INJECT PERM2_CUR MAP2]
    exact OFFSETS

@[rocq_alias Mem.disjoint_or_equal_inject]
theorem disjoint_or_equal_inject (f : meminj) (m m' : mem)
    (b1 b1' : block) (delta1 : _root_.Int)
    (b2 b2' : block) (delta2 ofs1 ofs2 sz : _root_.Int)
    (INJECT : inject f m m')
    (MAP1 : f b1 = some (b1', delta1))
    (MAP2 : f b2 = some (b2', delta2))
    (PERM1 : range_perm m b1 ofs1 (ofs1 + sz) Max Nonempty)
    (PERM2 : range_perm m b2 ofs2 (ofs2 + sz) Max Nonempty)
    (SIZE : sz > 0)
    (DISJOINT : b1 ≠ b2 ∨ ofs1 = ofs2 ∨
      ofs1 + sz ≤ ofs2 ∨ ofs2 + sz ≤ ofs1) :
    b1' ≠ b2' ∨ ofs1 + delta1 = ofs2 + delta2 ∨
      ofs1 + delta1 + sz ≤ ofs2 + delta2 ∨
      ofs2 + delta2 + sz ≤ ofs1 + delta1 := by
  by_cases SOURCE_EQ : b1 = b2
  · subst b2
    have TARGET_EQ : b1' = b2' := by
      rw [MAP1] at MAP2
      exact congrArg (fun p => p.1) (Option.some.inj MAP2)
    have DELTA_EQ : delta1 = delta2 := by
      rw [MAP1] at MAP2
      exact congrArg (fun p => p.2) (Option.some.inj MAP2)
    subst b2'
    subst delta2
    rcases DISJOINT with NE | EQUAL | BEFORE | AFTER
    · exact (NE rfl).elim
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · by_cases TARGET_NE : b1' ≠ b2'
    · exact Or.inl TARGET_NE
    · have TARGET_EQ : b1' = b2' := Classical.not_not.mp TARGET_NE
      subst b2'
      by_cases START_EQ : ofs1 + delta1 = ofs2 + delta2
      · exact Or.inr (Or.inl START_EQ)
      · by_cases FIRST_BEFORE : ofs1 + delta1 < ofs2 + delta2
        · right
          right
          left
          by_contra OVERLAP
          have SOURCE1 :
              perm m b1 (ofs2 + delta2 - delta1) Max Nonempty :=
            PERM1 (ofs2 + delta2 - delta1) (by omega) (by omega)
          have SOURCE2 : perm m b2 ofs2 Max Nonempty :=
            PERM2 ofs2 (by omega) (by omega)
          have NO_OVERLAP := inject_no_overlap f m m' b1 b2 b1' b1'
            delta1 delta2 (ofs2 + delta2 - delta1) ofs2
            INJECT SOURCE_EQ MAP1 MAP2 SOURCE1 SOURCE2
          rcases NO_OVERLAP with BLOCKS | OFFSETS
          · exact BLOCKS rfl
          · apply OFFSETS
            omega
        · right
          right
          right
          by_contra OVERLAP
          have SECOND_BEFORE : ofs2 + delta2 < ofs1 + delta1 := by omega
          have SOURCE1 : perm m b1 ofs1 Max Nonempty :=
            PERM1 ofs1 (by omega) (by omega)
          have SOURCE2 :
              perm m b2 (ofs1 + delta1 - delta2) Max Nonempty :=
            PERM2 (ofs1 + delta1 - delta2) (by omega) (by omega)
          have NO_OVERLAP := inject_no_overlap f m m' b1 b2 b1' b1'
            delta1 delta2 ofs1 (ofs1 + delta1 - delta2)
            INJECT SOURCE_EQ MAP1 MAP2 SOURCE1 SOURCE2
          rcases NO_OVERLAP with BLOCKS | OFFSETS
          · exact BLOCKS rfl
          · apply OFFSETS
            omega

@[rocq_alias Mem.aligned_area_inject]
theorem aligned_area_inject (f : meminj) (m m' : mem)
    (b : block) (ofs al sz : _root_.Int) (b' : block)
    (delta : _root_.Int) (INJECT : inject f m m')
    (ALIGNMENT : al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8)
    (SIZE : sz > 0) (SIZE_ALIGNED : al ∣ sz)
    (PERM : range_perm m b ofs (ofs + sz) Cur Nonempty)
    (SOURCE_ALIGNED : al ∣ ofs)
    (MAP : f b = some (b', delta)) : al ∣ ofs + delta := by
  have ALIGN_LE_SIZE : al ≤ sz := by
    rcases SIZE_ALIGNED with ⟨k, rfl⟩
    rcases ALIGNMENT with rfl | rfl | rfl | rfl <;> omega
  rcases ALIGNMENT with rfl | rfl | rfl | rfl
  · simpa using (valid_access_inject f m m' Mint8unsigned b ofs b' delta
      Nonempty MAP INJECT <| by
        constructor
        · intro q LOWER UPPER
          have CHUNK_UPPER : q < ofs + (1 : _root_.Int) := by
            simpa only [size_chunk] using UPPER
          exact PERM q LOWER (by omega)
        · simpa using SOURCE_ALIGNED).2
  · simpa using! (valid_access_inject f m m' Mint16unsigned b ofs b' delta
      Nonempty MAP INJECT <| by
        constructor
        · intro q LOWER UPPER
          have CHUNK_UPPER : q < ofs + (2 : _root_.Int) := by
            simpa only [size_chunk] using UPPER
          exact PERM q LOWER (by omega)
        · simpa using! SOURCE_ALIGNED).2
  · simpa using! (valid_access_inject f m m' Mint32 b ofs b' delta
      Nonempty MAP INJECT <| by
        constructor
        · intro q LOWER UPPER
          have CHUNK_UPPER : q < ofs + (4 : _root_.Int) := by
            simpa only [size_chunk] using UPPER
          exact PERM q LOWER (by omega)
        · simpa using! SOURCE_ALIGNED).2
  · simpa using! (valid_access_inject f m m' Mint64 b ofs b' delta
      Nonempty MAP INJECT <| by
        constructor
        · intro q LOWER UPPER
          have CHUNK_UPPER : q < ofs + (8 : _root_.Int) := by
            simpa only [size_chunk] using UPPER
          exact PERM q LOWER (by omega)
        · simpa using! SOURCE_ALIGNED).2

@[rocq_alias Mem.inj_offset_aligned]
def inj_offset_aligned (delta size : _root_.Int) : Prop :=
  ∀ chunk, size_chunk chunk ≤ size → align_chunk chunk ∣ delta

@[rocq_alias Mem.free_left_inj]
theorem free_left_inj (f : meminj) (m1 m2 : mem) (b : block)
    (lo hi : _root_.Int) (m1' : mem) (MINJ : mem_inj f m1 m2)
    (FREE : free m1 b lo hi = some m1') : mem_inj f m1' m2 := by
  have CONTENTS : m1'.mem_contents = m1.mem_contents := by
    rw [free_result m1 b lo hi m1' FREE]
    rfl
  refine {
    mi_perm := ?_
    mi_align := ?_
    mi_memval := ?_
  }
  · intro b1 b2 delta ofs k p MAP PERM
    exact MINJ.mi_perm b1 b2 delta ofs k p MAP
      (perm_free_3 m1 b lo hi m1' FREE b1 ofs k p PERM)
  · intro b1 b2 delta chunk ofs p MAP RANGE
    apply MINJ.mi_align b1 b2 delta chunk ofs p MAP
    intro ofs' HLO HHI
    exact perm_free_3 m1 b lo hi m1' FREE b1 ofs' Max p
      (RANGE ofs' HLO HHI)
  · intro b1 ofs b2 delta MAP PERM
    rw [CONTENTS]
    apply MINJ.mi_memval b1 ofs b2 delta MAP
    exact perm_free_3 m1 b lo hi m1' FREE b1 ofs Cur Readable PERM

@[rocq_alias Mem.free_right_inj]
theorem free_right_inj (f : meminj) (m1 m2 : mem) (b : block)
    (lo hi : _root_.Int) (m2' : mem) (MINJ : mem_inj f m1 m2)
    (FREE : free m2 b lo hi = some m2')
    (DISJOINT : ∀ b' delta ofs k p,
      f b' = some (b, delta) → perm m1 b' ofs k p →
      lo ≤ ofs + delta ∧ ofs + delta < hi → False) :
    mem_inj f m1 m2' := by
  have CONTENTS : m2'.mem_contents = m2.mem_contents := by
    rw [free_result m2 b lo hi m2' FREE]
    rfl
  refine {
    mi_perm := ?_
    mi_align := MINJ.mi_align
    mi_memval := ?_
  }
  · intro b1 b2 delta ofs k p MAP PERM
    have TARGET := MINJ.mi_perm b1 b2 delta ofs k p MAP PERM
    apply perm_free_1 m2 b lo hi m2' FREE b2 (ofs + delta) k p
    · by_cases SAME : b2 = b
      · subst b2
        right
        have OUTSIDE : ¬(lo ≤ ofs + delta ∧ ofs + delta < hi) := by
          intro RANGE
          exact DISJOINT b1 delta ofs k p MAP PERM RANGE
        omega
      · exact Or.inl SAME
    · exact TARGET
  · intro b1 ofs b2 delta MAP PERM
    rw [CONTENTS]
    exact MINJ.mi_memval b1 ofs b2 delta MAP PERM

@[rocq_alias Mem.free_left_inject]
theorem free_left_inject (f : meminj) (m1 m2 : mem) (b : block)
    (lo hi : _root_.Int) (m1' : mem) (INJECT : inject f m1 m2)
    (FREE : free m1 b lo hi = some m1') : inject f m1' m2 := by
  have CONCRETE := concrete_free m1 b lo hi m1' FREE
  refine {
    mi_inj := free_left_inj f m1 m2 b lo hi m1' INJECT.mi_inj FREE
    mi_freeblocks := ?_
    mi_mappedblocks := INJECT.mi_mappedblocks
    mi_no_overlap := ?_
    mi_representable := ?_
    mi_perm_inv := ?_
    mi_src_concrete_public := ?_
    mi_src_concrete_private := ?_
  }
  · intro b0 INVALID
    apply INJECT.mi_freeblocks b0
    intro VALID
    exact INVALID (valid_block_free_1 m1 b lo hi m1' FREE b0 VALID)
  · intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 NE MAP1 MAP2 PERM1 PERM2
    apply INJECT.mi_no_overlap b1 b1' delta1 b2 b2' delta2 ofs1 ofs2
      NE MAP1 MAP2
    · exact perm_free_3 m1 b lo hi m1' FREE b1 ofs1 Max Nonempty PERM1
    · exact perm_free_3 m1 b lo hi m1' FREE b2 ofs2 Max Nonempty PERM2
  · intro b1 b2 delta ofs MAP PERM
    apply INJECT.mi_representable b1 b2 delta ofs MAP
    rcases PERM with PERM | PERM
    · exact Or.inl
        (perm_free_3 m1 b lo hi m1' FREE b1
          (Ptrofs.unsigned ofs) Max Nonempty PERM)
    · exact Or.inr
        (perm_free_3 m1 b lo hi m1' FREE b1
          (Ptrofs.unsigned ofs - 1) Max Nonempty PERM)
  · intro b1 ofs b2 delta k p MAP PERM
    rcases INJECT.mi_perm_inv b1 ofs b2 delta k p MAP PERM with
      OLD_PERM | OLD_NO_PERM
    · by_cases SAME : b1 = b
      · subst b1
        by_cases RANGE : lo ≤ ofs ∧ ofs < hi
        · exact Or.inr (perm_free_2 m1 b lo hi m1' FREE ofs Max Nonempty RANGE)
        · left
          apply perm_free_1 m1 b lo hi m1' FREE b ofs k p
          · right
            omega
          · exact OLD_PERM
      · exact Or.inl
          (perm_free_1 m1 b lo hi m1' FREE b1 ofs k p
            (Or.inl SAME) OLD_PERM)
    · right
      intro NEW_PERM
      exact OLD_NO_PERM
        (perm_free_3 m1 b lo hi m1' FREE b1 ofs Max Nonempty NEW_PERM)
  · intro b1 b2 delta addr MAP SRC
    apply INJECT.mi_src_concrete_public b1 b2 delta addr MAP
    rw [CONCRETE]
    exact SRC
  · intro b0 NONE
    rw [← CONCRETE]
    exact INJECT.mi_src_concrete_private b0 NONE

@[rocq_alias Mem.free_list_left_inject]
theorem free_list_left_inject (f : meminj) (m2 : mem)
    (l : List ((block × _root_.Int) × _root_.Int)) (m1 m1' : mem)
    (INJECT : inject f m1 m2) (FREE : free_list m1 l = some m1') :
    inject f m1' m2 := by
  induction l generalizing m1 with
  | nil =>
      simp only [free_list, Option.some.injEq] at FREE
      subst m1'
      exact INJECT
  | cons hd l IH =>
      rcases hd with ⟨⟨b, lo⟩, hi⟩
      simp only [free_list] at FREE
      cases FIRST : free m1 b lo hi with
      | none => simp [FIRST] at FREE
      | some m11 =>
          simp only [FIRST, Option.bind_some] at FREE
          apply IH m11
          · exact free_left_inject f m1 m2 b lo hi m11 INJECT FIRST
          · exact FREE

@[rocq_alias Mem.free_right_inject]
theorem free_right_inject (f : meminj) (m1 m2 : mem) (b : block)
    (lo hi : _root_.Int) (m2' : mem) (INJECT : inject f m1 m2)
    (FREE : free m2 b lo hi = some m2')
    (DISJOINT : ∀ b1 delta ofs k p,
      f b1 = some (b, delta) → perm m1 b1 ofs k p →
      lo ≤ ofs + delta ∧ ofs + delta < hi → False) :
    inject f m1 m2' := by
  have CONCRETE := concrete_free m2 b lo hi m2' FREE
  refine {
    mi_inj := free_right_inj f m1 m2 b lo hi m2' INJECT.mi_inj FREE DISJOINT
    mi_freeblocks := INJECT.mi_freeblocks
    mi_mappedblocks := ?_
    mi_no_overlap := INJECT.mi_no_overlap
    mi_representable := INJECT.mi_representable
    mi_perm_inv := ?_
    mi_src_concrete_public := ?_
    mi_src_concrete_private := INJECT.mi_src_concrete_private
  }
  · intro b1 b2 delta MAP
    exact valid_block_free_1 m2 b lo hi m2' FREE b2
      (INJECT.mi_mappedblocks b1 b2 delta MAP)
  · intro b1 ofs b2 delta k p MAP PERM
    apply INJECT.mi_perm_inv b1 ofs b2 delta k p MAP
    exact perm_free_3 m2 b lo hi m2' FREE b2 (ofs + delta) k p PERM
  · intro b1 b2 delta addr MAP SRC
    rw [← CONCRETE]
    exact INJECT.mi_src_concrete_public b1 b2 delta addr MAP SRC

@[rocq_alias Mem.perm_free_list]
theorem perm_free_list
    (l : List ((block × _root_.Int) × _root_.Int))
    (m m' : mem) (b : block) (ofs : _root_.Int)
    (k : perm_kind) (p : permission) (FREE : free_list m l = some m')
    (PERM : perm m' b ofs k p) :
    perm m b ofs k p ∧
      ∀ lo hi, ((b, lo), hi) ∈ l →
        lo ≤ ofs ∧ ofs < hi → False := by
  induction l generalizing m with
  | nil =>
      simp only [free_list, Option.some.injEq] at FREE
      subst m'
      exact ⟨PERM, by simp⟩
  | cons hd l IH =>
      rcases hd with ⟨⟨b1, lo1⟩, hi1⟩
      simp only [free_list] at FREE
      cases FIRST : free m b1 lo1 hi1 with
      | none => simp [FIRST] at FREE
      | some m1 =>
          simp only [FIRST, Option.bind_some] at FREE
          rcases IH m1 FREE with ⟨PERM1, OUTSIDE⟩
          constructor
          · exact perm_free_3 m b1 lo1 hi1 m1 FIRST b ofs k p PERM1
          · intro lo hi MEMBER RANGE
            rcases List.mem_cons.mp MEMBER with HEAD | TAIL
            · cases HEAD
              exact (perm_free_2 _ _ _ _ _ FIRST _ _ _ RANGE) PERM1
            · exact OUTSIDE lo hi TAIL RANGE

@[rocq_alias Mem.free_inject]
theorem free_inject (f : meminj) (m1 : mem)
    (l : List ((block × _root_.Int) × _root_.Int)) (m1' m2 : mem)
    (b : block) (lo hi : _root_.Int) (m2' : mem)
    (INJECT : inject f m1 m2) (FREELIST : free_list m1 l = some m1')
    (FREE : free m2 b lo hi = some m2')
    (COVER : ∀ b1 delta ofs k p,
      f b1 = some (b, delta) → perm m1 b1 ofs k p →
      lo ≤ ofs + delta ∧ ofs + delta < hi →
      ∃ lo1 hi1, ((b1, lo1), hi1) ∈ l ∧ lo1 ≤ ofs ∧ ofs < hi1) :
    inject f m1' m2' := by
  apply free_right_inject f m1' m2 b lo hi m2'
    (free_list_left_inject f m2 l m1 m1' INJECT FREELIST) FREE
  intro b1 delta ofs k p MAP PERM RANGE
  rcases perm_free_list l m1 m1' b1 ofs k p FREELIST PERM with
    ⟨OLD_PERM, OUTSIDE⟩
  rcases COVER b1 delta ofs k p MAP OLD_PERM RANGE with
    ⟨lo1, hi1, MEMBER, INSIDE⟩
  exact OUTSIDE lo1 hi1 MEMBER INSIDE

@[rocq_alias Mem.free_parallel_inject]
theorem free_parallel_inject (f : meminj) (m1 m2 : mem)
    (b : block) (lo hi : _root_.Int) (m1' : mem)
    (b' : block) (delta : _root_.Int)
    (INJECT : inject f m1 m2)
    (FREE1 : free m1 b lo hi = some m1')
    (MAP : f b = some (b', delta)) :
    ∃ m2',
      free m2 b' (lo + delta) (hi + delta) = some m2' ∧
      inject f m1' m2' := by
  have SOURCE_RANGE := free_range_perm m1 b lo hi m1' FREE1
  have TARGET_RANGE := range_perm_inject f m1 m2 b b' delta lo hi
    Cur Freeable MAP INJECT SOURCE_RANGE
  let targetFree := range_perm_free m2 b' (lo + delta) (hi + delta)
    TARGET_RANGE
  rcases targetFree with ⟨m2', FREE2⟩
  refine ⟨m2', FREE2, ?_⟩
  apply free_inject f m1 [((b, lo), hi)] m1' m2 b'
    (lo + delta) (hi + delta) m2' INJECT
  · simp only [free_list, FREE1, Option.bind_some]
  · exact FREE2
  · intro b1 delta1 ofs k p MAP1 PERM RANGE
    by_cases SAME : b1 = b
    · subst b1
      rw [MAP] at MAP1
      cases MAP1
      exact ⟨lo, hi, by simp, by omega⟩
    · have SOURCE1_MAX : perm m1 b1 ofs Max Nonempty :=
        perm_implies m1 b1 ofs Max p Nonempty
          (perm_max m1 b1 ofs k p PERM) (perm_any_N p)
      have SOURCE2_CUR :
          perm m1 b (ofs + delta1 - delta) Cur Freeable :=
        SOURCE_RANGE (ofs + delta1 - delta) (by omega) (by omega)
      have SOURCE2_MAX :
          perm m1 b (ofs + delta1 - delta) Max Nonempty :=
        perm_cur_max m1 b (ofs + delta1 - delta) Nonempty
          (perm_implies m1 b (ofs + delta1 - delta) Cur Freeable
            Nonempty SOURCE2_CUR (perm_any_N Freeable))
      rcases inject_no_overlap f m1 m2 b1 b b' b'
          delta1 delta ofs (ofs + delta1 - delta)
          INJECT SAME MAP1 MAP SOURCE1_MAX SOURCE2_MAX with
        TARGET_NE | OFFSET_NE
      · exact (TARGET_NE rfl).elim
      · exfalso
        apply OFFSET_NE
        omega

@[rocq_alias Mem.unchanged_on]
structure unchanged_on (P : block → _root_.Int → Prop)
    (m_before m_after : mem) : Prop where
  unchanged_on_nextblock : Ple m_before.nextblock m_after.nextblock
  unchanged_on_perm : ∀ b ofs k p,
    P b ofs → valid_block m_before b →
      (perm m_before b ofs k p ↔ perm m_after b ofs k p)
  unchanged_on_contents : ∀ b ofs,
    P b ofs → perm m_before b ofs Cur Readable →
      ZMap.get ofs (PMap.get b m_after.mem_contents) =
        ZMap.get ofs (PMap.get b m_before.mem_contents)
  unchanged_concrete : ∀ b addr,
    valid_block m_before b →
    PTree.get b m_before.mem_concrete = some addr →
      PTree.get b m_after.mem_concrete = some addr

@[rocq_alias Mem.unchanged_on_refl]
theorem unchanged_on_refl (P : block → _root_.Int → Prop) (m : mem) :
    unchanged_on P m m := by
  constructor
  · exact Ple_refl m.nextblock
  · intros
    rfl
  · intros
    rfl
  · intros b addr HVALID HCONC
    exact HCONC

@[rocq_alias Mem.valid_block_unchanged_on]
theorem valid_block_unchanged_on (P : block → _root_.Int → Prop)
    (m m' : mem) (b : block) (UNCHANGED : unchanged_on P m m')
    (VALID : valid_block m b) : valid_block m' b := by
  unfold valid_block Plt at VALID ⊢
  have HNEXT := UNCHANGED.unchanged_on_nextblock
  unfold Ple at HNEXT
  omega

@[rocq_alias Mem.perm_unchanged_on]
theorem perm_unchanged_on (P : block → _root_.Int → Prop)
    (m m' : mem) (b : block) (ofs : _root_.Int) (k : perm_kind)
    (p : permission) (UNCHANGED : unchanged_on P m m') (HP : P b ofs)
    (PERM : perm m b ofs k p) : perm m' b ofs k p := by
  exact (UNCHANGED.unchanged_on_perm b ofs k p HP
    (perm_valid_block m b ofs k p PERM)).mp PERM

@[rocq_alias Mem.perm_unchanged_on_2]
theorem perm_unchanged_on_2 (P : block → _root_.Int → Prop)
    (m m' : mem) (b : block) (ofs : _root_.Int) (k : perm_kind)
    (p : permission) (UNCHANGED : unchanged_on P m m') (HP : P b ofs)
    (VALID : valid_block m b) (PERM : perm m' b ofs k p) :
    perm m b ofs k p := by
  exact (UNCHANGED.unchanged_on_perm b ofs k p HP VALID).mpr PERM

@[rocq_alias Mem.unchanged_on_trans]
theorem unchanged_on_trans (P : block → _root_.Int → Prop)
    (m1 m2 m3 : mem) (UNCHANGED12 : unchanged_on P m1 m2)
    (UNCHANGED23 : unchanged_on P m2 m3) : unchanged_on P m1 m3 := by
  constructor
  · exact Ple_trans m1.nextblock m2.nextblock m3.nextblock
      UNCHANGED12.unchanged_on_nextblock UNCHANGED23.unchanged_on_nextblock
  · intro b ofs k p HP VALID
    exact Iff.trans
      (UNCHANGED12.unchanged_on_perm b ofs k p HP VALID)
      (UNCHANGED23.unchanged_on_perm b ofs k p HP
        (valid_block_unchanged_on P m1 m2 b UNCHANGED12 VALID))
  · intro b ofs HP PERM
    calc
      ZMap.get ofs (PMap.get b m3.mem_contents) =
          ZMap.get ofs (PMap.get b m2.mem_contents) :=
        UNCHANGED23.unchanged_on_contents b ofs HP
          (perm_unchanged_on P m1 m2 b ofs Cur Readable UNCHANGED12 HP PERM)
      _ = ZMap.get ofs (PMap.get b m1.mem_contents) :=
        UNCHANGED12.unchanged_on_contents b ofs HP PERM
  · intro b addr VALID HCONC
    apply UNCHANGED23.unchanged_concrete b addr
    · exact valid_block_unchanged_on P m1 m2 b UNCHANGED12 VALID
    · exact UNCHANGED12.unchanged_concrete b addr VALID HCONC

@[rocq_alias Mem.loadbytes_unchanged_on_1]
theorem loadbytes_unchanged_on_1 (P : block → _root_.Int → Prop)
    (m m' : mem) (b : block) (ofs n : _root_.Int)
    (UNCHANGED : unchanged_on P m m') (VALID : valid_block m b)
    (PRED : ∀ i, ofs ≤ i → i < ofs + n → P b i) :
    loadbytes m' b ofs n = loadbytes m b ofs n := by
  by_cases Hn : n ≤ 0
  · have HR1 : range_perm m b ofs (ofs + n) Cur Readable := by
      intro i Hlo Hhi
      omega
    have HR2 : range_perm m' b ofs (ofs + n) Cur Readable := by
      intro i Hlo Hhi
      omega
    have Hto : n.toNat = 0 := Int.toNat_of_nonpos Hn
    unfold loadbytes
    rw [if_pos HR2, if_pos HR1, Hto]
    rfl
  · have Hnpos : 0 < n := lt_of_not_ge Hn
    have Hconv : _root_.Int.ofNat n.toNat = n :=
      Int.toNat_of_nonneg (le_of_lt Hnpos)
    have Hrange :
        range_perm m b ofs (ofs + n) Cur Readable ↔
          range_perm m' b ofs (ofs + n) Cur Readable := by
      constructor
      · intro HR i Hlo Hhi
        exact perm_unchanged_on P m m' b i Cur Readable UNCHANGED
          (PRED i Hlo Hhi) (HR i Hlo Hhi)
      · intro HR i Hlo Hhi
        exact perm_unchanged_on_2 P m m' b i Cur Readable UNCHANGED
          (PRED i Hlo Hhi) VALID (HR i Hlo Hhi)
    unfold loadbytes
    by_cases HR : range_perm m b ofs (ofs + n) Cur Readable
    · have HR' := Hrange.mp HR
      rw [if_pos HR', if_pos HR]
      congr 1
      apply getN_exten
      intro i RANGE
      apply UNCHANGED.unchanged_on_contents b i
      · apply PRED i RANGE.1
        rw [Hconv] at RANGE
        exact RANGE.2
      · apply HR i RANGE.1
        rw [Hconv] at RANGE
        exact RANGE.2
    · have HR' : ¬range_perm m' b ofs (ofs + n) Cur Readable := by
        intro H
        exact HR (Hrange.mpr H)
      rw [if_neg HR', if_neg HR]

@[rocq_alias Mem.loadbytes_unchanged_on]
theorem loadbytes_unchanged_on (P : block → _root_.Int → Prop)
    (m m' : mem) (b : block) (ofs n : _root_.Int) (bytes : List memval)
    (UNCHANGED : unchanged_on P m m')
    (PRED : ∀ i, ofs ≤ i → i < ofs + n → P b i)
    (LOAD : loadbytes m b ofs n = some bytes) :
    loadbytes m' b ofs n = some bytes := by
  by_cases Hn : n ≤ 0
  · have HR1 : range_perm m b ofs (ofs + n) Cur Readable := by
      intro i Hlo Hhi
      omega
    have HR2 : range_perm m' b ofs (ofs + n) Cur Readable := by
      intro i Hlo Hhi
      omega
    have Hto : n.toNat = 0 := Int.toNat_of_nonpos Hn
    unfold loadbytes at LOAD ⊢
    rw [if_pos HR1, Hto] at LOAD
    rw [if_pos HR2, Hto]
    exact LOAD
  · have Hnpos : 0 < n := lt_of_not_ge Hn
    have HR : range_perm m b ofs (ofs + n) Cur Readable := by
      unfold loadbytes at LOAD
      split at LOAD
      next H => exact H
      next H => contradiction
    have HPERM : perm m b ofs Cur Readable := HR ofs (by omega) (by omega)
    have VALID := perm_valid_block m b ofs Cur Readable HPERM
    exact (loadbytes_unchanged_on_1 P m m' b ofs n UNCHANGED VALID PRED).trans LOAD

@[rocq_alias Mem.not_pure_unchanged_on]
theorem not_pure_unchanged_on (P : block → _root_.Int → Prop)
    (m m' : mem) (b : block) (ofs sz : _root_.Int)
    (bytes bytes' : List memval) (UNCHANGED : unchanged_on P m m')
    (PRED : ∀ i, ofs ≤ i → i < ofs + sz → P b i)
    (LB1 : loadbytes m b ofs sz = some bytes)
    (LB2 : loadbytes m' b ofs sz = some bytes') :
    bytes = bytes' := by
  have LB2' := loadbytes_unchanged_on P m m' b ofs sz bytes
    UNCHANGED PRED LB1
  exact Option.some.inj (LB2'.symm.trans LB2)

@[rocq_alias Mem.load_unchanged_on_check_2]
theorem load_unchanged_on_check_2
    (P : block → _root_.Int → Prop) (m m' : mem)
    (chunk : memory_chunk) (b : block) (ofs : _root_.Int)
    (PURE : ∀ bytes,
      loadbytes m b ofs (size_chunk chunk) = some bytes →
      change_check chunk bytes = false)
    (UNCHANGED : unchanged_on P m m') (VALID : valid_block m b)
    (PRED : ∀ i, ofs ≤ i → i < ofs + size_chunk chunk → P b i) :
    load chunk m' b ofs = load chunk m b ofs := by
  have ACCESS : valid_access m chunk b ofs Readable ↔
      valid_access m' chunk b ofs Readable := by
    constructor
    · rintro ⟨PERM, ALIGN⟩
      refine ⟨?_, ALIGN⟩
      intro i LO HI
      exact perm_unchanged_on P m m' b i Cur Readable UNCHANGED
        (PRED i LO HI) (PERM i LO HI)
    · rintro ⟨PERM, ALIGN⟩
      refine ⟨?_, ALIGN⟩
      intro i LO HI
      exact perm_unchanged_on_2 P m m' b i Cur Readable UNCHANGED
        (PRED i LO HI) VALID (PERM i LO HI)
  unfold load
  by_cases SOURCE_VALID : valid_access m chunk b ofs Readable
  · have TARGET_VALID := ACCESS.mp SOURCE_VALID
    rw [if_pos TARGET_VALID, if_pos SOURCE_VALID]
    let sourceBytes := getN (size_chunk_nat chunk) ofs
      (PMap.get b m.mem_contents)
    let targetBytes := getN (size_chunk_nat chunk) ofs
      (PMap.get b m'.mem_contents)
    have LB1 : loadbytes m b ofs (size_chunk chunk) =
        some sourceBytes := by
      unfold loadbytes sourceBytes
      rw [if_pos SOURCE_VALID.1]
      simp only [size_chunk_nat]
    have LB2 : loadbytes m' b ofs (size_chunk chunk) =
        some targetBytes := by
      unfold loadbytes targetBytes
      rw [if_pos TARGET_VALID.1]
      simp only [size_chunk_nat]
    have BYTES : sourceBytes = targetBytes :=
      not_pure_unchanged_on P m m' b ofs (size_chunk chunk)
        sourceBytes targetBytes UNCHANGED PRED LB1 LB2
    change some (decode_val chunk (normalize_mvs chunk m' targetBytes)) =
      some (decode_val chunk (normalize_mvs chunk m sourceBytes))
    rw [← BYTES]
    exact congrArg some (congrArg (decode_val chunk)
      (change_check_fail_normalize_mvs_same chunk sourceBytes
        (PURE sourceBytes LB1) m' m))
  · have TARGET_INVALID : ¬valid_access m' chunk b ofs Readable := by
      intro TARGET_VALID
      exact SOURCE_VALID (ACCESS.mpr TARGET_VALID)
    rw [if_neg TARGET_INVALID, if_neg SOURCE_VALID]

@[rocq_alias Mem.load_unchanged_on_2]
theorem load_unchanged_on_2 (P : block → _root_.Int → Prop)
    (m m' : mem) (chunk : memory_chunk) (b : block) (ofs : _root_.Int)
    (CONC : m.mem_concrete = m'.mem_concrete)
    (UNCHANGED : unchanged_on P m m') (VALID : valid_block m b)
    (PRED : ∀ i, ofs ≤ i → i < ofs + size_chunk chunk → P b i) :
    load chunk m' b ofs = load chunk m b ofs := by
  have Haccess : valid_access m chunk b ofs Readable ↔
      valid_access m' chunk b ofs Readable := by
    constructor
    · rintro ⟨HR, HALIGN⟩
      refine ⟨?_, HALIGN⟩
      intro i Hlo Hhi
      exact perm_unchanged_on P m m' b i Cur Readable UNCHANGED
        (PRED i Hlo Hhi) (HR i Hlo Hhi)
    · rintro ⟨HR, HALIGN⟩
      refine ⟨?_, HALIGN⟩
      intro i Hlo Hhi
      exact perm_unchanged_on_2 P m m' b i Cur Readable UNCHANGED
        (PRED i Hlo Hhi) VALID (HR i Hlo Hhi)
  unfold load
  by_cases HVALID : valid_access m chunk b ofs Readable
  · have HVALID' := Haccess.mp HVALID
    rw [if_pos HVALID', if_pos HVALID]
    congr 1
    have HGET : getN (size_chunk_nat chunk) ofs
          (PMap.get b m'.mem_contents) =
        getN (size_chunk_nat chunk) ofs (PMap.get b m.mem_contents) := by
      apply getN_exten
      intro i RANGE
      apply UNCHANGED.unchanged_on_contents b i
      · apply PRED i RANGE.1
        rw [size_chunk_conv]
        exact RANGE.2
      · apply HVALID.1 i RANGE.1
        rw [size_chunk_conv]
        exact RANGE.2
    rw [HGET]
    rw [← normalize_mvs_same_concrete m m' chunk
      (getN (size_chunk_nat chunk) ofs (PMap.get b m.mem_contents)) CONC]
  · have HVALID' : ¬valid_access m' chunk b ofs Readable := by
      intro H
      exact HVALID (Haccess.mpr H)
    rw [if_neg HVALID', if_neg HVALID]

@[rocq_alias Mem.inject_id_memval_inject_list]
theorem inject_id_memval_inject_list (bytes : List memval) :
    List.Forall₂ (memval_inject inject_id) bytes bytes := by
  induction bytes with
  | nil => exact List.Forall₂.nil
  | cons mv bytes IH =>
      apply List.Forall₂.cons
      · cases mv with
        | Undef => exact memval_inject_undef memval.Undef
        | Byte n => exact memval_inject_byte n
        | Fragment v q n =>
            apply memval_inject_frag
            exact (val_inject_id v v).2 (Val.lessdef_refl v)
      · exact IH

@[rocq_alias Mem.load_unchanged_on_impure]
theorem load_unchanged_on_impure (P : block → _root_.Int → Prop)
    (m m' : mem) (chunk : memory_chunk) (b : block)
    (ofs : _root_.Int) (v : val)
    (UNCHANGE : unchanged_on P m m')
    (PP : ∀ i, ofs ≤ i → i < ofs + size_chunk chunk → P b i)
    (LOAD : load chunk m b ofs = some v) :
    ∃ v', load chunk m' b ofs = some v' ∧
      (v = Vundef ∨ v = v') := by
  have SOURCE_VALID := load_valid_access m chunk b ofs v LOAD
  let bytes := getN (size_chunk_nat chunk) ofs
    (PMap.get b m.mem_contents)
  have LB1 : loadbytes m b ofs (size_chunk chunk) = some bytes := by
    unfold loadbytes bytes
    rw [if_pos SOURCE_VALID.1]
    simp only [size_chunk_nat]
  have LB2 : loadbytes m' b ofs (size_chunk chunk) = some bytes := by
    exact loadbytes_unchanged_on P m m' b ofs (size_chunk chunk) bytes
      UNCHANGE PP LB1
  have SOURCE_DECODE := loadbytes_load chunk m b ofs bytes LB1 SOURCE_VALID.2
  have TARGET_DECODE := loadbytes_load chunk m' b ofs bytes LB2 SOURCE_VALID.2
  let sourceValue := decode_val chunk (normalize_mvs chunk m bytes)
  let targetValue := decode_val chunk (normalize_mvs chunk m' bytes)
  have SOURCE_EQ : v = sourceValue := by
    exact Option.some.inj (LOAD.symm.trans SOURCE_DECODE)
  have TARGET_LOAD : load chunk m' b ofs = some targetValue := TARGET_DECODE
  have LENGTH : 0 < bytes.length := by
    have HLEN := loadbytes_length m b ofs (size_chunk chunk) bytes LB1
    have HSIZE := size_chunk_pos chunk
    rw [HLEN]
    have HCAST : _root_.Int.ofNat (size_chunk chunk).toNat =
        size_chunk chunk := Int.toNat_of_nonneg (le_of_lt HSIZE)
    omega
  have CONCRETE : ∀ b1 b2 delta addr,
      inject_id b1 = some (b2, delta) →
      valid_block m b1 →
      PTree.get b1 m.mem_concrete = some addr →
      PTree.get b2 m'.mem_concrete = some (addr - delta) := by
    intro b1 b2 delta addr MAP VALID ADDRESS
    change some (b1, (0 : _root_.Int)) = some (b2, delta) at MAP
    have PAIR := Option.some.inj MAP
    have BLOCK : b1 = b2 := congrArg Prod.fst PAIR
    have DELTA : (0 : _root_.Int) = delta := congrArg Prod.snd PAIR
    subst b2
    subst delta
    simpa using UNCHANGE.unchanged_concrete b1 addr VALID ADDRESS
  have VALUE_INJECT : Val.inject inject_id sourceValue targetValue := by
    exact normalize_mvs_decode_val_inject inject_id m m' bytes bytes chunk
      LENGTH CONCRETE (inject_id_memval_inject_list bytes)
  have LESSDEF : Val.lessdef sourceValue targetValue :=
    (Val.val_inject_id sourceValue targetValue).1 VALUE_INJECT
  have LESSDEF_CASES : ∀ x y : val, Val.lessdef x y →
      x = Vundef ∨ x = y := by
    intro x y H
    cases H with
    | lessdef_refl _ => exact Or.inr rfl
    | lessdef_undef _ => exact Or.inl rfl
  have REL := LESSDEF_CASES sourceValue targetValue LESSDEF
  refine ⟨targetValue, TARGET_LOAD, ?_⟩
  rcases REL with SOURCE_UNDEF | SOURCE_SAME
  · exact Or.inl (SOURCE_EQ.trans SOURCE_UNDEF)
  · exact Or.inr (SOURCE_EQ.trans SOURCE_SAME)

@[rocq_alias Mem.load_unchanged_on_concrete]
theorem load_unchanged_on_concrete (P : block → _root_.Int → Prop)
    (m m' : mem) (chunk : memory_chunk) (b : block) (ofs : _root_.Int)
    (v : val) (CONC : m.mem_concrete = m'.mem_concrete)
    (UNCHANGED : unchanged_on P m m')
    (PRED : ∀ i, ofs ≤ i → i < ofs + size_chunk chunk → P b i)
    (LOAD : load chunk m b ofs = some v) :
    load chunk m' b ofs = some v := by
  have HVALID := load_valid_access m chunk b ofs v LOAD
  have HPERM : perm m b ofs Cur Readable := by
    apply HVALID.1 ofs
    · omega
    · have HPOS := size_chunk_pos chunk
      omega
  have VLD := perm_valid_block m b ofs Cur Readable HPERM
  exact (load_unchanged_on_2 P m m' chunk b ofs CONC UNCHANGED VLD PRED).trans LOAD

@[rocq_alias Mem.store_unchanged_on]
theorem store_unchanged_on (P : block → _root_.Int → Prop)
    (chunk : memory_chunk) (m : mem) (b : block) (ofs : _root_.Int)
    (v : val) (m' : mem) (STORE : store chunk m b ofs v = some m')
    (OUT : ∀ i, ofs ≤ i → i < ofs + size_chunk chunk → ¬P b i) :
    unchanged_on P m m' := by
  constructor
  · rw [nextblock_store chunk m b ofs v m' STORE]
    exact Ple_refl m.nextblock
  · intro b0 ofs0 k p HP VALID
    constructor
    · exact perm_store_1 chunk m b ofs v m' STORE b0 ofs0 k p
    · exact perm_store_2 chunk m b ofs v m' STORE b0 ofs0 k p
  · intro b0 ofs0 HP PERM
    have HCONT := congrArg
      (fun om : Option mem => Option.map (fun mm => mm.mem_contents) om) STORE
    unfold store at HCONT
    split at HCONT
    next HVALID =>
      simp only [Option.map_some, Option.some.injEq] at HCONT
      rw [← HCONT]
      unfold storeMem storeContents
      by_cases HB : b0 = b
      · subst b0
        rw [PMap.gss]
        apply setN_outside
        rw [encode_val_length, ← size_chunk_conv]
        by_cases Hlo : ofs0 < ofs
        · exact Or.inl Hlo
        · by_cases Hhi : ofs0 < ofs + size_chunk chunk
          · exact (OUT ofs0 (by omega) Hhi HP).elim
          · exact Or.inr (by omega)
      · rw [PMap.gso b0 b _ m.mem_contents HB]
    next HINVALID => contradiction
  · intro b0 addr VALID HCONC
    rw [← concrete_store chunk m m' b ofs v STORE]
    exact HCONC

@[rocq_alias Mem.storebytes_unchanged_on]
theorem storebytes_unchanged_on (P : block → _root_.Int → Prop)
    (m : mem) (b : block) (ofs : _root_.Int) (bytes : List memval) (m' : mem)
    (STORE : storebytes m b ofs bytes = some m')
    (OUT : ∀ i, ofs ≤ i → i < ofs + _root_.Int.ofNat bytes.length → ¬P b i) :
    unchanged_on P m m' := by
  constructor
  · rw [nextblock_storebytes m b ofs bytes m' STORE]
    exact Ple_refl m.nextblock
  · intro b₀ ofs₀ k p HP _VALID
    constructor
    · exact perm_storebytes_1 m b ofs bytes m' STORE b₀ ofs₀ k p
    · exact perm_storebytes_2 m b ofs bytes m' STORE b₀ ofs₀ k p
  · intro b₀ ofs₀ HP PERM
    rw [storebytes_mem_contents m b ofs bytes m' STORE]
    by_cases HB : b₀ = b
    · subst b₀
      rw [PMap.gss]
      apply setN_outside
      by_cases HLO : ofs₀ < ofs
      · exact Or.inl HLO
      · by_cases HHI : ofs₀ < ofs + _root_.Int.ofNat bytes.length
        · exact (OUT ofs₀ (by omega) HHI HP).elim
        · exact Or.inr (by omega)
    · rw [PMap.gso b₀ b _ m.mem_contents HB]
  · intro b₀ addr VALID HCONC
    rw [← concrete_storebytes m b ofs bytes m' STORE]
    exact HCONC

@[rocq_alias Mem.alloc_unchanged_on]
theorem alloc_unchanged_on (P : block → _root_.Int → Prop)
    (m : mem) (lo hi : _root_.Int) (m' : mem) (b : block)
    (ALLOC : alloc m lo hi = (m', b)) : unchanged_on P m m' := by
  constructor
  · rw [nextblock_alloc m lo hi m' b ALLOC]
    exact Ple_succ m.nextblock
  · intro b0 ofs k p HP VALID
    have HNE : b0 ≠ b := valid_not_valid_diff m b0 b VALID
      (fresh_block_alloc m lo hi m' b ALLOC)
    constructor
    · exact perm_alloc_1 m lo hi m' b ALLOC b0 ofs k p
    · intro HPERM
      exact perm_alloc_4 m lo hi m' b ALLOC b0 ofs k p HPERM HNE
  · intro b0 ofs HP PERM
    have HNE : b0 ≠ b := valid_not_valid_diff m b0 b
      (perm_valid_block m b0 ofs Cur Readable PERM)
      (fresh_block_alloc m lo hi m' b ALLOC)
    have HCONT := congrArg
      (fun mm : mem × block => mm.1.mem_contents) ALLOC
    change allocContents m = m'.mem_contents at HCONT
    rw [← HCONT]
    unfold allocContents
    rw [PMap.gso b0 m.nextblock (ZMap.init memval.Undef) m.mem_contents]
    intro HEQ
    apply HNE
    exact HEQ.trans (alloc_result m lo hi m' b ALLOC).symm
  · intro b0 addr VALID HCONC
    rw [← concrete_alloc m lo hi m' b ALLOC]
    exact HCONC

@[rocq_alias Mem.free_unchanged_on]
theorem free_unchanged_on (P : block → _root_.Int → Prop)
    (m : mem) (b : block) (lo hi : _root_.Int) (m' : mem)
    (FREE : free m b lo hi = some m')
    (OUT : ∀ i, lo ≤ i → i < hi → ¬P b i) :
    unchanged_on P m m' := by
  constructor
  · rw [nextblock_free m b lo hi m' FREE]
    exact Ple_refl m.nextblock
  · intro b₀ ofs k p HP _VALID
    constructor
    · intro PERM
      apply perm_free_1 m b lo hi m' FREE b₀ ofs k p
      · by_cases HB : b₀ = b
        · subst b₀
          by_cases HLO : ofs < lo
          · exact Or.inr (Or.inl HLO)
          · by_cases HHI : hi ≤ ofs
            · exact Or.inr (Or.inr HHI)
            · exact (OUT ofs (by omega) (by omega) HP).elim
        · exact Or.inl HB
      · exact PERM
    · exact perm_free_3 m b lo hi m' FREE b₀ ofs k p
  · intro b₀ ofs _HP _PERM
    rw [free_result m b lo hi m' FREE]
    rfl
  · intro b₀ addr _VALID HCONC
    rw [← concrete_free m b lo hi m' FREE]
    exact HCONC

@[rocq_alias Mem.capture_unchanged_on]
theorem capture_unchanged_on (P : block → _root_.Int → Prop)
    (m : mem) (b : block) (addr : _root_.Int) (m' : mem)
    (CAPTURE : capture m b addr m') : unchanged_on P m m' := by
  cases CAPTURE with
  | capture_intro VALID CONTENTS ACCESS NEXTBLOCK CAPTURED PREVADDR =>
      constructor
      · rw [← NEXTBLOCK]
        exact Ple_refl m.nextblock
      · intro b₀ ofs k p _HP _VALID
        unfold perm
        rw [← ACCESS]
      · intro b₀ ofs _HP _PERM
        rw [← CONTENTS]
      · intro b₀ previous_addr _VALID HCONC
        by_cases HB : b₀ = b
        · subst b₀
          rw [← (PREVADDR previous_addr HCONC).2]
          exact HCONC
        · cases HGET : PTree.get b m.mem_concrete with
          | none =>
              rw [CAPTURED HGET, PTree.gso b₀ b addr m.mem_concrete HB]
              exact HCONC
          | some old_addr =>
              rw [← (PREVADDR old_addr HGET).2]
              exact HCONC

@[rocq_alias Mem.drop_perm_unchanged_on]
theorem drop_perm_unchanged_on (P : block → _root_.Int → Prop)
    (m : mem) (b : block) (lo hi : _root_.Int) (p : permission)
    (m' : mem) (DROP : drop_perm m b lo hi p = some m')
    (OUT : ∀ i, lo ≤ i → i < hi → ¬P b i) : unchanged_on P m m' := by
  constructor
  · rw [nextblock_drop m b lo hi p m' DROP]
    exact Ple_refl m.nextblock
  · intro b0 ofs k p' HP VALID
    constructor
    · intro HPERM
      apply perm_drop_3 m b lo hi p m' DROP b0 ofs k p'
      · by_cases HB : b0 = b
        · subst b0
          by_cases HRANGE : lo ≤ ofs ∧ ofs < hi
          · exact (OUT ofs HRANGE.1 HRANGE.2 HP).elim
          · right
            omega
        · exact Or.inl HB
      · exact HPERM
    · exact perm_drop_4 m b lo hi p m' DROP b0 ofs k p'
  · intro b0 ofs HP PERM
    unfold drop_perm at DROP
    split at DROP
    next HR =>
      injection DROP with HM
      subst m'
      rfl
    next HNOT => contradiction
  · intro b0 addr VALID HCONC
    rw [← concrete_drop m b lo hi p m' DROP]
    exact HCONC

@[rocq_alias Mem.unchanged_on_implies]
theorem unchanged_on_implies
    (P Q : block → _root_.Int → Prop) (m m' : mem)
    (UNCHANGED : unchanged_on P m m')
    (IMPL : ∀ b ofs, Q b ofs → valid_block m b → P b ofs) :
    unchanged_on Q m m' := by
  constructor
  · exact UNCHANGED.unchanged_on_nextblock
  · intro b ofs k p HQ VALID
    exact UNCHANGED.unchanged_on_perm b ofs k p (IMPL b ofs HQ VALID) VALID
  · intro b ofs HQ PERM
    exact UNCHANGED.unchanged_on_contents b ofs
      (IMPL b ofs HQ (perm_valid_block m b ofs Cur Readable PERM)) PERM
  · intro b addr VALID HCONC
    exact UNCHANGED.unchanged_concrete b addr VALID HCONC

/-! Allocation/injection compatibility used by Cminor generation. -/

@[rocq_alias Mem.alloc_right_inj]
theorem alloc_right_inj (f : meminj) (m1 m2 : mem)
    (lo hi : _root_.Int) (fresh : block) (m2' : mem)
    (MINJ : mem_inj f m1 m2)
    (ALLOC : alloc m2 lo hi = (m2', fresh)) : mem_inj f m1 m2' := by
  have UNCHANGED := alloc_unchanged_on (fun _ _ => True)
    m2 lo hi m2' fresh ALLOC
  refine {
    mi_perm := ?_
    mi_align := MINJ.mi_align
    mi_memval := ?_
  }
  · intro b1 b2 delta ofs k p MAP PERM
    exact perm_alloc_1 m2 lo hi m2' fresh ALLOC b2
      (ofs + delta) k p (MINJ.mi_perm b1 b2 delta ofs k p MAP PERM)
  · intro b1 ofs b2 delta MAP PERM
    have TARGET := MINJ.mi_perm b1 b2 delta ofs Cur Readable MAP PERM
    have CONTENTS :=
      UNCHANGED.unchanged_on_contents b2 (ofs + delta) trivial TARGET
    rw [CONTENTS]
    exact MINJ.mi_memval b1 ofs b2 delta MAP PERM

@[rocq_alias Mem.alloc_right_inject]
theorem alloc_right_inject (f : meminj) (m1 m2 : mem)
    (lo hi : _root_.Int) (fresh : block) (m2' : mem)
    (INJECT : inject f m1 m2)
    (ALLOC : alloc m2 lo hi = (m2', fresh)) : inject f m1 m2' := by
  refine {
    mi_inj := alloc_right_inj f m1 m2 lo hi fresh m2' INJECT.mi_inj ALLOC
    mi_freeblocks := INJECT.mi_freeblocks
    mi_mappedblocks := ?_
    mi_no_overlap := INJECT.mi_no_overlap
    mi_representable := INJECT.mi_representable
    mi_perm_inv := ?_
    mi_src_concrete_public := ?_
    mi_src_concrete_private := INJECT.mi_src_concrete_private
  }
  · intro b1 b2 delta MAP
    exact valid_block_alloc m2 lo hi m2' fresh ALLOC b2
      (INJECT.mi_mappedblocks b1 b2 delta MAP)
  · intro b1 ofs b2 delta k p MAP PERM
    have VALID := INJECT.mi_mappedblocks b1 b2 delta MAP
    have NE := valid_not_valid_diff m2 b2 fresh VALID
      (fresh_block_alloc m2 lo hi m2' fresh ALLOC)
    apply INJECT.mi_perm_inv b1 ofs b2 delta k p MAP
    exact perm_alloc_4 m2 lo hi m2' fresh ALLOC b2
      (ofs + delta) k p PERM NE
  · intro b1 b2 delta addr MAP SRC
    rw [← concrete_alloc m2 lo hi m2' fresh ALLOC]
    exact INJECT.mi_src_concrete_public b1 b2 delta addr MAP SRC

@[rocq_alias Mem.alloc_left_mapped_inj]
theorem alloc_left_mapped_inj (f : meminj) (m1 m2 : mem)
    (lo hi : _root_.Int) (m1' : mem) (b1 b2 : block)
    (delta : _root_.Int) (MINJ : mem_inj f m1 m2)
    (ALLOC : alloc m1 lo hi = (m1', b1))
    (VALID : valid_block m2 b2)
    (ALIGNED : inj_offset_aligned delta (hi - lo))
    (TARGET_PERMS : ∀ ofs k p, lo ≤ ofs ∧ ofs < hi →
      perm m2 b2 (ofs + delta) k p)
    (MAP_NEW : f b1 = some (b2, delta)) : mem_inj f m1' m2 := by
  have UNCHANGED := alloc_unchanged_on (fun _ _ => True)
    m1 lo hi m1' b1 ALLOC
  refine {
    mi_perm := ?_
    mi_align := ?_
    mi_memval := ?_
  }
  · intro b0 tb delta0 ofs k p MAP PERM
    by_cases NEW : b0 = b1
    · subst b0
      rw [MAP_NEW] at MAP
      cases MAP
      exact TARGET_PERMS ofs k p
        (perm_alloc_3 m1 lo hi m1' b1 ALLOC ofs k p PERM)
    · exact MINJ.mi_perm b0 tb delta0 ofs k p MAP
        (perm_alloc_4 m1 lo hi m1' b1 ALLOC b0 ofs k p PERM NEW)
  · intro b0 tb delta0 chunk ofs p MAP RANGE
    by_cases NEW : b0 = b1
    · subst b0
      rw [MAP_NEW] at MAP
      cases MAP
      apply ALIGNED chunk
      have POS := size_chunk_pos chunk
      have FIRST_PERM := RANGE ofs (by omega) (by omega)
      have LAST_PERM := RANGE (ofs + size_chunk chunk - 1)
        (by omega) (by omega)
      have FIRST_RANGE := perm_alloc_3 m1 lo hi m1' b1 ALLOC
        ofs Max p FIRST_PERM
      have LAST_RANGE := perm_alloc_3 m1 lo hi m1' b1 ALLOC
        (ofs + size_chunk chunk - 1) Max p LAST_PERM
      omega
    · apply MINJ.mi_align b0 tb delta0 chunk ofs p MAP
      intro pos HLO HHI
      exact perm_alloc_4 m1 lo hi m1' b1 ALLOC b0 pos Max p
        (RANGE pos HLO HHI) NEW
  · intro b0 ofs tb delta0 MAP PERM
    by_cases NEW : b0 = b1
    · subst b0
      have CONTENTS := congrArg
        (fun result : mem × block => result.1.mem_contents) ALLOC
      change allocContents m1 = m1'.mem_contents at CONTENTS
      rw [← CONTENTS]
      unfold allocContents
      rw [alloc_result m1 lo hi m1' b1 ALLOC, PMap.gss, ZMap.gi]
      exact memval_inject_undef _
    · have OLD_PERM := perm_alloc_4 m1 lo hi m1' b1 ALLOC b0
          ofs Cur Readable PERM NEW
      have CONTENTS :=
        UNCHANGED.unchanged_on_contents b0 ofs trivial OLD_PERM
      rw [CONTENTS]
      exact MINJ.mi_memval b0 ofs tb delta0 MAP OLD_PERM

@[rocq_alias Mem.alloc_left_mapped_inject]
theorem alloc_left_mapped_inject (f : meminj) (m1 m2 : mem)
    (lo hi : _root_.Int) (m1' : mem) (b1 b2 : block)
    (delta : _root_.Int) (INJECT : inject f m1 m2)
    (ALLOC : alloc m1 lo hi = (m1', b1))
    (VALID : valid_block m2 b2)
    (DELTA_RANGE : 0 ≤ delta ∧ delta ≤ Ptrofs.max_unsigned)
    (TARGET_REPRESENTABLE : ∀ ofs k p, perm m2 b2 ofs k p →
      delta = 0 ∨ 0 ≤ ofs ∧ ofs < Ptrofs.max_unsigned)
    (TARGET_PERMS : ∀ ofs k p, lo ≤ ofs ∧ ofs < hi →
      perm m2 b2 (ofs + delta) k p)
    (ALIGNED : inj_offset_aligned delta (hi - lo))
    (DISJOINT : ∀ b delta' ofs k p,
      f b = some (b2, delta') → perm m1 b ofs k p →
      lo + delta ≤ ofs + delta' ∧ ofs + delta' < hi + delta → False) :
    ∃ f', inject f' m1' m2 ∧ inject_incr f f' ∧
      f' b1 = some (b2, delta) ∧ ∀ b, b ≠ b1 → f' b = f b := by
  let f' : meminj := fun b =>
    if b = b1 then some (b2, delta) else f b
  have FRESH := fresh_block_alloc m1 lo hi m1' b1 ALLOC
  have OLD_NONE := INJECT.mi_freeblocks b1 FRESH
  have NEW_MAP : f' b1 = some (b2, delta) := by
    simp [f']
  have OTHER : ∀ b, b ≠ b1 → f' b = f b := by
    intro b NE
    simp [f', NE]
  have INCR : inject_incr f f' := by
    intro b tb delta' MAP
    by_cases NEW : b = b1
    · subst b
      rw [OLD_NONE] at MAP
      contradiction
    · rw [OTHER b NEW]
      exact MAP
  have OLD_MINJ : mem_inj f' m1 m2 := by
    refine {
      mi_perm := ?_
      mi_align := ?_
      mi_memval := ?_
    }
    · intro b tb delta' ofs k p MAP PERM
      by_cases NEW : b = b1
      · subst b
        exact (FRESH (perm_valid_block m1 b1 ofs k p PERM)).elim
      · rw [OTHER b NEW] at MAP
        exact INJECT.mi_inj.mi_perm b tb delta' ofs k p MAP PERM
    · intro b tb delta' chunk ofs p MAP RANGE
      by_cases NEW : b = b1
      · subst b
        have PERM := RANGE ofs (by omega) (by
          have POS := size_chunk_pos chunk
          omega)
        exact (FRESH (perm_valid_block m1 b1 ofs Max p PERM)).elim
      · rw [OTHER b NEW] at MAP
        exact INJECT.mi_inj.mi_align b tb delta' chunk ofs p MAP RANGE
    · intro b ofs tb delta' MAP PERM
      by_cases NEW : b = b1
      · subst b
        exact (FRESH (perm_valid_block m1 b1 ofs Cur Readable PERM)).elim
      · rw [OTHER b NEW] at MAP
        exact memval_inject_incr f f'
          _ _ (INJECT.mi_inj.mi_memval b ofs tb delta' MAP PERM) INCR
  have LOW_INJECT : mem_inj f' m1' m2 :=
    alloc_left_mapped_inj f' m1 m2 lo hi m1' b1 b2 delta
      OLD_MINJ ALLOC VALID ALIGNED TARGET_PERMS NEW_MAP
  have CONCRETE := concrete_alloc m1 lo hi m1' b1 ALLOC
  have FULL_INJECT : inject f' m1' m2 := by
    refine {
      mi_inj := LOW_INJECT
      mi_freeblocks := ?_
      mi_mappedblocks := ?_
      mi_no_overlap := ?_
      mi_representable := ?_
      mi_perm_inv := ?_
      mi_src_concrete_public := ?_
      mi_src_concrete_private := ?_
    }
    · intro b INVALID
      by_cases NEW : b = b1
      · subst b
        exact (INVALID (valid_new_block m1 lo hi m1' b1 ALLOC)).elim
      · rw [OTHER b NEW]
        apply INJECT.mi_freeblocks b
        intro VALID_OLD
        exact INVALID (valid_block_alloc m1 lo hi m1' b1 ALLOC b VALID_OLD)
    · intro b tb delta' MAP
      by_cases NEW : b = b1
      · subst b
        rw [NEW_MAP] at MAP
        cases MAP
        exact VALID
      · rw [OTHER b NEW] at MAP
        exact INJECT.mi_mappedblocks b tb delta' MAP
    · intro x tx dx y ty dy ox oy NE MAPX MAPY PERMX PERMY
      by_cases XNEW : x = b1
      · subst x
        by_cases YNEW : y = b1
        · subst y
          exact (NE rfl).elim
        · rw [NEW_MAP] at MAPX
          cases MAPX
          rw [OTHER y YNEW] at MAPY
          have OLDY := perm_alloc_4 m1 lo hi m1' b1 ALLOC y oy
            Max Nonempty PERMY YNEW
          by_cases TARGET_SAME : b2 = ty
          · subst ty
            right
            intro ADDR
            have XRANGE := perm_alloc_3 m1 lo hi m1' b1 ALLOC ox
              Max Nonempty PERMX
            exact DISJOINT y dy oy Max Nonempty MAPY OLDY (by omega)
          · exact Or.inl TARGET_SAME
      · by_cases YNEW : y = b1
        · subst y
          rw [NEW_MAP] at MAPY
          cases MAPY
          rw [OTHER x XNEW] at MAPX
          have OLDX := perm_alloc_4 m1 lo hi m1' b1 ALLOC x ox
            Max Nonempty PERMX XNEW
          by_cases TARGET_SAME : tx = b2
          · subst tx
            right
            intro ADDR
            have YRANGE := perm_alloc_3 m1 lo hi m1' b1 ALLOC oy
              Max Nonempty PERMY
            exact DISJOINT x dx ox Max Nonempty MAPX OLDX (by omega)
          · exact Or.inl TARGET_SAME
        · rw [OTHER x XNEW] at MAPX
          rw [OTHER y YNEW] at MAPY
          exact INJECT.mi_no_overlap x tx dx y ty dy ox oy NE MAPX MAPY
            (perm_alloc_4 m1 lo hi m1' b1 ALLOC x ox Max Nonempty PERMX XNEW)
            (perm_alloc_4 m1 lo hi m1' b1 ALLOC y oy Max Nonempty PERMY YNEW)
    · intro b tb delta' ptr MAP PERMS
      by_cases NEW : b = b1
      · subst b
        rw [NEW_MAP] at MAP
        cases MAP
        have URANGE := Ptrofs.unsigned_range_2 ptr
        refine ⟨DELTA_RANGE.1, by omega, ?_⟩
        rcases PERMS with PERM | PERM
        · have SOURCE_RANGE := perm_alloc_3 m1 lo hi m1' b1 ALLOC
              (Ptrofs.unsigned ptr) Max Nonempty PERM
          have TARGET := TARGET_PERMS (Ptrofs.unsigned ptr) Max Nonempty
            SOURCE_RANGE
          rcases TARGET_REPRESENTABLE (Ptrofs.unsigned ptr + delta)
              Max Nonempty TARGET with ZERO | RANGE
          · omega
          · omega
        · have SOURCE_RANGE := perm_alloc_3 m1 lo hi m1' b1 ALLOC
              (Ptrofs.unsigned ptr - 1) Max Nonempty PERM
          have TARGET := TARGET_PERMS (Ptrofs.unsigned ptr - 1)
            Max Nonempty SOURCE_RANGE
          rcases TARGET_REPRESENTABLE (Ptrofs.unsigned ptr - 1 + delta)
              Max Nonempty TARGET with ZERO | RANGE
          · omega
          · omega
      · rw [OTHER b NEW] at MAP
        apply INJECT.mi_representable b tb delta' ptr MAP
        rcases PERMS with PERM | PERM
        · exact Or.inl (perm_alloc_4 m1 lo hi m1' b1 ALLOC b
            (Ptrofs.unsigned ptr) Max Nonempty PERM NEW)
        · exact Or.inr (perm_alloc_4 m1 lo hi m1' b1 ALLOC b
            (Ptrofs.unsigned ptr - 1) Max Nonempty PERM NEW)
    · intro b ofs tb delta' k p MAP PERM
      by_cases NEW : b = b1
      · subst b
        rw [NEW_MAP] at MAP
        cases MAP
        by_cases RANGE : lo ≤ ofs ∧ ofs < hi
        · left
          exact perm_implies m1' b1 ofs k Freeable p
            (perm_alloc_2 m1 lo hi m1' b1 ALLOC ofs k RANGE)
            (perm_F_any p)
        · right
          intro SOURCE_PERM
          exact RANGE (perm_alloc_3 m1 lo hi m1' b1 ALLOC ofs
            Max Nonempty SOURCE_PERM)
      · rw [OTHER b NEW] at MAP
        rcases INJECT.mi_perm_inv b ofs tb delta' k p MAP PERM with
          OLD_PERM | OLD_NO_PERM
        · exact Or.inl (perm_alloc_1 m1 lo hi m1' b1 ALLOC b
            ofs k p OLD_PERM)
        · right
          intro SOURCE_PERM
          exact OLD_NO_PERM (perm_alloc_4 m1 lo hi m1' b1 ALLOC b
            ofs Max Nonempty SOURCE_PERM NEW)
    · intro b tb delta' addr MAP SRC
      by_cases NEW : b = b1
      · subst b
        rw [← CONCRETE] at SRC
        rw [alloc_result m1 lo hi m1' b1 ALLOC,
          logical_nextblock] at SRC
        contradiction
      · rw [OTHER b NEW] at MAP
        apply INJECT.mi_src_concrete_public b tb delta' addr MAP
        rw [CONCRETE]
        exact SRC
    · intro b MAP_NONE
      by_cases NEW : b = b1
      · subst b
        rw [NEW_MAP] at MAP_NONE
        contradiction
      · have OLD_MAP_NONE : f b = none := by
          rw [OTHER b NEW] at MAP_NONE
          exact MAP_NONE
        rw [← CONCRETE]
        exact INJECT.mi_src_concrete_private b OLD_MAP_NONE
  exact ⟨f', FULL_INJECT, INCR, NEW_MAP, OTHER⟩

@[rocq_alias Mem.alloc_parallel_inject]
theorem alloc_parallel_inject (f : meminj) (m1 m2 : mem)
    (lo1 hi1 : _root_.Int) (m1' : mem) (b1 : block)
    (lo2 hi2 : _root_.Int) (INJECT : inject f m1 m2)
    (ALLOC1 : alloc m1 lo1 hi1 = (m1', b1))
    (LOWER : lo2 ≤ lo1) (UPPER : hi1 ≤ hi2) :
    ∃ f' m2' b2,
      alloc m2 lo2 hi2 = (m2', b2) ∧
      inject f' m1' m2' ∧
      inject_incr f f' ∧
      f' b1 = some (b2, 0) ∧
      ∀ b, b ≠ b1 → f' b = f b := by
  cases ALLOC2 : alloc m2 lo2 hi2 with
  | mk m2' b2 =>
      have RIGHT : inject f m1 m2' :=
        alloc_right_inject f m1 m2 lo2 hi2 b2 m2' INJECT ALLOC2
      have TARGET_VALID : valid_block m2' b2 :=
        valid_new_block m2 lo2 hi2 m2' b2 ALLOC2
      have DELTA_RANGE :
          (0 : _root_.Int) ≤ 0 ∧ (0 : _root_.Int) ≤ Ptrofs.max_unsigned := by
        have MAX_NONNEG : (0 : _root_.Int) ≤ Ptrofs.max_unsigned := by
          unfold Ptrofs.max_unsigned wordMaxUnsigned
          have MODULUS_POS := wordModulus_pos Ptrofs.wordsize
          omega
        exact ⟨le_refl 0, MAX_NONNEG⟩
      have TARGET_REPRESENTABLE : ∀ ofs k p,
          perm m2' b2 ofs k p →
          (0 : _root_.Int) = 0 ∨
            (0 : _root_.Int) ≤ ofs ∧ ofs < Ptrofs.max_unsigned := by
        intro ofs k p PERM
        exact Or.inl rfl
      have TARGET_PERMS : ∀ ofs k p,
          lo1 ≤ ofs ∧ ofs < hi1 → perm m2' b2 (ofs + 0) k p := by
        intro ofs k p RANGE
        rw [_root_.Int.add_zero]
        apply perm_implies m2' b2 ofs k Freeable p
        · exact perm_alloc_2 m2 lo2 hi2 m2' b2 ALLOC2 ofs k
            ⟨by omega, by omega⟩
        · exact perm_F_any p
      have ALIGNED : inj_offset_aligned 0 (hi1 - lo1) := by
        intro chunk SIZE
        exact dvd_zero (align_chunk chunk)
      have DISJOINT : ∀ b delta' ofs k p,
          f b = some (b2, delta') → perm m1 b ofs k p →
          lo1 + 0 ≤ ofs + delta' ∧ ofs + delta' < hi1 + 0 → False := by
        intro b delta' ofs k p MAP PERM RANGE
        exact (fresh_block_alloc m2 lo2 hi2 m2' b2 ALLOC2)
          (INJECT.mi_mappedblocks b b2 delta' MAP)
      rcases alloc_left_mapped_inject f m1 m2' lo1 hi1 m1' b1 b2 0
          RIGHT ALLOC1 TARGET_VALID DELTA_RANGE TARGET_REPRESENTABLE
          TARGET_PERMS ALIGNED DISJOINT with
        ⟨f', FINAL_INJECT, INCR, NEW_MAP, OTHER⟩
      exact ⟨f', m2', b2, rfl, FINAL_INJECT, INCR, NEW_MAP, OTHER⟩

@[rocq_alias Mem.denormalize_inject_aux]
theorem denormalize_inject_aux (f : meminj) (m1 m2 : mem)
    (mi_inj_perm : ∀ b1 b2 delta ofs k p,
      f b1 = some (b2, delta) → perm m1 b1 ofs k p →
      perm m2 b2 (ofs + delta) k p)
    (src_concrete_private : ∀ b, f b = none →
      PTree.get b m1.mem_concrete = none)
    (mappedblocks : ∀ b b' delta, valid_block m1 b →
      f b = some (b', delta) → valid_block m2 b')
    (src_concrete_public : ∀ b1 b2 addr delta,
      f b1 = some (b2, delta) →
      PTree.get b1 m1.mem_concrete = some addr →
      PTree.get b2 m2.mem_concrete = some (addr - delta))
    (representable : ∀ b b' delta ofs,
      f b = some (b', delta) →
      (perm m1 b (Ptrofs.unsigned ofs) Max Nonempty ∨
        perm m1 b (Ptrofs.unsigned ofs - 1) Max Nonempty) →
      delta ≥ 0 ∧ 0 ≤ Ptrofs.unsigned ofs + delta ∧
        Ptrofs.unsigned ofs + delta ≤ Ptrofs.max_unsigned)
    (z : _root_.Int) (b : block) (ofs : _root_.Int)
    (DENOSRC : denormalize z m1 = some (b, ofs)) :
    ∃ b' ofs', denormalize z m2 = some (b', ofs') ∧
      ∃ delta, f b = some (b', delta) ∧ ofs' = ofs + delta := by
  obtain ⟨caddr, VALID, CONCRETE, OFFSET, PERM, RANGE, ADDRESS⟩ :=
    denormalize_info z m1 b ofs DENOSRC
  cases MAP : f b with
  | none =>
      have PRIVATE := src_concrete_private b MAP
      rw [CONCRETE] at PRIVATE
      contradiction
  | some target =>
      rcases target with ⟨b', delta⟩
      have TARGET_VALID := mappedblocks b b' delta VALID MAP
      have TARGET_CONCRETE :=
        src_concrete_public b b' caddr delta MAP CONCRETE
      have REPRESENTABLE := representable b b' delta (Ptrofs.repr ofs) MAP
        (Or.inl (by
          rw [Ptrofs.unsigned_repr ofs RANGE]
          exact PERM))
      have TARGET_PERM : perm m2 b' (ofs + delta) Max Nonempty :=
        mi_inj_perm b b' delta ofs Max Nonempty MAP PERM
      have TARGET_RANGE :
          0 ≤ ofs + delta ∧ ofs + delta ≤ Ptrofs.max_unsigned := by
        have SOURCE_UNSIGNED : Ptrofs.unsigned (Ptrofs.repr ofs) = ofs :=
          Ptrofs.unsigned_repr ofs RANGE
        rw [SOURCE_UNSIGNED] at REPRESENTABLE
        exact ⟨REPRESENTABLE.2.1, REPRESENTABLE.2.2⟩
      have TARGET_PTR2INT : ptr2int b' (ofs + delta) m2 = some z := by
        unfold ptr2int
        rw [TARGET_CONCRETE]
        simp only [Option.map_some, Option.some.injEq]
        omega
      have DENOTGT := ptr2int_to_denormalize_max b' (ofs + delta) m2 z
        TARGET_PTR2INT TARGET_RANGE TARGET_PERM
      exact ⟨b', ofs + delta, DENOTGT, delta, rfl, rfl⟩

@[rocq_alias Mem.denormalize_inject']
theorem denormalize_inject' (f : meminj) (m1 m2 : mem)
    (mi_inj_perm : ∀ b1 b2 delta ofs k p,
      f b1 = some (b2, delta) → perm m1 b1 ofs k p →
      perm m2 b2 (ofs + delta) k p)
    (src_concrete_private : ∀ b, f b = none →
      PTree.get b m1.mem_concrete = none)
    (mappedblocks : ∀ b b' delta, valid_block m1 b →
      f b = some (b', delta) → valid_block m2 b')
    (src_concrete_public : ∀ b1 b2 addr delta,
      f b1 = some (b2, delta) →
      PTree.get b1 m1.mem_concrete = some addr →
      PTree.get b2 m2.mem_concrete = some (addr - delta))
    (representable : ∀ b b' delta ofs,
      f b = some (b', delta) →
      (perm m1 b (Ptrofs.unsigned ofs) Max Nonempty ∨
        perm m1 b (Ptrofs.unsigned ofs - 1) Max Nonempty) →
      delta ≥ 0 ∧ 0 ≤ Ptrofs.unsigned ofs + delta ∧
        Ptrofs.unsigned ofs + delta ≤ Ptrofs.max_unsigned)
    (z : _root_.Int) (b : block) (ofs : _root_.Int)
    (DENOSRC : denormalize z m1 = some (b, ofs)) :
    ∃ b' ofs', denormalize z m2 = some (b', ofs') ∧
      Val.inject f (Vptr b (Ptrofs.repr ofs))
        (Vptr b' (Ptrofs.repr ofs')) := by
  rcases denormalize_inject_aux f m1 m2 mi_inj_perm src_concrete_private
      mappedblocks src_concrete_public representable z b ofs DENOSRC with
    ⟨b', ofs', DENOTGT, delta, MAP, OFFSET⟩
  obtain ⟨caddr, VALID, CONCRETE, SOURCE_OFFSET, PERM, RANGE, ADDRESS⟩ :=
    denormalize_info z m1 b ofs DENOSRC
  have REPRESENTABLE := representable b b' delta (Ptrofs.repr ofs) MAP
    (Or.inl (by
      rw [Ptrofs.unsigned_repr ofs RANGE]
      exact PERM))
  have DELTA_RANGE : 0 ≤ delta ∧ delta ≤ Ptrofs.max_unsigned := by
    have SOURCE_UNSIGNED : Ptrofs.unsigned (Ptrofs.repr ofs) = ofs :=
      Ptrofs.unsigned_repr ofs RANGE
    rw [SOURCE_UNSIGNED] at REPRESENTABLE
    constructor
    · exact REPRESENTABLE.1
    · omega
  refine ⟨b', ofs', DENOTGT, Val.inject_ptr b (Ptrofs.repr ofs) b'
    (Ptrofs.repr ofs') delta MAP ?_⟩
  rw [OFFSET, Ptrofs.add_unsigned]
  rw [Ptrofs.unsigned_repr ofs RANGE,
    Ptrofs.unsigned_repr delta DELTA_RANGE]

private theorem ptr_address_repr64_inject (z delta : _root_.Int)
    (ofs1 ofs2 : ptrofs)
    (OFS : ofs2 = Ptrofs.add ofs1 (Ptrofs.repr delta))
    (HARCH : Archi.ptr64 = true) :
    Int64.repr (z + Ptrofs.unsigned ofs1) =
      Int64.repr (z - delta + Ptrofs.unsigned ofs2) := by
  apply word_ext
  simp only [Int64.repr, wordRepr, OFS, Ptrofs.add_unsigned,
    Ptrofs.unsigned_repr_eq]
  have MOD : Ptrofs.modulus = wordModulus 64 := by
    simpa only [Int64.modulus] using Ptrofs.modulus_eq64 HARCH
  rw [← MOD]
  have INNER :
      (Ptrofs.unsigned ofs1 + delta % Ptrofs.modulus) %
          Ptrofs.modulus =
        (Ptrofs.unsigned ofs1 + delta) % Ptrofs.modulus :=
    _root_.Int.add_emod_emod _ _ _
  symm
  calc
    (z - delta + (Ptrofs.unsigned ofs1 + delta % Ptrofs.modulus) %
        Ptrofs.modulus) % Ptrofs.modulus =
      ((z - delta) % Ptrofs.modulus +
        ((Ptrofs.unsigned ofs1 + delta % Ptrofs.modulus) %
          Ptrofs.modulus) % Ptrofs.modulus) % Ptrofs.modulus := by
            rw [_root_.Int.add_emod]
    _ = ((z - delta) % Ptrofs.modulus +
        (Ptrofs.unsigned ofs1 + delta) % Ptrofs.modulus) %
          Ptrofs.modulus := by
            rw [_root_.Int.emod_emod, INNER]
    _ = (z - delta + (Ptrofs.unsigned ofs1 + delta)) %
          Ptrofs.modulus := (_root_.Int.add_emod _ _ _).symm
    _ = (z + Ptrofs.unsigned ofs1) % Ptrofs.modulus := by
          congr 1
          omega

private theorem ptr_address_repr32_inject (z delta : _root_.Int)
    (ofs1 ofs2 : ptrofs)
    (OFS : ofs2 = Ptrofs.add ofs1 (Ptrofs.repr delta))
    (HARCH : Archi.ptr64 = false) :
    Int.repr (z + Ptrofs.unsigned ofs1) =
      Int.repr (z - delta + Ptrofs.unsigned ofs2) := by
  apply word_ext
  simp only [Int.repr, wordRepr, OFS, Ptrofs.add_unsigned,
    Ptrofs.unsigned_repr_eq]
  have MOD : Ptrofs.modulus = wordModulus 32 := by
    simpa only [Int.modulus] using Ptrofs.modulus_eq32 HARCH
  rw [← MOD]
  have INNER :
      (Ptrofs.unsigned ofs1 + delta % Ptrofs.modulus) %
          Ptrofs.modulus =
        (Ptrofs.unsigned ofs1 + delta) % Ptrofs.modulus :=
    _root_.Int.add_emod_emod _ _ _
  symm
  calc
    (z - delta + (Ptrofs.unsigned ofs1 + delta % Ptrofs.modulus) %
        Ptrofs.modulus) % Ptrofs.modulus =
      ((z - delta) % Ptrofs.modulus +
        ((Ptrofs.unsigned ofs1 + delta % Ptrofs.modulus) %
          Ptrofs.modulus) % Ptrofs.modulus) % Ptrofs.modulus := by
            rw [_root_.Int.add_emod]
    _ = ((z - delta) % Ptrofs.modulus +
        (Ptrofs.unsigned ofs1 + delta) % Ptrofs.modulus) %
          Ptrofs.modulus := by
            rw [_root_.Int.emod_emod, INNER]
    _ = (z - delta + (Ptrofs.unsigned ofs1 + delta)) %
          Ptrofs.modulus := (_root_.Int.add_emod _ _ _).symm
    _ = (z + Ptrofs.unsigned ofs1) % Ptrofs.modulus := by
          congr 1
          omega

@[rocq_alias Mem.to_int_inject']
theorem to_int_inject' (f : meminj) (m1 m2 : mem)
    (src_concrete_public : ∀ b1 b2 addr delta,
      f b1 = some (b2, delta) →
      PTree.get b1 m1.mem_concrete = some addr →
      PTree.get b2 m2.mem_concrete = some (addr - delta))
    (v1 v2 : val) (VINJ : Val.inject f v1 v2)
    (v1' : val) (TOINT : to_int v1 m1 = some v1') :
    ∃ v2', to_int v2 m2 = some v2' ∧ Val.inject f v1' v2' := by
  cases VINJ with
  | inject_int i =>
      simp only [to_int, Option.some.injEq] at TOINT ⊢
      subst v1'
      exact ⟨Vint i, rfl, Val.inject_int i⟩
  | inject_long i =>
      simp only [to_int, Option.some.injEq] at TOINT ⊢
      subst v1'
      exact ⟨Vlong i, rfl, Val.inject_long i⟩
  | inject_float =>
      simp only [to_int] at TOINT
      cases TOINT
  | inject_single =>
      simp only [to_int] at TOINT
      cases TOINT
  | val_inject_undef =>
      simp only [to_int] at TOINT
      cases TOINT
  | inject_ptr b1 ofs1 b2 ofs2 delta MAP OFS =>
      change ptr2int_v (Vptr b1 ofs1) m1 = some v1' at TOINT
      change ∃ v2', ptr2int_v (Vptr b2 ofs2) m2 = some v2' ∧
        Val.inject f v1' v2'
      cases CONCRETE : PTree.get b1 m1.mem_concrete with
      | none =>
          simp [ptr2int_v, ptr2int, CONCRETE] at TOINT
      | some caddr =>
          have TARGET_CONCRETE :=
            src_concrete_public b1 b2 caddr delta MAP CONCRETE
          have SOURCE_PTR :
              ptr2int b1 (Ptrofs.unsigned ofs1) m1 =
                some (caddr + Ptrofs.unsigned ofs1) := by
            simp [ptr2int, CONCRETE]
          have TARGET_PTR :
              ptr2int b2 (Ptrofs.unsigned ofs2) m2 =
                some (caddr - delta + Ptrofs.unsigned ofs2) := by
            simp [ptr2int, TARGET_CONCRETE]
          simp only [ptr2int_v] at TOINT ⊢
          rw [SOURCE_PTR] at TOINT
          rw [TARGET_PTR]
          cases HARCH : Archi.ptr64 with
          | false =>
              simp only [HARCH, Bool.false_eq_true, if_false,
                Option.some.injEq] at TOINT ⊢
              subst v1'
              rw [← ptr_address_repr32_inject caddr delta ofs1 ofs2 OFS HARCH]
              exact ⟨Vint (Int.repr (caddr + Ptrofs.unsigned ofs1)), rfl,
                Val.inject_int _⟩
          | true =>
              simp only [HARCH, if_true, Option.some.injEq] at TOINT ⊢
              subst v1'
              rw [← ptr_address_repr64_inject caddr delta ofs1 ofs2 OFS HARCH]
              exact ⟨Vlong (Int64.repr (caddr + Ptrofs.unsigned ofs1)), rfl,
                Val.inject_long _⟩

@[rocq_alias Mem.to_ptr_inject']
theorem to_ptr_inject' (f : meminj) (m1 m2 : mem)
    (mi_inj_perm : ∀ b1 b2 delta ofs k p,
      f b1 = some (b2, delta) → perm m1 b1 ofs k p →
      perm m2 b2 (ofs + delta) k p)
    (src_concrete_private : ∀ b, f b = none →
      PTree.get b m1.mem_concrete = none)
    (mappedblocks : ∀ b b' delta, valid_block m1 b →
      f b = some (b', delta) → valid_block m2 b')
    (src_concrete_public : ∀ b1 b2 addr delta,
      f b1 = some (b2, delta) →
      PTree.get b1 m1.mem_concrete = some addr →
      PTree.get b2 m2.mem_concrete = some (addr - delta))
    (representable : ∀ b b' delta ofs,
      f b = some (b', delta) →
      (perm m1 b (Ptrofs.unsigned ofs) Max Nonempty ∨
        perm m1 b (Ptrofs.unsigned ofs - 1) Max Nonempty) →
      delta ≥ 0 ∧ 0 ≤ Ptrofs.unsigned ofs + delta ∧
        Ptrofs.unsigned ofs + delta ≤ Ptrofs.max_unsigned)
    (v1 v2 : val) (VINJ : Val.inject f v1 v2)
    (v1' : val) (TOPTR : to_ptr v1 m1 = some v1') :
    ∃ v2', to_ptr v2 m2 = some v2' ∧ Val.inject f v1' v2' := by
  cases VINJ with
  | inject_int i =>
      cases HARCH : Archi.ptr64 with
      | true =>
          simp only [to_ptr, HARCH, Bool.not_true, Bool.false_eq_true,
            if_false] at TOPTR
          cases TOPTR
      | false =>
          simp only [to_ptr, HARCH, Bool.not_false, if_true] at TOPTR ⊢
          by_cases ZERO : Int.eq i Int.zero = true
          · rw [if_pos ZERO] at TOPTR ⊢
            cases TOPTR
            exact ⟨Vnullptr, rfl, by
              simp only [Vnullptr, HARCH, Bool.false_eq_true, if_false]
              exact Val.inject_int Int.zero⟩
          · rw [if_neg ZERO] at TOPTR ⊢
            cases DENO : denormalize (Int.unsigned i) m1 with
            | none =>
                simp only [DENO, Option.map_none] at TOPTR
                cases TOPTR
            | some source =>
                rcases source with ⟨b, ofs⟩
                simp only [DENO, Option.map_some, Option.some.injEq] at TOPTR
                subst v1'
                rcases denormalize_inject' f m1 m2 mi_inj_perm
                    src_concrete_private mappedblocks src_concrete_public
                    representable (Int.unsigned i) b ofs DENO with
                  ⟨b', ofs', DENOTGT, INJECT⟩
                rw [DENOTGT]
                exact ⟨Vptr b' (Ptrofs.repr ofs'), rfl, INJECT⟩
  | inject_long i =>
      cases HARCH : Archi.ptr64 with
      | false =>
          simp only [to_ptr, HARCH, Bool.false_eq_true, if_false] at TOPTR
          cases TOPTR
      | true =>
          simp only [to_ptr, HARCH, if_true] at TOPTR ⊢
          by_cases ZERO : Int64.eq i Int64.zero = true
          · rw [if_pos ZERO] at TOPTR ⊢
            cases TOPTR
            exact ⟨Vnullptr, rfl, by
              simp only [Vnullptr, HARCH, if_true]
              exact Val.inject_long Int64.zero⟩
          · rw [if_neg ZERO] at TOPTR ⊢
            cases DENO : denormalize (Int64.unsigned i) m1 with
            | none =>
                simp only [DENO, Option.map_none] at TOPTR
                cases TOPTR
            | some source =>
                rcases source with ⟨b, ofs⟩
                simp only [DENO, Option.map_some, Option.some.injEq] at TOPTR
                subst v1'
                rcases denormalize_inject' f m1 m2 mi_inj_perm
                    src_concrete_private mappedblocks src_concrete_public
                    representable (Int64.unsigned i) b ofs DENO with
                  ⟨b', ofs', DENOTGT, INJECT⟩
                rw [DENOTGT]
                exact ⟨Vptr b' (Ptrofs.repr ofs'), rfl, INJECT⟩
  | inject_ptr b1 ofs1 b2 ofs2 delta MAP OFS =>
      simp only [to_ptr, Option.some.injEq] at TOPTR ⊢
      subst v1'
      exact ⟨Vptr b2 ofs2, rfl,
        Val.inject_ptr b1 ofs1 b2 ofs2 delta MAP OFS⟩
  | inject_float =>
      simp only [to_ptr] at TOPTR
      cases TOPTR
  | inject_single =>
      simp only [to_ptr] at TOPTR
      cases TOPTR
  | val_inject_undef =>
      simp only [to_ptr] at TOPTR
      cases TOPTR

@[rocq_alias Mem.to_int_inject]
theorem to_int_inject (f : meminj) (m1 m2 : mem)
    (INJ : inject f m1 m2) (v1 v2 : val)
    (VINJ : Val.inject f v1 v2) (v1' : val)
    (TOINT : to_int v1 m1 = some v1') :
    ∃ v2', to_int v2 m2 = some v2' ∧ Val.inject f v1' v2' := by
  apply to_int_inject' f m1 m2
  · intro b1 b2 addr delta MAP CONCRETE
    exact INJ.mi_src_concrete_public b1 b2 delta addr MAP CONCRETE
  · exact VINJ
  · exact TOINT

@[rocq_alias Mem.denormalize_inject]
theorem denormalize_inject (f : meminj) (m1 m2 : mem)
    (z : _root_.Int) (b : block) (ofs : _root_.Int)
    (INJ : inject f m1 m2)
    (DENOSRC : denormalize z m1 = some (b, ofs)) :
    ∃ b' ofs', denormalize z m2 = some (b', ofs') ∧
      Val.inject f (Vptr b (Ptrofs.repr ofs))
        (Vptr b' (Ptrofs.repr ofs')) := by
  apply denormalize_inject' f m1 m2
  · exact INJ.mi_inj.mi_perm
  · exact INJ.mi_src_concrete_private
  · intro source target delta VALID MAP
    exact INJ.mi_mappedblocks source target delta MAP
  · intro b1 b2 addr delta MAP CONCRETE
    exact INJ.mi_src_concrete_public b1 b2 delta addr MAP CONCRETE
  · exact INJ.mi_representable
  · exact DENOSRC

@[rocq_alias Mem.to_ptr_inject]
theorem to_ptr_inject (f : meminj) (m1 m2 : mem)
    (INJ : inject f m1 m2) (v1 v2 : val)
    (VINJ : Val.inject f v1 v2) (v1' : val)
    (TOPTR : to_ptr v1 m1 = some v1') :
    ∃ v2', to_ptr v2 m2 = some v2' ∧ Val.inject f v1' v2' := by
  apply to_ptr_inject' f m1 m2
  · exact INJ.mi_inj.mi_perm
  · exact INJ.mi_src_concrete_private
  · intro source target delta VALID MAP
    exact INJ.mi_mappedblocks source target delta MAP
  · intro b1 b2 addr delta MAP CONCRETE
    exact INJ.mi_src_concrete_public b1 b2 delta addr MAP CONCRETE
  · exact INJ.mi_representable
  · exact VINJ
  · exact TOPTR

@[rocq_alias Mem.loadv_inject]
theorem loadv_inject (f : meminj) (m1 m2 : mem)
    (chunk : memory_chunk) (a1 a2 : val) (v1 : val)
    (INJECT : inject f m1 m2)
    (LOAD : loadv chunk m1 a1 = some v1)
    (VINJ : Val.inject f a1 a2) :
    ∃ v2, loadv chunk m2 a2 = some v2 ∧ Val.inject f v1 v2 := by
  unfold loadv at LOAD
  cases TOPTR : to_ptr a1 m1 with
  | none =>
      simp only [TOPTR] at LOAD
      cases LOAD
  | some ptr =>
      cases ptr with
      | Vundef =>
          simp only [TOPTR] at LOAD
          cases LOAD
      | Vint i =>
          simp only [TOPTR] at LOAD
          cases LOAD
      | Vlong i =>
          simp only [TOPTR] at LOAD
          cases LOAD
      | Vfloat x =>
          simp only [TOPTR] at LOAD
          cases LOAD
      | Vsingle x =>
          simp only [TOPTR] at LOAD
          cases LOAD
      | Vptr b ofs =>
          simp only [TOPTR] at LOAD
          rcases to_ptr_inject f m1 m2 INJECT a1 a2 VINJ
              (Vptr b ofs) TOPTR with
            ⟨ptr2, TARGET_PTR, PTR_INJECT⟩
          cases PTR_INJECT with
          | inject_ptr b1 ofs1 b2 ofs2 delta MAP OFFSET =>
              have SOURCE_VALID :
                  valid_access m1 chunk b (Ptrofs.unsigned ofs) Readable :=
                load_valid_access m1 chunk b (Ptrofs.unsigned ofs) v1 LOAD
              have SOURCE_VALID_NONEMPTY :
                  valid_access m1 chunk b (Ptrofs.unsigned ofs) Nonempty := by
                refine ⟨?_, SOURCE_VALID.2⟩
                intro q LO HI
                exact perm_implies m1 b q Cur Readable Nonempty
                  (SOURCE_VALID.1 q LO HI) (perm_any_N Readable)
              have ADDRESS :
                  Ptrofs.unsigned ofs2 = Ptrofs.unsigned ofs + delta := by
                rw [OFFSET]
                exact address_inject' f m1 m2 chunk b ofs b2 delta
                  INJECT SOURCE_VALID_NONEMPTY MAP
              rcases load_inject f m1 m2 chunk b
                  (Ptrofs.unsigned ofs) b2 delta v1 INJECT LOAD MAP with
                ⟨v2, TARGET_LOAD, VALUE_INJECT⟩
              refine ⟨v2, ?_, VALUE_INJECT⟩
              unfold loadv
              rw [TARGET_PTR]
              change load chunk m2 b2 (Ptrofs.unsigned ofs2) = some v2
              rw [ADDRESS]
              exact TARGET_LOAD

@[rocq_alias Mem.loadv_inject_backward]
theorem loadv_inject_backward (f : meminj) (m1 m2 : mem)
    (chunk : memory_chunk) (a1 a2 : val) (v2 : val)
    (INJECT : inject f m1 m2)
    (LOADTGT : loadv chunk m2 a2 = some v2)
    (VINJ : Val.inject f a1 a2) :
    (∃ v1, loadv chunk m1 a1 = some v1 ∧ Val.inject f v1 v2) ∨
      loadv chunk m1 a1 = none := by
  cases LOADSRC : loadv chunk m1 a1 with
  | none => exact Or.inr rfl
  | some v1 =>
      rcases loadv_inject f m1 m2 chunk a1 a2 v1
          INJECT LOADSRC VINJ with ⟨v2', LOADTGT', VALUE⟩
      have RESULT : v2' = v2 := Option.some.inj
        (LOADTGT'.symm.trans LOADTGT)
      subst v2'
      exact Or.inl ⟨v1, rfl, VALUE⟩

@[rocq_alias Mem.store_mapped_inject]
theorem store_mapped_inject (f : meminj) (chunk : memory_chunk)
    (m1 : mem) (b1 : block) (ofs : _root_.Int) (v1 : val)
    (n1 m2 : mem) (b2 : block) (delta : _root_.Int) (v2 : val)
    (INJECT : inject f m1 m2)
    (STORE1 : store chunk m1 b1 ofs v1 = some n1)
    (MAP : f b1 = some (b2, delta))
    (VALUE_INJECT : Val.inject f v1 v2) :
    ∃ n2,
      store chunk m2 b2 (ofs + delta) v2 = some n2 ∧
      inject f n1 n2 := by
  rcases store_mapped_inj f chunk m1 b1 ofs v1 n1 m2 b2 delta v2
      INJECT.mi_inj STORE1 INJECT.mi_no_overlap MAP VALUE_INJECT with
    ⟨n2, STORE2, CORE⟩
  refine ⟨n2, STORE2, {
    mi_inj := CORE
    mi_freeblocks := ?_
    mi_mappedblocks := ?_
    mi_no_overlap := ?_
    mi_representable := ?_
    mi_perm_inv := ?_
    mi_src_concrete_public := ?_
    mi_src_concrete_private := ?_
  }⟩
  · intro b INVALID
    apply INJECT.mi_freeblocks b
    intro VALID
    unfold valid_block at INVALID VALID
    rw [nextblock_store chunk m1 b1 ofs v1 n1 STORE1] at INVALID
    exact INVALID VALID
  · intro b b' d BLOCK_MAP
    have VALID := INJECT.mi_mappedblocks b b' d BLOCK_MAP
    unfold valid_block at VALID ⊢
    rw [nextblock_store chunk m2 b2 (ofs + delta) v2 n2 STORE2]
    exact VALID
  · intro sb sb' sd tb tb' td sofs tofs NE SMAP TMAP SPERM TPERM
    apply INJECT.mi_no_overlap sb sb' sd tb tb' td sofs tofs NE SMAP TMAP
    · exact perm_store_2 chunk m1 b1 ofs v1 n1 STORE1
        sb sofs Max Nonempty SPERM
    · exact perm_store_2 chunk m1 b1 ofs v1 n1 STORE1
        tb tofs Max Nonempty TPERM
  · intro b b' d ptrOfs BLOCK_MAP PERMS
    apply INJECT.mi_representable b b' d ptrOfs BLOCK_MAP
    rcases PERMS with PERM | PERM
    · exact Or.inl (perm_store_2 chunk m1 b1 ofs v1 n1 STORE1
        b (Ptrofs.unsigned ptrOfs) Max Nonempty PERM)
    · exact Or.inr (perm_store_2 chunk m1 b1 ofs v1 n1 STORE1
        b (Ptrofs.unsigned ptrOfs - 1) Max Nonempty PERM)
  · intro sb q tb d k p BLOCK_MAP TARGET_PERM
    have OLD_TARGET := perm_store_2 chunk m2 b2 (ofs + delta) v2 n2
      STORE2 tb (q + d) k p TARGET_PERM
    rcases INJECT.mi_perm_inv sb q tb d k p BLOCK_MAP OLD_TARGET with
      SOURCE_PERM | SOURCE_NONE
    · exact Or.inl (perm_store_1 chunk m1 b1 ofs v1 n1 STORE1
        sb q k p SOURCE_PERM)
    · exact Or.inr (by
        intro NEW_SOURCE
        exact SOURCE_NONE (perm_store_2 chunk m1 b1 ofs v1 n1 STORE1
          sb q Max Nonempty NEW_SOURCE))
  · intro sb tb d addr BLOCK_MAP SOURCE_CONCRETE
    have SOURCE_SAME := concrete_store chunk m1 n1 b1 ofs v1 STORE1
    have TARGET_SAME := concrete_store chunk m2 n2 b2 (ofs + delta) v2 STORE2
    rw [← TARGET_SAME]
    apply INJECT.mi_src_concrete_public sb tb d addr BLOCK_MAP
    rw [SOURCE_SAME]
    exact SOURCE_CONCRETE
  · intro b BLOCK_NONE
    have SOURCE_SAME := concrete_store chunk m1 n1 b1 ofs v1 STORE1
    rw [← SOURCE_SAME]
    exact INJECT.mi_src_concrete_private b BLOCK_NONE

@[rocq_alias Mem.storebytes_mapped_inject]
theorem storebytes_mapped_inject (f : meminj) (m1 : mem)
    (b1 : block) (ofs : _root_.Int) (bytes1 : List memval)
    (n1 m2 : mem) (b2 : block) (delta : _root_.Int)
    (bytes2 : List memval) (INJECT : inject f m1 m2)
    (STORE1 : storebytes m1 b1 ofs bytes1 = some n1)
    (MAP : f b1 = some (b2, delta))
    (BYTES_INJECT : List.Forall₂ (memval_inject f) bytes1 bytes2) :
    ∃ n2,
      storebytes m2 b2 (ofs + delta) bytes2 = some n2 ∧
      inject f n1 n2 := by
  rcases storebytes_mapped_inj f m1 b1 ofs bytes1 n1 m2 b2 delta
      bytes2 INJECT.mi_inj STORE1 INJECT.mi_no_overlap MAP BYTES_INJECT with
    ⟨n2, STORE2, CORE⟩
  refine ⟨n2, STORE2, {
    mi_inj := CORE
    mi_freeblocks := ?_
    mi_mappedblocks := ?_
    mi_no_overlap := ?_
    mi_representable := ?_
    mi_perm_inv := ?_
    mi_src_concrete_public := ?_
    mi_src_concrete_private := ?_
  }⟩
  · intro b INVALID
    apply INJECT.mi_freeblocks b
    intro VALID
    exact INVALID (storebytes_valid_block_1 m1 b1 ofs bytes1 n1 STORE1
      b VALID)
  · intro b b' d BLOCK_MAP
    exact storebytes_valid_block_1 m2 b2 (ofs + delta) bytes2 n2 STORE2
      b' (INJECT.mi_mappedblocks b b' d BLOCK_MAP)
  · intro sb sb' sd tb tb' td sofs tofs NE SMAP TMAP SPERM TPERM
    apply INJECT.mi_no_overlap sb sb' sd tb tb' td sofs tofs NE SMAP TMAP
    · exact perm_storebytes_2 m1 b1 ofs bytes1 n1 STORE1
        sb sofs Max Nonempty SPERM
    · exact perm_storebytes_2 m1 b1 ofs bytes1 n1 STORE1
        tb tofs Max Nonempty TPERM
  · intro b b' d ptrOfs BLOCK_MAP PERMS
    apply INJECT.mi_representable b b' d ptrOfs BLOCK_MAP
    rcases PERMS with PERM | PERM
    · exact Or.inl (perm_storebytes_2 m1 b1 ofs bytes1 n1 STORE1
        b (Ptrofs.unsigned ptrOfs) Max Nonempty PERM)
    · exact Or.inr (perm_storebytes_2 m1 b1 ofs bytes1 n1 STORE1
        b (Ptrofs.unsigned ptrOfs - 1) Max Nonempty PERM)
  · intro sb q tb d k p BLOCK_MAP TARGET_PERM
    have OLD_TARGET := perm_storebytes_2 m2 b2 (ofs + delta) bytes2 n2
      STORE2 tb (q + d) k p TARGET_PERM
    rcases INJECT.mi_perm_inv sb q tb d k p BLOCK_MAP OLD_TARGET with
      SOURCE_PERM | SOURCE_NONE
    · exact Or.inl (perm_storebytes_1 m1 b1 ofs bytes1 n1 STORE1
        sb q k p SOURCE_PERM)
    · exact Or.inr (by
        intro NEW_SOURCE
        exact SOURCE_NONE (perm_storebytes_2 m1 b1 ofs bytes1 n1 STORE1
          sb q Max Nonempty NEW_SOURCE))
  · intro sb tb d addr BLOCK_MAP SOURCE_CONCRETE
    have SOURCE_SAME := concrete_storebytes m1 b1 ofs bytes1 n1 STORE1
    have TARGET_SAME := concrete_storebytes m2 b2 (ofs + delta) bytes2 n2 STORE2
    rw [← TARGET_SAME]
    apply INJECT.mi_src_concrete_public sb tb d addr BLOCK_MAP
    rw [SOURCE_SAME]
    exact SOURCE_CONCRETE
  · intro b BLOCK_NONE
    have SOURCE_SAME := concrete_storebytes m1 b1 ofs bytes1 n1 STORE1
    rw [← SOURCE_SAME]
    exact INJECT.mi_src_concrete_private b BLOCK_NONE

private theorem store_denormalized_mapped_inject (f : meminj)
    (chunk : memory_chunk) (m1 m2 : mem) (z : _root_.Int)
    (b1 : block) (ofs1 : _root_.Int) (b2 : block)
    (ofs2 : _root_.Int) (v1 v2 : val) (n1 : mem)
    (INJECT : inject f m1 m2)
    (SOURCE_DENO : denormalize z m1 = some (b1, ofs1))
    (TARGET_DENO : denormalize z m2 = some (b2, ofs2))
    (PTR_INJECT : Val.inject f
      (Vptr b1 (Ptrofs.repr ofs1)) (Vptr b2 (Ptrofs.repr ofs2)))
    (STORE1 : store chunk m1 b1 ofs1 v1 = some n1)
    (VALUE_INJECT : Val.inject f v1 v2) :
    ∃ n2, store chunk m2 b2 ofs2 v2 = some n2 ∧ inject f n1 n2 := by
  cases PTR_INJECT with
  | inject_ptr _ _ _ _ delta MAP OFFSET =>
      have SOURCE_RANGE := denormalize_in_range z m1 b1 ofs1 SOURCE_DENO
      have TARGET_RANGE := denormalize_in_range z m2 b2 ofs2 TARGET_DENO
      have SOURCE_UNSIGNED : Ptrofs.unsigned (Ptrofs.repr ofs1) = ofs1 :=
        Ptrofs.unsigned_repr ofs1 ⟨SOURCE_RANGE.1, by
          unfold Ptrofs.max_unsigned wordMaxUnsigned
          unfold Ptrofs.modulus at SOURCE_RANGE
          omega⟩
      have TARGET_UNSIGNED : Ptrofs.unsigned (Ptrofs.repr ofs2) = ofs2 :=
        Ptrofs.unsigned_repr ofs2 ⟨TARGET_RANGE.1, by
          unfold Ptrofs.max_unsigned wordMaxUnsigned
          unfold Ptrofs.modulus at TARGET_RANGE
          omega⟩
      have SOURCE_VALID_WRITABLE :=
        store_valid_access_3 chunk m1 b1 ofs1 v1 n1 STORE1
      have SOURCE_VALID_NONEMPTY :
          valid_access m1 chunk b1 (Ptrofs.unsigned (Ptrofs.repr ofs1))
            Nonempty := by
        rw [SOURCE_UNSIGNED]
        exact ⟨fun q LO HI =>
          perm_implies m1 b1 q Cur Writable Nonempty
            (SOURCE_VALID_WRITABLE.1 q LO HI) (perm_any_N Writable),
          SOURCE_VALID_WRITABLE.2⟩
      have ADDRESS := address_inject' f m1 m2 chunk b1
        (Ptrofs.repr ofs1) b2 delta INJECT SOURCE_VALID_NONEMPTY MAP
      have OFFSET_EQ : ofs2 = ofs1 + delta := by
        calc
          ofs2 = Ptrofs.unsigned (Ptrofs.repr ofs2) := TARGET_UNSIGNED.symm
          _ = Ptrofs.unsigned
              (Ptrofs.add (Ptrofs.repr ofs1) (Ptrofs.repr delta)) := by
                rw [OFFSET]
          _ = Ptrofs.unsigned (Ptrofs.repr ofs1) + delta := ADDRESS
          _ = ofs1 + delta := by rw [SOURCE_UNSIGNED]
      rw [OFFSET_EQ]
      exact store_mapped_inject f chunk m1 b1 ofs1 v1 n1 m2 b2 delta
        v2 INJECT STORE1 MAP VALUE_INJECT

@[rocq_alias Mem.storev_mapped_inject]
theorem storev_mapped_inject (f : meminj) (chunk : memory_chunk)
    (m1 : mem) (a1 : val) (v1 : val) (n1 m2 : mem)
    (a2 v2 : val) (INJECT : inject f m1 m2)
    (STORE1 : storev chunk m1 a1 v1 = some n1)
    (ADDR_INJECT : Val.inject f a1 a2)
    (VALUE_INJECT : Val.inject f v1 v2) :
    ∃ n2,
      storev chunk m2 a2 v2 = some n2 ∧ inject f n1 n2 := by
  cases ADDR_INJECT with
  | inject_int i =>
      simp only [storev] at STORE1 ⊢
      cases HARCH : Archi.ptr64 with
      | true =>
          simp only [HARCH, Bool.not_true, Bool.false_eq_true, if_false]
            at STORE1
          cases STORE1
      | false =>
          simp only [HARCH, Bool.not_false, if_true] at STORE1 ⊢
          cases SOURCE_DENO : denormalize (Int.unsigned i) m1 with
          | none =>
              simp only [SOURCE_DENO, Option.bind_none] at STORE1
              cases STORE1
          | some p =>
              rcases p with ⟨b1, ofs1⟩
              simp only [SOURCE_DENO, Option.bind_some] at STORE1
              rcases denormalize_inject f m1 m2 (Int.unsigned i) b1 ofs1
                  INJECT SOURCE_DENO with
                ⟨b2, ofs2, TARGET_DENO, PTR_INJECT⟩
              rw [TARGET_DENO]
              exact store_denormalized_mapped_inject f chunk m1 m2
                (Int.unsigned i) b1 ofs1 b2 ofs2 v1 v2 n1 INJECT
                SOURCE_DENO TARGET_DENO PTR_INJECT STORE1 VALUE_INJECT
  | inject_long i =>
      simp only [storev] at STORE1 ⊢
      cases HARCH : Archi.ptr64 with
      | false =>
          simp only [HARCH, Bool.false_eq_true, if_false] at STORE1
          cases STORE1
      | true =>
          simp only [HARCH, if_true] at STORE1 ⊢
          cases SOURCE_DENO : denormalize (Int64.unsigned i) m1 with
          | none =>
              simp only [SOURCE_DENO, Option.bind_none] at STORE1
              cases STORE1
          | some p =>
              rcases p with ⟨b1, ofs1⟩
              simp only [SOURCE_DENO, Option.bind_some] at STORE1
              rcases denormalize_inject f m1 m2 (Int64.unsigned i) b1 ofs1
                  INJECT SOURCE_DENO with
                ⟨b2, ofs2, TARGET_DENO, PTR_INJECT⟩
              rw [TARGET_DENO]
              exact store_denormalized_mapped_inject f chunk m1 m2
                (Int64.unsigned i) b1 ofs1 b2 ofs2 v1 v2 n1 INJECT
                SOURCE_DENO TARGET_DENO PTR_INJECT STORE1 VALUE_INJECT
  | inject_float x =>
      simp only [storev] at STORE1
      cases STORE1
  | inject_single x =>
      simp only [storev] at STORE1
      cases STORE1
  | inject_ptr b1 ofs1 b2 ofs2 delta MAP OFFSET =>
      simp only [storev] at STORE1 ⊢
      have SOURCE_VALID_WRITABLE := store_valid_access_3 chunk m1 b1
        (Ptrofs.unsigned ofs1) v1 n1 STORE1
      have SOURCE_VALID_NONEMPTY :
          valid_access m1 chunk b1 (Ptrofs.unsigned ofs1) Nonempty :=
        ⟨fun q LO HI =>
          perm_implies m1 b1 q Cur Writable Nonempty
            (SOURCE_VALID_WRITABLE.1 q LO HI) (perm_any_N Writable),
          SOURCE_VALID_WRITABLE.2⟩
      have ADDRESS := address_inject' f m1 m2 chunk b1 ofs1 b2 delta
        INJECT SOURCE_VALID_NONEMPTY MAP
      rw [OFFSET, ADDRESS]
      exact store_mapped_inject f chunk m1 b1 (Ptrofs.unsigned ofs1)
        v1 n1 m2 b2 delta v2 INJECT STORE1 MAP VALUE_INJECT
  | val_inject_undef addr =>
      simp only [storev] at STORE1
      cases STORE1

/-! Preservation of `drop_perm` by a mapped memory injection. -/

@[rocq_alias Mem.drop_mapped_inj]
theorem drop_mapped_inj (f : meminj) (m1 m2 : mem)
    (b1 b2 : block) (delta lo hi : _root_.Int) (p : permission)
    (m1' : mem) (MINJ : mem_inj f m1 m2)
    (DROP1 : drop_perm m1 b1 lo hi p = some m1')
    (NO_OVERLAP : meminj_no_overlap f m1)
    (MAP : f b1 = some (b2, delta)) :
    ∃ m2', drop_perm m2 b2 (lo + delta) (hi + delta) p = some m2' ∧
      mem_inj f m1' m2' := by
  have TARGET_RANGE :
      range_perm m2 b2 (lo + delta) (hi + delta) Cur Freeable := by
    intro targetOfs LOWER UPPER
    have SOURCE_PERM := range_perm_drop_1 m1 b1 lo hi p m1' DROP1
      (targetOfs - delta) (by omega) (by omega)
    have TARGET_PERM := MINJ.mi_perm b1 b2 delta
      (targetOfs - delta) Cur Freeable MAP SOURCE_PERM
    have OFFSET : targetOfs - delta + delta = targetOfs := by omega
    rw [OFFSET] at TARGET_PERM
    exact TARGET_PERM
  rcases range_perm_drop_2 m2 b2 (lo + delta) (hi + delta) p
      TARGET_RANGE with ⟨m2', DROP2⟩
  refine ⟨m2', DROP2, ?_⟩
  apply mem_inj.mk
  · intro source target delta' ofs k p' SOURCE_MAP SOURCE_PERM
    have SOURCE_PERM_OLD := perm_drop_4 m1 b1 lo hi p m1' DROP1
      source ofs k p' SOURCE_PERM
    have TARGET_PERM_OLD := MINJ.mi_perm source target delta'
      ofs k p' SOURCE_MAP SOURCE_PERM_OLD
    by_cases SAME : source = b1
    · subst source
      rw [MAP] at SOURCE_MAP
      cases SOURCE_MAP
      by_cases BEFORE : ofs < lo
      · exact perm_drop_3 m2 b2 (lo + delta) (hi + delta) p m2'
          DROP2 b2 (ofs + delta) k p'
          (Or.inr (Or.inl (by omega))) TARGET_PERM_OLD
      · by_cases AFTER : hi ≤ ofs
        · exact perm_drop_3 m2 b2 (lo + delta) (hi + delta) p m2'
            DROP2 b2 (ofs + delta) k p'
            (Or.inr (Or.inr (by omega))) TARGET_PERM_OLD
        · have ORDER : perm_order p p' :=
            perm_drop_2 m1 b1 lo hi p m1' DROP1 ofs k p'
              ⟨by omega, by omega⟩ SOURCE_PERM
          apply perm_implies m2' b2 (ofs + delta) k p p'
          · exact perm_drop_1 m2 b2 (lo + delta) (hi + delta) p
              m2' DROP2 (ofs + delta) k ⟨by omega, by omega⟩
          · exact ORDER
    · have OUTSIDE : target ≠ b2 ∨
          ofs + delta' < lo + delta ∨ hi + delta ≤ ofs + delta' := by
        by_cases DIFFERENT_TARGET : target ≠ b2
        · exact Or.inl DIFFERENT_TARGET
        · right
          by_cases BEFORE : ofs + delta' < lo + delta
          · exact Or.inl BEFORE
          · right
            by_contra NOT_AFTER
            have SOURCE_MAX : perm m1 source ofs Max Nonempty :=
              perm_implies m1 source ofs Max p' Nonempty
                (perm_max m1 source ofs k p' SOURCE_PERM_OLD)
                (perm_any_N p')
            let sourceOfs := ofs + delta' - delta
            have SOURCE_RANGE : lo ≤ sourceOfs ∧ sourceOfs < hi := by
              dsimp [sourceOfs]
              omega
            have MAPPED_MAX : perm m1 b1 sourceOfs Max Nonempty :=
              perm_cur_max m1 b1 sourceOfs Nonempty
                (perm_implies m1 b1 sourceOfs Cur Freeable Nonempty
                  (range_perm_drop_1 m1 b1 lo hi p m1' DROP1
                    sourceOfs SOURCE_RANGE.1 SOURCE_RANGE.2)
                  (perm_any_N Freeable))
            have DISJOINT := NO_OVERLAP source target delta' b1 b2 delta
              ofs sourceOfs SAME SOURCE_MAP MAP SOURCE_MAX MAPPED_MAX
            rcases DISJOINT with BLOCK | OFFSET
            · exact DIFFERENT_TARGET BLOCK
            · dsimp [sourceOfs] at OFFSET
              exact OFFSET (by omega)
      exact perm_drop_3 m2 b2 (lo + delta) (hi + delta) p m2'
        DROP2 target (ofs + delta') k p' OUTSIDE TARGET_PERM_OLD
  · intro source target delta' chunk ofs p' SOURCE_MAP SOURCE_RANGE
    apply MINJ.mi_align source target delta' chunk ofs p' SOURCE_MAP
    intro q LOWER UPPER
    exact perm_drop_4 m1 b1 lo hi p m1' DROP1 source q Max p'
      (SOURCE_RANGE q LOWER UPPER)
  · intro source ofs target delta' SOURCE_MAP SOURCE_PERM
    have SOURCE_CONTENTS : m1'.mem_contents = m1.mem_contents := by
      unfold drop_perm at DROP1
      split at DROP1
      next =>
        injection DROP1 with MEMORY
        subst m1'
        rfl
      next => contradiction
    have TARGET_CONTENTS : m2'.mem_contents = m2.mem_contents := by
      unfold drop_perm at DROP2
      split at DROP2
      next =>
        injection DROP2 with MEMORY
        subst m2'
        rfl
      next => contradiction
    rw [SOURCE_CONTENTS, TARGET_CONTENTS]
    exact MINJ.mi_memval source ofs target delta' SOURCE_MAP
      (perm_drop_4 m1 b1 lo hi p m1' DROP1 source ofs Cur Readable
        SOURCE_PERM)

@[rocq_alias Mem.addr_in_block_inject]
theorem addr_in_block_inject (f : meminj) (m m' : mem)
    (MINJ : inject f m m') (b b' : block) (delta : _root_.Int)
    (MAP : f b = some (b', delta)) (addr : _root_.Int)
    (INBLKSRC : addr_in_block m.mem_concrete m.mem_access addr b) :
    addr_in_block m'.mem_concrete m'.mem_access addr b' := by
  cases INBLKSRC with
  | addr_in_block_intro caddr CONCRETE ACCESS RANGE =>
      have TARGET_CONCRETE :
          PTree.get b' m'.mem_concrete = some (caddr - delta) :=
        MINJ.mi_src_concrete_public b b' delta caddr MAP CONCRETE
      rcases ACCESS with ⟨p, ACCESS⟩
      have SOURCE_PERM : perm m b (addr - caddr) Max p := by
        unfold perm perm_order'
        rw [ACCESS]
        exact perm_refl p
      have TARGET_PERM : perm m' b'
          ((addr - caddr) + delta) Max p :=
        MINJ.mi_inj.mi_perm b b' delta (addr - caddr) Max p
          MAP SOURCE_PERM
      have TARGET_ACCESS : ∃ p', PMap.get b' m'.mem_access
          (addr - (caddr - delta)) Max = some p' := by
        have OFFSET : addr - (caddr - delta) = addr - caddr + delta := by
          omega
        rw [OFFSET]
        unfold perm perm_order' at TARGET_PERM
        cases ACCESS' : PMap.get b' m'.mem_access
            (addr - caddr + delta) Max with
        | none => simp [ACCESS'] at TARGET_PERM
        | some p' => exact ⟨p', rfl⟩
      have SOURCE_NONEMPTY : perm m b (addr - caddr) Max Nonempty :=
        perm_implies m b (addr - caddr) Max p Nonempty SOURCE_PERM
          (perm_any_N p)
      have SOURCE_WORD :
          Ptrofs.unsigned (Ptrofs.repr (addr - caddr)) = addr - caddr := by
        apply Ptrofs.unsigned_repr
        constructor
        · exact RANGE.1
        · unfold Ptrofs.max_unsigned wordMaxUnsigned
          unfold Ptrofs.modulus at RANGE
          omega
      have REPRESENTABLE := MINJ.mi_representable b b' delta
        (Ptrofs.repr (addr - caddr)) MAP (Or.inl (by
          rw [SOURCE_WORD]
          exact SOURCE_NONEMPTY))
      apply addr_in_block.addr_in_block_intro (caddr - delta)
        TARGET_CONCRETE TARGET_ACCESS
      have OFFSET : addr - (caddr - delta) = addr - caddr + delta := by
        omega
      rw [OFFSET]
      rw [SOURCE_WORD] at REPRESENTABLE
      unfold Ptrofs.max_unsigned wordMaxUnsigned at REPRESENTABLE
      unfold Ptrofs.modulus at RANGE
      unfold Ptrofs.modulus
      omega

private theorem capture_inject_backward_aux
    (m1 m2 m1' m2' : mem) (f : meminj) (b1 b2 : block)
    (addr delta : _root_.Int) (INJECT : inject f m1 m1')
    (CAPTURE1 : capture m1' b2 (addr - delta) m2')
    (CAPTURE2 : capture m1 b1 addr m2)
    (MAP : f b1 = some (b2, delta)) :
    inject f m2 m2' := by
  have TARGET_CAPTURE : capture m1' b2 (addr - delta) m2' := CAPTURE1
  have SOURCE_CAPTURE : capture m1 b1 addr m2 := CAPTURE2
  cases CAPTURE1 with
  | capture_intro TARGET_VALID TARGET_CONTENTS TARGET_ACCESS TARGET_NEXT
      TARGET_CAPTURED TARGET_PREVADDR =>
    cases CAPTURE2 with
    | capture_intro SOURCE_VALID SOURCE_CONTENTS SOURCE_ACCESS SOURCE_NEXT
        SOURCE_CAPTURED SOURCE_PREVADDR =>
      refine {
        mi_inj := ?_
        mi_freeblocks := ?_
        mi_mappedblocks := ?_
        mi_no_overlap := ?_
        mi_representable := ?_
        mi_perm_inv := ?_
        mi_src_concrete_public := ?_
        mi_src_concrete_private := ?_
      }
      · constructor
        · intro source target d ofs k p SOURCE_MAP SOURCE_PERM
          unfold perm at SOURCE_PERM ⊢
          rw [← SOURCE_ACCESS] at SOURCE_PERM
          rw [← TARGET_ACCESS]
          exact INJECT.mi_inj.mi_perm source target d ofs k p
            SOURCE_MAP SOURCE_PERM
        · intro source target d chunk ofs p SOURCE_MAP SOURCE_RANGE
          apply INJECT.mi_inj.mi_align source target d chunk ofs p SOURCE_MAP
          intro q LOWER UPPER
          unfold perm at SOURCE_RANGE ⊢
          rw [SOURCE_ACCESS]
          exact SOURCE_RANGE q LOWER UPPER
        · intro source ofs target d SOURCE_MAP SOURCE_PERM
          unfold perm at SOURCE_PERM
          rw [← SOURCE_ACCESS] at SOURCE_PERM
          rw [← SOURCE_CONTENTS, ← TARGET_CONTENTS]
          exact INJECT.mi_inj.mi_memval source ofs target d SOURCE_MAP
            SOURCE_PERM
      · intro b INVALID
        apply INJECT.mi_freeblocks b
        unfold valid_block at INVALID ⊢
        rw [SOURCE_NEXT]
        exact INVALID
      · intro b b' d SOURCE_MAP
        unfold valid_block
        rw [← TARGET_NEXT]
        exact INJECT.mi_mappedblocks b b' d SOURCE_MAP
      · intro source source' ds target target' dt ofsSource ofsTarget
          DIFFERENT SOURCE_MAP TARGET_MAP SOURCE_PERM TARGET_PERM
        apply INJECT.mi_no_overlap source source' ds target target' dt
          ofsSource ofsTarget DIFFERENT SOURCE_MAP TARGET_MAP
        · unfold perm at SOURCE_PERM ⊢
          rw [SOURCE_ACCESS]
          exact SOURCE_PERM
        · unfold perm at TARGET_PERM ⊢
          rw [SOURCE_ACCESS]
          exact TARGET_PERM
      · intro source target d ofs SOURCE_MAP SOURCE_PERM
        apply INJECT.mi_representable source target d ofs SOURCE_MAP
        rcases SOURCE_PERM with SOURCE_PERM | SOURCE_PERM
        · apply Or.inl
          unfold perm at SOURCE_PERM ⊢
          rw [SOURCE_ACCESS]
          exact SOURCE_PERM
        · apply Or.inr
          unfold perm at SOURCE_PERM ⊢
          rw [SOURCE_ACCESS]
          exact SOURCE_PERM
      · intro source ofs target d k p SOURCE_MAP TARGET_PERM
        have TARGET_OLD : perm m1' target (ofs + d) k p := by
          unfold perm at TARGET_PERM ⊢
          rw [TARGET_ACCESS]
          exact TARGET_PERM
        rcases INJECT.mi_perm_inv source ofs target d k p SOURCE_MAP
            TARGET_OLD with SOURCE_OLD | SOURCE_INVALID
        · apply Or.inl
          unfold perm at SOURCE_OLD ⊢
          rw [← SOURCE_ACCESS]
          exact SOURCE_OLD
        · apply Or.inr
          intro SOURCE_NEW
          apply SOURCE_INVALID
          unfold perm at SOURCE_NEW ⊢
          rw [SOURCE_ACCESS]
          exact SOURCE_NEW
      · intro source target d concreteAddr SOURCE_MAP SOURCE_CONCRETE
        by_cases SOURCE_BLOCK : source = b1
        · subst source
          have PAIR : (b2, delta) = (target, d) :=
            Option.some.inj (MAP.symm.trans SOURCE_MAP)
          have TARGET_BLOCK : b2 = target := congrArg Prod.fst PAIR
          have TARGET_DELTA : delta = d := congrArg Prod.snd PAIR
          subst target
          subst d
          have SOURCE_HERE :
              PTree.get b1 m2.mem_concrete = some addr := by
            exact capture_concrete m1 b1 addr m2 SOURCE_CAPTURE
          have ADDRESS : concreteAddr = addr := Option.some.inj
            (SOURCE_CONCRETE.symm.trans SOURCE_HERE)
          subst concreteAddr
          exact capture_concrete m1' b2 (addr - delta) m2' TARGET_CAPTURE
        · have SOURCE_OLD :
              PTree.get source m1.mem_concrete = some concreteAddr :=
            (concrete_other SOURCE_CAPTURE source SOURCE_BLOCK).trans
              SOURCE_CONCRETE
          have TARGET_OLD : PTree.get target m1'.mem_concrete =
              some (concreteAddr - d) :=
            INJECT.mi_src_concrete_public source target d concreteAddr
              SOURCE_MAP SOURCE_OLD
          by_cases TARGET_BLOCK : target = b2
          · subst target
            rcases TARGET_PREVADDR (concreteAddr - d) TARGET_OLD with
              ⟨ADDRESS, MEMORY⟩
            rw [← MEMORY, TARGET_OLD]
          · exact (concrete_other TARGET_CAPTURE target TARGET_BLOCK).symm.trans
              TARGET_OLD
      · intro b NONE
        by_cases BLOCK : b = b1
        · subst b
          rw [MAP] at NONE
          contradiction
        · have OLD := INJECT.mi_src_concrete_private b NONE
          exact (concrete_other SOURCE_CAPTURE b BLOCK).symm.trans OLD

@[rocq_alias Mem.capture_inject_backward]
theorem capture_inject_backward (m1 m2' m1' : mem) (f : meminj)
    (b1 b2 : block) (addr delta : _root_.Int)
    (INJECT : inject f m1 m1')
    (CAPTURE : capture m1' b2 (addr - delta) m2')
    (MAP : f b1 = some (b2, delta)) :
    ∃ m2, capture m1 b1 addr m2 ∧ inject f m2 m2' := by
  have TARGET_CAPTURE : capture m1' b2 (addr - delta) m2' := CAPTURE
  cases CAPTURE with
  | capture_intro TARGET_VALID TARGET_CONTENTS TARGET_ACCESS TARGET_NEXT
      TARGET_CAPTURED TARGET_PREVADDR =>
      have SOURCE_VALID : valid_block m1 b1 :=
        valid_block_inject_1 f m1 m1' b1 b2 delta MAP INJECT
      cases SOURCE_CONCRETE : PTree.get b1 m1.mem_concrete with
      | some previousAddr =>
          have TARGET_OLD : PTree.get b2 m1'.mem_concrete =
              some (previousAddr - delta) :=
            INJECT.mi_src_concrete_public b1 b2 delta previousAddr
              MAP SOURCE_CONCRETE
          have PREVIOUS := TARGET_PREVADDR (previousAddr - delta) TARGET_OLD
          have ADDRESS : previousAddr = addr := by omega
          subst previousAddr
          have SOURCE_CAPTURE : capture m1 b1 addr m1 := by
            apply capture.capture_intro SOURCE_VALID rfl rfl rfl
            · intro NONE
              rw [SOURCE_CONCRETE] at NONE
              contradiction
            · intro previousAddr PREVIOUS
              have EQ : previousAddr = addr := Option.some.inj
                (PREVIOUS.symm.trans SOURCE_CONCRETE)
              exact ⟨EQ, rfl⟩
          refine ⟨m1, SOURCE_CAPTURE, ?_⟩
          exact capture_inject_backward_aux m1 m1 m1' m2' f b1 b2
            addr delta INJECT TARGET_CAPTURE SOURCE_CAPTURE MAP
      | none =>
          let sourceConcrete := PTree.set b1 addr m1.mem_concrete
          have NEXT_LOGICAL : ∀ b,
              ¬Plt b m1.nextblock → PTree.get b sourceConcrete = none := by
            intro b NOT_VALID
            by_cases BLOCK : b = b1
            · subst b
              exact (NOT_VALID SOURCE_VALID).elim
            · unfold sourceConcrete
              rw [PTree.gso b b1 addr m1.mem_concrete BLOCK]
              exact m1.nextblocks_logical b NOT_VALID
          have mapped_addr_in_target : ∀ bo tb d caddr z,
              f bo = some (tb, d) →
              PTree.get bo sourceConcrete = some caddr →
              (∃ p, PMap.get bo m1.mem_access (z - caddr) Max = some p) →
              0 ≤ z - caddr ∧ z - caddr < Ptrofs.modulus →
              addr_in_block m2'.mem_concrete m2'.mem_access z tb := by
            intro bo tb d caddr z SOURCE_MAP SOURCE_BASE SOURCE_PERM SOURCE_RANGE
            have TARGET_BASE : PTree.get tb m2'.mem_concrete =
                some (caddr - d) := by
              by_cases SOURCE_BLOCK : bo = b1
              · subst bo
                have BASE : caddr = addr := Option.some.inj
                  (SOURCE_BASE.symm.trans (PTree.gss b1 addr m1.mem_concrete))
                have PAIR : (b2, delta) = (tb, d) :=
                  Option.some.inj (MAP.symm.trans SOURCE_MAP)
                have TARGET_BLOCK : b2 = tb := congrArg Prod.fst PAIR
                have TARGET_DELTA : delta = d := congrArg Prod.snd PAIR
                subst caddr
                subst tb
                subst d
                exact capture_concrete m1' b2 (addr - delta) m2'
                  TARGET_CAPTURE
              · have SOURCE_OLD : PTree.get bo m1.mem_concrete =
                    some caddr := by
                  unfold sourceConcrete at SOURCE_BASE
                  simpa only [PTree.gso bo b1 addr m1.mem_concrete SOURCE_BLOCK]
                    using SOURCE_BASE
                have TARGET_OLD : PTree.get tb m1'.mem_concrete =
                    some (caddr - d) :=
                  INJECT.mi_src_concrete_public bo tb d caddr SOURCE_MAP
                    SOURCE_OLD
                by_cases TARGET_BLOCK : tb = b2
                · subst tb
                  rcases TARGET_PREVADDR (caddr - d) TARGET_OLD with
                    ⟨ADDRESS, MEMORY⟩
                  rw [← MEMORY, TARGET_OLD]
                · exact (concrete_other TARGET_CAPTURE tb TARGET_BLOCK).symm.trans
                    TARGET_OLD
            rcases SOURCE_PERM with ⟨p, SOURCE_ACCESS_AT⟩
            have SOURCE_PERMISSION : perm m1 bo (z - caddr) Max p := by
              unfold perm perm_order'
              rw [SOURCE_ACCESS_AT]
              exact perm_refl p
            have TARGET_PERMISSION_OLD : perm m1' tb
                ((z - caddr) + d) Max p :=
              INJECT.mi_inj.mi_perm bo tb d (z - caddr) Max p
                SOURCE_MAP SOURCE_PERMISSION
            have TARGET_PERMISSION : perm m2' tb
                (z - (caddr - d)) Max p := by
              have OFFSET : z - (caddr - d) = z - caddr + d := by omega
              rw [OFFSET]
              unfold perm at TARGET_PERMISSION_OLD ⊢
              rw [← TARGET_ACCESS]
              exact TARGET_PERMISSION_OLD
            have TARGET_ACCESS_AT : ∃ p', PMap.get tb m2'.mem_access
                (z - (caddr - d)) Max = some p' := by
              unfold perm perm_order' at TARGET_PERMISSION
              cases ACCESS' : PMap.get tb m2'.mem_access
                  (z - (caddr - d)) Max with
              | none => simp [ACCESS'] at TARGET_PERMISSION
              | some p' => exact ⟨p', rfl⟩
            have SOURCE_NONEMPTY : perm m1 bo (z - caddr) Max Nonempty :=
              perm_implies m1 bo (z - caddr) Max p Nonempty
                SOURCE_PERMISSION (perm_any_N p)
            have SOURCE_WORD : Ptrofs.unsigned
                (Ptrofs.repr (z - caddr)) = z - caddr := by
              apply Ptrofs.unsigned_repr
              constructor
              · exact SOURCE_RANGE.1
              · unfold Ptrofs.max_unsigned wordMaxUnsigned
                unfold Ptrofs.modulus at SOURCE_RANGE
                omega
            have REPRESENTABLE := INJECT.mi_representable bo tb d
              (Ptrofs.repr (z - caddr)) SOURCE_MAP (Or.inl (by
                rw [SOURCE_WORD]
                exact SOURCE_NONEMPTY))
            apply addr_in_block.addr_in_block_intro (caddr - d)
              TARGET_BASE TARGET_ACCESS_AT
            have OFFSET : z - (caddr - d) = z - caddr + d := by omega
            rw [OFFSET]
            rw [SOURCE_WORD] at REPRESENTABLE
            unfold Ptrofs.max_unsigned wordMaxUnsigned at REPRESENTABLE
            unfold Ptrofs.modulus at SOURCE_RANGE
            unfold Ptrofs.modulus
            omega
          have VALID_IN_RANGE : ∀ bo z,
              addr_in_block sourceConcrete m1.mem_access z bo →
              z < Ptrofs.modulus - 1 := by
            intro bo z IN_BLOCK
            by_cases BLOCK : bo = b1
            · subst bo
              apply m2'.valid_address_bounded b2 z
              cases IN_BLOCK with
              | addr_in_block_intro caddr SOURCE_BASE SOURCE_PERM SOURCE_RANGE =>
                  exact mapped_addr_in_target b1 b2 delta caddr z MAP
                    SOURCE_BASE SOURCE_PERM SOURCE_RANGE
            · apply m1.valid_address_bounded bo z
              cases IN_BLOCK with
              | addr_in_block_intro caddr SOURCE_BASE SOURCE_PERM SOURCE_RANGE =>
                  apply addr_in_block.addr_in_block_intro caddr
                    (by
                      unfold sourceConcrete at SOURCE_BASE
                      simpa only [PTree.gso bo b1 addr m1.mem_concrete BLOCK]
                        using SOURCE_BASE)
                    SOURCE_PERM SOURCE_RANGE
          have NEW_BLOCK_DISJOINT : ∀ other z,
              other ≠ b1 →
              addr_in_block sourceConcrete m1.mem_access z b1 →
              addr_in_block sourceConcrete m1.mem_access z other → False := by
            intro other z OTHER IN_NEW IN_OTHER
            cases IN_NEW with
            | addr_in_block_intro newBase NEW_CONCRETE NEW_ACCESS NEW_RANGE =>
              cases IN_OTHER with
              | addr_in_block_intro otherBase OTHER_CONCRETE OTHER_ACCESS
                  OTHER_RANGE =>
                have NEW_BASE : newBase = addr := Option.some.inj
                  (NEW_CONCRETE.symm.trans
                    (PTree.gss b1 addr m1.mem_concrete))
                subst newBase
                have OTHER_OLD : PTree.get other m1.mem_concrete =
                    some otherBase := by
                  unfold sourceConcrete at OTHER_CONCRETE
                  simpa only [PTree.gso other b1 addr m1.mem_concrete OTHER]
                    using OTHER_CONCRETE
                cases OTHER_MAP : f other with
                | none =>
                    have PRIVATE :=
                      INJECT.mi_src_concrete_private other OTHER_MAP
                    rw [OTHER_OLD] at PRIVATE
                    contradiction
                | some targetData =>
                    rcases targetData with ⟨otherTarget, otherDelta⟩
                    have TARGET_NEW := mapped_addr_in_target b1 b2 delta
                      addr z MAP NEW_CONCRETE NEW_ACCESS NEW_RANGE
                    have TARGET_OTHER := mapped_addr_in_target other
                      otherTarget otherDelta otherBase z OTHER_MAP
                      OTHER_CONCRETE OTHER_ACCESS OTHER_RANGE
                    have TARGET_EQ : b2 = otherTarget :=
                      m2'.no_concrete_overlap z b2 otherTarget
                        TARGET_NEW TARGET_OTHER
                    have NEW_NONEMPTY : perm m1 b1 (z - addr) Max Nonempty := by
                      rcases NEW_ACCESS with ⟨p, ACCESS⟩
                      apply perm_implies m1 b1 (z - addr) Max p Nonempty
                      · unfold perm perm_order'
                        rw [ACCESS]
                        exact perm_refl p
                      · exact perm_any_N p
                    have OTHER_NONEMPTY : perm m1 other
                        (z - otherBase) Max Nonempty := by
                      rcases OTHER_ACCESS with ⟨p, ACCESS⟩
                      apply perm_implies m1 other (z - otherBase) Max p
                        Nonempty
                      · unfold perm perm_order'
                        rw [ACCESS]
                        exact perm_refl p
                      · exact perm_any_N p
                    have DISJOINT := INJECT.mi_no_overlap b1 b2 delta
                      other otherTarget otherDelta (z - addr)
                      (z - otherBase) (Ne.symm OTHER) MAP OTHER_MAP
                      NEW_NONEMPTY OTHER_NONEMPTY
                    rcases DISJOINT with TARGET_DIFFERENT | OFFSET_DIFFERENT
                    · exact TARGET_DIFFERENT TARGET_EQ
                    · subst otherTarget
                      have TARGET_OLD : PTree.get b2 m1'.mem_concrete =
                          some (otherBase - otherDelta) :=
                        INJECT.mi_src_concrete_public other b2 otherDelta
                          otherBase OTHER_MAP OTHER_OLD
                      have BASE_EQ :=
                        (TARGET_PREVADDR (otherBase - otherDelta) TARGET_OLD).1
                      apply OFFSET_DIFFERENT
                      omega
          have NO_CONCRETE_OVERLAP : ∀ z,
              uniqueness (addr_in_block sourceConcrete m1.mem_access z) := by
            intro z x y IN_X IN_Y
            by_cases X_BLOCK : x = b1
            · subst x
              by_cases Y_BLOCK : y = b1
              · exact Y_BLOCK.symm
              · exact False.elim
                  (NEW_BLOCK_DISJOINT y z Y_BLOCK IN_X IN_Y)
            · by_cases Y_BLOCK : y = b1
              · subst y
                exact False.elim
                  (NEW_BLOCK_DISJOINT x z X_BLOCK IN_Y IN_X)
              · cases IN_X with
                | addr_in_block_intro xbase X_CONCRETE X_ACCESS X_RANGE =>
                  cases IN_Y with
                  | addr_in_block_intro ybase Y_CONCRETE Y_ACCESS Y_RANGE =>
                    apply m1.no_concrete_overlap z x y
                    · apply addr_in_block.addr_in_block_intro xbase
                        (by
                          unfold sourceConcrete at X_CONCRETE
                          simpa only [PTree.gso x b1 addr m1.mem_concrete
                            X_BLOCK] using X_CONCRETE)
                        X_ACCESS X_RANGE
                    · apply addr_in_block.addr_in_block_intro ybase
                        (by
                          unfold sourceConcrete at Y_CONCRETE
                          simpa only [PTree.gso y b1 addr m1.mem_concrete
                            Y_BLOCK] using Y_CONCRETE)
                        Y_ACCESS Y_RANGE
          have CONCRETE_ALIGN : ∀ bo zeroAddr,
              PTree.get bo sourceConcrete = some zeroAddr →
              ∀ ofs chunk,
                (∀ o, ofs ≤ o → o < ofs + size_chunk chunk →
                  perm_order' (PMap.get bo m1.mem_access o Max) Nonempty) →
                align_chunk chunk ∣ zeroAddr := by
            intro bo zeroAddr CONCRETE ofs chunk PERMISSIONS
            by_cases BLOCK : bo = b1
            · subst bo
              have BASE : zeroAddr = addr := Option.some.inj
                (CONCRETE.symm.trans (PTree.gss b1 addr m1.mem_concrete))
              subst zeroAddr
              have TARGET_CONCRETE : PTree.get b2 m2'.mem_concrete =
                  some (addr - delta) :=
                capture_concrete m1' b2 (addr - delta) m2' TARGET_CAPTURE
              have TARGET_PERMISSIONS : ∀ o,
                  ofs + delta ≤ o →
                  o < ofs + delta + size_chunk chunk →
                  perm_order' (PMap.get b2 m2'.mem_access o Max)
                    Nonempty := by
                intro o LOWER UPPER
                have SOURCE_PERMISSION : perm m1 b1 (o - delta) Max
                    Nonempty := by
                  exact PERMISSIONS (o - delta) (by omega) (by omega)
                have TARGET_PERMISSION : perm m1' b2
                    ((o - delta) + delta) Max Nonempty :=
                  INJECT.mi_inj.mi_perm b1 b2 delta (o - delta) Max
                    Nonempty MAP SOURCE_PERMISSION
                have OFFSET : o - delta + delta = o := by omega
                rw [OFFSET] at TARGET_PERMISSION
                unfold perm at TARGET_PERMISSION
                rw [← TARGET_ACCESS]
                exact TARGET_PERMISSION
              have TARGET_ALIGN : align_chunk chunk ∣ addr - delta :=
                m2'.concrete_align b2 (addr - delta) TARGET_CONCRETE
                  (ofs + delta) chunk TARGET_PERMISSIONS
              have DELTA_ALIGN : align_chunk chunk ∣ delta :=
                INJECT.mi_inj.mi_align b1 b2 delta chunk ofs Nonempty MAP
                  (by
                    intro o LOWER UPPER
                    exact PERMISSIONS o LOWER UPPER)
              simpa only [sub_add_cancel] using
                (_root_.Int.dvd_add TARGET_ALIGN DELTA_ALIGN)
            · have OLD_CONCRETE : PTree.get bo m1.mem_concrete =
                  some zeroAddr := by
                unfold sourceConcrete at CONCRETE
                simpa only [PTree.gso bo b1 addr m1.mem_concrete BLOCK]
                  using CONCRETE
              exact m1.concrete_align bo zeroAddr OLD_CONCRETE ofs chunk
                PERMISSIONS
          have WEAK_VALID_RANGE : ∀ bo zeroAddr ofs,
              PTree.get bo sourceConcrete = some zeroAddr →
              0 ≤ ofs → ofs < Ptrofs.modulus →
              _weak_valid_pointer m1.mem_access bo ofs Max →
              in_range (zeroAddr + ofs) (1, Ptrofs.modulus) := by
            intro bo zeroAddr ofs CONCRETE LOWER UPPER WEAK
            by_cases BLOCK : bo = b1
            · subst bo
              have BASE : zeroAddr = addr := Option.some.inj
                (CONCRETE.symm.trans (PTree.gss b1 addr m1.mem_concrete))
              subst zeroAddr
              have TARGET_CONCRETE : PTree.get b2 m2'.mem_concrete =
                  some (addr - delta) :=
                capture_concrete m1' b2 (addr - delta) m2' TARGET_CAPTURE
              have SOURCE_WORD :
                  Ptrofs.unsigned (Ptrofs.repr ofs) = ofs := by
                apply Ptrofs.unsigned_repr
                constructor
                · exact LOWER
                · unfold Ptrofs.max_unsigned wordMaxUnsigned
                  unfold Ptrofs.modulus at UPPER
                  omega
              have SOURCE_CASE :
                  perm m1 b1 (Ptrofs.unsigned (Ptrofs.repr ofs)) Max
                      Nonempty ∨
                    perm m1 b1
                      (Ptrofs.unsigned (Ptrofs.repr ofs) - 1) Max
                      Nonempty := by
                rw [SOURCE_WORD]
                exact WEAK
              have REPRESENTABLE := INJECT.mi_representable b1 b2 delta
                (Ptrofs.repr ofs) MAP SOURCE_CASE
              rw [SOURCE_WORD] at REPRESENTABLE
              have TARGET_WEAK : _weak_valid_pointer m2'.mem_access b2
                  (ofs + delta) Max := by
                change perm m2' b2 (ofs + delta) Max Nonempty ∨
                  perm m2' b2 (ofs + delta - 1) Max Nonempty
                change perm m1 b1 ofs Max Nonempty ∨
                  perm m1 b1 (ofs - 1) Max Nonempty at WEAK
                rcases WEAK with HERE | PREVIOUS
                · apply Or.inl
                  have TARGET_OLD := INJECT.mi_inj.mi_perm b1 b2 delta ofs
                    Max Nonempty MAP HERE
                  unfold perm at TARGET_OLD ⊢
                  rw [← TARGET_ACCESS]
                  exact TARGET_OLD
                · apply Or.inr
                  have TARGET_OLD := INJECT.mi_inj.mi_perm b1 b2 delta
                    (ofs - 1) Max Nonempty MAP PREVIOUS
                  have OFFSET : ofs - 1 + delta = ofs + delta - 1 := by
                    omega
                  rw [OFFSET] at TARGET_OLD
                  unfold perm at TARGET_OLD ⊢
                  rw [← TARGET_ACCESS]
                  exact TARGET_OLD
              have TARGET_UPPER : ofs + delta < Ptrofs.modulus := by
                unfold Ptrofs.max_unsigned wordMaxUnsigned at REPRESENTABLE
                unfold Ptrofs.modulus at UPPER ⊢
                omega
              have TARGET_RANGE := m2'.weak_valid_address_range b2
                (addr - delta) (ofs + delta) TARGET_CONCRETE
                REPRESENTABLE.2.1 TARGET_UPPER TARGET_WEAK
              have ADDRESS : (addr - delta) + (ofs + delta) = addr + ofs := by
                omega
              rw [ADDRESS] at TARGET_RANGE
              exact TARGET_RANGE
            · have OLD_CONCRETE : PTree.get bo m1.mem_concrete =
                  some zeroAddr := by
                unfold sourceConcrete at CONCRETE
                simpa only [PTree.gso bo b1 addr m1.mem_concrete BLOCK]
                  using CONCRETE
              exact m1.weak_valid_address_range bo zeroAddr ofs OLD_CONCRETE
                LOWER UPPER WEAK
          let m2 : mem := {
            mem_contents := m1.mem_contents
            mem_access := m1.mem_access
            mem_concrete := sourceConcrete
            nextblock := m1.nextblock
            access_max := m1.access_max
            nextblock_noaccess := m1.nextblock_noaccess
            contents_default := m1.contents_default
            nextblocks_logical := NEXT_LOGICAL
            valid_address_bounded := VALID_IN_RANGE
            no_concrete_overlap := NO_CONCRETE_OVERLAP
            concrete_align := CONCRETE_ALIGN
            weak_valid_address_range := WEAK_VALID_RANGE
          }
          have SOURCE_CAPTURE : capture m1 b1 addr m2 := by
            apply capture.capture_intro (m2 := m2) SOURCE_VALID
            · rfl
            · rfl
            · rfl
            · intro _
              rfl
            · intro previousAddr PREVIOUS
              rw [SOURCE_CONCRETE] at PREVIOUS
              contradiction
          refine ⟨m2, SOURCE_CAPTURE, ?_⟩
          exact capture_inject_backward_aux m1 m2 m1' m2' f b1 b2
            addr delta INJECT TARGET_CAPTURE SOURCE_CAPTURE MAP

@[rocq_alias Mem.capture_injects_backward_progress]
theorem capture_injects_backward_progress
    (m1 : mem) (b1 : block) (addr : _root_.Int) (m1' : mem)
    (f : meminj) (m2 : mem) (b2 : block) (delta : _root_.Int)
    (INJECT : inject f m1 m1') (CAPTURE : capture m1 b1 addr m2)
    (MAP : f b1 = some (b2, delta)) :
    (∃ m2' addr', capture m1' b2 addr' m2') ∨ capture_oom m1' b2 := by
  have TARGET_VALID : valid_block m1' b2 :=
    INJECT.mi_mappedblocks b1 b2 delta MAP
  classical
  by_cases EXISTS : ∃ m2' addr', capture m1' b2 addr' m2'
  · exact Or.inl EXISTS
  · apply Or.inr
    constructor
    · exact TARGET_VALID
    · intro addr' m2' TARGET_CAPTURE
      exact EXISTS ⟨m2', addr', TARGET_CAPTURE⟩

/-! ### Injecting a memory into itself

This dependency slice occurs later in the baseline `Memory.v` and is used by
the initial-state part of the Cminor-generation correctness proof.
-/

@[rocq_alias Mem.flat_inj]
def flat_inj (thr : block) : meminj :=
  fun b => if Pos.ltb b thr then some (b, 0) else none

@[rocq_alias Mem.inject_neutral]
def inject_neutral (thr : block) (m : mem) : Prop :=
  mem_inj (flat_inj thr) m m

@[rocq_alias Mem.flat_inj_no_overlap]
theorem flat_inj_no_overlap (thr : block) (m : mem) :
    meminj_no_overlap (flat_inj thr) m := by
  intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 DIFFERENT
    MAP1 MAP2 PERM1 PERM2
  unfold flat_inj at MAP1 MAP2
  cases TEST1 : Pos.ltb b1 thr with
  | false =>
      simp only [TEST1, Bool.false_eq_true, ↓reduceIte] at MAP1
      cases MAP1
  | true =>
      simp only [TEST1, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at MAP1
      cases TEST2 : Pos.ltb b2 thr with
      | false =>
          simp only [TEST2, Bool.false_eq_true, ↓reduceIte] at MAP2
          cases MAP2
      | true =>
          simp only [TEST2, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at MAP2
          rcases MAP1 with ⟨BLOCK1, DELTA1⟩
          rcases MAP2 with ⟨BLOCK2, DELTA2⟩
          subst b1'
          subst b2'
          subst delta1
          subst delta2
          exact Or.inl DIFFERENT

@[rocq_alias Mem.neutral_inject]
theorem neutral_inject (m : mem)
    (NEUTRAL : inject_neutral m.nextblock m) :
    inject (flat_inj m.nextblock) m m := by
  refine {
    mi_inj := NEUTRAL
    mi_freeblocks := ?_
    mi_mappedblocks := ?_
    mi_no_overlap := flat_inj_no_overlap m.nextblock m
    mi_representable := ?_
    mi_perm_inv := ?_
    mi_src_concrete_public := ?_
    mi_src_concrete_private := ?_
  }
  · intro b INVALID
    unfold flat_inj
    split
    next VALID =>
      exfalso
      apply INVALID
      apply (valid_block_iff_is_valid m b).mpr
      simpa only [is_valid] using VALID
    next => rfl
  · intro b b' delta MAP
    unfold flat_inj at MAP
    split at MAP
    next VALID =>
      have PAIR : (b, (0 : _root_.Int)) = (b', delta) :=
        Option.some.inj MAP
      have BLOCK : b = b' := congrArg Prod.fst PAIR
      subst b'
      apply (valid_block_iff_is_valid m b).mpr
      simpa only [is_valid] using VALID
    next => contradiction
  · intro b b' delta ofs MAP PERM
    unfold flat_inj at MAP
    split at MAP
    next =>
      have PAIR : (b, (0 : _root_.Int)) = (b', delta) :=
        Option.some.inj MAP
      have DELTA : (0 : _root_.Int) = delta := congrArg Prod.snd PAIR
      subst delta
      have RANGE := Ptrofs.unsigned_range_2 ofs
      omega
    next => contradiction
  · intro b1 ofs b2 delta k p MAP PERM
    unfold flat_inj at MAP
    split at MAP
    next =>
      have PAIR : (b1, (0 : _root_.Int)) = (b2, delta) :=
        Option.some.inj MAP
      have BLOCK : b1 = b2 := congrArg Prod.fst PAIR
      have DELTA : (0 : _root_.Int) = delta := congrArg Prod.snd PAIR
      subst b2
      subst delta
      rw [_root_.Int.add_zero] at PERM
      exact Or.inl PERM
    next => contradiction
  · intro b1 b2 delta addr MAP CONCRETE
    unfold flat_inj at MAP
    split at MAP
    next =>
      have PAIR : (b1, (0 : _root_.Int)) = (b2, delta) :=
        Option.some.inj MAP
      have BLOCK : b1 = b2 := congrArg Prod.fst PAIR
      have DELTA : (0 : _root_.Int) = delta := congrArg Prod.snd PAIR
      subst b2
      subst delta
      simpa using CONCRETE
    next => contradiction
  · intro b NONE
    unfold flat_inj at NONE
    split at NONE
    next => contradiction
    next INVALID =>
      apply m.nextblocks_logical b
      intro VALID
      have TEST : Pos.ltb b m.nextblock = true := by
        exact (valid_block_iff_is_valid m b).mp VALID
      rw [TEST] at INVALID
      contradiction

@[rocq_alias Mem.empty_inject_neutral]
theorem empty_inject_neutral (thr : block) : inject_neutral thr empty := by
  apply mem_inj.mk
  · intro b1 b2 delta ofs k p MAP PERM
    unfold flat_inj at MAP
    split at MAP
    next =>
      have PAIR : (b1, (0 : _root_.Int)) = (b2, delta) :=
        Option.some.inj MAP
      have BLOCK : b1 = b2 := congrArg Prod.fst PAIR
      have DELTA : (0 : _root_.Int) = delta := congrArg Prod.snd PAIR
      subst b2
      subst delta
      simpa using PERM
    next => contradiction
  · intro b1 b2 delta chunk ofs p MAP RANGE
    unfold flat_inj at MAP
    split at MAP
    next =>
      have PAIR : (b1, (0 : _root_.Int)) = (b2, delta) :=
        Option.some.inj MAP
      have DELTA : (0 : _root_.Int) = delta := congrArg Prod.snd PAIR
      subst delta
      exact dvd_zero (align_chunk chunk)
    next => contradiction
  · intro b1 ofs b2 delta MAP PERM
    unfold flat_inj at MAP
    split at MAP
    next =>
      have PAIR : (b1, (0 : _root_.Int)) = (b2, delta) :=
        Option.some.inj MAP
      have BLOCK : b1 = b2 := congrArg Prod.fst PAIR
      have DELTA : (0 : _root_.Int) = delta := congrArg Prod.snd PAIR
      subst b2
      subst delta
      simp only [_root_.Int.add_zero, empty, PMap.gi, ZMap.gi]
      exact memval_inject_undef memval.Undef
    next => contradiction

private theorem inject_id_no_overlap (m : mem) :
    meminj_no_overlap inject_id m := by
  intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 NE
    MAP1 MAP2 PERM1 PERM2
  have PAIR1 : (b1, (0 : _root_.Int)) = (b1', delta1) :=
    Option.some.inj MAP1
  have PAIR2 : (b2, (0 : _root_.Int)) = (b2', delta2) :=
    Option.some.inj MAP2
  have BLOCK1 : b1 = b1' := congrArg Prod.fst PAIR1
  have BLOCK2 : b2 = b2' := congrArg Prod.fst PAIR2
  subst b1'
  subst b2'
  exact Or.inl NE

@[rocq_alias Mem.store_within_extends]
theorem store_within_extends (chunk : memory_chunk) (m1 m2 : mem)
    (b : block) (ofs : _root_.Int) (v1 : val) (m1' : mem)
    (v2 : val) (MEXT : «extends» m1 m2)
    (STORE1 : store chunk m1 b ofs v1 = some m1')
    (LESS : Val.lessdef v1 v2) :
    ∃ m2', store chunk m2 b ofs v2 = some m2' ∧
      «extends» m1' m2' := by
  have VALUE : Val.inject inject_id v1 v2 :=
    (Val.val_inject_id v1 v2).2 LESS
  rcases store_mapped_inj inject_id chunk m1 b ofs v1 m1' m2 b 0 v2
      MEXT.mext_inj STORE1 (inject_id_no_overlap m1) rfl VALUE with
    ⟨m2', STORE2SHIFT, MINJ⟩
  have STORE2 : store chunk m2 b ofs v2 = some m2' := by
    simpa only [_root_.Int.add_zero] using STORE2SHIFT
  refine ⟨m2', STORE2, ?_⟩
  constructor
  · rw [nextblock_store chunk m1 b ofs v1 m1' STORE1,
      nextblock_store chunk m2 b ofs v2 m2' STORE2]
    exact MEXT.mext_next
  · exact MINJ
  · intro b' ofs' k p TARGET_PERM
    have TARGET_OLD : perm m2 b' ofs' k p :=
      perm_store_2 chunk m2 b ofs v2 m2' STORE2 b' ofs' k p TARGET_PERM
    rcases MEXT.mext_perm_inv b' ofs' k p TARGET_OLD with
      SOURCE_OLD | SOURCE_INVALID
    · exact Or.inl
        (perm_store_1 chunk m1 b ofs v1 m1' STORE1
          b' ofs' k p SOURCE_OLD)
    · exact Or.inr (fun SOURCE_NEW => SOURCE_INVALID
        (perm_store_2 chunk m1 b ofs v1 m1' STORE1
          b' ofs' Max Nonempty SOURCE_NEW))
  · intro b' addr VALID CONCRETE
    have SOURCE_CONCRETE : PTree.get b' m1.mem_concrete = some addr := by
      rw [← concrete_store chunk m1 m1' b ofs v1 STORE1] at CONCRETE
      exact CONCRETE
    have SOURCE_VALID : valid_block m1 b' := by
      unfold valid_block at VALID ⊢
      rw [nextblock_store chunk m1 b ofs v1 m1' STORE1] at VALID
      exact VALID
    have TARGET_CONCRETE :=
      MEXT.mext_concrete b' addr SOURCE_VALID SOURCE_CONCRETE
    rw [← concrete_store chunk m2 m2' b ofs v2 STORE2]
    exact TARGET_CONCRETE

@[rocq_alias Mem.storev_extends]
theorem storev_extends (chunk : memory_chunk) (m1 m2 : mem)
    (addr1 v1 : val) (m1' : mem) (addr2 v2 : val)
    (MEXT : «extends» m1 m2)
    (STORE1 : storev chunk m1 addr1 v1 = some m1')
    (ADDR : Val.lessdef addr1 addr2) (VALUE : Val.lessdef v1 v2) :
    ∃ m2', storev chunk m2 addr2 v2 = some m2' ∧
      «extends» m1' m2' := by
  cases ADDR with
  | lessdef_refl =>
      cases addr1 with
      | Vundef => simp [storev] at STORE1
      | Vint n =>
          simp only [storev] at STORE1 ⊢
          split at STORE1
          next PTR32 =>
            cases DENO : denormalize (Int.unsigned n) m1 with
            | none => simp [DENO] at STORE1
            | some p =>
                rcases p with ⟨b, ofs⟩
                simp only [DENO, Option.bind_some] at STORE1
                have ACCESS : valid_access m1 chunk b ofs Writable :=
                  store_valid_access_3 chunk m1 b ofs v1 m1' STORE1
                rcases denormalize_valid_access_extends m1
                    (Int.unsigned n) m2 b ofs MEXT DENO chunk Writable
                    ACCESS with ⟨DENO', _⟩
                simp only [PTR32, DENO', Option.bind_some]
                exact store_within_extends chunk m1 m2 b ofs v1 m1' v2
                  MEXT STORE1 VALUE
          next PTR64 => simp at STORE1
      | Vfloat f => simp [storev] at STORE1
      | Vsingle f => simp [storev] at STORE1
      | Vlong n =>
          simp only [storev] at STORE1 ⊢
          split at STORE1
          next PTR64 =>
            cases DENO : denormalize (Int64.unsigned n) m1 with
            | none => simp [DENO] at STORE1
            | some p =>
                rcases p with ⟨b, ofs⟩
                simp only [DENO, Option.bind_some] at STORE1
                have ACCESS : valid_access m1 chunk b ofs Writable :=
                  store_valid_access_3 chunk m1 b ofs v1 m1' STORE1
                rcases denormalize_valid_access_extends m1
                    (Int64.unsigned n) m2 b ofs MEXT DENO chunk Writable
                    ACCESS with ⟨DENO', _⟩
                simp only [PTR64, DENO', Option.bind_some]
                exact store_within_extends chunk m1 m2 b ofs v1 m1' v2
                  MEXT STORE1 VALUE
          next PTR32 => simp at STORE1
      | Vptr b ofs =>
          simp only [storev] at STORE1 ⊢
          exact store_within_extends chunk m1 m2 b
            (Ptrofs.unsigned ofs) v1 m1' v2 MEXT STORE1 VALUE
  | lessdef_undef =>
      simp [storev] at STORE1

@[rocq_alias Mem.storebytes_within_extends]
theorem storebytes_within_extends (m1 m2 : mem) (b : block)
    (ofs : _root_.Int) (bytes1 : List memval) (m1' : mem)
    (bytes2 : List memval) (MEXT : «extends» m1 m2)
    (STORE1 : storebytes m1 b ofs bytes1 = some m1')
    (LESS : List.Forall₂ memval_lessdef bytes1 bytes2) :
    ∃ m2', storebytes m2 b ofs bytes2 = some m2' ∧
      «extends» m1' m2' := by
  rcases storebytes_mapped_inj inject_id m1 b ofs bytes1 m1' m2 b 0
      bytes2 MEXT.mext_inj STORE1 (inject_id_no_overlap m1) rfl LESS with
    ⟨m2', STORE2SHIFT, MINJ⟩
  have STORE2 : storebytes m2 b ofs bytes2 = some m2' := by
    simpa only [_root_.Int.add_zero] using STORE2SHIFT
  refine ⟨m2', STORE2, ?_⟩
  constructor
  · rw [nextblock_storebytes m1 b ofs bytes1 m1' STORE1,
      nextblock_storebytes m2 b ofs bytes2 m2' STORE2]
    exact MEXT.mext_next
  · exact MINJ
  · intro b' ofs' k p TARGET_PERM
    have TARGET_OLD : perm m2 b' ofs' k p :=
      perm_storebytes_2 m2 b ofs bytes2 m2' STORE2
        b' ofs' k p TARGET_PERM
    rcases MEXT.mext_perm_inv b' ofs' k p TARGET_OLD with
      SOURCE_OLD | SOURCE_INVALID
    · exact Or.inl
        (perm_storebytes_1 m1 b ofs bytes1 m1' STORE1
          b' ofs' k p SOURCE_OLD)
    · exact Or.inr (fun SOURCE_NEW => SOURCE_INVALID
        (perm_storebytes_2 m1 b ofs bytes1 m1' STORE1
          b' ofs' Max Nonempty SOURCE_NEW))
  · intro b' addr VALID CONCRETE
    have SOURCE_CONCRETE : PTree.get b' m1.mem_concrete = some addr := by
      rw [← concrete_storebytes m1 b ofs bytes1 m1' STORE1] at CONCRETE
      exact CONCRETE
    have SOURCE_VALID : valid_block m1 b' := by
      unfold valid_block at VALID ⊢
      rw [nextblock_storebytes m1 b ofs bytes1 m1' STORE1] at VALID
      exact VALID
    have TARGET_CONCRETE :=
      MEXT.mext_concrete b' addr SOURCE_VALID SOURCE_CONCRETE
    rw [← concrete_storebytes m2 b ofs bytes2 m2' STORE2]
    exact TARGET_CONCRETE

@[rocq_alias Mem.free_left_extends]
theorem free_left_extends (m1 m2 : mem) (b : block)
    (lo hi : _root_.Int) (m1' : mem) (MEXT : «extends» m1 m2)
    (FREE : free m1 b lo hi = some m1') : «extends» m1' m2 := by
  constructor
  · rw [nextblock_free m1 b lo hi m1' FREE]
    exact MEXT.mext_next
  · exact free_left_inj inject_id m1 m2 b lo hi m1'
      MEXT.mext_inj FREE
  · intro b' ofs k p TARGET_PERM
    rcases MEXT.mext_perm_inv b' ofs k p TARGET_PERM with
      SOURCE_PERM | SOURCE_INVALID
    · by_cases BLOCK : b' = b
      · subst b'
        by_cases RANGE : lo ≤ ofs ∧ ofs < hi
        · exact Or.inr (perm_free_2 m1 b lo hi m1' FREE ofs Max
            Nonempty RANGE)
        · have OUTSIDE : ofs < lo ∨ hi ≤ ofs := by omega
          exact Or.inl (perm_free_1 m1 b lo hi m1' FREE b ofs k p
            (Or.inr OUTSIDE) SOURCE_PERM)
      · exact Or.inl (perm_free_1 m1 b lo hi m1' FREE b' ofs k p
          (Or.inl BLOCK) SOURCE_PERM)
    · exact Or.inr (fun SOURCE_NEW => SOURCE_INVALID
        (perm_free_3 m1 b lo hi m1' FREE b' ofs Max Nonempty SOURCE_NEW))
  · intro b' addr VALID CONCRETE
    have SOURCE_CONCRETE : PTree.get b' m1.mem_concrete = some addr := by
      rw [concrete_free m1 b lo hi m1' FREE]
      exact CONCRETE
    have SOURCE_VALID : valid_block m1 b' :=
      valid_block_free_2 m1 b lo hi m1' FREE b' VALID
    exact MEXT.mext_concrete b' addr SOURCE_VALID SOURCE_CONCRETE

@[rocq_alias Mem.free_right_extends]
theorem free_right_extends (m1 m2 : mem) (b : block)
    (lo hi : _root_.Int) (m2' : mem) (MEXT : «extends» m1 m2)
    (FREE : free m2 b lo hi = some m2')
    (DISJOINT : ∀ ofs k p, perm m1 b ofs k p →
      lo ≤ ofs ∧ ofs < hi → False) : «extends» m1 m2' := by
  constructor
  · rw [nextblock_free m2 b lo hi m2' FREE]
    exact MEXT.mext_next
  · apply free_right_inj inject_id m1 m2 b lo hi m2' MEXT.mext_inj
      FREE
    intro b' delta ofs k p MAP PERM RANGE
    change some (b', (0 : _root_.Int)) = some (b, delta) at MAP
    have PAIR : (b', (0 : _root_.Int)) = (b, delta) := Option.some.inj MAP
    have BLOCK : b' = b := congrArg Prod.fst PAIR
    have DELTA : (0 : _root_.Int) = delta := congrArg Prod.snd PAIR
    subst b'
    subst delta
    exact DISJOINT ofs k p PERM (by simpa using RANGE)
  · intro b' ofs k p TARGET_PERM
    exact MEXT.mext_perm_inv b' ofs k p
      (perm_free_3 m2 b lo hi m2' FREE b' ofs k p TARGET_PERM)
  · intro b' addr VALID CONCRETE
    have TARGET_OLD := MEXT.mext_concrete b' addr VALID CONCRETE
    rw [← concrete_free m2 b lo hi m2' FREE]
    exact TARGET_OLD

@[rocq_alias Mem.free_parallel_extends]
theorem free_parallel_extends (m1 m2 : mem) (b : block)
    (lo hi : _root_.Int) (m1' : mem) (MEXT : «extends» m1 m2)
    (FREE1 : free m1 b lo hi = some m1') :
    ∃ m2', free m2 b lo hi = some m2' ∧ «extends» m1' m2' := by
  have SOURCE_RANGE := free_range_perm m1 b lo hi m1' FREE1
  have TARGET_RANGE : range_perm m2 b lo hi Cur Freeable := by
    intro ofs' LO HI
    have SHIFTED := MEXT.mext_inj.mi_perm b b 0 ofs' Cur Freeable
      rfl (SOURCE_RANGE ofs' LO HI)
    simpa only [_root_.Int.add_zero] using SHIFTED
  let targetFree := range_perm_free m2 b lo hi TARGET_RANGE
  rcases targetFree with ⟨m2', FREE2⟩
  refine ⟨m2', FREE2, ?_⟩
  constructor
  · rw [nextblock_free m1 b lo hi m1' FREE1,
      nextblock_free m2 b lo hi m2' FREE2]
    exact MEXT.mext_next
  · apply free_right_inj inject_id m1' m2 b lo hi m2'
      (free_left_inj inject_id m1 m2 b lo hi m1' MEXT.mext_inj FREE1)
      FREE2
    intro b' delta ofs' k p MAP PERM RANGE
    have PAIR : (b', (0 : _root_.Int)) = (b, delta) :=
      Option.some.inj MAP
    have BLOCK : b' = b := congrArg Prod.fst PAIR
    have DELTA : (0 : _root_.Int) = delta := congrArg Prod.snd PAIR
    subst b'
    subst delta
    apply perm_free_2 m1 b lo hi m1' FREE1 ofs' k p
    simpa only [_root_.Int.add_zero] using RANGE
    exact PERM
  · intro b' ofs' k p TARGET_PERM
    have TARGET_OLD : perm m2 b' ofs' k p :=
      perm_free_3 m2 b lo hi m2' FREE2 b' ofs' k p TARGET_PERM
    rcases MEXT.mext_perm_inv b' ofs' k p TARGET_OLD with
      SOURCE_OLD | SOURCE_INVALID
    · by_cases BLOCK : b' = b
      · subst b'
        by_cases RANGE : lo ≤ ofs' ∧ ofs' < hi
        · exact Or.inr
            (perm_free_2 m1 b lo hi m1' FREE1 ofs' Max Nonempty RANGE)
        · have OUTSIDE : ofs' < lo ∨ hi ≤ ofs' := by omega
          exact Or.inl
            (perm_free_1 m1 b lo hi m1' FREE1 b ofs' k p
              (Or.inr OUTSIDE) SOURCE_OLD)
      · exact Or.inl
          (perm_free_1 m1 b lo hi m1' FREE1 b' ofs' k p
            (Or.inl BLOCK) SOURCE_OLD)
    · exact Or.inr (fun SOURCE_NEW => SOURCE_INVALID
        (perm_free_3 m1 b lo hi m1' FREE1
          b' ofs' Max Nonempty SOURCE_NEW))
  · intro b' addr VALID CONCRETE
    have SOURCE_CONCRETE : PTree.get b' m1.mem_concrete = some addr := by
      rw [← concrete_free m1 b lo hi m1' FREE1] at CONCRETE
      exact CONCRETE
    have SOURCE_VALID : valid_block m1 b' :=
      valid_block_free_2 m1 b lo hi m1' FREE1 b' VALID
    have TARGET_CONCRETE :=
      MEXT.mext_concrete b' addr SOURCE_VALID SOURCE_CONCRETE
    rw [← concrete_free m2 b lo hi m2' FREE2]
    exact TARGET_CONCRETE

@[rocq_alias Mem.capture_extends_backward_aux]
theorem capture_extends_backward_aux (m1 m2 m2' m1' : mem)
    (b : block) (addr : _root_.Int)
    (CAPTGT : capture m1' b addr m2')
    (CAPSRC : capture m1 b addr m2)
    (MEXT : «extends» m1 m1') : «extends» m2 m2' := by
  have SOURCE_CAPTURE := CAPSRC
  have TARGET_CAPTURE := CAPTGT
  cases CAPSRC with
  | capture_intro SOURCE_VALID SOURCE_CONTENTS SOURCE_ACCESS SOURCE_NEXT
      SOURCE_CAPTURED SOURCE_PREVADDR =>
      cases CAPTGT with
      | capture_intro TARGET_VALID TARGET_CONTENTS TARGET_ACCESS TARGET_NEXT
          TARGET_CAPTURED TARGET_PREVADDR =>
          constructor
          · exact SOURCE_NEXT.symm.trans (MEXT.mext_next.trans TARGET_NEXT)
          · constructor
            · intro b1 b2 delta ofs k p MAP SOURCE_PERM
              change some (b1, (0 : _root_.Int)) = some (b2, delta) at MAP
              have PAIR : (b1, (0 : _root_.Int)) = (b2, delta) :=
                Option.some.inj MAP
              have BLOCK : b1 = b2 := congrArg Prod.fst PAIR
              have DELTA : (0 : _root_.Int) = delta := congrArg Prod.snd PAIR
              subst b2
              subst delta
              have SOURCE_OLD : perm m1 b1 ofs k p := by
                unfold perm at SOURCE_PERM ⊢
                rw [SOURCE_ACCESS]
                exact SOURCE_PERM
              have TARGET_OLD := MEXT.mext_inj.mi_perm
                b1 b1 0 ofs k p rfl SOURCE_OLD
              rw [_root_.Int.add_zero] at TARGET_OLD ⊢
              unfold perm at TARGET_OLD ⊢
              rw [← TARGET_ACCESS]
              exact TARGET_OLD
            · intro b1 b2 delta chunk ofs p MAP RANGE
              change some (b1, (0 : _root_.Int)) = some (b2, delta) at MAP
              have PAIR : (b1, (0 : _root_.Int)) = (b2, delta) :=
                Option.some.inj MAP
              have DELTA : (0 : _root_.Int) = delta := congrArg Prod.snd PAIR
              subst delta
              exact dvd_zero (align_chunk chunk)
            · intro b1 ofs b2 delta MAP SOURCE_PERM
              change some (b1, (0 : _root_.Int)) = some (b2, delta) at MAP
              have PAIR : (b1, (0 : _root_.Int)) = (b2, delta) :=
                Option.some.inj MAP
              have BLOCK : b1 = b2 := congrArg Prod.fst PAIR
              have DELTA : (0 : _root_.Int) = delta := congrArg Prod.snd PAIR
              subst b2
              subst delta
              have SOURCE_OLD : perm m1 b1 ofs Cur Readable := by
                unfold perm at SOURCE_PERM ⊢
                rw [SOURCE_ACCESS]
                exact SOURCE_PERM
              have VALUE := MEXT.mext_inj.mi_memval
                b1 ofs b1 0 rfl SOURCE_OLD
              rw [_root_.Int.add_zero]
              rw [← SOURCE_CONTENTS, ← TARGET_CONTENTS]
              simpa only [_root_.Int.add_zero] using VALUE
          · intro b' ofs k p TARGET_PERM
            have TARGET_OLD : perm m1' b' ofs k p := by
              unfold perm at TARGET_PERM ⊢
              rw [TARGET_ACCESS]
              exact TARGET_PERM
            rcases MEXT.mext_perm_inv b' ofs k p TARGET_OLD with
              SOURCE_OLD | SOURCE_INVALID
            · apply Or.inl
              unfold perm at SOURCE_OLD ⊢
              rw [← SOURCE_ACCESS]
              exact SOURCE_OLD
            · apply Or.inr
              intro SOURCE_NEW
              apply SOURCE_INVALID
              unfold perm at SOURCE_NEW ⊢
              rw [SOURCE_ACCESS]
              exact SOURCE_NEW
          · intro b' concreteAddr SOURCE_VALID' SOURCE_CONCRETE
            by_cases BLOCK : b' = b
            · subst b'
              have SOURCE_HERE := capture_concrete m1 b addr m2 SOURCE_CAPTURE
              have ADDRESS : concreteAddr = addr := Option.some.inj
                (SOURCE_CONCRETE.symm.trans SOURCE_HERE)
              subst concreteAddr
              exact capture_concrete m1' b addr m2' TARGET_CAPTURE
            · have SOURCE_OLD : PTree.get b' m1.mem_concrete =
                  some concreteAddr :=
                (concrete_other SOURCE_CAPTURE b' BLOCK).trans SOURCE_CONCRETE
              have SOURCE_VALID_OLD : valid_block m1 b' := by
                unfold valid_block at SOURCE_VALID' ⊢
                rw [SOURCE_NEXT]
                exact SOURCE_VALID'
              have TARGET_OLD := MEXT.mext_concrete b' concreteAddr
                SOURCE_VALID_OLD SOURCE_OLD
              exact (concrete_other TARGET_CAPTURE b' BLOCK).symm.trans
                TARGET_OLD

private theorem capture_extends_backward_main (m1 m2' m1' : mem)
    (b : block) (addr : _root_.Int)
    (CAPTGT : capture m1' b addr m2')
    (MEXT : «extends» m1 m1') :
    ∃ m2, capture m1 b addr m2 ∧ «extends» m2 m2' := by
  have TARGET_CAPTURE := CAPTGT
  cases CAPTGT with
  | capture_intro TARGET_VALID TARGET_CONTENTS TARGET_ACCESS TARGET_NEXT
      TARGET_CAPTURED TARGET_PREVADDR =>
      have SOURCE_VALID : valid_block m1 b :=
        (valid_block_extends m1 m1' b MEXT).mpr TARGET_VALID
      cases SOURCE_CONCRETE : PTree.get b m1.mem_concrete with
      | some previousAddr =>
          have TARGET_OLD := MEXT.mext_concrete b previousAddr
            SOURCE_VALID SOURCE_CONCRETE
          rcases TARGET_PREVADDR previousAddr TARGET_OLD with
            ⟨ADDRESS, TARGET_MEMORY⟩
          subst previousAddr
          have SOURCE_CAPTURE : capture m1 b addr m1 := by
            apply capture.capture_intro SOURCE_VALID rfl rfl rfl
            · intro NONE
              rw [SOURCE_CONCRETE] at NONE
              contradiction
            · intro previousAddr PREVIOUS
              have EQ : previousAddr = addr := Option.some.inj
                (PREVIOUS.symm.trans SOURCE_CONCRETE)
              exact ⟨EQ, rfl⟩
          exact ⟨m1, SOURCE_CAPTURE,
            capture_extends_backward_aux m1 m1 m2' m1' b addr
              TARGET_CAPTURE SOURCE_CAPTURE MEXT⟩
      | none =>
          let sourceConcrete := PTree.set b addr m1.mem_concrete
          have TARGET_PERM : ∀ b' ofs k p,
              perm m1 b' ofs k p → perm m2' b' ofs k p := by
            intro b' ofs k p SOURCE_PERM
            have TARGET_OLD := MEXT.mext_inj.mi_perm
              b' b' 0 ofs k p rfl SOURCE_PERM
            rw [_root_.Int.add_zero] at TARGET_OLD
            unfold perm at TARGET_OLD ⊢
            rw [← TARGET_ACCESS]
            exact TARGET_OLD
          have TARGET_CONCRETE : ∀ b' concreteAddr,
              PTree.get b' sourceConcrete = some concreteAddr →
              PTree.get b' m2'.mem_concrete = some concreteAddr := by
            intro b' concreteAddr SOURCE_BASE
            by_cases BLOCK : b' = b
            · subst b'
              have BASE : concreteAddr = addr := Option.some.inj
                (SOURCE_BASE.symm.trans (PTree.gss b addr m1.mem_concrete))
              subst concreteAddr
              exact capture_concrete m1' b addr m2' TARGET_CAPTURE
            · have SOURCE_OLD : PTree.get b' m1.mem_concrete =
                  some concreteAddr := by
                unfold sourceConcrete at SOURCE_BASE
                simpa only [PTree.gso b' b addr m1.mem_concrete BLOCK]
                  using SOURCE_BASE
              have TARGET_OLD := MEXT.mext_concrete b' concreteAddr
                (concrete_valid m1 b' concreteAddr SOURCE_OLD) SOURCE_OLD
              exact (concrete_other TARGET_CAPTURE b' BLOCK).symm.trans
                TARGET_OLD
          have SOURCE_TO_TARGET : ∀ b' z,
              addr_in_block sourceConcrete m1.mem_access z b' →
              addr_in_block m2'.mem_concrete m2'.mem_access z b' := by
            intro b' z IN_BLOCK
            cases IN_BLOCK with
            | addr_in_block_intro concreteAddr SOURCE_BASE SOURCE_ACCESS_AT
                SOURCE_RANGE =>
                rcases SOURCE_ACCESS_AT with ⟨p, SOURCE_ACCESS_VALUE⟩
                have SOURCE_PERMISSION :
                    perm m1 b' (z - concreteAddr) Max p := by
                  unfold perm perm_order'
                  rw [SOURCE_ACCESS_VALUE]
                  exact perm_refl p
                have TARGET_PERMISSION := TARGET_PERM b'
                  (z - concreteAddr) Max p SOURCE_PERMISSION
                have TARGET_ACCESS_AT : ∃ p',
                    PMap.get b' m2'.mem_access (z - concreteAddr) Max =
                      some p' := by
                  unfold perm perm_order' at TARGET_PERMISSION
                  cases ACCESS : PMap.get b' m2'.mem_access
                      (z - concreteAddr) Max with
                  | none => simp [ACCESS] at TARGET_PERMISSION
                  | some p' => exact ⟨p', rfl⟩
                exact addr_in_block.addr_in_block_intro concreteAddr
                  (TARGET_CONCRETE b' concreteAddr SOURCE_BASE)
                  TARGET_ACCESS_AT SOURCE_RANGE
          have NEXT_LOGICAL : ∀ b',
              ¬Plt b' m1.nextblock → PTree.get b' sourceConcrete = none := by
            intro b' NOT_VALID
            by_cases BLOCK : b' = b
            · subst b'
              exact (NOT_VALID SOURCE_VALID).elim
            · unfold sourceConcrete
              rw [PTree.gso b' b addr m1.mem_concrete BLOCK]
              exact m1.nextblocks_logical b' NOT_VALID
          have VALID_IN_RANGE : ∀ b' z,
              addr_in_block sourceConcrete m1.mem_access z b' →
              z < Ptrofs.modulus - 1 := by
            intro b' z IN_BLOCK
            exact m2'.valid_address_bounded b' z
              (SOURCE_TO_TARGET b' z IN_BLOCK)
          have NO_CONCRETE_OVERLAP : ∀ z,
              uniqueness (addr_in_block sourceConcrete m1.mem_access z) := by
            intro z b1 b2 IN1 IN2
            exact m2'.no_concrete_overlap z b1 b2
              (SOURCE_TO_TARGET b1 z IN1) (SOURCE_TO_TARGET b2 z IN2)
          have CONCRETE_ALIGN : ∀ b' concreteAddr,
              PTree.get b' sourceConcrete = some concreteAddr →
              ∀ ofs chunk,
                (∀ o, ofs ≤ o → o < ofs + size_chunk chunk →
                  perm_order' (PMap.get b' m1.mem_access o Max) Nonempty) →
                align_chunk chunk ∣ concreteAddr := by
            intro b' concreteAddr SOURCE_BASE ofs chunk SOURCE_PERMISSIONS
            apply m2'.concrete_align b' concreteAddr
              (TARGET_CONCRETE b' concreteAddr SOURCE_BASE) ofs chunk
            intro o LOWER UPPER
            change perm m2' b' o Max Nonempty
            apply TARGET_PERM b' o Max Nonempty
            exact SOURCE_PERMISSIONS o LOWER UPPER
          have WEAK_VALID_RANGE : ∀ b' concreteAddr ofs,
              PTree.get b' sourceConcrete = some concreteAddr →
              0 ≤ ofs → ofs < Ptrofs.modulus →
              _weak_valid_pointer m1.mem_access b' ofs Max →
              in_range (concreteAddr + ofs) (1, Ptrofs.modulus) := by
            intro b' concreteAddr ofs SOURCE_BASE LOWER UPPER SOURCE_WEAK
            have TARGET_WEAK_OLD := _weak_valid_pointer_extends
              m1 m1' MEXT b' ofs Max SOURCE_WEAK
            have TARGET_WEAK :
                _weak_valid_pointer m2'.mem_access b' ofs Max := by
              unfold _weak_valid_pointer at TARGET_WEAK_OLD ⊢
              rw [← TARGET_ACCESS]
              exact TARGET_WEAK_OLD
            exact m2'.weak_valid_address_range b' concreteAddr ofs
              (TARGET_CONCRETE b' concreteAddr SOURCE_BASE)
              LOWER UPPER TARGET_WEAK
          let m2 : mem := {
            mem_contents := m1.mem_contents
            mem_access := m1.mem_access
            mem_concrete := sourceConcrete
            nextblock := m1.nextblock
            access_max := m1.access_max
            nextblock_noaccess := m1.nextblock_noaccess
            contents_default := m1.contents_default
            nextblocks_logical := NEXT_LOGICAL
            valid_address_bounded := VALID_IN_RANGE
            no_concrete_overlap := NO_CONCRETE_OVERLAP
            concrete_align := CONCRETE_ALIGN
            weak_valid_address_range := WEAK_VALID_RANGE
          }
          have SOURCE_CAPTURE : capture m1 b addr m2 := by
            apply capture.capture_intro (m2 := m2) SOURCE_VALID
            · rfl
            · rfl
            · rfl
            · intro _
              rfl
            · intro previousAddr PREVIOUS
              rw [SOURCE_CONCRETE] at PREVIOUS
              contradiction
          exact ⟨m2, SOURCE_CAPTURE,
            capture_extends_backward_aux m1 m2 m2' m1' b addr
              TARGET_CAPTURE SOURCE_CAPTURE MEXT⟩

@[rocq_alias Mem.capture_extends_backward]
theorem capture_extends_backward (m1 m2' m1' : mem) (b : block)
    (addr : _root_.Int) (CAPTGT : capture m1' b addr m2')
    (MEXT : «extends» m1 m1') :
    ∃ m2, capture m1 b addr m2 ∧ «extends» m2 m2' := by
  exact capture_extends_backward_main m1 m2' m1' b addr CAPTGT MEXT

@[rocq_alias Mem.capture_extends_backward_progress]
theorem capture_extends_backward_progress (m1 : mem) (b : block)
    (addr : _root_.Int) (m1' m2 : mem) (MEXT : «extends» m1 m1')
    (CAPTURE : capture m1 b addr m2) :
    (∃ m2' addr', capture m1' b addr' m2') ∨ capture_oom m1' b := by
  have SOURCE_VALID : valid_block m1 b := by
    cases CAPTURE
    assumption
  have TARGET_VALID : valid_block m1' b :=
    (valid_block_extends m1 m1' b MEXT).mp SOURCE_VALID
  classical
  by_cases EXISTS : ∃ m2' addr', capture m1' b addr' m2'
  · exact Or.inl EXISTS
  · apply Or.inr
    refine ⟨TARGET_VALID, ?_⟩
    intro addr' m2' TARGET_CAPTURE
    exact EXISTS ⟨m2', addr', TARGET_CAPTURE⟩

@[rocq_alias Mem.alloc_extends]
theorem alloc_extends (m1 m2 : mem) (lo1 hi1 : _root_.Int)
    (b : block) (m1' : mem) (lo2 hi2 : _root_.Int)
    (MEXT : «extends» m1 m2)
    (ALLOC1 : alloc m1 lo1 hi1 = (m1', b))
    (LOWER : lo2 ≤ lo1) (UPPER : hi1 ≤ hi2) :
    ∃ m2', alloc m2 lo2 hi2 = (m2', b) ∧ «extends» m1' m2' := by
  cases ALLOC2 : alloc m2 lo2 hi2 with
  | mk m2' b' =>
      have BLOCK : b' = b := by
        calc
          b' = m2.nextblock := alloc_result m2 lo2 hi2 m2' b' ALLOC2
          _ = m1.nextblock := MEXT.mext_next.symm
          _ = b := (alloc_result m1 lo1 hi1 m1' b ALLOC1).symm
      subst b'
      have OLD_TO_NEW : mem_inj inject_id m1 m2' :=
        alloc_right_inj inject_id m1 m2 lo2 hi2 b m2'
          MEXT.mext_inj ALLOC2
      have NEW_INJ : mem_inj inject_id m1' m2' := by
        apply alloc_left_mapped_inj inject_id m1 m2'
          lo1 hi1 m1' b b 0 OLD_TO_NEW ALLOC1
        · exact valid_new_block m2 lo2 hi2 m2' b ALLOC2
        · intro chunk SIZE
          exact dvd_zero (align_chunk chunk)
        · intro ofs k p RANGE
          have TARGET_FREEABLE : perm m2' b ofs k Freeable :=
            perm_alloc_2 m2 lo2 hi2 m2' b ALLOC2 ofs k
              ⟨by omega, by omega⟩
          simpa only [_root_.Int.add_zero] using
            perm_implies m2' b ofs k Freeable p TARGET_FREEABLE
              (perm_F_any p)
        · rfl
      refine ⟨m2', rfl, ?_⟩
      constructor
      · rw [nextblock_alloc m1 lo1 hi1 m1' b ALLOC1,
          nextblock_alloc m2 lo2 hi2 m2' b ALLOC2,
          MEXT.mext_next]
      · exact NEW_INJ
      · intro b0 ofs k p TARGET_PERM
        by_cases NEW : b0 = b
        · subst b0
          by_cases RANGE : lo1 ≤ ofs ∧ ofs < hi1
          · have SOURCE_FREEABLE : perm m1' b ofs k Freeable :=
              perm_alloc_2 m1 lo1 hi1 m1' b ALLOC1 ofs k RANGE
            exact Or.inl
              (perm_implies m1' b ofs k Freeable p SOURCE_FREEABLE
                (perm_F_any p))
          · exact Or.inr (fun SOURCE_PERM => RANGE
              (perm_alloc_3 m1 lo1 hi1 m1' b ALLOC1
                ofs Max Nonempty SOURCE_PERM))
        · have TARGET_OLD : perm m2 b0 ofs k p :=
            perm_alloc_4 m2 lo2 hi2 m2' b ALLOC2
              b0 ofs k p TARGET_PERM NEW
          rcases MEXT.mext_perm_inv b0 ofs k p TARGET_OLD with
            SOURCE_OLD | SOURCE_INVALID
          · exact Or.inl
              (perm_alloc_1 m1 lo1 hi1 m1' b ALLOC1
                b0 ofs k p SOURCE_OLD)
          · exact Or.inr (fun SOURCE_NEW => SOURCE_INVALID
              (perm_alloc_4 m1 lo1 hi1 m1' b ALLOC1
                b0 ofs Max Nonempty SOURCE_NEW NEW))
      · intro b0 addr VALID CONCRETE
        have SOURCE_VALID_CASE :=
          valid_block_alloc_inv m1 lo1 hi1 m1' b ALLOC1 b0 VALID
        rcases SOURCE_VALID_CASE with NEW | SOURCE_VALID
        · subst b0
          have INVALID := fresh_block_alloc m1 lo1 hi1 m1' b ALLOC1
          have NONE := m1.nextblocks_logical b INVALID
          rw [← concrete_alloc m1 lo1 hi1 m1' b ALLOC1] at CONCRETE
          rw [NONE] at CONCRETE
          contradiction
        · rw [← concrete_alloc m1 lo1 hi1 m1' b ALLOC1] at CONCRETE
          have TARGET_CONCRETE :=
            MEXT.mext_concrete b0 addr SOURCE_VALID CONCRETE
          rw [← concrete_alloc m2 lo2 hi2 m2' b ALLOC2]
          exact TARGET_CONCRETE

@[rocq_alias Mem.alloc_inject_neutral]
theorem alloc_inject_neutral (thr : block) (m : mem)
    (lo hi : _root_.Int) (b : block) (m' : mem)
    (ALLOC : alloc m lo hi = (m', b))
    (NEUTRAL : inject_neutral thr m)
    (NEXT : Plt m.nextblock thr) : inject_neutral thr m' := by
  apply alloc_left_mapped_inj (flat_inj thr) m m' lo hi m' b b 0
    (alloc_right_inj (flat_inj thr) m m lo hi b m' NEUTRAL ALLOC)
    ALLOC
  · exact valid_new_block m lo hi m' b ALLOC
  · intro chunk SIZE
    exact dvd_zero (align_chunk chunk)
  · intro ofs k p RANGE
    simpa only [_root_.Int.add_zero] using
      (perm_implies m' b ofs k Freeable p
        (perm_alloc_2 m lo hi m' b ALLOC ofs k RANGE) (perm_F_any p))
  · have BLOCK : b = m.nextblock := alloc_result m lo hi m' b ALLOC
    have TEST : Pos.ltb b thr = true := by
      unfold Pos.ltb
      apply decide_eq_true
      rw [BLOCK]
      exact NEXT
    simp [flat_inj, TEST]

@[rocq_alias Mem.store_inject_neutral]
theorem store_inject_neutral (chunk : memory_chunk) (m : mem)
    (b : block) (ofs : _root_.Int) (v : val) (m' : mem)
    (thr : block) (STORE : store chunk m b ofs v = some m')
    (NEUTRAL : inject_neutral thr m) (VALID : Plt b thr)
    (VALUE : Val.inject (flat_inj thr) v v) :
    inject_neutral thr m' := by
  have TEST : Pos.ltb b thr = true := by
    unfold Pos.ltb
    exact decide_eq_true VALID
  have MAP : flat_inj thr b = some (b, 0) := by
    simp [flat_inj, TEST]
  rcases store_mapped_inj (flat_inj thr) chunk m b ofs v m' m b 0 v
      NEUTRAL STORE (flat_inj_no_overlap thr m) MAP VALUE with
    ⟨m'', TARGET_STORE, TARGET_INJECT⟩
  have TARGET_STORE' : store chunk m b ofs v = some m'' := by
    simpa only [_root_.Int.add_zero] using TARGET_STORE
  have MEMORY : m'' = m' :=
    Option.some.inj (TARGET_STORE'.symm.trans STORE)
  subst m''
  exact TARGET_INJECT

@[rocq_alias Mem.drop_inject_neutral]
theorem drop_inject_neutral (m : mem) (b : block)
    (lo hi : _root_.Int) (p : permission) (m' : mem) (thr : block)
    (DROP : drop_perm m b lo hi p = some m')
    (NEUTRAL : inject_neutral thr m) (VALID : Plt b thr) :
    inject_neutral thr m' := by
  have TEST : Pos.ltb b thr = true := by
    unfold Pos.ltb
    exact decide_eq_true VALID
  have MAP : flat_inj thr b = some (b, 0) := by
    simp [flat_inj, TEST]
  rcases drop_mapped_inj (flat_inj thr) m m b b 0 lo hi p m'
      NEUTRAL DROP (flat_inj_no_overlap thr m) MAP with
    ⟨m'', TARGET_DROP, TARGET_INJECT⟩
  have TARGET_DROP' : drop_perm m b lo hi p = some m'' := by
    simpa only [_root_.Int.add_zero] using TARGET_DROP
  have MEMORY : m'' = m' := Option.some.inj (TARGET_DROP'.symm.trans DROP)
  subst m''
  exact TARGET_INJECT

end Mem

@[rocq_alias mem]
abbrev mem := Mem.mem

end ClightPlus
