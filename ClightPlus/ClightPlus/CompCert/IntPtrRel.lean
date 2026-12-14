/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Memory
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Integer-pointer value joins

The executable join operations from `CompCert-intptr/common/IntPtrRel.v`.
-/

-- PMap indexes blocks using their Pos representation.
set_option backward.isDefEq.respectTransparency.types false

namespace ClightPlus

@[rocq_alias val_intptr]
inductive val_intptr (m : mem) : val → val → Prop where
  | val_intptr_int (i : int) :
      val_intptr m (Vint i) (Vint i)
  | val_intptr_long (i : int64) :
      val_intptr m (Vlong i) (Vlong i)
  | val_intptr_float (f : float) :
      val_intptr m (Vfloat f) (Vfloat f)
  | val_intptr_single (f : float32) :
      val_intptr m (Vsingle f) (Vsingle f)
  | val_intptr_ptr_ptr (b : block) (ofs : ptrofs) :
      val_intptr m (Vptr b ofs) (Vptr b ofs)
  | val_intptr_ptr_int (i : int) (b : block) (ofs : ptrofs)
      (BIT : Archi.ptr64 = false)
      (TOINT : Mem.to_int (Vptr b ofs) m = some (Vint i)) :
      val_intptr m (Vptr b ofs) (Vint i)
  | val_intptr_ptr_long (i : int64) (b : block) (ofs : ptrofs)
      (BIT : Archi.ptr64 = true)
      (TOINT : Mem.to_int (Vptr b ofs) m = some (Vlong i)) :
      val_intptr m (Vptr b ofs) (Vlong i)
  | val_intptr_undef (v : val) :
      val_intptr m Vundef v

export val_intptr
  (val_intptr_int val_intptr_long val_intptr_float val_intptr_single
    val_intptr_ptr_ptr val_intptr_ptr_int val_intptr_ptr_long val_intptr_undef)

@[rocq_alias val_intptrist]
inductive val_intptrist (m : mem) : List val → List val → Prop where
  | val_intptr_nil : val_intptrist m [] []
  | val_intptr_cons (v1 v2 : val) (vl1 vl2 : List val)
      (BIND : val_intptr m v1 v2)
      (BINDS : val_intptrist m vl1 vl2) :
      val_intptrist m (v1 :: vl1) (v2 :: vl2)

export val_intptrist (val_intptr_nil val_intptr_cons)

@[rocq_alias val_intptr_refl]
theorem val_intptr_refl (m : mem) (v : val) : val_intptr m v v := by
  cases v with
  | Vundef => exact val_intptr_undef Vundef
  | Vint i => exact val_intptr_int i
  | Vlong i => exact val_intptr_long i
  | Vfloat f => exact val_intptr_float f
  | Vsingle f => exact val_intptr_single f
  | Vptr b ofs => exact val_intptr_ptr_ptr b ofs

@[rocq_alias memval_intptr]
inductive memval_intptr (m : mem) : memval → memval → Prop where
  | memval_intptr_byte (n : byte) :
      memval_intptr m (memval.Byte n) (memval.Byte n)
  | memval_intptr_byte_frag64
      (b : block) (ofs : ptrofs) (i : int64)
      (bl : List memval) (bt : byte) (n : Nat)
      (BIT : Archi.ptr64 = true)
      (TOINT : Mem.to_int (Vptr b ofs) m = some (Vlong i))
      (ENCODE : encode_val Mptr (Vlong i) = bl)
      (NTH : (rev_if_be_mv bl)[n]? = some (memval.Byte bt)) :
      memval_intptr m (memval.Fragment (Vptr b ofs) Q64 n) (memval.Byte bt)
  | memval_intptr_byte_frag32
      (b : block) (ofs : ptrofs) (i : int)
      (bl : List memval) (bt : byte) (n : Nat)
      (BIT : Archi.ptr64 = false)
      (TOINT : Mem.to_int (Vptr b ofs) m = some (Vint i))
      (ENCODE : encode_val Mptr (Vint i) = bl)
      (NTH : (rev_if_be_mv bl)[n]? = some (memval.Byte bt)) :
      memval_intptr m (memval.Fragment (Vptr b ofs) Q32 n) (memval.Byte bt)
  | memval_intptr_frag (v1 v2 : val) (q : quantity) (n : Nat)
      (BIND : val_intptr m v1 v2) :
      memval_intptr m (memval.Fragment v1 q n) (memval.Fragment v2 q n)
  | memval_intptr_undef_frag (q : quantity) (n : Nat) (mv : memval) :
      memval_intptr m (memval.Fragment Vundef q n) mv
  | memval_intptr_undef (mv : memval) :
      memval_intptr m memval.Undef mv

export memval_intptr
  (memval_intptr_byte memval_intptr_byte_frag64 memval_intptr_byte_frag32
    memval_intptr_frag memval_intptr_undef_frag memval_intptr_undef)

@[rocq_alias memval_intptr_refl]
theorem memval_intptr_refl (m : mem) (mv : memval) : memval_intptr m mv mv := by
  cases mv with
  | Undef => exact memval_intptr_undef memval.Undef
  | Byte n => exact memval_intptr_byte n
  | Fragment v q n =>
      exact memval_intptr_frag v v q n (val_intptr_refl m v)

@[rocq_alias concrete_extends]
structure concrete_extends (m_before m_after : mem) : Prop where
  same_nextblock : m_before.nextblock = m_after.nextblock
  extended_access : ∀ b ofs k p,
    Mem.perm m_before b ofs k p → Mem.perm m_after b ofs k p
  extended_contents : ∀ b ofs,
    Mem.perm m_before b ofs Cur Readable →
    memval_intptr m_after
      (ZMap.get ofs (PMap.get b m_before.mem_contents))
      (ZMap.get ofs (PMap.get b m_after.mem_contents))
  extended_concrete : ∀ b caddr,
    PTree.get b m_before.mem_concrete = some caddr →
    PTree.get b m_after.mem_concrete = some caddr

@[rocq_alias concrete_ext_refl]
theorem concrete_ext_refl (m : mem) : concrete_extends m m := by
  constructor
  · rfl
  · intro b ofs k p PERM
    exact PERM
  · intro b ofs PERM
    exact memval_intptr_refl m _
  · intro b caddr CONCRETE
    exact CONCRETE

@[rocq_alias concrete_concrete_implies]
theorem concrete_concrete_implies (m m' : mem) (b : block)
    (caddr : _root_.Int) (CE : concrete_extends m m')
    (CONC : PTree.get b m.mem_concrete = some caddr) :
    PTree.get b m'.mem_concrete = some caddr :=
  CE.extended_concrete b caddr CONC

@[rocq_alias valid_concrete_extends]
theorem valid_concrete_extends (m m' : mem) (CE : concrete_extends m m')
    (b : block) (ofs : _root_.Int)
    (VALID : Mem.valid_pointer m b ofs = true) :
    Mem.valid_pointer m' b ofs = true := by
  apply (Mem.valid_pointer_nonempty_perm m' b ofs).mpr
  apply CE.extended_access b ofs Cur Nonempty
  exact (Mem.valid_pointer_nonempty_perm m b ofs).mp VALID

@[rocq_alias weak_valid_concrete_extends]
theorem weak_valid_concrete_extends (m m' : mem)
    (CE : concrete_extends m m') (b : block) (ofs : _root_.Int)
    (VALID : Mem.weak_valid_pointer m b ofs = true) :
    Mem.weak_valid_pointer m' b ofs = true := by
  unfold Mem.weak_valid_pointer at VALID ⊢
  simp only [Bool.or_eq_true] at VALID ⊢
  rcases VALID with VALID | VALID
  · exact Or.inl (valid_concrete_extends m m' CE b ofs VALID)
  · exact Or.inr (valid_concrete_extends m m' CE b (ofs - 1) VALID)

@[rocq_alias _valid_concrete_extends]
theorem _valid_concrete_extends (m m' : mem) (CE : concrete_extends m m')
    (b : block) (ofs : _root_.Int) (k : perm_kind)
    (VALID : Mem._valid_pointer m.mem_access b ofs k) :
    Mem._valid_pointer m'.mem_access b ofs k := by
  exact CE.extended_access b ofs k Nonempty VALID

@[rocq_alias _weak_valid_concrete_extends]
theorem _weak_valid_concrete_extends (m m' : mem)
    (CE : concrete_extends m m') (b : block) (ofs : _root_.Int)
    (k : perm_kind)
    (VALID : Mem._weak_valid_pointer m.mem_access b ofs k) :
    Mem._weak_valid_pointer m'.mem_access b ofs k := by
  rcases VALID with VALID | VALID
  · exact Or.inl (_valid_concrete_extends m m' CE b ofs k VALID)
  · exact Or.inr (_valid_concrete_extends m m' CE b (ofs - 1) k VALID)

@[rocq_alias denormalize_concrete_extends]
theorem denormalize_concrete_extends (m : mem) (z : _root_.Int)
    (m' : mem) (b : block) (ofs : _root_.Int)
    (CE : concrete_extends m m')
    (DENO : Mem.denormalize z m = some (b, ofs)) :
    Mem.denormalize z m' = some (b, ofs) := by
  unfold Mem.denormalize at DENO ⊢
  obtain ⟨b0, caddr, HCONC, HAUX⟩ := PTree.gselectf
    (fun b _ => Mem.denormalize_aux z m b) m.mem_concrete (b, ofs) DENO
  unfold Mem.denormalize_aux at HAUX
  cases HV : Mem.is_valid m b0 <;>
    cases HA : Mem.addr_is_in_block m.mem_concrete m.mem_access z b0 <;>
    simp only [HCONC, HV, HA, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, if_false, if_true,
      Option.some.injEq] at HAUX
  all_goals try contradiction
  case true.true =>
    have HB : b0 = b := congrArg Prod.fst HAUX
    have HOFS : z - caddr = ofs := congrArg Prod.snd HAUX
    subst b0
    subst ofs
    have HCONC' : PTree.get b m'.mem_concrete = some caddr :=
      CE.extended_concrete b caddr HCONC
    have HV' : Mem.is_valid m' b = true := by
      unfold Mem.is_valid at HV ⊢
      rw [← CE.same_nextblock]
      exact HV
    have HADDR : Mem.addr_in_block m.mem_concrete m.mem_access z b :=
      (Mem.addr_in_block_iff _ _ _ _).mpr HA
    have HADDR' : Mem.addr_in_block m'.mem_concrete m'.mem_access z b := by
      cases HADDR with
      | addr_in_block_intro caddr0 CONCRETE PERM POS =>
          have HC : caddr0 = caddr :=
            Option.some.inj (CONCRETE.symm.trans HCONC)
          subst caddr0
          rcases PERM with ⟨p, HP⟩
          have HPERM : Mem.perm m b (z - caddr) Max Nonempty := by
            unfold Mem.perm Mem.perm_order'
            rw [HP]
            exact perm_any_N p
          have HPERM' := CE.extended_access b (z - caddr) Max Nonempty HPERM
          unfold Mem.perm Mem.perm_order' at HPERM'
          cases HP' : PMap.get b m'.mem_access (z - caddr) Max with
          | none => simp [HP'] at HPERM'
          | some p' =>
              exact Mem.addr_in_block.addr_in_block_intro caddr HCONC'
                ⟨p', HP'⟩ POS
    have HA' :
        Mem.addr_is_in_block m'.mem_concrete m'.mem_access z b = true :=
      (Mem.addr_in_block_iff _ _ _ _).mp HADDR'
    have HAUX' : Mem.denormalize_aux z m' b = some (b, z - caddr) := by
      unfold Mem.denormalize_aux
      simp only [HCONC', HV', HA', Bool.true_and, if_true]
    cases HDENO' : PTree.select (fun b _ => Mem.denormalize_aux z m' b)
        m'.mem_concrete with
    | none =>
        have HNONE := PTree.gselectnf
          (fun b _ => Mem.denormalize_aux z m' b) m'.mem_concrete HDENO'
        exfalso
        apply HNONE
        exact ⟨b, caddr, HCONC', by simp [HAUX']⟩
    | some p =>
        obtain ⟨b1, caddr1, HCONC1, HAUX1⟩ := PTree.gselectf
          (fun b _ => Mem.denormalize_aux z m' b) m'.mem_concrete p HDENO'
        unfold Mem.denormalize_aux at HAUX1
        cases HV1 : Mem.is_valid m' b1 <;>
          cases HA1 : Mem.addr_is_in_block m'.mem_concrete m'.mem_access z b1 <;>
          simp only [HCONC1, HV1, HA1, Bool.false_and, Bool.true_and,
            Bool.false_eq_true, if_false, if_true,
            Option.some.injEq] at HAUX1
        all_goals try contradiction
        case true.true =>
          have HADDR1 : Mem.addr_in_block m'.mem_concrete m'.mem_access z b1 :=
            (Mem.addr_in_block_iff _ _ _ _).mpr HA1
          have HB1 : b1 = b := m'.no_concrete_overlap z b1 b HADDR1 HADDR'
          subst b1
          have HC1 : caddr1 = caddr :=
            Option.some.inj (HCONC1.symm.trans HCONC')
          subst caddr1
          subst p
          rfl

@[rocq_alias concrete_extends_perm_implies]
theorem concrete_extends_perm_implies (m m' : mem)
    (CE : concrete_extends m m') (b : block) (o : _root_.Int)
    (k : perm_kind) (p : permission) (PERM : Mem.perm m b o k p) :
    Mem.perm m' b o k p :=
  CE.extended_access b o k p PERM

@[rocq_alias concrete_extends_range_perm_implies]
theorem concrete_extends_range_perm_implies (m m' : mem)
    (CE : concrete_extends m m') (b : block) (o l : _root_.Int)
    (k : perm_kind) (p : permission) (PERM : Mem.range_perm m b o l k p) :
    Mem.range_perm m' b o l k p := by
  intro ofs LO HI
  exact CE.extended_access b ofs k p (PERM ofs LO HI)

@[rocq_alias ptr2int_conc_ext]
theorem ptr2int_conc_ext (m m' : mem) (b : block)
    (ofs addr : _root_.Int) (CONCEXT : concrete_extends m m')
    (P2I : Mem.ptr2int b ofs m = some addr) :
    Mem.ptr2int b ofs m' = some addr := by
  unfold Mem.ptr2int at P2I ⊢
  cases HCONC : PTree.get b m.mem_concrete with
  | none => simp [HCONC] at P2I
  | some caddr =>
      have HCONC' := CONCEXT.extended_concrete b caddr HCONC
      simp [HCONC] at P2I
      simpa [HCONC'] using P2I

private theorem ptr_long_to_ptr_of_perm (m : mem) (b : block)
    (ofs : ptrofs) (i : int64)
    (PERM : Mem.perm m b (Ptrofs.unsigned ofs) Max Nonempty)
    (TOINT : Mem.to_int (Vptr b ofs) m = some (Vlong i)) :
    Mem.to_ptr (Vlong i) m = some (Vptr b ofs) := by
  unfold Mem.to_int Mem.ptr2int_v at TOINT
  cases P2I : Mem.ptr2int b (Ptrofs.unsigned ofs) m with
  | none => simp [P2I] at TOINT
  | some z =>
      simp only [P2I, Archi.ptr64, if_pos, Option.some.injEq] at TOINT
      have VALUE : Int64.repr z = i := val.Vlong.inj TOINT
      subst i
      have DENO := Mem.ptr2int_to_denormalize_max b
        (Ptrofs.unsigned ofs) m z P2I (Ptrofs.unsigned_range_2 ofs) PERM
      obtain ⟨caddr, VBLK, CONCRETE, OFFSET, PERM', OFFSET_RANGE,
        ADDRESS_RANGE⟩ :=
        Mem.denormalize_info z m b (Ptrofs.unsigned ofs) DENO
      have ZRANGE : 0 ≤ z ∧ z ≤ Int64.max_unsigned := by
        constructor
        · omega
        · change z ≤ Int64.modulus - 1
          rw [← Ptrofs.modulus_eq64 (by simp [Archi.ptr64])]
          unfold Ptrofs.max_unsigned wordMaxUnsigned at ADDRESS_RANGE
          exact le_of_lt ADDRESS_RANGE.2
      have NONZERO : Int64.eq (Int64.repr z) Int64.zero = false := by
        cases EQ : Int64.eq (Int64.repr z) Int64.zero with
        | false => rfl
        | true =>
            have SAME := Int64.same_if_eq (Int64.repr z) Int64.zero EQ
            have UNSIGNED := congrArg Int64.unsigned SAME
            rw [Int64.unsigned_repr z ZRANGE, Int64.unsigned_zero] at UNSIGNED
            omega
      simp [Mem.to_ptr, Archi.ptr64, NONZERO, DENO,
        Int64.unsigned_repr z ZRANGE, Ptrofs.repr_unsigned]

@[rocq_alias to_ptr_concrete_exnteds_tgt]
theorem to_ptr_concrete_exnteds_tgt (m m' : mem) (v1 v1' : val)
    (b : block) (ofs : ptrofs) (k : perm_kind)
    (CONCEXT : concrete_extends m m')
    (BIND : val_intptr m' v1 v1')
    (PERM : Mem.perm m' b (Ptrofs.unsigned ofs) k Nonempty)
    (I2P : Mem.to_ptr v1 m = some (Vptr b ofs)) :
    Mem.to_ptr v1' m' = some (Vptr b ofs) := by
  cases BIND with
  | val_intptr_int i =>
      simp [Mem.to_ptr, Archi.ptr64] at I2P
  | val_intptr_long i =>
      simp only [Mem.to_ptr, Archi.ptr64, if_pos] at I2P ⊢
      cases NULL : Int64.eq i Int64.zero with
      | true => simp [NULL, Vnullptr, Archi.ptr64] at I2P
      | false =>
          simp only [NULL, Bool.false_eq_true, if_false] at I2P ⊢
          cases DENO : Mem.denormalize (Int64.unsigned i) m with
          | none => simp [DENO] at I2P
          | some p =>
              rcases p with ⟨b', z⟩
              simp only [DENO, Option.map_some, Option.some.injEq,
                val.Vptr.injEq, Prod.mk.injEq] at I2P
              obtain ⟨rfl, HREPR⟩ := I2P
              have DENO' := denormalize_concrete_extends m
                (Int64.unsigned i) m' b' z CONCEXT DENO
              simp only [DENO', Option.map_some, Option.some.injEq,
                val.Vptr.injEq, true_and]
              exact HREPR
  | val_intptr_float f => simp [Mem.to_ptr] at I2P
  | val_intptr_single f => simp [Mem.to_ptr] at I2P
  | val_intptr_ptr_ptr b' ofs' =>
      simp only [Mem.to_ptr, Option.some.injEq, val.Vptr.injEq] at I2P ⊢
      exact I2P
  | val_intptr_ptr_int i b' ofs' BIT TOINT =>
      simp [Archi.ptr64] at BIT
  | val_intptr_ptr_long i b' ofs' BIT TOINT =>
      simp only [Mem.to_ptr, Option.some.injEq, val.Vptr.injEq] at I2P
      obtain ⟨rfl, rfl⟩ := I2P
      exact ptr_long_to_ptr_of_perm m' b' ofs' i
        (Mem.perm_max m' b' (Ptrofs.unsigned ofs') k Nonempty PERM) TOINT
  | val_intptr_undef v => simp [Mem.to_ptr] at I2P

@[rocq_alias to_ptr_concrete_exnteds]
theorem to_ptr_concrete_exnteds (m m' : mem) (v1 v1' : val)
    (b : block) (ofs : ptrofs) (k : perm_kind)
    (CONCEXT : concrete_extends m m')
    (BIND : val_intptr m' v1 v1')
    (PERM : Mem.perm m b (Ptrofs.unsigned ofs) k Nonempty)
    (I2P : Mem.to_ptr v1 m = some (Vptr b ofs)) :
    Mem.to_ptr v1' m' = some (Vptr b ofs) := by
  apply to_ptr_concrete_exnteds_tgt m m' v1 v1' b ofs k CONCEXT BIND
  · exact concrete_extends_perm_implies m m' CONCEXT b
      (Ptrofs.unsigned ofs) k Nonempty PERM
  · exact I2P

@[rocq_alias option_to_val]
def option_to_val : Option val → val
  | some v => v
  | none => Vundef

@[rocq_alias to_ptr_val]
def to_ptr_val (m : mem) (v : val) : val :=
  option_to_val (Mem.to_ptr v m)

@[rocq_alias to_int_val]
def to_int_val (m : mem) (v : val) : val :=
  option_to_val (Mem.to_int v m)

@[rocq_alias to_ptr_val_lessdef]
theorem to_ptr_val_lessdef (m m' : mem) (v v' : val)
    (MEXT : Mem.extends m m') (VINJ : Val.lessdef v v') :
    Val.lessdef (option_to_val (Mem.to_ptr v m))
      (option_to_val (Mem.to_ptr v' m')) := by
  cases SRC : Mem.to_ptr v m with
  | none => exact Val.lessdef_undef _
  | some source =>
      have TGT := Mem.to_ptr_extends m v v' m' source MEXT VINJ SRC
      rw [TGT]
      exact Val.lessdef_refl source

@[rocq_alias to_ptr_val_list_lessdef]
theorem to_ptr_val_list_lessdef (m m' : mem) (vl vl' : List val)
    (MEXT : Mem.extends m m') (VLESS : Val.lessdef_list vl vl') :
    Val.lessdef_list (List.map (to_ptr_val m) vl)
      (List.map (to_ptr_val m') vl') := by
  induction VLESS with
  | lessdef_list_nil => exact Val.lessdef_list_nil
  | lessdef_list_cons v v' vl vl' VLESS VLESSL IH =>
      exact Val.lessdef_list_cons _ _ _ _
        (to_ptr_val_lessdef m m' v v' MEXT VLESS) IH

@[rocq_alias to_int_val_lessdef]
theorem to_int_val_lessdef (m m' : mem) (v v' : val)
    (MEXT : Mem.extends m m') (VINJ : Val.lessdef v v') :
    Val.lessdef (option_to_val (Mem.to_int v m))
      (option_to_val (Mem.to_int v' m')) := by
  cases SRC : Mem.to_int v m with
  | none => exact Val.lessdef_undef _
  | some source =>
      have TGT := Mem.to_int_extends m v v' m' source MEXT VINJ SRC
      rw [TGT]
      exact Val.lessdef_refl source

@[rocq_alias to_int_val_list_lessdef]
theorem to_int_val_list_lessdef (m m' : mem) (vl vl' : List val)
    (MEXT : Mem.extends m m') (VLESS : Val.lessdef_list vl vl') :
    Val.lessdef_list (List.map (to_int_val m) vl)
      (List.map (to_int_val m') vl') := by
  induction VLESS with
  | lessdef_list_nil => exact Val.lessdef_list_nil
  | lessdef_list_cons v v' vl vl' VLESS VLESSL IH =>
      exact Val.lessdef_list_cons _ _ _ _
        (to_int_val_lessdef m m' v v' MEXT VLESS) IH

@[rocq_alias to_ptr_val_ptr_or_undef]
theorem to_ptr_val_ptr_or_undef (m : mem) (v v' : val)
    (TOPTR : to_ptr_val m v = v') :
    v' = Vundef ∨ ∃ b ofs, v' = Vptr b ofs ∨ v' = Vnullptr := by
  subst v'
  cases v with
  | Vundef =>
      exact Or.inl rfl
  | Vint i =>
      simp only [to_ptr_val, Mem.to_ptr, Archi.ptr64, Bool.true_eq_false,
        if_false, option_to_val]
      exact Or.inl rfl
  | Vlong i =>
      unfold to_ptr_val Mem.to_ptr
      simp only [Archi.ptr64, if_true]
      cases NULL : Int64.eq i Int64.zero
      · cases DENO : Mem.denormalize (Int64.unsigned i) m with
        | none => exact Or.inl rfl
        | some p =>
            exact Or.inr ⟨p.1, Ptrofs.repr p.2, Or.inl rfl⟩
      · exact Or.inr ⟨Pos.xH, Ptrofs.zero, Or.inr rfl⟩
  | Vfloat f =>
      exact Or.inl rfl
  | Vsingle f =>
      exact Or.inl rfl
  | Vptr b ofs =>
      exact Or.inr ⟨b, ofs, Or.inl rfl⟩

@[rocq_alias to_int_val_int_or_undef]
theorem to_int_val_int_or_undef (m : mem) (v v' : val)
    (TOINT : to_int_val m v = v') :
    v' = Vundef ∨ ∃ n, v' = Vlong n ∨ ∃ n, v' = Vint n := by
  subst v'
  cases v with
  | Vundef => exact Or.inl rfl
  | Vint i => exact Or.inr ⟨Int64.zero, Or.inr ⟨i, rfl⟩⟩
  | Vlong i => exact Or.inr ⟨i, Or.inl rfl⟩
  | Vfloat f => exact Or.inl rfl
  | Vsingle f => exact Or.inl rfl
  | Vptr b ofs =>
      unfold to_int_val Mem.to_int Mem.ptr2int_v
      cases P2I : Mem.ptr2int b (Ptrofs.unsigned ofs) m with
      | none =>
          simp [P2I, option_to_val]
      | some addr =>
          simp [P2I, Archi.ptr64, option_to_val]

@[rocq_alias nullptr_to_ptr_nullptr]
theorem nullptr_to_ptr_nullptr (m : mem) :
    to_ptr_val m Vnullptr = Vnullptr := by
  simp [to_ptr_val, option_to_val, Mem.to_ptr, Vnullptr, Archi.ptr64,
    Int64.eq_true]

@[rocq_alias val_join]
def val_join : val → val → val
  | Vundef, v2 => v2
  | v1, Vundef => v1
  | Vint n1, Vint n2 => if Int.eq n1 n2 then Vint n1 else Vundef
  | Vlong n1, Vlong n2 => if Int64.eq n1 n2 then Vlong n1 else Vundef
  | _, _ => Vundef

@[rocq_alias bool_join]
def bool_join (b1 b2 : Bool) : Option Bool :=
  if b1 == b2 then some b1 else none

@[rocq_alias bool_join_angelic]
theorem bool_join_angelic (b1 b2 : Bool) (NOANGELIC : b1 = b2) :
    bool_join b1 b2 = some b1 := by
  subst b2
  simp [bool_join]

@[rocq_alias opt_join]
def opt_join {R : Type} (rjoin : R → R → Option R) : Option R → Option R → Option R
  | some r1, some r2 => rjoin r1 r2
  | none, some r2 => some r2
  | some r1, none => some r1
  | none, none => none

@[rocq_alias val_optjoin]
def val_optjoin (ov1 ov2 : Option val) : Option val :=
  opt_join (fun v1 v2 => some (val_join v1 v2)) ov1 ov2

@[rocq_alias psub_join]
def psub_join (m : mem) (v1 v2 : val) : val :=
  val_join
    (Val.psub (to_ptr_val m v1) (to_ptr_val m v2))
    (Val.psub (to_int_val m v1) (to_int_val m v2))

@[rocq_alias psubl_join]
def psubl_join (m : mem) (v1 v2 : val) : val :=
  val_join
    (Val.psubl (to_ptr_val m v1) (to_ptr_val m v2))
    (Val.psubl (to_int_val m v1) (to_int_val m v2))

@[rocq_alias bool_optjoin]
def bool_optjoin (ob1 ob2 : Option Bool) : Option Bool :=
  opt_join bool_join ob1 ob2

@[rocq_alias bool_optjoin_same_bool]
theorem bool_optjoin_same_bool (b : Bool) :
    bool_optjoin (some b) (some b) = some b := by
  simp [bool_optjoin, opt_join, bool_join]

@[rocq_alias bool_optjoin_angelic_vp]
theorem bool_optjoin_angelic_vp (vp : Bool) (ovi : Option Bool)
    (NOANGELIC : ovi = some vp ∨ ovi = none) :
    bool_optjoin (some vp) ovi = some vp := by
  rcases NOANGELIC with rfl | rfl
  · exact bool_optjoin_same_bool vp
  · rfl

@[rocq_alias bool_optjoin_angelic_vi]
theorem bool_optjoin_angelic_vi (vi : Bool) (ovp : Option Bool)
    (NOANGELIC : ovp = some vi ∨ ovp = none) :
    bool_optjoin ovp (some vi) = some vi := by
  rcases NOANGELIC with rfl | rfl
  · exact bool_optjoin_same_bool vi
  · rfl

@[rocq_alias cmpu_join]
def cmpu_join (m : mem) (c : comparison) (v1 v2 : val) : Option Bool :=
  bool_optjoin
    (Val.cmpu_bool (Mem.valid_pointer m) c (to_ptr_val m v1) (to_ptr_val m v2))
    (Val.cmpu_bool (Mem.valid_pointer m) c (to_int_val m v1) (to_int_val m v2))

@[rocq_alias cmplu_join]
def cmplu_join (m : mem) (c : comparison) (v1 v2 : val) : Option Bool :=
  bool_optjoin
    (Val.cmplu_bool (Mem.valid_pointer m) c (to_ptr_val m v1) (to_ptr_val m v2))
    (Val.cmplu_bool (Mem.valid_pointer m) c (to_int_val m v1) (to_int_val m v2))

@[rocq_alias cmpu_join_common]
def cmpu_join_common (m : mem) (c : comparison) : val → val → Option Bool
  | v1@(Vptr _ _), v2@(Vptr _ _)
  | v1@(Vint _), v2@(Vint _) => Val.cmpu_bool (Mem.valid_pointer m) c v1 v2
  | v1@(Vptr _ _), v2@(Vint n)
  | v1@(Vint n), v2@(Vptr _ _) =>
      if Int.eq n Int.zero then Val.cmpu_bool (Mem.valid_pointer m) c v1 v2
      else cmpu_join m c v1 v2
  | _, _ => none

@[rocq_alias cmplu_join_common]
def cmplu_join_common (m : mem) (c : comparison) : val → val → Option Bool
  | v1@(Vptr _ _), v2@(Vptr _ _)
  | v1@(Vlong _), v2@(Vlong _) => Val.cmplu_bool (Mem.valid_pointer m) c v1 v2
  | v1@(Vptr _ _), v2@(Vlong n)
  | v1@(Vlong n), v2@(Vptr _ _) =>
      if Int64.eq n Int64.zero then Val.cmplu_bool (Mem.valid_pointer m) c v1 v2
      else cmplu_join m c v1 v2
  | _, _ => none

@[rocq_alias lt_eq_cmpu]
theorem lt_eq_cmpu (ofs1 ofs2 : ptrofs) (i1 i2 : int)
    (c : comparison)
    (EQ : Ptrofs.eq ofs1 ofs2 = Int.eq i1 i2)
    (LT : Ptrofs.ltu ofs1 ofs2 = Int.ltu i1 i2) :
    Ptrofs.cmpu c ofs1 ofs2 = Int.cmpu c i1 i2 := by
  change wordEq ofs1 ofs2 = wordEq i1 i2 at EQ
  change wordLtu ofs1 ofs2 = wordLtu i1 i2 at LT
  have REV : wordLtu ofs2 ofs1 = wordLtu i2 i1 := by
    unfold wordEq at EQ
    unfold wordLtu at LT ⊢
    simp only [decide_eq_decide] at EQ LT ⊢
    omega
  cases c <;>
    simp only [Ptrofs.cmpu, Int.cmpu, wordCmpu]
  · exact EQ
  · exact congrArg Bool.not EQ
  · exact LT
  · exact congrArg Bool.not REV
  · exact REV
  · exact congrArg Bool.not LT

@[rocq_alias lt_eq_cmplu]
theorem lt_eq_cmplu (ofs1 ofs2 : ptrofs) (i1 i2 : int64)
    (c : comparison)
    (EQ : Ptrofs.eq ofs1 ofs2 = Int64.eq i1 i2)
    (LT : Ptrofs.ltu ofs1 ofs2 = Int64.ltu i1 i2) :
    Ptrofs.cmpu c ofs1 ofs2 = Int64.cmpu c i1 i2 := by
  change wordEq ofs1 ofs2 = wordEq i1 i2 at EQ
  change wordLtu ofs1 ofs2 = wordLtu i1 i2 at LT
  have REV : wordLtu ofs2 ofs1 = wordLtu i2 i1 := by
    unfold wordEq at EQ
    unfold wordLtu at LT ⊢
    simp only [decide_eq_decide] at EQ LT ⊢
    omega
  cases c <;>
    simp only [Ptrofs.cmpu, Int64.cmpu, wordCmpu]
  · exact EQ
  · exact congrArg Bool.not EQ
  · exact LT
  · exact congrArg Bool.not REV
  · exact REV
  · exact congrArg Bool.not LT

private theorem cmplu_ptrs_of_ptr2int
    (m : mem) (c : comparison) (b1 b2 : block) (ofs1 ofs2 : ptrofs)
    (z1 z2 : _root_.Int) (bp bi : Bool)
    (P2I1 : Mem.ptr2int b1 (Ptrofs.unsigned ofs1) m = some z1)
    (P2I2 : Mem.ptr2int b2 (Ptrofs.unsigned ofs2) m = some z2)
    (CMP1 : Val.cmplu_bool (Mem.valid_pointer m) c
      (Vptr b1 ofs1) (Vptr b2 ofs2) = some bp)
    (CMP2 : Val.cmplu_bool (Mem.valid_pointer m) c
      (Vlong (Int64.repr z1)) (Vlong (Int64.repr z2)) = some bi) :
    bp = bi := by
  by_cases BLOCK : b1 = b2
  · subst b2
    simp only [Val.cmplu_bool, Archi.ptr64, Bool.not_true,
      Bool.false_eq_true, if_false, if_pos] at CMP1 CMP2
    cases WVLD :
        Val.valWeakValidPtr (Mem.valid_pointer m) b1
            (Ptrofs.unsigned ofs1) &&
          Val.valWeakValidPtr (Mem.valid_pointer m) b1
            (Ptrofs.unsigned ofs2) with
    | false => simp [WVLD] at CMP1
    | true =>
        simp only [WVLD, if_true, Option.some.injEq] at CMP1
        have CMP2' : Int64.cmpu c (Int64.repr z1) (Int64.repr z2) = bi :=
          Option.some.inj CMP2
        rcases Bool.and_eq_true_iff.mp WVLD with ⟨WVLD1, WVLD2⟩
        change Mem.weak_valid_pointer m b1 (Ptrofs.unsigned ofs1) = true at WVLD1
        change Mem.weak_valid_pointer m b1 (Ptrofs.unsigned ofs2) = true at WVLD2
        rcases Mem.ptr2int_weak_valid' b1 (Ptrofs.unsigned ofs1) m z1
            P2I1 WVLD1 (Ptrofs.unsigned_range_2 ofs1) with
          ⟨caddr1, RANGE1, CONCRETE1, ADDRESS1⟩
        rcases Mem.ptr2int_weak_valid' b1 (Ptrofs.unsigned ofs2) m z2
            P2I2 WVLD2 (Ptrofs.unsigned_range_2 ofs2) with
          ⟨caddr2, RANGE2, CONCRETE2, ADDRESS2⟩
        have CADDR : caddr2 = caddr1 :=
          Option.some.inj (CONCRETE2.symm.trans CONCRETE1)
        subst caddr2
        cases RANGE1 with
        | in_range_intro LOWER1 UPPER1 =>
          cases RANGE2 with
          | in_range_intro LOWER2 UPPER2 =>
            have BIT : Archi.ptr64 = true := by simp [Archi.ptr64]
            have MODULUS : Ptrofs.modulus = Int64.modulus :=
              Ptrofs.modulus_eq64 BIT
            have ZRANGE1 : 0 ≤ z1 ∧ z1 ≤ Int64.max_unsigned := by
              change 0 ≤ z1 ∧ z1 ≤ Int64.modulus - 1
              rw [← MODULUS]
              omega
            have ZRANGE2 : 0 ≤ z2 ∧ z2 ≤ Int64.max_unsigned := by
              change 0 ≤ z2 ∧ z2 ≤ Int64.modulus - 1
              rw [← MODULUS]
              omega
            have EQ : Ptrofs.eq ofs1 ofs2 =
                Int64.eq (Int64.repr z1) (Int64.repr z2) := by
              change decide (Ptrofs.unsigned ofs1 = Ptrofs.unsigned ofs2) =
                decide (Int64.unsigned (Int64.repr z1) =
                  Int64.unsigned (Int64.repr z2))
              rw [Int64.unsigned_repr z1 ZRANGE1,
                Int64.unsigned_repr z2 ZRANGE2]
              simp only [decide_eq_decide]
              omega
            have LT : Ptrofs.ltu ofs1 ofs2 =
                Int64.ltu (Int64.repr z1) (Int64.repr z2) := by
              change decide (Ptrofs.unsigned ofs1 < Ptrofs.unsigned ofs2) =
                decide (Int64.unsigned (Int64.repr z1) <
                  Int64.unsigned (Int64.repr z2))
              rw [Int64.unsigned_repr z1 ZRANGE1,
                Int64.unsigned_repr z2 ZRANGE2]
              simp only [decide_eq_decide]
              omega
            calc
              bp = Ptrofs.cmpu c ofs1 ofs2 := CMP1.symm
              _ = Int64.cmpu c (Int64.repr z1) (Int64.repr z2) :=
                lt_eq_cmplu ofs1 ofs2 (Int64.repr z1)
                  (Int64.repr z2) c EQ LT
              _ = bi := CMP2'
  · simp only [Val.cmplu_bool, Archi.ptr64, Bool.not_true,
      Bool.false_eq_true, if_false, BLOCK] at CMP1 CMP2
    cases VLD : Mem.valid_pointer m b1 (Ptrofs.unsigned ofs1) &&
        Mem.valid_pointer m b2 (Ptrofs.unsigned ofs2) with
    | false => simp [VLD] at CMP1
    | true =>
        simp only [VLD, if_true] at CMP1
        have CMP2' : Int64.cmpu c (Int64.repr z1) (Int64.repr z2) = bi :=
          Option.some.inj CMP2
        rcases Bool.and_eq_true_iff.mp VLD with ⟨VLD1, VLD2⟩
        have WVLD1 := Mem.valid_pointer_implies m b1
          (Ptrofs.unsigned ofs1) VLD1
        have WVLD2 := Mem.valid_pointer_implies m b2
          (Ptrofs.unsigned ofs2) VLD2
        rcases Mem.ptr2int_weak_valid' b1 (Ptrofs.unsigned ofs1) m z1
            P2I1 WVLD1 (Ptrofs.unsigned_range_2 ofs1) with
          ⟨caddr1, RANGE1, CONCRETE1, ADDRESS1⟩
        rcases Mem.ptr2int_weak_valid' b2 (Ptrofs.unsigned ofs2) m z2
            P2I2 WVLD2 (Ptrofs.unsigned_range_2 ofs2) with
          ⟨caddr2, RANGE2, CONCRETE2, ADDRESS2⟩
        have INBLOCK1 := Mem.captured_valid_in_block m b1 caddr1 ofs1
          CONCRETE1 VLD1
        have INBLOCK2 := Mem.captured_valid_in_block m b2 caddr2 ofs2
          CONCRETE2 VLD2
        rw [← ADDRESS1] at INBLOCK1
        rw [← ADDRESS2] at INBLOCK2
        have ZNE : z1 ≠ z2 := by
          intro EQ
          have INBLOCK2' := INBLOCK2
          rw [← EQ] at INBLOCK2'
          exact BLOCK (m.no_concrete_overlap z1 b1 b2 INBLOCK1 INBLOCK2')
        cases RANGE1 with
        | in_range_intro LOWER1 UPPER1 =>
          cases RANGE2 with
          | in_range_intro LOWER2 UPPER2 =>
            have BIT : Archi.ptr64 = true := by simp [Archi.ptr64]
            have MODULUS : Ptrofs.modulus = Int64.modulus :=
              Ptrofs.modulus_eq64 BIT
            have ZRANGE1 : 0 ≤ z1 ∧ z1 ≤ Int64.max_unsigned := by
              change 0 ≤ z1 ∧ z1 ≤ Int64.modulus - 1
              rw [← MODULUS]
              omega
            have ZRANGE2 : 0 ≤ z2 ∧ z2 ≤ Int64.max_unsigned := by
              change 0 ≤ z2 ∧ z2 ≤ Int64.modulus - 1
              rw [← MODULUS]
              omega
            have REPRNE : Int64.repr z1 ≠ Int64.repr z2 := by
              intro EQ
              have UNSIGNED := congrArg Int64.unsigned EQ
              rw [Int64.unsigned_repr z1 ZRANGE1,
                Int64.unsigned_repr z2 ZRANGE2] at UNSIGNED
              exact ZNE UNSIGNED
            have INTEQ : Int64.eq (Int64.repr z1) (Int64.repr z2) = false := by
              unfold Int64.eq wordEq
              simp only [decide_eq_false_iff_not]
              intro EQ
              exact REPRNE (word_ext _ _ EQ)
            have WORDEQ : wordEq (Int64.repr z1) (Int64.repr z2) = false :=
              INTEQ
            cases c with
            | Ceq =>
                simp [Val.cmp_different_blocks, Int64.cmpu, wordCmpu,
                  WORDEQ] at CMP1 CMP2'
                exact CMP1.trans CMP2'.symm
            | Cne =>
                simp [Val.cmp_different_blocks, Int64.cmpu, wordCmpu,
                  WORDEQ] at CMP1 CMP2'
                exact CMP1.trans CMP2'.symm
            | Clt => simp [Val.cmp_different_blocks] at CMP1
            | Cle => simp [Val.cmp_different_blocks] at CMP1
            | Cgt => simp [Val.cmp_different_blocks] at CMP1
            | Cge => simp [Val.cmp_different_blocks] at CMP1

private theorem cmplu_null_ptr_of_ptr2int
    (m : mem) (c : comparison) (b : block) (ofs : ptrofs)
    (z : _root_.Int) (bp bi : Bool)
    (P2I : Mem.ptr2int b (Ptrofs.unsigned ofs) m = some z)
    (CMP1 : Val.cmplu_bool (Mem.valid_pointer m) c
      (Vlong Int64.zero) (Vptr b ofs) = some bp)
    (CMP2 : Val.cmplu_bool (Mem.valid_pointer m) c
      (Vlong Int64.zero) (Vlong (Int64.repr z)) = some bi) :
    bp = bi := by
  simp only [Val.cmplu_bool, Archi.ptr64, Bool.not_true,
    Bool.false_eq_true, if_false, Int64.eq_true, Bool.true_and] at CMP1 CMP2
  cases WVLD : Val.valWeakValidPtr (Mem.valid_pointer m) b
      (Ptrofs.unsigned ofs) with
  | false => simp [WVLD] at CMP1
  | true =>
      simp only [WVLD, if_true] at CMP1
      change Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) = true at WVLD
      have NONZERO := Mem.ptr2int_not_nullptr64 z m b
        (Ptrofs.unsigned ofs) (by simp [Archi.ptr64]) P2I WVLD
        (Ptrofs.unsigned_range_2 ofs)
      have EQZERO : Int64.eq Int64.zero (Int64.repr z) = false := by
        unfold Int64.eq wordEq at NONZERO ⊢
        simp only [decide_eq_false_iff_not] at NONZERO ⊢
        intro EQ
        exact NONZERO EQ.symm
      have WORDEQ : wordEq Int64.zero (Int64.repr z) = false := EQZERO
      have CMP2' : Int64.cmpu c Int64.zero (Int64.repr z) = bi :=
        Option.some.inj CMP2
      cases c with
      | Ceq =>
          simp [Val.cmp_different_blocks, Int64.cmpu, wordCmpu,
            WORDEQ] at CMP1 CMP2'
          exact CMP1.trans CMP2'.symm
      | Cne =>
          simp [Val.cmp_different_blocks, Int64.cmpu, wordCmpu,
            WORDEQ] at CMP1 CMP2'
          exact CMP1.trans CMP2'.symm
      | Clt => simp [Val.cmp_different_blocks] at CMP1
      | Cle => simp [Val.cmp_different_blocks] at CMP1
      | Cgt => simp [Val.cmp_different_blocks] at CMP1
      | Cge => simp [Val.cmp_different_blocks] at CMP1

private theorem cmplu_ptrs_of_to_int
    (m : mem) (c : comparison) (b1 b2 : block) (ofs1 ofs2 : ptrofs)
    (i1 i2 : int64) (bp bi : Bool)
    (TOINT1 : Mem.to_int (Vptr b1 ofs1) m = some (Vlong i1))
    (TOINT2 : Mem.to_int (Vptr b2 ofs2) m = some (Vlong i2))
    (CMP1 : Val.cmplu_bool (Mem.valid_pointer m) c
      (Vptr b1 ofs1) (Vptr b2 ofs2) = some bp)
    (CMP2 : Val.cmplu_bool (Mem.valid_pointer m) c
      (Vlong i1) (Vlong i2) = some bi) :
    bp = bi := by
  cases P2I1 : Mem.ptr2int b1 (Ptrofs.unsigned ofs1) m with
  | none => simp [Mem.to_int, Mem.ptr2int_v, P2I1] at TOINT1
  | some z1 =>
      have I1 : Int64.repr z1 = i1 := by
        simpa [Mem.to_int, Mem.ptr2int_v, P2I1, Archi.ptr64] using TOINT1
      subst i1
      cases P2I2 : Mem.ptr2int b2 (Ptrofs.unsigned ofs2) m with
      | none => simp [Mem.to_int, Mem.ptr2int_v, P2I2] at TOINT2
      | some z2 =>
          have I2 : Int64.repr z2 = i2 := by
            simpa [Mem.to_int, Mem.ptr2int_v, P2I2, Archi.ptr64] using TOINT2
          subst i2
          exact cmplu_ptrs_of_ptr2int m c b1 b2 ofs1 ofs2 z1 z2
            bp bi P2I1 P2I2 CMP1 CMP2

private theorem cmplu_null_ptr_of_to_int
    (m : mem) (c : comparison) (b : block) (ofs : ptrofs)
    (i : int64) (bp bi : Bool)
    (TOINT : Mem.to_int (Vptr b ofs) m = some (Vlong i))
    (CMP1 : Val.cmplu_bool (Mem.valid_pointer m) c
      (Vlong Int64.zero) (Vptr b ofs) = some bp)
    (CMP2 : Val.cmplu_bool (Mem.valid_pointer m) c
      (Vlong Int64.zero) (Vlong i) = some bi) :
    bp = bi := by
  cases P2I : Mem.ptr2int b (Ptrofs.unsigned ofs) m with
  | none => simp [Mem.to_int, Mem.ptr2int_v, P2I] at TOINT
  | some z =>
      have I : Int64.repr z = i := by
        simpa [Mem.to_int, Mem.ptr2int_v, P2I, Archi.ptr64] using TOINT
      subst i
      exact cmplu_null_ptr_of_ptr2int m c b ofs z bp bi P2I CMP1 CMP2

private theorem ptr_to_long_concrete (m : mem) (b : block) (ofs : ptrofs)
    (i : int64) (BIT : Archi.ptr64 = true)
    (TOINT : Mem.to_int (Vptr b ofs) m = some (Vlong i)) :
    ∃ caddr, PTree.get b m.mem_concrete = some caddr ∧
      i = Int64.repr (caddr + Ptrofs.unsigned ofs) := by
  unfold Mem.to_int Mem.ptr2int_v Mem.ptr2int at TOINT
  cases CONCRETE : PTree.get b m.mem_concrete with
  | none => simp [CONCRETE] at TOINT
  | some caddr =>
      simp only [CONCRETE, Option.map_some, BIT, if_true] at TOINT
      injection TOINT with HV
      injection HV with HI
      exact ⟨caddr, rfl, HI.symm⟩

private theorem psubl_captured_captured
    (caddr : _root_.Int) (ofs1 ofs2 : ptrofs)
    (BIT : Archi.ptr64 = true) :
    Ptrofs.to_int64 (Ptrofs.sub ofs1 ofs2) =
      Int64.sub (Int64.repr (caddr + Ptrofs.unsigned ofs1))
        (Int64.repr (caddr + Ptrofs.unsigned ofs2)) := by
  apply word_ext
  simp only [Ptrofs.to_int64, Ptrofs.sub, Ptrofs.unsigned,
    Int64.sub, Int64.repr, wordSub, wordRepr,
    wordModulus]
  simp only [Ptrofs.wordsize, BIT, if_pos]
  change ((((ofs1.intval - ofs2.intval) % (2 : _root_.Int) ^ 64) %
      (2 : _root_.Int) ^ 64)) =
    ((((caddr + ofs1.intval) % (2 : _root_.Int) ^ 64 -
      (caddr + ofs2.intval) % (2 : _root_.Int) ^ 64) %
      (2 : _root_.Int) ^ 64))
  rw [_root_.Int.emod_emod, _root_.Int.emod_sub_emod,
    _root_.Int.sub_emod_emod]
  omega

private theorem to_int_val_of_to_int (m : mem) (v w : val)
    (TOINT : Mem.to_int v m = some w) : to_int_val m v = w := by
  simp [to_int_val, option_to_val, TOINT]

private theorem denormalized_long_to_int_target
    (m m' : mem) (i : int64) (b : block) (z : _root_.Int)
    (CONCEXT : concrete_extends m m')
    (DENO : Mem.denormalize (Int64.unsigned i) m = some (b, z)) :
    Mem.to_int (Vptr b (Ptrofs.repr z)) m' = some (Vlong i) := by
  obtain ⟨caddr, VALID, CONCRETE, OFFSET, PERM, RANGE, ADDRESS⟩ :=
    Mem.denormalize_info (Int64.unsigned i) m b z DENO
  have CONCRETE' := CONCEXT.extended_concrete b caddr CONCRETE
  have UNSIGNED := Ptrofs.unsigned_repr z RANGE
  have ADDRESS_EQ : caddr + z = Int64.unsigned i := by omega
  unfold Mem.to_int Mem.ptr2int_v Mem.ptr2int
  simp [CONCRETE', Archi.ptr64, UNSIGNED, ADDRESS_EQ,
    Int64.repr_unsigned]

private theorem cmplu_longs_no_angelic
    (m : mem) (c : comparison) (i1 i2 : int64) (bp bi : Bool)
    (CMP1 : Val.cmplu_bool (Mem.valid_pointer m) c
      (to_ptr_val m (Vlong i1)) (to_ptr_val m (Vlong i2)) = some bp)
    (CMP2 : Val.cmplu_bool (Mem.valid_pointer m) c
      (to_int_val m (Vlong i1)) (to_int_val m (Vlong i2)) = some bi) :
    bp = bi := by
  cases NULL1 : Int64.eq i1 Int64.zero with
  | true =>
      have I1 : i1 = Int64.zero := Int64.same_if_eq i1 Int64.zero NULL1
      subst i1
      cases NULL2 : Int64.eq i2 Int64.zero with
      | true =>
          have I2 : i2 = Int64.zero :=
            Int64.same_if_eq i2 Int64.zero NULL2
          subst i2
          have CMP1' : Val.cmplu_bool (Mem.valid_pointer m) c
              (Vlong Int64.zero) (Vlong Int64.zero) = some bp := by
            simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
              Int64.eq_true, Vnullptr] using CMP1
          have CMP2' : Val.cmplu_bool (Mem.valid_pointer m) c
              (Vlong Int64.zero) (Vlong Int64.zero) = some bi := by
            simpa [to_int_val, option_to_val, Mem.to_int] using CMP2
          exact Option.some.inj (CMP1'.symm.trans CMP2')
      | false =>
          cases DENO2 : Mem.denormalize (Int64.unsigned i2) m with
          | none =>
              simp [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
                Int64.eq_true, NULL2, DENO2, Vnullptr,
                Val.cmplu_bool] at CMP1
          | some p2 =>
              rcases p2 with ⟨b2, ofs2⟩
              have TOINT2 : Mem.to_int
                  (Vptr b2 (Ptrofs.repr ofs2)) m = some (Vlong i2) :=
                denormalized_long_to_int_target m m i2 b2 ofs2
                  (concrete_ext_refl m) DENO2
              have CMP1' : Val.cmplu_bool (Mem.valid_pointer m) c
                  (Vlong Int64.zero) (Vptr b2 (Ptrofs.repr ofs2)) =
                    some bp := by
                simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
                  Int64.eq_true, NULL2, DENO2, Vnullptr] using CMP1
              have CMP2' : Val.cmplu_bool (Mem.valid_pointer m) c
                  (Vlong Int64.zero) (Vlong i2) = some bi := by
                simpa [to_int_val, option_to_val, Mem.to_int] using CMP2
              exact cmplu_null_ptr_of_to_int m c b2 (Ptrofs.repr ofs2)
                i2 bp bi TOINT2 CMP1' CMP2'
  | false =>
      cases NULL2 : Int64.eq i2 Int64.zero with
      | true =>
          have I2 : i2 = Int64.zero :=
            Int64.same_if_eq i2 Int64.zero NULL2
          subst i2
          cases DENO1 : Mem.denormalize (Int64.unsigned i1) m with
          | none =>
              simp [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
                NULL1, DENO1, Int64.eq_true, Vnullptr,
                Val.cmplu_bool] at CMP1
          | some p1 =>
              rcases p1 with ⟨b1, ofs1⟩
              have TOINT1 : Mem.to_int
                  (Vptr b1 (Ptrofs.repr ofs1)) m = some (Vlong i1) :=
                denormalized_long_to_int_target m m i1 b1 ofs1
                  (concrete_ext_refl m) DENO1
              have CMP1' : Val.cmplu_bool (Mem.valid_pointer m) c
                  (Vptr b1 (Ptrofs.repr ofs1)) (Vlong Int64.zero) =
                    some bp := by
                simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
                  NULL1, DENO1, Int64.eq_true, Vnullptr] using CMP1
              have CMP2' : Val.cmplu_bool (Mem.valid_pointer m) c
                  (Vlong i1) (Vlong Int64.zero) = some bi := by
                simpa [to_int_val, option_to_val, Mem.to_int] using CMP2
              have SWAP1 : Val.cmplu_bool (Mem.valid_pointer m)
                  (swap_comparison c) (Vlong Int64.zero)
                    (Vptr b1 (Ptrofs.repr ofs1)) = some bp := by
                rw [Val.swap_cmplu_bool]
                exact CMP1'
              have SWAP2 : Val.cmplu_bool (Mem.valid_pointer m)
                  (swap_comparison c) (Vlong Int64.zero) (Vlong i1) =
                    some bi := by
                rw [Val.swap_cmplu_bool]
                exact CMP2'
              exact cmplu_null_ptr_of_to_int m (swap_comparison c) b1
                (Ptrofs.repr ofs1) i1 bp bi TOINT1 SWAP1 SWAP2
      | false =>
          cases DENO1 : Mem.denormalize (Int64.unsigned i1) m with
          | none =>
              simp [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
                NULL1, DENO1, Val.cmplu_bool] at CMP1
          | some p1 =>
              rcases p1 with ⟨b1, ofs1⟩
              cases DENO2 : Mem.denormalize (Int64.unsigned i2) m with
              | none =>
                  simp [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
                    NULL1, NULL2, DENO1, DENO2,
                    Val.cmplu_bool] at CMP1
              | some p2 =>
                  rcases p2 with ⟨b2, ofs2⟩
                  have TOINT1 : Mem.to_int
                      (Vptr b1 (Ptrofs.repr ofs1)) m = some (Vlong i1) :=
                    denormalized_long_to_int_target m m i1 b1 ofs1
                      (concrete_ext_refl m) DENO1
                  have TOINT2 : Mem.to_int
                      (Vptr b2 (Ptrofs.repr ofs2)) m = some (Vlong i2) :=
                    denormalized_long_to_int_target m m i2 b2 ofs2
                      (concrete_ext_refl m) DENO2
                  have CMP1' : Val.cmplu_bool (Mem.valid_pointer m) c
                      (Vptr b1 (Ptrofs.repr ofs1))
                        (Vptr b2 (Ptrofs.repr ofs2)) = some bp := by
                    simpa [to_ptr_val, option_to_val, Mem.to_ptr,
                      Archi.ptr64, NULL1, NULL2, DENO1, DENO2] using CMP1
                  have CMP2' : Val.cmplu_bool (Mem.valid_pointer m) c
                      (Vlong i1) (Vlong i2) = some bi := by
                    simpa [to_int_val, option_to_val, Mem.to_int] using CMP2
                  exact cmplu_ptrs_of_to_int m c b1 b2
                    (Ptrofs.repr ofs1) (Ptrofs.repr ofs2) i1 i2 bp bi
                    TOINT1 TOINT2 CMP1' CMP2'

private theorem cmplu_long_ptr_no_angelic
    (m : mem) (c : comparison) (i : int64) (b : block) (ofs : ptrofs)
    (bp bi : Bool)
    (CMP1 : Val.cmplu_bool (Mem.valid_pointer m) c
      (to_ptr_val m (Vlong i)) (to_ptr_val m (Vptr b ofs)) = some bp)
    (CMP2 : Val.cmplu_bool (Mem.valid_pointer m) c
      (to_int_val m (Vlong i)) (to_int_val m (Vptr b ofs)) = some bi) :
    bp = bi := by
  cases P2I : Mem.ptr2int b (Ptrofs.unsigned ofs) m with
  | none =>
      simp [to_int_val, option_to_val, Mem.to_int, Mem.ptr2int_v,
        P2I, Val.cmplu_bool] at CMP2
  | some z =>
      have TOINT2 : Mem.to_int (Vptr b ofs) m =
          some (Vlong (Int64.repr z)) := by
        simp [Mem.to_int, Mem.ptr2int_v, P2I, Archi.ptr64]
      cases NULL : Int64.eq i Int64.zero with
      | true =>
          have HI : i = Int64.zero := Int64.same_if_eq i Int64.zero NULL
          subst i
          have CMP1' : Val.cmplu_bool (Mem.valid_pointer m) c
              (Vlong Int64.zero) (Vptr b ofs) = some bp := by
            simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
              Int64.eq_true, Vnullptr] using CMP1
          have CMP2' : Val.cmplu_bool (Mem.valid_pointer m) c
              (Vlong Int64.zero) (Vlong (Int64.repr z)) = some bi := by
            simpa [to_int_val, option_to_val, Mem.to_int, Mem.ptr2int_v,
              P2I, Archi.ptr64] using CMP2
          exact cmplu_null_ptr_of_ptr2int m c b ofs z bp bi
            P2I CMP1' CMP2'
      | false =>
          cases DENO : Mem.denormalize (Int64.unsigned i) m with
          | none =>
              simp [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
                NULL, DENO, Val.cmplu_bool] at CMP1
          | some p =>
              rcases p with ⟨b1, ofs1⟩
              have TOINT1 : Mem.to_int
                  (Vptr b1 (Ptrofs.repr ofs1)) m = some (Vlong i) :=
                denormalized_long_to_int_target m m i b1 ofs1
                  (concrete_ext_refl m) DENO
              have CMP1' : Val.cmplu_bool (Mem.valid_pointer m) c
                  (Vptr b1 (Ptrofs.repr ofs1)) (Vptr b ofs) = some bp := by
                simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
                  NULL, DENO] using CMP1
              have CMP2' : Val.cmplu_bool (Mem.valid_pointer m) c
                  (Vlong i) (Vlong (Int64.repr z)) = some bi := by
                simpa [to_int_val, option_to_val, Mem.to_int,
                  Mem.ptr2int_v, P2I, Archi.ptr64] using CMP2
              exact cmplu_ptrs_of_to_int m c b1 b
                (Ptrofs.repr ofs1) ofs i (Int64.repr z) bp bi
                TOINT1 TOINT2 CMP1' CMP2'

private theorem cmplu_ptr_long_no_angelic
    (m : mem) (c : comparison) (b : block) (ofs : ptrofs) (i : int64)
    (bp bi : Bool)
    (CMP1 : Val.cmplu_bool (Mem.valid_pointer m) c
      (to_ptr_val m (Vptr b ofs)) (to_ptr_val m (Vlong i)) = some bp)
    (CMP2 : Val.cmplu_bool (Mem.valid_pointer m) c
      (to_int_val m (Vptr b ofs)) (to_int_val m (Vlong i)) = some bi) :
    bp = bi := by
  have SWAP1 : Val.cmplu_bool (Mem.valid_pointer m) (swap_comparison c)
      (to_ptr_val m (Vlong i)) (to_ptr_val m (Vptr b ofs)) = some bp := by
    rw [Val.swap_cmplu_bool]
    exact CMP1
  have SWAP2 : Val.cmplu_bool (Mem.valid_pointer m) (swap_comparison c)
      (to_int_val m (Vlong i)) (to_int_val m (Vptr b ofs)) = some bi := by
    rw [Val.swap_cmplu_bool]
    exact CMP2
  exact cmplu_long_ptr_no_angelic m (swap_comparison c) i b ofs
    bp bi SWAP1 SWAP2

private theorem cmplu_ptrs_no_angelic
    (m : mem) (c : comparison) (b1 b2 : block) (ofs1 ofs2 : ptrofs)
    (bp bi : Bool)
    (CMP1 : Val.cmplu_bool (Mem.valid_pointer m) c
      (to_ptr_val m (Vptr b1 ofs1)) (to_ptr_val m (Vptr b2 ofs2)) = some bp)
    (CMP2 : Val.cmplu_bool (Mem.valid_pointer m) c
      (to_int_val m (Vptr b1 ofs1)) (to_int_val m (Vptr b2 ofs2)) = some bi) :
    bp = bi := by
  cases P2I1 : Mem.ptr2int b1 (Ptrofs.unsigned ofs1) m with
  | none =>
      simp [to_int_val, option_to_val, Mem.to_int, Mem.ptr2int_v,
        P2I1, Val.cmplu_bool] at CMP2
  | some z1 =>
      cases P2I2 : Mem.ptr2int b2 (Ptrofs.unsigned ofs2) m with
      | none =>
          simp [to_int_val, option_to_val, Mem.to_int, Mem.ptr2int_v,
            P2I1, P2I2, Archi.ptr64, Val.cmplu_bool] at CMP2
      | some z2 =>
          have CMP1' : Val.cmplu_bool (Mem.valid_pointer m) c
              (Vptr b1 ofs1) (Vptr b2 ofs2) = some bp := by
            simpa [to_ptr_val, option_to_val, Mem.to_ptr] using CMP1
          have CMP2' : Val.cmplu_bool (Mem.valid_pointer m) c
              (Vlong (Int64.repr z1)) (Vlong (Int64.repr z2)) =
                some bi := by
            simpa [to_int_val, option_to_val, Mem.to_int, Mem.ptr2int_v,
              P2I1, P2I2, Archi.ptr64] using CMP2
          exact cmplu_ptrs_of_ptr2int m c b1 b2 ofs1 ofs2 z1 z2
            bp bi P2I1 P2I2 CMP1' CMP2'

private theorem psubl_ptrs_captured_no_angelic
    (m : mem) (b1 b2 : block) (ofs1 ofs2 : ptrofs)
    (i1 i2 : int64) (vp vi : val)
    (TOINT1 : Mem.to_int (Vptr b1 ofs1) m = some (Vlong i1))
    (TOINT2 : Mem.to_int (Vptr b2 ofs2) m = some (Vlong i2))
    (PSUBP : Val.psubl (Vptr b1 ofs1) (Vptr b2 ofs2) = vp)
    (PSUBI : Val.psubl (Vlong i1) (Vlong i2) = vi) :
    vp = Vundef ∨ vi = Vundef ∨ vi = vp := by
  by_cases BLOCK : b1 = b2
  · subst b2
    obtain ⟨caddr1, CONCRETE1, HI1⟩ :=
      ptr_to_long_concrete m b1 ofs1 i1 (by simp [Archi.ptr64]) TOINT1
    obtain ⟨caddr2, CONCRETE2, HI2⟩ :=
      ptr_to_long_concrete m b1 ofs2 i2 (by simp [Archi.ptr64]) TOINT2
    have CADDR : caddr2 = caddr1 :=
      Option.some.inj (CONCRETE2.symm.trans CONCRETE1)
    subst caddr2
    subst i1
    subst i2
    have EQ := psubl_captured_captured caddr1 ofs1 ofs2
      (by simp [Archi.ptr64])
    have HVP : vp = Vlong
        (Ptrofs.to_int64 (Ptrofs.sub ofs1 ofs2)) := by
      simpa [Val.psubl, Archi.ptr64] using PSUBP.symm
    have HVI : vi = Vlong
        (Int64.sub (Int64.repr (caddr1 + Ptrofs.unsigned ofs1))
          (Int64.repr (caddr1 + Ptrofs.unsigned ofs2))) := by
      simpa [Val.psubl, Archi.ptr64] using PSUBI.symm
    right
    right
    rw [HVI, HVP]
    exact congrArg Vlong EQ.symm
  · left
    simpa [Val.psubl, Archi.ptr64, BLOCK] using PSUBP.symm

private theorem psubl_original_ptrs_no_angelic
    (m : mem) (b1 b2 : block) (ofs1 ofs2 : ptrofs) (vp vi : val)
    (PSUBP : Val.psubl
      (to_ptr_val m (Vptr b1 ofs1)) (to_ptr_val m (Vptr b2 ofs2)) = vp)
    (PSUBI : Val.psubl
      (to_int_val m (Vptr b1 ofs1)) (to_int_val m (Vptr b2 ofs2)) = vi) :
    vp = Vundef ∨ vi = Vundef ∨ vi = vp := by
  cases P2I1 : Mem.ptr2int b1 (Ptrofs.unsigned ofs1) m with
  | none =>
      right
      left
      simpa [to_int_val, option_to_val, Mem.to_int, Mem.ptr2int_v,
        P2I1, Val.psubl] using PSUBI.symm
  | some z1 =>
      cases P2I2 : Mem.ptr2int b2 (Ptrofs.unsigned ofs2) m with
      | none =>
          right
          left
          simpa [to_int_val, option_to_val, Mem.to_int, Mem.ptr2int_v,
            P2I1, P2I2, Archi.ptr64, Val.psubl] using PSUBI.symm
      | some z2 =>
          have TOINT1 : Mem.to_int (Vptr b1 ofs1) m =
              some (Vlong (Int64.repr z1)) := by
            simp [Mem.to_int, Mem.ptr2int_v, P2I1, Archi.ptr64]
          have TOINT2 : Mem.to_int (Vptr b2 ofs2) m =
              some (Vlong (Int64.repr z2)) := by
            simp [Mem.to_int, Mem.ptr2int_v, P2I2, Archi.ptr64]
          apply psubl_ptrs_captured_no_angelic m b1 b2 ofs1 ofs2
            (Int64.repr z1) (Int64.repr z2) vp vi TOINT1 TOINT2
          · simpa [to_ptr_val, option_to_val, Mem.to_ptr] using PSUBP
          · rw [to_int_val_of_to_int m (Vptr b1 ofs1)
                (Vlong (Int64.repr z1)) TOINT1,
              to_int_val_of_to_int m (Vptr b2 ofs2)
                (Vlong (Int64.repr z2)) TOINT2] at PSUBI
            exact PSUBI

private theorem psubl_long_ptr_no_angelic
    (m : mem) (i : int64) (b : block) (ofs : ptrofs) (vp vi : val)
    (PSUBP : Val.psubl
      (to_ptr_val m (Vlong i)) (to_ptr_val m (Vptr b ofs)) = vp)
    (PSUBI : Val.psubl
      (to_int_val m (Vlong i)) (to_int_val m (Vptr b ofs)) = vi) :
    vp = Vundef ∨ vi = Vundef ∨ vi = vp := by
  cases NULL : Int64.eq i Int64.zero with
  | true =>
      left
      have HI : i = Int64.zero := Int64.same_if_eq i Int64.zero NULL
      simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
        HI, Int64.eq_true, Vnullptr, Val.psubl] using PSUBP.symm
  | false =>
      cases DENO : Mem.denormalize (Int64.unsigned i) m with
      | none =>
          left
          simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
            NULL, DENO, Val.psubl] using PSUBP.symm
      | some p =>
          rcases p with ⟨b1, ofs1⟩
          cases P2I : Mem.ptr2int b (Ptrofs.unsigned ofs) m with
          | none =>
              right
              left
              simpa [to_int_val, option_to_val, Mem.to_int, Mem.ptr2int_v,
                P2I, Val.psubl] using PSUBI.symm
          | some z =>
              have TOINT1 : Mem.to_int
                  (Vptr b1 (Ptrofs.repr ofs1)) m = some (Vlong i) :=
                denormalized_long_to_int_target m m i b1 ofs1
                  (concrete_ext_refl m) DENO
              have TOINT2 : Mem.to_int (Vptr b ofs) m =
                  some (Vlong (Int64.repr z)) := by
                simp [Mem.to_int, Mem.ptr2int_v, P2I, Archi.ptr64]
              apply psubl_ptrs_captured_no_angelic m b1 b
                (Ptrofs.repr ofs1) ofs i (Int64.repr z) vp vi
                TOINT1 TOINT2
              · simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
                  NULL, DENO] using PSUBP
              · rw [to_int_val_of_to_int m (Vptr b ofs)
                  (Vlong (Int64.repr z)) TOINT2] at PSUBI
                exact PSUBI

private theorem psubl_ptr_long_no_angelic
    (m : mem) (b : block) (ofs : ptrofs) (i : int64) (vp vi : val)
    (PSUBP : Val.psubl
      (to_ptr_val m (Vptr b ofs)) (to_ptr_val m (Vlong i)) = vp)
    (PSUBI : Val.psubl
      (to_int_val m (Vptr b ofs)) (to_int_val m (Vlong i)) = vi) :
    vp = Vundef ∨ vi = Vundef ∨ vi = vp := by
  cases NULL : Int64.eq i Int64.zero with
  | true =>
      left
      have HI : i = Int64.zero := Int64.same_if_eq i Int64.zero NULL
      simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
        HI, Int64.eq_true, Vnullptr, Val.psubl] using PSUBP.symm
  | false =>
      cases DENO : Mem.denormalize (Int64.unsigned i) m with
      | none =>
          left
          simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
            NULL, DENO, Val.psubl] using PSUBP.symm
      | some p =>
          rcases p with ⟨b2, ofs2⟩
          cases P2I : Mem.ptr2int b (Ptrofs.unsigned ofs) m with
          | none =>
              right
              left
              simpa [to_int_val, option_to_val, Mem.to_int, Mem.ptr2int_v,
                P2I, Val.psubl] using PSUBI.symm
          | some z =>
              have TOINT1 : Mem.to_int (Vptr b ofs) m =
                  some (Vlong (Int64.repr z)) := by
                simp [Mem.to_int, Mem.ptr2int_v, P2I, Archi.ptr64]
              have TOINT2 : Mem.to_int
                  (Vptr b2 (Ptrofs.repr ofs2)) m = some (Vlong i) :=
                denormalized_long_to_int_target m m i b2 ofs2
                  (concrete_ext_refl m) DENO
              apply psubl_ptrs_captured_no_angelic m b b2 ofs
                (Ptrofs.repr ofs2) (Int64.repr z) i vp vi
                TOINT1 TOINT2
              · simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
                  NULL, DENO] using PSUBP
              · rw [to_int_val_of_to_int m (Vptr b ofs)
                  (Vlong (Int64.repr z)) TOINT1] at PSUBI
                exact PSUBI

private theorem psubl_longs_no_angelic
    (m : mem) (i1 i2 : int64) (vp vi : val)
    (PSUBP : Val.psubl
      (to_ptr_val m (Vlong i1)) (to_ptr_val m (Vlong i2)) = vp)
    (PSUBI : Val.psubl
      (to_int_val m (Vlong i1)) (to_int_val m (Vlong i2)) = vi) :
    vp = Vundef ∨ vi = Vundef ∨ vi = vp := by
  cases NULL1 : Int64.eq i1 Int64.zero with
  | true =>
      have HI1 : i1 = Int64.zero :=
        Int64.same_if_eq i1 Int64.zero NULL1
      cases NULL2 : Int64.eq i2 Int64.zero with
      | true =>
          have HI2 : i2 = Int64.zero :=
            Int64.same_if_eq i2 Int64.zero NULL2
          subst i1
          subst i2
          right
          right
          have HVP : vp = Vlong (Int64.sub Int64.zero Int64.zero) := by
            simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
              Int64.eq_true, Vnullptr, Val.psubl] using PSUBP.symm
          have HVI : vi = Vlong (Int64.sub Int64.zero Int64.zero) := by
            simpa [to_int_val, option_to_val, Mem.to_int, Archi.ptr64,
              Val.psubl] using PSUBI.symm
          exact HVI.trans HVP.symm
      | false =>
          left
          cases DENO2 : Mem.denormalize (Int64.unsigned i2) m with
          | none =>
              simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
                HI1, Int64.eq_true, NULL2, DENO2, Vnullptr,
                Val.psubl] using PSUBP.symm
          | some p =>
              rcases p with ⟨b2, ofs2⟩
              simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
                HI1, Int64.eq_true, NULL2, DENO2, Vnullptr,
                Val.psubl] using PSUBP.symm
  | false =>
      cases NULL2 : Int64.eq i2 Int64.zero with
      | true =>
          left
          have HI2 : i2 = Int64.zero :=
            Int64.same_if_eq i2 Int64.zero NULL2
          cases DENO1 : Mem.denormalize (Int64.unsigned i1) m with
          | none =>
              simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
                HI2, Int64.eq_true, NULL1, DENO1, Vnullptr,
                Val.psubl] using PSUBP.symm
          | some p =>
              rcases p with ⟨b1, ofs1⟩
              simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
                HI2, Int64.eq_true, NULL1, DENO1, Vnullptr,
                Val.psubl] using PSUBP.symm
      | false =>
          cases DENO1 : Mem.denormalize (Int64.unsigned i1) m with
          | none =>
              left
              simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
                NULL1, DENO1, Val.psubl] using PSUBP.symm
          | some p1 =>
              rcases p1 with ⟨b1, ofs1⟩
              cases DENO2 : Mem.denormalize (Int64.unsigned i2) m with
              | none =>
                  left
                  simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
                    NULL1, NULL2, DENO1, DENO2, Val.psubl] using PSUBP.symm
              | some p2 =>
                  rcases p2 with ⟨b2, ofs2⟩
                  have TOINT1 : Mem.to_int
                      (Vptr b1 (Ptrofs.repr ofs1)) m = some (Vlong i1) :=
                    denormalized_long_to_int_target m m i1 b1 ofs1
                      (concrete_ext_refl m) DENO1
                  have TOINT2 : Mem.to_int
                      (Vptr b2 (Ptrofs.repr ofs2)) m = some (Vlong i2) :=
                    denormalized_long_to_int_target m m i2 b2 ofs2
                      (concrete_ext_refl m) DENO2
                  apply psubl_ptrs_captured_no_angelic m b1 b2
                    (Ptrofs.repr ofs1) (Ptrofs.repr ofs2)
                    i1 i2 vp vi TOINT1 TOINT2
                  · simpa [to_ptr_val, option_to_val, Mem.to_ptr,
                      Archi.ptr64, NULL1, NULL2, DENO1, DENO2] using PSUBP
                  · exact PSUBI

@[rocq_alias psubl_wrapper_no_angelic]
theorem psubl_wrapper_no_angelic (m : mem) (v1 v2 vp vi : val)
    (SUB1 : Val.psubl (to_ptr_val m v1) (to_ptr_val m v2) = vp)
    (SUB2 : Val.psubl (to_int_val m v1) (to_int_val m v2) = vi) :
    vp = Vundef ∨ vi = Vundef ∨ vi = vp := by
  cases v1 with
  | Vlong i1 =>
      cases v2 with
      | Vlong i2 =>
          exact psubl_longs_no_angelic m i1 i2 vp vi SUB1 SUB2
      | Vptr b2 ofs2 =>
          exact psubl_long_ptr_no_angelic m i1 b2 ofs2 vp vi SUB1 SUB2
      | Vundef =>
          left
          simpa [to_ptr_val, option_to_val, Mem.to_ptr,
            Val.psubl] using SUB1.symm
      | Vint i2 =>
          left
          simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
            Val.psubl] using SUB1.symm
      | Vfloat f2 =>
          left
          simpa [to_ptr_val, option_to_val, Mem.to_ptr,
            Val.psubl] using SUB1.symm
      | Vsingle f2 =>
          left
          simpa [to_ptr_val, option_to_val, Mem.to_ptr,
            Val.psubl] using SUB1.symm
  | Vptr b1 ofs1 =>
      cases v2 with
      | Vlong i2 =>
          exact psubl_ptr_long_no_angelic m b1 ofs1 i2 vp vi SUB1 SUB2
      | Vptr b2 ofs2 =>
          exact psubl_original_ptrs_no_angelic m b1 b2 ofs1 ofs2
            vp vi SUB1 SUB2
      | Vundef =>
          left
          simpa [to_ptr_val, option_to_val, Mem.to_ptr,
            Val.psubl] using SUB1.symm
      | Vint i2 =>
          left
          simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
            Val.psubl] using SUB1.symm
      | Vfloat f2 =>
          left
          simpa [to_ptr_val, option_to_val, Mem.to_ptr,
            Val.psubl] using SUB1.symm
      | Vsingle f2 =>
          left
          simpa [to_ptr_val, option_to_val, Mem.to_ptr,
            Val.psubl] using SUB1.symm
  | Vundef =>
      left
      simpa [to_ptr_val, option_to_val, Mem.to_ptr,
        Val.psubl] using SUB1.symm
  | Vint i1 =>
      left
      simpa [to_ptr_val, option_to_val, Mem.to_ptr, Archi.ptr64,
        Val.psubl] using SUB1.symm
  | Vfloat f1 =>
      left
      simpa [to_ptr_val, option_to_val, Mem.to_ptr,
        Val.psubl] using SUB1.symm
  | Vsingle f1 =>
      left
      simpa [to_ptr_val, option_to_val, Mem.to_ptr,
        Val.psubl] using SUB1.symm

@[rocq_alias psub_wrapper_no_angelic]
theorem psub_wrapper_no_angelic (m : mem) (v1 v2 vp vi : val)
    (SUB1 : Val.psub (to_ptr_val m v1) (to_ptr_val m v2) = vp)
    (SUB2 : Val.psub (to_int_val m v1) (to_int_val m v2) = vi) :
    vp = Vundef ∨ vi = Vundef ∨ vi = vp := by
  cases BIT : Archi.ptr64
  · cases v1 with
    | Vundef =>
        right
        left
        simpa [to_int_val, Val.psub] using! SUB2.symm
    | Vint i1 =>
        cases v2 with
        | Vundef =>
            right
            left
            simpa [to_int_val, Val.psub] using! SUB2.symm
        | Vint i2 =>
            subst vp
            subst vi
            unfold to_ptr_val to_int_val
            simp only [Mem.to_int, option_to_val]
            unfold Mem.to_ptr
            simp only [BIT, Bool.not_false, Bool.false_eq_true, if_false,
              Val.psub]
            simp only [if_true]
            cases NULL1 : Int.eq i1 Int.zero
            · cases NULL2 : Int.eq i2 Int.zero
              · cases DENO1 : Mem.denormalize (Int.unsigned i1) m with
                | none => exact Or.inl rfl
                | some p1 =>
                    rcases p1 with ⟨b1, ofs1⟩
                    cases DENO2 : Mem.denormalize (Int.unsigned i2) m with
                    | none => exact Or.inl rfl
                    | some p2 =>
                        rcases p2 with ⟨b2, ofs2⟩
                        by_cases HB : b1 = b2
                        · subst b2
                          right
                          right
                          simp only [Bool.false_eq_true, if_false,
                            Option.map_some, option_to_val, Val.psub, BIT,
                            if_pos]
                          congr 1
                          rcases Mem.denormalize_info (Int.unsigned i1) m b1 ofs1
                              DENO1 with
                            ⟨caddr1, _, CONC1, HOFS1, _, _, _⟩
                          rcases Mem.denormalize_info (Int.unsigned i2) m b1 ofs2
                              DENO2 with
                            ⟨caddr2, _, CONC2, HOFS2, _, _, _⟩
                          have HCADDR : caddr1 = caddr2 :=
                            Option.some.inj (CONC1.symm.trans CONC2)
                          subst caddr2
                          rw [HOFS1, HOFS2]
                          symm
                          apply Ptrofs.agree32_to_int_eq
                          unfold Ptrofs.agree32 Ptrofs.unsigned
                            Ptrofs.intval Int.unsigned Int.intval
                          unfold Ptrofs.sub Ptrofs.repr Int.sub wordSub
                          simp only [wordRepr]
                          simp [Ptrofs.wordsize, BIT]
                        · left
                          simp [HB]
              · have HI2 : i2 = Int.zero := Int.same_if_eq _ _ NULL2
                subst i2
                cases DENO1 : Mem.denormalize (Int.unsigned i1) m <;>
                  simp [NULL1, DENO1, Vnullptr, BIT]
            · have HI1 : i1 = Int.zero := Int.same_if_eq _ _ NULL1
              subst i1
              cases NULL2 : Int.eq i2 Int.zero
              · cases DENO2 : Mem.denormalize (Int.unsigned i2) m <;>
                  simp [NULL2, DENO2, Vnullptr, BIT]
              · have HI2 : i2 = Int.zero := Int.same_if_eq _ _ NULL2
                subst i2
                simp [Vnullptr, BIT]
        | Vlong i2 =>
            right
            left
            simpa [to_int_val, Val.psub] using! SUB2.symm
        | Vfloat f2 =>
            right
            left
            simpa [to_int_val, Val.psub] using! SUB2.symm
        | Vsingle f2 =>
            right
            left
            simpa [to_int_val, Val.psub] using! SUB2.symm
        | Vptr b2 ofs2 =>
            subst vp
            subst vi
            unfold to_ptr_val to_int_val
            simp only [Mem.to_int, option_to_val]
            unfold Mem.to_ptr
            simp only [BIT, Bool.not_false, Bool.false_eq_true, if_false,
              Val.psub]
            simp only [if_true]
            cases NULL : Int.eq i1 Int.zero
            · cases DENO : Mem.denormalize (Int.unsigned i1) m with
              | none => exact Or.inl rfl
              | some p =>
                  rcases p with ⟨b0, ofs0⟩
                  by_cases HB : b0 = b2
                  · subst b0
                    cases P2I : Mem.ptr2int b2 (Ptrofs.unsigned ofs2) m with
                    | none =>
                        right
                        left
                        simp [Mem.ptr2int_v, P2I, BIT]
                    | some addr =>
                        right
                        right
                        simp only [Bool.false_eq_true, if_false,
                          Option.map_some, option_to_val, Mem.ptr2int_v,
                          P2I, BIT, if_pos, Val.psub]
                        congr 1
                        rcases Mem.denormalize_info (Int.unsigned i1) m b2 ofs0
                            DENO with
                          ⟨caddr, _, CONC, HOFS, _, _, _⟩
                        unfold Mem.ptr2int at P2I
                        rw [CONC] at P2I
                        simp only [Option.map_some, Option.some.injEq] at P2I
                        subst addr
                        rw [HOFS]
                        symm
                        apply Ptrofs.agree32_to_int_eq
                        unfold Ptrofs.agree32 Ptrofs.unsigned
                          Ptrofs.intval Int.unsigned Int.intval
                        unfold Ptrofs.sub Ptrofs.repr Int.sub Int.repr
                          wordSub
                        simp only [wordRepr]
                        simp [Ptrofs.wordsize, BIT]
                        congr 1
                        omega
                  · left
                    simp [HB]
            · have HI1 : i1 = Int.zero := Int.same_if_eq _ _ NULL
              subst i1
              simp [Vnullptr, BIT]
    | Vlong i1 =>
        right
        left
        rw [← SUB2]
        cases to_int_val m v2 <;> rfl
    | Vfloat f1 =>
        right
        left
        simpa [to_int_val, Val.psub] using! SUB2.symm
    | Vsingle f1 =>
        right
        left
        simpa [to_int_val, Val.psub] using! SUB2.symm
    | Vptr b1 ofs1 =>
        cases v2 with
        | Vundef =>
            right
            left
            rw [← SUB2]
            cases H : to_int_val m (Vptr b1 ofs1) <;> rfl
        | Vint i2 =>
            subst vp
            subst vi
            unfold to_ptr_val to_int_val
            simp only [Mem.to_int, option_to_val]
            unfold Mem.to_ptr
            simp only [BIT, Bool.not_false, Bool.false_eq_true, if_false,
              Val.psub]
            simp only [if_true]
            cases NULL : Int.eq i2 Int.zero
            · cases DENO : Mem.denormalize (Int.unsigned i2) m with
              | none => exact Or.inl rfl
              | some p =>
                  rcases p with ⟨b0, ofs0⟩
                  by_cases HB : b1 = b0
                  · subst b0
                    cases P2I : Mem.ptr2int b1 (Ptrofs.unsigned ofs1) m with
                    | none =>
                        right
                        left
                        simp [Mem.ptr2int_v, P2I, BIT]
                    | some addr =>
                        right
                        right
                        simp only [Bool.false_eq_true, if_false,
                          Option.map_some, option_to_val, Mem.ptr2int_v,
                          P2I, BIT, if_pos, Val.psub]
                        congr 1
                        rcases Mem.denormalize_info (Int.unsigned i2) m b1 ofs0
                            DENO with
                          ⟨caddr, _, CONC, HOFS, _, _, _⟩
                        unfold Mem.ptr2int at P2I
                        rw [CONC] at P2I
                        simp only [Option.map_some, Option.some.injEq] at P2I
                        subst addr
                        rw [HOFS]
                        symm
                        apply Ptrofs.agree32_to_int_eq
                        unfold Ptrofs.agree32 Ptrofs.unsigned
                          Ptrofs.intval Int.unsigned Int.intval
                        unfold Ptrofs.sub Ptrofs.repr Int.sub Int.repr
                          wordSub
                        simp only [wordRepr]
                        simp [Ptrofs.wordsize, BIT]
                        congr 1
                        omega
                  · left
                    simp [HB]
            · have HI2 : i2 = Int.zero := Int.same_if_eq _ _ NULL
              subst i2
              simp [Vnullptr, BIT]
        | Vlong i2 =>
            right
            left
            rw [← SUB2]
            cases H : to_int_val m (Vptr b1 ofs1) <;> rfl
        | Vfloat f2 =>
            right
            left
            rw [← SUB2]
            cases H : to_int_val m (Vptr b1 ofs1) <;> rfl
        | Vsingle f2 =>
            right
            left
            rw [← SUB2]
            cases H : to_int_val m (Vptr b1 ofs1) <;> rfl
        | Vptr b2 ofs2 =>
            subst vp
            subst vi
            by_cases HB : b1 = b2
            · subst b2
              cases P2I1 : Mem.ptr2int b1 (Ptrofs.unsigned ofs1) m with
              | none =>
                  right
                  left
                  simp only [to_int_val, Mem.to_int, Mem.ptr2int_v,
                    P2I1, option_to_val, Val.psub]
              | some addr1 =>
                  cases P2I2 : Mem.ptr2int b1 (Ptrofs.unsigned ofs2) m with
                  | none =>
                      right
                      left
                      simp only [to_int_val, Mem.to_int, Mem.ptr2int_v,
                        P2I1, P2I2, option_to_val, BIT,
                        Bool.false_eq_true, if_false, Val.psub]
                  | some addr2 =>
                      unfold Mem.ptr2int at P2I1 P2I2
                      cases CONC : PTree.get b1 m.mem_concrete with
                      | none => simp [CONC] at P2I1
                      | some caddr =>
                          simp only [CONC, Option.map_some,
                            Option.some.injEq] at P2I1 P2I2
                          subst addr1
                          subst addr2
                          right
                          right
                          simp only [to_ptr_val, Mem.to_ptr, option_to_val,
                            to_int_val, Mem.to_int, Mem.ptr2int_v,
                            Mem.ptr2int, CONC, Option.map_some, BIT,
                            Bool.false_eq_true, if_false, if_pos,
                            Val.psub]
                          congr 1
                          symm
                          apply Ptrofs.agree32_to_int_eq
                          unfold Ptrofs.agree32 Ptrofs.unsigned
                            Ptrofs.intval Int.unsigned Int.intval
                          unfold Ptrofs.sub Int.sub Int.repr wordSub
                          simp only [wordRepr]
                          simp [Ptrofs.wordsize, BIT]
            · left
              simp only [to_ptr_val, Mem.to_ptr, option_to_val,
                Val.psub, BIT, Bool.false_eq_true, if_false, HB]
  · left
    rw [← SUB1]
    cases to_ptr_val m v1 <;> cases to_ptr_val m v2 <;>
      simp [Val.psub, BIT]

@[rocq_alias cmpu_no_angelic]
theorem cmpu_no_angelic (m : mem) (c : comparison) (v1 v2 : val)
    (bp bi : Bool)
    (CMP1 : Val.cmpu_bool (Mem.valid_pointer m) c
      (to_ptr_val m v1) (to_ptr_val m v2) = some bp)
    (CMP2 : Val.cmpu_bool (Mem.valid_pointer m) c
      (to_int_val m v1) (to_int_val m v2) = some bi) :
    bp = bi := by
  have NOTINT1 : ∀ i, to_ptr_val m v1 ≠ Vint i := by
    intro i EQ
    rcases to_ptr_val_ptr_or_undef m v1 (Vint i) EQ with
      H | ⟨b, ofs, H | H⟩
    · contradiction
    · contradiction
    · simp [Vnullptr, Archi.ptr64] at H
  have NOTINT2 : ∀ i, to_ptr_val m v2 ≠ Vint i := by
    intro i EQ
    rcases to_ptr_val_ptr_or_undef m v2 (Vint i) EQ with
      H | ⟨b, ofs, H | H⟩
    · contradiction
    · contradiction
    · simp [Vnullptr, Archi.ptr64] at H
  cases TOPTR1 : to_ptr_val m v1 <;>
    cases TOPTR2 : to_ptr_val m v2 <;>
    simp_all [Val.cmpu_bool, Archi.ptr64]

@[rocq_alias cmplu_no_angelic]
theorem cmplu_no_angelic (m : mem) (c : comparison) (v1 v2 : val)
    (bp bi : Bool)
    (CMP1 : Val.cmplu_bool (Mem.valid_pointer m) c
      (to_ptr_val m v1) (to_ptr_val m v2) = some bp)
    (CMP2 : Val.cmplu_bool (Mem.valid_pointer m) c
      (to_int_val m v1) (to_int_val m v2) = some bi) :
    bp = bi := by
  cases v1 with
  | Vundef =>
      simp [to_int_val, option_to_val, Mem.to_int,
        Val.cmplu_bool] at CMP2
  | Vint i1 =>
      simp [to_int_val, option_to_val, Mem.to_int,
        Val.cmplu_bool] at CMP2
  | Vfloat f1 =>
      simp [to_int_val, option_to_val, Mem.to_int,
        Val.cmplu_bool] at CMP2
  | Vsingle f1 =>
      simp [to_int_val, option_to_val, Mem.to_int,
        Val.cmplu_bool] at CMP2
  | Vlong i1 =>
      cases v2 with
      | Vundef =>
          simp [to_int_val, option_to_val, Mem.to_int,
            Val.cmplu_bool] at CMP2
      | Vint i2 =>
          simp [to_int_val, option_to_val, Mem.to_int,
            Val.cmplu_bool] at CMP2
      | Vlong i2 =>
          exact cmplu_longs_no_angelic m c i1 i2 bp bi CMP1 CMP2
      | Vfloat f2 =>
          simp [to_int_val, option_to_val, Mem.to_int,
            Val.cmplu_bool] at CMP2
      | Vsingle f2 =>
          simp [to_int_val, option_to_val, Mem.to_int,
            Val.cmplu_bool] at CMP2
      | Vptr b2 ofs2 =>
          exact cmplu_long_ptr_no_angelic m c i1 b2 ofs2
            bp bi CMP1 CMP2
  | Vptr b1 ofs1 =>
      cases v2 with
      | Vundef =>
          simp [to_int_val, option_to_val, Mem.to_int,
            Val.cmplu_bool] at CMP2
      | Vint i2 =>
          simp [to_int_val, option_to_val, Mem.to_int,
            Val.cmplu_bool] at CMP2
      | Vlong i2 =>
          exact cmplu_ptr_long_no_angelic m c b1 ofs1 i2
            bp bi CMP1 CMP2
      | Vfloat f2 =>
          simp [to_int_val, option_to_val, Mem.to_int,
            Val.cmplu_bool] at CMP2
      | Vsingle f2 =>
          simp [to_int_val, option_to_val, Mem.to_int,
            Val.cmplu_bool] at CMP2
      | Vptr b2 ofs2 =>
          exact cmplu_ptrs_no_angelic m c b1 b2 ofs1 ofs2
            bp bi CMP1 CMP2

@[rocq_alias is_only_int]
def is_only_int : val → Bool
  | Vundef | Vint _ | Vlong _ => true
  | _ => false

@[rocq_alias psub_is_only_int]
theorem psub_is_only_int (v1 v2 : val) :
    is_only_int (Val.psub v1 v2) = true := by
  cases v1 <;> cases v2 <;>
    simp [Val.psub, is_only_int, Archi.ptr64]

@[rocq_alias psubl_is_only_int]
theorem psubl_is_only_int (v1 v2 : val) :
    is_only_int (Val.psubl v1 v2) = true := by
  cases v1 <;> cases v2 <;>
    simp [Val.psubl, is_only_int, Archi.ptr64]
  case Vptr.Vptr b1 ofs1 b2 ofs2 =>
    by_cases BLOCK : b1 = b2 <;>
      simp [Val.psubl, is_only_int, Archi.ptr64, BLOCK]

@[rocq_alias val_join_same_val]
theorem val_join_same_val (v : val) (IRET : is_only_int v = true) :
    val_join v v = v := by
  cases v <;> simp [is_only_int, val_join, Int.eq_true,
    Int64.eq_true] at IRET ⊢

@[rocq_alias val_join_angelic_vp]
theorem val_join_angelic_vp (vp vi : val)
    (ISINT : is_only_int vp = true)
    (NOANGELIC : vp = Vundef ∨ vi = Vundef ∨ vi = vp)
    (SUCCSS : vp ≠ Vundef) :
    val_join vp vi = vp := by
  rcases NOANGELIC with VP | VI | EQ
  · exact (SUCCSS VP).elim
  · subst vi
    cases vp <;> rfl
  · subst vi
    exact val_join_same_val vp ISINT

@[rocq_alias val_join_angelic_vi]
theorem val_join_angelic_vi (vp vi : val)
    (ISINT : is_only_int vi = true)
    (NOANGELIC : vp = Vundef ∨ vi = Vundef ∨ vi = vp)
    (SUCCSS : vi ≠ Vundef) :
    val_join vp vi = vi := by
  rcases NOANGELIC with VP | VI | EQ
  · subst vp
    rfl
  · exact (SUCCSS VI).elim
  · subst vi
    exact val_join_same_val vp ISINT

private theorem lessdef_undef_or_eq (v v' : val)
    (LESS : Val.lessdef v v') : v = Vundef ∨ v = v' := by
  cases LESS with
  | lessdef_undef _ => exact Or.inl rfl
  | lessdef_refl _ => exact Or.inr rfl

@[rocq_alias psub_join_lessdef]
theorem psub_join_lessdef (v1 v1' v2 v2' : val) (m m' : mem) (v : val)
    (LESS1 : Val.lessdef v1 v1') (LESS2 : Val.lessdef v2 v2')
    (MEXT : Mem.extends m m') (PSUB : psub_join m v1 v2 = v) :
    ∃ v', psub_join m' v1' v2' = v' ∧ Val.lessdef v v' := by
  let vp := Val.psub (to_ptr_val m v1) (to_ptr_val m v2)
  let vi := Val.psub (to_int_val m v1) (to_int_val m v2)
  let vp' := Val.psub (to_ptr_val m' v1') (to_ptr_val m' v2')
  let vi' := Val.psub (to_int_val m' v1') (to_int_val m' v2')
  have PTR1 : Val.lessdef (to_ptr_val m v1) (to_ptr_val m' v1') :=
    to_ptr_val_lessdef m m' v1 v1' MEXT LESS1
  have PTR2 : Val.lessdef (to_ptr_val m v2) (to_ptr_val m' v2') :=
    to_ptr_val_lessdef m m' v2 v2' MEXT LESS2
  have INT1 : Val.lessdef (to_int_val m v1) (to_int_val m' v1') :=
    to_int_val_lessdef m m' v1 v1' MEXT LESS1
  have INT2 : Val.lessdef (to_int_val m v2) (to_int_val m' v2') :=
    to_int_val_lessdef m m' v2 v2' MEXT LESS2
  have PLESS : Val.lessdef vp vp' := by
    apply (val_inject_id vp vp').1
    apply Val.psub_inject inject_id
    · exact (val_inject_id _ _).2 PTR1
    · exact (val_inject_id _ _).2 PTR2
  have ILESS : Val.lessdef vi vi' := by
    apply (val_inject_id vi vi').1
    apply Val.psub_inject inject_id
    · exact (val_inject_id _ _).2 INT1
    · exact (val_inject_id _ _).2 INT2
  have NOANGELIC' : vp' = Vundef ∨ vi' = Vundef ∨ vi' = vp' := by
    apply psub_wrapper_no_angelic m' v1' v2' vp' vi'
    · rfl
    · rfl
  have PCASE : vp = Vundef ∨ vp = vp' :=
    lessdef_undef_or_eq vp vp' PLESS
  have ICASE : vi = Vundef ∨ vi = vi' :=
    lessdef_undef_or_eq vi vi' ILESS
  change val_join vp vi = v at PSUB
  change ∃ v', val_join vp' vi' = v' ∧ Val.lessdef v v'
  subst v
  rcases PCASE with PUNDEF | PEQ
  · rcases ICASE with IUNDEF | IEQ
    · rw [PUNDEF, IUNDEF]
      exact ⟨val_join vp' vi', rfl, Val.lessdef_undef _⟩
    · rw [PUNDEF, IEQ]
      by_cases UNDEF : vi' = Vundef
      · rw [UNDEF]
        exact ⟨val_join vp' Vundef, rfl, Val.lessdef_undef _⟩
      · have JOIN : val_join vp' vi' = vi' :=
          val_join_angelic_vi vp' vi' (psub_is_only_int _ _)
            NOANGELIC' UNDEF
        exact ⟨vi', JOIN, Val.lessdef_refl vi'⟩
  · rcases ICASE with IUNDEF | IEQ
    · rw [PEQ, IUNDEF]
      by_cases UNDEF : vp' = Vundef
      · rw [UNDEF]
        exact ⟨val_join Vundef vi', rfl, Val.lessdef_undef _⟩
      · have JOIN : val_join vp' vi' = vp' :=
          val_join_angelic_vp vp' vi' (psub_is_only_int _ _)
            NOANGELIC' UNDEF
        have SOURCE : val_join vp' Vundef = vp' :=
          val_join_angelic_vp vp' Vundef (psub_is_only_int _ _)
            (Or.inr (Or.inl rfl)) UNDEF
        have LESS : Val.lessdef (val_join vp' Vundef) vp' := by
          rw [SOURCE]
          exact Val.lessdef_refl vp'
        exact ⟨vp', JOIN, LESS⟩
    · rw [PEQ, IEQ]
      exact ⟨val_join vp' vi', rfl, Val.lessdef_refl _⟩

@[rocq_alias psubl_join_lessdef]
theorem psubl_join_lessdef (v1 v1' v2 v2' : val) (m m' : mem) (v : val)
    (LESS1 : Val.lessdef v1 v1') (LESS2 : Val.lessdef v2 v2')
    (MEXT : Mem.extends m m') (PSUB : psubl_join m v1 v2 = v) :
    ∃ v', psubl_join m' v1' v2' = v' ∧ Val.lessdef v v' := by
  let vp := Val.psubl (to_ptr_val m v1) (to_ptr_val m v2)
  let vi := Val.psubl (to_int_val m v1) (to_int_val m v2)
  let vp' := Val.psubl (to_ptr_val m' v1') (to_ptr_val m' v2')
  let vi' := Val.psubl (to_int_val m' v1') (to_int_val m' v2')
  have PTR1 : Val.lessdef (to_ptr_val m v1) (to_ptr_val m' v1') :=
    to_ptr_val_lessdef m m' v1 v1' MEXT LESS1
  have PTR2 : Val.lessdef (to_ptr_val m v2) (to_ptr_val m' v2') :=
    to_ptr_val_lessdef m m' v2 v2' MEXT LESS2
  have INT1 : Val.lessdef (to_int_val m v1) (to_int_val m' v1') :=
    to_int_val_lessdef m m' v1 v1' MEXT LESS1
  have INT2 : Val.lessdef (to_int_val m v2) (to_int_val m' v2') :=
    to_int_val_lessdef m m' v2 v2' MEXT LESS2
  have PLESS : Val.lessdef vp vp' := by
    apply (val_inject_id vp vp').1
    apply Val.psubl_inject inject_id
    · exact (val_inject_id _ _).2 PTR1
    · exact (val_inject_id _ _).2 PTR2
  have ILESS : Val.lessdef vi vi' := by
    apply (val_inject_id vi vi').1
    apply Val.psubl_inject inject_id
    · exact (val_inject_id _ _).2 INT1
    · exact (val_inject_id _ _).2 INT2
  have NOANGELIC' : vp' = Vundef ∨ vi' = Vundef ∨ vi' = vp' := by
    apply psubl_wrapper_no_angelic m' v1' v2' vp' vi'
    · rfl
    · rfl
  have PCASE : vp = Vundef ∨ vp = vp' :=
    lessdef_undef_or_eq vp vp' PLESS
  have ICASE : vi = Vundef ∨ vi = vi' :=
    lessdef_undef_or_eq vi vi' ILESS
  change val_join vp vi = v at PSUB
  change ∃ v', val_join vp' vi' = v' ∧ Val.lessdef v v'
  subst v
  rcases PCASE with PUNDEF | PEQ
  · rcases ICASE with IUNDEF | IEQ
    · rw [PUNDEF, IUNDEF]
      exact ⟨val_join vp' vi', rfl, Val.lessdef_undef _⟩
    · rw [PUNDEF, IEQ]
      by_cases UNDEF : vi' = Vundef
      · rw [UNDEF]
        exact ⟨val_join vp' Vundef, rfl, Val.lessdef_undef _⟩
      · have JOIN : val_join vp' vi' = vi' :=
          val_join_angelic_vi vp' vi' (psubl_is_only_int _ _)
            NOANGELIC' UNDEF
        exact ⟨vi', JOIN, Val.lessdef_refl vi'⟩
  · rcases ICASE with IUNDEF | IEQ
    · rw [PEQ, IUNDEF]
      by_cases UNDEF : vp' = Vundef
      · rw [UNDEF]
        exact ⟨val_join Vundef vi', rfl, Val.lessdef_undef _⟩
      · have JOIN : val_join vp' vi' = vp' :=
          val_join_angelic_vp vp' vi' (psubl_is_only_int _ _)
            NOANGELIC' UNDEF
        have SOURCE : val_join vp' Vundef = vp' :=
          val_join_angelic_vp vp' Vundef (psubl_is_only_int _ _)
            (Or.inr (Or.inl rfl)) UNDEF
        have LESS : Val.lessdef (val_join vp' Vundef) vp' := by
          rw [SOURCE]
          exact Val.lessdef_refl vp'
        exact ⟨vp', JOIN, LESS⟩
    · rw [PEQ, IEQ]
      exact ⟨val_join vp' vi', rfl, Val.lessdef_refl _⟩

@[rocq_alias cmpu_join_lessdef]
theorem cmpu_join_lessdef (v1 v1' v2 v2' : val)
    (c : comparison) (m m' : mem) (b : Bool)
    (LESS1 : Val.lessdef v1 v1') (LESS2 : Val.lessdef v2 v2')
    (MEXT : Mem.extends m m') (CMP : cmpu_join m c v1 v2 = some b) :
    cmpu_join m' c v1' v2' = some b := by
  have SAMEVLD : ∀ b ofs, Mem.valid_pointer m b ofs = true →
      Mem.valid_pointer m' b ofs = true := by
    intro b ofs VALID
    exact Mem.valid_pointer_extends m m' b ofs MEXT VALID
  have PTR1 : Val.lessdef (to_ptr_val m v1) (to_ptr_val m' v1') :=
    to_ptr_val_lessdef m m' v1 v1' MEXT LESS1
  have PTR2 : Val.lessdef (to_ptr_val m v2) (to_ptr_val m' v2') :=
    to_ptr_val_lessdef m m' v2 v2' MEXT LESS2
  have INT1 : Val.lessdef (to_int_val m v1) (to_int_val m' v1') :=
    to_int_val_lessdef m m' v1 v1' MEXT LESS1
  have INT2 : Val.lessdef (to_int_val m v2) (to_int_val m' v2') :=
    to_int_val_lessdef m m' v2 v2' MEXT LESS2
  unfold cmpu_join at CMP ⊢
  cases PCMP : Val.cmpu_bool (Mem.valid_pointer m) c
      (to_ptr_val m v1) (to_ptr_val m v2) with
  | none =>
      cases ICMP : Val.cmpu_bool (Mem.valid_pointer m) c
          (to_int_val m v1) (to_int_val m v2) with
      | none => simp [PCMP, ICMP, bool_optjoin, opt_join] at CMP
      | some bi =>
          have ICMP' := Val.cmpu_bool_lessdef
            (Mem.valid_pointer m) (Mem.valid_pointer m') c
            (to_int_val m v1) (to_int_val m' v1')
            (to_int_val m v2) (to_int_val m' v2') bi
            SAMEVLD INT1 INT2 ICMP
          have BI : bi = b := by
            simpa [PCMP, ICMP, bool_optjoin, opt_join] using CMP
          subst b
          cases PCMP' : Val.cmpu_bool (Mem.valid_pointer m') c
              (to_ptr_val m' v1') (to_ptr_val m' v2') with
          | none => simp [ICMP', bool_optjoin, opt_join]
          | some bp =>
              have SAME := cmpu_no_angelic m' c v1' v2'
                bp bi PCMP' ICMP'
              subst bp
              simpa [PCMP', ICMP'] using bool_optjoin_same_bool bi
  | some bp =>
      have PCMP' := Val.cmpu_bool_lessdef
        (Mem.valid_pointer m) (Mem.valid_pointer m') c
        (to_ptr_val m v1) (to_ptr_val m' v1')
        (to_ptr_val m v2) (to_ptr_val m' v2') bp
        SAMEVLD PTR1 PTR2 PCMP
      cases ICMP : Val.cmpu_bool (Mem.valid_pointer m) c
          (to_int_val m v1) (to_int_val m v2) with
      | none =>
          have BP : bp = b := by
            simpa [PCMP, ICMP, bool_optjoin, opt_join] using CMP
          subst b
          cases ICMP' : Val.cmpu_bool (Mem.valid_pointer m') c
              (to_int_val m' v1') (to_int_val m' v2') with
          | none => simp [PCMP', bool_optjoin, opt_join]
          | some bi =>
              have SAME := cmpu_no_angelic m' c v1' v2'
                bp bi PCMP' ICMP'
              subst bi
              simpa [PCMP', ICMP'] using bool_optjoin_same_bool bp
      | some bi =>
          have ICMP' := Val.cmpu_bool_lessdef
            (Mem.valid_pointer m) (Mem.valid_pointer m') c
            (to_int_val m v1) (to_int_val m' v1')
            (to_int_val m v2) (to_int_val m' v2') bi
            SAMEVLD INT1 INT2 ICMP
          have SAME := cmpu_no_angelic m c v1 v2 bp bi PCMP ICMP
          subst bi
          have BP : bp = b := by
            simpa [PCMP, ICMP, bool_optjoin, opt_join, bool_join] using CMP
          subst b
          simpa [PCMP', ICMP'] using bool_optjoin_same_bool bp

@[rocq_alias cmplu_join_lessdef]
theorem cmplu_join_lessdef (v1 v1' v2 v2' : val)
    (c : comparison) (m m' : mem) (b : Bool)
    (LESS1 : Val.lessdef v1 v1') (LESS2 : Val.lessdef v2 v2')
    (MEXT : Mem.extends m m') (CMP : cmplu_join m c v1 v2 = some b) :
    cmplu_join m' c v1' v2' = some b := by
  have SAMEVLD : ∀ b ofs, Mem.valid_pointer m b ofs = true →
      Mem.valid_pointer m' b ofs = true := by
    intro b ofs VALID
    exact Mem.valid_pointer_extends m m' b ofs MEXT VALID
  have PTR1 : Val.lessdef (to_ptr_val m v1) (to_ptr_val m' v1') :=
    to_ptr_val_lessdef m m' v1 v1' MEXT LESS1
  have PTR2 : Val.lessdef (to_ptr_val m v2) (to_ptr_val m' v2') :=
    to_ptr_val_lessdef m m' v2 v2' MEXT LESS2
  have INT1 : Val.lessdef (to_int_val m v1) (to_int_val m' v1') :=
    to_int_val_lessdef m m' v1 v1' MEXT LESS1
  have INT2 : Val.lessdef (to_int_val m v2) (to_int_val m' v2') :=
    to_int_val_lessdef m m' v2 v2' MEXT LESS2
  unfold cmplu_join at CMP ⊢
  cases PCMP : Val.cmplu_bool (Mem.valid_pointer m) c
      (to_ptr_val m v1) (to_ptr_val m v2) with
  | none =>
      cases ICMP : Val.cmplu_bool (Mem.valid_pointer m) c
          (to_int_val m v1) (to_int_val m v2) with
      | none => simp [PCMP, ICMP, bool_optjoin, opt_join] at CMP
      | some bi =>
          have ICMP' := Val.cmplu_bool_lessdef
            (Mem.valid_pointer m) (Mem.valid_pointer m') c
            (to_int_val m v1) (to_int_val m' v1')
            (to_int_val m v2) (to_int_val m' v2') bi
            SAMEVLD INT1 INT2 ICMP
          have BI : bi = b := by
            simpa [PCMP, ICMP, bool_optjoin, opt_join] using CMP
          subst b
          cases PCMP' : Val.cmplu_bool (Mem.valid_pointer m') c
              (to_ptr_val m' v1') (to_ptr_val m' v2') with
          | none => simp [ICMP', bool_optjoin, opt_join]
          | some bp =>
              have SAME := cmplu_no_angelic m' c v1' v2'
                bp bi PCMP' ICMP'
              subst bp
              simpa [PCMP', ICMP'] using bool_optjoin_same_bool bi
  | some bp =>
      have PCMP' := Val.cmplu_bool_lessdef
        (Mem.valid_pointer m) (Mem.valid_pointer m') c
        (to_ptr_val m v1) (to_ptr_val m' v1')
        (to_ptr_val m v2) (to_ptr_val m' v2') bp
        SAMEVLD PTR1 PTR2 PCMP
      cases ICMP : Val.cmplu_bool (Mem.valid_pointer m) c
          (to_int_val m v1) (to_int_val m v2) with
      | none =>
          have BP : bp = b := by
            simpa [PCMP, ICMP, bool_optjoin, opt_join] using CMP
          subst b
          cases ICMP' : Val.cmplu_bool (Mem.valid_pointer m') c
              (to_int_val m' v1') (to_int_val m' v2') with
          | none => simp [PCMP', bool_optjoin, opt_join]
          | some bi =>
              have SAME := cmplu_no_angelic m' c v1' v2'
                bp bi PCMP' ICMP'
              subst bi
              simpa [PCMP', ICMP'] using bool_optjoin_same_bool bp
      | some bi =>
          have ICMP' := Val.cmplu_bool_lessdef
            (Mem.valid_pointer m) (Mem.valid_pointer m') c
            (to_int_val m v1) (to_int_val m' v1')
            (to_int_val m v2) (to_int_val m' v2') bi
            SAMEVLD INT1 INT2 ICMP
          have SAME := cmplu_no_angelic m c v1 v2 bp bi PCMP ICMP
          subst bi
          have BP : bp = b := by
            simpa [PCMP, ICMP, bool_optjoin, opt_join, bool_join] using CMP
          subst b
          simpa [PCMP', ICMP'] using bool_optjoin_same_bool bp

@[rocq_alias cmplu_always_captured1]
theorem cmplu_always_captured1 (m : mem) (c : comparison)
    (i : int64) (b : block) (ofs : ptrofs) (bi : Bool)
    (NOTEQ : c ≠ Ceq ∧ c ≠ Cne)
    (NOTNULL : Int64.eq i Int64.zero = false)
    (SUCCESS : cmplu_join m c (Vlong i) (Vptr b ofs) = some bi) :
    ∃ caddr, PTree.get b m.mem_concrete = some caddr := by
  cases CONC : PTree.get b m.mem_concrete with
  | some caddr => exact ⟨caddr, rfl⟩
  | none =>
      simp only [cmplu_join, bool_optjoin, opt_join, to_int_val,
        Mem.to_int, Mem.ptr2int_v, Mem.ptr2int, CONC, Option.map_none,
        option_to_val, Val.cmplu_bool] at SUCCESS
      cases DENO : Mem.denormalize (Int64.unsigned i) m with
      | none =>
          simp [to_ptr_val, Mem.to_ptr, Archi.ptr64, NOTNULL, DENO,
            option_to_val, Val.cmplu_bool] at SUCCESS
      | some p =>
          rcases p with ⟨b0, ofs0⟩
          by_cases HB : b0 = b
          · subst b0
            rcases Mem.denormalize_info (Int64.unsigned i) m b ofs0 DENO with
              ⟨caddr, _VALID, CAP, _⟩
            rw [CONC] at CAP
            contradiction
          · cases c <;>
              simp_all [to_ptr_val, Mem.to_ptr, Archi.ptr64, NOTNULL,
                DENO, option_to_val, Val.cmplu_bool,
                Val.cmp_different_blocks]

@[rocq_alias cmplu_always_captured2]
theorem cmplu_always_captured2 (m : mem) (c : comparison)
    (i : int64) (b : block) (ofs : ptrofs) (bi : Bool)
    (NOTEQ : c ≠ Ceq ∧ c ≠ Cne)
    (NOTNULL : Int64.eq i Int64.zero = false)
    (SUCCESS : cmplu_join m c (Vptr b ofs) (Vlong i) = some bi) :
    ∃ caddr, PTree.get b m.mem_concrete = some caddr := by
  cases CONC : PTree.get b m.mem_concrete with
  | some caddr => exact ⟨caddr, rfl⟩
  | none =>
      simp only [cmplu_join, bool_optjoin, opt_join, to_int_val,
        Mem.to_int, Mem.ptr2int_v, Mem.ptr2int, CONC, Option.map_none,
        option_to_val, Val.cmplu_bool] at SUCCESS
      cases DENO : Mem.denormalize (Int64.unsigned i) m with
      | none =>
          simp [to_ptr_val, Mem.to_ptr, Archi.ptr64, NOTNULL, DENO,
            option_to_val, Val.cmplu_bool] at SUCCESS
      | some p =>
          rcases p with ⟨b0, ofs0⟩
          by_cases HB : b = b0
          · subst b0
            rcases Mem.denormalize_info (Int64.unsigned i) m b ofs0 DENO with
              ⟨caddr, _VALID, CAP, _⟩
            rw [CONC] at CAP
            contradiction
          · cases c <;>
              simp_all [to_ptr_val, Mem.to_ptr, Archi.ptr64, NOTNULL,
                DENO, option_to_val, Val.cmplu_bool,
                Val.cmp_different_blocks]

@[rocq_alias cmplu_always_captured1']
theorem cmplu_always_captured1' (m : mem) (c : comparison)
    (i : int64) (b : block) (ofs : ptrofs) (caddr : _root_.Int)
    (CAP : PTree.get b m.mem_concrete = some caddr) :
    cmplu_join m c (Vlong i) (Vptr b ofs) =
      some (Int64.cmpu c i
        (Int64.repr (caddr + Ptrofs.unsigned ofs))) := by
  unfold cmplu_join
  have CMPI : Val.cmplu_bool (Mem.valid_pointer m) c
      (to_int_val m (Vlong i)) (to_int_val m (Vptr b ofs)) =
      some (Int64.cmpu c i
        (Int64.repr (caddr + Ptrofs.unsigned ofs))) := by
    simp only [to_int_val, Mem.to_int, Mem.ptr2int_v, Mem.ptr2int,
      CAP, Option.map_some, Archi.ptr64, if_true, option_to_val,
      Val.cmplu_bool]
  rw [CMPI]
  apply bool_optjoin_angelic_vi
  cases CMPP : Val.cmplu_bool (Mem.valid_pointer m) c
      (to_ptr_val m (Vlong i)) (to_ptr_val m (Vptr b ofs)) with
  | none => exact Or.inr rfl
  | some bp =>
      left
      have EQ := cmplu_no_angelic m c (Vlong i) (Vptr b ofs)
        bp (Int64.cmpu c i
          (Int64.repr (caddr + Ptrofs.unsigned ofs))) CMPP CMPI
      subst bp
      exact rfl

@[rocq_alias cmplu_always_captured2']
theorem cmplu_always_captured2' (m : mem) (c : comparison)
    (i : int64) (b : block) (ofs : ptrofs) (caddr : _root_.Int)
    (CAP : PTree.get b m.mem_concrete = some caddr) :
    cmplu_join m c (Vptr b ofs) (Vlong i) =
      some (Int64.cmpu c
        (Int64.repr (caddr + Ptrofs.unsigned ofs)) i) := by
  unfold cmplu_join
  have CMPI : Val.cmplu_bool (Mem.valid_pointer m) c
      (to_int_val m (Vptr b ofs)) (to_int_val m (Vlong i)) =
      some (Int64.cmpu c
        (Int64.repr (caddr + Ptrofs.unsigned ofs)) i) := by
    simp only [to_int_val, Mem.to_int, Mem.ptr2int_v, Mem.ptr2int,
      CAP, Option.map_some, Archi.ptr64, if_true, option_to_val,
      Val.cmplu_bool]
  rw [CMPI]
  apply bool_optjoin_angelic_vi
  cases CMPP : Val.cmplu_bool (Mem.valid_pointer m) c
      (to_ptr_val m (Vptr b ofs)) (to_ptr_val m (Vlong i)) with
  | none => exact Or.inr rfl
  | some bp =>
      left
      have EQ := cmplu_no_angelic m c (Vptr b ofs) (Vlong i)
        bp (Int64.cmpu c
          (Int64.repr (caddr + Ptrofs.unsigned ofs)) i) CMPP CMPI
      subst bp
      exact rfl

@[rocq_alias psubl_always_captured1']
theorem psubl_always_captured1' (m : mem) (b : block)
    (caddr : _root_.Int) (i : int64) (ofs : ptrofs)
    (CAP : PTree.get b m.mem_concrete = some caddr) :
    psubl_join m (Vlong i) (Vptr b ofs) =
      Vlong (Int64.sub i
        (Int64.repr (caddr + Ptrofs.unsigned ofs))) := by
  unfold psubl_join
  have HINT :
      Val.psubl (to_int_val m (Vlong i))
          (to_int_val m (Vptr b ofs)) =
        Vlong (Int64.sub i
          (Int64.repr (caddr + Ptrofs.unsigned ofs))) := by
    simp only [to_int_val, Mem.to_int, option_to_val, Mem.ptr2int_v,
      Mem.ptr2int, CAP, Option.map_some, Archi.ptr64, if_true,
      Val.psubl]
  rw [HINT]
  refine val_join_angelic_vi
    (Val.psubl (to_ptr_val m (Vlong i)) (to_ptr_val m (Vptr b ofs)))
    (Vlong (Int64.sub i
      (Int64.repr (caddr + Ptrofs.unsigned ofs)))) rfl ?_
    (by intro H; cases H)
  exact psubl_wrapper_no_angelic m (Vlong i) (Vptr b ofs) _ _ rfl HINT

@[rocq_alias psubl_always_captured2']
theorem psubl_always_captured2' (m : mem) (b : block)
    (caddr : _root_.Int) (i : int64) (ofs : ptrofs)
    (CAP : PTree.get b m.mem_concrete = some caddr) :
    psubl_join m (Vptr b ofs) (Vlong i) =
      Vlong (Int64.sub
        (Int64.repr (caddr + Ptrofs.unsigned ofs)) i) := by
  unfold psubl_join
  have HINT :
      Val.psubl (to_int_val m (Vptr b ofs))
          (to_int_val m (Vlong i)) =
        Vlong (Int64.sub
          (Int64.repr (caddr + Ptrofs.unsigned ofs)) i) := by
    simp only [to_int_val, Mem.to_int, option_to_val, Mem.ptr2int_v,
      Mem.ptr2int, CAP, Option.map_some, Archi.ptr64, if_true,
      Val.psubl]
  rw [HINT]
  refine val_join_angelic_vi
    (Val.psubl (to_ptr_val m (Vptr b ofs)) (to_ptr_val m (Vlong i)))
    (Vlong (Int64.sub
      (Int64.repr (caddr + Ptrofs.unsigned ofs)) i)) rfl ?_
    (by intro H; cases H)
  exact psubl_wrapper_no_angelic m (Vptr b ofs) (Vlong i) _ _ rfl HINT

@[rocq_alias psub_always_captured1']
theorem psub_always_captured1' (m : mem) (b : block)
    (caddr : _root_.Int) (i : Int.int) (ofs : ptrofs)
    (SF : Archi.ptr64 = false)
    (CAP : PTree.get b m.mem_concrete = some caddr) :
    psub_join m (Vint i) (Vptr b ofs) =
      Vint (Int.sub i (Int.repr (caddr + Ptrofs.unsigned ofs))) := by
  unfold psub_join
  have HINT :
      Val.psub (to_int_val m (Vint i))
          (to_int_val m (Vptr b ofs)) =
        Vint (Int.sub i (Int.repr (caddr + Ptrofs.unsigned ofs))) := by
    simp only [to_int_val, Mem.to_int, option_to_val, Mem.ptr2int_v,
      Mem.ptr2int, CAP, Option.map_some, SF, Bool.false_eq_true,
      if_false, Val.psub]
  rw [HINT]
  refine val_join_angelic_vi
    (Val.psub (to_ptr_val m (Vint i)) (to_ptr_val m (Vptr b ofs)))
    (Vint (Int.sub i (Int.repr (caddr + Ptrofs.unsigned ofs))))
    rfl ?_ (by intro H; cases H)
  exact psub_wrapper_no_angelic m (Vint i) (Vptr b ofs) _ _ rfl HINT

@[rocq_alias psub_always_captured2']
theorem psub_always_captured2' (m : mem) (b : block)
    (caddr : _root_.Int) (i : Int.int) (ofs : ptrofs)
    (SF : Archi.ptr64 = false)
    (CAP : PTree.get b m.mem_concrete = some caddr) :
    psub_join m (Vptr b ofs) (Vint i) =
      Vint (Int.sub (Int.repr (caddr + Ptrofs.unsigned ofs)) i) := by
  unfold psub_join
  have HINT :
      Val.psub (to_int_val m (Vptr b ofs))
          (to_int_val m (Vint i)) =
        Vint (Int.sub (Int.repr (caddr + Ptrofs.unsigned ofs)) i) := by
    simp only [to_int_val, Mem.to_int, option_to_val, Mem.ptr2int_v,
      Mem.ptr2int, CAP, Option.map_some, SF, Bool.false_eq_true,
      if_false, Val.psub]
  rw [HINT]
  refine val_join_angelic_vi
    (Val.psub (to_ptr_val m (Vptr b ofs)) (to_ptr_val m (Vint i)))
    (Vint (Int.sub (Int.repr (caddr + Ptrofs.unsigned ofs)) i))
    rfl ?_ (by intro H; cases H)
  exact psub_wrapper_no_angelic m (Vptr b ofs) (Vint i) _ _ rfl HINT

@[rocq_alias psubl_always_captured1_undef]
theorem psubl_always_captured1_undef (m : mem) (b : block)
    (i : int64) (ofs : ptrofs)
    (CAP : PTree.get b m.mem_concrete = none) :
    psubl_join m (Vlong i) (Vptr b ofs) = Vundef := by
  unfold psubl_join
  have HINT :
      Val.psubl (to_int_val m (Vlong i))
          (to_int_val m (Vptr b ofs)) = Vundef := by
    simp only [to_int_val, Mem.to_int, option_to_val, Mem.ptr2int_v,
      Mem.ptr2int, CAP, Option.map_none, Val.psubl]
  rw [HINT]
  cases TOPTR : to_ptr_val m (Vlong i) with
  | Vundef => rfl
  | Vint n => rfl
  | Vlong n => rfl
  | Vfloat f => rfl
  | Vsingle f => rfl
  | Vptr b' ofs' =>
      have HNE : b' ≠ b := by
        intro EQ
        subst b'
        unfold to_ptr_val Mem.to_ptr at TOPTR
        simp only [Archi.ptr64, if_true] at TOPTR
        cases NULL : Int64.eq i Int64.zero
        case false =>
          simp only [NULL] at TOPTR
          cases DENO : Mem.denormalize (Int64.unsigned i) m with
          | none => simp [DENO, option_to_val] at TOPTR
          | some p =>
              rcases p with ⟨b', z⟩
              simp only [DENO, Option.map_some, option_to_val] at TOPTR
              obtain ⟨rfl, _⟩ := TOPTR
              rcases Mem.denormalize_info (Int64.unsigned i) m b z DENO with
                ⟨caddr, _, CONC, _, _, _, _⟩
              rw [CAP] at CONC
              contradiction
        case true =>
          have HI : i = Int64.zero :=
            Int64.same_if_eq i Int64.zero NULL
          subst i
          simp only [NULL, if_true, option_to_val] at TOPTR
          unfold Vnullptr at TOPTR
          simp [Archi.ptr64] at TOPTR
      simp [to_ptr_val, Mem.to_ptr, option_to_val, Val.psubl,
        Archi.ptr64, HNE, val_join]

@[rocq_alias psubl_always_captured2_undef]
theorem psubl_always_captured2_undef (m : mem) (b : block)
    (i : int64) (ofs : ptrofs)
    (CAP : PTree.get b m.mem_concrete = none) :
    psubl_join m (Vptr b ofs) (Vlong i) = Vundef := by
  unfold psubl_join
  have HINT :
      Val.psubl (to_int_val m (Vptr b ofs))
          (to_int_val m (Vlong i)) = Vundef := by
    simp only [to_int_val, Mem.to_int, option_to_val, Mem.ptr2int_v,
      Mem.ptr2int, CAP, Option.map_none, Val.psubl]
  rw [HINT]
  cases TOPTR : to_ptr_val m (Vlong i) with
  | Vundef => rfl
  | Vint n => rfl
  | Vlong n => rfl
  | Vfloat f => rfl
  | Vsingle f => rfl
  | Vptr b' ofs' =>
      have HNE : b' ≠ b := by
        intro EQ
        subst b'
        unfold to_ptr_val Mem.to_ptr at TOPTR
        simp only [Archi.ptr64, if_true] at TOPTR
        cases NULL : Int64.eq i Int64.zero
        case false =>
          simp only [NULL] at TOPTR
          cases DENO : Mem.denormalize (Int64.unsigned i) m with
          | none => simp [DENO, option_to_val] at TOPTR
          | some p =>
              rcases p with ⟨b', z⟩
              simp only [DENO, Option.map_some, option_to_val] at TOPTR
              obtain ⟨rfl, _⟩ := val.Vptr.inj TOPTR
              rcases Mem.denormalize_info (Int64.unsigned i) m b' z DENO with
                ⟨caddr, _, CONC, _, _, _, _⟩
              rw [CAP] at CONC
              contradiction
        case true =>
          have HI : i = Int64.zero :=
            Int64.same_if_eq i Int64.zero NULL
          subst i
          simp only [NULL, if_true, option_to_val] at TOPTR
          unfold Vnullptr at TOPTR
          simp [Archi.ptr64] at TOPTR
      have HNE' : b ≠ b' := Ne.symm HNE
      simp [to_ptr_val, Mem.to_ptr, option_to_val, Val.psubl,
        Archi.ptr64, HNE', val_join]

private theorem ptrofs_to_int64_add (a b : ptrofs) :
    Ptrofs.to_int64 (Ptrofs.add a b) =
      Int64.add (Ptrofs.to_int64 a) (Ptrofs.to_int64 b) := by
  have BIT : Archi.ptr64 = true := by simp [Archi.ptr64]
  apply Ptrofs.agree64_to_int_eq
  exact Ptrofs.agree64_add BIT _ _ _ _
    (Ptrofs.agree64_to_int BIT a) (Ptrofs.agree64_to_int BIT b)

private theorem ptrofs_to_int64_sub (a b : ptrofs) :
    Ptrofs.to_int64 (Ptrofs.sub a b) =
      Int64.sub (Ptrofs.to_int64 a) (Ptrofs.to_int64 b) := by
  have BIT : Archi.ptr64 = true := by simp [Archi.ptr64]
  apply Ptrofs.agree64_to_int_eq
  exact Ptrofs.agree64_sub BIT _ _ _ _
    (Ptrofs.agree64_to_int BIT a) (Ptrofs.agree64_to_int BIT b)

private theorem ptrofs_to_int64_neg (a : ptrofs) :
    Ptrofs.to_int64 (Ptrofs.neg a) =
      Int64.neg (Ptrofs.to_int64 a) := by
  have BIT : Archi.ptr64 = true := by simp [Archi.ptr64]
  apply Ptrofs.agree64_to_int_eq
  exact Ptrofs.agree64_neg BIT _ _ (Ptrofs.agree64_to_int BIT a)

set_option linter.unusedSimpArgs false in
private theorem val_psubl_addl_l (v1 v2 : val) (i : int64) :
    Val.psubl (Val.addl v1 (Vlong i)) v2 =
      Val.addl (Val.psubl v1 v2) (Vlong i) := by
  cases v1 <;> cases v2 <;>
    simp [Val.psubl, Val.addl, Archi.ptr64, Int64.sub_add_l,
      Ptrofs.sub_add_l]
  case Vptr.Vptr b1 ofs1 b2 ofs2 =>
    by_cases BLOCK : b1 = b2 <;>
      simp [Val.psubl, Val.addl, Archi.ptr64, BLOCK,
        Int64.sub_add_l, Ptrofs.sub_add_l, ptrofs_to_int64_add,
        Ptrofs.to_int64_of_int64]

set_option linter.unusedSimpArgs false in
private theorem val_psubl_addl_r (v1 v2 : val) (i : int64) :
    Val.psubl v1 (Val.addl v2 (Vlong i)) =
      Val.addl (Val.psubl v1 v2) (Vlong (Int64.neg i)) := by
  have BIT : Archi.ptr64 = true := by simp [Archi.ptr64]
  have OFADD (a b : int64) :
      Ptrofs.of_int64 (Int64.add a b) =
        Ptrofs.add (Ptrofs.of_int64 a) (Ptrofs.of_int64 b) := by
    apply Ptrofs.agree64_of_int_eq
    exact Ptrofs.agree64_add BIT _ _ _ _
      (Ptrofs.agree64_of_int BIT a) (Ptrofs.agree64_of_int BIT b)
  have OFNEG (a : int64) :
      Ptrofs.of_int64 (Int64.neg a) =
        Ptrofs.neg (Ptrofs.of_int64 a) := by
    apply Ptrofs.agree64_of_int_eq
    exact Ptrofs.agree64_neg BIT _ _ (Ptrofs.agree64_of_int BIT a)
  cases v1 <;> cases v2 <;>
    simp [Val.psubl, Val.addl, Archi.ptr64, Int64.add_commut,
      Int64.sub_add_r, Ptrofs.sub_add_r, OFADD, OFNEG]
  case Vptr.Vptr b1 ofs1 b2 ofs2 =>
    by_cases BLOCK : b1 = b2 <;>
      simp [Val.psubl, Val.addl, Archi.ptr64, BLOCK,
        Int64.add_commut, Int64.sub_add_r, Ptrofs.sub_add_r,
        OFADD, OFNEG, ptrofs_to_int64_add, ptrofs_to_int64_sub,
        ptrofs_to_int64_neg, Ptrofs.to_int64_of_int64,
        Int64.sub_add_opp, Int64.add_assoc]

private theorem concrete_address_addl (caddr : _root_.Int)
    (ofs : ptrofs) (i : int64) :
    Int64.repr
        (caddr + Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.of_int64 i))) =
      Int64.add (Int64.repr (caddr + Ptrofs.unsigned ofs)) i := by
  apply word_ext
  simp only [Int64.repr, Int64.add, wordAdd, wordRepr,
    Ptrofs.add_unsigned, Ptrofs.of_int64, Ptrofs.unsigned_repr_eq,
    Int64.unsigned, Int64.intval]
  have BIT : Archi.ptr64 = true := by simp [Archi.ptr64]
  have HMOD : Ptrofs.modulus = wordModulus 64 := by
    simpa only [Int64.modulus] using Ptrofs.modulus_eq64 BIT
  simp only [HMOD]
  have HIMOD : i.intval % wordModulus 64 = i.intval :=
    _root_.Int.emod_eq_of_lt i.intrange.1 i.intrange.2
  rw [HIMOD, _root_.Int.add_emod_emod, _root_.Int.emod_add_emod]
  congr 1
  omega

@[rocq_alias psub_always_captured1_undef]
theorem psub_always_captured1_undef (m : mem) (b : block)
    (i : Int.int) (ofs : ptrofs) (SF : Archi.ptr64 = false)
    (CAP : PTree.get b m.mem_concrete = none) :
    psub_join m (Vint i) (Vptr b ofs) = Vundef := by
  unfold psub_join
  have HINT :
      Val.psub (to_int_val m (Vint i))
          (to_int_val m (Vptr b ofs)) = Vundef := by
    simp only [to_int_val, Mem.to_int, option_to_val, Mem.ptr2int_v,
      Mem.ptr2int, CAP, Option.map_none, Val.psub]
  rw [HINT]
  cases TOPTR : to_ptr_val m (Vint i) with
  | Vundef => rfl
  | Vint n => rfl
  | Vlong n => rfl
  | Vfloat f => rfl
  | Vsingle f => rfl
  | Vptr b' ofs' =>
      have HNE : b' ≠ b := by
        intro EQ
        subst b'
        unfold to_ptr_val Mem.to_ptr at TOPTR
        simp only [SF, Bool.not_false, if_true] at TOPTR
        cases NULL : Int.eq i Int.zero
        case false =>
          simp only [NULL, if_false] at TOPTR
          cases DENO : Mem.denormalize (Int.unsigned i) m with
          | none => simp [DENO, option_to_val] at TOPTR
          | some p =>
              rcases p with ⟨b', z⟩
              simp only [DENO, Option.map_some, option_to_val,
                val.Vptr.injEq, Prod.mk.injEq] at TOPTR
              obtain ⟨rfl, _⟩ := TOPTR
              rcases Mem.denormalize_info (Int.unsigned i) m b z DENO with
                ⟨caddr, _, CONC, _, _, _, _⟩
              rw [CAP] at CONC
              contradiction
        case true =>
          have HI : i = Int.zero := Int.same_if_eq i Int.zero NULL
          subst i
          simp only [NULL, if_true, option_to_val] at TOPTR
          unfold Vnullptr at TOPTR
          simp [SF] at TOPTR
      simp [to_ptr_val, Mem.to_ptr, option_to_val, Val.psub, SF, HNE,
        val_join]

@[rocq_alias psub_always_captured2_undef]
theorem psub_always_captured2_undef (m : mem) (b : block)
    (i : Int.int) (ofs : ptrofs) (SF : Archi.ptr64 = false)
    (CAP : PTree.get b m.mem_concrete = none) :
    psub_join m (Vptr b ofs) (Vint i) = Vundef := by
  unfold psub_join
  have HINT :
      Val.psub (to_int_val m (Vptr b ofs))
          (to_int_val m (Vint i)) = Vundef := by
    simp only [to_int_val, Mem.to_int, option_to_val, Mem.ptr2int_v,
      Mem.ptr2int, CAP, Option.map_none, Val.psub]
  rw [HINT]
  cases TOPTR : to_ptr_val m (Vint i) with
  | Vundef => rfl
  | Vint n => rfl
  | Vlong n => rfl
  | Vfloat f => rfl
  | Vsingle f => rfl
  | Vptr b' ofs' =>
      have HNE : b' ≠ b := by
        intro EQ
        subst b'
        unfold to_ptr_val Mem.to_ptr at TOPTR
        simp only [SF, Bool.not_false, if_true] at TOPTR
        cases NULL : Int.eq i Int.zero
        case false =>
          simp only [NULL] at TOPTR
          cases DENO : Mem.denormalize (Int.unsigned i) m with
          | none => simp [DENO, option_to_val] at TOPTR
          | some p =>
              rcases p with ⟨b', z⟩
              simp only [DENO, Option.map_some, option_to_val] at TOPTR
              obtain ⟨rfl, _⟩ := val.Vptr.inj TOPTR
              rcases Mem.denormalize_info (Int.unsigned i) m b' z DENO with
                ⟨caddr, _, CONC, _, _, _, _⟩
              rw [CAP] at CONC
              contradiction
        case true =>
          have HI : i = Int.zero := Int.same_if_eq i Int.zero NULL
          subst i
          simp only [NULL, if_true, option_to_val] at TOPTR
          unfold Vnullptr at TOPTR
          simp [SF] at TOPTR
      have HNE' : b ≠ b' := Ne.symm HNE
      simp [to_ptr_val, Mem.to_ptr, option_to_val, Val.psub, SF, HNE',
        val_join]

@[rocq_alias psubl_join_common]
def psubl_join_common (m : mem) : val → val → val
  | v1@(Vptr _ _), v2@(Vptr _ _)
  | v1@(Vlong _), v2@(Vlong _) => Val.psubl v1 v2
  | v1@(Vptr _ _), v2@(Vlong _)
  | v1@(Vlong _), v2@(Vptr _ _) => psubl_join m v1 v2
  | _, _ => Vundef

@[rocq_alias psub_join_common]
def psub_join_common (m : mem) : val → val → val
  | v1@(Vptr _ _), v2@(Vptr _ _)
  | v1@(Vint _), v2@(Vint _) => Val.psub v1 v2
  | v1@(Vptr _ _), v2@(Vint _)
  | v1@(Vint _), v2@(Vptr _ _) => psub_join m v1 v2
  | _, _ => Vundef

@[rocq_alias psubl_join_common_addl_l]
theorem psubl_join_common_addl_l (m : mem) (v1 v2 : val) (i : int64) :
    psubl_join_common m (Val.addl v1 (Vlong i)) v2 =
      Val.addl (psubl_join_common m v1 v2) (Vlong i) := by
  cases v1 with
  | Vundef => cases v2 <;> rfl
  | Vint n1 => cases v2 <;> rfl
  | Vlong n1 =>
      cases v2 with
      | Vundef => rfl
      | Vint n2 => rfl
      | Vlong n2 =>
          simpa [psubl_join_common] using!
            val_psubl_addl_l (Vlong n1) (Vlong n2) i
      | Vfloat f2 => rfl
      | Vsingle f2 => rfl
      | Vptr b2 ofs2 =>
          simp only [Val.addl, psubl_join_common]
          cases CONC : PTree.get b2 m.mem_concrete with
          | none =>
              rw [psubl_always_captured1_undef m b2 (Int64.add n1 i)
                ofs2 CONC]
              rw [psubl_always_captured1_undef m b2 n1 ofs2 CONC]
          | some caddr =>
              rw [psubl_always_captured1' m b2 caddr (Int64.add n1 i)
                ofs2 CONC]
              rw [psubl_always_captured1' m b2 caddr n1 ofs2 CONC]
              simp only [val.Vlong.injEq]
              exact Int64.sub_add_l n1 i
                (Int64.repr (caddr + Ptrofs.unsigned ofs2))
  | Vfloat f1 => cases v2 <;> rfl
  | Vsingle f1 => cases v2 <;> rfl
  | Vptr b1 ofs1 =>
      cases v2 with
      | Vundef => simp [Val.addl, Archi.ptr64, psubl_join_common]
      | Vint n2 => simp [Val.addl, Archi.ptr64, psubl_join_common]
      | Vlong n2 =>
          simp only [Val.addl, Archi.ptr64, if_true, psubl_join_common]
          cases CONC : PTree.get b1 m.mem_concrete with
          | none =>
              rw [psubl_always_captured2_undef m b1 n2
                (Ptrofs.add ofs1 (Ptrofs.of_int64 i)) CONC]
              rw [psubl_always_captured2_undef m b1 n2 ofs1 CONC]
          | some caddr =>
              rw [psubl_always_captured2' m b1 caddr n2
                (Ptrofs.add ofs1 (Ptrofs.of_int64 i)) CONC]
              rw [psubl_always_captured2' m b1 caddr n2 ofs1 CONC]
              simp only [val.Vlong.injEq]
              rw [concrete_address_addl]
              exact Int64.sub_add_l
                (Int64.repr (caddr + Ptrofs.unsigned ofs1)) i n2
      | Vfloat f2 => simp [Val.addl, psubl_join_common]
      | Vsingle f2 => simp [Val.addl, psubl_join_common]
      | Vptr b2 ofs2 =>
          simpa [Val.addl, Archi.ptr64, psubl_join_common] using
            val_psubl_addl_l (Vptr b1 ofs1) (Vptr b2 ofs2) i

@[rocq_alias psub_join_common_addl_l]
theorem psub_join_common_addl_l (m : mem) (v1 v2 : val) (i : Int.int) :
    psub_join_common m (Val.add v1 (Vint i)) v2 =
      Val.add (psub_join_common m v1 v2) (Vint i) := by
  cases SF : Archi.ptr64 with
  | false =>
      cases v1 with
      | Vundef => cases v2 <;> rfl
      | Vint n1 =>
          cases v2 with
          | Vundef => rfl
          | Vint n2 =>
              simp only [Val.add, psub_join_common, Val.psub, SF,
                Bool.false_eq_true, if_false, val.Vint.injEq]
              exact Int.sub_add_l n1 i n2
          | Vlong n2 => rfl
          | Vfloat f2 => rfl
          | Vsingle f2 => rfl
          | Vptr b2 ofs2 =>
              change psub_join m (Vint (Int.add n1 i)) (Vptr b2 ofs2) =
                Val.add (psub_join m (Vint n1) (Vptr b2 ofs2)) (Vint i)
              cases CONC : PTree.get b2 m.mem_concrete with
              | none =>
                  rw [psub_always_captured1_undef m b2 (Int.add n1 i)
                    ofs2 SF CONC]
                  rw [psub_always_captured1_undef m b2 n1 ofs2 SF CONC]
                  rfl
              | some caddr =>
                  rw [psub_always_captured1' m b2 caddr (Int.add n1 i)
                    ofs2 SF CONC]
                  rw [psub_always_captured1' m b2 caddr n1 ofs2 SF CONC]
                  simp only [Val.add, val.Vint.injEq]
                  exact Int.sub_add_l n1 i
                    (Int.repr (caddr + Ptrofs.unsigned ofs2))
      | Vlong n1 => cases v2 <;> rfl
      | Vfloat f1 => cases v2 <;> rfl
      | Vsingle f1 => cases v2 <;> rfl
      | Vptr b1 ofs1 =>
          cases v2 with
          | Vundef => simp [Val.add, SF, psub_join_common]
          | Vint n2 =>
              simp only [Val.add, SF, Bool.false_eq_true, if_false,
                psub_join_common]
              cases CONC : PTree.get b1 m.mem_concrete with
              | none =>
                  rw [psub_always_captured2_undef m b1 n2
                    (Ptrofs.add ofs1 (Ptrofs.of_int i)) SF CONC]
                  rw [psub_always_captured2_undef m b1 n2 ofs1 SF CONC]
              | some caddr =>
                  rw [psub_always_captured2' m b1 caddr n2
                    (Ptrofs.add ofs1 (Ptrofs.of_int i)) SF CONC]
                  rw [psub_always_captured2' m b1 caddr n2 ofs1 SF CONC]
                  simp only [Val.add, val.Vint.injEq]
                  rw [← Int.sub_add_l]
                  congr 1
                  apply word_ext
                  rw [Ptrofs.add_unsigned]
                  rw [Ptrofs.unsigned_repr_eq]
                  unfold Ptrofs.of_int
                  rw [Ptrofs.unsigned_repr_eq]
                  unfold Int.repr Int.add Int.unsigned Int.intval wordAdd
                  simp only [wordRepr]
                  unfold Ptrofs.modulus Ptrofs.wordsize
                  simp only [SF, Bool.false_eq_true, if_false]
                  rw [_root_.Int.add_emod_emod]
                  rw [_root_.Int.emod_add_emod]
                  congr 1
                  have HIMOD : i.intval % wordModulus 32 = i.intval :=
                    _root_.Int.emod_eq_of_lt i.intrange.1 i.intrange.2
                  rw [HIMOD]
                  omega
          | Vlong n2 => simp [Val.add, SF, psub_join_common]
          | Vfloat f2 => simp [Val.add, SF, psub_join_common]
          | Vsingle f2 => simp [Val.add, SF, psub_join_common]
          | Vptr b2 ofs2 =>
              simp only [Val.add, SF, Bool.false_eq_true, if_false,
                psub_join_common, Val.psub]
              by_cases HB : b1 = b2
              · subst b2
                simp only [if_pos, val.Vint.injEq]
                rw [Ptrofs.sub_add_l]
                apply Ptrofs.agree32_to_int_eq
                exact Ptrofs.agree32_add SF _ _ _ _
                  (Ptrofs.agree32_to_int SF _)
                  (Ptrofs.agree32_of_int SF i)
              · simp only [HB, if_false, Val.add]
  | true =>
      cases v1 with
      | Vundef => cases v2 <;> rfl
      | Vint n1 =>
          cases v2 with
          | Vundef => rfl
          | Vint n2 => simp [psub_join_common, Val.add, Val.psub, SF]
          | Vlong n2 => rfl
          | Vfloat f2 => rfl
          | Vsingle f2 => rfl
          | Vptr b2 ofs2 =>
              cases P2I : Mem.ptr2int b2 (Ptrofs.unsigned ofs2) m <;>
                simp [psub_join_common, psub_join, Val.add, Val.psub,
                  to_ptr_val, to_int_val, Mem.to_ptr, Mem.to_int,
                  Mem.ptr2int_v, option_to_val, SF, P2I, val_join]
      | Vlong n1 => cases v2 <;> rfl
      | Vfloat f1 => cases v2 <;> rfl
      | Vsingle f1 => cases v2 <;> rfl
      | Vptr b1 ofs1 =>
          cases v2 with
          | Vundef => simp [Val.add, SF, psub_join_common]
          | Vint n2 =>
              cases P2I : Mem.ptr2int b1 (Ptrofs.unsigned ofs1) m <;>
                simp [psub_join_common, psub_join, Val.add, Val.psub,
                  to_ptr_val, to_int_val, Mem.to_ptr, Mem.to_int,
                  Mem.ptr2int_v, option_to_val, SF, P2I, val_join]
          | Vlong n2 => simp [Val.add, SF, psub_join_common]
          | Vfloat f2 => simp [Val.add, SF, psub_join_common]
          | Vsingle f2 => simp [Val.add, SF, psub_join_common]
          | Vptr b2 ofs2 =>
              simp [Val.add, Val.psub, SF, psub_join_common]

@[rocq_alias psubl_join_common_addl_r]
theorem psubl_join_common_addl_r (m : mem) (v1 v2 : val) (i : int64) :
    psubl_join_common m v1 (Val.addl v2 (Vlong i)) =
      Val.addl (psubl_join_common m v1 v2) (Vlong (Int64.neg i)) := by
  cases v1 with
  | Vundef => cases v2 <;> rfl
  | Vint n1 => cases v2 <;> rfl
  | Vlong n1 =>
      cases v2 with
      | Vundef => rfl
      | Vint n2 => rfl
      | Vlong n2 =>
          simpa [psubl_join_common] using!
            val_psubl_addl_r (Vlong n1) (Vlong n2) i
      | Vfloat f2 => rfl
      | Vsingle f2 => rfl
      | Vptr b2 ofs2 =>
          simp only [Val.addl, Archi.ptr64, if_true, psubl_join_common]
          cases CONC : PTree.get b2 m.mem_concrete with
          | none =>
              rw [psubl_always_captured1_undef m b2 n1
                (Ptrofs.add ofs2 (Ptrofs.of_int64 i)) CONC]
              rw [psubl_always_captured1_undef m b2 n1 ofs2 CONC]
          | some caddr =>
              rw [psubl_always_captured1' m b2 caddr n1
                (Ptrofs.add ofs2 (Ptrofs.of_int64 i)) CONC]
              rw [psubl_always_captured1' m b2 caddr n1 ofs2 CONC]
              simp only [val.Vlong.injEq]
              rw [concrete_address_addl,
                Int64.add_commut
                  (Int64.repr (caddr + Ptrofs.unsigned ofs2)) i]
              exact Int64.sub_add_r n1 i
                (Int64.repr (caddr + Ptrofs.unsigned ofs2))
  | Vfloat f1 => cases v2 <;> rfl
  | Vsingle f1 => cases v2 <;> rfl
  | Vptr b1 ofs1 =>
      cases v2 with
      | Vundef => rfl
      | Vint n2 => rfl
      | Vlong n2 =>
          simp only [Val.addl, psubl_join_common]
          cases CONC : PTree.get b1 m.mem_concrete with
          | none =>
              rw [psubl_always_captured2_undef m b1 (Int64.add n2 i)
                ofs1 CONC]
              rw [psubl_always_captured2_undef m b1 n2 ofs1 CONC]
          | some caddr =>
              rw [psubl_always_captured2' m b1 caddr (Int64.add n2 i)
                ofs1 CONC]
              rw [psubl_always_captured2' m b1 caddr n2 ofs1 CONC]
              simp only [val.Vlong.injEq]
              rw [Int64.add_commut n2 i]
              exact Int64.sub_add_r
                (Int64.repr (caddr + Ptrofs.unsigned ofs1)) i n2
      | Vfloat f2 => simp [Val.addl, psubl_join_common]
      | Vsingle f2 => simp [Val.addl, psubl_join_common]
      | Vptr b2 ofs2 =>
          simpa [Val.addl, Archi.ptr64, psubl_join_common] using
            val_psubl_addl_r (Vptr b1 ofs1) (Vptr b2 ofs2) i

@[rocq_alias psub_join_common_addl_r]
theorem psub_join_common_addl_r (m : mem) (v1 v2 : val) (i : Int.int) :
    psub_join_common m v1 (Val.add v2 (Vint i)) =
      Val.add (psub_join_common m v1 v2) (Vint (Int.neg i)) := by
  cases SF : Archi.ptr64 with
  | false =>
      cases v1 with
      | Vundef => cases v2 <;> rfl
      | Vint n1 =>
          cases v2 with
          | Vundef => rfl
          | Vint n2 =>
              simp only [Val.add, psub_join_common, Val.psub, SF,
                Bool.false_eq_true, if_false, val.Vint.injEq]
              rw [Int.add_commut n2 i]
              exact Int.sub_add_r n1 i n2
          | Vlong n2 => rfl
          | Vfloat f2 => rfl
          | Vsingle f2 => rfl
          | Vptr b2 ofs2 =>
              simp only [Val.add, SF, Bool.false_eq_true, if_false,
                psub_join_common]
              cases CONC : PTree.get b2 m.mem_concrete with
              | none =>
                  rw [psub_always_captured1_undef m b2 n1
                    (Ptrofs.add ofs2 (Ptrofs.of_int i)) SF CONC]
                  rw [psub_always_captured1_undef m b2 n1 ofs2 SF CONC]
              | some caddr =>
                  rw [psub_always_captured1' m b2 caddr n1
                    (Ptrofs.add ofs2 (Ptrofs.of_int i)) SF CONC]
                  rw [psub_always_captured1' m b2 caddr n1 ofs2 SF CONC]
                  simp only [Val.add, val.Vint.injEq]
                  rw [← Int.sub_add_r]
                  congr 1
                  rw [Int.add_commut]
                  apply word_ext
                  rw [Ptrofs.add_unsigned]
                  rw [Ptrofs.unsigned_repr_eq]
                  unfold Ptrofs.of_int
                  rw [Ptrofs.unsigned_repr_eq]
                  unfold Int.repr Int.add Int.unsigned Int.intval wordAdd
                  simp only [wordRepr]
                  unfold Ptrofs.modulus Ptrofs.wordsize
                  simp only [SF, Bool.false_eq_true, if_false]
                  rw [_root_.Int.add_emod_emod]
                  rw [_root_.Int.emod_add_emod]
                  congr 1
                  have HIMOD : i.intval % wordModulus 32 = i.intval :=
                    _root_.Int.emod_eq_of_lt i.intrange.1 i.intrange.2
                  rw [HIMOD]
                  omega
      | Vlong n1 => cases v2 <;> rfl
      | Vfloat f1 => cases v2 <;> rfl
      | Vsingle f1 => cases v2 <;> rfl
      | Vptr b1 ofs1 =>
          cases v2 with
          | Vundef => rfl
          | Vint n2 =>
              change psub_join m (Vptr b1 ofs1) (Vint (Int.add n2 i)) =
                Val.add (psub_join m (Vptr b1 ofs1) (Vint n2))
                  (Vint (Int.neg i))
              cases CONC : PTree.get b1 m.mem_concrete with
              | none =>
                  rw [psub_always_captured2_undef m b1 (Int.add n2 i)
                    ofs1 SF CONC]
                  rw [psub_always_captured2_undef m b1 n2 ofs1 SF CONC]
                  rfl
              | some caddr =>
                  rw [psub_always_captured2' m b1 caddr (Int.add n2 i)
                    ofs1 SF CONC]
                  rw [psub_always_captured2' m b1 caddr n2 ofs1 SF CONC]
                  simp only [Val.add, val.Vint.injEq]
                  rw [Int.add_commut n2 i]
                  exact Int.sub_add_r
                    (Int.repr (caddr + Ptrofs.unsigned ofs1)) i n2
          | Vlong n2 => rfl
          | Vfloat f2 => rfl
          | Vsingle f2 => rfl
          | Vptr b2 ofs2 =>
              simp only [Val.add, SF, Bool.false_eq_true, if_false,
                psub_join_common, Val.psub]
              by_cases HB : b1 = b2
              · subst b2
                simp only [if_pos, val.Vint.injEq]
                rw [Ptrofs.add_commut ofs2 (Ptrofs.of_int i)]
                rw [Ptrofs.sub_add_r]
                apply Ptrofs.agree32_to_int_eq
                exact Ptrofs.agree32_add SF _ _ _ _
                  (Ptrofs.agree32_to_int SF _)
                  (Ptrofs.agree32_neg SF _ _
                    (Ptrofs.agree32_of_int SF i))
              · simp only [HB, if_false, Val.add]
  | true =>
      cases v1 with
      | Vundef => cases v2 <;> rfl
      | Vint n1 =>
          cases v2 with
          | Vundef => rfl
          | Vint n2 => simp [psub_join_common, Val.add, Val.psub, SF]
          | Vlong n2 => rfl
          | Vfloat f2 => rfl
          | Vsingle f2 => rfl
          | Vptr b2 ofs2 =>
              cases P2I : Mem.ptr2int b2 (Ptrofs.unsigned ofs2) m <;>
                simp [psub_join_common, psub_join, Val.add, Val.psub,
                  to_ptr_val, to_int_val, Mem.to_ptr, Mem.to_int,
                  Mem.ptr2int_v, option_to_val, SF, P2I, val_join]
      | Vlong n1 => cases v2 <;> rfl
      | Vfloat f1 => cases v2 <;> rfl
      | Vsingle f1 => cases v2 <;> rfl
      | Vptr b1 ofs1 =>
          cases v2 with
          | Vundef => rfl
          | Vint n2 =>
              cases P2I : Mem.ptr2int b1 (Ptrofs.unsigned ofs1) m <;>
                simp [psub_join_common, psub_join, Val.add, Val.psub,
                  to_ptr_val, to_int_val, Mem.to_ptr, Mem.to_int,
                  Mem.ptr2int_v, option_to_val, SF, P2I, val_join]
          | Vlong n2 => rfl
          | Vfloat f2 => rfl
          | Vsingle f2 => rfl
          | Vptr b2 ofs2 =>
              simp [Val.add, Val.psub, SF, psub_join_common]

@[rocq_alias memory_block_concretize]
def memory_block_concretize (m m' : mem) : Prop :=
  m.mem_contents = m'.mem_contents ∧
  m.mem_access = m'.mem_access ∧
  m.nextblock = m'.nextblock ∧
  (∀ b addr, PTree.get b m.mem_concrete = some addr →
    PTree.get b m'.mem_concrete = some addr) ∧
  (∀ b, Mem.valid_block m b →
    ∃ addr, PTree.get b m'.mem_concrete = some addr)

@[rocq_alias valid_pointer_frag]
def valid_pointer_frag (q : quantity) (n : Nat) : Bool :=
  if Archi.ptr64 then
    @decide (q = Q64) (quantity_eq q Q64) && decide (n < 8)
  else
    @decide (q = Q32) (quantity_eq q Q32) && decide (n < 4)

@[rocq_alias memval_intptr_lbd]
def memval_intptr_lbd (m : mem) (mv mv' : memval) : Prop :=
  match mv with
  | memval.Fragment (Vptr b _) q n =>
      if valid_pointer_frag q n && Mem.is_valid m b then
        memval_intptr m mv mv' ∧ is_byte_mv mv' = true
      else mv = mv'
  | memval.Fragment Vundef _ _ => mv = mv'
  | memval.Undef => mv = mv'
  | _ => memval_intptr m mv mv'

@[rocq_alias memval_intptr_lbd_func]
def memval_intptr_lbd_func (m : mem) (mv : memval) : memval :=
  match mv with
  | memval.Fragment (Vptr b ofs) q n =>
      if valid_pointer_frag q n && Mem.is_valid m b then
        match Mem.to_int (Vptr b ofs) m with
        | some v =>
            match (rev_if_be_mv (encode_val Mptr v))[n]? with
            | some bt => bt
            | none => memval.Undef
        | none => memval.Undef
      else mv
  | memval.Fragment Vundef _ _ => mv
  | memval.Undef => mv
  | _ => mv

@[rocq_alias memory_concretize_contents]
def memory_concretize_contents (m m' : mem) : Prop :=
  m.mem_access = m'.mem_access ∧
  m.nextblock = m'.nextblock ∧
  m.mem_concrete = m'.mem_concrete ∧
  ∀ b ofs,
    memval_intptr_lbd m'
      (ZMap.get ofs (PMap.get b m.mem_contents))
      (ZMap.get ofs (PMap.get b m'.mem_contents))

@[rocq_alias perm_concrete_extends]
theorem perm_concrete_extends (m1 m2 : mem) (b : block)
    (ofs : _root_.Int) (k : perm_kind) (p : permission)
    (CE : concrete_extends m1 m2) (PERM : Mem.perm m1 b ofs k p) :
    Mem.perm m2 b ofs k p :=
  CE.extended_access b ofs k p PERM

@[rocq_alias range_perm_concrete_extends]
theorem range_perm_concrete_extends (m1 m2 : mem) (b : block)
    (lo hi : _root_.Int) (k : perm_kind) (p : permission)
    (CE : concrete_extends m1 m2) (PERM : Mem.range_perm m1 b lo hi k p) :
    Mem.range_perm m2 b lo hi k p := by
  intro ofs LO HI
  exact CE.extended_access b ofs k p (PERM ofs LO HI)

@[rocq_alias valid_access_concrete_extends]
theorem valid_access_concrete_extends (m1 m2 : mem) (chunk : memory_chunk)
    (b : block) (ofs : _root_.Int) (p : permission)
    (CE : concrete_extends m1 m2)
    (ACCESS : Mem.valid_access m1 chunk b ofs p) :
    Mem.valid_access m2 chunk b ofs p := by
  exact ⟨range_perm_concrete_extends m1 m2 b ofs
    (ofs + size_chunk chunk) Cur p CE ACCESS.1, ACCESS.2⟩

@[rocq_alias same_conc_val_intptr]
theorem same_conc_val_intptr (m1 m2 : mem) (v1 v2 : val)
    (SAME : m1.mem_concrete = m2.mem_concrete)
    (BIND : val_intptr m1 v1 v2) : val_intptr m2 v1 v2 := by
  cases BIND with
  | val_intptr_int i => exact val_intptr_int i
  | val_intptr_long i => exact val_intptr_long i
  | val_intptr_float f => exact val_intptr_float f
  | val_intptr_single f => exact val_intptr_single f
  | val_intptr_ptr_ptr b ofs => exact val_intptr_ptr_ptr b ofs
  | val_intptr_ptr_int i b ofs BIT TOINT =>
      apply val_intptr_ptr_int i b ofs BIT
      unfold Mem.to_int Mem.ptr2int_v Mem.ptr2int at TOINT ⊢
      rw [← SAME]
      exact TOINT
  | val_intptr_ptr_long i b ofs BIT TOINT =>
      apply val_intptr_ptr_long i b ofs BIT
      unfold Mem.to_int Mem.ptr2int_v Mem.ptr2int at TOINT ⊢
      rw [← SAME]
      exact TOINT
  | val_intptr_undef => exact val_intptr_undef _

@[rocq_alias store_val_intptr]
theorem store_val_intptr (chunk : memory_chunk) (m1 m2 : mem)
    (b : block) (ofs : _root_.Int) (v v1 v2 : val)
    (STORE : Mem.store chunk m1 b ofs v = some m2)
    (BIND : val_intptr m1 v1 v2) : val_intptr m2 v1 v2 :=
  same_conc_val_intptr m1 m2 v1 v2
    (Mem.concrete_store chunk m1 m2 b ofs v STORE) BIND

@[rocq_alias free_val_intptr]
theorem free_val_intptr (m1 m2 : mem) (b : block) (lo hi : _root_.Int)
    (v1 v2 : val) (FREE : Mem.free m1 b lo hi = some m2)
    (BIND : val_intptr m1 v1 v2) : val_intptr m2 v1 v2 :=
  same_conc_val_intptr m1 m2 v1 v2
    (Mem.concrete_free m1 b lo hi m2 FREE) BIND

@[rocq_alias alloc_val_intptr]
theorem alloc_val_intptr (m1 m2 : mem) (b : block) (lo hi : _root_.Int)
    (v1 v2 : val) (ALLOC : Mem.alloc m1 lo hi = (m2, b))
    (BIND : val_intptr m1 v1 v2) : val_intptr m2 v1 v2 :=
  same_conc_val_intptr m1 m2 v1 v2
    (Mem.concrete_alloc m1 lo hi m2 b ALLOC) BIND

@[rocq_alias same_concrete_memval_intptr]
theorem same_concrete_memval_intptr (m1 m2 : mem) (mv1 mv2 : memval)
    (SAME : m1.mem_concrete = m2.mem_concrete)
    (BIND : memval_intptr m1 mv1 mv2) : memval_intptr m2 mv1 mv2 := by
  cases BIND with
  | memval_intptr_byte n => exact memval_intptr_byte n
  | memval_intptr_byte_frag64 b ofs i bl bt n BIT TOINT ENCODE NTH =>
      apply memval_intptr_byte_frag64 b ofs i bl bt n BIT
      · unfold Mem.to_int Mem.ptr2int_v Mem.ptr2int at TOINT ⊢
        rw [← SAME]
        exact TOINT
      · exact ENCODE
      · exact NTH
  | memval_intptr_byte_frag32 b ofs i bl bt n BIT TOINT ENCODE NTH =>
      apply memval_intptr_byte_frag32 b ofs i bl bt n BIT
      · unfold Mem.to_int Mem.ptr2int_v Mem.ptr2int at TOINT ⊢
        rw [← SAME]
        exact TOINT
      · exact ENCODE
      · exact NTH
  | memval_intptr_frag v1 v2 q n BIND =>
      exact memval_intptr_frag v1 v2 q n
        (same_conc_val_intptr m1 m2 v1 v2 SAME BIND)
  | memval_intptr_undef_frag q n =>
      exact memval_intptr_undef_frag q n _
  | memval_intptr_undef => exact memval_intptr_undef _

@[rocq_alias same_concrete_memval_intptr_list]
theorem same_concrete_memval_intptr_list (m1 m2 : mem)
    (mvl1 mvl2 : List memval) (SAME : m1.mem_concrete = m2.mem_concrete)
    (BIND : List.Forall₂ (memval_intptr m1) mvl1 mvl2) :
    List.Forall₂ (memval_intptr m2) mvl1 mvl2 := by
  induction BIND with
  | nil => exact List.Forall₂.nil
  | cons HEAD TAIL IH =>
      exact List.Forall₂.cons
        (same_concrete_memval_intptr m1 m2 _ _ SAME HEAD) IH

@[rocq_alias concrete_extends_perm]
theorem concrete_extends_perm (m1 m2 : mem) (b : block)
    (ofs : _root_.Int) (k : perm_kind) (p : permission)
    (CE : concrete_extends m1 m2) (PERM : Mem.perm m1 b ofs k p) :
    Mem.perm m2 b ofs k p :=
  CE.extended_access b ofs k p PERM

@[rocq_alias concrete_extends_range_perm]
theorem concrete_extends_range_perm (m1 m2 : mem) (b : block)
    (lo hi : _root_.Int) (k : perm_kind) (p : permission)
    (CE : concrete_extends m1 m2) (PERM : Mem.range_perm m1 b lo hi k p) :
    Mem.range_perm m2 b lo hi k p := by
  intro ofs LO HI
  exact CE.extended_access b ofs k p (PERM ofs LO HI)

@[rocq_alias getN_concrete_extends]
theorem getN_concrete_extends (m1 m2 : mem) (b : block)
    (ofs : _root_.Int) (n : Nat) (CE : concrete_extends m1 m2)
    (PERM : Mem.range_perm m1 b ofs (ofs + n) Cur Readable) :
    List.Forall₂ (memval_intptr m2)
      (Mem.getN n ofs (PMap.get b m1.mem_contents))
      (Mem.getN n ofs (PMap.get b m2.mem_contents)) := by
  induction n generalizing ofs with
  | zero => exact List.Forall₂.nil
  | succ n IH =>
      simp only [Mem.getN]
      apply List.Forall₂.cons
      · exact same_concrete_memval_intptr m2 m2 _ _ rfl
          (CE.extended_contents b ofs (PERM ofs (by omega) (by omega)))
      · apply IH
        intro q LO HI
        exact PERM q (by omega) (by omega)

private theorem forall₂_inj_bytes_eq (m : mem) (bl : List byte)
    (vl : List memval)
    (BIND : List.Forall₂ (memval_intptr m) (inj_bytes bl) vl) :
    vl = inj_bytes bl := by
  induction bl generalizing vl with
  | nil =>
      cases BIND
      rfl
  | cons b bl IH =>
      simp only [inj_bytes, List.map_cons] at BIND ⊢
      cases BIND with
      | cons HEAD TAIL =>
          cases HEAD
          simp only [List.cons.injEq]
          exact ⟨True.intro, IH _ TAIL⟩

@[rocq_alias byte_memval_intptr_byte]
theorem byte_memval_intptr_byte (m2 : mem) (vl1 vl2 : List memval)
    (bl1 : List byte) (BIND : List.Forall₂ (memval_intptr m2) vl1 vl2)
    (PB1 : proj_bytes vl1 = some bl1) :
    ∃ bl2, proj_bytes vl2 = some bl2 ∧ bl1 = bl2 := by
  have SRC : vl1 = inj_bytes bl1 := inj_proj_bytes vl1 bl1 PB1
  subst vl1
  have TGT : vl2 = inj_bytes bl1 := forall₂_inj_bytes_eq m2 bl1 vl2 BIND
  subst vl2
  exact ⟨bl1, proj_inj_bytes bl1, rfl⟩

@[rocq_alias inj_bytes_all_bytes]
theorem inj_bytes_all_bytes (bl : List byte) :
    (inj_bytes bl).all is_byte_mv = true := by
  induction bl with
  | nil => rfl
  | cons b bl IH =>
      simpa only [inj_bytes, List.map_cons, List.all_cons, is_byte_mv,
        Bool.true_and] using IH

@[rocq_alias setN_concrete_extends]
theorem setN_concrete_extends (access : _root_.Int → Prop) (m : mem)
    (vl1 vl2 : List memval)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (p : _root_.Int) (c1 c2 : ZMap.t memval)
    (SRC : ∀ q, access q →
      memval_intptr m (ZMap.get q c1) (ZMap.get q c2)) :
    ∀ q, access q →
      memval_intptr m
        (ZMap.get q (Mem.setN vl1 p c1))
        (ZMap.get q (Mem.setN vl2 p c2)) := by
  intro q ACCESS
  induction BIND generalizing p c1 c2 with
  | nil => exact SRC q ACCESS
  | cons HEAD TAIL IH =>
      simp only [Mem.setN]
      apply IH (p := p + 1)
      intro q' ACCESS'
      rw [ZMap.gsspec, ZMap.gsspec]
      by_cases EQ : q' = p
      · simp only [EQ, if_pos]
        exact HEAD
      · simp only [EQ, if_neg]
        exact SRC q' ACCESS'

@[rocq_alias proj_bytes_binded]
theorem proj_bytes_binded (m : mem) (vl1 vl2 : List memval)
    (bl : List byte) (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (BYTES : proj_bytes vl1 = some bl) : proj_bytes vl2 = some bl := by
  rcases byte_memval_intptr_byte m vl1 vl2 bl BIND BYTES with
    ⟨bl2, TARGET, EQ⟩
  subst bl2
  exact TARGET

@[rocq_alias intptr_val_intptr_intptr]
theorem intptr_val_intptr_intptr (m : mem) (vl1 vl2 : List memval)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (IP : vl1.all Mem.is_intptr_mv = true) :
    vl2.all Mem.is_intptr_mv = true := by
  induction BIND with
  | nil => rfl
  | cons HEAD TAIL IH =>
      simp only [List.all_cons, Bool.and_eq_true] at IP ⊢
      rcases IP with ⟨IPHEAD, IPTAIL⟩
      constructor
      · cases HEAD <;> simp_all [Mem.is_intptr_mv]
        rename_i BINDV
        cases BINDV <;> simp_all [Mem.is_intptr_mv]
      · exact IH IPTAIL

@[rocq_alias bytes_binded_bytes]
theorem bytes_binded_bytes (m : mem) (vl1 vl2 : List memval)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (BYTE : vl1.all is_byte_mv = true) :
    vl2.all is_byte_mv = true ∧ vl1 = vl2 := by
  have ALL : ∀ vl : List memval, vl.all is_byte_mv = true →
      ∃ bl, proj_bytes vl = some bl := by
    intro vl
    induction vl with
    | nil =>
        intro _
        exact ⟨[], rfl⟩
    | cons mv vl IH =>
        intro BYTES
        simp only [List.all_cons, Bool.and_eq_true] at BYTES
        rcases BYTES with ⟨HEAD, TAIL⟩
        cases mv with
        | Undef => contradiction
        | Fragment v q n => contradiction
        | Byte b =>
            rcases IH TAIL with ⟨bl, PROJ⟩
            exact ⟨b :: bl, by simp only [proj_bytes, PROJ, Option.map_some]⟩
  rcases ALL vl1 BYTE with ⟨bl, PROJ⟩
  have SOURCE : vl1 = inj_bytes bl := inj_proj_bytes vl1 bl PROJ
  subst vl1
  have EQ := forall₂_inj_bytes_eq m bl vl2 BIND
  subst vl2
  exact ⟨inj_bytes_all_bytes bl, rfl⟩

@[rocq_alias ptrlike_binded_ptrlike]
theorem ptrlike_binded_ptrlike (m : mem) (vl1 vl2 : List memval)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (PL : vl1.all Mem.is_ptrlike_mv = true) :
    vl2.all Mem.is_ptrlike_mv = true := by
  induction BIND with
  | nil => rfl
  | cons HEAD TAIL IH =>
      simp only [List.all_cons, Bool.and_eq_true] at PL ⊢
      rcases PL with ⟨PLHEAD, PLTAIL⟩
      constructor
      · cases HEAD <;> simp_all [Mem.is_ptrlike_mv, Mem.is_intptr_mv,
          is_ptr_mv, is_byte_mv]
        rename_i BINDV
        cases BINDV <;> simp_all [Mem.is_ptrlike_mv, Mem.is_intptr_mv,
          is_ptr_mv, is_byte_mv]
      · exact IH PLTAIL

@[rocq_alias notptr_binded_notptr]
theorem notptr_binded_notptr (m : mem) (vl1 vl2 : List memval)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (PTRL : vl1.all Mem.is_ptrlike_mv = true)
    (IP : vl1.all is_ptr_mv = false) :
    vl2.all is_ptr_mv = false := by
  have notptr_head : ∀ {mv1 mv2 : memval},
      memval_intptr m mv1 mv2 →
      Mem.is_ptrlike_mv mv1 = true →
      is_ptr_mv mv1 = false →
      is_ptr_mv mv2 = false := by
    intro mv1 mv2 HEAD PTRLHEAD IPHEAD
    cases HEAD with
    | memval_intptr_byte => rfl
    | memval_intptr_byte_frag64 b ofs i bl bt n BIT TOINT ENCODE NTH =>
        simp only [is_ptr_mv, BIT, if_pos, decide_true] at IPHEAD
        cases IPHEAD
    | memval_intptr_byte_frag32 b ofs i bl bt n BIT TOINT ENCODE NTH =>
        simp only [is_ptr_mv, BIT, Bool.false_eq_true, if_neg,
          decide_true] at IPHEAD
        cases IPHEAD
    | memval_intptr_frag v1 v2 q n BINDV =>
        cases BINDV with
        | val_intptr_int => exact IPHEAD
        | val_intptr_long => exact IPHEAD
        | val_intptr_float => exact IPHEAD
        | val_intptr_single => exact IPHEAD
        | val_intptr_ptr_ptr => exact IPHEAD
        | val_intptr_ptr_int => rfl
        | val_intptr_ptr_long => rfl
        | val_intptr_undef =>
            simp only [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
              is_byte_mv, Bool.false_or] at PTRLHEAD
            cases PTRLHEAD
    | memval_intptr_undef_frag =>
        simp only [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
          is_byte_mv, Bool.false_or] at PTRLHEAD
        cases PTRLHEAD
    | memval_intptr_undef =>
        simp only [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
          is_byte_mv, Bool.false_or] at PTRLHEAD
        cases PTRLHEAD
  induction BIND with
  | nil => simp only [List.all_nil, Bool.true_eq_false] at IP
  | cons HEAD TAIL IH =>
      rename_i a b l1 l2
      simp only [List.all_cons, Bool.and_eq_true_iff] at PTRL
      rcases PTRL with ⟨PTRLHEAD, PTRLTAIL⟩
      rw [List.all_cons, Bool.and_eq_false_iff] at IP
      rcases IP with IPHEAD | IPTAIL
      · have TARGET_HEAD : is_ptr_mv b = false := by
          exact notptr_head HEAD PTRLHEAD IPHEAD
        simp only [List.all_cons, TARGET_HEAD, Bool.false_and]
      · have TARGET_TAIL := IH PTRLTAIL IPTAIL
        simp only [List.all_cons, TARGET_TAIL, Bool.and_false]

@[rocq_alias mixed_bind_mixed]
theorem mixed_bind_mixed (m : mem) (vl1 vl2 : List memval)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (MIX : Mem.is_mixed_mvs vl1 = true) :
    Mem.is_mixed_mvs vl2 = true := by
  unfold Mem.is_mixed_mvs at MIX ⊢
  rw [Bool.and_eq_true_iff] at MIX ⊢
  rcases MIX with ⟨PTRL, NOTPTR⟩
  have IP : vl1.all is_ptr_mv = false := by
    cases H : vl1.all is_ptr_mv <;> simp_all
  have PTRL' := ptrlike_binded_ptrlike m vl1 vl2 BIND PTRL
  have IP' := notptr_binded_notptr m vl1 vl2 BIND PTRL IP
  exact ⟨PTRL', by simp only [IP', Bool.not_false]⟩

@[rocq_alias normalize_check_bind_normalize_check]
theorem normalize_check_bind_normalize_check (chunk : memory_chunk)
    (m1 m2 : mem) (vl1 vl2 : List memval)
    (CE : concrete_extends m1 m2)
    (BIND : List.Forall₂ (memval_intptr m2) vl1 vl2)
    (MIX : Mem.normalize_check chunk vl1 = true) :
    Mem.normalize_check chunk vl2 = true := by
  cases chunk <;>
    simp only [Mem.normalize_check, Bool.and_eq_true_iff,
      Bool.false_eq_true] at MIX ⊢
  all_goals exact ⟨MIX.1, mixed_bind_mixed m2 vl1 vl2 BIND MIX.2⟩

@[rocq_alias check_value_is_ptr]
theorem check_value_is_ptr (n : Nat) (b : block) (ofs : ptrofs)
    (vl : List memval)
    (CHECK : check_value n (Vptr b ofs) Q64 vl = true) :
    vl.all is_ptr_mv = true := by
  induction n generalizing vl with
  | zero =>
      cases vl with
      | nil => rfl
      | cons mv vl =>
          simp only [check_value, Bool.false_eq_true] at CHECK
  | succ n IH =>
      cases vl with
      | nil =>
          simp only [check_value, Bool.false_eq_true] at CHECK
      | cons mv vl =>
          cases mv with
          | Undef =>
              simp only [check_value, Bool.false_eq_true] at CHECK
          | Byte bt =>
              simp only [check_value, Bool.false_eq_true] at CHECK
          | Fragment v q k =>
              simp only [check_value, Bool.and_eq_true_iff,
                decide_eq_true_eq] at CHECK
              rcases CHECK with ⟨⟨⟨VALUE, QUANTITY⟩, INDEX⟩, TAIL⟩
              subst v
              subst q
              subst k
              simp only [List.all_cons, is_ptr_mv, Archi.ptr64,
                if_pos, decide_true, Bool.true_and]
              exact IH vl TAIL

@[rocq_alias check_value_not_ptrlike]
theorem check_value_not_ptrlike (n' n : Nat) (v : val)
    (vl : List memval)
    (NOTPTR : Mem.is_ptrlike_mv (memval.Fragment v Q64 n') = false)
    (CHECK : check_value n v Q64 vl = true) :
    vl.all (fun mv => !Mem.is_ptrlike_mv mv) = true := by
  induction n generalizing vl with
  | zero =>
      cases vl with
      | nil => rfl
      | cons mv vl =>
          simp only [check_value, Bool.false_eq_true] at CHECK
  | succ n IH =>
      cases vl with
      | nil =>
          simp only [check_value, Bool.false_eq_true] at CHECK
      | cons mv vl =>
          cases mv with
          | Undef =>
              simp only [check_value, Bool.false_eq_true] at CHECK
          | Byte bt =>
              simp only [check_value, Bool.false_eq_true] at CHECK
          | Fragment v' q k =>
              simp only [check_value, Bool.and_eq_true_iff,
                decide_eq_true_eq] at CHECK
              rcases CHECK with ⟨⟨⟨VALUE, QUANTITY⟩, INDEX⟩, TAIL⟩
              subst v'
              subst q
              subst k
              have HEAD_EQ :
                  Mem.is_ptrlike_mv (memval.Fragment v Q64 n) =
                    Mem.is_ptrlike_mv (memval.Fragment v Q64 n') := by
                cases v <;> rfl
              simp only [List.all_cons, HEAD_EQ, NOTPTR,
                Bool.not_false, Bool.true_and]
              exact IH vl TAIL

private theorem rev_inj_bytes_get_is_byte (bl : List byte) (n : Nat)
    (mv : memval)
    (GET : (rev_if_be_mv (inj_bytes bl))[n]? = some mv) :
    is_byte_mv mv = true := by
  have ALL : (rev_if_be_mv (inj_bytes bl)).all is_byte_mv = true := by
    simpa only [rev_if_be_mv, Archi.big_endian, Bool.false_eq_true,
      if_false, List.all_reverse] using inj_bytes_all_bytes bl
  exact (List.all_eq_true.mp ALL) mv (List.mem_of_getElem? GET)

private theorem decodeNormalizeMv_byte_or_same (m : mem) (mv : memval) :
    is_byte_mv (Mem.decodeNormalizeMv m mv) = true ∨
      Mem.decodeNormalizeMv m mv = mv := by
  cases mv with
  | Undef => exact Or.inr rfl
  | Byte b => exact Or.inl rfl
  | Fragment v q n =>
      cases v with
      | Vundef => exact Or.inr rfl
      | Vint i =>
          simp only [Mem.decodeNormalizeMv, Mem.to_int, Mem.val2chunk,
            encode_val]
          cases GET : (rev_if_be_mv
              (inj_bytes (encode_int 4 (Int.unsigned i))))[n]? with
          | none => exact Or.inr rfl
          | some mv =>
              exact Or.inl (rev_inj_bytes_get_is_byte _ n mv GET)
      | Vlong i =>
          simp only [Mem.decodeNormalizeMv, Mem.to_int, Mem.val2chunk,
            encode_val]
          cases GET : (rev_if_be_mv
              (inj_bytes (encode_int 8 (Int64.unsigned i))))[n]? with
          | none => exact Or.inr rfl
          | some mv =>
              exact Or.inl (rev_inj_bytes_get_is_byte _ n mv GET)
      | Vfloat f => exact Or.inr rfl
      | Vsingle f => exact Or.inr rfl
      | Vptr b ofs =>
          simp only [Mem.decodeNormalizeMv, Mem.to_int, Mem.ptr2int_v]
          cases PTR : Mem.ptr2int b (Ptrofs.unsigned ofs) m with
          | none => exact Or.inr rfl
          | some z =>
              simp only [PTR, Archi.ptr64, if_pos, Mem.val2chunk,
                encode_val]
              cases GET : (rev_if_be_mv
                  (inj_bytes
                    (encode_int 8 (Int64.unsigned (Int64.repr z)))))[n]? with
              | none => exact Or.inr rfl
              | some mv =>
                  exact Or.inl (rev_inj_bytes_get_is_byte _ n mv GET)

private theorem decodeNormalizeMv_ptrlike (m : mem) (mv : memval)
    (PTRL : Mem.is_ptrlike_mv mv = true) :
    Mem.is_ptrlike_mv (Mem.decodeNormalizeMv m mv) = true := by
  rcases decodeNormalizeMv_byte_or_same m mv with BYTE | SAME
  · unfold Mem.is_ptrlike_mv
    rw [BYTE]
    simp only [Bool.or_true]
  · rw [SAME]
    exact PTRL

private theorem decodeNormalizeMv_ptr_source (m : mem) (mv : memval)
    (PTR : is_ptr_mv (Mem.decodeNormalizeMv m mv) = true) :
    is_ptr_mv mv = true := by
  rcases decodeNormalizeMv_byte_or_same m mv with BYTE | SAME
  · cases OUT : Mem.decodeNormalizeMv m mv with
    | Undef =>
        simp only [OUT, is_byte_mv, Bool.false_eq_true] at BYTE
    | Byte b =>
        simp only [OUT, is_ptr_mv, Bool.false_eq_true] at PTR
    | Fragment v q n =>
        simp only [OUT, is_byte_mv, Bool.false_eq_true] at BYTE
  · rw [SAME] at PTR
    exact PTR

@[rocq_alias normalize_fail]
theorem normalize_fail (chunk : memory_chunk) (m : mem)
    (vl : List memval)
    (MIX : Mem.normalize_check chunk vl = true)
    (FAIL : (Mem.normalize_mvs chunk m vl).all is_byte_mv = false) :
    decode_val chunk (Mem.normalize_mvs chunk m vl) = Vundef := by
  have NORMALIZED :
      Mem.normalize_mvs chunk m vl =
        vl.map (Mem.decodeNormalizeMv m) := by
    unfold Mem.normalize_mvs
    rw [MIX]
    rfl
  rw [NORMALIZED] at FAIL ⊢
  have LEN : 0 < vl.length := by
    cases vl with
    | nil =>
        simp only [List.map_nil, List.all_nil, Bool.true_eq_false] at FAIL
    | cons mv vl => simp only [List.length_cons, Nat.zero_lt_succ]
  have CHUNK : chunk = Mint64 ∨ chunk = Many64 := by
    cases chunk with
    | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned |
        Mint32 | Mfloat32 | Mfloat64 | Many32 =>
        simp only [Mem.normalize_check, Archi.ptr64, Bool.not_true,
          Bool.false_and, Bool.false_eq_true] at MIX
    | Mint64 => exact Or.inl rfl
    | Many64 => exact Or.inr rfl
  have SOURCE_MIX : Mem.is_mixed_mvs vl = true := by
    rcases CHUNK with rfl | rfl <;>
      simpa only [Mem.normalize_check, Archi.ptr64,
        Bool.true_and] using MIX
  unfold Mem.is_mixed_mvs at SOURCE_MIX
  rw [Bool.and_eq_true_iff] at SOURCE_MIX
  rcases SOURCE_MIX with ⟨SOURCE_PTRL, SOURCE_NOTPTR⟩
  have SOURCE_PTR_FALSE : vl.all is_ptr_mv = false := by
    cases PTR : vl.all is_ptr_mv <;> simp_all
  have TARGET_PTRL :
      (vl.map (Mem.decodeNormalizeMv m)).all Mem.is_ptrlike_mv = true := by
    apply List.all_eq_true.mpr
    intro target TARGET_IN
    rcases List.mem_map.mp TARGET_IN with ⟨source, SOURCE_IN, rfl⟩
    have SOURCE_HEAD :=
      (List.all_eq_true.mp SOURCE_PTRL) source SOURCE_IN
    exact decodeNormalizeMv_ptrlike m source SOURCE_HEAD
  have TARGET_PTR_FALSE :
      (vl.map (Mem.decodeNormalizeMv m)).all is_ptr_mv = false := by
    cases TARGET_PTR :
        (vl.map (Mem.decodeNormalizeMv m)).all is_ptr_mv with
    | false => rfl
    | true =>
        have SOURCE_PTR : vl.all is_ptr_mv = true := by
          apply List.all_eq_true.mpr
          intro source SOURCE_IN
          have TARGET_HEAD :=
            (List.all_eq_true.mp TARGET_PTR)
              (Mem.decodeNormalizeMv m source)
              (List.mem_map.mpr ⟨source, SOURCE_IN, rfl⟩)
          exact decodeNormalizeMv_ptr_source m source TARGET_HEAD
        rw [SOURCE_PTR_FALSE] at SOURCE_PTR
        contradiction
  cases TARGET_INTPTR :
      (vl.map (Mem.decodeNormalizeMv m)).all Mem.is_intptr_mv with
  | true =>
      exact Mem.normalized_intptr_undef chunk m vl LEN MIX TARGET_INTPTR
  | false =>
      apply Mem.mixed_decode_val_undefs
      unfold Mem.is_mixed_mvs_old
      simp only [TARGET_PTRL, FAIL, TARGET_PTR_FALSE, TARGET_INTPTR,
        Bool.not_false, Bool.and_true]

@[rocq_alias not_ptrlike_not_normalize]
theorem not_ptrlike_not_normalize (chunk : memory_chunk)
    (vl : List memval)
    (PTRL : vl.all Mem.is_ptrlike_mv = false) :
    Mem.normalize_check chunk vl = false := by
  unfold Mem.normalize_check Mem.is_mixed_mvs
  rw [PTRL]
  cases chunk <;> simp only [Bool.false_and, Bool.and_false]

@[rocq_alias remove_inj_byte]
theorem remove_inj_byte (l1 l2 : List byte)
    (BYTE : l1.map memval.Byte = l2.map memval.Byte) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => rfl
      | cons b l2 => cases BYTE
  | cons b1 l1 IH =>
      cases l2 with
      | nil => cases BYTE
      | cons b2 l2 =>
          simp only [List.map_cons, List.cons.injEq] at BYTE
          rcases BYTE with ⟨HEAD, TAIL⟩
          have : b1 = b2 := memval.Byte.inj HEAD
          subst b2
          rw [IH l2 TAIL]

@[rocq_alias load_result_binded]
theorem load_result_binded (chunk : memory_chunk) (m : mem)
    (v1 v2 : val) (BIND : val_intptr m v1 v2) :
    val_intptr m (Val.load_result chunk v1) (Val.load_result chunk v2) := by
  cases BIND with
  | val_intptr_int i => exact val_intptr_refl m _
  | val_intptr_long i => exact val_intptr_refl m _
  | val_intptr_float f => exact val_intptr_refl m _
  | val_intptr_single f => exact val_intptr_refl m _
  | val_intptr_ptr_ptr b ofs => exact val_intptr_refl m _
  | val_intptr_ptr_int i b ofs BIT TOINT =>
      simp only [Archi.ptr64, Bool.true_eq_false] at BIT
  | val_intptr_ptr_long i b ofs BIT TOINT =>
      cases chunk <;> simp only [Val.load_result, Archi.ptr64, if_pos]
      all_goals first
        | exact val_intptr_ptr_long i b ofs BIT TOINT
        | exact val_intptr_refl m _
  | val_intptr_undef v =>
      cases chunk <;> simp only [Val.load_result] <;>
        exact val_intptr_undef _

@[rocq_alias proj_bytes_Some_bytes]
theorem proj_bytes_Some_bytes (vl : List memval) (bl : List byte)
    (BYTES : proj_bytes vl = some bl) :
    vl.all is_byte_mv = true := by
  induction vl generalizing bl with
  | nil => rfl
  | cons mv vl IH =>
      cases mv with
      | Undef => cases BYTES
      | Fragment v q n => cases BYTES
      | Byte b =>
          simp only [proj_bytes] at BYTES
          cases PROJ : proj_bytes vl with
          | none =>
              simp only [PROJ, Option.map_none] at BYTES
              cases BYTES
          | some tail =>
              have TAIL : vl.all is_byte_mv = true := IH tail PROJ
              simp only [List.all_cons, is_byte_mv, TAIL,
                Bool.true_and]

private theorem is_ptr_mv_true_shape (v : val) (q : quantity) (n : Nat)
    (PTR : is_ptr_mv (memval.Fragment v q n) = true) :
    ∃ b ofs, v = Vptr b ofs ∧ q = Q64 := by
  cases v with
  | Vundef => contradiction
  | Vint i => contradiction
  | Vlong i => contradiction
  | Vfloat f => contradiction
  | Vsingle f => contradiction
  | Vptr b ofs =>
      have Q : q = Q64 := by
        simpa only [is_ptr_mv, Archi.ptr64, if_pos,
          decide_eq_true_eq] using PTR
      exact ⟨b, ofs, rfl, Q⟩

private theorem val_intptr_ptr_target_ptr_eq (m : mem)
    (b : block) (ofs : ptrofs) (v : val)
    (BIND : val_intptr m (Vptr b ofs) v)
    (PTR : ∃ b' ofs', v = Vptr b' ofs') :
    v = Vptr b ofs := by
  cases BIND with
  | val_intptr_ptr_ptr => rfl
  | val_intptr_ptr_int =>
      rcases PTR with ⟨b', ofs', PTR⟩
      cases PTR
  | val_intptr_ptr_long =>
      rcases PTR with ⟨b', ofs', PTR⟩
      cases PTR

private theorem memval_intptr_ptr_target_ptr_eq (m : mem)
    (b : block) (ofs : ptrofs) (n : Nat) (mv : memval)
    (BIND : memval_intptr m
      (memval.Fragment (Vptr b ofs) Q64 n) mv)
    (PTR : is_ptr_mv mv = true) :
    mv = memval.Fragment (Vptr b ofs) Q64 n := by
  cases BIND with
  | memval_intptr_byte_frag64 => contradiction
  | memval_intptr_frag v1 v2 q k BINDV =>
      cases SHAPE : v2 with
      | Vundef =>
          simp only [SHAPE, is_ptr_mv, Bool.false_eq_true] at PTR
      | Vint i =>
          simp only [SHAPE, is_ptr_mv, Bool.false_eq_true] at PTR
      | Vlong i =>
          simp only [SHAPE, is_ptr_mv, Bool.false_eq_true] at PTR
      | Vfloat f =>
          simp only [SHAPE, is_ptr_mv, Bool.false_eq_true] at PTR
      | Vsingle f =>
          simp only [SHAPE, is_ptr_mv, Bool.false_eq_true] at PTR
      | Vptr b' ofs' =>
          have BINDV' :
              val_intptr m (Vptr b ofs) (Vptr b' ofs') := by
            simpa only [SHAPE] using BINDV
          have TARGET : Vptr b' ofs' = Vptr b ofs :=
            val_intptr_ptr_target_ptr_eq m b ofs (Vptr b' ofs')
              BINDV' ⟨b', ofs', rfl⟩
          cases TARGET
          rfl

@[rocq_alias check_value_binded]
theorem check_value_binded (m : mem) (vl vl' : List memval)
    (BIND : List.Forall₂ (memval_intptr m) vl vl')
    (PTR1 : vl.all is_ptr_mv = true)
    (PTR2 : vl'.all is_ptr_mv = true)
    (v v' : val) (q : quantity) (n : Nat)
    (CHECK : check_value n v q vl = true)
    (BINDV : val_intptr m v v')
    (PTR : ∃ b' ofs', v' = Vptr b' ofs') :
    check_value n v' q vl' = true := by
  induction n generalizing vl vl' with
  | zero =>
      cases BIND with
      | nil => rfl
      | cons HEAD TAIL =>
          simp only [check_value, Bool.false_eq_true] at CHECK
  | succ n IH =>
      cases BIND with
      | nil =>
          simp only [check_value, Bool.false_eq_true] at CHECK
      | cons HEAD TAIL =>
          rename_i source target sources targets
          simp only [List.all_cons, Bool.and_eq_true_iff] at PTR1 PTR2
          rcases PTR1 with ⟨PTR1HEAD, PTR1TAIL⟩
          rcases PTR2 with ⟨PTR2HEAD, PTR2TAIL⟩
          cases source with
          | Undef => contradiction
          | Byte bt => contradiction
          | Fragment sourcev sourceq sourcek =>
              simp only [check_value, Bool.and_eq_true_iff,
                decide_eq_true_eq] at CHECK
              rcases CHECK with
                ⟨⟨⟨VALUE, QUANTITY⟩, INDEX⟩, CHECKTAIL⟩
              subst sourcev
              subst sourceq
              subst sourcek
              rcases is_ptr_mv_true_shape v q n PTR1HEAD with
                ⟨b, ofs, VALUE_SHAPE, Q_SHAPE⟩
              subst v
              subst q
              have VPRIME : v' = Vptr b ofs :=
                val_intptr_ptr_target_ptr_eq m b ofs v' BINDV PTR
              subst v'
              have TARGET :
                  target = memval.Fragment (Vptr b ofs) Q64 n :=
                memval_intptr_ptr_target_ptr_eq m b ofs n target
                  HEAD PTR2HEAD
              subst target
              simp only [check_value, decide_true, Bool.true_and]
              exact IH sources targets TAIL PTR1TAIL PTR2TAIL
                CHECKTAIL

private theorem check_value_ptrlike_all (n n' : Nat) (v : val)
    (vl : List memval)
    (CHECK : check_value n v Q64 vl = true)
    (PTRL : Mem.is_ptrlike_mv (memval.Fragment v Q64 n') = true) :
    vl.all Mem.is_ptrlike_mv = true := by
  induction n generalizing vl with
  | zero =>
      cases vl with
      | nil => rfl
      | cons mv vl =>
          simp only [check_value, Bool.false_eq_true] at CHECK
  | succ n IH =>
      cases vl with
      | nil =>
          simp only [check_value, Bool.false_eq_true] at CHECK
      | cons mv vl =>
          cases mv with
          | Undef =>
              simp only [check_value, Bool.false_eq_true] at CHECK
          | Byte bt =>
              simp only [check_value, Bool.false_eq_true] at CHECK
          | Fragment v' q k =>
              simp only [check_value, Bool.and_eq_true_iff,
                decide_eq_true_eq] at CHECK
              rcases CHECK with ⟨⟨⟨VALUE, QUANTITY⟩, INDEX⟩, TAIL⟩
              subst v'
              subst q
              subst k
              have HEAD_EQ :
                  Mem.is_ptrlike_mv (memval.Fragment v Q64 n) =
                    Mem.is_ptrlike_mv (memval.Fragment v Q64 n') := by
                cases v <;> rfl
              simp only [List.all_cons, HEAD_EQ, PTRL,
                Bool.true_and]
              exact IH vl TAIL

private theorem val_intptr_nonptrlike_q64_eq (m : mem) (v1 v2 : val)
    (BIND : val_intptr m v1 v2)
    (NPTRL : Mem.is_ptrlike_mv (memval.Fragment v1 Q64 0) = false)
    (UNDEF : v1 ≠ Vundef) : v2 = v1 := by
  cases BIND with
  | val_intptr_int => rfl
  | val_intptr_long => rfl
  | val_intptr_float => rfl
  | val_intptr_single => rfl
  | val_intptr_ptr_ptr => rfl
  | val_intptr_ptr_int =>
      simp only [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
        is_byte_mv, Archi.ptr64, if_pos, decide_true, Bool.or_true,
        Bool.true_or, Bool.true_eq_false] at NPTRL
  | val_intptr_ptr_long =>
      simp only [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
        is_byte_mv, Archi.ptr64, if_pos, decide_true, Bool.or_true,
        Bool.true_or, Bool.true_eq_false] at NPTRL
  | val_intptr_undef => exact (UNDEF rfl).elim

private theorem memval_intptr_nonptrlike_frag_eq (m : mem)
    (v : val) (n : Nat) (mv : memval)
    (BIND : memval_intptr m (memval.Fragment v Q64 n) mv)
    (NPTRL : Mem.is_ptrlike_mv (memval.Fragment v Q64 0) = false)
    (UNDEF : v ≠ Vundef) :
    mv = memval.Fragment v Q64 n := by
  cases BIND with
  | memval_intptr_byte_frag64 =>
      simp only [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
        is_byte_mv, Archi.ptr64, if_pos, decide_true, Bool.or_true,
        Bool.true_or, Bool.true_eq_false] at NPTRL
  | memval_intptr_frag v1 v2 q k BINDV =>
      have VALUE := val_intptr_nonptrlike_q64_eq m v v2 BINDV NPTRL UNDEF
      subst v2
      rfl
  | memval_intptr_undef_frag => exact (UNDEF rfl).elim

private theorem check_value_binded_nonptrlike_eq (m : mem)
    (vl1 vl2 : List memval) (n : Nat) (v : val)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (CHECK : check_value n v Q64 vl1 = true)
    (NPTRL : Mem.is_ptrlike_mv (memval.Fragment v Q64 0) = false)
    (UNDEF : v ≠ Vundef) : vl2 = vl1 := by
  induction n generalizing vl1 vl2 with
  | zero =>
      cases BIND with
      | nil => rfl
      | cons HEAD TAIL =>
          simp only [check_value, Bool.false_eq_true] at CHECK
  | succ n IH =>
      cases BIND with
      | nil =>
          simp only [check_value, Bool.false_eq_true] at CHECK
      | cons HEAD TAIL =>
          rename_i source target sources targets
          cases source with
          | Undef =>
              simp only [check_value, Bool.false_eq_true] at CHECK
          | Byte bt =>
              simp only [check_value, Bool.false_eq_true] at CHECK
          | Fragment sourcev sourceq sourcek =>
              simp only [check_value, Bool.and_eq_true_iff,
                decide_eq_true_eq] at CHECK
              rcases CHECK with
                ⟨⟨⟨VALUE, QUANTITY⟩, INDEX⟩, CHECKTAIL⟩
              subst sourcev
              subst sourceq
              subst sourcek
              have TARGET :
                  target = memval.Fragment v Q64 n :=
                memval_intptr_nonptrlike_frag_eq m v n target HEAD
                  NPTRL UNDEF
              subst target
              have TAIL_EQ := IH sources targets TAIL CHECKTAIL
              rw [TAIL_EQ]

@[rocq_alias check_value_binded_no_ptrlike]
theorem check_value_binded_no_ptrlike (m : mem)
    (vl1 vl2 : List memval) (n : Nat) (v1 v2 : val)
    (NPTRL1 : vl1.all Mem.is_ptrlike_mv = false)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (CHECK : check_value n v1 Q64 vl1 = true)
    (BINDV : val_intptr m v1 v2)
    (UNDEF : v1 ≠ Vundef) :
    check_value n v2 Q64 vl2 = true := by
  have HEAD_NOTPTRL :
      Mem.is_ptrlike_mv (memval.Fragment v1 Q64 0) = false := by
    cases HEAD_PTRL :
        Mem.is_ptrlike_mv (memval.Fragment v1 Q64 0) with
    | false => rfl
    | true =>
        have ALL := check_value_ptrlike_all n 0 v1 vl1 CHECK HEAD_PTRL
        rw [NPTRL1] at ALL
        contradiction
  have VALUE_EQ :=
    val_intptr_nonptrlike_q64_eq m v1 v2 BINDV HEAD_NOTPTRL UNDEF
  have LIST_EQ :=
    check_value_binded_nonptrlike_eq m vl1 vl2 n v1 BIND CHECK
      HEAD_NOTPTRL UNDEF
  subst v2
  subst vl2
  exact CHECK

private theorem memval_intptr_nonptrlike (m : mem)
    (mv1 mv2 : memval) (BIND : memval_intptr m mv1 mv2)
    (NPTRL : Mem.is_ptrlike_mv mv1 = false)
    (UNDEF1 : mv1 ≠ memval.Undef)
    (UNDEF2 : ∀ q n, mv1 ≠ memval.Fragment Vundef q n) :
    Mem.is_ptrlike_mv mv2 = false := by
  cases BIND with
  | memval_intptr_byte => contradiction
  | memval_intptr_byte_frag64 =>
      simp only [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
        is_byte_mv, Archi.ptr64, if_pos, decide_true, Bool.or_true,
        Bool.true_or, Bool.true_eq_false] at NPTRL
  | memval_intptr_byte_frag32 b ofs i bl bt n BIT TOINT ENCODE NTH =>
      simp only [Archi.ptr64, Bool.true_eq_false] at BIT
  | memval_intptr_frag v1 v2 q n BINDV =>
      cases BINDV with
      | val_intptr_int => exact NPTRL
      | val_intptr_long => exact NPTRL
      | val_intptr_float => exact NPTRL
      | val_intptr_single => exact NPTRL
      | val_intptr_ptr_ptr => exact NPTRL
      | val_intptr_ptr_int i b ofs BIT TOINT =>
          simp only [Archi.ptr64, Bool.true_eq_false] at BIT
      | val_intptr_ptr_long =>
          cases q with
          | Q32 =>
              simp [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
                is_byte_mv, Archi.ptr64]
          | Q64 =>
              simp [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
                is_byte_mv, Archi.ptr64] at NPTRL
      | val_intptr_undef =>
          exact (UNDEF2 q n rfl).elim
  | memval_intptr_undef_frag => exact (UNDEF2 _ _ rfl).elim
  | memval_intptr_undef => exact (UNDEF1 rfl).elim

private theorem all_nonptrlike_transfer (m : mem)
    (vl1 vl2 : List memval)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (NPTRL1 : vl1.all Mem.is_ptrlike_mv = false)
    (UNDEF1 : memval.Undef ∉ vl1)
    (UNDEF2 : ∀ q n, memval.Fragment Vundef q n ∉ vl1) :
    vl2.all Mem.is_ptrlike_mv = false := by
  induction BIND with
  | nil =>
      simp only [List.all_nil, Bool.true_eq_false] at NPTRL1
  | cons HEAD TAIL IH =>
      rename_i mv1 mv2 tail1 tail2
      rw [List.all_cons, Bool.and_eq_false_iff] at NPTRL1
      rcases NPTRL1 with HEAD_FALSE | TAIL_FALSE
      · have TARGET_HEAD := memval_intptr_nonptrlike m mv1 mv2 HEAD
          HEAD_FALSE
          (fun EQ => UNDEF1 (EQ ▸ List.mem_cons_self))
          (fun q n EQ => UNDEF2 q n (EQ ▸ List.mem_cons_self))
        simp only [List.all_cons, TARGET_HEAD, Bool.false_and]
      · have TARGET_TAIL := IH TAIL_FALSE
          (fun IN => UNDEF1 (List.mem_cons_of_mem mv1 IN))
          (fun q n IN => UNDEF2 q n (List.mem_cons_of_mem mv1 IN))
        simp only [List.all_cons, TARGET_TAIL, Bool.and_false]

private theorem all_bytes_ptrlike (vl : List memval)
    (BYTES : vl.all is_byte_mv = true) :
    vl.all Mem.is_ptrlike_mv = true := by
  induction vl with
  | nil => rfl
  | cons mv vl IH =>
      simp only [List.all_cons, Bool.and_eq_true_iff] at BYTES ⊢
      rcases BYTES with ⟨HEAD, TAIL⟩
      constructor
      · cases mv with
        | Undef => contradiction
        | Byte b => rfl
        | Fragment v q n => contradiction
      · exact IH TAIL

private theorem proj_bytes_none_of_not_all_ptrlike (vl : List memval)
    (NPTRL : vl.all Mem.is_ptrlike_mv = false) :
    proj_bytes vl = none := by
  cases PROJ : proj_bytes vl with
  | none => rfl
  | some bl =>
      have BYTES := proj_bytes_Some_bytes vl bl PROJ
      have PTRL := all_bytes_ptrlike vl BYTES
      rw [NPTRL] at PTRL
      contradiction

private theorem decode_val_undef_of_mem_undef (chunk : memory_chunk)
    (vl : List memval) (IN : memval.Undef ∈ vl) :
    decode_val chunk vl = Vundef := by
  have BYTES : proj_bytes vl = none := Mem.proj_bytes_undef vl IN
  have VALUE32 : proj_value Q32 vl = Vundef := proj_value_undef Q32 vl IN
  have VALUE64 : proj_value Q64 vl = Vundef := proj_value_undef Q64 vl IN
  cases chunk <;>
    simp only [decode_val, BYTES, VALUE32, VALUE64, Archi.ptr64,
      if_pos, Val.load_result]

private theorem decode_val_undef_of_mem_undef_frag (chunk : memory_chunk)
    (vl : List memval) (q : quantity) (n : Nat)
    (IN : memval.Fragment Vundef q n ∈ vl) :
    decode_val chunk vl = Vundef := by
  have BYTES : proj_bytes vl = none :=
    Mem.proj_bytes_fragment Vundef q n vl IN
  have VALUE32 : proj_value Q32 vl = Vundef :=
    Mem.proj_value_undef_frag q n Q32 vl IN
  have VALUE64 : proj_value Q64 vl = Vundef :=
    Mem.proj_value_undef_frag q n Q64 vl IN
  cases chunk <;>
    simp only [decode_val, BYTES, VALUE32, VALUE64, Archi.ptr64,
      if_pos, Val.load_result]

private theorem all_ptr_ptrlike (vl : List memval)
    (PTR : vl.all is_ptr_mv = true) :
    vl.all Mem.is_ptrlike_mv = true := by
  induction vl with
  | nil => rfl
  | cons mv vl IH =>
      simp only [List.all_cons, Bool.and_eq_true_iff] at PTR ⊢
      rcases PTR with ⟨HEAD, TAIL⟩
      constructor
      · unfold Mem.is_ptrlike_mv
        rw [HEAD]
        simp only [Bool.or_true, Bool.true_or]
      · exact IH TAIL

private theorem proj_value_q64_binded_no_ptrlike (m : mem)
    (vl1 vl2 : List memval)
    (NPTRL1 : vl1.all Mem.is_ptrlike_mv = false)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (UNDEF1 : memval.Undef ∉ vl1)
    (UNDEF2 : ∀ q n, memval.Fragment Vundef q n ∉ vl1) :
    val_intptr m (proj_value Q64 vl1) (proj_value Q64 vl2) := by
  cases BIND with
  | nil =>
      simp only [List.all_nil, Bool.true_eq_false] at NPTRL1
  | cons HEAD TAIL =>
      rename_i source target sources targets
      have BINDALL : List.Forall₂ (memval_intptr m)
          (source :: sources) (target :: targets) :=
        List.Forall₂.cons HEAD TAIL
      cases source with
      | Undef => exact (UNDEF1 List.mem_cons_self).elim
      | Byte bt =>
          cases HEAD
          simp only [proj_value]
          exact val_intptr_undef _
      | Fragment v q n =>
          unfold proj_value
          cases CHECK1 : check_value (size_quantity_nat Q64) v Q64
              (memval.Fragment v q n :: sources) with
          | false =>
              simp only [CHECK1, Bool.false_eq_true, if_false]
              exact val_intptr_undef _
          | true =>
              simp only [CHECK1, if_pos]
              cases HEAD with
              | memval_intptr_byte_frag64 =>
                  have PTRS := check_value_is_ptr
                    (size_quantity_nat Q64) _ _ _ CHECK1
                  have PTRL := all_ptr_ptrlike _ PTRS
                  rw [NPTRL1] at PTRL
                  contradiction
              | memval_intptr_byte_frag32 =>
                  have PTRS := check_value_is_ptr
                    (size_quantity_nat Q64) _ _ _ CHECK1
                  have PTRL := all_ptr_ptrlike _ PTRS
                  rw [NPTRL1] at PTRL
                  contradiction
              | memval_intptr_frag v1 v2 q n BINDV =>
                  have NOTUNDEF : v ≠ Vundef := by
                    intro VALUE
                    subst v
                    exact UNDEF2 q n List.mem_cons_self
                  have CHECK2 := check_value_binded_no_ptrlike m
                    (memval.Fragment v q n :: sources)
                    (memval.Fragment v2 q n :: targets)
                    (size_quantity_nat Q64) v v2 NPTRL1 BINDALL CHECK1
                    BINDV NOTUNDEF
                  change val_intptr m v
                    (if check_value (size_quantity_nat Q64) v2 Q64
                      (memval.Fragment v2 q n :: targets) = true
                    then v2 else Vundef)
                  rw [CHECK2]
                  exact BINDV
              | memval_intptr_undef_frag =>
                  exact (UNDEF2 _ _ List.mem_cons_self).elim

private theorem memval_intptr_vint_frag_eq (m : mem) (i : int)
    (n : Nat) (mv : memval)
    (BIND : memval_intptr m (memval.Fragment (Vint i) Q32 n) mv) :
    mv = memval.Fragment (Vint i) Q32 n := by
  cases BIND with
  | memval_intptr_frag v1 v2 q n BINDV =>
      cases BINDV
      rfl

private theorem memval_intptr_vsingle_frag_eq (m : mem) (f : float32)
    (n : Nat) (mv : memval)
    (BIND : memval_intptr m (memval.Fragment (Vsingle f) Q32 n) mv) :
    mv = memval.Fragment (Vsingle f) Q32 n := by
  cases BIND with
  | memval_intptr_frag v1 v2 q n BINDV =>
      cases BINDV
      rfl

private theorem check_value_binded_list_eq_of_head
    (m : mem) (v : val) (q : quantity)
    (HEAD_EQ : ∀ n mv,
      memval_intptr m (memval.Fragment v q n) mv →
        mv = memval.Fragment v q n)
    (vl1 vl2 : List memval) (n : Nat)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (CHECK : check_value n v q vl1 = true) : vl2 = vl1 := by
  induction n generalizing vl1 vl2 with
  | zero =>
      cases BIND with
      | nil => rfl
      | cons HEAD TAIL =>
          simp only [check_value, Bool.false_eq_true] at CHECK
  | succ n IH =>
      cases BIND with
      | nil =>
          simp only [check_value, Bool.false_eq_true] at CHECK
      | cons HEAD TAIL =>
          rename_i source target sources targets
          cases source with
          | Undef =>
              simp only [check_value, Bool.false_eq_true] at CHECK
          | Byte bt =>
              simp only [check_value, Bool.false_eq_true] at CHECK
          | Fragment sourcev sourceq sourcek =>
              simp only [check_value, Bool.and_eq_true_iff,
                decide_eq_true_eq] at CHECK
              rcases CHECK with
                ⟨⟨⟨VALUE, QUANTITY⟩, INDEX⟩, CHECKTAIL⟩
              subst sourcev
              subst sourceq
              subst sourcek
              have TARGET := HEAD_EQ n target HEAD
              subst target
              have TAIL_EQ := IH sources targets TAIL CHECKTAIL
              rw [TAIL_EQ]

private theorem proj_value_q32_vint_binded_list_eq (m : mem)
    (vl1 vl2 : List memval) (i : int)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (PROJ : proj_value Q32 vl1 = Vint i) : vl2 = vl1 := by
  cases BIND with
  | nil => cases PROJ
  | cons HEAD TAIL =>
      rename_i source target sources targets
      cases source with
      | Undef => cases PROJ
      | Byte bt => cases PROJ
      | Fragment v q n =>
          unfold proj_value at PROJ
          cases CHECK : check_value (size_quantity_nat Q32) v Q32
              (memval.Fragment v q n :: sources) with
          | false =>
              simp only [CHECK, Bool.false_eq_true, if_false] at PROJ
              cases PROJ
          | true =>
              simp only [CHECK, if_pos] at PROJ
              subst v
              exact check_value_binded_list_eq_of_head m (Vint i) Q32
                (memval_intptr_vint_frag_eq m i)
                (memval.Fragment (Vint i) q n :: sources)
                (target :: targets) (size_quantity_nat Q32)
                (List.Forall₂.cons HEAD TAIL) CHECK

private theorem proj_value_q32_vsingle_binded_list_eq (m : mem)
    (vl1 vl2 : List memval) (f : float32)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (PROJ : proj_value Q32 vl1 = Vsingle f) : vl2 = vl1 := by
  cases BIND with
  | nil => cases PROJ
  | cons HEAD TAIL =>
      rename_i source target sources targets
      cases source with
      | Undef => cases PROJ
      | Byte bt => cases PROJ
      | Fragment v q n =>
          unfold proj_value at PROJ
          cases CHECK : check_value (size_quantity_nat Q32) v Q32
              (memval.Fragment v q n :: sources) with
          | false =>
              simp only [CHECK, Bool.false_eq_true, if_false] at PROJ
              cases PROJ
          | true =>
              simp only [CHECK, if_pos] at PROJ
              subst v
              exact check_value_binded_list_eq_of_head m (Vsingle f) Q32
                (memval_intptr_vsingle_frag_eq m f)
                (memval.Fragment (Vsingle f) q n :: sources)
                (target :: targets) (size_quantity_nat Q32)
                (List.Forall₂.cons HEAD TAIL) CHECK

@[rocq_alias decode_val_binded_no_ptrlike]
theorem decode_val_binded_no_ptrlike (m1 m2 : mem)
    (vl1 vl2 : List memval) (chunk : memory_chunk)
    (CE : concrete_extends m1 m2)
    (LEN : 0 < vl1.length)
    (NPTRL1 : vl1.all Mem.is_ptrlike_mv = false)
    (BIND : List.Forall₂ (memval_intptr m2) vl1 vl2) :
    val_intptr m2
      (decode_val chunk (Mem.normalize_mvs chunk m1 vl1))
      (decode_val chunk (Mem.normalize_mvs chunk m2 vl2)) := by
  have CHECK1 := not_ptrlike_not_normalize chunk vl1 NPTRL1
  have NORM1 : Mem.normalize_mvs chunk m1 vl1 = vl1 := by
    unfold Mem.normalize_mvs
    rw [CHECK1]
    rfl
  rw [NORM1]
  by_cases HAS_UNDEF : memval.Undef ∈ vl1
  · rw [decode_val_undef_of_mem_undef chunk vl1 HAS_UNDEF]
    exact val_intptr_undef _
  by_cases NO_UNDEF_FRAG : ∀ q n,
      memval.Fragment Vundef q n ∉ vl1
  · have NPTRL2 := all_nonptrlike_transfer m2 vl1 vl2 BIND NPTRL1
        HAS_UNDEF NO_UNDEF_FRAG
    have CHECK2 := not_ptrlike_not_normalize chunk vl2 NPTRL2
    have NORM2 : Mem.normalize_mvs chunk m2 vl2 = vl2 := by
      unfold Mem.normalize_mvs
      rw [CHECK2]
      rfl
    rw [NORM2]
    have BYTES1 := proj_bytes_none_of_not_all_ptrlike vl1 NPTRL1
    have BYTES2 := proj_bytes_none_of_not_all_ptrlike vl2 NPTRL2
    have BIND64 := proj_value_q64_binded_no_ptrlike m2 vl1 vl2
      NPTRL1 BIND HAS_UNDEF NO_UNDEF_FRAG
    cases chunk with
    | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned |
        Mfloat32 | Mfloat64 =>
        simp only [decode_val, BYTES1, BYTES2]
        exact val_intptr_refl m2 Vundef
    | Mint32 =>
        simp only [decode_val, BYTES1, BYTES2, Archi.ptr64, if_pos]
        exact val_intptr_refl m2 Vundef
    | Mint64 =>
        simpa only [decode_val, BYTES1, BYTES2, Archi.ptr64, if_pos]
          using load_result_binded Mint64 m2 _ _ BIND64
    | Many64 =>
        simpa only [decode_val, BYTES1, BYTES2, Val.load_result]
          using BIND64
    | Many32 =>
        simp only [decode_val, BYTES1, BYTES2]
        cases PROJ1 : proj_value Q32 vl1 with
        | Vundef => exact val_intptr_undef _
        | Vint i =>
            have LIST_EQ := proj_value_q32_vint_binded_list_eq
              m2 vl1 vl2 i BIND PROJ1
            subst vl2
            rw [PROJ1]
            exact val_intptr_int i
        | Vlong i => exact val_intptr_undef _
        | Vfloat f => exact val_intptr_undef _
        | Vsingle f =>
            have LIST_EQ := proj_value_q32_vsingle_binded_list_eq
              m2 vl1 vl2 f BIND PROJ1
            subst vl2
            rw [PROJ1]
            exact val_intptr_single f
        | Vptr b ofs =>
            simp only [Val.load_result, Archi.ptr64, if_pos]
            exact val_intptr_undef _
  · push Not at NO_UNDEF_FRAG
    rcases NO_UNDEF_FRAG with ⟨q, n, HAS_UNDEF_FRAG⟩
    rw [decode_val_undef_of_mem_undef_frag chunk vl1 q n HAS_UNDEF_FRAG]
    exact val_intptr_undef _

private theorem normalize_memval_intptr (m1 m2 : mem)
    (CE : concrete_extends m1 m2) (mv1 mv2 : memval)
    (BIND : memval_intptr m2 mv1 mv2)
    (PTRL : Mem.is_ptrlike_mv mv1 = true) :
    memval_intptr m2
      (Mem.decodeNormalizeMv m1 mv1)
      (Mem.decodeNormalizeMv m2 mv2) := by
  cases BIND with
  | memval_intptr_byte => exact memval_intptr_byte _
  | memval_intptr_byte_frag64 b ofs i bl bt n BIT TOINT ENCODE NTH =>
      change memval_intptr m2
        (Mem.decodeNormalizeMv m1
          (memval.Fragment (Vptr b ofs) Q64 n))
        (memval.Byte bt)
      unfold Mem.decodeNormalizeMv Mem.to_int Mem.ptr2int_v
      cases SOURCE : Mem.ptr2int b (Ptrofs.unsigned ofs) m1 with
      | none =>
          simp only [SOURCE]
          exact memval_intptr_byte_frag64 b ofs i bl bt n BIT
            TOINT ENCODE NTH
      | some z =>
          have TARGET := ptr2int_conc_ext m1 m2 b
            (Ptrofs.unsigned ofs) z CE SOURCE
          unfold Mem.to_int Mem.ptr2int_v at TOINT
          simp only [TARGET, Archi.ptr64, if_pos,
            Option.some.injEq] at TOINT
          have VALUE : Int64.repr z = i := val.Vlong.inj TOINT
          subst i
          have BL :
              bl = inj_bytes
                (encode_int 8 (Int64.unsigned (Int64.repr z))) := by
            simpa only [Mptr, Archi.ptr64, if_pos, encode_val]
              using ENCODE.symm
          subst bl
          simp only [SOURCE, Archi.ptr64, if_pos, Mem.val2chunk,
            encode_val]
          rw [BL] at NTH
          rw [NTH]
          exact memval_intptr_byte bt
  | memval_intptr_byte_frag32 b ofs i bl bt n BIT TOINT ENCODE NTH =>
      simp only [Archi.ptr64, Bool.true_eq_false] at BIT
  | memval_intptr_frag v1 v2 q n BINDV =>
      cases BINDV with
      | val_intptr_int => exact memval_intptr_refl m2 _
      | val_intptr_long => exact memval_intptr_refl m2 _
      | val_intptr_float => exact memval_intptr_refl m2 _
      | val_intptr_single => exact memval_intptr_refl m2 _
      | val_intptr_ptr_ptr b ofs =>
          have Q : q = Q64 := by
            simpa [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
              is_byte_mv, Archi.ptr64] using PTRL
          subst q
          unfold Mem.decodeNormalizeMv Mem.to_int Mem.ptr2int_v
          cases SOURCE : Mem.ptr2int b (Ptrofs.unsigned ofs) m1 with
          | some z =>
              have TARGET := ptr2int_conc_ext m1 m2 b
                (Ptrofs.unsigned ofs) z CE SOURCE
              simp only [SOURCE, TARGET, Archi.ptr64, if_pos,
                Mem.val2chunk, encode_val]
              exact memval_intptr_refl m2 _
          | none =>
              cases TARGET : Mem.ptr2int b (Ptrofs.unsigned ofs) m2 with
              | none =>
                  simp only [SOURCE, TARGET]
                  exact memval_intptr_refl m2 _
              | some z =>
                  simp only [SOURCE, TARGET, Archi.ptr64, if_pos,
                    Mem.val2chunk, encode_val]
                  cases GET : (rev_if_be_mv
                      (inj_bytes (encode_int 8
                        (Int64.unsigned (Int64.repr z)))))[n]? with
                  | none =>
                      exact memval_intptr_refl m2 _
                  | some mv =>
                      have BYTE := rev_inj_bytes_get_is_byte
                        (encode_int 8 (Int64.unsigned (Int64.repr z)))
                        n mv GET
                      cases mv with
                      | Undef => contradiction
                      | Fragment v q n => contradiction
                      | Byte bt =>
                          apply memval_intptr_byte_frag64 b ofs
                            (Int64.repr z)
                            (inj_bytes (encode_int 8
                              (Int64.unsigned (Int64.repr z)))) bt n
                          · simp only [Archi.ptr64]
                          · unfold Mem.to_int Mem.ptr2int_v
                            simp only [TARGET, Archi.ptr64, if_pos]
                          · simp only [Mptr, Archi.ptr64, if_pos,
                              encode_val]
                          · exact GET
      | val_intptr_ptr_int i b ofs BIT TOINT =>
          simp only [Archi.ptr64, Bool.true_eq_false] at BIT
      | val_intptr_ptr_long i b ofs BIT TOINT =>
          have Q : q = Q64 := by
            simpa [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
              is_byte_mv, Archi.ptr64] using PTRL
          subst q
          unfold Mem.decodeNormalizeMv Mem.to_int Mem.ptr2int_v
          cases SOURCE : Mem.ptr2int b (Ptrofs.unsigned ofs) m1 with
          | some z =>
              have TARGET := ptr2int_conc_ext m1 m2 b
                (Ptrofs.unsigned ofs) z CE SOURCE
              have TOINT' := TOINT
              unfold Mem.to_int Mem.ptr2int_v at TOINT'
              simp only [TARGET, Archi.ptr64, if_pos,
                Option.some.injEq] at TOINT'
              have VALUE : Int64.repr z = i := val.Vlong.inj TOINT'
              subst i
              simp only [SOURCE, Archi.ptr64, if_pos,
                Mem.val2chunk, encode_val]
              cases GET : (rev_if_be_mv
                  (inj_bytes (encode_int 8
                    (Int64.unsigned (Int64.repr z)))))[n]? with
              | some mv => exact memval_intptr_refl m2 mv
              | none =>
                  exact memval_intptr_frag
                    (Vptr b ofs) (Vlong (Int64.repr z)) Q64 n
                    (val_intptr_ptr_long (Int64.repr z) b ofs BIT TOINT)
          | none =>
              simp only [SOURCE, Mem.val2chunk, encode_val]
              cases GET : (rev_if_be_mv
                  (inj_bytes (encode_int 8 (Int64.unsigned i))))[n]? with
              | none =>
                  exact memval_intptr_frag (Vptr b ofs) (Vlong i) Q64 n
                    (val_intptr_ptr_long i b ofs BIT TOINT)
              | some mv =>
                  have BYTE := rev_inj_bytes_get_is_byte
                    (encode_int 8 (Int64.unsigned i)) n mv GET
                  cases mv with
                  | Undef => contradiction
                  | Fragment v q n => contradiction
                  | Byte bt =>
                      apply memval_intptr_byte_frag64 b ofs i
                        (inj_bytes (encode_int 8 (Int64.unsigned i))) bt n
                      · exact BIT
                      · exact TOINT
                      · simp only [Mptr, Archi.ptr64, if_pos, encode_val]
                      · exact GET
      | val_intptr_undef => exact memval_intptr_undef_frag _ _ _
  | memval_intptr_undef_frag => exact memval_intptr_undef_frag _ _ _
  | memval_intptr_undef => exact memval_intptr_undef _

private theorem ptr_fragment_normalized_self (m : mem)
    (b : block) (ofs : ptrofs) (n : Nat) :
    memval_intptr m (memval.Fragment (Vptr b ofs) Q64 n)
      (Mem.decodeNormalizeMv m
        (memval.Fragment (Vptr b ofs) Q64 n)) := by
  unfold Mem.decodeNormalizeMv Mem.to_int Mem.ptr2int_v
  cases PTR : Mem.ptr2int b (Ptrofs.unsigned ofs) m with
  | none =>
      simp only [PTR]
      exact memval_intptr_refl m _
  | some z =>
      simp only [PTR, Archi.ptr64, if_pos, Mem.val2chunk, encode_val]
      cases GET : (rev_if_be_mv
          (inj_bytes (encode_int 8
            (Int64.unsigned (Int64.repr z)))))[n]? with
      | none => exact memval_intptr_refl m _
      | some mv =>
          have BYTE := rev_inj_bytes_get_is_byte
            (encode_int 8 (Int64.unsigned (Int64.repr z))) n mv GET
          cases mv with
          | Undef => contradiction
          | Fragment v q n => contradiction
          | Byte bt =>
              apply memval_intptr_byte_frag64 b ofs (Int64.repr z)
                (inj_bytes (encode_int 8
                  (Int64.unsigned (Int64.repr z)))) bt n
              · simp only [Archi.ptr64]
              · unfold Mem.to_int Mem.ptr2int_v
                simp only [PTR, Archi.ptr64, if_pos]
              · simp only [Mptr, Archi.ptr64, if_pos, encode_val]
              · exact GET

private theorem ptr_fragment_normalized_long (m : mem)
    (b : block) (ofs : ptrofs) (i : int64) (n : Nat)
    (BIT : Archi.ptr64 = true)
    (TOINT : Mem.to_int (Vptr b ofs) m = some (Vlong i)) :
    memval_intptr m (memval.Fragment (Vptr b ofs) Q64 n)
      (Mem.decodeNormalizeMv m (memval.Fragment (Vlong i) Q64 n)) := by
  simp only [Mem.decodeNormalizeMv, Mem.to_int, Mem.val2chunk, encode_val]
  cases GET : (rev_if_be_mv
      (inj_bytes (encode_int 8 (Int64.unsigned i))))[n]? with
  | none =>
      exact memval_intptr_frag (Vptr b ofs) (Vlong i) Q64 n
        (val_intptr_ptr_long i b ofs BIT TOINT)
  | some mv =>
      have BYTE := rev_inj_bytes_get_is_byte
        (encode_int 8 (Int64.unsigned i)) n mv GET
      cases mv with
      | Undef => contradiction
      | Fragment v q n => contradiction
      | Byte bt =>
          apply memval_intptr_byte_frag64 b ofs i
            (inj_bytes (encode_int 8 (Int64.unsigned i))) bt n
          · exact BIT
          · exact TOINT
          · simp only [Mptr, Archi.ptr64, if_pos, encode_val]
          · exact GET

private theorem memval_intptr_target_normalize (m : mem)
    (mv1 mv2 : memval) (BIND : memval_intptr m mv1 mv2)
    (PTR : is_ptr_mv mv1 = true) :
    memval_intptr m mv1 (Mem.decodeNormalizeMv m mv2) := by
  cases mv1 with
  | Undef => contradiction
  | Byte bt => contradiction
  | Fragment v q n =>
      rcases is_ptr_mv_true_shape v q n PTR with
        ⟨b, ofs, VALUE, QUANTITY⟩
      subst v
      subst q
      cases BIND with
      | memval_intptr_byte_frag64 b ofs i bl bt n BIT TOINT ENCODE NTH =>
          exact memval_intptr_byte_frag64 _ _ _ _ _ _ BIT TOINT ENCODE NTH
      | memval_intptr_frag v1 v2 q n BINDV =>
          cases BINDV with
          | val_intptr_ptr_ptr =>
              exact ptr_fragment_normalized_self m b ofs n
          | val_intptr_ptr_int i b ofs BIT TOINT =>
              simp only [Archi.ptr64, Bool.true_eq_false] at BIT
          | val_intptr_ptr_long i b ofs BIT TOINT =>
              exact ptr_fragment_normalized_long m b ofs i n BIT TOINT

private theorem memval_intptr_ptrlike_backward (m : mem)
    (mv1 mv2 : memval) (BIND : memval_intptr m mv1 mv2)
    (PTRL2 : Mem.is_ptrlike_mv mv2 = true)
    (UNDEF1 : mv1 ≠ memval.Undef)
    (UNDEF2 : ∀ q n, mv1 ≠ memval.Fragment Vundef q n) :
    Mem.is_ptrlike_mv mv1 = true := by
  cases BIND with
  | memval_intptr_byte => rfl
  | memval_intptr_byte_frag64 =>
      simp [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
        is_byte_mv, Archi.ptr64]
  | memval_intptr_byte_frag32 b ofs i bl bt n BIT TOINT ENCODE NTH =>
      simp only [Archi.ptr64, Bool.true_eq_false] at BIT
  | memval_intptr_frag v1 v2 q n BINDV =>
      cases BINDV with
      | val_intptr_int => exact PTRL2
      | val_intptr_long => exact PTRL2
      | val_intptr_float => exact PTRL2
      | val_intptr_single => exact PTRL2
      | val_intptr_ptr_ptr => exact PTRL2
      | val_intptr_ptr_int i b ofs BIT TOINT =>
          simp only [Archi.ptr64, Bool.true_eq_false] at BIT
      | val_intptr_ptr_long =>
          cases q with
          | Q32 =>
              simp [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
                is_byte_mv, Archi.ptr64] at PTRL2
          | Q64 =>
              simp [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
                is_byte_mv, Archi.ptr64]
      | val_intptr_undef => exact (UNDEF2 q n rfl).elim
  | memval_intptr_undef_frag => exact (UNDEF2 _ _ rfl).elim
  | memval_intptr_undef => exact (UNDEF1 rfl).elim

private theorem ptrlike_binded_backward (m : mem)
    (vl1 vl2 : List memval)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (PTRL2 : vl2.all Mem.is_ptrlike_mv = true)
    (UNDEF1 : memval.Undef ∉ vl1)
    (UNDEF2 : ∀ q n, memval.Fragment Vundef q n ∉ vl1) :
    vl1.all Mem.is_ptrlike_mv = true := by
  induction BIND with
  | nil => rfl
  | cons HEAD TAIL IH =>
      rename_i mv1 mv2 tail1 tail2
      simp only [List.all_cons, Bool.and_eq_true_iff] at PTRL2 ⊢
      constructor
      · exact memval_intptr_ptrlike_backward m mv1 mv2 HEAD PTRL2.1
          (fun EQ => UNDEF1 (EQ ▸ List.mem_cons_self))
          (fun q n EQ => UNDEF2 q n (EQ ▸ List.mem_cons_self))
      · exact IH PTRL2.2
          (fun IN => UNDEF1 (List.mem_cons_of_mem mv1 IN))
          (fun q n IN => UNDEF2 q n (List.mem_cons_of_mem mv1 IN))

@[rocq_alias binded_normalize_binded]
theorem binded_normalize_binded (m1 m2 : mem)
    (vl1 vl2 : List memval) (chunk : memory_chunk)
    (CE : concrete_extends m1 m2)
    (UNDEF1 : memval.Undef ∉ vl1)
    (UNDEF2 : ∀ q n, memval.Fragment Vundef q n ∉ vl1)
    (BIND : List.Forall₂ (memval_intptr m2) vl1 vl2) :
    List.Forall₂ (memval_intptr m2)
      (Mem.normalize_mvs chunk m1 vl1)
      (Mem.normalize_mvs chunk m2 vl2) := by
  cases MIXED1 : Mem.normalize_check chunk vl1 with
  | true =>
      have MIXED2 := normalize_check_bind_normalize_check chunk m1 m2
        vl1 vl2 CE BIND MIXED1
      have SOURCE_MIX : Mem.is_mixed_mvs vl1 = true := by
        cases chunk with
        | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned |
            Mint32 | Mfloat32 | Mfloat64 | Many32 =>
            simp only [Mem.normalize_check, Archi.ptr64, Bool.not_true,
              Bool.false_and, Bool.false_eq_true] at MIXED1
        | Mint64 =>
            simpa only [Mem.normalize_check, Archi.ptr64,
              Bool.true_and] using MIXED1
        | Many64 =>
            simpa only [Mem.normalize_check, Archi.ptr64,
              Bool.true_and] using MIXED1
      have PTRL1 : vl1.all Mem.is_ptrlike_mv = true :=
        Mem.mixed_ptrlikes vl1 SOURCE_MIX
      unfold Mem.normalize_mvs
      rw [MIXED1, MIXED2]
      clear UNDEF1 UNDEF2 MIXED1 MIXED2 SOURCE_MIX chunk
      induction BIND with
      | nil => exact List.Forall₂.nil
      | cons HEAD TAIL IH =>
          simp only [List.all_cons, Bool.and_eq_true_iff] at PTRL1
          exact List.Forall₂.cons
            (normalize_memval_intptr m1 m2 CE _ _ HEAD PTRL1.1)
            (IH PTRL1.2)
  | false =>
      cases MIXED2 : Mem.normalize_check chunk vl2 with
      | false =>
          unfold Mem.normalize_mvs
          rw [MIXED1, MIXED2]
          exact BIND
      | true =>
          have PTR1 : vl1.all is_ptr_mv = true := by
            have CHUNK : chunk = Mint64 ∨ chunk = Many64 := by
              cases chunk with
              | Mint8signed | Mint8unsigned | Mint16signed |
                  Mint16unsigned | Mint32 | Mfloat32 | Mfloat64 |
                  Many32 =>
                  simp only [Mem.normalize_check, Archi.ptr64,
                    Bool.not_true, Bool.false_and,
                    Bool.false_eq_true] at MIXED2
              | Mint64 => exact Or.inl rfl
              | Many64 => exact Or.inr rfl
            have TARGET_MIX : Mem.is_mixed_mvs vl2 = true := by
              rcases CHUNK with rfl | rfl <;>
                simpa only [Mem.normalize_check, Archi.ptr64,
                  Bool.true_and] using MIXED2
            have TARGET_PTRL := Mem.mixed_ptrlikes vl2 TARGET_MIX
            have SOURCE_PTRL := ptrlike_binded_backward m2 vl1 vl2 BIND
              TARGET_PTRL UNDEF1 UNDEF2
            have SOURCE_NOT_MIX : Mem.is_mixed_mvs vl1 = false := by
              rcases CHUNK with rfl | rfl <;>
                simpa only [Mem.normalize_check, Archi.ptr64,
                  Bool.true_and] using MIXED1
            unfold Mem.is_mixed_mvs at SOURCE_NOT_MIX
            rw [SOURCE_PTRL] at SOURCE_NOT_MIX
            cases SOURCE_PTR : vl1.all is_ptr_mv <;> simp_all
          unfold Mem.normalize_mvs
          rw [MIXED1, MIXED2]
          clear UNDEF1 UNDEF2 MIXED1 MIXED2 chunk
          induction BIND with
          | nil => exact List.Forall₂.nil
          | cons HEAD TAIL IH =>
              simp only [List.all_cons, Bool.and_eq_true_iff] at PTR1
              exact List.Forall₂.cons
                (memval_intptr_target_normalize m2 _ _ HEAD PTR1.1)
                (IH PTR1.2)

private theorem check_value_eq_inj_value_rec (n : Nat) (v : val)
    (q : quantity) (vl : List memval)
    (CHECK : check_value n v q vl = true) :
    vl = inj_value_rec n v q := by
  induction n generalizing vl with
  | zero =>
      cases vl with
      | nil => rfl
      | cons mv vl =>
          simp only [check_value, Bool.false_eq_true] at CHECK
  | succ n IH =>
      cases vl with
      | nil =>
          simp only [check_value, Bool.false_eq_true] at CHECK
      | cons mv vl =>
          cases mv with
          | Undef =>
              simp only [check_value, Bool.false_eq_true] at CHECK
          | Byte bt =>
              simp only [check_value, Bool.false_eq_true] at CHECK
          | Fragment v' q' k =>
              simp only [check_value, Bool.and_eq_true_iff,
                decide_eq_true_eq] at CHECK
              rcases CHECK with
                ⟨⟨⟨VALUE, QUANTITY⟩, INDEX⟩, TAIL⟩
              subst v'
              subst q'
              subst k
              simp only [inj_value_rec, List.cons.injEq, true_and]
              exact IH vl TAIL

private theorem forall₂_getElem?_some_left
    {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (REL : List.Forall₂ R l1 l2) (i : Nat) (a : α)
    (GET : l1[i]? = some a) :
    ∃ b, l2[i]? = some b ∧ R a b := by
  induction REL generalizing i with
  | nil =>
      cases GET
  | cons HEAD TAIL IH =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at GET
          subst a
          exact ⟨_, rfl, HEAD⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at GET ⊢
          exact IH i GET

private theorem ptr_fragment_byte_get (m : mem) (b : block)
    (ofs : ptrofs) (i : int64) (n : Nat) (mv : memval)
    (BIND : memval_intptr m
      (memval.Fragment (Vptr b ofs) Q64 n) mv)
    (BYTE : is_byte_mv mv = true)
    (TOINT : Mem.to_int (Vptr b ofs) m = some (Vlong i)) :
    (rev_if_be_mv
      (inj_bytes (encode_int 8 (Int64.unsigned i))))[n]? = some mv := by
  cases BIND with
  | memval_intptr_byte_frag64 b ofs i' bl bt n BIT TOINT' ENCODE NTH =>
      have VALUE : i' = i :=
        val.Vlong.inj (Option.some.inj (TOINT'.symm.trans TOINT))
      subst i'
      have BL :
          bl = inj_bytes (encode_int 8 (Int64.unsigned i)) := by
        simpa only [Mptr, Archi.ptr64, if_pos, encode_val]
          using ENCODE.symm
      rw [BL] at NTH
      exact NTH
  | memval_intptr_frag v1 v2 q n BINDV =>
      simp only [is_byte_mv, Bool.false_eq_true] at BYTE

private theorem inj_value_rec_eight_get (v : val) (j : Nat)
    (LT : j < 8) :
    (inj_value_rec 8 v Q64)[j]? =
      some (memval.Fragment v Q64 (7 - j)) := by
  have CASES :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨
        j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
    omega
  rcases CASES with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

private theorem ptr_fragments_bytes_eq (m : mem) (b : block)
    (ofs : ptrofs) (i : int64) (vl : List memval)
    (BIND : List.Forall₂ (memval_intptr m)
      (inj_value_rec 8 (Vptr b ofs) Q64) vl)
    (BYTE : vl.all is_byte_mv = true)
    (TOINT : Mem.to_int (Vptr b ofs) m = some (Vlong i)) :
    vl = inj_bytes (encode_int 8 (Int64.unsigned i)) := by
  apply List.ext_getElem?
  intro j
  by_cases LT : j < 8
  · have SOURCE_GET := inj_value_rec_eight_get (Vptr b ofs) j LT
    rcases forall₂_getElem?_some_left BIND j
        (memval.Fragment (Vptr b ofs) Q64 (7 - j)) SOURCE_GET with
      ⟨mv, TARGET_GET, HEAD⟩
    have TARGET_BYTE : is_byte_mv mv = true :=
      (List.all_eq_true.mp BYTE) mv (List.mem_of_getElem? TARGET_GET)
    have REVERSE_GET := ptr_fragment_byte_get m b ofs i (7 - j) mv
      HEAD TARGET_BYTE TOINT
    simp only [rev_if_be_mv, Archi.big_endian, Bool.false_eq_true,
      if_false] at REVERSE_GET
    have REVERSE_EQ :
        (inj_bytes (encode_int 8 (Int64.unsigned i))).reverse[7 - j]? =
          (inj_bytes (encode_int 8 (Int64.unsigned i)))[j]? := by
      apply List.getElem?_reverse'
      simp only [length_inj_bytes, encode_int_length]
      omega
    rw [REVERSE_EQ] at REVERSE_GET
    exact TARGET_GET.trans REVERSE_GET.symm
  · have SOURCE_LENGTH :
        (inj_value_rec 8 (Vptr b ofs) Q64).length = 8 := rfl
    have TARGET_LENGTH : vl.length = 8 := by
      rw [← List.Forall₂.length_eq BIND]
      exact SOURCE_LENGTH
    have ENCODED_LENGTH :
        (inj_bytes (encode_int 8 (Int64.unsigned i))).length = 8 := by
      simp only [length_inj_bytes, encode_int_length]
    rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by omega)]

private theorem proj_bytes_of_all_bytes (vl : List memval)
    (BYTE : vl.all is_byte_mv = true) :
    ∃ bl, proj_bytes vl = some bl := by
  induction vl with
  | nil => exact ⟨[], rfl⟩
  | cons mv vl IH =>
      simp only [List.all_cons, Bool.and_eq_true_iff] at BYTE
      rcases BYTE with ⟨HEAD, TAIL⟩
      cases mv with
      | Undef => contradiction
      | Fragment v q n => contradiction
      | Byte bt =>
          rcases IH TAIL with ⟨bl, PROJ⟩
          exact ⟨bt :: bl, by
            simp only [proj_bytes, PROJ, Option.map_some]⟩

private theorem proj_bytes_none_of_all_ptr (vl : List memval)
    (LEN : 0 < vl.length) (PTR : vl.all is_ptr_mv = true) :
    proj_bytes vl = none := by
  cases vl with
  | nil => simp only [List.length_nil, Nat.lt_irrefl] at LEN
  | cons mv vl =>
      simp only [List.all_cons, Bool.and_eq_true_iff] at PTR
      rcases PTR with ⟨HEAD, TAIL⟩
      cases mv with
      | Undef => contradiction
      | Byte bt => contradiction
      | Fragment v q n => rfl

private theorem ptr_fragment_byte_to_int (m : mem) (b : block)
    (ofs : ptrofs) (n : Nat) (mv : memval)
    (BIND : memval_intptr m
      (memval.Fragment (Vptr b ofs) Q64 n) mv)
    (BYTE : is_byte_mv mv = true) :
    ∃ i, Mem.to_int (Vptr b ofs) m = some (Vlong i) := by
  cases BIND with
  | memval_intptr_byte_frag64 b ofs i bl bt n BIT TOINT ENCODE NTH =>
      exact ⟨i, TOINT⟩
  | memval_intptr_frag v1 v2 q n BINDV =>
      simp only [is_byte_mv, Bool.false_eq_true] at BYTE

private theorem proj_value_ptr_bytes_binded (m : mem)
    (vl1 vl2 : List memval) (bl2 : List byte)
    (LEN : 0 < vl1.length)
    (PTR : vl1.all is_ptr_mv = true)
    (BYTE : vl2.all is_byte_mv = true)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (PROJ2 : proj_bytes vl2 = some bl2) :
    val_intptr m (proj_value Q64 vl1)
      (Vlong (Int64.repr (decode_int bl2))) := by
  cases vl1 with
  | nil => simp only [List.length_nil, Nat.lt_irrefl] at LEN
  | cons source sources =>
      simp only [List.all_cons, Bool.and_eq_true_iff] at PTR
      rcases PTR with ⟨PTRHEAD, PTRTAIL⟩
      cases source with
      | Undef => contradiction
      | Byte bt => contradiction
      | Fragment v q n =>
          rcases is_ptr_mv_true_shape v q n PTRHEAD with
            ⟨b, ofs, VALUE, QUANTITY⟩
          subst v
          subst q
          unfold proj_value
          cases CHECK : check_value (size_quantity_nat Q64)
              (Vptr b ofs) Q64
              (memval.Fragment (Vptr b ofs) Q64 n :: sources) with
          | false =>
              simp only [CHECK, Bool.false_eq_true, if_false]
              exact val_intptr_undef _
          | true =>
              simp only [CHECK, if_pos]
              have SOURCE_EQ := check_value_eq_inj_value_rec
                (size_quantity_nat Q64) (Vptr b ofs) Q64
                (memval.Fragment (Vptr b ofs) Q64 n :: sources) CHECK
              change memval.Fragment (Vptr b ofs) Q64 n :: sources =
                inj_value_rec 8 (Vptr b ofs) Q64 at SOURCE_EQ
              have BIND' : List.Forall₂ (memval_intptr m)
                  (inj_value_rec 8 (Vptr b ofs) Q64) vl2 := by
                rw [← SOURCE_EQ]
                exact BIND
              have SOURCE_GET :
                  (inj_value_rec 8 (Vptr b ofs) Q64)[0]? =
                    some (memval.Fragment (Vptr b ofs) Q64 7) := rfl
              rcases forall₂_getElem?_some_left BIND' 0
                  (memval.Fragment (Vptr b ofs) Q64 7) SOURCE_GET with
                ⟨target, TARGET_GET, HEAD⟩
              have TARGET_BYTE : is_byte_mv target = true :=
                (List.all_eq_true.mp BYTE) target
                  (List.mem_of_getElem? TARGET_GET)
              rcases ptr_fragment_byte_to_int m b ofs 7 target HEAD
                  TARGET_BYTE with ⟨i, TOINT⟩
              have TARGET_EQ := ptr_fragments_bytes_eq m b ofs i vl2
                BIND' BYTE TOINT
              rw [TARGET_EQ, proj_inj_bytes] at PROJ2
              have BYTES_EQ :
                  encode_int 8 (Int64.unsigned i) = bl2 :=
                Option.some.inj PROJ2
              subst bl2
              rw [decode_encode_int_8]
              exact val_intptr_ptr_long i b ofs
                (by simp only [Archi.ptr64]) TOINT

@[rocq_alias ptr_byte_binded]
theorem ptr_byte_binded (vl1 vl2 : List memval)
    (chunk : memory_chunk) (m : mem)
    (CHUNK : chunk = Mint64 ∨ chunk = Many64)
    (LEN : 0 < vl1.length)
    (PTR : vl1.all is_ptr_mv = true)
    (BYTE : vl2.all is_byte_mv = true)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2) :
    val_intptr m (decode_val chunk vl1) (decode_val chunk vl2) := by
  have PB1 := proj_bytes_none_of_all_ptr vl1 LEN PTR
  rcases proj_bytes_of_all_bytes vl2 BYTE with ⟨bl2, PB2⟩
  have CORE := proj_value_ptr_bytes_binded m vl1 vl2 bl2
    LEN PTR BYTE BIND PB2
  rcases CHUNK with rfl | rfl
  · simpa only [decode_val, PB1, PB2, Archi.ptr64, if_pos,
      Val.load_result] using
      (load_result_binded Mint64 m _ _ CORE)
  · simpa only [decode_val, PB1, PB2, Val.load_result] using CORE

private theorem all_ptr_binded_eq (m : mem)
    (vl1 vl2 : List memval)
    (BIND : List.Forall₂ (memval_intptr m) vl1 vl2)
    (PTR1 : vl1.all is_ptr_mv = true)
    (PTR2 : vl2.all is_ptr_mv = true) : vl2 = vl1 := by
  induction BIND with
  | nil => rfl
  | cons HEAD TAIL IH =>
      rename_i source target sources targets
      simp only [List.all_cons, Bool.and_eq_true_iff] at PTR1 PTR2
      rcases PTR1 with ⟨PTR1HEAD, PTR1TAIL⟩
      rcases PTR2 with ⟨PTR2HEAD, PTR2TAIL⟩
      cases source with
      | Undef => contradiction
      | Byte bt => contradiction
      | Fragment v q n =>
          rcases is_ptr_mv_true_shape v q n PTR1HEAD with
            ⟨b, ofs, VALUE, QUANTITY⟩
          subst v
          subst q
          have TARGET :
              target = memval.Fragment (Vptr b ofs) Q64 n :=
            memval_intptr_ptr_target_ptr_eq m b ofs n target HEAD PTR2HEAD
          subst target
          rw [IH PTR1TAIL PTR2TAIL]

private theorem forall₂_mem_right
    {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (REL : List.Forall₂ R l1 l2) (b : β) (IN : b ∈ l2) :
    ∃ a, a ∈ l1 ∧ R a b := by
  induction REL with
  | nil => simp only [List.not_mem_nil] at IN
  | cons HEAD TAIL IH =>
      rename_i a b' l1 l2
      rcases List.mem_cons.mp IN with VALUE | IN
      · subst b'
        exact ⟨a, List.mem_cons_self, HEAD⟩
      · rcases IH IN with ⟨a', SOURCE_IN, SOURCE_REL⟩
        exact ⟨a', List.mem_cons_of_mem a SOURCE_IN, SOURCE_REL⟩

private theorem mem_inj_value_rec_shape (k : Nat) (v : val)
    (q : quantity) (mv : memval)
    (IN : mv ∈ inj_value_rec k v q) :
    ∃ n, n < k ∧ mv = memval.Fragment v q n := by
  induction k with
  | zero => simp only [inj_value_rec, List.not_mem_nil] at IN
  | succ k IH =>
      simp only [inj_value_rec, List.mem_cons] at IN
      rcases IN with VALUE | IN
      · subst mv
        exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · rcases IH IN with ⟨n, LT, VALUE⟩
        exact ⟨n, by omega, VALUE⟩

private theorem ptr_fragment_nonptr_to_int (m : mem) (b : block)
    (ofs : ptrofs) (n : Nat) (mv : memval)
    (BIND : memval_intptr m
      (memval.Fragment (Vptr b ofs) Q64 n) mv)
    (NOTPTR : is_ptr_mv mv = false) :
    ∃ i, Mem.to_int (Vptr b ofs) m = some (Vlong i) := by
  cases BIND with
  | memval_intptr_byte_frag64 b ofs i bl bt n BIT TOINT ENCODE NTH =>
      exact ⟨i, TOINT⟩
  | memval_intptr_frag v1 v2 q n BINDV =>
      cases BINDV with
      | val_intptr_ptr_ptr =>
          simp only [is_ptr_mv, Archi.ptr64, if_pos, decide_true,
            Bool.true_eq_false] at NOTPTR
      | val_intptr_ptr_int i b ofs BIT TOINT =>
          simp only [Archi.ptr64, Bool.true_eq_false] at BIT
      | val_intptr_ptr_long i b ofs BIT TOINT => exact ⟨i, TOINT⟩

private theorem rev_encoded_long_get_byte (i : int64) (n : Nat)
    (LT : n < 8) :
    ∃ bt, (rev_if_be_mv
      (inj_bytes (encode_int 8 (Int64.unsigned i))))[n]? =
        some (memval.Byte bt) := by
  cases GET : (rev_if_be_mv
      (inj_bytes (encode_int 8 (Int64.unsigned i))))[n]? with
  | none =>
      have OUT := List.getElem?_eq_none_iff.mp GET
      have LENGTH :
          (rev_if_be_mv
            (inj_bytes (encode_int 8 (Int64.unsigned i)))).length = 8 := by
        simp only [rev_if_be_mv, Archi.big_endian, Bool.false_eq_true,
          if_false, List.length_reverse, length_inj_bytes,
          encode_int_length]
      omega
  | some mv =>
      have BYTE := rev_inj_bytes_get_is_byte
        (encode_int 8 (Int64.unsigned i)) n mv GET
      cases mv with
      | Undef => contradiction
      | Fragment v q n => contradiction
      | Byte bt => exact ⟨bt, rfl⟩

private theorem decodeNormalizeMv_binded_ptr_byte (m : mem)
    (b : block) (ofs : ptrofs) (i : int64) (n : Nat) (mv : memval)
    (BIND : memval_intptr m
      (memval.Fragment (Vptr b ofs) Q64 n) mv)
    (TOINT : Mem.to_int (Vptr b ofs) m = some (Vlong i))
    (LT : n < 8) :
    is_byte_mv (Mem.decodeNormalizeMv m mv) = true := by
  cases BIND with
  | memval_intptr_byte_frag64 => rfl
  | memval_intptr_frag v1 v2 q n BINDV =>
      cases BINDV with
      | val_intptr_ptr_ptr =>
          rcases rev_encoded_long_get_byte i n LT with ⟨bt, GET⟩
          simp only [Mem.decodeNormalizeMv, TOINT, Mem.val2chunk,
            encode_val, GET, is_byte_mv]
      | val_intptr_ptr_int i' b ofs BIT TOINT' =>
          simp only [Archi.ptr64, Bool.true_eq_false] at BIT
      | val_intptr_ptr_long i' b ofs BIT TOINT' =>
          have VALUE : i' = i :=
            val.Vlong.inj (Option.some.inj (TOINT'.symm.trans TOINT))
          subst i'
          rcases rev_encoded_long_get_byte i n LT with ⟨bt, GET⟩
          simp only [Mem.decodeNormalizeMv, Mem.to_int, Mem.val2chunk,
            encode_val, GET, is_byte_mv]

private theorem normalized_target_all_bytes (m : mem)
    (b : block) (ofs : ptrofs) (vl : List memval)
    (BIND : List.Forall₂ (memval_intptr m)
      (inj_value_rec 8 (Vptr b ofs) Q64) vl)
    (NOTPTR : vl.all is_ptr_mv = false) :
    (vl.map (Mem.decodeNormalizeMv m)).all is_byte_mv = true := by
  rcases List.all_eq_false.mp NOTPTR with ⟨target, TARGET_IN, TARGET_NOT⟩
  have TARGET_NOTPTR : is_ptr_mv target = false := by
    cases VALUE : is_ptr_mv target <;> simp_all
  rcases forall₂_mem_right BIND target TARGET_IN with
    ⟨source, SOURCE_IN, HEAD⟩
  rcases mem_inj_value_rec_shape 8 (Vptr b ofs) Q64 source SOURCE_IN with
    ⟨n, LT, SOURCE⟩
  subst source
  rcases ptr_fragment_nonptr_to_int m b ofs n target HEAD TARGET_NOTPTR with
    ⟨i, TOINT⟩
  apply List.all_eq_true.mpr
  intro normalized NORMALIZED_IN
  rcases List.mem_map.mp NORMALIZED_IN with
    ⟨target, TARGET_IN, TARGET_VALUE⟩
  subst normalized
  rcases forall₂_mem_right BIND target TARGET_IN with
    ⟨source, SOURCE_IN, HEAD⟩
  rcases mem_inj_value_rec_shape 8 (Vptr b ofs) Q64 source SOURCE_IN with
    ⟨n, LT, SOURCE⟩
  subst source
  exact decodeNormalizeMv_binded_ptr_byte m b ofs i n target
    HEAD TOINT LT

private theorem proj_value_q32_undef_of_ptrlike (vl : List memval)
    (PTRL : vl.all Mem.is_ptrlike_mv = true)
    (BYTES : proj_bytes vl = none) :
    proj_value Q32 vl = Vundef := by
  cases vl with
  | nil => rfl
  | cons mv vl =>
      simp only [List.all_cons, Bool.and_eq_true_iff] at PTRL
      rcases PTRL with ⟨HEAD, TAIL⟩
      cases mv with
      | Undef => rfl
      | Byte bt => rfl
      | Fragment v q n =>
          unfold proj_value
          cases CHECK : check_value (size_quantity_nat Q32) v Q32
              (memval.Fragment v q n :: vl) with
          | false =>
              simp only [CHECK, Bool.false_eq_true, if_false]
          | true =>
              simp only [size_quantity_nat, check_value,
                Bool.and_eq_true_iff, decide_eq_true_eq] at CHECK
              have QUANTITY : Q32 = q := CHECK.1.1.2
              subst q
              cases v <;>
                simp [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
                  is_byte_mv, Archi.ptr64] at HEAD

private theorem decode_val_non64_ptrlike (chunk : memory_chunk)
    (vl : List memval)
    (CHUNK : ¬ (chunk = Mint64 ∨ chunk = Many64))
    (PTRL : vl.all Mem.is_ptrlike_mv = true)
    (BYTES : proj_bytes vl = none) :
    decode_val chunk vl = Vundef := by
  have PROJ32 := proj_value_q32_undef_of_ptrlike vl PTRL BYTES
  cases chunk with
  | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned |
      Mfloat32 | Mfloat64 =>
      simp only [decode_val, BYTES]
  | Mint32 =>
      simp only [decode_val, BYTES, Archi.ptr64, if_pos]
  | Mint64 => exact (CHUNK (Or.inl rfl)).elim
  | Many32 =>
      simp only [decode_val, BYTES, PROJ32, Val.load_result]
  | Many64 => exact (CHUNK (Or.inr rfl)).elim

private theorem all_ptr_of_ptrlike_not_mixed (vl : List memval)
    (PTRL : vl.all Mem.is_ptrlike_mv = true)
    (MIXED : Mem.is_mixed_mvs vl = false) :
    vl.all is_ptr_mv = true := by
  unfold Mem.is_mixed_mvs at MIXED
  rw [PTRL] at MIXED
  cases PTR : vl.all is_ptr_mv <;> simp_all

private theorem not_all_ptr_of_mixed (vl : List memval)
    (MIXED : Mem.is_mixed_mvs vl = true) :
    vl.all is_ptr_mv = false := by
  unfold Mem.is_mixed_mvs at MIXED
  simp only [Bool.and_eq_true_iff, Bool.not_eq_true'] at MIXED
  cases PTR : vl.all is_ptr_mv <;> simp_all

private theorem decode_val_all_ptr_shape (vl : List memval)
    (chunk : memory_chunk)
    (CHUNK : chunk = Mint64 ∨ chunk = Many64)
    (LEN : 0 < vl.length)
    (PTR : vl.all is_ptr_mv = true)
    (NOUNDEF : decode_val chunk vl ≠ Vundef) :
    ∃ b ofs, vl = inj_value_rec 8 (Vptr b ofs) Q64 := by
  have PB := proj_bytes_none_of_all_ptr vl LEN PTR
  cases vl with
  | nil => simp only [List.length_nil, Nat.lt_irrefl] at LEN
  | cons mv vl =>
      simp only [List.all_cons, Bool.and_eq_true_iff] at PTR
      rcases PTR with ⟨HEAD, TAIL⟩
      cases mv with
      | Undef => contradiction
      | Byte bt => contradiction
      | Fragment v q n =>
          rcases is_ptr_mv_true_shape v q n HEAD with
            ⟨b, ofs, VALUE, QUANTITY⟩
          subst v
          subst q
          cases CHECK : check_value (size_quantity_nat Q64)
              (Vptr b ofs) Q64
              (memval.Fragment (Vptr b ofs) Q64 n :: vl) with
          | false =>
              exfalso
              apply NOUNDEF
              rcases CHUNK with rfl | rfl
              · simp only [decode_val, PB, Archi.ptr64, if_pos,
                  proj_value, CHECK, Bool.false_eq_true, if_false,
                  Val.load_result]
              · simp only [decode_val, PB, proj_value, CHECK,
                  Bool.false_eq_true, if_false, Val.load_result]
          | true =>
              have LIST_EQ := check_value_eq_inj_value_rec
                (size_quantity_nat Q64) (Vptr b ofs) Q64
                (memval.Fragment (Vptr b ofs) Q64 n :: vl) CHECK
              change memval.Fragment (Vptr b ofs) Q64 n :: vl =
                inj_value_rec 8 (Vptr b ofs) Q64 at LIST_EQ
              exact ⟨b, ofs, LIST_EQ⟩

private theorem normalize_check_non64_false (chunk : memory_chunk)
    (vl : List memval)
    (CHUNK : ¬ (chunk = Mint64 ∨ chunk = Many64)) :
    Mem.normalize_check chunk vl = false := by
  cases chunk with
  | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned |
      Mfloat32 | Mfloat64 => rfl
  | Mint32 | Many32 =>
      simp only [Mem.normalize_check, Archi.ptr64, Bool.not_true,
        Bool.false_and]
  | Mint64 => exact (CHUNK (Or.inl rfl)).elim
  | Many64 => exact (CHUNK (Or.inr rfl)).elim

@[rocq_alias decode_val_binded]
theorem decode_val_binded (m1 m2 : mem) (vl1 vl2 : List memval)
    (chunk : memory_chunk)
    (CE : concrete_extends m1 m2)
    (LEN : 0 < vl1.length)
    (BIND : List.Forall₂ (memval_intptr m2) vl1 vl2) :
    val_intptr m2
      (decode_val chunk (Mem.normalize_mvs chunk m1 vl1))
      (decode_val chunk (Mem.normalize_mvs chunk m2 vl2)) := by
  cases PTRL : vl1.all Mem.is_ptrlike_mv with
  | false =>
      exact decode_val_binded_no_ptrlike m1 m2 vl1 vl2 chunk
        CE LEN PTRL BIND
  | true =>
      have UNDEF1 : memval.Undef ∉ vl1 := by
        intro IN
        have HEAD := (List.all_eq_true.mp PTRL) memval.Undef IN
        simp only [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
          is_byte_mv, Bool.false_or, Bool.false_eq_true] at HEAD
      have UNDEF2 : ∀ q n, memval.Fragment Vundef q n ∉ vl1 := by
        intro q n IN
        have HEAD := (List.all_eq_true.mp PTRL)
          (memval.Fragment Vundef q n) IN
        simp only [Mem.is_ptrlike_mv, Mem.is_intptr_mv, is_ptr_mv,
          is_byte_mv, Bool.false_or, Bool.false_eq_true] at HEAD
      by_cases CHUNK : chunk = Mint64 ∨ chunk = Many64
      · cases MIXED1 : Mem.normalize_check chunk vl1 with
        | true =>
            have BIND' := binded_normalize_binded m1 m2 vl1 vl2 chunk
              CE UNDEF1 UNDEF2 BIND
            cases SOURCE_BYTES :
                (Mem.normalize_mvs chunk m1 vl1).all is_byte_mv with
            | false =>
                have SOURCE_UNDEF := normalize_fail chunk m1 vl1
                  MIXED1 SOURCE_BYTES
                rw [SOURCE_UNDEF]
                exact val_intptr_undef _
            | true =>
                rcases bytes_binded_bytes m2
                    (Mem.normalize_mvs chunk m1 vl1)
                    (Mem.normalize_mvs chunk m2 vl2) BIND' SOURCE_BYTES with
                  ⟨TARGET_BYTES, LIST_EQ⟩
                rw [LIST_EQ]
                exact val_intptr_refl m2 _
        | false =>
            have SOURCE_NOT_MIXED : Mem.is_mixed_mvs vl1 = false := by
              rcases CHUNK with LEFT | RIGHT
              · subst chunk
                simpa only [Mem.normalize_check, Archi.ptr64,
                  Bool.true_and] using MIXED1
              · subst chunk
                simpa only [Mem.normalize_check, Archi.ptr64,
                  Bool.true_and] using MIXED1
            have PTR1 := all_ptr_of_ptrlike_not_mixed vl1
              PTRL SOURCE_NOT_MIXED
            have PTRL2 := ptrlike_binded_ptrlike m2 vl1 vl2 BIND PTRL
            cases MIXED2 : Mem.normalize_check chunk vl2 with
            | false =>
                have TARGET_NOT_MIXED : Mem.is_mixed_mvs vl2 = false := by
                  rcases CHUNK with LEFT | RIGHT
                  · subst chunk
                    simpa only [Mem.normalize_check, Archi.ptr64,
                      Bool.true_and] using MIXED2
                  · subst chunk
                    simpa only [Mem.normalize_check, Archi.ptr64,
                      Bool.true_and] using MIXED2
                have PTR2 := all_ptr_of_ptrlike_not_mixed vl2
                  PTRL2 TARGET_NOT_MIXED
                have LIST_EQ := all_ptr_binded_eq m2 vl1 vl2 BIND PTR1 PTR2
                simp only [Mem.normalize_mvs, MIXED1,
                  Bool.false_eq_true, if_false, LIST_EQ]
                exact val_intptr_refl m2 _
            | true =>
                have BIND' := binded_normalize_binded m1 m2 vl1 vl2 chunk
                  CE UNDEF1 UNDEF2 BIND
                simp only [Mem.normalize_mvs, MIXED1, MIXED2,
                  Bool.false_eq_true, if_false, if_pos] at BIND'
                by_cases SOURCE_UNDEF : decode_val chunk vl1 = Vundef
                · simp only [Mem.normalize_mvs, MIXED1,
                    Bool.false_eq_true, if_false]
                  rw [SOURCE_UNDEF]
                  exact val_intptr_undef _
                · rcases decode_val_all_ptr_shape vl1 chunk CHUNK LEN PTR1
                    SOURCE_UNDEF with ⟨b, ofs, SOURCE_EQ⟩
                  subst vl1
                  have TARGET_MIXED : Mem.is_mixed_mvs vl2 = true := by
                    rcases CHUNK with LEFT | RIGHT
                    · subst chunk
                      simpa only [Mem.normalize_check, Archi.ptr64,
                        Bool.true_and] using MIXED2
                    · subst chunk
                      simpa only [Mem.normalize_check, Archi.ptr64,
                        Bool.true_and] using MIXED2
                  have TARGET_NOTPTR :=
                    not_all_ptr_of_mixed vl2 TARGET_MIXED
                  have TARGET_BYTES := normalized_target_all_bytes
                    m2 b ofs vl2 BIND TARGET_NOTPTR
                  simp only [Mem.normalize_mvs, MIXED1, MIXED2,
                    Bool.false_eq_true, if_false, if_pos]
                  exact ptr_byte_binded
                    (inj_value_rec 8 (Vptr b ofs) Q64)
                    (vl2.map (Mem.decodeNormalizeMv m2)) chunk m2
                    CHUNK LEN PTR1 TARGET_BYTES BIND'
      · have NORM1 := normalize_check_non64_false chunk vl1 CHUNK
        have NORM2 := normalize_check_non64_false chunk vl2 CHUNK
        simp only [Mem.normalize_mvs, NORM1, NORM2,
          Bool.false_eq_true, if_false]
        cases BYTES1 : proj_bytes vl1 with
        | some bl =>
            have BYTES2 := proj_bytes_binded m2 vl1 vl2 bl BIND BYTES1
            have DECODE_EQ : decode_val chunk vl1 = decode_val chunk vl2 := by
              unfold decode_val
              rw [BYTES1, BYTES2]
            rw [DECODE_EQ]
            exact val_intptr_refl m2 _
        | none =>
            have SOURCE_UNDEF := decode_val_non64_ptrlike chunk vl1 CHUNK
              PTRL BYTES1
            rw [SOURCE_UNDEF]
            exact val_intptr_undef _

@[rocq_alias load_concrete_extends]
theorem load_concrete_extends (chunk : memory_chunk) (m1 m2 : mem)
    (b : block) (ofs : _root_.Int) (v1 : val)
    (CE : concrete_extends m1 m2)
    (LOAD : Mem.load chunk m1 b ofs = some v1) :
    ∃ v2, Mem.load chunk m2 b ofs = some v2 ∧
      val_intptr m2 v1 v2 := by
  have VLD1 := Mem.load_valid_access m1 chunk b ofs v1 LOAD
  have VLD2 := valid_access_concrete_extends m1 m2 chunk b ofs
    Readable CE VLD1
  have VALUE1 := Mem.load_result m1 chunk b ofs v1 LOAD
  let bytes1 := Mem.getN (size_chunk_nat chunk) ofs
    (PMap.get b m1.mem_contents)
  let bytes2 := Mem.getN (size_chunk_nat chunk) ofs
    (PMap.get b m2.mem_contents)
  let v2 := decode_val chunk (Mem.normalize_mvs chunk m2 bytes2)
  have TARGET_LOAD : Mem.load chunk m2 b ofs = some v2 := by
    unfold Mem.load v2 bytes2
    rw [if_pos VLD2]
  refine ⟨v2, TARGET_LOAD, ?_⟩
  rw [VALUE1]
  apply decode_val_binded m1 m2 bytes1 bytes2 chunk CE
  · unfold bytes1
    rw [Mem.getN_length]
    rcases size_chunk_nat_pos chunk with ⟨n, SIZE⟩
    omega
  · unfold bytes1 bytes2
    apply getN_concrete_extends m1 m2 b ofs (size_chunk_nat chunk) CE
    simpa only [size_chunk_conv] using! VLD1.1

private theorem ptr_long_denormalize_of_valid_access
    (chunk : memory_chunk) (m1 m2 : mem) (b : block)
    (ofs : ptrofs) (p : permission) (i : int64)
    (CE : concrete_extends m1 m2)
    (VALID : Mem.valid_access m1 chunk b (Ptrofs.unsigned ofs) p)
    (TOINT : Mem.to_int (Vptr b ofs) m2 = some (Vlong i)) :
    Mem.denormalize (Int64.unsigned i) m2 =
      some (b, Ptrofs.unsigned ofs) := by
  have SOURCE_PERM :
      Mem.perm m1 b (Ptrofs.unsigned ofs) Cur p :=
    VALID.1 (Ptrofs.unsigned ofs) (by omega)
      (by
        have SIZE := size_chunk_pos chunk
        omega)
  have SOURCE_NONEMPTY := Mem.perm_implies m1 b
    (Ptrofs.unsigned ofs) Cur p Nonempty SOURCE_PERM (perm_any_N p)
  have TARGET_NONEMPTY := CE.extended_access b (Ptrofs.unsigned ofs)
    Cur Nonempty SOURCE_NONEMPTY
  have VALID_POINTER :
      Mem.valid_pointer m2 b (Ptrofs.unsigned ofs) = true :=
    (Mem.valid_pointer_nonempty_perm m2 b (Ptrofs.unsigned ofs)).mpr
      TARGET_NONEMPTY
  unfold Mem.to_int Mem.ptr2int_v at TOINT
  cases PTR2INT : Mem.ptr2int b (Ptrofs.unsigned ofs) m2 with
  | none =>
      simp only [PTR2INT] at TOINT
      cases TOINT
  | some z =>
      simp only [PTR2INT, Archi.ptr64, if_pos,
        Option.some.injEq] at TOINT
      have VALUE : Int64.repr z = i := val.Vlong.inj TOINT
      subst i
      have DENO := Mem.ptr2int_to_denormalize b
        (Ptrofs.unsigned ofs) m2 z PTR2INT
        (Ptrofs.unsigned_range_2 ofs) VALID_POINTER
      rcases Mem.denormalize_info z m2 b (Ptrofs.unsigned ofs) DENO with
        ⟨caddr, VBLK, CONCRETE, OFFSET, PERM, OFFSET_RANGE,
          ADDRESS_RANGE⟩
      have ZRANGE : 0 ≤ z ∧ z ≤ Int64.max_unsigned := by
        constructor
        · omega
        · change z ≤ Int64.modulus - 1
          rw [← Ptrofs.modulus_eq64 (by simp only [Archi.ptr64])]
          unfold Ptrofs.max_unsigned wordMaxUnsigned at ADDRESS_RANGE
          exact le_of_lt ADDRESS_RANGE.2
      simpa only [Int64.unsigned_repr z ZRANGE] using DENO

private theorem ptr_long_to_ptr_of_valid_access
    (chunk : memory_chunk) (m1 m2 : mem) (b : block)
    (ofs : ptrofs) (p : permission) (i : int64)
    (CE : concrete_extends m1 m2)
    (VALID : Mem.valid_access m1 chunk b (Ptrofs.unsigned ofs) p)
    (TOINT : Mem.to_int (Vptr b ofs) m2 = some (Vlong i)) :
    Mem.to_ptr (Vlong i) m2 = some (Vptr b ofs) := by
  have DENO := ptr_long_denormalize_of_valid_access chunk m1 m2 b ofs p i
    CE VALID TOINT
  rcases Mem.denormalize_info (Int64.unsigned i) m2 b
      (Ptrofs.unsigned ofs) DENO with
    ⟨caddr, VBLK, CONCRETE, OFFSET, PERM, OFFSET_RANGE, ADDRESS_RANGE⟩
  have NONZERO : Int64.eq i Int64.zero = false := by
        cases EQ : Int64.eq i Int64.zero with
        | false => rfl
        | true =>
            have VALUE_ZERO := Int64.same_if_eq
              i Int64.zero EQ
            have UNSIGNED_ZERO := congrArg Int64.unsigned VALUE_ZERO
            rw [Int64.unsigned_zero] at UNSIGNED_ZERO
            omega
  simp only [Mem.to_ptr, Archi.ptr64, if_pos, NONZERO,
    Bool.false_eq_true, if_false, DENO, Option.map_some,
    Ptrofs.repr_unsigned]

@[rocq_alias loadv_concrete_extends]
theorem loadv_concrete_extends (chunk : memory_chunk) (m1 m2 : mem)
    (addr1 addr2 v1 : val)
    (CEXT : concrete_extends m1 m2)
    (LDV : Mem.loadv chunk m1 addr1 = some v1)
    (BIND : val_intptr m2 addr1 addr2) :
    ∃ v2, Mem.loadv chunk m2 addr2 = some v2 ∧
      val_intptr m2 v1 v2 := by
  cases addr1 with
  | Vundef =>
      simp only [Mem.loadv, Mem.to_ptr] at LDV
      cases LDV
  | Vint i =>
      simp only [Mem.loadv, Mem.to_ptr, Archi.ptr64, Bool.not_true,
        Bool.false_eq_true, if_false] at LDV
      cases LDV
  | Vlong i =>
      cases BIND with
      | val_intptr_long =>
          cases ZERO : Int64.eq i Int64.zero with
          | true =>
              simp only [Mem.loadv, Mem.to_ptr, Archi.ptr64, if_pos,
                ZERO, Vnullptr] at LDV
              cases LDV
          | false =>
              simp only [Mem.loadv, Mem.to_ptr, Archi.ptr64, if_pos,
                ZERO, Bool.false_eq_true, if_false] at LDV ⊢
              cases DENO1 : Mem.denormalize (Int64.unsigned i) m1 with
              | none =>
                  simp only [DENO1, Option.map_none] at LDV
                  cases LDV
              | some p =>
                  rcases p with ⟨b, ofs⟩
                  simp only [DENO1, Option.map_some] at LDV
                  have DENO2 := denormalize_concrete_extends m1
                    (Int64.unsigned i) m2 b ofs CEXT DENO1
                  simp only [DENO2, Option.map_some]
                  exact load_concrete_extends chunk m1 m2 b
                    (Ptrofs.unsigned (Ptrofs.repr ofs)) v1 CEXT LDV
  | Vfloat f =>
      simp only [Mem.loadv, Mem.to_ptr] at LDV
      cases LDV
  | Vsingle f =>
      simp only [Mem.loadv, Mem.to_ptr] at LDV
      cases LDV
  | Vptr b ofs =>
      simp only [Mem.loadv, Mem.to_ptr] at LDV
      cases BIND with
      | val_intptr_ptr_ptr =>
          simp only [Mem.loadv, Mem.to_ptr]
          exact load_concrete_extends chunk m1 m2 b
            (Ptrofs.unsigned ofs) v1 CEXT LDV

      | val_intptr_ptr_int i b ofs BIT TOINT =>
          simp only [Archi.ptr64, Bool.true_eq_false] at BIT
      | val_intptr_ptr_long i b ofs BIT TOINT =>
          have VALID := Mem.load_valid_access m1 chunk b
            (Ptrofs.unsigned ofs) v1 LDV
          have TOPTR := ptr_long_to_ptr_of_valid_access chunk m1 m2 b ofs
            Readable i CEXT VALID TOINT
          unfold Mem.loadv
          rw [TOPTR]
          exact load_concrete_extends chunk m1 m2 b
            (Ptrofs.unsigned ofs) v1 CEXT LDV

@[rocq_alias bind_memval_list_refl]
theorem bind_memval_list_refl (m : mem) (vl : List memval) :
    List.Forall₂ (memval_intptr m) vl vl := by
  induction vl with
  | nil => exact List.Forall₂.nil
  | cons mv vl IH =>
      exact List.Forall₂.cons (memval_intptr_refl m mv) IH

private theorem forall₂_of_getElem?
    {R : α → β → Prop} (l1 : List α) (l2 : List β)
    (LENGTH : l1.length = l2.length)
    (REL : ∀ (i : Nat) (a : α) (b : β),
      l1[i]? = some a → l2[i]? = some b → R a b) :
    List.Forall₂ R l1 l2 := by
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => exact List.Forall₂.nil
      | cons b l2 =>
          simp only [List.length_nil, List.length_cons] at LENGTH
          omega
  | cons a l1 IH =>
      cases l2 with
      | nil =>
          simp only [List.length_cons, List.length_nil] at LENGTH
          omega
      | cons b l2 =>
          apply List.Forall₂.cons
          · exact REL 0 a b rfl rfl
          · apply IH l2 (Nat.succ.inj LENGTH)
            intro i a' b' GET1 GET2
            exact REL (i + 1) a' b'
              (by simpa only [List.getElem?_cons_succ] using GET1)
              (by simpa only [List.getElem?_cons_succ] using GET2)

private theorem ptr_long_encode_binded (m : mem) (b : block)
    (ofs : ptrofs) (i : int64)
    (TOINT : Mem.to_int (Vptr b ofs) m = some (Vlong i)) :
    List.Forall₂ (memval_intptr m)
      (inj_value_rec 8 (Vptr b ofs) Q64)
      (inj_bytes (encode_int 8 (Int64.unsigned i))) := by
  apply forall₂_of_getElem?
  · change 8 = (inj_bytes
      (encode_int 8 (Int64.unsigned i))).length
    simp only [length_inj_bytes, encode_int_length]
  · intro j source target SOURCE_GET TARGET_GET
    have LT : j < 8 := by
      by_contra NOTLT
      have NONE :
          (inj_value_rec 8 (Vptr b ofs) Q64)[j]? = none :=
        List.getElem?_eq_none (by
          change 8 ≤ j
          omega)
      rw [NONE] at SOURCE_GET
      cases SOURCE_GET
    have SOURCE_SHAPE := inj_value_rec_eight_get (Vptr b ofs) j LT
    have SOURCE_EQ :
        source = memval.Fragment (Vptr b ofs) Q64 (7 - j) :=
      Option.some.inj (SOURCE_GET.symm.trans SOURCE_SHAPE)
    subst source
    have TARGET_BYTE : is_byte_mv target = true :=
      (List.all_eq_true.mp
        (inj_bytes_all_bytes (encode_int 8 (Int64.unsigned i))))
        target (List.mem_of_getElem? TARGET_GET)
    cases target with
    | Undef => contradiction
    | Fragment v q n => contradiction
    | Byte bt =>
        apply memval_intptr_byte_frag64 b ofs i
          (inj_bytes (encode_int 8 (Int64.unsigned i))) bt (7 - j)
        · simp only [Archi.ptr64]
        · exact TOINT
        · simp only [Mptr, Archi.ptr64, if_pos, encode_val]
        · have REVERSE_EQ :
              (inj_bytes
                (encode_int 8 (Int64.unsigned i))).reverse[7 - j]? =
                (inj_bytes (encode_int 8 (Int64.unsigned i)))[j]? := by
              apply List.getElem?_reverse'
              simp only [length_inj_bytes, encode_int_length]
              omega
          simp only [rev_if_be_mv, Archi.big_endian,
            Bool.false_eq_true, if_false]
          rw [REVERSE_EQ]
          exact TARGET_GET

private theorem inj_value_rec_binded (m : mem) (n : Nat)
    (v1 v2 : val) (q : quantity) (BIND : val_intptr m v1 v2) :
    List.Forall₂ (memval_intptr m)
      (inj_value_rec n v1 q) (inj_value_rec n v2 q) := by
  induction n with
  | zero => exact List.Forall₂.nil
  | succ n IH =>
      exact List.Forall₂.cons
        (memval_intptr_frag v1 v2 q n BIND) IH

private theorem undef_list_binded (m : mem) (n : Nat)
    (vl : List memval) (LENGTH : vl.length = n) :
    List.Forall₂ (memval_intptr m)
      (List.replicate n memval.Undef) vl := by
  induction n generalizing vl with
  | zero =>
      cases vl with
      | nil => exact List.Forall₂.nil
      | cons mv vl =>
          simp only [List.length_cons] at LENGTH
          omega
  | succ n IH =>
      cases vl with
      | nil =>
          simp only [List.length_nil] at LENGTH
          omega
      | cons mv vl =>
          simp only [List.replicate_succ]
          exact List.Forall₂.cons (memval_intptr_undef mv)
            (IH vl (Nat.succ.inj LENGTH))

private theorem undef_fragments_binded (m : mem) (n : Nat)
    (q : quantity) (vl : List memval) (LENGTH : vl.length = n) :
    List.Forall₂ (memval_intptr m)
      (inj_value_rec n Vundef q) vl := by
  induction n generalizing vl with
  | zero =>
      cases vl with
      | nil => exact List.Forall₂.nil
      | cons mv vl =>
          simp only [List.length_cons] at LENGTH
          omega
  | succ n IH =>
      cases vl with
      | nil =>
          simp only [List.length_nil] at LENGTH
          omega
      | cons mv vl =>
          simp only [inj_value_rec]
          exact List.Forall₂.cons
            (memval_intptr_undef_frag q n mv)
            (IH vl (Nat.succ.inj LENGTH))

private theorem encode_undef_binded (m : mem) (chunk : memory_chunk)
    (v : val) :
    List.Forall₂ (memval_intptr m)
      (encode_val chunk Vundef) (encode_val chunk v) := by
  cases chunk with
  | Many32 =>
      change List.Forall₂ (memval_intptr m)
        (inj_value_rec 4 Vundef Q32) (encode_val Many32 v)
      apply undef_fragments_binded m 4 Q32
      exact encode_val_length Many32 v
  | Many64 =>
      change List.Forall₂ (memval_intptr m)
        (inj_value_rec 8 Vundef Q64) (encode_val Many64 v)
      apply undef_fragments_binded m 8 Q64
      exact encode_val_length Many64 v
  | Mint8signed =>
      change List.Forall₂ (memval_intptr m)
        (List.replicate 1 memval.Undef) (encode_val Mint8signed v)
      exact undef_list_binded m 1 _ (encode_val_length Mint8signed v)
  | Mint8unsigned =>
      change List.Forall₂ (memval_intptr m)
        (List.replicate 1 memval.Undef) (encode_val Mint8unsigned v)
      exact undef_list_binded m 1 _ (encode_val_length Mint8unsigned v)
  | Mint16signed =>
      change List.Forall₂ (memval_intptr m)
        (List.replicate 2 memval.Undef) (encode_val Mint16signed v)
      exact undef_list_binded m 2 _ (encode_val_length Mint16signed v)
  | Mint16unsigned =>
      change List.Forall₂ (memval_intptr m)
        (List.replicate 2 memval.Undef) (encode_val Mint16unsigned v)
      exact undef_list_binded m 2 _ (encode_val_length Mint16unsigned v)
  | Mint32 =>
      change List.Forall₂ (memval_intptr m)
        (List.replicate 4 memval.Undef) (encode_val Mint32 v)
      exact undef_list_binded m 4 _ (encode_val_length Mint32 v)
  | Mint64 =>
      change List.Forall₂ (memval_intptr m)
        (List.replicate 8 memval.Undef) (encode_val Mint64 v)
      exact undef_list_binded m 8 _ (encode_val_length Mint64 v)
  | Mfloat32 =>
      change List.Forall₂ (memval_intptr m)
        (List.replicate 4 memval.Undef) (encode_val Mfloat32 v)
      exact undef_list_binded m 4 _ (encode_val_length Mfloat32 v)
  | Mfloat64 =>
      change List.Forall₂ (memval_intptr m)
        (List.replicate 8 memval.Undef) (encode_val Mfloat64 v)
      exact undef_list_binded m 8 _ (encode_val_length Mfloat64 v)

@[rocq_alias bind_memval_intptr]
theorem bind_memval_intptr (m : mem) (chunk : memory_chunk)
    (v1 v2 : val) (BIND : val_intptr m v1 v2) :
    List.Forall₂ (memval_intptr m)
      (encode_val chunk v1) (encode_val chunk v2) := by
  cases BIND with
  | val_intptr_int i => exact bind_memval_list_refl m _
  | val_intptr_long i => exact bind_memval_list_refl m _
  | val_intptr_float f => exact bind_memval_list_refl m _
  | val_intptr_single f => exact bind_memval_list_refl m _
  | val_intptr_ptr_ptr b ofs => exact bind_memval_list_refl m _
  | val_intptr_ptr_int i b ofs BIT TOINT =>
      simp only [Archi.ptr64, Bool.true_eq_false] at BIT
  | val_intptr_ptr_long i b ofs BIT TOINT =>
      cases chunk with
      | Mint8signed =>
          simpa only [encode_val] using!
            (bind_memval_list_refl m
              (List.replicate 1 memval.Undef))
      | Mint8unsigned =>
          simpa only [encode_val] using!
            (bind_memval_list_refl m
              (List.replicate 1 memval.Undef))
      | Mint16signed =>
          simpa only [encode_val] using!
            (bind_memval_list_refl m
              (List.replicate 2 memval.Undef))
      | Mint16unsigned =>
          simpa only [encode_val] using!
            (bind_memval_list_refl m
              (List.replicate 2 memval.Undef))
      | Mint32 =>
          simpa only [encode_val, Archi.ptr64, if_pos] using!
            (bind_memval_list_refl m
              (List.replicate 4 memval.Undef))
      | Mint64 =>
          simpa only [encode_val, Archi.ptr64, if_pos, inj_value,
            size_quantity_nat] using
            (ptr_long_encode_binded m b ofs i TOINT)
      | Mfloat32 =>
          simpa only [encode_val] using!
            (bind_memval_list_refl m
              (List.replicate 4 memval.Undef))
      | Mfloat64 =>
          simpa only [encode_val] using!
            (bind_memval_list_refl m
              (List.replicate 8 memval.Undef))
      | Many32 =>
          simpa only [encode_val, inj_value, size_quantity_nat] using
            (inj_value_rec_binded m 4 (Vptr b ofs) (Vlong i) Q32
              (val_intptr_ptr_long i b ofs BIT TOINT))
      | Many64 =>
          simpa only [encode_val, inj_value, size_quantity_nat] using
            (inj_value_rec_binded m 8 (Vptr b ofs) (Vlong i) Q64
              (val_intptr_ptr_long i b ofs BIT TOINT))
  | val_intptr_undef => exact encode_undef_binded m chunk v2

@[rocq_alias store_concrete_extends]
theorem store_concrete_extends (chunk : memory_chunk) (m1 m2 : mem)
    (b : block) (ofs : _root_.Int) (v1 : val) (m1' : mem) (v2 : val)
    (CE : concrete_extends m1 m2)
    (STORE : Mem.store chunk m1 b ofs v1 = some m1')
    (BIND : val_intptr m2 v1 v2) :
    ∃ m2', Mem.store chunk m2 b ofs v2 = some m2' ∧
      concrete_extends m1' m2' := by
  have VLD1 := Mem.store_valid_access_3 chunk m1 b ofs v1 m1' STORE
  have VLD2 := valid_access_concrete_extends m1 m2 chunk b ofs
    Writable CE VLD1
  unfold Mem.store at STORE
  rw [if_pos VLD1] at STORE
  have SOURCE_EQ : Mem.storeMem m1 b ofs (encode_val chunk v1) = m1' :=
    Option.some.inj STORE
  subst m1'
  let m2' := Mem.storeMem m2 b ofs (encode_val chunk v2)
  have TARGET_STORE : Mem.store chunk m2 b ofs v2 = some m2' := by
    unfold Mem.store m2'
    rw [if_pos VLD2]
  refine ⟨m2', TARGET_STORE, ?_⟩
  constructor
  · exact CE.same_nextblock
  · intro b0 ofs0 k p PERM
    exact CE.extended_access b0 ofs0 k p PERM
  · intro b0 ofs0 PERM
    apply same_concrete_memval_intptr m2 m2' _ _ (by rfl)
    by_cases BLOCK : b0 = b
    · subst b0
      simp only [m2', Mem.storeMem, Mem.storeContents, PMap.gss]
      apply setN_concrete_extends
        (fun q => Mem.perm m1 b q Cur Readable) m2
        (encode_val chunk v1) (encode_val chunk v2)
        (bind_memval_intptr m2 chunk v1 v2 BIND) ofs
        (PMap.get b m1.mem_contents) (PMap.get b m2.mem_contents)
      · intro q ACCESS
        exact CE.extended_contents b q ACCESS
      · exact PERM
    · simp only [m2', Mem.storeMem, Mem.storeContents,
        PMap.gso b0 b _ _ BLOCK]
      exact CE.extended_contents b0 ofs0 PERM
  · intro b0 caddr CONCRETE
    exact CE.extended_concrete b0 caddr CONCRETE

@[rocq_alias storev_concrete_extends]
theorem storev_concrete_extends (chunk : memory_chunk) (m1 m2 : mem)
    (addr1 v1 : val) (m1' : mem) (addr2 v2 : val)
    (CEXT : concrete_extends m1 m2)
    (STRV : Mem.storev chunk m1 addr1 v1 = some m1')
    (BIND : val_intptr m2 addr1 addr2)
    (BIND' : val_intptr m2 v1 v2) :
    ∃ m2', Mem.storev chunk m2 addr2 v2 = some m2' ∧
      concrete_extends m1' m2' := by
  cases addr1 with
  | Vundef =>
      simp only [Mem.storev] at STRV
      cases STRV
  | Vint i =>
      simp only [Mem.storev, Archi.ptr64, Bool.not_true,
        Bool.false_eq_true, if_false] at STRV
      cases STRV
  | Vlong i =>
      cases BIND with
      | val_intptr_long =>
          simp only [Mem.storev, Archi.ptr64, if_pos] at STRV ⊢
          cases DENO1 : Mem.denormalize (Int64.unsigned i) m1 with
          | none =>
              simp only [DENO1, Option.bind_none] at STRV
              cases STRV
          | some p =>
              rcases p with ⟨b, ofs⟩
              simp only [DENO1, Option.bind_some] at STRV
              have DENO2 := denormalize_concrete_extends m1
                (Int64.unsigned i) m2 b ofs CEXT DENO1
              simp only [DENO2, Option.bind_some]
              exact store_concrete_extends chunk m1 m2 b ofs v1 m1' v2
                CEXT STRV BIND'
  | Vfloat f =>
      simp only [Mem.storev] at STRV
      cases STRV
  | Vsingle f =>
      simp only [Mem.storev] at STRV
      cases STRV
  | Vptr b ofs =>
      simp only [Mem.storev] at STRV
      cases BIND with
      | val_intptr_ptr_ptr =>
          simp only [Mem.storev]
          exact store_concrete_extends chunk m1 m2 b
            (Ptrofs.unsigned ofs) v1 m1' v2 CEXT STRV BIND'
      | val_intptr_ptr_int i b ofs BIT TOINT =>
          simp only [Archi.ptr64, Bool.true_eq_false] at BIT
      | val_intptr_ptr_long i b ofs BIT TOINT =>
          have VALID := Mem.store_valid_access_3 chunk m1 b
            (Ptrofs.unsigned ofs) v1 m1' STRV
          have DENO := ptr_long_denormalize_of_valid_access
            chunk m1 m2 b ofs Writable i CEXT VALID TOINT
          simp only [Mem.storev, Archi.ptr64, if_pos, DENO,
            Option.bind_some]
          exact store_concrete_extends chunk m1 m2 b
            (Ptrofs.unsigned ofs) v1 m1' v2 CEXT STRV BIND'

@[rocq_alias free_concrete_extends]
theorem free_concrete_extends (m1 m2 : mem) (b : block)
    (lo hi : _root_.Int) (m1' : mem)
    (CE : concrete_extends m1 m2)
    (FREE : Mem.free m1 b lo hi = some m1') :
    ∃ m2', Mem.free m2 b lo hi = some m2' ∧
      concrete_extends m1' m2' := by
  have RPERM1 := Mem.free_range_perm m1 b lo hi m1' FREE
  have RPERM2 := concrete_extends_range_perm m1 m2 b lo hi
    Cur Freeable CE RPERM1
  obtain ⟨m2', FREE2⟩ := Mem.range_perm_free m2 b lo hi RPERM2
  refine ⟨m2', FREE2, ?_⟩
  constructor
  · rw [Mem.nextblock_free m1 b lo hi m1' FREE,
      Mem.nextblock_free m2 b lo hi m2' FREE2]
    exact CE.same_nextblock
  · intro b0 ofs0 k p PERM
    have OLD_PERM := Mem.perm_free_3 m1 b lo hi m1' FREE
      b0 ofs0 k p PERM
    have TARGET_OLD := CE.extended_access b0 ofs0 k p OLD_PERM
    by_cases BLOCK : b0 = b
    · subst b0
      by_cases RANGE : lo ≤ ofs0 ∧ ofs0 < hi
      · exact (Mem.perm_free_2 m1 b lo hi m1' FREE
          ofs0 k p RANGE PERM).elim
      · apply Mem.perm_free_1 m2 b lo hi m2' FREE2
          b ofs0 k p
        · right
          omega
        · exact TARGET_OLD
    · apply Mem.perm_free_1 m2 b lo hi m2' FREE2
        b0 ofs0 k p (Or.inl BLOCK) TARGET_OLD
  · intro b0 ofs0 PERM
    have OLD_PERM := Mem.perm_free_3 m1 b lo hi m1' FREE
      b0 ofs0 Cur Readable PERM
    have REL := CE.extended_contents b0 ofs0 OLD_PERM
    have CONTENTS1 : m1'.mem_contents = m1.mem_contents := by
      rw [Mem.free_result m1 b lo hi m1' FREE]
      rfl
    have CONTENTS2 : m2'.mem_contents = m2.mem_contents := by
      rw [Mem.free_result m2 b lo hi m2' FREE2]
      rfl
    rw [CONTENTS1, CONTENTS2]
    exact same_concrete_memval_intptr m2 m2' _ _
      (Mem.concrete_free m2 b lo hi m2' FREE2) REL
  · intro b0 caddr CONCRETE
    have SOURCE_OLD : PTree.get b0 m1.mem_concrete = some caddr := by
      rw [Mem.concrete_free m1 b lo hi m1' FREE]
      exact CONCRETE
    have TARGET_OLD := CE.extended_concrete b0 caddr SOURCE_OLD
    rw [← Mem.concrete_free m2 b lo hi m2' FREE2]
    exact TARGET_OLD

@[rocq_alias alloc_concrete_extends]
theorem alloc_concrete_extends (m1 m2 : mem) (b : block)
    (lo hi : _root_.Int) (m1' : mem)
    (CE : concrete_extends m1 m2)
    (ALLOC : Mem.alloc m1 lo hi = (m1', b)) :
    ∃ m2', Mem.alloc m2 lo hi = (m2', b) ∧
      concrete_extends m1' m2' := by
  cases ALLOC2 : Mem.alloc m2 lo hi with
  | mk m2' b2 =>
      have BLOCK1 := Mem.alloc_result m1 lo hi m1' b ALLOC
      have BLOCK2 := Mem.alloc_result m2 lo hi m2' b2 ALLOC2
      have BLOCK_EQ : b2 = b :=
        BLOCK2.trans (CE.same_nextblock.symm.trans BLOCK1.symm)
      rw [BLOCK_EQ] at ALLOC2
      refine ⟨m2', ?_, ?_⟩
      · exact Prod.ext rfl BLOCK_EQ
      constructor
      · rw [Mem.nextblock_alloc m1 lo hi m1' b ALLOC,
          Mem.nextblock_alloc m2 lo hi m2' b ALLOC2,
          CE.same_nextblock]
      · intro b0 ofs k p PERM
        by_cases BLOCK : b0 = b
        · subst b0
          have RANGE := Mem.perm_alloc_3 m1 lo hi m1' b ALLOC
            ofs k p PERM
          have FREEABLE := Mem.perm_alloc_2 m2 lo hi m2' b ALLOC2
            ofs k RANGE
          exact Mem.perm_implies m2' b ofs k Freeable p
            FREEABLE (perm_F_any p)
        · have SOURCE_OLD := Mem.perm_alloc_4 m1 lo hi m1' b ALLOC
            b0 ofs k p PERM BLOCK
          have TARGET_OLD := CE.extended_access b0 ofs k p SOURCE_OLD
          exact Mem.perm_alloc_1 m2 lo hi m2' b ALLOC2
            b0 ofs k p TARGET_OLD
      · intro b0 ofs PERM
        by_cases BLOCK : b0 = b
        · subst b0
          have SOURCE_MEM : (Mem.alloc m1 lo hi).1 = m1' :=
            congrArg Prod.fst ALLOC
          have TARGET_MEM : (Mem.alloc m2 lo hi).1 = m2' :=
            congrArg Prod.fst ALLOC2
          have TARGET_BLOCK : b = m2.nextblock :=
            BLOCK1.trans CE.same_nextblock
          have SOURCE_VALUE :
              ZMap.get ofs (PMap.get b (Mem.allocContents m1)) =
                memval.Undef := by
            rw [BLOCK1]
            simp only [Mem.allocContents, PMap.gss, ZMap.gi]
          have TARGET_VALUE :
              ZMap.get ofs (PMap.get b (Mem.allocContents m2)) =
                memval.Undef := by
            rw [TARGET_BLOCK]
            simp only [Mem.allocContents, PMap.gss, ZMap.gi]
          rw [← SOURCE_MEM, ← TARGET_MEM]
          simp only [Mem.alloc]
          rw [SOURCE_VALUE, TARGET_VALUE]
          exact memval_intptr_undef _
        · have SOURCE_OLD_PERM := Mem.perm_alloc_4
            m1 lo hi m1' b ALLOC b0 ofs Cur Readable PERM BLOCK
          have REL := CE.extended_contents b0 ofs SOURCE_OLD_PERM
          have SOURCE_MEM : (Mem.alloc m1 lo hi).1 = m1' :=
            congrArg Prod.fst ALLOC
          have TARGET_MEM : (Mem.alloc m2 lo hi).1 = m2' :=
            congrArg Prod.fst ALLOC2
          have SOURCE_CONTENTS :
              m1'.mem_contents = Mem.allocContents m1 := by
            rw [← SOURCE_MEM]
            rfl
          have TARGET_CONTENTS :
              m2'.mem_contents = Mem.allocContents m2 := by
            rw [← TARGET_MEM]
            rfl
          have BLOCK_SOURCE : b0 ≠ m1.nextblock := by
            intro EQ
            apply BLOCK
            exact EQ.trans BLOCK1.symm
          have BLOCK_TARGET : b0 ≠ m2.nextblock := by
            intro EQ
            apply BLOCK
            exact EQ.trans (CE.same_nextblock.symm.trans BLOCK1.symm)
          rw [SOURCE_CONTENTS, TARGET_CONTENTS]
          simp only [Mem.allocContents,
            PMap.gso b0 m1.nextblock _ _ BLOCK_SOURCE,
            PMap.gso b0 m2.nextblock _ _ BLOCK_TARGET]
          exact same_concrete_memval_intptr m2 m2' _ _
            (Mem.concrete_alloc m2 lo hi m2' b ALLOC2) REL
      · intro b0 caddr CONCRETE
        have SOURCE_OLD : PTree.get b0 m1.mem_concrete = some caddr := by
          rw [Mem.concrete_alloc m1 lo hi m1' b ALLOC]
          exact CONCRETE
        have TARGET_OLD := CE.extended_concrete b0 caddr SOURCE_OLD
        rw [← Mem.concrete_alloc m2 lo hi m2' b ALLOC2]
        exact TARGET_OLD

private theorem capture_preserves_concrete (m m' : mem) (b : block)
    (addr : _root_.Int) (CAPTURE : Mem.capture m b addr m')
    (blk : block) (caddr : _root_.Int)
    (CONCRETE : PTree.get blk m.mem_concrete = some caddr) :
    PTree.get blk m'.mem_concrete = some caddr := by
  by_cases BLOCK : blk = b
  · subst blk
    cases CAPTURE with
    | capture_intro _ _ _ _ _ PREVADDR =>
        have SAME := (PREVADDR caddr CONCRETE).2
        rw [← SAME]
        exact CONCRETE
  · rw [← Mem.concrete_other CAPTURE blk BLOCK]
    exact CONCRETE

private theorem ptr_to_int_capture (m m' : mem) (b : block)
    (addr : _root_.Int) (CAPTURE : Mem.capture m b addr m')
    (blk : block) (ofs : ptrofs) (v : val)
    (TOINT : Mem.to_int (Vptr blk ofs) m = some v) :
    Mem.to_int (Vptr blk ofs) m' = some v := by
  unfold Mem.to_int Mem.ptr2int_v Mem.ptr2int at TOINT ⊢
  cases CONCRETE : PTree.get blk m.mem_concrete with
  | none =>
      simp only [CONCRETE, Option.map_none] at TOINT
      contradiction
  | some caddr =>
      have CONCRETE' := capture_preserves_concrete m m' b addr CAPTURE
        blk caddr CONCRETE
      simpa only [CONCRETE, CONCRETE', Option.map_some] using TOINT

private theorem val_intptr_capture (m m' : mem) (b : block)
    (addr : _root_.Int) (CAPTURE : Mem.capture m b addr m')
    (v1 v2 : val) (BIND : val_intptr m v1 v2) :
    val_intptr m' v1 v2 := by
  cases BIND with
  | val_intptr_int i => exact val_intptr_int i
  | val_intptr_long i => exact val_intptr_long i
  | val_intptr_float f => exact val_intptr_float f
  | val_intptr_single f => exact val_intptr_single f
  | val_intptr_ptr_ptr blk ofs => exact val_intptr_ptr_ptr blk ofs
  | val_intptr_ptr_int i blk ofs BIT TOINT =>
      exact val_intptr_ptr_int i blk ofs BIT
        (ptr_to_int_capture m m' b addr CAPTURE blk ofs (Vint i) TOINT)
  | val_intptr_ptr_long i blk ofs BIT TOINT =>
      exact val_intptr_ptr_long i blk ofs BIT
        (ptr_to_int_capture m m' b addr CAPTURE blk ofs (Vlong i) TOINT)
  | val_intptr_undef => exact val_intptr_undef _

private theorem memval_intptr_capture (m m' : mem) (b : block)
    (addr : _root_.Int) (CAPTURE : Mem.capture m b addr m')
    (mv1 mv2 : memval) (BIND : memval_intptr m mv1 mv2) :
    memval_intptr m' mv1 mv2 := by
  cases BIND with
  | memval_intptr_byte n => exact memval_intptr_byte n
  | memval_intptr_byte_frag64 blk ofs i bl bt n BIT TOINT ENCODE NTH =>
      exact memval_intptr_byte_frag64 blk ofs i bl bt n BIT
        (ptr_to_int_capture m m' b addr CAPTURE blk ofs (Vlong i) TOINT)
        ENCODE NTH
  | memval_intptr_byte_frag32 blk ofs i bl bt n BIT TOINT ENCODE NTH =>
      exact memval_intptr_byte_frag32 blk ofs i bl bt n BIT
        (ptr_to_int_capture m m' b addr CAPTURE blk ofs (Vint i) TOINT)
        ENCODE NTH
  | memval_intptr_frag v1 v2 q n BIND =>
      exact memval_intptr_frag v1 v2 q n
        (val_intptr_capture m m' b addr CAPTURE v1 v2 BIND)
  | memval_intptr_undef_frag q n => exact memval_intptr_undef_frag q n _
  | memval_intptr_undef => exact memval_intptr_undef _

@[rocq_alias capture_concrete_extends]
theorem capture_concrete_extends (m1 m2 m2' : mem) (b : block)
    (addr : _root_.Int) (CE : concrete_extends m1 m2)
    (CAPTURE : Mem.capture m2 b addr m2') :
    ∃ m1', Mem.capture m1 b addr m1' ∧ concrete_extends m1' m2' := by
  have CAPTURE_COPY := CAPTURE
  cases CAPTURE_COPY with
  | capture_intro TARGET_VALID CONTENTS ACCESS NEXTBLOCK CAPTURED PREVADDR =>
      have SOURCE_VALID : Mem.valid_block m1 b := by
        unfold Mem.valid_block at TARGET_VALID ⊢
        rw [CE.same_nextblock]
        exact TARGET_VALID
      cases SOURCE_CONCRETE : PTree.get b m1.mem_concrete with
      | some caddr =>
          have TARGET_CONCRETE :=
            CE.extended_concrete b caddr SOURCE_CONCRETE
          have PREVIOUS := PREVADDR caddr TARGET_CONCRETE
          refine ⟨m1, ?_, ?_⟩
          · apply Mem.capture.capture_intro SOURCE_VALID rfl rfl rfl
            · intro NONE
              rw [SOURCE_CONCRETE] at NONE
              contradiction
            · intro previous_addr CONCRETE
              have PREVIOUS_EQ : previous_addr = caddr :=
                Option.some.inj (CONCRETE.symm.trans SOURCE_CONCRETE)
              exact ⟨PREVIOUS_EQ.trans PREVIOUS.1, rfl⟩
          · constructor
            · exact CE.same_nextblock.trans NEXTBLOCK
            · intro blk ofs k p PERM
              have TARGET_PERM := CE.extended_access blk ofs k p PERM
              unfold Mem.perm at TARGET_PERM ⊢
              rw [← ACCESS]
              exact TARGET_PERM
            · intro blk ofs PERM
              have REL := CE.extended_contents blk ofs PERM
              rw [← CONTENTS]
              exact memval_intptr_capture m2 m2' b addr CAPTURE _ _ REL
            · intro blk concrete_addr CONCRETE
              have TARGET_OLD :=
                CE.extended_concrete blk concrete_addr CONCRETE
              exact capture_preserves_concrete m2 m2' b addr CAPTURE
                blk concrete_addr TARGET_OLD
      | none =>
          let conc_m1' := PTree.set b addr m1.mem_concrete
          have SAME : ∀ blk concrete_addr,
              PTree.get blk conc_m1' = some concrete_addr →
              PTree.get blk m2'.mem_concrete = some concrete_addr := by
            intro blk concrete_addr CONCRETE
            by_cases BLOCK : blk = b
            · subst blk
              have CONCRETE_EQ : concrete_addr = addr :=
                Option.some.inj
                  (CONCRETE.symm.trans (PTree.gss b addr m1.mem_concrete))
              subst concrete_addr
              exact Mem.capture_concrete m2 b addr m2' CAPTURE
            · have SOURCE_OLD :
                  PTree.get blk m1.mem_concrete = some concrete_addr := by
                simpa only [conc_m1',
                  PTree.gso blk b addr m1.mem_concrete BLOCK] using CONCRETE
              have TARGET_OLD :=
                CE.extended_concrete blk concrete_addr SOURCE_OLD
              exact capture_preserves_concrete m2 m2' b addr CAPTURE
                blk concrete_addr TARGET_OLD
          have LIFT_ADDR : ∀ concrete_addr blk,
              Mem.addr_in_block conc_m1' m1.mem_access concrete_addr blk →
              Mem.addr_in_block m2'.mem_concrete m2'.mem_access
                concrete_addr blk := by
            intro concrete_addr blk IN_BLOCK
            cases IN_BLOCK with
            | addr_in_block_intro zero_addr CONCRETE PERMISSION RANGE =>
                rcases PERMISSION with ⟨p, PERMISSION⟩
                have TARGET_CONCRETE := SAME blk zero_addr CONCRETE
                have SOURCE_PERM :
                    Mem.perm m1 blk (concrete_addr - zero_addr) Max
                      Nonempty := by
                  unfold Mem.perm Mem.perm_order'
                  rw [PERMISSION]
                  exact perm_any_N p
                have TARGET_PERM := CE.extended_access blk
                  (concrete_addr - zero_addr) Max Nonempty SOURCE_PERM
                have TARGET_PERM' :
                    Mem.perm m2' blk (concrete_addr - zero_addr) Max
                      Nonempty := by
                  unfold Mem.perm at TARGET_PERM ⊢
                  rw [← ACCESS]
                  exact TARGET_PERM
                unfold Mem.perm Mem.perm_order' at TARGET_PERM'
                cases TARGET_ACCESS :
                    PMap.get blk m2'.mem_access
                      (concrete_addr - zero_addr) Max with
                | none =>
                    simp only [TARGET_ACCESS] at TARGET_PERM'
                | some target_permission =>
                    exact Mem.addr_in_block.addr_in_block_intro zero_addr
                      TARGET_CONCRETE ⟨target_permission, TARGET_ACCESS⟩ RANGE
          let m1' : mem := {
            mem_contents := m1.mem_contents
            mem_access := m1.mem_access
            mem_concrete := conc_m1'
            nextblock := m1.nextblock
            access_max := m1.access_max
            nextblock_noaccess := m1.nextblock_noaccess
            contents_default := m1.contents_default
            nextblocks_logical := by
              intro blk NOT_VALID
              by_cases BLOCK : blk = b
              · subst blk
                exact (NOT_VALID SOURCE_VALID).elim
              · simpa only [conc_m1',
                  PTree.gso blk b addr m1.mem_concrete BLOCK] using
                    m1.nextblocks_logical blk NOT_VALID
            valid_address_bounded := by
              intro blk concrete_addr IN_BLOCK
              exact m2'.valid_address_bounded blk concrete_addr
                (LIFT_ADDR concrete_addr blk IN_BLOCK)
            no_concrete_overlap := by
              intro concrete_addr blk1 blk2 IN_BLOCK1 IN_BLOCK2
              exact m2'.no_concrete_overlap concrete_addr blk1 blk2
                (LIFT_ADDR concrete_addr blk1 IN_BLOCK1)
                (LIFT_ADDR concrete_addr blk2 IN_BLOCK2)
            concrete_align := by
              intro blk zero_addr CONCRETE ofs chunk PERMISSIONS
              apply m2'.concrete_align blk zero_addr
                (SAME blk zero_addr CONCRETE) ofs chunk
              intro o LOWER UPPER
              have SOURCE_PERM := PERMISSIONS o LOWER UPPER
              have TARGET_PERM := CE.extended_access blk o Max Nonempty
                SOURCE_PERM
              unfold Mem.perm at TARGET_PERM
              rw [← ACCESS]
              exact TARGET_PERM
            weak_valid_address_range := by
              intro blk zero_addr ofs CONCRETE LOWER UPPER VALID
              apply m2'.weak_valid_address_range blk zero_addr ofs
                (SAME blk zero_addr CONCRETE) LOWER UPPER
              rw [← ACCESS]
              exact _weak_valid_concrete_extends m1 m2 CE blk ofs Max VALID
          }
          refine ⟨m1', ?_, ?_⟩
          · apply Mem.capture.capture_intro (m2 := m1') SOURCE_VALID rfl rfl rfl
            · intro _
              rfl
            · intro previous_addr CONCRETE
              rw [SOURCE_CONCRETE] at CONCRETE
              contradiction
          · constructor
            · exact CE.same_nextblock.trans NEXTBLOCK
            · intro blk ofs k p PERM
              change Mem.perm m1 blk ofs k p at PERM
              have TARGET_PERM := CE.extended_access blk ofs k p PERM
              unfold Mem.perm at TARGET_PERM ⊢
              rw [← ACCESS]
              exact TARGET_PERM
            · intro blk ofs PERM
              change Mem.perm m1 blk ofs Cur Readable at PERM
              change memval_intptr m2'
                (ZMap.get ofs (PMap.get blk m1.mem_contents))
                (ZMap.get ofs (PMap.get blk m2'.mem_contents))
              have REL := CE.extended_contents blk ofs PERM
              rw [← CONTENTS]
              exact memval_intptr_capture m2 m2' b addr CAPTURE _ _ REL
            · intro blk concrete_addr CONCRETE
              change PTree.get blk conc_m1' = some concrete_addr at CONCRETE
              exact SAME blk concrete_addr CONCRETE

@[rocq_alias capture_concrete_extends_backward_progress]
theorem capture_concrete_extends_backward_progress
    (m1 : mem) (b : block) (addr : _root_.Int) (m1' m2 : mem)
    (CONC : concrete_extends m1 m1')
    (CAPTURE : Mem.capture m1 b addr m2) :
    (∃ m2' addr', Mem.capture m1' b addr' m2') ∨
      Mem.capture_oom m1' b := by
  have CAPTURE_COPY := CAPTURE
  cases CAPTURE_COPY with
  | capture_intro SOURCE_VALID _ _ _ _ _ =>
      have TARGET_VALID : Mem.valid_block m1' b := by
        unfold Mem.valid_block at SOURCE_VALID ⊢
        rw [← CONC.same_nextblock]
        exact SOURCE_VALID
      classical
      by_cases EXISTS : ∃ m2' addr', Mem.capture m1' b addr' m2'
      · exact Or.inl EXISTS
      · apply Or.inr
        constructor
        · exact TARGET_VALID
        · intro addr' m2' TARGET_CAPTURE
          exact EXISTS ⟨m2', addr', TARGET_CAPTURE⟩

@[rocq_alias loadbytes_concrete_extends]
theorem loadbytes_concrete_extends
    (m1 m2 : mem) (b : block) (ofs len : _root_.Int)
    (bytes1 : List memval)
    (CONC : concrete_extends m1 m2)
    (LD : Mem.loadbytes m1 b ofs len = some bytes1) :
    ∃ bytes2, Mem.loadbytes m2 b ofs len = some bytes2 ∧
      List.Forall₂ (memval_intptr m2) bytes1 bytes2 := by
  unfold Mem.loadbytes at LD
  split at LD
  next SOURCE_PERM =>
    injection LD with BYTES
    subst bytes1
    have TARGET_PERM := concrete_extends_range_perm_implies
      m1 m2 CONC b ofs (ofs + len) Cur Readable SOURCE_PERM
    let bytes2 := Mem.getN len.toNat ofs (PMap.get b m2.mem_contents)
    refine ⟨bytes2, ?_, ?_⟩
    · unfold Mem.loadbytes
      rw [if_pos TARGET_PERM]
    · apply getN_concrete_extends m1 m2 b ofs len.toNat CONC
      by_cases NONNEG : 0 ≤ len
      · simpa only [Int.toNat_of_nonneg NONNEG] using SOURCE_PERM
      · have NONPOS : len ≤ 0 := le_of_not_ge NONNEG
        have NAT_ZERO : len.toNat = 0 := Int.toNat_of_nonpos NONPOS
        rw [NAT_ZERO]
        intro q LOWER UPPER
        omega
  next _ => contradiction

@[rocq_alias storebytes_within_concrete_extends]
theorem storebytes_within_concrete_extends
    (m1 m2 : mem) (b : block) (ofs : _root_.Int)
    (bytes1 : List memval) (m1' : mem) (bytes2 : List memval)
    (CONC : concrete_extends m1 m2)
    (SB : Mem.storebytes m1 b ofs bytes1 = some m1')
    (BIND : List.Forall₂ (memval_intptr m2) bytes1 bytes2) :
    ∃ m2', Mem.storebytes m2 b ofs bytes2 = some m2' ∧
      concrete_extends m1' m2' := by
  have LENGTH : bytes1.length = bytes2.length := BIND.length_eq
  have SOURCE_PERM := Mem.storebytes_range_perm m1 b ofs bytes1 m1' SB
  have TARGET_PERM : Mem.range_perm m2 b ofs
      (ofs + _root_.Int.ofNat bytes2.length) Cur Writable := by
    rw [← LENGTH]
    exact concrete_extends_range_perm_implies m1 m2 CONC b ofs
      (ofs + _root_.Int.ofNat bytes1.length) Cur Writable SOURCE_PERM
  obtain ⟨m2', STORE⟩ := Mem.range_perm_storebytes m2 b ofs bytes2 TARGET_PERM
  refine ⟨m2', STORE, ?_⟩
  constructor
  · rw [Mem.nextblock_storebytes m1 b ofs bytes1 m1' SB,
      Mem.nextblock_storebytes m2 b ofs bytes2 m2' STORE]
    exact CONC.same_nextblock
  · intro b0 ofs0 k p PERM
    have SOURCE_OLD := Mem.perm_storebytes_2 m1 b ofs bytes1 m1' SB
      b0 ofs0 k p PERM
    have TARGET_OLD := CONC.extended_access b0 ofs0 k p SOURCE_OLD
    exact Mem.perm_storebytes_1 m2 b ofs bytes2 m2' STORE
      b0 ofs0 k p TARGET_OLD
  · intro b0 ofs0 PERM
    have SOURCE_OLD := Mem.perm_storebytes_2 m1 b ofs bytes1 m1' SB
      b0 ofs0 Cur Readable PERM
    rw [Mem.storebytes_mem_contents m1 b ofs bytes1 m1' SB,
      Mem.storebytes_mem_contents m2 b ofs bytes2 m2' STORE]
    by_cases BLOCK : b0 = b
    · subst b0
      simp only [PMap.gss]
      apply setN_concrete_extends
        (fun q => Mem.perm m1 b q Cur Readable) m2'
        bytes1 bytes2
      · exact same_concrete_memval_intptr_list m2 m2' bytes1 bytes2
          (Mem.concrete_storebytes m2 b ofs bytes2 m2' STORE) BIND
      · intro q ACCESS
        exact same_concrete_memval_intptr m2 m2' _ _
          (Mem.concrete_storebytes m2 b ofs bytes2 m2' STORE)
          (CONC.extended_contents b q ACCESS)
      · exact SOURCE_OLD
    · rw [PMap.gso b0 b _ _ BLOCK, PMap.gso b0 b _ _ BLOCK]
      exact same_concrete_memval_intptr m2 m2' _ _
        (Mem.concrete_storebytes m2 b ofs bytes2 m2' STORE)
        (CONC.extended_contents b0 ofs0 SOURCE_OLD)
  · intro b0 caddr CONCRETE
    have SOURCE_OLD : PTree.get b0 m1.mem_concrete = some caddr := by
      rw [Mem.concrete_storebytes m1 b ofs bytes1 m1' SB]
      exact CONCRETE
    have TARGET_OLD := CONC.extended_concrete b0 caddr SOURCE_OLD
    rw [← Mem.concrete_storebytes m2 b ofs bytes2 m2' STORE]
    exact TARGET_OLD

@[rocq_alias to_int_bind]
theorem to_int_bind (m m' : mem) (v v' : val)
    (CONCEXT : concrete_extends m m')
    (BIND : val_intptr m' v v') :
    val_intptr m' (to_int_val m v) (to_int_val m' v') := by
  cases BIND with
  | val_intptr_int i =>
      exact val_intptr_int i
  | val_intptr_long i =>
      exact val_intptr_long i
  | val_intptr_float f =>
      exact val_intptr_undef _
  | val_intptr_single f =>
      exact val_intptr_undef _
  | val_intptr_undef v' =>
      exact val_intptr_undef _
  | val_intptr_ptr_ptr b ofs =>
      unfold to_int_val option_to_val
      unfold Mem.to_int Mem.ptr2int_v
      cases P2I : Mem.ptr2int b (Ptrofs.unsigned ofs) m with
      | none =>
          simp only [P2I]
          exact val_intptr_undef _
      | some addr =>
          have P2I' := ptr2int_conc_ext m m' b
            (Ptrofs.unsigned ofs) addr CONCEXT P2I
          simp only [P2I, P2I']
          cases BIT : Archi.ptr64
          · exact val_intptr_int _
          · exact val_intptr_long _
  | val_intptr_ptr_int i b ofs BIT TOINT =>
      unfold to_int_val option_to_val
      unfold Mem.to_int Mem.ptr2int_v at TOINT ⊢
      cases P2I : Mem.ptr2int b (Ptrofs.unsigned ofs) m with
      | none =>
          simp only [P2I]
          exact val_intptr_undef _
      | some addr =>
          have P2I' := ptr2int_conc_ext m m' b
            (Ptrofs.unsigned ofs) addr CONCEXT P2I
          simp only [P2I, P2I', BIT, Bool.false_eq_true, if_false] at TOINT ⊢
          injection TOINT with EQ
          injection EQ with EQI
          subst i
          exact val_intptr_int _
  | val_intptr_ptr_long i b ofs BIT TOINT =>
      unfold to_int_val option_to_val
      unfold Mem.to_int Mem.ptr2int_v at TOINT ⊢
      cases P2I : Mem.ptr2int b (Ptrofs.unsigned ofs) m with
      | none =>
          simp only [P2I]
          exact val_intptr_undef _
      | some addr =>
          have P2I' := ptr2int_conc_ext m m' b
            (Ptrofs.unsigned ofs) addr CONCEXT P2I
          simp only [P2I, P2I', BIT, if_pos] at TOINT ⊢
          injection TOINT with EQ
          injection EQ with EQI
          subst i
          exact val_intptr_long _

private theorem offset_ptr_int_add_bind
    (m : mem) (b : block) (ofs : ptrofs) (i n : int)
    (BIT : Archi.ptr64 = false)
    (TOINT : Mem.to_int (Vptr b ofs) m = some (Vint i)) :
    val_intptr m
      (Vptr b (Ptrofs.add ofs (Ptrofs.of_int n)))
      (Vint (Int.add i n)) := by
  apply val_intptr_ptr_int (Int.add i n) b
    (Ptrofs.add ofs (Ptrofs.of_int n)) BIT
  unfold Mem.to_int Mem.ptr2int_v Mem.ptr2int at TOINT ⊢
  cases HCONC : PTree.get b m.mem_concrete with
  | none => simp [HCONC] at TOINT
  | some caddr =>
      simp only [HCONC, Option.map_some] at TOINT ⊢
      simp only [BIT, Bool.false_eq_true, if_false] at TOINT ⊢
      injection TOINT with HI
      injection HI with HI
      subst i
      congr 2
      apply word_ext
      simp only [Int.add, wordAdd, Int.repr, wordRepr,
        Ptrofs.add, Ptrofs.of_int, Ptrofs.repr, Ptrofs.unsigned,
        wordModulus]
      simp only [Ptrofs.wordsize, BIT, Bool.false_eq_true, if_false]
      change (caddr + ((ofs.intval + n.intval % (2 : _root_.Int) ^ 32) %
            (2 : _root_.Int) ^ 32)) % (2 : _root_.Int) ^ 32 =
        (((caddr + ofs.intval) % (2 : _root_.Int) ^ 32 + n.intval) %
          (2 : _root_.Int) ^ 32)
      simp only [_root_.Int.add_emod_emod, _root_.Int.emod_add_emod,
        _root_.Int.add_assoc]

private theorem offset_ptr_long_add_bind
    (m : mem) (b : block) (ofs : ptrofs) (i n : int64)
    (BIT : Archi.ptr64 = true)
    (TOINT : Mem.to_int (Vptr b ofs) m = some (Vlong i)) :
    val_intptr m
      (Vptr b (Ptrofs.add ofs (Ptrofs.of_int64 n)))
      (Vlong (Int64.add i n)) := by
  apply val_intptr_ptr_long (Int64.add i n) b
    (Ptrofs.add ofs (Ptrofs.of_int64 n)) BIT
  unfold Mem.to_int Mem.ptr2int_v Mem.ptr2int at TOINT ⊢
  cases HCONC : PTree.get b m.mem_concrete with
  | none => simp [HCONC] at TOINT
  | some caddr =>
      simp only [HCONC, Option.map_some] at TOINT ⊢
      simp only [BIT, if_pos] at TOINT ⊢
      injection TOINT with HI
      injection HI with HI
      subst i
      congr 2
      apply word_ext
      simp only [Int64.add, wordAdd, Int64.repr, wordRepr,
        Ptrofs.add, Ptrofs.of_int64, Ptrofs.repr, Ptrofs.unsigned,
        wordModulus]
      simp only [Ptrofs.wordsize, BIT, if_pos]
      change (caddr + ((ofs.intval + n.intval % (2 : _root_.Int) ^ 64) %
            (2 : _root_.Int) ^ 64)) % (2 : _root_.Int) ^ 64 =
        (((caddr + ofs.intval) % (2 : _root_.Int) ^ 64 + n.intval) %
          (2 : _root_.Int) ^ 64)
      simp only [_root_.Int.add_emod_emod, _root_.Int.emod_add_emod,
        _root_.Int.add_assoc]

private theorem offset_ptr_int_sub_bind
    (m : mem) (b : block) (ofs : ptrofs) (i n : int)
    (BIT : Archi.ptr64 = false)
    (TOINT : Mem.to_int (Vptr b ofs) m = some (Vint i)) :
    val_intptr m
      (Vptr b (Ptrofs.sub ofs (Ptrofs.of_int n)))
      (Vint (Int.sub i n)) := by
  apply val_intptr_ptr_int (Int.sub i n) b
    (Ptrofs.sub ofs (Ptrofs.of_int n)) BIT
  unfold Mem.to_int Mem.ptr2int_v Mem.ptr2int at TOINT ⊢
  cases HCONC : PTree.get b m.mem_concrete with
  | none => simp [HCONC] at TOINT
  | some caddr =>
      simp only [HCONC, Option.map_some] at TOINT ⊢
      simp only [BIT, Bool.false_eq_true, if_false] at TOINT ⊢
      injection TOINT with HI
      injection HI with HI
      subst i
      congr 2
      apply word_ext
      simp only [Int.sub, wordSub, Int.repr, wordRepr,
        Ptrofs.sub, Ptrofs.of_int, Ptrofs.repr, Ptrofs.unsigned,
        wordModulus]
      simp only [Ptrofs.wordsize, BIT, Bool.false_eq_true, if_false]
      change (caddr + ((ofs.intval - n.intval % (2 : _root_.Int) ^ 32) %
            (2 : _root_.Int) ^ 32)) % (2 : _root_.Int) ^ 32 =
        (((caddr + ofs.intval) % (2 : _root_.Int) ^ 32 - n.intval) %
          (2 : _root_.Int) ^ 32)
      rw [_root_.Int.emod_sub_emod, _root_.Int.sub_emod_emod]
      omega

private theorem offset_ptr_long_sub_bind
    (m : mem) (b : block) (ofs : ptrofs) (i n : int64)
    (BIT : Archi.ptr64 = true)
    (TOINT : Mem.to_int (Vptr b ofs) m = some (Vlong i)) :
    val_intptr m
      (Vptr b (Ptrofs.sub ofs (Ptrofs.of_int64 n)))
      (Vlong (Int64.sub i n)) := by
  apply val_intptr_ptr_long (Int64.sub i n) b
    (Ptrofs.sub ofs (Ptrofs.of_int64 n)) BIT
  unfold Mem.to_int Mem.ptr2int_v Mem.ptr2int at TOINT ⊢
  cases HCONC : PTree.get b m.mem_concrete with
  | none => simp [HCONC] at TOINT
  | some caddr =>
      simp only [HCONC, Option.map_some] at TOINT ⊢
      simp only [BIT, if_pos] at TOINT ⊢
      injection TOINT with HI
      injection HI with HI
      subst i
      congr 2
      apply word_ext
      simp only [Int64.sub, wordSub, Int64.repr, wordRepr,
        Ptrofs.sub, Ptrofs.of_int64, Ptrofs.repr, Ptrofs.unsigned,
        wordModulus]
      simp only [Ptrofs.wordsize, BIT, if_pos]
      change (caddr + ((ofs.intval - n.intval % (2 : _root_.Int) ^ 64) %
            (2 : _root_.Int) ^ 64)) % (2 : _root_.Int) ^ 64 =
        (((caddr + ofs.intval) % (2 : _root_.Int) ^ 64 - n.intval) %
          (2 : _root_.Int) ^ 64)
      rw [_root_.Int.emod_sub_emod, _root_.Int.sub_emod_emod]
      omega

@[rocq_alias add_bind]
theorem add_bind (m2 : mem) (v1 v2 v1' v2' : val)
    (BIND1 : val_intptr m2 v1 v1')
    (BIND2 : val_intptr m2 v2 v2') :
    val_intptr m2 (Val.add v1 v2) (Val.add v1' v2') := by
  cases BIND1 with
  | val_intptr_long i => exact val_intptr_undef _
  | val_intptr_float f => exact val_intptr_undef _
  | val_intptr_single f => exact val_intptr_undef _
  | val_intptr_undef v => exact val_intptr_undef _
  | val_intptr_int i =>
      cases BIND2 with
      | val_intptr_int j => exact val_intptr_int (Int.add i j)
      | val_intptr_ptr_ptr b ofs =>
          exact val_intptr_refl m2 (Val.add (Vint i) (Vptr b ofs))
      | val_intptr_ptr_int j b ofs BIT TOINT =>
          have H := offset_ptr_int_add_bind m2 b ofs j i BIT TOINT
          simpa only [Val.add, BIT, Bool.false_eq_true, if_false,
            Int.add_commut] using H
      | val_intptr_ptr_long j b ofs BIT TOINT =>
          simp only [Val.add, BIT, if_pos]
          exact val_intptr_undef _
      | val_intptr_long j => exact val_intptr_undef _
      | val_intptr_float f => exact val_intptr_undef _
      | val_intptr_single f => exact val_intptr_undef _
      | val_intptr_undef v => exact val_intptr_undef _
  | val_intptr_ptr_ptr b ofs =>
      cases BIND2 with
      | val_intptr_int i =>
          exact val_intptr_refl m2 (Val.add (Vptr b ofs) (Vint i))
      | val_intptr_long i => exact val_intptr_undef _
      | val_intptr_float f => exact val_intptr_undef _
      | val_intptr_single f => exact val_intptr_undef _
      | val_intptr_ptr_ptr b' ofs' => exact val_intptr_undef _
      | val_intptr_ptr_int i b' ofs' BIT TOINT => exact val_intptr_undef _
      | val_intptr_ptr_long i b' ofs' BIT TOINT => exact val_intptr_undef _
      | val_intptr_undef v => exact val_intptr_undef _
  | val_intptr_ptr_int i b ofs BIT TOINT =>
      cases BIND2 with
      | val_intptr_int j =>
          have H := offset_ptr_int_add_bind m2 b ofs i j BIT TOINT
          simpa only [Val.add, BIT, Bool.false_eq_true, if_false] using H
      | val_intptr_long j => exact val_intptr_undef _
      | val_intptr_float f => exact val_intptr_undef _
      | val_intptr_single f => exact val_intptr_undef _
      | val_intptr_ptr_ptr b' ofs' => exact val_intptr_undef _
      | val_intptr_ptr_int j b' ofs' BIT' TOINT' => exact val_intptr_undef _
      | val_intptr_ptr_long j b' ofs' BIT' TOINT' => exact val_intptr_undef _
      | val_intptr_undef v => exact val_intptr_undef _
  | val_intptr_ptr_long i b ofs BIT TOINT =>
      cases BIND2 <;> simp only [Val.add, BIT, if_pos] <;>
        exact val_intptr_undef _

@[rocq_alias sub_bind]
theorem sub_bind (m2 : mem) (v1 v2 v1' v2' : val)
    (BIND1 : val_intptr m2 v1 v1')
    (BIND2 : val_intptr m2 v2 v2') :
    val_intptr m2 (Val.sub v1 v2) (Val.sub v1' v2') := by
  cases BIND1 with
  | val_intptr_int i =>
      cases BIND2 with
      | val_intptr_int j => exact val_intptr_int (Int.sub i j)
      | val_intptr_long j => exact val_intptr_undef _
      | val_intptr_float f => exact val_intptr_undef _
      | val_intptr_single f => exact val_intptr_undef _
      | val_intptr_ptr_ptr b ofs => exact val_intptr_undef _
      | val_intptr_ptr_int j b ofs BIT TOINT => exact val_intptr_undef _
      | val_intptr_ptr_long j b ofs BIT TOINT => exact val_intptr_undef _
      | val_intptr_undef v => exact val_intptr_undef _
  | val_intptr_long i => exact val_intptr_undef _
  | val_intptr_float f => exact val_intptr_undef _
  | val_intptr_single f => exact val_intptr_undef _
  | val_intptr_undef v => exact val_intptr_undef _
  | val_intptr_ptr_ptr b ofs =>
      cases BIND2 with
      | val_intptr_int i =>
          exact val_intptr_refl m2 (Val.sub (Vptr b ofs) (Vint i))
      | val_intptr_long i => exact val_intptr_undef _
      | val_intptr_float f => exact val_intptr_undef _
      | val_intptr_single f => exact val_intptr_undef _
      | val_intptr_ptr_ptr b' ofs' => exact val_intptr_undef _
      | val_intptr_ptr_int i b' ofs' BIT TOINT => exact val_intptr_undef _
      | val_intptr_ptr_long i b' ofs' BIT TOINT => exact val_intptr_undef _
      | val_intptr_undef v => exact val_intptr_undef _
  | val_intptr_ptr_int i b ofs BIT TOINT =>
      cases BIND2 with
      | val_intptr_int j =>
          have H := offset_ptr_int_sub_bind m2 b ofs i j BIT TOINT
          simpa only [Val.sub, BIT, Bool.false_eq_true, if_false] using H
      | val_intptr_long j => exact val_intptr_undef _
      | val_intptr_float f => exact val_intptr_undef _
      | val_intptr_single f => exact val_intptr_undef _
      | val_intptr_ptr_ptr b' ofs' => exact val_intptr_undef _
      | val_intptr_ptr_int j b' ofs' BIT' TOINT' => exact val_intptr_undef _
      | val_intptr_ptr_long j b' ofs' BIT' TOINT' => exact val_intptr_undef _
      | val_intptr_undef v => exact val_intptr_undef _
  | val_intptr_ptr_long i b ofs BIT TOINT =>
      cases BIND2 <;> simp only [Val.sub, BIT, if_pos] <;>
        exact val_intptr_undef _

@[rocq_alias mul_bind]
theorem mul_bind (m2 : mem) (v1 v2 v1' v2' : val)
    (BIND1 : val_intptr m2 v1 v1')
    (BIND2 : val_intptr m2 v2 v2') :
    val_intptr m2 (Val.mul v1 v2) (Val.mul v1' v2') := by
  cases BIND1 <;> cases BIND2 <;> simp only [Val.mul]
  all_goals first | exact val_intptr_refl m2 _ | exact val_intptr_undef _

@[rocq_alias addl_bind]
theorem addl_bind (m2 : mem) (v1 v2 v1' v2' : val)
    (BIND1 : val_intptr m2 v1 v1')
    (BIND2 : val_intptr m2 v2 v2') :
    val_intptr m2 (Val.addl v1 v2) (Val.addl v1' v2') := by
  cases BIND1 with
  | val_intptr_int i => exact val_intptr_undef _
  | val_intptr_float f => exact val_intptr_undef _
  | val_intptr_single f => exact val_intptr_undef _
  | val_intptr_undef v => exact val_intptr_undef _
  | val_intptr_long i =>
      cases BIND2 with
      | val_intptr_long j => exact val_intptr_long (Int64.add i j)
      | val_intptr_ptr_ptr b ofs =>
          exact val_intptr_refl m2 (Val.addl (Vlong i) (Vptr b ofs))
      | val_intptr_ptr_int j b ofs BIT TOINT =>
          simp only [Val.addl, BIT, Bool.false_eq_true, if_false]
          exact val_intptr_undef _
      | val_intptr_ptr_long j b ofs BIT TOINT =>
          have H := offset_ptr_long_add_bind m2 b ofs j i BIT TOINT
          simpa only [Val.addl, BIT, if_pos, Int64.add_commut] using H
      | val_intptr_int j => exact val_intptr_undef _
      | val_intptr_float f => exact val_intptr_undef _
      | val_intptr_single f => exact val_intptr_undef _
      | val_intptr_undef v => exact val_intptr_undef _
  | val_intptr_ptr_ptr b ofs =>
      cases BIND2 with
      | val_intptr_long i =>
          exact val_intptr_refl m2 (Val.addl (Vptr b ofs) (Vlong i))
      | val_intptr_int i => exact val_intptr_undef _
      | val_intptr_float f => exact val_intptr_undef _
      | val_intptr_single f => exact val_intptr_undef _
      | val_intptr_ptr_ptr b' ofs' => exact val_intptr_undef _
      | val_intptr_ptr_int i b' ofs' BIT TOINT => exact val_intptr_undef _
      | val_intptr_ptr_long i b' ofs' BIT TOINT => exact val_intptr_undef _
      | val_intptr_undef v => exact val_intptr_undef _
  | val_intptr_ptr_int i b ofs BIT TOINT =>
      cases BIND2 <;>
        simp only [Val.addl, BIT, Bool.false_eq_true, if_false] <;>
        exact val_intptr_undef _
  | val_intptr_ptr_long i b ofs BIT TOINT =>
      cases BIND2 with
      | val_intptr_long j =>
          have H := offset_ptr_long_add_bind m2 b ofs i j BIT TOINT
          simpa only [Val.addl, BIT, if_pos] using H
      | val_intptr_int j => exact val_intptr_undef _
      | val_intptr_float f => exact val_intptr_undef _
      | val_intptr_single f => exact val_intptr_undef _
      | val_intptr_ptr_ptr b' ofs' => exact val_intptr_undef _
      | val_intptr_ptr_int j b' ofs' BIT' TOINT' => exact val_intptr_undef _
      | val_intptr_ptr_long j b' ofs' BIT' TOINT' => exact val_intptr_undef _
      | val_intptr_undef v => exact val_intptr_undef _

@[rocq_alias subl_bind]
theorem subl_bind (m2 : mem) (v1 v2 v1' v2' : val)
    (BIND1 : val_intptr m2 v1 v1')
    (BIND2 : val_intptr m2 v2 v2') :
    val_intptr m2 (Val.subl v1 v2) (Val.subl v1' v2') := by
  cases BIND1 with
  | val_intptr_long i =>
      cases BIND2 with
      | val_intptr_long j => exact val_intptr_long (Int64.sub i j)
      | val_intptr_int j => exact val_intptr_undef _
      | val_intptr_float f => exact val_intptr_undef _
      | val_intptr_single f => exact val_intptr_undef _
      | val_intptr_ptr_ptr b ofs => exact val_intptr_undef _
      | val_intptr_ptr_int j b ofs BIT TOINT => exact val_intptr_undef _
      | val_intptr_ptr_long j b ofs BIT TOINT => exact val_intptr_undef _
      | val_intptr_undef v => exact val_intptr_undef _
  | val_intptr_int i => exact val_intptr_undef _
  | val_intptr_float f => exact val_intptr_undef _
  | val_intptr_single f => exact val_intptr_undef _
  | val_intptr_undef v => exact val_intptr_undef _
  | val_intptr_ptr_ptr b ofs =>
      cases BIND2 with
      | val_intptr_long i =>
          exact val_intptr_refl m2 (Val.subl (Vptr b ofs) (Vlong i))
      | val_intptr_int i => exact val_intptr_undef _
      | val_intptr_float f => exact val_intptr_undef _
      | val_intptr_single f => exact val_intptr_undef _
      | val_intptr_ptr_ptr b' ofs' => exact val_intptr_undef _
      | val_intptr_ptr_int i b' ofs' BIT TOINT => exact val_intptr_undef _
      | val_intptr_ptr_long i b' ofs' BIT TOINT => exact val_intptr_undef _
      | val_intptr_undef v => exact val_intptr_undef _
  | val_intptr_ptr_int i b ofs BIT TOINT =>
      cases BIND2 <;>
        simp only [Val.subl, BIT, Bool.false_eq_true, if_false] <;>
        exact val_intptr_undef _
  | val_intptr_ptr_long i b ofs BIT TOINT =>
      cases BIND2 with
      | val_intptr_long j =>
          have H := offset_ptr_long_sub_bind m2 b ofs i j BIT TOINT
          simpa only [Val.subl, BIT, if_pos] using H
      | val_intptr_int j => exact val_intptr_undef _
      | val_intptr_float f => exact val_intptr_undef _
      | val_intptr_single f => exact val_intptr_undef _
      | val_intptr_ptr_ptr b' ofs' => exact val_intptr_undef _
      | val_intptr_ptr_int j b' ofs' BIT' TOINT' => exact val_intptr_undef _
      | val_intptr_ptr_long j b' ofs' BIT' TOINT' => exact val_intptr_undef _
      | val_intptr_undef v => exact val_intptr_undef _

@[rocq_alias mull_bind]
theorem mull_bind (m2 : mem) (v1 v2 v1' v2' : val)
    (BIND1 : val_intptr m2 v1 v1')
    (BIND2 : val_intptr m2 v2 v2') :
    val_intptr m2 (Val.mull v1 v2) (Val.mull v1' v2') := by
  cases BIND1 <;> cases BIND2 <;> simp only [Val.mull]
  all_goals first | exact val_intptr_refl m2 _ | exact val_intptr_undef _

@[rocq_alias normalize_binded]
theorem normalize_binded (m' : mem) (v v' : val) (ty : typ)
    (BIND : val_intptr m' v v') :
    val_intptr m' (Val.normalize v ty) (Val.normalize v' ty) := by
  cases BIND with
  | val_intptr_int i =>
      cases ty <;> simp only [Val.normalize]
      all_goals first | exact val_intptr_int i | exact val_intptr_undef _
  | val_intptr_long i =>
      cases ty <;> simp only [Val.normalize]
      all_goals first | exact val_intptr_long i | exact val_intptr_undef _
  | val_intptr_float f =>
      cases ty <;> simp only [Val.normalize]
      all_goals first | exact val_intptr_float f | exact val_intptr_undef _
  | val_intptr_single f =>
      cases ty <;> simp only [Val.normalize]
      all_goals first | exact val_intptr_single f | exact val_intptr_undef _
  | val_intptr_ptr_ptr b ofs =>
      exact val_intptr_refl m' (Val.normalize (Vptr b ofs) ty)
  | val_intptr_ptr_int i b ofs BIT TOINT =>
      cases ty <;>
        simp only [Val.normalize, BIT, Bool.false_eq_true, if_false]
      all_goals first
        | exact val_intptr_ptr_int i b ofs BIT TOINT
        | exact val_intptr_undef _
  | val_intptr_ptr_long i b ofs BIT TOINT =>
      cases ty <;> simp only [Val.normalize, BIT, if_pos]
      all_goals first
        | exact val_intptr_ptr_long i b ofs BIT TOINT
        | exact val_intptr_undef _
  | val_intptr_undef v' =>
      exact val_intptr_undef _

@[rocq_alias to_ptr_val_inject']
theorem to_ptr_val_inject' (f : meminj) (m1 m2 : mem)
    (mi_inj_perm : ∀ b1 b2 delta ofs k p,
      f b1 = some (b2, delta) →
      Mem.perm m1 b1 ofs k p → Mem.perm m2 b2 (ofs + delta) k p)
    (src_concrete_private : ∀ b, f b = none →
      PTree.get b m1.mem_concrete = none)
    (mappedblocks : ∀ b b' delta, Mem.valid_block m1 b →
      f b = some (b', delta) → Mem.valid_block m2 b')
    (src_concrete_public : ∀ b1 b2 addr delta,
      f b1 = some (b2, delta) →
      PTree.get b1 m1.mem_concrete = some addr →
      PTree.get b2 m2.mem_concrete = some (addr - delta))
    (representable : ∀ b b' delta ofs,
      f b = some (b', delta) →
      (Mem.perm m1 b (Ptrofs.unsigned ofs) Max Nonempty ∨
        Mem.perm m1 b (Ptrofs.unsigned ofs - 1) Max Nonempty) →
      delta ≥ 0 ∧ 0 ≤ Ptrofs.unsigned ofs + delta ∧
        Ptrofs.unsigned ofs + delta ≤ Ptrofs.max_unsigned)
    (v v' : val) (VINJ : Val.inject f v v') :
    Val.inject f (to_ptr_val m1 v) (to_ptr_val m2 v') := by
  unfold to_ptr_val
  cases SRC : Mem.to_ptr v m1 with
  | none => exact Val.val_inject_undef _
  | some source =>
      rcases Mem.to_ptr_inject' f m1 m2 mi_inj_perm
          src_concrete_private mappedblocks src_concrete_public
          representable v v' VINJ source SRC with
        ⟨target, TGT, INJECT⟩
      rw [TGT]
      simpa only [option_to_val] using INJECT

@[rocq_alias to_int_val_inject']
theorem to_int_val_inject' (f : meminj) (m1 m2 : mem)
    (src_concrete_public : ∀ b1 b2 addr delta,
      f b1 = some (b2, delta) →
      PTree.get b1 m1.mem_concrete = some addr →
      PTree.get b2 m2.mem_concrete = some (addr - delta))
    (v v' : val) (VINJ : Val.inject f v v') :
    Val.inject f (to_int_val m1 v) (to_int_val m2 v') := by
  unfold to_int_val
  cases SRC : Mem.to_int v m1 with
  | none => exact Val.val_inject_undef _
  | some source =>
      rcases Mem.to_int_inject' f m1 m2 src_concrete_public
          v v' VINJ source SRC with
        ⟨target, TGT, INJECT⟩
      rw [TGT]
      simpa only [option_to_val] using INJECT

@[rocq_alias to_ptr_val_inject]
theorem to_ptr_val_inject (f : meminj) (m m' : mem) (v v' : val)
    (MINJ : Mem.inject f m m') (VINJ : Val.inject f v v') :
    Val.inject f (to_ptr_val m v) (to_ptr_val m' v') := by
  unfold to_ptr_val
  cases SRC : Mem.to_ptr v m with
  | none => exact Val.val_inject_undef _
  | some source =>
      rcases Mem.to_ptr_inject f m m' MINJ v v' VINJ source SRC with
        ⟨target, TGT, INJECT⟩
      rw [TGT]
      simpa only [option_to_val] using INJECT

@[rocq_alias to_int_val_inject]
theorem to_int_val_inject (f : meminj) (m m' : mem) (v v' : val)
    (MINJ : Mem.inject f m m') (VINJ : Val.inject f v v') :
    Val.inject f (to_int_val m v) (to_int_val m' v') := by
  unfold to_int_val
  cases SRC : Mem.to_int v m with
  | none => exact Val.val_inject_undef _
  | some source =>
      rcases Mem.to_int_inject f m m' MINJ v v' VINJ source SRC with
        ⟨target, TGT, INJECT⟩
      rw [TGT]
      simpa only [option_to_val] using INJECT

private theorem inject_target_ne_undef (f : meminj) (v tv : val)
    (INJECT : Val.inject f v tv) (DEFINED : v ≠ Vundef) :
    tv ≠ Vundef := by
  cases INJECT <;> simp_all

@[rocq_alias psubl_join_inj]
theorem psubl_join_inj (f : meminj) (m1 m2 : mem)
    (mi_inj_perm : ∀ b1 b2 delta ofs k p,
      f b1 = some (b2, delta) →
      Mem.perm m1 b1 ofs k p → Mem.perm m2 b2 (ofs + delta) k p)
    (src_concrete_private : ∀ b, f b = none →
      PTree.get b m1.mem_concrete = none)
    (mappedblocks : ∀ b b' delta, Mem.valid_block m1 b →
      f b = some (b', delta) → Mem.valid_block m2 b')
    (src_concrete_public : ∀ b1 b2 addr delta,
      f b1 = some (b2, delta) →
      PTree.get b1 m1.mem_concrete = some addr →
      PTree.get b2 m2.mem_concrete = some (addr - delta))
    (representable : ∀ b b' delta ofs,
      f b = some (b', delta) →
      (Mem.perm m1 b (Ptrofs.unsigned ofs) Max Nonempty ∨
        Mem.perm m1 b (Ptrofs.unsigned ofs - 1) Max Nonempty) →
      delta ≥ 0 ∧ 0 ≤ Ptrofs.unsigned ofs + delta ∧
        Ptrofs.unsigned ofs + delta ≤ Ptrofs.max_unsigned)
    (v1 v1' v2 v2' v : val)
    (VINJ1 : Val.inject f v1 v1')
    (VINJ2 : Val.inject f v2 v2')
    (PSUB : psubl_join m1 v1 v2 = v) :
    ∃ v', psubl_join m2 v1' v2' = v' ∧ Val.inject f v v' := by
  let vp := Val.psubl (to_ptr_val m1 v1) (to_ptr_val m1 v2)
  let vi := Val.psubl (to_int_val m1 v1) (to_int_val m1 v2)
  let tvp := Val.psubl (to_ptr_val m2 v1') (to_ptr_val m2 v2')
  let tvi := Val.psubl (to_int_val m2 v1') (to_int_val m2 v2')
  have PTR1 := to_ptr_val_inject' f m1 m2 mi_inj_perm
    src_concrete_private mappedblocks src_concrete_public representable
    v1 v1' VINJ1
  have PTR2 := to_ptr_val_inject' f m1 m2 mi_inj_perm
    src_concrete_private mappedblocks src_concrete_public representable
    v2 v2' VINJ2
  have INT1 := to_int_val_inject' f m1 m2 src_concrete_public
    v1 v1' VINJ1
  have INT2 := to_int_val_inject' f m1 m2 src_concrete_public
    v2 v2' VINJ2
  have VPINJ : Val.inject f vp tvp := by
    exact Val.psubl_inject f _ _ _ _ PTR1 PTR2
  have VIINJ : Val.inject f vi tvi := by
    exact Val.psubl_inject f _ _ _ _ INT1 INT2
  have SOURCE_NO : vp = Vundef ∨ vi = Vundef ∨ vi = vp := by
    exact psubl_wrapper_no_angelic m1 v1 v2 vp vi rfl rfl
  have TARGET_NO : tvp = Vundef ∨ tvi = Vundef ∨ tvi = tvp := by
    exact psubl_wrapper_no_angelic m2 v1' v2' tvp tvi rfl rfl
  have TVP_INT : is_only_int tvp = true := psubl_is_only_int _ _
  have TVI_INT : is_only_int tvi = true := psubl_is_only_int _ _
  change val_join vp vi = v at PSUB
  change ∃ v', val_join tvp tvi = v' ∧ Val.inject f v v'
  by_cases VP_UNDEF : vp = Vundef
  · rw [VP_UNDEF] at PSUB
    simp only [val_join] at PSUB
    subst v
    by_cases VI_UNDEF : vi = Vundef
    · refine ⟨val_join tvp tvi, rfl, ?_⟩
      rw [VI_UNDEF]
      exact Val.val_inject_undef _
    · have TVI_DEFINED :=
        inject_target_ne_undef f vi tvi VIINJ VI_UNDEF
      have TARGET_JOIN :=
        val_join_angelic_vi tvp tvi TVI_INT TARGET_NO TVI_DEFINED
      rw [TARGET_JOIN]
      exact ⟨tvi, rfl, VIINJ⟩
  · have SOURCE_JOIN :=
      val_join_angelic_vp vp vi (psubl_is_only_int _ _) SOURCE_NO VP_UNDEF
    rw [SOURCE_JOIN] at PSUB
    subst v
    have TVP_DEFINED :=
      inject_target_ne_undef f vp tvp VPINJ VP_UNDEF
    have TARGET_JOIN :=
      val_join_angelic_vp tvp tvi TVP_INT TARGET_NO TVP_DEFINED
    rw [TARGET_JOIN]
    exact ⟨tvp, rfl, VPINJ⟩

private theorem psubl_join_inject (f : meminj) (m1 m2 : mem)
    (v1 v1' v2 v2' v : val) (MINJ : Mem.inject f m1 m2)
    (VINJ1 : Val.inject f v1 v1') (VINJ2 : Val.inject f v2 v2')
    (PSUB : psubl_join m1 v1 v2 = v) :
    ∃ v', psubl_join m2 v1' v2' = v' ∧ Val.inject f v v' := by
  let vp := Val.psubl (to_ptr_val m1 v1) (to_ptr_val m1 v2)
  let vi := Val.psubl (to_int_val m1 v1) (to_int_val m1 v2)
  let tvp := Val.psubl (to_ptr_val m2 v1') (to_ptr_val m2 v2')
  let tvi := Val.psubl (to_int_val m2 v1') (to_int_val m2 v2')
  have PTR1 := to_ptr_val_inject f m1 m2 v1 v1' MINJ VINJ1
  have PTR2 := to_ptr_val_inject f m1 m2 v2 v2' MINJ VINJ2
  have INT1 := to_int_val_inject f m1 m2 v1 v1' MINJ VINJ1
  have INT2 := to_int_val_inject f m1 m2 v2 v2' MINJ VINJ2
  have VPINJ : Val.inject f vp tvp := by
    exact Val.psubl_inject f _ _ _ _ PTR1 PTR2
  have VIINJ : Val.inject f vi tvi := by
    exact Val.psubl_inject f _ _ _ _ INT1 INT2
  have SOURCE_NO : vp = Vundef ∨ vi = Vundef ∨ vi = vp := by
    exact psubl_wrapper_no_angelic m1 v1 v2 vp vi rfl rfl
  have TARGET_NO : tvp = Vundef ∨ tvi = Vundef ∨ tvi = tvp := by
    exact psubl_wrapper_no_angelic m2 v1' v2' tvp tvi rfl rfl
  have TVP_INT : is_only_int tvp = true := psubl_is_only_int _ _
  have TVI_INT : is_only_int tvi = true := psubl_is_only_int _ _
  change val_join vp vi = v at PSUB
  change ∃ v', val_join tvp tvi = v' ∧ Val.inject f v v'
  by_cases VP_UNDEF : vp = Vundef
  · rw [VP_UNDEF] at PSUB
    simp only [val_join] at PSUB
    subst v
    by_cases VI_UNDEF : vi = Vundef
    · refine ⟨val_join tvp tvi, rfl, ?_⟩
      rw [VI_UNDEF]
      exact Val.val_inject_undef _
    · have TVI_DEFINED :=
        inject_target_ne_undef f vi tvi VIINJ VI_UNDEF
      have TARGET_JOIN :=
        val_join_angelic_vi tvp tvi TVI_INT TARGET_NO TVI_DEFINED
      rw [TARGET_JOIN]
      exact ⟨tvi, rfl, VIINJ⟩
  · have SOURCE_JOIN :=
      val_join_angelic_vp vp vi (psubl_is_only_int _ _) SOURCE_NO VP_UNDEF
    rw [SOURCE_JOIN] at PSUB
    subst v
    have TVP_DEFINED :=
      inject_target_ne_undef f vp tvp VPINJ VP_UNDEF
    have TARGET_JOIN :=
      val_join_angelic_vp tvp tvi TVP_INT TARGET_NO TVP_DEFINED
    rw [TARGET_JOIN]
    exact ⟨tvp, rfl, VPINJ⟩

private theorem psubl_join_common_undef_target (f : meminj) (m : mem)
    (v1 v2 : val) :
    ∃ v', psubl_join_common m v1 v2 = v' ∧
      Val.inject f Vundef v' := by
  exact ⟨psubl_join_common m v1 v2, rfl, Val.val_inject_undef _⟩

@[rocq_alias psubl_join_common_inj]
theorem psubl_join_common_inj (f : meminj) (m1 m2 : mem)
    (mi_inj_perm : ∀ b1 b2 delta ofs k p,
      f b1 = some (b2, delta) →
      Mem.perm m1 b1 ofs k p → Mem.perm m2 b2 (ofs + delta) k p)
    (src_concrete_private : ∀ b, f b = none →
      PTree.get b m1.mem_concrete = none)
    (mappedblocks : ∀ b b' delta, Mem.valid_block m1 b →
      f b = some (b', delta) → Mem.valid_block m2 b')
    (src_concrete_public : ∀ b1 b2 addr delta,
      f b1 = some (b2, delta) →
      PTree.get b1 m1.mem_concrete = some addr →
      PTree.get b2 m2.mem_concrete = some (addr - delta))
    (representable : ∀ b b' delta ofs,
      f b = some (b', delta) →
      (Mem.perm m1 b (Ptrofs.unsigned ofs) Max Nonempty ∨
        Mem.perm m1 b (Ptrofs.unsigned ofs - 1) Max Nonempty) →
      delta ≥ 0 ∧ 0 ≤ Ptrofs.unsigned ofs + delta ∧
        Ptrofs.unsigned ofs + delta ≤ Ptrofs.max_unsigned)
    (v1 v1' v2 v2' v : val)
    (VINJ1 : Val.inject f v1 v1') (VINJ2 : Val.inject f v2 v2')
    (PSUB : psubl_join_common m1 v1 v2 = v) :
    ∃ v', psubl_join_common m2 v1' v2' = v' ∧
      Val.inject f v v' := by
  cases VINJ1 with
  | inject_long i =>
      cases VINJ2 with
      | inject_long j =>
          simp only [psubl_join_common] at PSUB ⊢
          subst v
          exact ⟨Val.psubl (Vlong i) (Vlong j), rfl,
            Val.psubl_inject f _ _ _ _
              (Val.inject_long i) (Val.inject_long j)⟩
      | inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS =>
          obtain ⟨v', TARGET, INJECT⟩ := psubl_join_inj f m1 m2
            mi_inj_perm src_concrete_private mappedblocks
            src_concrete_public representable
            (Vlong i) (Vlong i) (Vptr b1 ofs1) (Vptr b2 ofs2) v
            (Val.inject_long i)
            (Val.inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS) PSUB
          exact ⟨v', TARGET, INJECT⟩
      | inject_int | inject_float | inject_single | val_inject_undef =>
          simp only [psubl_join_common] at PSUB
          subst v
          exact psubl_join_common_undef_target f m2 _ _
  | inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS =>
      cases VINJ2 with
      | inject_long j =>
          obtain ⟨v', TARGET, INJECT⟩ := psubl_join_inj f m1 m2
            mi_inj_perm src_concrete_private mappedblocks
            src_concrete_public representable
            (Vptr b1 ofs1) (Vptr b2 ofs2) (Vlong j) (Vlong j) v
            (Val.inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS)
            (Val.inject_long j) PSUB
          exact ⟨v', TARGET, INJECT⟩
      | inject_ptr c1 cofs1 c2 cofs2 delta2 INJ2 OFS2 =>
          simp only [psubl_join_common] at PSUB ⊢
          subst v
          exact ⟨Val.psubl (Vptr b2 ofs2) (Vptr c2 cofs2), rfl,
            Val.psubl_inject f _ _ _ _
              (Val.inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS)
              (Val.inject_ptr c1 cofs1 c2 cofs2 delta2 INJ2 OFS2)⟩
      | inject_int | inject_float | inject_single | val_inject_undef =>
          simp only [psubl_join_common] at PSUB
          subst v
          exact psubl_join_common_undef_target f m2 _ _
  | inject_int | inject_float | inject_single | val_inject_undef =>
      simp only [psubl_join_common] at PSUB
      subst v
      exact psubl_join_common_undef_target f m2 _ _

@[rocq_alias psubl_join_common_inject]
theorem psubl_join_common_inject (f : meminj) (m1 m2 : mem)
    (v1 v1' v2 v2' v : val) (MINJ : Mem.inject f m1 m2)
    (VINJ1 : Val.inject f v1 v1') (VINJ2 : Val.inject f v2 v2')
    (PSUB : psubl_join_common m1 v1 v2 = v) :
    ∃ v', psubl_join_common m2 v1' v2' = v' ∧
      Val.inject f v v' := by
  cases VINJ1 with
  | inject_long i =>
      cases VINJ2 with
      | inject_long j =>
          simp only [psubl_join_common] at PSUB ⊢
          subst v
          exact ⟨Val.psubl (Vlong i) (Vlong j), rfl,
            Val.psubl_inject f _ _ _ _
              (Val.inject_long i) (Val.inject_long j)⟩
      | inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS =>
          obtain ⟨v', TARGET, INJECT⟩ := psubl_join_inject f m1 m2
            (Vlong i) (Vlong i) (Vptr b1 ofs1) (Vptr b2 ofs2) v
            MINJ (Val.inject_long i)
            (Val.inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS) PSUB
          exact ⟨v', TARGET, INJECT⟩
      | inject_int | inject_float | inject_single | val_inject_undef =>
          simp only [psubl_join_common] at PSUB
          subst v
          exact psubl_join_common_undef_target f m2 _ _
  | inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS =>
      cases VINJ2 with
      | inject_long j =>
          obtain ⟨v', TARGET, INJECT⟩ := psubl_join_inject f m1 m2
            (Vptr b1 ofs1) (Vptr b2 ofs2) (Vlong j) (Vlong j) v
            MINJ (Val.inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS)
            (Val.inject_long j) PSUB
          exact ⟨v', TARGET, INJECT⟩
      | inject_ptr c1 cofs1 c2 cofs2 delta2 INJ2 OFS2 =>
          simp only [psubl_join_common] at PSUB ⊢
          subst v
          exact ⟨Val.psubl (Vptr b2 ofs2) (Vptr c2 cofs2), rfl,
            Val.psubl_inject f _ _ _ _
              (Val.inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS)
              (Val.inject_ptr c1 cofs1 c2 cofs2 delta2 INJ2 OFS2)⟩
      | inject_int | inject_float | inject_single | val_inject_undef =>
          simp only [psubl_join_common] at PSUB
          subst v
          exact psubl_join_common_undef_target f m2 _ _
  | inject_int | inject_float | inject_single | val_inject_undef =>
      simp only [psubl_join_common] at PSUB
      subst v
      exact psubl_join_common_undef_target f m2 _ _

@[rocq_alias cmplu_bool_inject']
theorem cmplu_bool_inject' (f : meminj) (c : comparison)
    (m1 m2 : mem) (v1 v2 v1' v2' : val) (b : Bool)
    (MINJ : Mem.inject f m1 m2) (VINJ1 : Val.inject f v1 v1')
    (VINJ2 : Val.inject f v2 v2')
    (CMP1 : Val.cmplu_bool (Mem.valid_pointer m1) c v1 v2 = some b) :
    Val.cmplu_bool (Mem.valid_pointer m2) c v1' v2' = some b := by
  apply Val.cmplu_bool_inject f (Mem.valid_pointer m1)
    (Mem.valid_pointer m2)
  · intro b1 ofs b2 delta MAP VALID
    exact Mem.valid_pointer_inject_val f m1 m2 b1 ofs b2
      (Ptrofs.add ofs (Ptrofs.repr delta)) MINJ VALID
      (Val.inject_ptr b1 ofs b2
        (Ptrofs.add ofs (Ptrofs.repr delta)) delta MAP rfl)
  · intro b1 ofs b2 delta MAP VALID
    exact Mem.weak_valid_pointer_inject_val f m1 m2 b1 ofs b2
      (Ptrofs.add ofs (Ptrofs.repr delta)) MINJ VALID
      (Val.inject_ptr b1 ofs b2
        (Ptrofs.add ofs (Ptrofs.repr delta)) delta MAP rfl)
  · intro b1 ofs b2 delta MAP VALID
    exact Mem.weak_valid_pointer_inject_no_overflow f m1 m2
      b1 ofs b2 delta MINJ VALID MAP
  · intro b1 ofs1 b2 ofs2 b1' delta1 b2' delta2
      BLOCK VALID1 VALID2 MAP1 MAP2
    exact Mem.different_pointers_inject f m1 m2 b1 ofs1 b2 ofs2 b1'
      delta1 b2' delta2 MINJ BLOCK VALID1 VALID2 MAP1 MAP2
  · exact VINJ1
  · exact VINJ2
  · exact CMP1

private theorem bool_optjoin_some_elim (op oi : Option Bool) (b : Bool)
    (JOIN : bool_optjoin op oi = some b) :
    op = some b ∨ oi = some b := by
  cases op with
  | none =>
      cases oi with
      | none => simp [bool_optjoin, opt_join] at JOIN
      | some bi =>
          right
          simpa [bool_optjoin, opt_join] using JOIN
  | some bp =>
      cases oi with
      | none =>
          left
          simpa [bool_optjoin, opt_join] using JOIN
      | some bi =>
          cases bp <;> cases bi <;> cases b <;>
            simp [bool_optjoin, opt_join, bool_join] at JOIN ⊢

private theorem bool_optjoin_some_intro (op oi : Option Bool) (b : Bool)
    (FOUND : op = some b ∨ oi = some b)
    (CONSISTENT : ∀ bp bi, op = some bp → oi = some bi → bp = bi) :
    bool_optjoin op oi = some b := by
  rcases FOUND with HP | HI
  · subst op
    apply bool_optjoin_angelic_vp
    cases oi with
    | none => exact Or.inr rfl
    | some bi =>
        left
        have EQ := CONSISTENT b bi rfl rfl
        subst bi
        rfl
  · subst oi
    apply bool_optjoin_angelic_vi
    cases op with
    | none => exact Or.inr rfl
    | some bp =>
        left
        have EQ := CONSISTENT bp b rfl rfl
        subst bp
        rfl

private theorem cmplu_bool_inj_need (f : meminj) (c : comparison)
    (m1 m2 : mem) (v1 v2 v1' v2' : val) (b : Bool)
    (valid_pointer_inj : ∀ b1 ofs b2 delta,
      f b1 = some (b2, delta) →
      Mem.valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
      Mem.valid_pointer m2 b2
        (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true)
    (weak_valid_pointer_inj : ∀ b1 ofs b2 delta,
      f b1 = some (b2, delta) →
      Mem.weak_valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
      Mem.weak_valid_pointer m2 b2
        (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true)
    (weak_valid_pointer_no_overflow : ∀ b1 ofs b2 delta,
      f b1 = some (b2, delta) →
      Mem.weak_valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
      0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ∧
        Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤
          Ptrofs.max_unsigned)
    (valid_different_pointers_inj :
      ∀ b1 ofs1 b2 ofs2 b1' delta1 b2' delta2,
      b1 ≠ b2 →
      Mem.valid_pointer m1 b1 (Ptrofs.unsigned ofs1) = true →
      Mem.valid_pointer m1 b2 (Ptrofs.unsigned ofs2) = true →
      f b1 = some (b1', delta1) → f b2 = some (b2', delta2) →
      b1' ≠ b2' ∨
        Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta1)) ≠
          Ptrofs.unsigned (Ptrofs.add ofs2 (Ptrofs.repr delta2)))
    (VINJ1 : Val.inject f v1 v1') (VINJ2 : Val.inject f v2 v2')
    (CMP : Val.cmplu_bool (Mem.valid_pointer m1) c v1 v2 = some b) :
    Val.cmplu_bool (Mem.valid_pointer m2) c v1' v2' = some b := by
  exact Val.cmplu_bool_inject f (Mem.valid_pointer m1)
    (Mem.valid_pointer m2) valid_pointer_inj weak_valid_pointer_inj
    weak_valid_pointer_no_overflow valid_different_pointers_inj
    c v1 v2 v1' v2' b VINJ1 VINJ2 CMP

@[rocq_alias cmplu_join_inj]
theorem cmplu_join_inj (f : meminj) (m1 m2 : mem)
    (mi_inj_perm : ∀ b1 b2 delta ofs k p,
      f b1 = some (b2, delta) →
      Mem.perm m1 b1 ofs k p → Mem.perm m2 b2 (ofs + delta) k p)
    (valid_pointer_inj : ∀ b1 ofs b2 delta,
      f b1 = some (b2, delta) →
      Mem.valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
      Mem.valid_pointer m2 b2
        (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true)
    (weak_valid_pointer_inj : ∀ b1 ofs b2 delta,
      f b1 = some (b2, delta) →
      Mem.weak_valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
      Mem.weak_valid_pointer m2 b2
        (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true)
    (weak_valid_pointer_no_overflow : ∀ b1 ofs b2 delta,
      f b1 = some (b2, delta) →
      Mem.weak_valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
      0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ∧
        Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤
          Ptrofs.max_unsigned)
    (valid_different_pointers_inj :
      ∀ b1 ofs1 b2 ofs2 b1' delta1 b2' delta2,
      b1 ≠ b2 →
      Mem.valid_pointer m1 b1 (Ptrofs.unsigned ofs1) = true →
      Mem.valid_pointer m1 b2 (Ptrofs.unsigned ofs2) = true →
      f b1 = some (b1', delta1) → f b2 = some (b2', delta2) →
      b1' ≠ b2' ∨
        Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta1)) ≠
          Ptrofs.unsigned (Ptrofs.add ofs2 (Ptrofs.repr delta2)))
    (src_concrete_private : ∀ b, f b = none →
      PTree.get b m1.mem_concrete = none)
    (mappedblocks : ∀ b b' delta, Mem.valid_block m1 b →
      f b = some (b', delta) → Mem.valid_block m2 b')
    (src_concrete_public : ∀ b1 b2 addr delta,
      f b1 = some (b2, delta) →
      PTree.get b1 m1.mem_concrete = some addr →
      PTree.get b2 m2.mem_concrete = some (addr - delta))
    (representable : ∀ b b' delta ofs,
      f b = some (b', delta) →
      (Mem.perm m1 b (Ptrofs.unsigned ofs) Max Nonempty ∨
        Mem.perm m1 b (Ptrofs.unsigned ofs - 1) Max Nonempty) →
      delta ≥ 0 ∧ 0 ≤ Ptrofs.unsigned ofs + delta ∧
        Ptrofs.unsigned ofs + delta ≤ Ptrofs.max_unsigned)
    (c : comparison) (v1 v2 v1' v2' : val) (b : Bool)
    (VINJ1 : Val.inject f v1 v1') (VINJ2 : Val.inject f v2 v2')
    (CMP : cmplu_join m1 c v1 v2 = some b) :
    cmplu_join m2 c v1' v2' = some b := by
  unfold cmplu_join at CMP ⊢
  have PTR1 := to_ptr_val_inject' f m1 m2 mi_inj_perm
    src_concrete_private mappedblocks src_concrete_public representable
    v1 v1' VINJ1
  have PTR2 := to_ptr_val_inject' f m1 m2 mi_inj_perm
    src_concrete_private mappedblocks src_concrete_public representable
    v2 v2' VINJ2
  have INT1 := to_int_val_inject' f m1 m2 src_concrete_public
    v1 v1' VINJ1
  have INT2 := to_int_val_inject' f m1 m2 src_concrete_public
    v2 v2' VINJ2
  have SOURCE := bool_optjoin_some_elim
    (Val.cmplu_bool (Mem.valid_pointer m1) c
      (to_ptr_val m1 v1) (to_ptr_val m1 v2))
    (Val.cmplu_bool (Mem.valid_pointer m1) c
      (to_int_val m1 v1) (to_int_val m1 v2)) b CMP
  have FOUND :
      Val.cmplu_bool (Mem.valid_pointer m2) c
          (to_ptr_val m2 v1') (to_ptr_val m2 v2') = some b ∨
        Val.cmplu_bool (Mem.valid_pointer m2) c
          (to_int_val m2 v1') (to_int_val m2 v2') = some b := by
    rcases SOURCE with PCMP | ICMP
    · exact Or.inl (cmplu_bool_inj_need f c m1 m2
        (to_ptr_val m1 v1) (to_ptr_val m1 v2)
        (to_ptr_val m2 v1') (to_ptr_val m2 v2') b
        valid_pointer_inj weak_valid_pointer_inj
        weak_valid_pointer_no_overflow valid_different_pointers_inj
        PTR1 PTR2 PCMP)
    · exact Or.inr (cmplu_bool_inj_need f c m1 m2
        (to_int_val m1 v1) (to_int_val m1 v2)
        (to_int_val m2 v1') (to_int_val m2 v2') b
        valid_pointer_inj weak_valid_pointer_inj
        weak_valid_pointer_no_overflow valid_different_pointers_inj
        INT1 INT2 ICMP)
  apply bool_optjoin_some_intro _ _ b FOUND
  intro bp bi PCMP ICMP
  exact cmplu_no_angelic m2 c v1' v2' bp bi PCMP ICMP

@[rocq_alias cmplu_join_common_inj]
theorem cmplu_join_common_inj (f : meminj) (m1 m2 : mem)
    (mi_inj_perm : ∀ b1 b2 delta ofs k p,
      f b1 = some (b2, delta) →
      Mem.perm m1 b1 ofs k p → Mem.perm m2 b2 (ofs + delta) k p)
    (valid_pointer_inj : ∀ b1 ofs b2 delta,
      f b1 = some (b2, delta) →
      Mem.valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
      Mem.valid_pointer m2 b2
        (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true)
    (weak_valid_pointer_inj : ∀ b1 ofs b2 delta,
      f b1 = some (b2, delta) →
      Mem.weak_valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
      Mem.weak_valid_pointer m2 b2
        (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true)
    (weak_valid_pointer_no_overflow : ∀ b1 ofs b2 delta,
      f b1 = some (b2, delta) →
      Mem.weak_valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
      0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ∧
        Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤
          Ptrofs.max_unsigned)
    (valid_different_pointers_inj :
      ∀ b1 ofs1 b2 ofs2 b1' delta1 b2' delta2,
      b1 ≠ b2 →
      Mem.valid_pointer m1 b1 (Ptrofs.unsigned ofs1) = true →
      Mem.valid_pointer m1 b2 (Ptrofs.unsigned ofs2) = true →
      f b1 = some (b1', delta1) → f b2 = some (b2', delta2) →
      b1' ≠ b2' ∨
        Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta1)) ≠
          Ptrofs.unsigned (Ptrofs.add ofs2 (Ptrofs.repr delta2)))
    (src_concrete_private : ∀ b, f b = none →
      PTree.get b m1.mem_concrete = none)
    (mappedblocks : ∀ b b' delta, Mem.valid_block m1 b →
      f b = some (b', delta) → Mem.valid_block m2 b')
    (src_concrete_public : ∀ b1 b2 addr delta,
      f b1 = some (b2, delta) →
      PTree.get b1 m1.mem_concrete = some addr →
      PTree.get b2 m2.mem_concrete = some (addr - delta))
    (representable : ∀ b b' delta ofs,
      f b = some (b', delta) →
      (Mem.perm m1 b (Ptrofs.unsigned ofs) Max Nonempty ∨
        Mem.perm m1 b (Ptrofs.unsigned ofs - 1) Max Nonempty) →
      delta ≥ 0 ∧ 0 ≤ Ptrofs.unsigned ofs + delta ∧
        Ptrofs.unsigned ofs + delta ≤ Ptrofs.max_unsigned)
    (c : comparison) (v1 v2 v1' v2' : val) (b : Bool)
    (VINJ1 : Val.inject f v1 v1') (VINJ2 : Val.inject f v2 v2')
    (CMP : cmplu_join_common m1 c v1 v2 = some b) :
    cmplu_join_common m2 c v1' v2' = some b := by
  cases VINJ1 with
  | inject_long i =>
      cases VINJ2 with
      | inject_long j =>
          simp only [cmplu_join_common] at CMP ⊢
          exact cmplu_bool_inj_need f c m1 m2
            (Vlong i) (Vlong j) (Vlong i) (Vlong j) b
            valid_pointer_inj weak_valid_pointer_inj
            weak_valid_pointer_no_overflow valid_different_pointers_inj
            (Val.inject_long i) (Val.inject_long j) CMP
      | inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS =>
          cases NULL : Int64.eq i Int64.zero with
          | false =>
              simp [cmplu_join_common, NULL] at CMP ⊢
              exact cmplu_join_inj f m1 m2 mi_inj_perm
                valid_pointer_inj weak_valid_pointer_inj
                weak_valid_pointer_no_overflow valid_different_pointers_inj
                src_concrete_private mappedblocks src_concrete_public
                representable c (Vlong i) (Vptr b1 ofs1)
                (Vlong i) (Vptr b2 ofs2) b (Val.inject_long i)
                (Val.inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS) CMP
          | true =>
              simp [cmplu_join_common, NULL] at CMP ⊢
              exact cmplu_bool_inj_need f c m1 m2
                (Vlong i) (Vptr b1 ofs1) (Vlong i) (Vptr b2 ofs2) b
                valid_pointer_inj weak_valid_pointer_inj
                weak_valid_pointer_no_overflow valid_different_pointers_inj
                (Val.inject_long i)
                (Val.inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS) CMP
      | inject_int | inject_float | inject_single | val_inject_undef =>
          simp [cmplu_join_common] at CMP
  | inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS =>
      cases VINJ2 with
      | inject_long j =>
          cases NULL : Int64.eq j Int64.zero with
          | false =>
              simp [cmplu_join_common, NULL] at CMP ⊢
              exact cmplu_join_inj f m1 m2 mi_inj_perm
                valid_pointer_inj weak_valid_pointer_inj
                weak_valid_pointer_no_overflow valid_different_pointers_inj
                src_concrete_private mappedblocks src_concrete_public
                representable c (Vptr b1 ofs1) (Vlong j)
                (Vptr b2 ofs2) (Vlong j) b
                (Val.inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS)
                (Val.inject_long j) CMP
          | true =>
              simp [cmplu_join_common, NULL] at CMP ⊢
              exact cmplu_bool_inj_need f c m1 m2
                (Vptr b1 ofs1) (Vlong j) (Vptr b2 ofs2) (Vlong j) b
                valid_pointer_inj weak_valid_pointer_inj
                weak_valid_pointer_no_overflow valid_different_pointers_inj
                (Val.inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS)
                (Val.inject_long j) CMP
      | inject_ptr c1 cofs1 c2 cofs2 delta2 INJ2 OFS2 =>
          simp only [cmplu_join_common] at CMP ⊢
          exact cmplu_bool_inj_need f c m1 m2
            (Vptr b1 ofs1) (Vptr c1 cofs1)
            (Vptr b2 ofs2) (Vptr c2 cofs2) b
            valid_pointer_inj weak_valid_pointer_inj
            weak_valid_pointer_no_overflow valid_different_pointers_inj
            (Val.inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS)
            (Val.inject_ptr c1 cofs1 c2 cofs2 delta2 INJ2 OFS2) CMP
      | inject_int | inject_float | inject_single | val_inject_undef =>
          simp [cmplu_join_common] at CMP
  | inject_int | inject_float | inject_single | val_inject_undef =>
      simp [cmplu_join_common] at CMP

@[rocq_alias cmplu_join_inject]
theorem cmplu_join_inject (f : meminj) (c : comparison)
    (m1 m2 : mem) (v1 v2 v1' v2' : val) (b : Bool)
    (MINJ : Mem.inject f m1 m2) (VINJ1 : Val.inject f v1 v1')
    (VINJ2 : Val.inject f v2 v2')
    (CMP : cmplu_join m1 c v1 v2 = some b) :
    cmplu_join m2 c v1' v2' = some b := by
  unfold cmplu_join at CMP ⊢
  have PTR1 := to_ptr_val_inject f m1 m2 v1 v1' MINJ VINJ1
  have PTR2 := to_ptr_val_inject f m1 m2 v2 v2' MINJ VINJ2
  have INT1 := to_int_val_inject f m1 m2 v1 v1' MINJ VINJ1
  have INT2 := to_int_val_inject f m1 m2 v2 v2' MINJ VINJ2
  have SOURCE := bool_optjoin_some_elim
    (Val.cmplu_bool (Mem.valid_pointer m1) c
      (to_ptr_val m1 v1) (to_ptr_val m1 v2))
    (Val.cmplu_bool (Mem.valid_pointer m1) c
      (to_int_val m1 v1) (to_int_val m1 v2)) b CMP
  have FOUND :
      Val.cmplu_bool (Mem.valid_pointer m2) c
          (to_ptr_val m2 v1') (to_ptr_val m2 v2') = some b ∨
        Val.cmplu_bool (Mem.valid_pointer m2) c
          (to_int_val m2 v1') (to_int_val m2 v2') = some b := by
    rcases SOURCE with PCMP | ICMP
    · exact Or.inl (cmplu_bool_inject' f c m1 m2
        (to_ptr_val m1 v1) (to_ptr_val m1 v2)
        (to_ptr_val m2 v1') (to_ptr_val m2 v2') b
        MINJ PTR1 PTR2 PCMP)
    · exact Or.inr (cmplu_bool_inject' f c m1 m2
        (to_int_val m1 v1) (to_int_val m1 v2)
        (to_int_val m2 v1') (to_int_val m2 v2') b
        MINJ INT1 INT2 ICMP)
  apply bool_optjoin_some_intro _ _ b FOUND
  intro bp bi PCMP ICMP
  exact cmplu_no_angelic m2 c v1' v2' bp bi PCMP ICMP

@[rocq_alias cmplu_join_common_inject]
theorem cmplu_join_common_inject (f : meminj) (c : comparison)
    (m1 m2 : mem) (v1 v2 v1' v2' : val) (b : Bool)
    (MINJ : Mem.inject f m1 m2) (VINJ1 : Val.inject f v1 v1')
    (VINJ2 : Val.inject f v2 v2')
    (CMP : cmplu_join_common m1 c v1 v2 = some b) :
    cmplu_join_common m2 c v1' v2' = some b := by
  cases VINJ1 with
  | inject_long i =>
      cases VINJ2 with
      | inject_long j =>
          simp only [cmplu_join_common] at CMP ⊢
          exact cmplu_bool_inject' f c m1 m2
            (Vlong i) (Vlong j) (Vlong i) (Vlong j) b MINJ
            (Val.inject_long i) (Val.inject_long j) CMP
      | inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS =>
          cases NULL : Int64.eq i Int64.zero with
          | false =>
              simp [cmplu_join_common, NULL] at CMP ⊢
              exact cmplu_join_inject f c m1 m2
                (Vlong i) (Vptr b1 ofs1) (Vlong i) (Vptr b2 ofs2) b
                MINJ (Val.inject_long i)
                (Val.inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS) CMP
          | true =>
              simp [cmplu_join_common, NULL] at CMP ⊢
              exact cmplu_bool_inject' f c m1 m2
                (Vlong i) (Vptr b1 ofs1) (Vlong i) (Vptr b2 ofs2) b
                MINJ (Val.inject_long i)
                (Val.inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS) CMP
      | inject_int | inject_float | inject_single | val_inject_undef =>
          simp [cmplu_join_common] at CMP
  | inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS =>
      cases VINJ2 with
      | inject_long j =>
          cases NULL : Int64.eq j Int64.zero with
          | false =>
              simp [cmplu_join_common, NULL] at CMP ⊢
              exact cmplu_join_inject f c m1 m2
                (Vptr b1 ofs1) (Vlong j) (Vptr b2 ofs2) (Vlong j) b
                MINJ (Val.inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS)
                (Val.inject_long j) CMP
          | true =>
              simp [cmplu_join_common, NULL] at CMP ⊢
              exact cmplu_bool_inject' f c m1 m2
                (Vptr b1 ofs1) (Vlong j) (Vptr b2 ofs2) (Vlong j) b
                MINJ (Val.inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS)
                (Val.inject_long j) CMP
      | inject_ptr c1 cofs1 c2 cofs2 delta2 INJ2 OFS2 =>
          simp only [cmplu_join_common] at CMP ⊢
          exact cmplu_bool_inject' f c m1 m2
            (Vptr b1 ofs1) (Vptr c1 cofs1)
            (Vptr b2 ofs2) (Vptr c2 cofs2) b MINJ
            (Val.inject_ptr b1 ofs1 b2 ofs2 delta INJ OFS)
            (Val.inject_ptr c1 cofs1 c2 cofs2 delta2 INJ2 OFS2) CMP
      | inject_int | inject_float | inject_single | val_inject_undef =>
          simp [cmplu_join_common] at CMP
  | inject_int | inject_float | inject_single | val_inject_undef =>
      simp [cmplu_join_common] at CMP

end ClightPlus
