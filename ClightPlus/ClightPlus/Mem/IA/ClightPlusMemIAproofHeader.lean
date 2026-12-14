/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.ClightPlusMemA
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Shared concrete-to-abstract memory proof definitions

Lean port of `mem/ClightPlusMemIAproofHeader.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Discrete Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.iris.style.nameCheck false

set_option backward.isDefEq.respectTransparency.types false
noncomputable section

section PROOFS

@[rocq_alias repeat_nth_some]
theorem repeat_nth_some {X : Type _} (x : X) (n ofs : Nat)
    (IN : ofs < n) :
    (List.replicate n x)[ofs]? = some x := by
  simp [List.getElem?_replicate, IN]

@[rocq_alias repeat_nth_none]
theorem repeat_nth_none {X : Type _} (x : X) (sz ofs : Nat)
    (IN : ¬ofs < sz) :
    (List.replicate sz x)[ofs]? = none := by
  simp [List.getElem?_replicate, IN]

@[rocq_alias repeat_nth]
theorem repeat_nth {X : Type _} (x : X) (sz ofs : Nat) :
    (List.replicate sz x)[ofs]? = if ofs < sz then some x else none :=
  List.getElem?_replicate

@[rocq_alias nth_error_ext]
theorem nth_error_ext {A : Type _} (l0 l1 : List A)
    (H : ∀ i : Nat, l0[i]? = l1[i]?) : l0 = l1 :=
  List.ext_getElem? H

@[rocq_alias nth_error_getN]
theorem nth_error_getN (n : Nat) (i : _root_.Int) (m : ZMap.t memval)
    (idx : Nat) (H : idx < n) :
    (Mem.getN n i m)[idx]? =
      some (ZMap.get (i + _root_.Int.ofNat idx) m) := by
  induction n generalizing i idx with
  | zero => omega
  | succ n ih =>
      cases idx with
      | zero => simp [Mem.getN]
      | succ idx =>
          simp only [Mem.getN, List.getElem?_cons_succ]
          rw [ih]
          · congr 2
            simp only [Int.ofNat_eq_natCast, Nat.cast_succ]
            omega
          · omega

@[rocq_alias setN_inside]
theorem setN_inside (x : _root_.Int) (l : List memval) (i : _root_.Int)
    (c : ZMap.t memval) (entry : memval)
    (IN_RANGE : i ≤ x ∧ x < i + _root_.Int.ofNat l.length)
    (ENTRY : l[_root_.Int.toNat (x - i)]? = some entry) :
    ZMap.get x (Mem.setN l i c) = entry := by
  induction l generalizing i c with
  | nil =>
      simp at IN_RANGE
      omega
  | cons a l ih =>
      simp only [Mem.setN]
      by_cases hxi : x = i
      · subst x
        have ha : a = entry := by
          simpa using ENTRY
        rw [Mem.setN_outside]
        · rw [ZMap.gss, ha]
        · left
          omega
      · apply ih
        · simp only [List.length_cons, Int.ofNat_eq_natCast, Nat.cast_succ]
            at IN_RANGE ⊢
          omega
        · have hidx : _root_.Int.toNat (x - i) =
              Nat.succ (_root_.Int.toNat (x - (i + 1))) := by
            apply Int.ofNat_inj.mp
            rw [Int.toNat_of_nonneg (by omega)]
            simp only [Nat.cast_succ]
            rw [Int.toNat_of_nonneg (by omega)]
            omega
          rw [hidx] at ENTRY
          exact ENTRY

private theorem store_zero_contents (m m' : mem) (b : block)
    (p : _root_.Int)
    (H : Mem.store Mint8unsigned m b p Vzero = some m') :
    PMap.get b m'.mem_contents =
      Mem.setN [memval.Byte Byte.zero] p (PMap.get b m.mem_contents) := by
  unfold Mem.store at H
  split at H
  · simp only [Option.some.injEq] at H
    subst m'
    change PMap.get b
      (PMap.set b (Mem.setN (encode_val Mint8unsigned Vzero) p
        (PMap.get b m.mem_contents)) m.mem_contents) = _
    rw [PMap.gss]
    congr 1
    simp [encode_val, Vzero, inj_bytes, encode_int, bytes_of_int, rev_if_be,
      Archi.big_endian, Byte.zero, Int.zero, Int.unsigned_repr_eq,
      Int.modulus, wordModulus]
  · contradiction

private theorem store_zeros_nat_contents (m m' : mem) (b : block)
    (p : _root_.Int) (n : Nat)
    (H : store_zeros_nat m b p n = some m') :
    PMap.get b m'.mem_contents =
      Mem.setN (List.replicate n (memval.Byte Byte.zero)) p
        (PMap.get b m.mem_contents) := by
  induction n generalizing m m' p with
  | zero =>
      simp [store_zeros_nat] at H
      subst m'
      rfl
  | succ n ih =>
      simp only [store_zeros_nat] at H
      cases hs : Mem.store Mint8unsigned m b p Vzero with
      | none => simp [hs] at H
      | some mnext =>
          simp only [hs, Option.bind_some] at H
          rw [ih mnext m' (p + 1) H, store_zero_contents m mnext b p hs]
          rfl

@[rocq_alias alloc_store_zero_condition]
theorem alloc_store_zero_condition (m m0 m1 : mem)
    (start len : _root_.Int) (b : block)
    (ALLOC : Mem.alloc m start (start + len) = (m0, b))
    (STORE_ZEROS : store_zeros m0 b start len = some m1) :
    ∀ ofs, start ≤ ofs ∧ ofs < start + len →
      ZMap.get ofs (PMap.get b m1.mem_contents) = memval.Byte Byte.zero := by
  intro ofs RANGE
  clear ALLOC m
  unfold store_zeros at STORE_ZEROS
  rw [store_zeros_nat_contents m0 m1 b start len.toNat STORE_ZEROS]
  have hlen : _root_.Int.ofNat len.toNat = len := by
    simpa only [Int.ofNat_eq_natCast] using
      (Int.toNat_of_nonneg (show 0 ≤ len by omega))
  apply setN_inside
  · rw [List.length_replicate, hlen]
    exact RANGE
  · have hidx : _root_.Int.toNat (ofs - start) < len.toNat := by
      apply Int.ofNat_lt.mp
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      omega
    simp [List.getElem?_replicate, hidx]

@[rocq_alias match_mem_getN]
theorem match_mem_getN (f : memval → memval) (c d : ZMap.t memval)
    (n : Nat) (p : _root_.Int)
    (MM : ∀ i mv, ZMap.get i c = mv → ZMap.get i d = f mv) :
    Mem.getN n p d = List.map f (Mem.getN n p c) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      simp only [Mem.getN, List.map_cons, List.cons.injEq]
      exact ⟨MM p (ZMap.get p c) rfl, ih (p + 1)⟩

private theorem check_value_true_proj_fragment
    (n : Nat) (v : val) (q : quantity) (l : List memval)
    (H : check_value n v q l = true) :
    ∃ fl, proj_fragment l = some fl := by
  induction n generalizing l with
  | zero =>
      cases l with
      | nil => exact ⟨[], rfl⟩
      | cons mv l => cases mv <;> simp [check_value] at H
  | succ n ih =>
      cases l with
      | nil => simp [check_value] at H
      | cons mv l =>
          cases mv with
          | Undef => simp [check_value] at H
          | Byte b => simp [check_value] at H
          | Fragment v' q' k =>
              simp only [check_value, Bool.and_eq_true] at H
              rcases H with ⟨⟨⟨_, _⟩, _⟩, Htail⟩
              rcases ih l Htail with ⟨fl, hfl⟩
              exact ⟨memval.Fragment v' q' k :: fl, by
                simp [proj_fragment, hfl]⟩

@[rocq_alias proj_determines_decode_val]
theorem proj_determines_decode_val (l : List memval)
    (Hbytes : proj_bytes l = none) (Hfrag : proj_fragment l = none) :
    decode_val Mptr l = Vundef := by
  simp only [Mptr, Archi.ptr64, if_true, decode_val, Hbytes]
  cases l with
  | nil => rfl
  | cons mv l =>
      cases mv with
      | Undef => rfl
      | Byte b => rfl
      | Fragment v q n =>
          simp only [proj_value]
          split
          · rename_i Hcheck
            rcases check_value_true_proj_fragment 8 v Q64
              (memval.Fragment v q n :: l) Hcheck with ⟨fl, hfl⟩
            rw [Hfrag] at hfl
            contradiction
          · rfl

@[rocq_alias decode_val_undef]
theorem decode_val_undef (mvl : List memval) (chunk : memory_chunk)
    (H : memval.Undef ∈ mvl) :
    decode_val chunk mvl = Vundef := by
  unfold decode_val
  rw [Mem.proj_bytes_undef mvl H]
  cases chunk <;>
    simp [Archi.ptr64, proj_value_undef _ _ H, Val.load_result]

private theorem check_value_true_eq_inj_value_rec
    (n : Nat) (v : val) (q : quantity) (l : List memval)
    (H : check_value n v q l = true) :
    l = inj_value_rec n v q := by
  induction n generalizing l with
  | zero =>
      cases l with
      | nil => rfl
      | cons mv l => cases mv <;> simp [check_value] at H
  | succ n ih =>
      cases l with
      | nil => simp [check_value] at H
      | cons mv l =>
          cases mv with
          | Undef => simp [check_value] at H
          | Byte b => simp [check_value] at H
          | Fragment v' q' k =>
              simp only [check_value, Bool.and_eq_true, decide_eq_true_eq] at H
              rcases H with ⟨⟨⟨hv, hq⟩, hk⟩, Htail⟩
              subst v'
              subst q'
              subst k
              simp only [inj_value_rec, List.cons.injEq, true_and]
              exact ih l Htail

private theorem proj_value_eq_inj_value_of_ne_undef
    (q : quantity) (l : List memval) (v : val)
    (H : proj_value q l = v) (Hne : v ≠ Vundef) :
    l = inj_value q v := by
  unfold proj_value at H
  cases l with
  | nil => exact (Hne H.symm).elim
  | cons mv l =>
      cases mv with
      | Undef => exact (Hne H.symm).elim
      | Byte b => exact (Hne H.symm).elim
      | Fragment v' q' n =>
          by_cases hc :
              check_value (size_quantity_nat q) v' q
                (memval.Fragment v' q' n :: l) = true
          · simp only [hc, if_true] at H
            subst v'
            unfold inj_value
            exact check_value_true_eq_inj_value_rec _ _ _ _ hc
          · simp only [hc] at H
            exact (Hne H.symm).elim

private theorem map_decodeNormalizeMv_eq_self_of_all_bytes
    (mem : mem) (l : List memval) (H : l.all is_byte_mv = true) :
    l.map (Mem.decodeNormalizeMv mem) = l := by
  induction l with
  | nil => rfl
  | cons mv l ih =>
      simp only [List.all_cons, Bool.and_eq_true] at H
      rcases H with ⟨Hmv, Hl⟩
      cases mv with
      | Undef => contradiction
      | Byte b =>
          simp only [List.map_cons, Mem.decodeNormalizeMv, List.cons.injEq,
            true_and]
          exact ih Hl
      | Fragment v q n => contradiction

private theorem undef_mem_of_undef_in_bytes (l : List memval)
    (H : undef_in_bytes l = true) : memval.Undef ∈ l := by
  unfold undef_in_bytes at H
  rw [List.any_eq_true] at H
  rcases H with ⟨x, hx, hp⟩
  cases x with
  | Undef => exact hx
  | Byte b => simp at hp
  | Fragment v q n => simp at hp

private theorem map_decodeNormalizeMv_vlong (mem : mem) (i : int64) :
    List.map (Mem.decodeNormalizeMv mem) (inj_value Q64 (Vlong i)) =
      encode_val Mint64 (Vlong i) := by
  simp [inj_value, size_quantity_nat, inj_value_rec, Mem.decodeNormalizeMv,
    Mem.to_int, Mem.val2chunk, encode_val, rev_if_be_mv, Archi.big_endian,
    encode_int, rev_if_be, bytes_of_int, inj_bytes]

@[rocq_alias pure_memval_good_decode]
theorem pure_memval_good_decode (l : List memval) (chunk : memory_chunk)
    (mem : mem) (H : Mem.change_check chunk l = false)
    (Hchunk : chunk ≠ Many64) :
    decode_val chunk (Mem.normalize_mvs chunk mem l) = decode_val chunk l := by
  cases chunk <;>
    simp [Mem.normalize_mvs, Mem.normalize_check, Archi.ptr64] at Hchunk ⊢
  by_cases hmixed : Mem.is_mixed_mvs l = true
  · simp only [hmixed, if_true]
    by_cases hbytes : l.all is_byte_mv = true
    · rw [map_decodeNormalizeMv_eq_self_of_all_bytes mem l hbytes]
    · have hc :
          (match proj_value Mem.qarchi l with
            | Vundef => !undef_in_bytes l
            | _ => false) = false := by
          simpa [Mem.change_check, Mem.normalize_check, Archi.ptr64,
            hmixed, hbytes] using! H
      cases hp : proj_value Mem.qarchi l with
      | Vundef =>
          have hu : undef_in_bytes l = true := by
            simp [hp] at hc
            cases hu0 : undef_in_bytes l with
            | false => simp [hu0] at hc
            | true => rfl
          have hu_mem : memval.Undef ∈ l :=
            undef_mem_of_undef_in_bytes l hu
          have hu_map : memval.Undef ∈ l.map (Mem.decodeNormalizeMv mem) :=
            List.mem_map.mpr ⟨memval.Undef, hu_mem, rfl⟩
          rw [decode_val_undef _ _ hu_map, decode_val_undef _ _ hu_mem]
      | Vint i =>
          have hl := proj_value_eq_inj_value_of_ne_undef Q64 l (Vint i)
            (by simpa [Mem.qarchi, Archi.ptr64] using hp) (by simp)
          rw [hl] at hmixed
          simp [Mem.is_mixed_mvs, inj_value, size_quantity_nat,
            inj_value_rec, Mem.is_ptrlike_mv, Mem.is_intptr_mv,
            is_ptr_mv, is_byte_mv] at hmixed
      | Vptr b ofs =>
          have hl := proj_value_eq_inj_value_of_ne_undef Q64 l (Vptr b ofs)
            (by simpa [Mem.qarchi, Archi.ptr64] using hp) (by simp)
          rw [hl] at hmixed
          simp [Mem.is_mixed_mvs, inj_value, size_quantity_nat,
            inj_value_rec, Mem.is_ptrlike_mv, Mem.is_intptr_mv,
            is_ptr_mv, is_byte_mv] at hmixed
      | Vlong i =>
          have hl := proj_value_eq_inj_value_of_ne_undef Q64 l (Vlong i)
            (by simpa [Mem.qarchi, Archi.ptr64] using hp) (by simp)
          rw [hl, map_decodeNormalizeMv_vlong]
          have hdecode := decode_encode_val_general (Vlong i) Mint64 Mint64
          simpa [decode_encode_val, decode_val, proj_bytes_inj_value,
            proj_inj_value, Archi.ptr64, Val.load_result] using hdecode
      | Vfloat f =>
          have hl := proj_value_eq_inj_value_of_ne_undef Q64 l (Vfloat f)
            (by simpa [Mem.qarchi, Archi.ptr64] using hp) (by simp)
          rw [hl] at hmixed
          simp [Mem.is_mixed_mvs, inj_value, size_quantity_nat,
            inj_value_rec, Mem.is_ptrlike_mv, Mem.is_intptr_mv,
            is_ptr_mv, is_byte_mv] at hmixed
      | Vsingle f =>
          have hl := proj_value_eq_inj_value_of_ne_undef Q64 l (Vsingle f)
            (by simpa [Mem.qarchi, Archi.ptr64] using hp) (by simp)
          rw [hl] at hmixed
          simp [Mem.is_mixed_mvs, inj_value, size_quantity_nat,
            inj_value_rec, Mem.is_ptrlike_mv, Mem.is_intptr_mv,
            is_ptr_mv, is_byte_mv] at hmixed
  · simp [hmixed]

private theorem store_zeros_nat_concrete (m m' : mem) (b : block)
    (p : _root_.Int) (n : Nat)
    (H : store_zeros_nat m b p n = some m') :
    m.mem_concrete = m'.mem_concrete := by
  induction n generalizing m m' p with
  | zero =>
      simp [store_zeros_nat] at H
      subst m'
      rfl
  | succ n ih =>
      simp only [store_zeros_nat] at H
      cases hs : Mem.store Mint8unsigned m b p Vzero with
      | none => simp [hs] at H
      | some mnext =>
          simp only [hs, Option.bind_some] at H
          exact (Mem.concrete_store _ _ _ _ _ _ hs).trans
            (ih mnext m' (p + 1) H)

@[rocq_alias concrete_store_zeros]
theorem concrete_store_zeros (m1 : mem) (b : block) (p n : _root_.Int)
    (m2 : mem) (STORE : store_zeros m1 b p n = some m2) :
    m1.mem_concrete = m2.mem_concrete := by
  unfold store_zeros at STORE
  exact store_zeros_nat_concrete m1 m2 b p n.toNat STORE

end PROOFS

section AUX

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

@[rocq_alias points_to_outbound]
theorem points_to_outbound (blk : block) (z : _root_.Int)
    (mvl : List memval) (q : Iris.Std.Qp) (ofs : _root_.Int)
    (RANGE : ¬(z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl.length)) :
    __points_to blk z mvl q blk ofs = Iris.Discrete.CMRA.unit := by
  unfold __points_to
  rw [if_neg]
  · rfl
  · intro H
    exact RANGE H.2

@[rocq_alias points_to_diff_blk]
theorem points_to_diff_blk (blk blk' : block) (z : _root_.Int)
    (mvl : List memval) (q : Iris.Std.Qp) (ofs : _root_.Int)
    (NEQ : blk ≠ blk') :
    __points_to blk z mvl q blk' ofs = Iris.Discrete.CMRA.unit := by
  unfold __points_to
  rw [if_neg]
  · rfl
  · intro H
    exact NEQ H.1.symm

@[rocq_alias points_to_wf]
theorem points_to_wf (p : __pointstoRA) (blk : block) (z : _root_.Int)
    (mvl : List memval) (q : Iris.Std.Qp)
    (WF : ✓ p) (Qrange : q ≤ 1)
    (UP : ∀ ofs : _root_.Int,
      z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl.length →
        p blk ofs = Iris.Discrete.CMRA.unit) :
    ✓ (p • __points_to blk z mvl q) := by
  intro b ofs
  change ✓ (p b ofs • __points_to blk z mvl q b ofs)
  by_cases hb : b = blk
  · subst b
    by_cases hr : z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl.length
    · rw [UP ofs hr, Iris.Discrete.CMRA.unit_left_id]
      unfold __points_to
      rw [if_pos ⟨rfl, hr⟩]
      cases mvl[_root_.Int.toNat (ofs - z)]? with
      | none => exact Iris.Discrete.CMRA.unit_valid
      | some mv =>
          simp only
          change (✓ Iris.Discrete.DFrac.own q ∧ ✓ Agree.toAgree mv)
          exact ⟨Qrange, Iris.Agree.toAgree_valid⟩
    · rw [points_to_outbound blk z mvl q ofs hr, Iris.Discrete.CMRA.unit_right_id]
      exact WF blk ofs
  · rw [points_to_diff_blk blk b z mvl q ofs (Ne.symm hb),
      Iris.Discrete.CMRA.unit_right_id]
    exact WF b ofs

@[rocq_alias allocated_with_diff_blk]
theorem allocated_with_diff_blk (blk blk' : block) (tg : tag) (q : Iris.Std.Qp)
    (NEQ : blk ≠ blk') :
    __allocated_with blk tg q blk' = Iris.Discrete.CMRA.unit := by
  unfold __allocated_with
  rw [if_neg]
  · rfl
  · exact Ne.symm NEQ

@[rocq_alias allocated_with_wf]
theorem allocated_with_wf (a : __allocatedRA) (blk : block) (tg : tag)
    (q : Iris.Std.Qp) (WF : ✓ a) (Qrange : q ≤ 1)
    (UA : a blk = Iris.Discrete.CMRA.unit) :
    ✓ (a • __allocated_with blk tg q) := by
  intro b
  change ✓ (a b • __allocated_with blk tg q b)
  by_cases hb : b = blk
  · subst b
    rw [UA, Iris.Discrete.CMRA.unit_left_id]
    unfold __allocated_with
    rw [if_pos rfl]
    simp only
    change (✓ Iris.Discrete.DFrac.own q ∧ ✓ Agree.toAgree tg)
    exact ⟨Qrange, Iris.Agree.toAgree_valid⟩
  · rw [allocated_with_diff_blk blk b tg q (Ne.symm hb),
      Iris.Discrete.CMRA.unit_right_id]
    exact WF b

@[rocq_alias memUR_rewrite_equiv]
theorem memUR_rewrite_equiv (r1 r2 : memUR) (H : r1 = r2) :
    own («Σ» := «Σ») (clightmemGS.clightmem_name «Σ»)
        (ULift.up r1 : ClightMemRA) ⊢
      own (clightmemGS.clightmem_name «Σ»)
        (ULift.up r2 : ClightMemRA) := by
  subst r2
  exact BIBase.Entails.rfl

@[rocq_alias one_frac_agree]
theorem one_frac_agree {A : Type _} (x : A)
    (r : Option (DFracAgree.DFracAgreeR Iris.Std.Qp A))
    (VALID : ✓ r)
    (INC : some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) x) ≼ r) :
    r = some (DFracAgree.Frac.mk (1 : Iris.Std.Qp) x) := by
  letI : Iris.Discrete.CMRA.Exclusive (DFracAgree.Frac.mk (1 : Iris.Std.Qp) x) :=
    DFracAgree.mk_exclusive x
  cases r with
  | none =>
      rcases INC with ⟨z, H⟩
      cases z <;> cases H
  | some y =>
      have Vy : ✓ y := VALID
      rcases Iris.Discrete.GMap.Some_included.mp INC with Heq | Hinc
      · rw [Heq]
      · exact (Iris.Discrete.CMRA.exclusive_included Hinc Vy).elim

@[rocq_alias oneshot_valid_eq]
theorem oneshot_valid_eq {A : Type _} (r : Option (oneshotR A)) (v : A)
    (VLD : ✓ (r • some (Shot v))) :
    r = some (Shot v) ∨ r = (Iris.Discrete.CMRA.unit : Option (oneshotR A)) := by
  cases r with
  | none => exact Or.inr rfl
  | some c =>
      left
      cases c with
      | inl e =>
          cases e <;> exact VLD.elim
      | invalid => exact VLD.elim
      | inr ag =>
          have h : ag = Agree.toAgree v := Iris.Agree.op_inv VLD
          rw [h]
          rfl

private theorem dfrac_own_included_le {q1 q2 : Iris.Std.Qp}
    (INC : Iris.Discrete.DFrac.own q1 ≼ Iris.Discrete.DFrac.own q2) : q1 ≤ q2 := by
  rcases INC with ⟨d, Hd⟩
  cases d with
  | own q =>
      change Iris.Discrete.DFrac.own q2 = Iris.Discrete.DFrac.own (q1 + q) at Hd
      have Hq : q2 = q1 + q := by injection Hd
      rw [Iris.Std.Qp.le_lteq]
      exact Or.inl ((Iris.Std.Qp.lt_sum q1 q2).mpr ⟨q, Hq⟩)
  | discard => cases Hd
  | ownDiscard q => cases Hd

@[rocq_alias some_to_frac_inc]
theorem some_to_frac_inc {A : Type _} (q1 q2 : Iris.Std.Qp) (x1 x2 : A)
    (INC : some (DFracAgree.Frac.mk q1 x1) ≼
      some (DFracAgree.Frac.mk q2 x2)) :
    q1 ≤ q2 ∧ x1 = x2 := by
  rcases Iris.Discrete.GMap.Some_included.mp INC with Heq | Hinc
  · have Hq : q1 = q2 := by
      have := congrArg (fun r => r.1) Heq
      injection this
    have Hx : x1 = x2 := by
      have := congrArg (fun r => r.2) Heq
      exact Iris.Discrete.Agree.toAgree_inj this
    exact ⟨(Iris.Std.Qp.le_lteq q1 q2).mpr (Or.inr Hq), Hx⟩
  · rcases DFracAgree.Frac.included.mp Hinc with ⟨Hq, Hx⟩
    exact ⟨dfrac_own_included_le Hq, Hx⟩

@[rocq_alias ptrofs_sub_sub_sub]
theorem ptrofs_sub_sub_sub (i : int64) (o : ptrofs) :
    Ptrofs.zero =
      Ptrofs.sub
        (Ptrofs.of_int64
          (Int64.sub i
            (Ptrofs.to_int64 (Ptrofs.sub (Ptrofs.of_int64 i) o))))
        o := by
  have Hptr64 : Archi.ptr64 = true := by simp [Archi.ptr64]
  rw [Ptrofs.sub_add_opp, Ptrofs.sub_add_opp]
  rw [ptrofs_int64_add _ _ Hptr64]
  rw [ptrofs_int64_add _ _ Hptr64]
  rw [Ptrofs.to_int64_of_int64 _ Hptr64]
  rw [Int64.sub_add_r, Int64.sub_add_opp, Int64.add_commut i]
  rw [Int64.add_assoc
      (Int64.neg (Ptrofs.to_int64 (Ptrofs.neg o))) i (Int64.neg i)]
  rw [← Int64.sub_add_opp, Int64.sub_idem, Int64.add_zero,
    Int64.add_commut]
  rw [← Int64.sub_add_opp, Int64.sub_idem]
  apply word_ext
  simp [Ptrofs.zero, Ptrofs.of_int64, Int64.zero, Ptrofs.repr,
    Int64.repr, wordRepr, Ptrofs.wordsize, Archi.ptr64,
    Int64.unsigned, Int64.intval, wordModulus]

end AUX

section STATE_INTERP

@[rocq_alias Q1]
def Q1 : Iris.Std.Qp := 1

/-- Permission simulation for points-to resources. -/
@[rocq_alias sim_cnt]
inductive sim_cnt :
    Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO) →
      (perm_kind → Option permission) → memval → Prop where
  | sim_cnt_readable
      (res : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO))
      (q : Iris.Std.Qp) (mv : memval) (perm : perm_kind → Option permission)
      (p : permission)
      (RES : res = some (DFracAgree.Frac.mk q mv))
      (Qwf : q ≤ Q1)
      (PERM : perm Cur = some p)
      (Qread : perm_order p Readable)
      (Qwrite : q = Q1 → perm_order p Writable) :
      sim_cnt res perm mv
  | sim_empty
      (res : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO))
      (perm : perm_kind → Option permission) (mv : memval)
      (RES : res = Iris.Discrete.CMRA.unit) :
      sim_cnt res perm mv

/-- Permission and block-size simulation for allocation resources. -/
@[rocq_alias sim_allocated]
inductive sim_allocated :
    Option (DFracAgree.DFracAgreeR Iris.Std.Qp tagO) →
      Option (oneshotR _root_.Int) →
      (_root_.Int → perm_kind → Option permission) →
      ZMap.t memval → Prop where
  | sim_allocated_nonempty
      (res : Option (DFracAgree.DFracAgreeR Iris.Std.Qp tagO))
      (sres : Option (oneshotR _root_.Int))
      (perm : _root_.Int → perm_kind → Option permission)
      (cnt : ZMap.t memval) (q : Iris.Std.Qp) (tag : tag)
      (sz init : _root_.Int) (minp : permission)
      (RES : res = some (DFracAgree.Frac.mk q tag))
      (SRES : sres = some (Shot sz))
      (DYNAMIC : tag = Dynamic →
        Mem.getN (size_chunk_nat Mptr) (-size_chunk Mptr) cnt =
            inj_bytes (encode_int (size_chunk_nat Mptr) sz) ∧
          init = -size_chunk Mptr)
      (COMMON : tag ≠ Dynamic → init = 0)
      (Qwf : q ≤ Q1)
      (Qnonempty : q < Q1 → minp = Nonempty)
      (Qfree : q = Q1 → minp = Freeable)
      (PERMinrange : ∀ ofs, init ≤ ofs ∧ ofs < sz →
        ∃ p, perm ofs Cur = some p ∧ perm_order p minp)
      (PERMoutrange : ∀ ofs, ¬(init ≤ ofs ∧ ofs < sz) →
        perm ofs Cur = none) :
      sim_allocated res sres perm cnt
  | sim_allocated_empty
      (res : Option (DFracAgree.DFracAgreeR Iris.Std.Qp tagO))
      (sres : Option (oneshotR _root_.Int))
      (perm : _root_.Int → perm_kind → Option permission)
      (cnt : ZMap.t memval)
      (RES : res = Iris.Discrete.CMRA.unit) :
      sim_allocated res sres perm cnt

/-- Concrete-address simulation for captured and logical blocks. -/
@[rocq_alias sim_concrete]
inductive sim_concrete :
    Option (oneshotR ptrofsO) → Option _root_.Int → Prop where
  | sim_captured (cres : Option (oneshotR ptrofsO)) (base : ptrofs)
      (RES : cres = some (Shot base)) :
      sim_concrete cres (some (Ptrofs.unsigned base))
  | sim_logical (cres : Option (oneshotR ptrofsO))
      (RES : cres = some Pending) :
      sim_concrete cres none

@[rocq_alias sim_mem]
inductive sim_mem : memUR → mem → Prop where
  | sim_mem_intro
      (mem_tgt : mem)
      (memcnt_src : __pointstoRA)
      (memalloc_src : __allocatedRA)
      (memsz_src : _blocksizeRA)
      (memconc_src : _blockaddressRA)
      (SIM_CNT : ∀ b ofs, 0 ≤ ofs →
        sim_cnt (memcnt_src b ofs)
          (PMap.get b mem_tgt.mem_access ofs)
          (ZMap.get ofs (PMap.get b mem_tgt.mem_contents)))
      (SIM_CONC : ∀ ob,
        match ob with
        | some b =>
            sim_concrete (memconc_src (some b))
              (PTree.get b mem_tgt.mem_concrete)
        | none => memconc_src none = some (Shot Ptrofs.zero))
      (SIM_ALLOC : ∀ ob,
        match ob with
        | some b =>
            sim_allocated (memalloc_src b) (memsz_src (some b))
                (PMap.get b mem_tgt.mem_access)
                (PMap.get b mem_tgt.mem_contents) ∧
              (Ple mem_tgt.nextblock b →
                memsz_src (some b) = some Pending) ∧
              memsz_src (some b) ≠ Iris.Discrete.CMRA.unit
        | none => memsz_src none = some (Shot 0))
      (SIM_CA : ∀ b ofs q mv sz,
        0 ≤ ofs ∧ ofs < sz →
        memcnt_src b ofs = some (q, mv) →
        memsz_src (some b) = some (Shot sz) →
        ∃ q2 tg,
          memalloc_src b = some (q2, tg)) :
      sim_mem
        (((Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat)) memcnt_src,
            Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat)) memalloc_src),
          memsz_src),
        memconc_src)
        mem_tgt

end STATE_INTERP

end

end ClightPlus
