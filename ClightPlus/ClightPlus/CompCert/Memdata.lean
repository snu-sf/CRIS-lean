/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Values
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # CompCert memory values

Dependency slice of `CompCert-intptr/common/Memdata.v` needed by the ClightPlus
memory signature header.
-/

namespace ClightPlus

@[rocq_alias size_chunk]
def size_chunk : memory_chunk → _root_.Int
  | Mint8signed | Mint8unsigned => 1
  | Mint16signed | Mint16unsigned => 2
  | Mint32 | Mfloat32 | Many32 => 4
  | Mint64 | Mfloat64 | Many64 => 8

@[rocq_alias size_chunk_pos]
theorem size_chunk_pos (chunk : memory_chunk) : size_chunk chunk > 0 := by
  cases chunk <;> decide

@[rocq_alias size_chunk_nat]
def size_chunk_nat (chunk : memory_chunk) : Nat := (size_chunk chunk).toNat

@[rocq_alias size_chunk_conv]
theorem size_chunk_conv (chunk : memory_chunk) :
    size_chunk chunk = Int.ofNat (size_chunk_nat chunk) := by
  cases chunk <;> rfl

@[rocq_alias size_chunk_nat_pos]
theorem size_chunk_nat_pos (chunk : memory_chunk) :
    ∃ n, size_chunk_nat chunk = n + 1 := by
  cases chunk
  all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨7, rfl⟩

@[rocq_alias size_chunk_Mptr]
theorem size_chunk_Mptr : size_chunk Mptr = if Archi.ptr64 then 8 else 4 := by
  simp [Mptr, Archi.ptr64, size_chunk]

@[rocq_alias align_chunk]
def align_chunk : memory_chunk → _root_.Int
  | Mint8signed | Mint8unsigned => 1
  | Mint16signed | Mint16unsigned => 2
  | Mint32 | Mfloat32 | Mfloat64 | Many32 | Many64 => 4
  | Mint64 => 8

@[rocq_alias align_chunk_pos]
theorem align_chunk_pos (chunk : memory_chunk) : align_chunk chunk > 0 := by
  cases chunk <;> decide

@[rocq_alias align_chunk_Mptr]
theorem align_chunk_Mptr : align_chunk Mptr = if Archi.ptr64 then 8 else 4 := by
  simp [Mptr, Archi.ptr64, align_chunk]

@[rocq_alias align_size_chunk_divides]
theorem align_size_chunk_divides (chunk : memory_chunk) :
    align_chunk chunk ∣ size_chunk chunk := by
  cases chunk <;> decide

@[rocq_alias align_le_divides]
theorem align_le_divides (chunk1 chunk2 : memory_chunk)
    (H : align_chunk chunk1 ≤ align_chunk chunk2) :
    align_chunk chunk1 ∣ align_chunk chunk2 := by
  cases chunk1 <;> cases chunk2 <;>
    simp [align_chunk] at H ⊢

@[rocq_alias quantity]
inductive quantity : Type where
  | Q32
  | Q64
  deriving DecidableEq, Repr

export quantity (Q32 Q64)

@[rocq_alias quantity_eq]
opaque quantity_eq : DecidableEq quantity := inferInstance

@[rocq_alias size_quantity_nat]
def size_quantity_nat : quantity → Nat
  | Q32 => 4
  | Q64 => 8

@[rocq_alias size_quantity_nat_pos]
theorem size_quantity_nat_pos (q : quantity) : ∃ n, size_quantity_nat q = n + 1 := by
  cases q
  · exact ⟨3, rfl⟩
  · exact ⟨7, rfl⟩

@[rocq_alias memval]
inductive memval : Type where
  | Undef
  | Byte (b : byte)
  | Fragment (v : val) (q : quantity) (n : Nat)

@[rocq_alias bytes_of_int]
def bytes_of_int : Nat → _root_.Int → List byte
  | 0, _ => []
  | n + 1, x => Byte.repr x :: bytes_of_int n (x / 256)

@[rocq_alias int_of_bytes]
def int_of_bytes : List byte → _root_.Int
  | [] => 0
  | b :: l => Byte.unsigned b + int_of_bytes l * 256

@[rocq_alias rev_if_be]
def rev_if_be (l : List byte) : List byte := if Archi.big_endian then l.reverse else l

@[rocq_alias rev_if_be_mv]
def rev_if_be_mv (l : List memval) : List memval :=
  if Archi.big_endian then l else l.reverse

@[rocq_alias encode_int]
def encode_int (sz : Nat) (x : _root_.Int) : List byte := rev_if_be (bytes_of_int sz x)

@[rocq_alias decode_int]
def decode_int (b : List byte) : _root_.Int := int_of_bytes (rev_if_be b)

@[rocq_alias length_bytes_of_int]
theorem length_bytes_of_int (n : Nat) (x : _root_.Int) :
    (bytes_of_int n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [bytes_of_int, ih]

@[rocq_alias rev_if_be_length]
theorem rev_if_be_length (l : List byte) : (rev_if_be l).length = l.length := by
  cases h : Archi.big_endian <;> simp [rev_if_be, h]

@[rocq_alias encode_int_length]
theorem encode_int_length (sz : Nat) (x : _root_.Int) :
    (encode_int sz x).length = sz := by
  simp [encode_int, rev_if_be_length, length_bytes_of_int]

@[rocq_alias int_of_bytes_of_int]
theorem int_of_bytes_of_int (n : Nat) (x : _root_.Int) :
    int_of_bytes (bytes_of_int n x) =
      x % ((2 : _root_.Int) ^ (n * 8)) := by
  induction n generalizing x with
  | zero =>
      simp [bytes_of_int, int_of_bytes]
  | succ n ih =>
      simp only [bytes_of_int, int_of_bytes, ih]
      rw [show Byte.unsigned (Byte.repr x) = x % 256 by
        simp [Byte.unsigned, Byte.intval, Byte.repr, wordRepr, wordModulus]]
      have HB : 0 < (2 : _root_.Int) ^ (n * 8) :=
        _root_.Int.pow_pos (by decide)
      have Hcombine :
          x % 256 + (x / 256 % ((2 : _root_.Int) ^ (n * 8))) * 256 =
            x % (((2 : _root_.Int) ^ (n * 8)) * 256) := by
        let r : _root_.Int :=
          x % 256 + (x / 256 % ((2 : _root_.Int) ^ (n * 8))) * 256
        let q : _root_.Int :=
          (x / 256) / ((2 : _root_.Int) ^ (n * 8))
        have H256 : (0 : _root_.Int) < 256 := by omega
        have Hr0 : 0 ≤ x % 256 :=
          _root_.Int.emod_nonneg x (by omega)
        have Hr0lt : x % 256 < 256 :=
          _root_.Int.emod_lt_of_pos x H256
        have Hr1 : 0 ≤ (x / 256) % ((2 : _root_.Int) ^ (n * 8)) :=
          _root_.Int.emod_nonneg _ (ne_of_gt HB)
        have Hr1lt :
            (x / 256) % ((2 : _root_.Int) ^ (n * 8)) <
              (2 : _root_.Int) ^ (n * 8) :=
          _root_.Int.emod_lt_of_pos _ HB
        have Hr_nonneg : 0 ≤ r := by
          dsimp [r]
          omega
        have Hr_lt : r < ((2 : _root_.Int) ^ (n * 8)) * 256 := by
          dsimp [r]
          omega
        have Hx0 := _root_.Int.emod_add_mul_ediv x 256
        have Hx1 := _root_.Int.emod_add_mul_ediv (x / 256)
          ((2 : _root_.Int) ^ (n * 8))
        have Hdecomp :
            r + (((2 : _root_.Int) ^ (n * 8)) * 256) * q = x := by
          dsimp [r, q]
          calc
            x % 256 +
                  (x / 256 % ((2 : _root_.Int) ^ (n * 8))) * 256 +
                  (2 : _root_.Int) ^ (n * 8) * 256 *
                    (x / 256 / (2 : _root_.Int) ^ (n * 8)) =
                x % 256 + 256 *
                  (x / 256 % ((2 : _root_.Int) ^ (n * 8)) +
                    (2 : _root_.Int) ^ (n * 8) *
                      (x / 256 / (2 : _root_.Int) ^ (n * 8))) := by
              simp only [mul_add]
              ac_rfl
            _ = x % 256 + 256 * (x / 256) := by rw [Hx1]
            _ = x := Hx0
        dsimp only [r] at Hr_nonneg Hr_lt Hdecomp ⊢
        dsimp only [q] at Hdecomp
        calc
          x % 256 + x / 256 % (2 : _root_.Int) ^ (n * 8) * 256 =
              (x % 256 +
                x / 256 % (2 : _root_.Int) ^ (n * 8) * 256) %
                  ((2 : _root_.Int) ^ (n * 8) * 256) :=
            (_root_.Int.emod_eq_of_lt Hr_nonneg Hr_lt).symm
          _ = (x % 256 +
                x / 256 % (2 : _root_.Int) ^ (n * 8) * 256 +
                ((2 : _root_.Int) ^ (n * 8) * 256) *
                  (x / 256 / (2 : _root_.Int) ^ (n * 8))) %
                ((2 : _root_.Int) ^ (n * 8) * 256) := by
            rw [_root_.Int.add_emod]
            simp
          _ = x % ((2 : _root_.Int) ^ (n * 8) * 256) :=
            congrArg
              (fun z => z % ((2 : _root_.Int) ^ (n * 8) * 256))
              Hdecomp
      rw [Hcombine]
      congr 1
      rw [Nat.succ_mul, pow_add]
      rfl

@[rocq_alias rev_if_be_involutive]
theorem rev_if_be_involutive (l : List byte) :
    rev_if_be (rev_if_be l) = l := by
  cases h : Archi.big_endian <;> simp [rev_if_be, h]

@[rocq_alias decode_encode_int]
theorem decode_encode_int (n : Nat) (x : _root_.Int) :
    decode_int (encode_int n x) =
      x % ((2 : _root_.Int) ^ (n * 8)) := by
  unfold decode_int encode_int
  rw [rev_if_be_involutive]
  exact int_of_bytes_of_int n x

@[rocq_alias decode_encode_int_1]
theorem decode_encode_int_1 (x : Int.int) :
    Int.repr (decode_int (encode_int 1 (Int.unsigned x))) =
      Int.zero_ext 8 x := by
  rw [decode_encode_int]
  change Int.repr (Int.unsigned x % 256) = Int.zero_ext 8 x
  apply word_ext
  simp only [Int.repr, Int.unsigned, Int.intval, Int.zero_ext,
    wordZeroExt, wordRepr]
  have Hpow : (2 : _root_.Int) ^ (_root_.Int.toNat 8) = 256 := by
    decide
  rw [Hpow]

@[rocq_alias decode_encode_int_2]
theorem decode_encode_int_2 (x : Int.int) :
    Int.repr (decode_int (encode_int 2 (Int.unsigned x))) =
      Int.zero_ext 16 x := by
  rw [decode_encode_int]
  change Int.repr (Int.unsigned x % 65536) = Int.zero_ext 16 x
  apply word_ext
  simp only [Int.repr, Int.unsigned, Int.intval, Int.zero_ext,
    wordZeroExt, wordRepr]
  have Hpow : (2 : _root_.Int) ^ (_root_.Int.toNat 16) = 65536 := by
    decide
  rw [Hpow]

@[rocq_alias decode_encode_int_4]
theorem decode_encode_int_4 (x : Int.int) :
    Int.repr (decode_int (encode_int 4 (Int.unsigned x))) = x := by
  rw [decode_encode_int]
  change Int.repr (Int.unsigned x % Int.modulus) = x
  rw [_root_.Int.emod_eq_of_lt (Int.unsigned_range x).1
    (Int.unsigned_range x).2]
  exact Int.repr_unsigned x

@[rocq_alias decode_encode_int_8]
theorem decode_encode_int_8 (x : Int64.int) :
    Int64.repr (decode_int (encode_int 8 (Int64.unsigned x))) = x := by
  rw [decode_encode_int]
  change Int64.repr (Int64.unsigned x % Int64.modulus) = x
  rw [_root_.Int.emod_eq_of_lt (Int64.unsigned_range x).1
    (Int64.unsigned_range x).2]
  exact Int64.repr_unsigned x

@[rocq_alias bytes_of_int_mod]
theorem bytes_of_int_mod (n : Nat) (x y : _root_.Int)
    (H : _root_.Int.ModEq (two_p ((n : _root_.Int) * 8)) x y) :
    bytes_of_int n x = bytes_of_int n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n IH =>
      have HEXP :
          two_p (((n + 1 : Nat) : _root_.Int) * 8) =
            two_p ((n : _root_.Int) * 8) * 256 := by
        have HCAST : (((n + 1 : Nat) : _root_.Int) * 8) =
            (n : _root_.Int) * 8 + 8 := by
          push_cast
          omega
        rw [HCAST, two_p_is_exp]
        · have H8 : two_p 8 = 256 := by decide
          rw [H8]
        · omega
        · omega
      simp only [bytes_of_int]
      congr 1
      · apply Byte.eqm_samerepr
        apply _root_.Int.ModEq.of_dvd
          (n := two_p (((n + 1 : Nat) : _root_.Int) * 8))
        · unfold Byte.modulus wordModulus
          rw [HEXP]
          have H256 : (2 : _root_.Int) ^ 8 = 256 := by decide
          rw [H256]
          refine ⟨two_p ((n : _root_.Int) * 8), ?_⟩
          exact _root_.Int.mul_comm _ _
        · exact H
      · apply IH
        rw [HEXP] at H
        have HDIV := _root_.Int.modEq_iff_dvd.mp H
        rcases HDIV with ⟨k, HK⟩
        apply _root_.Int.modEq_of_dvd
        refine ⟨k, ?_⟩
        have HY : y = x +
            (two_p ((n : _root_.Int) * 8) * 256) * k := by
          omega
        rw [HY]
        have HDIV256 : (256 : _root_.Int) ∣
            (two_p ((n : _root_.Int) * 8) * 256) * k := by
          refine ⟨two_p ((n : _root_.Int) * 8) * k, ?_⟩
          ac_rfl
        rw [_root_.Int.add_ediv_of_dvd_right HDIV256]
        have HQUOT :
            ((two_p ((n : _root_.Int) * 8) * 256) * k) / 256 =
              two_p ((n : _root_.Int) * 8) * k := by
          rw [show (two_p ((n : _root_.Int) * 8) * 256) * k =
              256 * (two_p ((n : _root_.Int) * 8) * k) by ac_rfl]
          exact _root_.Int.mul_ediv_cancel_left _ (by decide)
        rw [HQUOT]
        omega

@[rocq_alias encode_int_8_mod]
theorem encode_int_8_mod (x y : _root_.Int)
    (H : _root_.Int.ModEq (two_p 8) x y) :
    encode_int 1 x = encode_int 1 y := by
  unfold encode_int
  congr 1
  exact bytes_of_int_mod 1 x y H

@[rocq_alias encode_int_16_mod]
theorem encode_int_16_mod (x y : _root_.Int)
    (H : _root_.Int.ModEq (two_p 16) x y) :
    encode_int 2 x = encode_int 2 y := by
  unfold encode_int
  congr 1
  exact bytes_of_int_mod 2 x y H

@[rocq_alias inj_bytes]
def inj_bytes (bl : List byte) : List memval := bl.map memval.Byte

@[rocq_alias proj_bytes]
def proj_bytes : List memval → Option (List byte)
  | [] => some []
  | memval.Byte b :: vl => (proj_bytes vl).map (b :: ·)
  | _ => none

@[rocq_alias length_inj_bytes]
theorem length_inj_bytes (bl : List byte) :
    (inj_bytes bl).length = bl.length := by
  simp [inj_bytes]

@[rocq_alias proj_inj_bytes]
theorem proj_inj_bytes (bl : List byte) :
    proj_bytes (inj_bytes bl) = some bl := by
  unfold inj_bytes
  induction bl with
  | nil => rfl
  | cons b bl ih => simp [proj_bytes, ih]

@[rocq_alias inj_proj_bytes]
theorem inj_proj_bytes (cl : List memval) (bl : List byte)
    (PROJ : proj_bytes cl = some bl) : cl = inj_bytes bl := by
  induction cl generalizing bl with
  | nil =>
      change some [] = some bl at PROJ
      have HBL : ([] : List byte) = bl := Option.some.inj PROJ
      subst bl
      rfl
  | cons mv cl IH =>
      cases mv with
      | Undef => contradiction
      | Fragment v q n => contradiction
      | Byte b =>
          change (proj_bytes cl).map (b :: ·) = some bl at PROJ
          cases HP : proj_bytes cl with
          | none =>
              rw [HP] at PROJ
              contradiction
          | some bl0 =>
              rw [HP] at PROJ
              have HBL : b :: bl0 = bl := Option.some.inj PROJ
              subst bl
              simp only [inj_bytes, List.map_cons, List.cons.injEq, true_and]
              exact IH bl0 HP

@[rocq_alias proj_fragment]
def proj_fragment : List memval → Option (List memval)
  | [] => some []
  | mv@(memval.Fragment _ _ _) :: vl => (proj_fragment vl).map (mv :: ·)
  | _ => none

@[rocq_alias is_byte_mv]
def is_byte_mv : memval → Bool
  | memval.Byte _ => true
  | _ => false

@[rocq_alias is_long_mv]
def is_long_mv : memval → Bool
  | memval.Fragment (Vlong _) _ _ => true
  | _ => false

@[rocq_alias is_int_mv]
def is_int_mv : memval → Bool
  | memval.Fragment (Vint _) _ _ => true
  | _ => false

@[rocq_alias is_ptr_mv]
def is_ptr_mv : memval → Bool
  | memval.Fragment (Vptr _ _) q _ =>
      if Archi.ptr64 then decide (q = Q64) else decide (q = Q32)
  | _ => false

@[rocq_alias is_frag_mv]
def is_frag_mv : memval → Bool
  | memval.Fragment _ _ _ => true
  | _ => false

@[rocq_alias proj_fragment_byte_mixed]
def proj_fragment_byte_mixed (vl : List memval) : Bool :=
  vl.any is_byte_mv && vl.any is_frag_mv

@[rocq_alias proj_fragment_mixed]
def proj_fragment_mixed (vl : List memval) : Bool :=
  if Archi.ptr64 then vl.any is_long_mv && vl.any is_ptr_mv
  else vl.any is_int_mv && vl.any is_ptr_mv

@[rocq_alias proj_undef]
def proj_undef : List memval → Option (List memval)
  | [] => some []
  | memval.Undef :: vl => (proj_undef vl).map (memval.Undef :: ·)
  | _ => none

@[rocq_alias bytes_mixed_byte_frag]
def bytes_mixed_byte_frag (mvs : List memval) : Bool :=
  match proj_bytes mvs, proj_fragment mvs with
  | none, none => true
  | _, _ => false

@[rocq_alias bytes_not_pure]
def bytes_not_pure (mvs : List memval) : Bool :=
  proj_fragment_byte_mixed mvs || proj_fragment_mixed mvs

@[rocq_alias proj_bytes_not_mixed]
theorem proj_bytes_not_mixed (bytes : List memval) (bl : List byte)
    (BYTES : proj_bytes bytes = some bl) :
    proj_fragment_byte_mixed bytes = false := by
  rw [inj_proj_bytes bytes bl BYTES]
  simp [proj_fragment_byte_mixed, inj_bytes, is_byte_mv, is_frag_mv]

@[rocq_alias proj_fragment_not_mixed]
theorem proj_fragment_not_mixed (bytes bl : List memval)
    (BYTES : proj_fragment bytes = some bl) :
    proj_fragment_byte_mixed bytes = false := by
  have NO_BYTE : bytes.any is_byte_mv = false := by
    induction bytes generalizing bl with
    | nil => rfl
    | cons mv bytes IH =>
        cases mv with
        | Undef => contradiction
        | Byte b => contradiction
        | Fragment v q n =>
            change (proj_fragment bytes).map
              (memval.Fragment v q n :: ·) = some bl at BYTES
            cases HP : proj_fragment bytes with
            | none =>
                rw [HP] at BYTES
                contradiction
            | some bl0 =>
                rw [HP] at BYTES
                exact IH bl0 HP
  unfold proj_fragment_byte_mixed
  rw [NO_BYTE]
  rfl

@[rocq_alias proj_bytes_not_mixed_fragment]
theorem proj_bytes_not_mixed_fragment (bytes : List memval)
    (bl : List byte) (BYTES : proj_bytes bytes = some bl) :
    proj_fragment_mixed bytes = false := by
  rw [inj_proj_bytes bytes bl BYTES]
  simp [proj_fragment_mixed, inj_bytes, is_long_mv, is_int_mv, is_ptr_mv]

@[rocq_alias proj_bytes_pure]
theorem proj_bytes_pure (bytes : List memval) (bl : List byte)
    (BYTES : proj_bytes bytes = some bl) : bytes_not_pure bytes = false := by
  unfold bytes_not_pure
  rw [proj_bytes_not_mixed bytes bl BYTES,
    proj_bytes_not_mixed_fragment bytes bl BYTES]
  rfl

@[rocq_alias bytes_mixed_byte_frag_int]
def bytes_mixed_byte_frag_int (vl : List memval) : Bool :=
  if Archi.ptr64 then vl.any is_long_mv && vl.any is_byte_mv
  else vl.any is_int_mv && vl.any is_byte_mv

private def _undef_same : memval → Bool
  | memval.Undef => true
  | _ => false

@[rocq_alias bytes_all_undef]
def bytes_all_undef (mvs : List memval) : Bool :=
  mvs.all (fun mv => match mv with | memval.Undef => true | _ => false)

@[rocq_alias undef_in_bytes]
def undef_in_bytes (mvs : List memval) : Bool :=
  mvs.any (fun mv => match mv with | memval.Undef => true | _ => false)

@[rocq_alias bytes_not_change]
def bytes_not_change (mvs : List memval) : Bool :=
  mvs.any (fun mv => match mv with | memval.Undef => true | _ => false) ||
    !(bytes_not_pure mvs)

@[rocq_alias inj_value_rec]
def inj_value_rec : Nat → val → quantity → List memval
  | 0, _, _ => []
  | n + 1, v, q => memval.Fragment v q n :: inj_value_rec n v q

@[rocq_alias inj_value]
def inj_value (q : quantity) (v : val) : List memval :=
  inj_value_rec (size_quantity_nat q) v q

@[rocq_alias check_value]
def check_value : Nat → val → quantity → List memval → Bool
  | 0, _, _, [] => true
  | n + 1, v, q, memval.Fragment v' q' n' :: vl =>
      @decide (v = v') (Val.eq v v') &&
        @decide (q = q') (quantity_eq q q') && decide (n = n') &&
          check_value n v q vl
  | _, _, _, _ => false

@[rocq_alias proj_value]
def proj_value (q : quantity) : List memval → val
  | vl@(memval.Fragment v _ _ :: _) =>
      if check_value (size_quantity_nat q) v q vl then v else Vundef
  | _ => Vundef

@[rocq_alias check_inj_value]
theorem check_inj_value (q : quantity) (v : val) :
    check_value (size_quantity_nat q) v q (inj_value q v) = true := by
  unfold inj_value
  have H : ∀ n, check_value n v q (inj_value_rec n v q) = true := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [inj_value_rec, check_value, ih]
  exact H _

@[rocq_alias proj_inj_value]
theorem proj_inj_value (q : quantity) (v : val) :
    proj_value q (inj_value q v) = v := by
  have HC := check_inj_value q v
  rcases size_quantity_nat_pos q with ⟨n, hn⟩
  have Hinj : inj_value q v =
      memval.Fragment v q n :: inj_value_rec n v q := by
    simp [inj_value, hn, inj_value_rec]
  rw [Hinj] at HC ⊢
  simp [proj_value, HC]

@[rocq_alias in_inj_value]
theorem in_inj_value (mv : memval) (v : val) (q : quantity)
    (H : mv ∈ inj_value q v) :
    ∃ n, mv = memval.Fragment v q n := by
  unfold inj_value at H
  generalize size_quantity_nat q = k at H
  induction k with
  | zero => simp [inj_value_rec] at H
  | succ k ih =>
      simp only [inj_value_rec, List.mem_cons] at H
      rcases H with rfl | H
      · exact ⟨k, rfl⟩
      · exact ih H

@[rocq_alias proj_inj_value_mismatch]
theorem proj_inj_value_mismatch (q1 q2 : quantity) (v : val)
    (H : q1 ≠ q2) :
    proj_value q1 (inj_value q2 v) = Vundef := by
  cases q1 <;> cases q2 <;>
    simp_all [proj_value, inj_value, size_quantity_nat, inj_value_rec,
      check_value]

@[rocq_alias check_value_undef]
theorem check_value_undef (n : Nat) (q : quantity) (v : val)
    (vl : List memval) (H : memval.Undef ∈ vl) :
    check_value n v q vl = false := by
  induction n generalizing vl with
  | zero =>
      cases vl with
      | nil => simp at H
      | cons mv vl => cases mv <;> rfl
  | succ n ih =>
      cases vl with
      | nil => simp at H
      | cons mv vl =>
          cases mv with
          | Undef => rfl
          | Byte b => rfl
          | Fragment v' q' k =>
              have Htail : memval.Undef ∈ vl := by simpa using H
              simp [check_value, ih vl Htail]

@[rocq_alias proj_value_undef]
theorem proj_value_undef (q : quantity) (vl : List memval)
    (H : memval.Undef ∈ vl) :
    proj_value q vl = Vundef := by
  unfold proj_value
  cases vl with
  | nil => simp at H
  | cons mv vl =>
      cases mv with
      | Undef => rfl
      | Byte b => rfl
      | Fragment v q' n =>
          simp only
          rw [check_value_undef _ _ _ _ H]
          rfl

@[rocq_alias encode_val]
def encode_val (chunk : memory_chunk) (v : val) : List memval :=
  match v, chunk with
  | Vint n, Mint8signed | Vint n, Mint8unsigned =>
      inj_bytes (encode_int 1 (Int.unsigned n))
  | Vint n, Mint16signed | Vint n, Mint16unsigned =>
      inj_bytes (encode_int 2 (Int.unsigned n))
  | Vint n, Mint32 => inj_bytes (encode_int 4 (Int.unsigned n))
  | Vptr _ _, Mint32 => if Archi.ptr64 then List.replicate 4 memval.Undef else inj_value Q32 v
  | Vlong n, Mint64 => inj_bytes (encode_int 8 (Int64.unsigned n))
  | Vptr _ _, Mint64 => if Archi.ptr64 then inj_value Q64 v else List.replicate 8 memval.Undef
  | Vsingle n, Mfloat32 => inj_bytes (encode_int 4 (Int.unsigned (Float32.to_bits n)))
  | Vfloat n, Mfloat64 => inj_bytes (encode_int 8 (Int64.unsigned (Float.to_bits n)))
  | _, Many32 => inj_value Q32 v
  | _, Many64 => inj_value Q64 v
  | _, _ => List.replicate (size_chunk_nat chunk) memval.Undef

@[rocq_alias decode_val]
def decode_val (chunk : memory_chunk) (vl : List memval) : val :=
  match proj_bytes vl with
  | some bl =>
      match chunk with
      | Mint8signed => Vint (Int.sign_ext 8 (Int.repr (decode_int bl)))
      | Mint8unsigned => Vint (Int.zero_ext 8 (Int.repr (decode_int bl)))
      | Mint16signed => Vint (Int.sign_ext 16 (Int.repr (decode_int bl)))
      | Mint16unsigned => Vint (Int.zero_ext 16 (Int.repr (decode_int bl)))
      | Mint32 | Many32 => Vint (Int.repr (decode_int bl))
      | Mint64 | Many64 => Vlong (Int64.repr (decode_int bl))
      | Mfloat32 => Vsingle (Float32.of_bits (Int.repr (decode_int bl)))
      | Mfloat64 => Vfloat (Float.of_bits (Int64.repr (decode_int bl)))
  | none =>
      match chunk with
      | Mint32 => if Archi.ptr64 then Vundef else Val.load_result chunk (proj_value Q32 vl)
      | Many32 => Val.load_result chunk (proj_value Q32 vl)
      | Mint64 => if Archi.ptr64 then Val.load_result chunk (proj_value Q64 vl) else Vundef
      | Many64 => Val.load_result chunk (proj_value Q64 vl)
      | _ => Vundef

@[rocq_alias decode_val_rettype]
theorem decode_val_rettype (chunk : memory_chunk) (cl : List memval) :
    Val.has_rettype (decode_val chunk cl) (rettype_of_chunk chunk) := by
  cases chunk with
  | Mint8signed =>
      simp only [decode_val]
      split
      next bl H => exact (Int.sign_ext_idem 8 _ (by omega)).symm
      next H => trivial
  | Mint8unsigned =>
      simp only [decode_val]
      split
      next bl H => exact (Int.zero_ext_idem 8 _ (by omega)).symm
      next H => trivial
  | Mint16signed =>
      simp only [decode_val]
      split
      next bl H => exact (Int.sign_ext_idem 16 _ (by omega)).symm
      next H => trivial
  | Mint16unsigned =>
      simp only [decode_val]
      split
      next bl H => exact (Int.zero_ext_idem 16 _ (by omega)).symm
      next H => trivial
  | Mint32 =>
      simp only [decode_val]
      split
      next bl H => trivial
      next H =>
        split
        next HARCH => trivial
        next HARCH => exact Val.load_result_rettype Mint32 (proj_value Q32 cl)
  | Mint64 =>
      simp only [decode_val]
      split
      next bl H => trivial
      next H =>
        split
        next HARCH => exact Val.load_result_rettype Mint64 (proj_value Q64 cl)
        next HARCH => trivial
  | Mfloat32 =>
      simp only [decode_val]
      split <;> trivial
  | Mfloat64 =>
      simp only [decode_val]
      split <;> trivial
  | Many32 =>
      simp only [decode_val]
      split
      next bl H => trivial
      next H => exact Val.load_result_rettype Many32 (proj_value Q32 cl)
  | Many64 =>
      simp only [decode_val]
      split
      next bl H => trivial
      next H => exact Val.load_result_rettype Many64 (proj_value Q64 cl)

@[rocq_alias decode_val_type]
theorem decode_val_type (chunk : memory_chunk) (cl : List memval) :
    Val.has_type (decode_val chunk cl) (type_of_chunk chunk) := by
  rw [← proj_rettype_of_chunk]
  exact Val.has_proj_rettype _ _ (decode_val_rettype chunk cl)

@[rocq_alias encode_val_length]
theorem encode_val_length (chunk : memory_chunk) (v : val) :
    (encode_val chunk v).length = size_chunk_nat chunk := by
  cases v <;> cases chunk <;>
    simp [encode_val, size_chunk_nat, size_chunk, Archi.ptr64, inj_bytes,
      inj_value, inj_value_rec, size_quantity_nat, encode_int_length]

@[rocq_alias decode_encode_val]
def decode_encode_val (v1 : val) (chunk1 chunk2 : memory_chunk)
    (v2 : val) : Prop :=
  match v1, chunk1, chunk2 with
  | Vundef, _, _ => v2 = Vundef
  | Vint n, Mint8signed, Mint8signed
  | Vint n, Mint8unsigned, Mint8signed =>
      v2 = Vint (Int.sign_ext 8 n)
  | Vint n, Mint8signed, Mint8unsigned
  | Vint n, Mint8unsigned, Mint8unsigned =>
      v2 = Vint (Int.zero_ext 8 n)
  | Vint n, Mint16signed, Mint16signed
  | Vint n, Mint16unsigned, Mint16signed =>
      v2 = Vint (Int.sign_ext 16 n)
  | Vint n, Mint16signed, Mint16unsigned
  | Vint n, Mint16unsigned, Mint16unsigned =>
      v2 = Vint (Int.zero_ext 16 n)
  | Vint n, Mint32, Mint32 => v2 = Vint n
  | Vint n, Many32, Many32 => v2 = Vint n
  | Vint n, Mint32, Mfloat32 => v2 = Vsingle (Float32.of_bits n)
  | Vint n, Many64, Many64 => v2 = Vint n
  | Vint _, Mint64, _
  | Vint _, Mfloat32, _
  | Vint _, Mfloat64, _
  | Vint _, Many64, _ => v2 = Vundef
  | Vint _, _, _ => True
  | Vptr b ofs, Mint32, Mint32
  | Vptr b ofs, Mint32, Many32
  | Vptr b ofs, Many32, Mint32
  | Vptr b ofs, Many32, Many32 =>
      v2 = if Archi.ptr64 then Vundef else Vptr b ofs
  | Vptr b ofs, Mint64, Mint64
  | Vptr b ofs, Mint64, Many64 =>
      v2 = if Archi.ptr64 then Vptr b ofs else Vundef
  | Vptr b ofs, Many64, Many64 => v2 = Vptr b ofs
  | Vptr b ofs, Many64, Mint64 =>
      v2 = if Archi.ptr64 then Vptr b ofs else Vundef
  | Vptr _ _, _, _ => v2 = Vundef
  | Vlong n, Mint64, Mint64 => v2 = Vlong n
  | Vlong n, Mint64, Mfloat64 => v2 = Vfloat (Float.of_bits n)
  | Vlong n, Many64, Many64 => v2 = Vlong n
  | Vlong _, Mint8signed, _
  | Vlong _, Mint8unsigned, _
  | Vlong _, Mint16signed, _
  | Vlong _, Mint16unsigned, _
  | Vlong _, Mint32, _
  | Vlong _, Mfloat32, _
  | Vlong _, Mfloat64, _
  | Vlong _, Many32, _ => v2 = Vundef
  | Vlong _, _, _ => True
  | Vfloat f, Mfloat64, Mfloat64 => v2 = Vfloat f
  | Vfloat f, Mfloat64, Mint64 => v2 = Vlong (Float.to_bits f)
  | Vfloat f, Many64, Many64 => v2 = Vfloat f
  | Vfloat _, Mint8signed, _
  | Vfloat _, Mint8unsigned, _
  | Vfloat _, Mint16signed, _
  | Vfloat _, Mint16unsigned, _
  | Vfloat _, Mint32, _
  | Vfloat _, Mfloat32, _
  | Vfloat _, Mint64, _
  | Vfloat _, Many32, _ => v2 = Vundef
  | Vfloat _, _, _ => True
  | Vsingle f, Mfloat32, Mfloat32 => v2 = Vsingle f
  | Vsingle f, Mfloat32, Mint32 => v2 = Vint (Float32.to_bits f)
  | Vsingle f, Many32, Many32 => v2 = Vsingle f
  | Vsingle f, Many64, Many64 => v2 = Vsingle f
  | Vsingle _, Mint8signed, _
  | Vsingle _, Mint8unsigned, _
  | Vsingle _, Mint16signed, _
  | Vsingle _, Mint16unsigned, _
  | Vsingle _, Mint32, _
  | Vsingle _, Mint64, _
  | Vsingle _, Mfloat64, _
  | Vsingle _, Many64, _ => v2 = Vundef
  | Vsingle _, _, _ => True

namespace Memdata

@[rocq_alias Memdata.decode_val_undef]
theorem decode_val_undef (bl : List memval) (chunk : memory_chunk) :
    decode_val chunk (memval.Undef :: bl) = Vundef := by
  cases chunk <;>
    simp [decode_val, proj_bytes, proj_value, Val.load_result, Archi.ptr64]

end Memdata

@[rocq_alias proj_bytes_inj_value]
theorem proj_bytes_inj_value (q : quantity) (v : val) :
    proj_bytes (inj_value q v) = none := by
  rcases size_quantity_nat_pos q with ⟨n, hn⟩
  simp [inj_value, hn, inj_value_rec, proj_bytes]

@[rocq_alias decode_encode_val_general]
theorem decode_encode_val_general (v : val) (chunk1 chunk2 : memory_chunk) :
    decode_encode_val v chunk1 chunk2
      (decode_val chunk2 (encode_val chunk1 v)) := by
  cases v <;> cases chunk1 <;> cases chunk2 <;>
    simp [decode_encode_val, encode_val, decode_val, size_chunk_nat,
      size_chunk, proj_bytes, proj_inj_bytes,
      proj_bytes_inj_value, proj_inj_value,
      proj_inj_value_mismatch, decode_encode_int_1, decode_encode_int_2,
      decode_encode_int_4, decode_encode_int_8, proj_value_undef,
      Int.zero_ext_idem, Int.sign_ext_zero_ext, Float.of_to_bits,
      Float32.of_to_bits, Val.load_result, Archi.ptr64]

@[rocq_alias decode_encode_val_similar]
theorem decode_encode_val_similar (v1 : val)
    (chunk1 chunk2 : memory_chunk) (v2 : val)
    (TY : type_of_chunk chunk1 = type_of_chunk chunk2)
    (SZ : size_chunk chunk1 = size_chunk chunk2)
    (DE : decode_encode_val v1 chunk1 chunk2 v2) :
    v2 = Val.load_result chunk2 v1 := by
  have CHUNKS :
      chunk1 = chunk2 ∨
      (chunk1 = Mint8signed ∧ chunk2 = Mint8unsigned) ∨
      (chunk1 = Mint8unsigned ∧ chunk2 = Mint8signed) ∨
      (chunk1 = Mint16signed ∧ chunk2 = Mint16unsigned) ∨
      (chunk1 = Mint16unsigned ∧ chunk2 = Mint16signed) := by
    cases chunk1 <;> cases chunk2 <;>
      simp_all [type_of_chunk, size_chunk]
  rcases CHUNKS with EQ | CROSS8SU | CROSS8US | CROSS16SU | CROSS16US
  · subst chunk2
    cases chunk1 <;> cases v1 <;>
      simpa [decode_encode_val, Val.load_result] using DE
  · rcases CROSS8SU with ⟨rfl, rfl⟩
    cases v1 <;> simpa [decode_encode_val, Val.load_result] using DE
  · rcases CROSS8US with ⟨rfl, rfl⟩
    cases v1 <;> simpa [decode_encode_val, Val.load_result] using DE
  · rcases CROSS16SU with ⟨rfl, rfl⟩
    cases v1 <;> simpa [decode_encode_val, Val.load_result] using DE
  · rcases CROSS16US with ⟨rfl, rfl⟩
    cases v1 <;> simpa [decode_encode_val, Val.load_result] using DE

@[rocq_alias encode_val_int8_signed_unsigned]
theorem encode_val_int8_signed_unsigned (v : val) :
    encode_val Mint8signed v = encode_val Mint8unsigned v := by
  cases v <;> rfl

@[rocq_alias encode_val_int16_signed_unsigned]
theorem encode_val_int16_signed_unsigned (v : val) :
    encode_val Mint16signed v = encode_val Mint16unsigned v := by
  cases v <;> rfl

@[rocq_alias decode_val_cast]
theorem decode_val_cast (chunk : memory_chunk) (l : List memval) :
    let v := decode_val chunk l
    match chunk with
    | Mint8signed => v = Val.sign_ext 8 v
    | Mint8unsigned => v = Val.zero_ext 8 v
    | Mint16signed => v = Val.sign_ext 16 v
    | Mint16unsigned => v = Val.zero_ext 16 v
    | _ => True := by
  dsimp only
  generalize HV : decode_val chunk l = v
  have TYPE : Val.has_rettype v (rettype_of_chunk chunk) := by
    rw [← HV]
    exact decode_val_rettype chunk l
  cases chunk with
  | Mint8signed =>
      change Val.has_rettype v Tint8signed at TYPE
      cases v with
      | Vundef => rfl
      | Vint i => exact congrArg Vint TYPE
      | Vlong i => exact TYPE.elim
      | Vfloat x => exact TYPE.elim
      | Vsingle x => exact TYPE.elim
      | Vptr b ofs => exact TYPE.elim
  | Mint8unsigned =>
      change Val.has_rettype v Tint8unsigned at TYPE
      cases v with
      | Vundef => rfl
      | Vint i => exact congrArg Vint TYPE
      | Vlong i => exact TYPE.elim
      | Vfloat x => exact TYPE.elim
      | Vsingle x => exact TYPE.elim
      | Vptr b ofs => exact TYPE.elim
  | Mint16signed =>
      change Val.has_rettype v Tint16signed at TYPE
      cases v with
      | Vundef => rfl
      | Vint i => exact congrArg Vint TYPE
      | Vlong i => exact TYPE.elim
      | Vfloat x => exact TYPE.elim
      | Vsingle x => exact TYPE.elim
      | Vptr b ofs => exact TYPE.elim
  | Mint16unsigned =>
      change Val.has_rettype v Tint16unsigned at TYPE
      cases v with
      | Vundef => rfl
      | Vint i => exact congrArg Vint TYPE
      | Vlong i => exact TYPE.elim
      | Vfloat x => exact TYPE.elim
      | Vsingle x => exact TYPE.elim
      | Vptr b ofs => exact TYPE.elim
  | Mint32 => trivial
  | Mint64 => trivial
  | Mfloat32 => trivial
  | Mfloat64 => trivial
  | Many32 => trivial
  | Many64 => trivial

@[rocq_alias quantity_chunk]
def quantity_chunk : memory_chunk → quantity
  | Mint64 | Mfloat64 | Many64 => Q64
  | _ => Q32

@[rocq_alias shape_encoding]
inductive shape_encoding (chunk : memory_chunk) (v : val) :
    List memval → Prop where
  | shape_encoding_f (q : quantity) (i : Nat) (mvl : List memval)
      (CHUNK : chunk = Mint32 ∨ chunk = Many32 ∨
        chunk = Mint64 ∨ chunk = Many64)
      (QUANTITY : q = quantity_chunk chunk)
      (SIZE : i + 1 = size_quantity_nat q)
      (TAIL : ∀ mv, mv ∈ mvl →
        ∃ j, mv = memval.Fragment v q j ∧
          j + 1 ≠ size_quantity_nat q) :
      shape_encoding chunk v (memval.Fragment v q i :: mvl)
  | shape_encoding_b (b : byte) (mvl : List memval)
      (VALUE : match v with
        | Vint _ | Vlong _ | Vfloat _ | Vsingle _ => True
        | _ => False)
      (TAIL : ∀ mv, mv ∈ mvl → ∃ b', mv = memval.Byte b') :
      shape_encoding chunk v (memval.Byte b :: mvl)
  | shape_encoding_u (mvl : List memval)
      (TAIL : ∀ mv, mv ∈ mvl → mv = memval.Undef) :
      shape_encoding chunk v (memval.Undef :: mvl)

export shape_encoding
  (shape_encoding_f shape_encoding_b shape_encoding_u)

@[rocq_alias shape_decoding]
inductive shape_decoding (chunk : memory_chunk) :
    List memval → val → Prop where
  | shape_decoding_f (v : val) (q : quantity) (i : Nat)
      (mvl : List memval)
      (CHUNK : chunk = Mint32 ∨ chunk = Many32 ∨
        chunk = Mint64 ∨ chunk = Many64)
      (QUANTITY : q = quantity_chunk chunk)
      (SIZE : i + 1 = size_quantity_nat q)
      (TAIL : ∀ mv, mv ∈ mvl →
        ∃ j, mv = memval.Fragment v q j ∧
          j + 1 ≠ size_quantity_nat q) :
      shape_decoding chunk (memval.Fragment v q i :: mvl)
        (Val.load_result chunk v)
  | shape_decoding_b (b : byte) (mvl : List memval) (v : val)
      (VALUE : match v with
        | Vint _ | Vlong _ | Vfloat _ | Vsingle _ => True
        | _ => False)
      (TAIL : ∀ mv, mv ∈ mvl → ∃ b', mv = memval.Byte b') :
      shape_decoding chunk (memval.Byte b :: mvl) v
  | shape_decoding_u (mvl : List memval) :
      shape_decoding chunk mvl Vundef

export shape_decoding
  (shape_decoding_f shape_decoding_b shape_decoding_u)

@[rocq_alias encode_val_shape]
theorem encode_val_shape (chunk : memory_chunk) (v : val) :
    shape_encoding chunk v (encode_val chunk v) := by
  have A (mv : memval) (q : quantity) (n : Nat)
      (LT : n < size_quantity_nat q)
      (IN : mv ∈ inj_value_rec n v q) :
      ∃ j, mv = memval.Fragment v q j ∧
        j + 1 ≠ size_quantity_nat q := by
    induction n generalizing mv with
    | zero =>
        simp only [inj_value_rec, List.not_mem_nil] at IN
    | succ n IH =>
        simp only [inj_value_rec, List.mem_cons] at IN
        rcases IN with rfl | IN
        · exact ⟨n, rfl, Nat.ne_of_lt LT⟩
        · exact IH mv (by omega) IN
  have B (q : quantity) (QUANTITY : q = quantity_chunk chunk)
      (CHUNK : chunk = Mint32 ∨ chunk = Many32 ∨
        chunk = Mint64 ∨ chunk = Many64) :
      shape_encoding chunk v (inj_value q v) := by
    unfold inj_value
    rcases size_quantity_nat_pos q with ⟨sz, SIZE⟩
    rw [SIZE]
    apply shape_encoding_f q sz (inj_value_rec sz v q)
    · exact CHUNK
    · exact QUANTITY
    · exact SIZE.symm
    · intro mv IN
      exact A mv q sz (by omega) IN
  have C (bl : List byte)
      (VALUE : match v with
        | Vint _ | Vlong _ | Vfloat _ | Vsingle _ => True
        | _ => False)
      (LEN : (inj_bytes bl).length = size_chunk_nat chunk) :
      shape_encoding chunk v (inj_bytes bl) := by
    cases bl with
    | nil =>
        rcases size_chunk_nat_pos chunk with ⟨sz, SIZE⟩
        simp only [inj_bytes, List.map_nil, List.length_nil] at LEN
        rw [SIZE] at LEN
        omega
    | cons b bl =>
        change shape_encoding chunk v
          (memval.Byte b :: inj_bytes bl)
        have TAIL_BYTES : ∀ mv, mv ∈ inj_bytes bl →
            ∃ b', mv = memval.Byte b' := by
          intro mv IN
          unfold inj_bytes at IN
          rcases List.mem_map.mp IN with ⟨b', IN, EQ⟩
          exact ⟨b', EQ.symm⟩
        cases v with
        | Vundef => exact False.elim VALUE
        | Vint i =>
            exact shape_encoding_b b (inj_bytes bl) True.intro TAIL_BYTES
        | Vlong i =>
            exact shape_encoding_b b (inj_bytes bl) True.intro TAIL_BYTES
        | Vfloat x =>
            exact shape_encoding_b b (inj_bytes bl) True.intro TAIL_BYTES
        | Vsingle x =>
            exact shape_encoding_b b (inj_bytes bl) True.intro TAIL_BYTES
        | Vptr b ofs => exact False.elim VALUE
  have D : shape_encoding chunk v
      (List.replicate (size_chunk_nat chunk) memval.Undef) := by
    rcases size_chunk_nat_pos chunk with ⟨sz, SIZE⟩
    rw [SIZE]
    change shape_encoding chunk v
      (memval.Undef :: List.replicate sz memval.Undef)
    apply shape_encoding_u
    intro mv IN
    exact List.eq_of_mem_replicate IN
  have LEN := encode_val_length chunk v
  cases v with
  | Vundef =>
      cases chunk with
      | Mint8signed => exact D
      | Mint8unsigned => exact D
      | Mint16signed => exact D
      | Mint16unsigned => exact D
      | Mint32 => exact D
      | Mint64 => exact D
      | Mfloat32 => exact D
      | Mfloat64 => exact D
      | Many32 => exact B Q32 rfl (Or.inr (Or.inl rfl))
      | Many64 => exact B Q64 rfl (Or.inr (Or.inr (Or.inr rfl)))
  | Vint i =>
      cases chunk with
      | Mint8signed => exact C _ True.intro LEN
      | Mint8unsigned => exact C _ True.intro LEN
      | Mint16signed => exact C _ True.intro LEN
      | Mint16unsigned => exact C _ True.intro LEN
      | Mint32 => exact C _ True.intro LEN
      | Mint64 => exact D
      | Mfloat32 => exact D
      | Mfloat64 => exact D
      | Many32 => exact B Q32 rfl (Or.inr (Or.inl rfl))
      | Many64 => exact B Q64 rfl (Or.inr (Or.inr (Or.inr rfl)))
  | Vlong i =>
      cases chunk with
      | Mint8signed => exact D
      | Mint8unsigned => exact D
      | Mint16signed => exact D
      | Mint16unsigned => exact D
      | Mint32 => exact D
      | Mint64 => exact C _ True.intro LEN
      | Mfloat32 => exact D
      | Mfloat64 => exact D
      | Many32 => exact B Q32 rfl (Or.inr (Or.inl rfl))
      | Many64 => exact B Q64 rfl (Or.inr (Or.inr (Or.inr rfl)))
  | Vfloat x =>
      cases chunk with
      | Mint8signed => exact D
      | Mint8unsigned => exact D
      | Mint16signed => exact D
      | Mint16unsigned => exact D
      | Mint32 => exact D
      | Mint64 => exact D
      | Mfloat32 => exact D
      | Mfloat64 => exact C _ True.intro LEN
      | Many32 => exact B Q32 rfl (Or.inr (Or.inl rfl))
      | Many64 => exact B Q64 rfl (Or.inr (Or.inr (Or.inr rfl)))
  | Vsingle x =>
      cases chunk with
      | Mint8signed => exact D
      | Mint8unsigned => exact D
      | Mint16signed => exact D
      | Mint16unsigned => exact D
      | Mint32 => exact D
      | Mint64 => exact D
      | Mfloat32 => exact C _ True.intro LEN
      | Mfloat64 => exact D
      | Many32 => exact B Q32 rfl (Or.inr (Or.inl rfl))
      | Many64 => exact B Q64 rfl (Or.inr (Or.inr (Or.inr rfl)))
  | Vptr b ofs =>
      cases chunk with
      | Mint8signed => exact D
      | Mint8unsigned => exact D
      | Mint16signed => exact D
      | Mint16unsigned => exact D
      | Mint32 =>
          cases HARCH : Archi.ptr64 with
          | false =>
              simp only [encode_val, HARCH, Bool.false_eq_true, if_false]
              exact B Q32 rfl (Or.inl rfl)
          | true =>
              simp only [encode_val, HARCH]
              exact D
      | Mint64 =>
          cases HARCH : Archi.ptr64 with
          | false =>
              simp only [encode_val, HARCH, Bool.false_eq_true, if_false]
              exact D
          | true =>
              simp only [encode_val, HARCH]
              exact B Q64 rfl (Or.inr (Or.inr (Or.inl rfl)))
      | Mfloat32 => exact D
      | Mfloat64 => exact D
      | Many32 => exact B Q32 rfl (Or.inr (Or.inl rfl))
      | Many64 => exact B Q64 rfl (Or.inr (Or.inr (Or.inr rfl)))

@[rocq_alias decode_val_shape]
theorem decode_val_shape (chunk : memory_chunk) (mv1 : memval)
    (mvl : List memval) :
    shape_decoding chunk (mv1 :: mvl)
      (decode_val chunk (mv1 :: mvl)) := by
  have A (mv : memval) (mvs : List memval) (bs : List byte)
      (PROJ : proj_bytes mvs = some bs) (IN : mv ∈ mvs) :
      ∃ b, mv = memval.Byte b := by
    have EQ : mvs = inj_bytes bs := inj_proj_bytes mvs bs PROJ
    rw [EQ] at IN
    unfold inj_bytes at IN
    rcases List.mem_map.mp IN with ⟨b, IN, HMV⟩
    exact ⟨b, HMV.symm⟩
  have B (v : val) (q : quantity) (mv : memval) (n : Nat)
      (mvs : List memval) (CHECK : check_value n v q mvs = true)
      (IN : mv ∈ mvs) (LT : n < size_quantity_nat q) :
      ∃ j, mv = memval.Fragment v q j ∧
        j + 1 ≠ size_quantity_nat q := by
    induction n generalizing mv mvs with
    | zero =>
        cases mvs with
        | nil => simp only [List.not_mem_nil] at IN
        | cons head tail => contradiction
    | succ n IH =>
        cases mvs with
        | nil => simp only [List.not_mem_nil] at IN
        | cons head tail =>
            cases head with
            | Undef => contradiction
            | Byte b => contradiction
            | Fragment v0 q0 n0 =>
                have HCHECK :
                    ((v = v0 ∧ q = q0) ∧ n = n0) ∧
                      check_value n v q tail = true := by
                  simpa only [check_value, Bool.and_eq_true,
                    decide_eq_true_eq] using CHECK
                rcases HCHECK with ⟨⟨⟨HV, HQ⟩, HN⟩, CHECK_TAIL⟩
                subst v0
                subst q0
                subst n0
                rcases List.mem_cons.mp IN with rfl | IN_TAIL
                · exact ⟨n, rfl, Nat.ne_of_lt LT⟩
                · exact IH mv tail CHECK_TAIL IN_TAIL (by omega)
  have U (mvs : List memval) :
      shape_decoding chunk mvs (Val.load_result chunk Vundef) := by
    have RESULT : Val.load_result chunk Vundef = Vundef := by
      cases chunk <;> rfl
    rw [RESULT]
    exact shape_decoding_u mvs
  have C (q : quantity)
      (SIZE_EQ : size_quantity_nat q = size_chunk_nat chunk)
      (CHUNK : chunk = Mint32 ∨ chunk = Many32 ∨
        chunk = Mint64 ∨ chunk = Many64) :
      shape_decoding chunk (mv1 :: mvl)
        (Val.load_result chunk (proj_value q (mv1 :: mvl))) := by
    cases mv1 with
    | Undef => exact U (memval.Undef :: mvl)
    | Byte b => exact U (memval.Byte b :: mvl)
    | Fragment v q0 n =>
        cases HCHECK : check_value (size_quantity_nat q) v q
            (memval.Fragment v q0 n :: mvl) with
        | false =>
            simp only [proj_value, HCHECK, Bool.false_eq_true, if_false]
            exact U (memval.Fragment v q0 n :: mvl)
        | true =>
            rcases size_quantity_nat_pos q with ⟨sz, SIZE⟩
            have HCHECK' := HCHECK
            rw [SIZE] at HCHECK'
            have CHECK_PARTS :
                ((v = v ∧ q = q0) ∧ sz = n) ∧
                  check_value sz v q mvl = true := by
              simpa only [check_value, Bool.and_eq_true,
                decide_eq_true_eq] using HCHECK'
            rcases CHECK_PARTS with
              ⟨⟨⟨HV, HQ⟩, HN⟩, CHECK_TAIL⟩
            subst q0
            subst n
            have QCHUNK : q = quantity_chunk chunk := by
              rcases CHUNK with HM32 | HANY32 | HM64 | HANY64
              · subst chunk
                cases q <;>
                  simp_all [size_quantity_nat, size_chunk_nat,
                    size_chunk, quantity_chunk]
              · subst chunk
                cases q <;>
                  simp_all [size_quantity_nat, size_chunk_nat,
                    size_chunk, quantity_chunk]
              · subst chunk
                cases q <;>
                  simp_all [size_quantity_nat, size_chunk_nat,
                    size_chunk, quantity_chunk]
              · subst chunk
                cases q <;>
                  simp_all [size_quantity_nat, size_chunk_nat,
                    size_chunk, quantity_chunk]
            simp only [proj_value, HCHECK, if_pos]
            apply shape_decoding_f v q sz mvl
            · exact CHUNK
            · exact QCHUNK
            · exact SIZE.symm
            · intro mv IN
              exact B v q mv sz mvl CHECK_TAIL IN (by omega)
  unfold decode_val
  cases PB : proj_bytes (mv1 :: mvl) with
  | some bl =>
      rcases A mv1 (mv1 :: mvl) bl PB List.mem_cons_self with
        ⟨b1, HMV1⟩
      subst mv1
      have TAIL_BYTES : ∀ mv, mv ∈ mvl → ∃ b, mv = memval.Byte b := by
        intro mv IN
        exact A mv (memval.Byte b1 :: mvl) bl PB
          (List.mem_cons_of_mem _ IN)
      cases chunk with
      | Mint8signed =>
          exact shape_decoding_b b1 mvl _ True.intro TAIL_BYTES
      | Mint8unsigned =>
          exact shape_decoding_b b1 mvl _ True.intro TAIL_BYTES
      | Mint16signed =>
          exact shape_decoding_b b1 mvl _ True.intro TAIL_BYTES
      | Mint16unsigned =>
          exact shape_decoding_b b1 mvl _ True.intro TAIL_BYTES
      | Mint32 =>
          exact shape_decoding_b b1 mvl _ True.intro TAIL_BYTES
      | Mint64 =>
          exact shape_decoding_b b1 mvl _ True.intro TAIL_BYTES
      | Mfloat32 =>
          exact shape_decoding_b b1 mvl _ True.intro TAIL_BYTES
      | Mfloat64 =>
          exact shape_decoding_b b1 mvl _ True.intro TAIL_BYTES
      | Many32 =>
          exact shape_decoding_b b1 mvl _ True.intro TAIL_BYTES
      | Many64 =>
          exact shape_decoding_b b1 mvl _ True.intro TAIL_BYTES
  | none =>
      cases chunk with
      | Mint8signed => exact shape_decoding_u (mv1 :: mvl)
      | Mint8unsigned => exact shape_decoding_u (mv1 :: mvl)
      | Mint16signed => exact shape_decoding_u (mv1 :: mvl)
      | Mint16unsigned => exact shape_decoding_u (mv1 :: mvl)
      | Mint32 =>
          cases HARCH : Archi.ptr64 with
          | false =>
              exact C Q32 rfl (Or.inl rfl)
          | true => exact shape_decoding_u (mv1 :: mvl)
      | Mint64 =>
          cases HARCH : Archi.ptr64 with
          | false => exact shape_decoding_u (mv1 :: mvl)
          | true =>
              exact C Q64 rfl (Or.inr (Or.inr (Or.inl rfl)))
      | Mfloat32 => exact shape_decoding_u (mv1 :: mvl)
      | Mfloat64 => exact shape_decoding_u (mv1 :: mvl)
      | Many32 => exact C Q32 rfl (Or.inr (Or.inl rfl))
      | Many64 => exact C Q64 rfl (Or.inr (Or.inr (Or.inr rfl)))

@[rocq_alias memval_inject]
inductive memval_inject (f : meminj) : memval → memval → Prop where
  | memval_inject_byte (n : byte) :
      memval_inject f (memval.Byte n) (memval.Byte n)
  | memval_inject_frag (v1 v2 : val) (q : quantity) (n : Nat)
      (INJ : Val.inject f v1 v2) :
      memval_inject f (memval.Fragment v1 q n) (memval.Fragment v2 q n)
  | memval_inject_undef (mv : memval) :
      memval_inject f memval.Undef mv

export memval_inject
  (memval_inject_byte memval_inject_frag memval_inject_undef)

@[rocq_alias memval_inject_incr]
theorem memval_inject_incr (f f' : meminj) (v1 v2 : memval)
    (INJECT : memval_inject f v1 v2) (INCR : inject_incr f f') :
    memval_inject f' v1 v2 := by
  cases INJECT with
  | memval_inject_byte n => exact memval_inject_byte n
  | memval_inject_frag v1 v2 q n VINJECT =>
      exact memval_inject_frag v1 v2 q n
        (val_inject_incr f f' v1 v2 INCR VINJECT)
  | memval_inject_undef _ => exact memval_inject_undef v2

@[rocq_alias proj_bytes_inject]
theorem proj_bytes_inject (f : meminj) (vl vl' : List memval)
    (INJECT : List.Forall₂ (memval_inject f) vl vl')
    (bl : List byte) (PB : proj_bytes vl = some bl) :
    proj_bytes vl' = some bl := by
  induction INJECT generalizing bl with
  | nil =>
      change some [] = some bl at PB
      exact PB
  | @cons mv mv' vl vl' HEAD TAIL IH =>
      cases HEAD with
      | memval_inject_byte n =>
          change (proj_bytes vl).map (n :: ·) = some bl at PB
          change (proj_bytes vl').map (n :: ·) = some bl
          cases HP : proj_bytes vl with
          | none =>
              rw [HP] at PB
              contradiction
          | some bl0 =>
              rw [HP] at PB
              have HBL : n :: bl0 = bl := Option.some.inj PB
              subst bl
              rw [IH bl0 HP]
              rfl
      | memval_inject_frag v1 v2 q n VINJECT =>
          contradiction
      | memval_inject_undef mv' =>
          contradiction

@[rocq_alias check_value_inject]
theorem check_value_inject (f : meminj) (vl vl' : List memval)
    (INJECT : List.Forall₂ (memval_inject f) vl vl')
    (v v' : val) (q : quantity) (n : Nat)
    (CHECK : check_value n v q vl = true)
    (VINJECT : Val.inject f v v') (DEFINED : v ≠ Vundef) :
    check_value n v' q vl' = true := by
  have inject_target_eq : ∀ (source target1 target2 : val),
      Val.inject f source target1 → Val.inject f source target2 →
      source ≠ Vundef → target1 = target2 := by
    intro source target1 target2 INJECT1 INJECT2 SOURCE_DEFINED
    cases INJECT1 with
    | inject_int i =>
        cases INJECT2
        rfl
    | inject_long i =>
        cases INJECT2
        rfl
    | inject_float x =>
        cases INJECT2
        rfl
    | inject_single x =>
        cases INJECT2
        rfl
    | inject_ptr b1 ofs1 b2 ofs2 delta MAP OFS =>
        cases INJECT2 with
        | inject_ptr _ _ b2' ofs2' delta' MAP' OFS' =>
            have HMAP : (b2, delta) = (b2', delta') := by
              apply Option.some.inj
              exact MAP.symm.trans MAP'
            cases HMAP
            rw [OFS, OFS']
    | val_inject_undef target1 =>
        exact False.elim (SOURCE_DEFINED rfl)
  induction INJECT generalizing n v v' q with
  | nil =>
      cases n with
      | zero => rfl
      | succ n => contradiction
  | @cons mv mv' vl vl' HEAD TAIL IH =>
      cases n with
      | zero => contradiction
      | succ n =>
          cases HEAD with
          | memval_inject_byte b => contradiction
          | memval_inject_undef mv' => contradiction
          | memval_inject_frag v1 v2 q0 n0 HEAD_INJECT =>
              have HCHECK :
                  ((v = v1 ∧ q = q0) ∧ n = n0) ∧
                    check_value n v q vl = true := by
                simpa only [check_value, Bool.and_eq_true,
                  decide_eq_true_eq] using CHECK
              rcases HCHECK with ⟨⟨⟨HV, HQ⟩, HN⟩, CHECK_TAIL⟩
              subst v
              subst q
              subst n0
              have HVTARGET : v2 = v' :=
                inject_target_eq v1 v2 v' HEAD_INJECT VINJECT DEFINED
              subst v'
              simp only [check_value, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨⟨True.intro, True.intro⟩, True.intro⟩,
                IH v1 v2 q0 n CHECK_TAIL HEAD_INJECT DEFINED⟩

@[rocq_alias proj_value_inject]
theorem proj_value_inject (f : meminj) (q : quantity)
    (vl1 vl2 : List memval)
    (INJECT : List.Forall₂ (memval_inject f) vl1 vl2) :
    Val.inject f (proj_value q vl1) (proj_value q vl2) := by
  cases INJECT with
  | nil => exact Val.val_inject_undef Vundef
  | @cons mv1 mv2 vl1 vl2 HEAD TAIL =>
      cases HEAD with
      | memval_inject_byte b =>
          exact Val.val_inject_undef Vundef
      | memval_inject_undef mv2 =>
          change Val.inject f Vundef (proj_value q (mv2 :: vl2))
          exact Val.val_inject_undef _
      | memval_inject_frag v1 v2 q0 n HEAD_INJECT =>
          cases HCHECK :
              check_value (size_quantity_nat q) v1 q
                (memval.Fragment v1 q0 n :: vl1) with
          | false =>
              have SOURCE :
                  proj_value q (memval.Fragment v1 q0 n :: vl1) =
                    Vundef := by
                simp only [proj_value, HCHECK, Bool.false_eq_true, if_false]
              rw [SOURCE]
              exact Val.val_inject_undef _
          | true =>
              by_cases HUNDEF : v1 = Vundef
              · have SOURCE :
                    proj_value q (memval.Fragment v1 q0 n :: vl1) =
                      Vundef := by
                  simp only [proj_value, HCHECK, if_pos]
                  exact HUNDEF
                rw [SOURCE]
                exact Val.val_inject_undef _
              · have MEM_INJECT :
                    List.Forall₂ (memval_inject f)
                      (memval.Fragment v1 q0 n :: vl1)
                      (memval.Fragment v2 q0 n :: vl2) :=
                  .cons (memval_inject_frag v1 v2 q0 n HEAD_INJECT) TAIL
                have HCHECK' :
                    check_value (size_quantity_nat q) v2 q
                      (memval.Fragment v2 q0 n :: vl2) = true :=
                  check_value_inject f _ _ MEM_INJECT v1 v2 q _
                    HCHECK HEAD_INJECT HUNDEF
                have SOURCE :
                    proj_value q (memval.Fragment v1 q0 n :: vl1) = v1 := by
                  simp only [proj_value, HCHECK, if_pos]
                have TARGET :
                    proj_value q (memval.Fragment v2 q0 n :: vl2) = v2 := by
                  simp only [proj_value, HCHECK', if_pos]
                rw [SOURCE, TARGET]
                exact HEAD_INJECT

@[rocq_alias proj_bytes_not_inject]
theorem proj_bytes_not_inject (f : meminj) (vl vl' : List memval)
    (INJECT : List.Forall₂ (memval_inject f) vl vl')
    (PB : proj_bytes vl = none) (PB' : proj_bytes vl' ≠ none) :
    memval.Undef ∈ vl := by
  induction INJECT with
  | nil =>
      change some [] = none at PB
      contradiction
  | @cons mv mv' vl vl' HEAD TAIL IH =>
      cases HEAD with
      | memval_inject_byte b =>
          have PB_TAIL : proj_bytes vl = none := by
            change (proj_bytes vl).map (b :: ·) = none at PB
            cases HP : proj_bytes vl with
            | none => rfl
            | some bl =>
                have PB_FALSE :
                    (some (b :: bl) : Option (List byte)) = none := by
                  simpa only [HP, Option.map_some] using PB
                cases PB_FALSE
          have PB_TAIL' : proj_bytes vl' ≠ none := by
            intro HP
            apply PB'
            change (proj_bytes vl').map (b :: ·) = none
            rw [HP]
            rfl
          exact List.mem_cons_of_mem _ (IH PB_TAIL PB_TAIL')
      | memval_inject_frag v1 v2 q n HEAD_INJECT =>
          exact False.elim (PB' rfl)
      | memval_inject_undef mv' =>
          exact List.mem_cons_self

@[rocq_alias decode_val_inject]
theorem decode_val_inject (f : meminj) (vl1 vl2 : List memval)
    (chunk : memory_chunk)
    (INJECT : List.Forall₂ (memval_inject f) vl1 vl2) :
    Val.inject f (decode_val chunk vl1) (decode_val chunk vl2) := by
  unfold decode_val
  cases PB1 : proj_bytes vl1 with
  | some bl1 =>
      have PB2 : proj_bytes vl2 = some bl1 :=
        proj_bytes_inject f vl1 vl2 INJECT bl1 PB1
      rw [PB2]
      cases chunk with
      | Mint8signed => exact Val.inject_int _
      | Mint8unsigned => exact Val.inject_int _
      | Mint16signed => exact Val.inject_int _
      | Mint16unsigned => exact Val.inject_int _
      | Mint32 => exact Val.inject_int _
      | Mint64 => exact Val.inject_long _
      | Mfloat32 => exact Val.inject_single _
      | Mfloat64 => exact Val.inject_float _
      | Many32 => exact Val.inject_int _
      | Many64 => exact Val.inject_long _
  | none =>
      have PROJECT (q : quantity) (fn : List byte → val) :
          Val.inject f
            (Val.load_result chunk (proj_value q vl1))
            (match proj_bytes vl2 with
             | some bl => fn bl
             | none => Val.load_result chunk (proj_value q vl2)) := by
        cases PB2 : proj_bytes vl2 with
        | none =>
            exact Val.load_result_inject f chunk _ _
              (proj_value_inject f q vl1 vl2 INJECT)
        | some bl2 =>
            have PB2_NOT_NONE : proj_bytes vl2 ≠ none := by
              intro CONTRA
              rw [PB2] at CONTRA
              cases CONTRA
            have UNDEF_IN : memval.Undef ∈ vl1 :=
              proj_bytes_not_inject f vl1 vl2 INJECT PB1 PB2_NOT_NONE
            rw [proj_value_undef q vl1 UNDEF_IN]
            cases chunk <;> exact Val.val_inject_undef _
      cases chunk with
      | Mint8signed => exact Val.val_inject_undef _
      | Mint8unsigned => exact Val.val_inject_undef _
      | Mint16signed => exact Val.val_inject_undef _
      | Mint16unsigned => exact Val.val_inject_undef _
      | Mint32 =>
          cases HARCH : Archi.ptr64 with
          | false => exact PROJECT Q32 (fun bl => Vint (Int.repr (decode_int bl)))
          | true => exact Val.val_inject_undef _
      | Mint64 =>
          cases HARCH : Archi.ptr64 with
          | false => exact Val.val_inject_undef _
          | true => exact PROJECT Q64 (fun bl => Vlong (Int64.repr (decode_int bl)))
      | Mfloat32 => exact Val.val_inject_undef _
      | Mfloat64 => exact Val.val_inject_undef _
      | Many32 => exact PROJECT Q32 (fun bl => Vint (Int.repr (decode_int bl)))
      | Many64 => exact PROJECT Q64 (fun bl => Vlong (Int64.repr (decode_int bl)))

@[rocq_alias inj_bytes_inject]
theorem inj_bytes_inject (f : meminj) (bl : List byte) :
    List.Forall₂ (memval_inject f) (inj_bytes bl) (inj_bytes bl) := by
  induction bl with
  | nil => exact .nil
  | cons b bl IH =>
      exact .cons (memval_inject_byte b) IH

@[rocq_alias repeat_Undef_inject_any]
theorem repeat_Undef_inject_any (f : meminj) (vl : List memval) :
    List.Forall₂ (memval_inject f)
      (List.replicate vl.length memval.Undef) vl := by
  induction vl with
  | nil => exact .nil
  | cons mv vl IH =>
      exact .cons (memval_inject_undef mv) IH

@[rocq_alias repeat_Undef_inject_encode_val]
theorem repeat_Undef_inject_encode_val (f : meminj)
    (chunk : memory_chunk) (v : val) :
    List.Forall₂ (memval_inject f)
      (List.replicate (size_chunk_nat chunk) memval.Undef)
      (encode_val chunk v) := by
  rw [← encode_val_length chunk v]
  exact repeat_Undef_inject_any f (encode_val chunk v)

@[rocq_alias repeat_Undef_inject_self]
theorem repeat_Undef_inject_self (f : meminj) (n : Nat) :
    List.Forall₂ (memval_inject f)
      (List.replicate n memval.Undef)
      (List.replicate n memval.Undef) := by
  induction n with
  | zero => exact .nil
  | succ n IH => exact .cons (memval_inject_undef memval.Undef) IH

@[rocq_alias inj_value_inject]
theorem inj_value_inject (f : meminj) (v1 v2 : val) (q : quantity)
    (INJECT : Val.inject f v1 v2) :
    List.Forall₂ (memval_inject f) (inj_value q v1) (inj_value q v2) := by
  unfold inj_value
  generalize size_quantity_nat q = n
  induction n with
  | zero => exact .nil
  | succ n IH =>
      exact .cons (memval_inject_frag v1 v2 q n INJECT) IH

@[rocq_alias encode_val_inject]
theorem encode_val_inject (f : meminj) (v1 v2 : val)
    (chunk : memory_chunk) (INJECT : Val.inject f v1 v2) :
    List.Forall₂ (memval_inject f)
      (encode_val chunk v1) (encode_val chunk v2) := by
  cases INJECT with
  | inject_int i =>
      cases chunk with
      | Mint8signed => exact inj_bytes_inject f _
      | Mint8unsigned => exact inj_bytes_inject f _
      | Mint16signed => exact inj_bytes_inject f _
      | Mint16unsigned => exact inj_bytes_inject f _
      | Mint32 => exact inj_bytes_inject f _
      | Mint64 => exact repeat_Undef_inject_self f _
      | Mfloat32 => exact repeat_Undef_inject_self f _
      | Mfloat64 => exact repeat_Undef_inject_self f _
      | Many32 => exact inj_value_inject f (Vint i) (Vint i) Q32 (Val.inject_int i)
      | Many64 => exact inj_value_inject f (Vint i) (Vint i) Q64 (Val.inject_int i)
  | inject_long i =>
      cases chunk with
      | Mint8signed => exact repeat_Undef_inject_self f _
      | Mint8unsigned => exact repeat_Undef_inject_self f _
      | Mint16signed => exact repeat_Undef_inject_self f _
      | Mint16unsigned => exact repeat_Undef_inject_self f _
      | Mint32 => exact repeat_Undef_inject_self f _
      | Mint64 => exact inj_bytes_inject f _
      | Mfloat32 => exact repeat_Undef_inject_self f _
      | Mfloat64 => exact repeat_Undef_inject_self f _
      | Many32 => exact inj_value_inject f (Vlong i) (Vlong i) Q32 (Val.inject_long i)
      | Many64 => exact inj_value_inject f (Vlong i) (Vlong i) Q64 (Val.inject_long i)
  | inject_float x =>
      cases chunk with
      | Mint8signed => exact repeat_Undef_inject_self f _
      | Mint8unsigned => exact repeat_Undef_inject_self f _
      | Mint16signed => exact repeat_Undef_inject_self f _
      | Mint16unsigned => exact repeat_Undef_inject_self f _
      | Mint32 => exact repeat_Undef_inject_self f _
      | Mint64 => exact repeat_Undef_inject_self f _
      | Mfloat32 => exact repeat_Undef_inject_self f _
      | Mfloat64 => exact inj_bytes_inject f _
      | Many32 => exact inj_value_inject f (Vfloat x) (Vfloat x) Q32 (Val.inject_float x)
      | Many64 => exact inj_value_inject f (Vfloat x) (Vfloat x) Q64 (Val.inject_float x)
  | inject_single x =>
      cases chunk with
      | Mint8signed => exact repeat_Undef_inject_self f _
      | Mint8unsigned => exact repeat_Undef_inject_self f _
      | Mint16signed => exact repeat_Undef_inject_self f _
      | Mint16unsigned => exact repeat_Undef_inject_self f _
      | Mint32 => exact repeat_Undef_inject_self f _
      | Mint64 => exact repeat_Undef_inject_self f _
      | Mfloat32 => exact inj_bytes_inject f _
      | Mfloat64 => exact repeat_Undef_inject_self f _
      | Many32 => exact inj_value_inject f (Vsingle x) (Vsingle x) Q32 (Val.inject_single x)
      | Many64 => exact inj_value_inject f (Vsingle x) (Vsingle x) Q64 (Val.inject_single x)
  | inject_ptr b1 ofs1 b2 ofs2 delta MAP OFS =>
      have PTR_INJECT : Val.inject f (Vptr b1 ofs1) (Vptr b2 ofs2) :=
        Val.inject_ptr b1 ofs1 b2 ofs2 delta MAP OFS
      cases chunk with
      | Mint8signed => exact repeat_Undef_inject_self f _
      | Mint8unsigned => exact repeat_Undef_inject_self f _
      | Mint16signed => exact repeat_Undef_inject_self f _
      | Mint16unsigned => exact repeat_Undef_inject_self f _
      | Mint32 =>
          cases HARCH : Archi.ptr64 with
          | false =>
              simp only [encode_val, HARCH, Bool.false_eq_true, if_false]
              exact inj_value_inject f _ _ Q32 PTR_INJECT
          | true =>
              simp only [encode_val, HARCH]
              exact repeat_Undef_inject_self f 4
      | Mint64 =>
          cases HARCH : Archi.ptr64 with
          | false =>
              simp only [encode_val, HARCH, Bool.false_eq_true, if_false]
              exact repeat_Undef_inject_self f 8
          | true =>
              simp only [encode_val, HARCH]
              exact inj_value_inject f _ _ Q64 PTR_INJECT
      | Mfloat32 => exact repeat_Undef_inject_self f _
      | Mfloat64 => exact repeat_Undef_inject_self f _
      | Many32 => exact inj_value_inject f _ _ Q32 PTR_INJECT
      | Many64 => exact inj_value_inject f _ _ Q64 PTR_INJECT
  | val_inject_undef _ =>
      cases chunk with
      | Mint8signed => exact repeat_Undef_inject_encode_val f Mint8signed v2
      | Mint8unsigned => exact repeat_Undef_inject_encode_val f Mint8unsigned v2
      | Mint16signed => exact repeat_Undef_inject_encode_val f Mint16signed v2
      | Mint16unsigned => exact repeat_Undef_inject_encode_val f Mint16unsigned v2
      | Mint32 => exact repeat_Undef_inject_encode_val f Mint32 v2
      | Mint64 => exact repeat_Undef_inject_encode_val f Mint64 v2
      | Mfloat32 => exact repeat_Undef_inject_encode_val f Mfloat32 v2
      | Mfloat64 => exact repeat_Undef_inject_encode_val f Mfloat64 v2
      | Many32 =>
          have INJECT :=
            inj_value_inject f Vundef v2 Q32 (Val.val_inject_undef v2)
          cases v2 <;> exact INJECT
      | Many64 =>
          have INJECT :=
            inj_value_inject f Vundef v2 Q64 (Val.val_inject_undef v2)
          cases v2 <;> exact INJECT

@[rocq_alias memval_lessdef]
def memval_lessdef : memval → memval → Prop :=
  memval_inject inject_id

@[rocq_alias memval_lessdef_refl]
theorem memval_lessdef_refl (mv : memval) : memval_lessdef mv mv := by
  unfold memval_lessdef
  cases mv with
  | Undef => exact memval_inject_undef memval.Undef
  | Byte n => exact memval_inject_byte n
  | Fragment v q n =>
      apply memval_inject_frag v v q n
      exact (val_inject_id v v).2 (Val.lessdef_refl v)

@[rocq_alias memval_inject_compose]
theorem memval_inject_compose (f f' : meminj) (v1 v2 v3 : memval)
    (INJECT12 : memval_inject f v1 v2)
    (INJECT23 : memval_inject f' v2 v3) :
    memval_inject (compose_meminj f f') v1 v3 := by
  cases INJECT12 with
  | memval_inject_byte b =>
      cases INJECT23
      exact memval_inject_byte b
  | memval_inject_frag v1 v2 q n VALUE12 =>
      cases INJECT23 with
      | memval_inject_frag _ v3 _ _ VALUE23 =>
          exact memval_inject_frag v1 v3 q n
            (val_inject_compose f f' v1 v2 v3 VALUE12 VALUE23)
  | memval_inject_undef v2 =>
      exact memval_inject_undef v3

@[rocq_alias int_of_bytes_append]
theorem int_of_bytes_append (l2 l1 : List byte) :
    int_of_bytes (l1 ++ l2) =
      int_of_bytes l1 + int_of_bytes l2 *
        two_p ((l1.length : _root_.Int) * 8) := by
  induction l1 with
  | nil =>
      simp only [List.nil_append, int_of_bytes, List.length_nil,
        Nat.cast_zero, zero_mul]
      simp [two_p]
  | cons a l1 IH =>
      simp only [List.cons_append, int_of_bytes, IH, List.length_cons]
      have HEXP :
          (((l1.length + 1 : Nat) : _root_.Int) * 8) =
            (l1.length : _root_.Int) * 8 + 8 := by
        push_cast
        omega
      rw [HEXP, two_p_is_exp]
      · have H8 : two_p 8 = 256 := by decide
        rw [H8]
        simp only [_root_.Int.add_mul, _root_.Int.mul_assoc,
          _root_.Int.add_assoc]
      · omega
      · omega

@[rocq_alias int_of_bytes_range]
theorem int_of_bytes_range (l : List byte) :
    0 ≤ int_of_bytes l ∧
      int_of_bytes l < two_p ((l.length : _root_.Int) * 8) := by
  induction l with
  | nil =>
      simp [int_of_bytes, two_p]
  | cons a l IH =>
      simp only [int_of_bytes, List.length_cons]
      have HEXP :
          (((l.length + 1 : Nat) : _root_.Int) * 8) =
            (l.length : _root_.Int) * 8 + 8 := by
        push_cast
        omega
      have HPOW :
          two_p (((l.length + 1 : Nat) : _root_.Int) * 8) =
            two_p ((l.length : _root_.Int) * 8) * 256 := by
        rw [HEXP, two_p_is_exp]
        · have H8 : two_p 8 = 256 := by decide
          rw [H8]
        · omega
        · omega
      rw [HPOW]
      have HBYTE := Byte.unsigned_range a
      change 0 ≤ Byte.unsigned a ∧ Byte.unsigned a < 256 at HBYTE
      constructor
      · omega
      · omega

@[rocq_alias length_proj_bytes]
theorem length_proj_bytes (l : List memval) (b : List byte)
    (PROJ : proj_bytes l = some b) : b.length = l.length := by
  induction l generalizing b with
  | nil =>
      change some [] = some b at PROJ
      injection PROJ with HB
      subst b
      rfl
  | cons mv l IH =>
      cases mv with
      | Undef => contradiction
      | Fragment v q n => contradiction
      | Byte a =>
          change (proj_bytes l).map (a :: ·) = some b at PROJ
          cases HPROJ : proj_bytes l with
          | none =>
              rw [HPROJ] at PROJ
              contradiction
          | some b' =>
              rw [HPROJ] at PROJ
              injection PROJ with HB
              subst b
              simp only [List.length_cons]
              congr 1
              exact IH b' HPROJ

@[rocq_alias proj_bytes_append]
theorem proj_bytes_append (l2 l1 : List memval) :
    proj_bytes (l1 ++ l2) =
      match proj_bytes l1, proj_bytes l2 with
      | some b1, some b2 => some (b1 ++ b2)
      | _, _ => none := by
  induction l1 with
  | nil =>
      simp only [List.nil_append, proj_bytes]
      cases proj_bytes l2 <;> rfl
  | cons mv l1 IH =>
      cases mv with
      | Undef => rfl
      | Fragment v q n => rfl
      | Byte b =>
          simp only [List.cons_append, proj_bytes, IH]
          cases proj_bytes l1 <;> cases proj_bytes l2 <;> rfl

@[rocq_alias decode_val_int64]
theorem decode_val_int64 (l1 l2 : List memval)
    (LEN1 : l1.length = 4) (LEN2 : l2.length = 4)
    (PTR32 : Archi.ptr64 = false) :
    Val.lessdef
      (decode_val Mint64 (l1 ++ l2))
      (Val.longofwords
        (decode_val Mint32 (if Archi.big_endian then l1 else l2))
        (decode_val Mint32 (if Archi.big_endian then l2 else l1))) := by
  unfold decode_val
  rw [PTR32]
  rw [proj_bytes_append]
  cases B1 : proj_bytes l1 with
  | none =>
      exact Val.lessdef_undef _
  | some b1 =>
      cases B2 : proj_bytes l2 with
      | none =>
          exact Val.lessdef_undef _
      | some b2 =>
          have L1 := length_proj_bytes l1 b1 B1
          have L2 := length_proj_bytes l2 b2 B2
          rw [LEN1] at L1
          rw [LEN2] at L2
          have UR (l : List byte) (LEN : l.length = 4) :
              Int.unsigned (Int.repr (int_of_bytes l)) = int_of_bytes l := by
            apply Int.unsigned_repr
            have RANGE := int_of_bytes_range l
            rw [LEN] at RANGE
            change 0 ≤ int_of_bytes l ∧ int_of_bytes l < 4294967296 at RANGE
            change 0 ≤ int_of_bytes l ∧ int_of_bytes l ≤ 4294967295
            omega
          apply Val.lessdef_same
          unfold decode_int rev_if_be
          cases HBE : Archi.big_endian with
          | false =>
              simp only [Bool.false_eq_true, if_false, B1, B2]
              change Vlong (Int64.repr (int_of_bytes (b1 ++ b2))) =
                Vlong (Int64.ofwords
                  (Int.repr (int_of_bytes b2))
                  (Int.repr (int_of_bytes b1)))
              apply congrArg Vlong
              rw [Int64.ofwords_add]
              apply congrArg Int64.repr
              rw [UR b2 L2, UR b1 L1]
              rw [int_of_bytes_append]
              rw [L1]
              exact _root_.Int.add_comm _ _
          | true =>
              simp only [if_true, B1, B2]
              change Vlong (Int64.repr (int_of_bytes (b1 ++ b2).reverse)) =
                Vlong (Int64.ofwords
                  (Int.repr (int_of_bytes b1.reverse))
                  (Int.repr (int_of_bytes b2.reverse)))
              apply congrArg Vlong
              rw [Int64.ofwords_add]
              apply congrArg Int64.repr
              have LR1 : b1.reverse.length = 4 := by
                rw [List.length_reverse, L1]
              have LR2 : b2.reverse.length = 4 := by
                rw [List.length_reverse, L2]
              rw [UR b1.reverse LR1, UR b2.reverse LR2]
              rw [List.reverse_append]
              rw [int_of_bytes_append]
              rw [List.length_reverse, L2]
              exact _root_.Int.add_comm _ _

@[rocq_alias bytes_of_int_append]
theorem bytes_of_int_append (n2 : Nat) (x2 : _root_.Int)
    (n1 : Nat) (x1 : _root_.Int)
    (RANGE : 0 ≤ x1 ∧
      x1 < two_p ((n1 : _root_.Int) * 8)) :
    bytes_of_int (n1 + n2)
        (x1 + x2 * two_p ((n1 : _root_.Int) * 8)) =
      bytes_of_int n1 x1 ++ bytes_of_int n2 x2 := by
  induction n1 generalizing x1 with
  | zero =>
      simp only [Nat.cast_zero, zero_mul] at RANGE ⊢
      have POW0 : two_p 0 = 1 := by decide
      rw [POW0] at RANGE ⊢
      have X1 : x1 = 0 := by omega
      subst x1
      simp only [Nat.zero_add, zero_add, one_mul, mul_one, bytes_of_int,
        List.nil_append]
  | succ n1 IH =>
      have EXP : two_p (((n1 + 1 : Nat) : _root_.Int) * 8) =
          two_p ((n1 : _root_.Int) * 8) * 256 := by
        have CAST : (((n1 + 1 : Nat) : _root_.Int) * 8) =
            (n1 : _root_.Int) * 8 + 8 := by
          push_cast
          omega
        rw [CAST, two_p_is_exp]
        · have POW8 : two_p 8 = 256 := by decide
          rw [POW8]
        · omega
        · omega
      rw [EXP] at RANGE ⊢
      simp only [Nat.succ_add, bytes_of_int, List.cons_append]
      congr 1
      · apply Byte.eqm_samerepr
        apply _root_.Int.modEq_of_dvd
        refine ⟨-(x2 * two_p ((n1 : _root_.Int) * 8)), ?_⟩
        unfold Byte.modulus wordModulus
        change x1 -
          (x1 + x2 * (two_p ((n1 : _root_.Int) * 8) * 256)) =
            256 * -(x2 * two_p ((n1 : _root_.Int) * 8))
        rw [show x2 * (two_p ((n1 : _root_.Int) * 8) * 256) =
          256 * (x2 * two_p ((n1 : _root_.Int) * 8)) by ac_rfl]
        omega
      · have DIVISIBLE : (256 : _root_.Int) ∣
            x2 * (two_p ((n1 : _root_.Int) * 8) * 256) := by
          refine ⟨x2 * two_p ((n1 : _root_.Int) * 8), ?_⟩
          ac_rfl
        rw [_root_.Int.add_ediv_of_dvd_right DIVISIBLE]
        have QUOTIENT :
            x2 * (two_p ((n1 : _root_.Int) * 8) * 256) / 256 =
              x2 * two_p ((n1 : _root_.Int) * 8) := by
          rw [show x2 * (two_p ((n1 : _root_.Int) * 8) * 256) =
              256 * (x2 * two_p ((n1 : _root_.Int) * 8)) by ac_rfl]
          exact _root_.Int.mul_ediv_cancel_left _ (by decide)
        rw [QUOTIENT]
        apply IH
        constructor
        · apply _root_.Int.le_ediv_of_mul_le (by omega)
          simpa only [zero_mul] using RANGE.1
        · apply _root_.Int.ediv_lt_of_lt_mul (by omega)
          exact RANGE.2

@[rocq_alias bytes_of_int64]
theorem bytes_of_int64 (i : Int64.int) :
    bytes_of_int 8 (Int64.unsigned i) =
      bytes_of_int 4 (Int.unsigned (Int64.loword i)) ++
        bytes_of_int 4 (Int.unsigned (Int64.hiword i)) := by
  calc
    bytes_of_int 8 (Int64.unsigned i) =
        bytes_of_int (4 + 4)
          (Int64.unsigned
            (Int64.ofwords (Int64.hiword i) (Int64.loword i))) := by
      rw [Int64.ofwords_recompose]
    _ = bytes_of_int 4 (Int.unsigned (Int64.loword i)) ++
        bytes_of_int 4 (Int.unsigned (Int64.hiword i)) := by
      rw [Int64.ofwords_add']
      rw [_root_.Int.add_comm]
      exact bytes_of_int_append 4 (Int.unsigned (Int64.hiword i)) 4
        (Int.unsigned (Int64.loword i)) (Int.unsigned_range _)

@[rocq_alias encode_val_int64]
theorem encode_val_int64 (v : val) (PTR32 : Archi.ptr64 = false) :
    encode_val Mint64 v =
      encode_val Mint32
          (if Archi.big_endian then Val.hiword v else Val.loword v) ++
        encode_val Mint32
          (if Archi.big_endian then Val.loword v else Val.hiword v) := by
  cases v with
  | Vlong n =>
      cases HBE : Archi.big_endian with
      | false =>
          unfold Val.loword Val.hiword encode_val inj_bytes encode_int
            rev_if_be
          simp only [HBE, Bool.false_eq_true, if_false, List.map_append]
          rw [bytes_of_int64]
          rw [List.map_append]
      | true =>
          unfold Val.loword Val.hiword encode_val inj_bytes encode_int
            rev_if_be
          simp only [HBE, if_true, List.map_append]
          rw [bytes_of_int64, List.reverse_append]
          rw [List.map_append]
  | Vptr b ofs =>
      cases HBE : Archi.big_endian <;>
        simp [encode_val, Val.loword, Val.hiword, size_chunk_nat, size_chunk,
          PTR32, HBE]
  | Vundef =>
      cases HBE : Archi.big_endian <;>
        simp [encode_val, Val.loword, Val.hiword, size_chunk_nat, size_chunk, HBE]
  | Vint n =>
      cases HBE : Archi.big_endian <;>
        simp [encode_val, Val.loword, Val.hiword, size_chunk_nat, size_chunk, HBE]
  | Vfloat f =>
      cases HBE : Archi.big_endian <;>
        simp [encode_val, Val.loword, Val.hiword, size_chunk_nat, size_chunk, HBE]
  | Vsingle f =>
      cases HBE : Archi.big_endian <;>
        simp [encode_val, Val.loword, Val.hiword, size_chunk_nat, size_chunk, HBE]

end ClightPlus
