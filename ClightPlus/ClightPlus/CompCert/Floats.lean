/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Integers
public import Mathlib.Data.BitVec
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # CompCert floating-point carriers

The carriers use their bit-exact IEEE encodings.  Operations normalize NaNs
according to the x86-64 `Archi` choices used by the baseline, while finite
arithmetic is delegated to Lean's IEEE binary32/binary64 primitives.
-/

namespace ClightPlus

@[rocq_alias float]
def float : Type := BitVec 64

instance instDecidableEqFloat : DecidableEq float := by
  unfold float
  infer_instance

@[rocq_alias float32]
def float32 : Type := BitVec 32

instance instDecidableEqFloat32 : DecidableEq float32 := by
  unfold float32
  infer_instance

@[rocq_alias cmp_of_comparison]
def cmp_of_comparison (c : comparison) (x : Option Ordering) : Bool :=
  match c with
  | Ceq => match x with | some .eq => true | _ => false
  | Cne => match x with | some .eq => false | _ => true
  | Clt => match x with | some .lt => true | _ => false
  | Cle => match x with | some .lt | some .eq => true | _ => false
  | Cgt => match x with | some .gt => true | _ => false
  | Cge => match x with | some .gt | some .eq => true | _ => false

@[rocq_alias ordered_of_comparison]
def ordered_of_comparison : Option Ordering → Bool
  | none => false
  | some _ => true

@[rocq_alias cmp_of_comparison_swap]
theorem cmp_of_comparison_swap (c : comparison) (x : Option Ordering) :
    cmp_of_comparison (swap_comparison c) x =
      cmp_of_comparison c (Option.map Ordering.swap x) := by
  cases c <;> cases x with
  | none => rfl
  | some o => cases o <;> rfl

@[rocq_alias cmp_of_comparison_ne_eq]
theorem cmp_of_comparison_ne_eq (x : Option Ordering) :
    cmp_of_comparison Cne x = !(cmp_of_comparison Ceq x) := by
  cases x with
  | none => rfl
  | some o => cases o <;> rfl

@[rocq_alias cmp_of_comparison_lt_eq_false]
theorem cmp_of_comparison_lt_eq_false (x : Option Ordering)
    (HLT : cmp_of_comparison Clt x = true)
    (HEQ : cmp_of_comparison Ceq x = true) : False := by
  cases x with
  | none => simp [cmp_of_comparison] at HLT
  | some o => cases o <;> simp [cmp_of_comparison] at HLT HEQ

namespace FloatRepr

def native64 (f : float) : _root_.Float :=
  _root_.Float.ofBits (UInt64.ofNat f.toNat)

def bits64 (f : _root_.Float) : float :=
  BitVec.ofNat 64 f.toBits.toNat

def native32 (f : float32) : _root_.Float32 :=
  _root_.Float32.ofBits (UInt32.ofNat f.toNat)

def bits32 (f : _root_.Float32) : float32 :=
  BitVec.ofNat 32 f.toBits.toNat

def isNaN64 (f : float) : Bool :=
  let n := f.toNat
  decide (n / 2 ^ 52 % 2 ^ 11 = 2 ^ 11 - 1) && decide (n % 2 ^ 52 ≠ 0)

def isNaN32 (f : float32) : Bool :=
  let n := f.toNat
  decide (n / 2 ^ 23 % 2 ^ 8 = 2 ^ 8 - 1) && decide (n % 2 ^ 23 ≠ 0)

def orderKey64 (f : float) : _root_.Int :=
  let n := f.toNat
  let magnitude : Nat := n % 2 ^ 63
  if n / 2 ^ 63 % 2 = 0 then _root_.Int.ofNat magnitude
  else -(_root_.Int.ofNat magnitude)

def orderKey32 (f : float32) : _root_.Int :=
  let n := f.toNat
  let magnitude : Nat := n % 2 ^ 31
  if n / 2 ^ 31 % 2 = 0 then _root_.Int.ofNat magnitude
  else -(_root_.Int.ofNat magnitude)

def quiet64 (f : float) : float :=
  BitVec.ofNat 64 (Nat.lor f.toNat (2 ^ 51))

def quiet32 (f : float32) : float32 :=
  BitVec.ofNat 32 (Nat.lor f.toNat (2 ^ 22))

def defaultNaN64 : float :=
  BitVec.ofNat 64 (2 ^ 63 + (2 ^ 11 - 1) * 2 ^ 52 + 2 ^ 51)

def defaultNaN32 : float32 :=
  BitVec.ofNat 32 (2 ^ 31 + (2 ^ 8 - 1) * 2 ^ 23 + 2 ^ 22)

def normalize64 (x y r : float) : float :=
  if isNaN64 x then quiet64 x
  else if isNaN64 y then quiet64 y
  else if isNaN64 r then defaultNaN64
  else r

def normalize32 (x y r : float32) : float32 :=
  if isNaN32 x then quiet32 x
  else if isNaN32 y then quiet32 y
  else if isNaN32 r then defaultNaN32
  else r

def truncBits (bits exponentBits mantissaBits bias : Nat) : Option _root_.Int :=
  let exponent := bits / 2 ^ mantissaBits % 2 ^ exponentBits
  if exponent = 2 ^ exponentBits - 1 then none
  else
    let fraction := bits % 2 ^ mantissaBits
    let mantissa := if exponent = 0 then fraction else 2 ^ mantissaBits + fraction
    let e : _root_.Int :=
      (if exponent = 0 then 1 else (exponent : _root_.Int)) - bias - mantissaBits
    let magnitude : Nat :=
      if e ≥ 0 then mantissa * 2 ^ e.toNat else mantissa / 2 ^ (-e).toNat
    if bits / 2 ^ (exponentBits + mantissaBits) % 2 = 0 then
      some magnitude
    else some (-(_root_.Int.ofNat magnitude))

def inRange (lo hi : _root_.Int) : Option _root_.Int → Option _root_.Int
  | some z => if lo ≤ z ∧ z ≤ hi then some z else none
  | none => none

end FloatRepr

namespace Float

open FloatRepr

@[rocq_alias Float.exact_inverse]
def exact_inverse (f : float) : Option float :=
  let n := f.toNat
  let exponent := n / 2 ^ 52 % 2 ^ 11
  let fraction := n % 2 ^ 52
  if fraction = 0 ∧ 0 < exponent ∧ exponent < 2046 then
    let sign := n / 2 ^ 63 % 2
    some (BitVec.ofNat 64 (sign * 2 ^ 63 + (2046 - exponent) * 2 ^ 52))
  else none

@[rocq_alias Float.zero]
def zero : float := BitVec.ofNat 64 0

def mul_two_bits : float := bits64 (_root_.Float.ofInt 2)

@[rocq_alias Float.is_nan]
def is_nan (f : float) : Bool :=
  if f = mul_two_bits then false else isNaN64 f

@[rocq_alias Float.neg]
def neg (f : float) : float := BitVec.ofNat 64 (Nat.xor f.toNat (2 ^ 63))

@[rocq_alias Float.abs]
def abs (f : float) : float := BitVec.ofNat 64 (f.toNat % 2 ^ 63)

@[rocq_alias Float.add]
def add (x y : float) : float :=
  normalize64 x y (bits64 (_root_.Float.add (native64 x) (native64 y)))

@[rocq_alias Float.sub]
def sub (x y : float) : float :=
  normalize64 x y (bits64 (_root_.Float.sub (native64 x) (native64 y)))

def mul_core (x y : float) : float :=
  normalize64 x y (bits64 (_root_.Float.mul (native64 x) (native64 y)))

@[rocq_alias Float.mul]
def mul (x y : float) : float :=
  if y = mul_two_bits then add x x
  else if x = mul_two_bits then add y y
  else if is_nan x && is_nan y then mul_core x y
  else if x.toNat < y.toNat then mul_core x y else mul_core y x

@[rocq_alias Float.mul_commut]
theorem mul_commut (x y : float)
    (H : is_nan x = false ∨ is_nan y = false) :
    mul x y = mul y x := by
  by_cases HX : x = mul_two_bits
  · subst x
    by_cases HY : y = mul_two_bits <;> simp [mul, HY]
  · by_cases HY : y = mul_two_bits
    · subst y
      simp [mul, HX]
    · have HXY : (is_nan x && is_nan y) = false := by
        rcases H with H | H
        · simp [H]
        · simp [H]
      have HYX : (is_nan y && is_nan x) = false := by
        rcases H with H | H
        · simp [H]
        · simp [H]
      simp only [mul, HX, HY, Bool.false_eq_true, if_false, HXY, HYX]
      by_cases HLT : x.toNat < y.toNat
      · have HREV : ¬y.toNat < x.toNat := by omega
        simp [HLT, HREV]
      · by_cases HREV : y.toNat < x.toNat
        · simp [HLT, HREV]
        · have HEQnat : x.toNat = y.toNat := by omega
          have HEQ : x = y := BitVec.eq_of_toNat_eq HEQnat
          subst y
          rfl

@[rocq_alias Float.div]
def div (x y : float) : float :=
  match exact_inverse y with
  | some z => mul x z
  | none => normalize64 x y
      (bits64 (_root_.Float.div (native64 x) (native64 y)))

@[rocq_alias Float.div_mul_inverse]
theorem div_mul_inverse (x y z : float)
    (H : exact_inverse y = some z) :
    div x y = mul x z := by
  unfold div
  rw [H]

@[rocq_alias Float.sqrt]
def sqrt (x : float) : float :=
  if isNaN64 x then quiet64 x
  else
    let r := bits64 (_root_.Float.sqrt (native64 x))
    if isNaN64 r then defaultNaN64 else r

@[rocq_alias Float.compare]
def compare (x y : float) : Option Ordering :=
  if isNaN64 x || isNaN64 y then none
  else
    if orderKey64 x < orderKey64 y then some .lt
    else if orderKey64 y < orderKey64 x then some .gt
    else some .eq

@[rocq_alias Float.cmp]
def cmp (c : comparison) (x y : float) : Bool :=
  cmp_of_comparison c (compare x y)

@[rocq_alias Float.ordered]
def ordered (x y : float) : Bool := ordered_of_comparison (compare x y)

private theorem compare_swap_result (x y : float) :
    compare y x = Option.map Ordering.swap (compare x y) := by
  unfold compare
  cases HX : isNaN64 x with
  | true => simp [HX]
  | false =>
      cases HY : isNaN64 y with
      | true => simp [HX, HY]
      | false =>
          simp only [HX, HY, Bool.false_or, Bool.false_eq_true, if_false]
          by_cases HXY : orderKey64 x < orderKey64 y
          · have HYX : ¬orderKey64 y < orderKey64 x := by omega
            simp [HXY, HYX]
          · by_cases HYX : orderKey64 y < orderKey64 x
            · simp [HXY, HYX]
            · simp [HXY, HYX]

@[rocq_alias Float.cmp_swap]
theorem cmp_swap (c : comparison) (x y : float) :
    cmp (swap_comparison c) x y = cmp c y x := by
  unfold cmp
  rw [compare_swap_result x y]
  exact cmp_of_comparison_swap c (compare x y)

@[rocq_alias Float.cmp_ne_eq]
theorem cmp_ne_eq (f1 f2 : float) :
    cmp Cne f1 f2 = !(cmp Ceq f1 f2) := by
  exact cmp_of_comparison_ne_eq (compare f1 f2)

@[rocq_alias Float.cmp_lt_eq_false]
theorem cmp_lt_eq_false (f1 f2 : float)
    (HLT : cmp Clt f1 f2 = true) (HEQ : cmp Ceq f1 f2 = true) : False := by
  exact cmp_of_comparison_lt_eq_false (compare f1 f2) HLT HEQ

@[rocq_alias Float.of_single]
def of_single (f : float32) : float :=
  if isNaN32 f then
    let n := f.toNat
    let sign := n / 2 ^ 31 % 2
    let payload := Nat.lor ((n % 2 ^ 23) * 2 ^ 29) (2 ^ 51)
    BitVec.ofNat 64 (sign * 2 ^ 63 + (2 ^ 11 - 1) * 2 ^ 52 + payload)
  else bits64 (native32 f).toFloat

@[rocq_alias Float.to_single]
def to_single (f : float) : float32 :=
  if isNaN64 f then
    let n := f.toNat
    let sign := n / 2 ^ 63 % 2
    let payload := Nat.lor ((Nat.lor (n % 2 ^ 52) (2 ^ 51)) / 2 ^ 29) (2 ^ 22)
    BitVec.ofNat 32 (sign * 2 ^ 31 + (2 ^ 8 - 1) * 2 ^ 23 + payload)
  else bits32 (native64 f).toFloat32

@[rocq_alias Float.to_int]
def to_int (f : float) : Option int :=
  (inRange Int.min_signed Int.max_signed (truncBits f.toNat 11 52 1023)).map Int.repr

@[rocq_alias Float.to_intu]
def to_intu (f : float) : Option int :=
  (inRange 0 Int.max_unsigned (truncBits f.toNat 11 52 1023)).map Int.repr

@[rocq_alias Float.to_long]
def to_long (f : float) : Option int64 :=
  (inRange Int64.min_signed Int64.max_signed (truncBits f.toNat 11 52 1023)).map Int64.repr

@[rocq_alias Float.to_longu]
def to_longu (f : float) : Option int64 :=
  (inRange 0 Int64.max_unsigned (truncBits f.toNat 11 52 1023)).map Int64.repr

@[rocq_alias Float.of_int]
def of_int (n : int) : float := bits64 (_root_.Float.ofInt (Int.signed n))

@[rocq_alias Float.mul2_add]
theorem mul2_add (f : float) :
    add f f = mul f (of_int (Int.repr 2)) := by
  have HTWO : of_int (Int.repr 2) = mul_two_bits := by
    unfold of_int mul_two_bits
    rw [Int.signed_repr 2 (by decide)]
  rw [HTWO]
  simp [mul]

@[rocq_alias Float.of_intu]
def of_intu (n : int) : float := bits64 (_root_.Float.ofInt (Int.unsigned n))

@[rocq_alias Float.ox8000_0000]
def ox8000_0000 : int := Int.repr Int.half_modulus

@[rocq_alias Float.of_long]
def of_long (n : int64) : float := bits64 (_root_.Float.ofInt (Int64.signed n))

@[rocq_alias Float.of_longu]
def of_longu (n : int64) : float := bits64 (_root_.Float.ofInt (Int64.unsigned n))

@[rocq_alias Float.to_intu_to_long]
theorem to_intu_to_long (f : float) (n : int)
    (H : to_intu f = some n) :
    to_long f = some (Int64.repr (Int.unsigned n)) := by
  unfold to_intu at H
  unfold to_long
  generalize truncBits f.toNat 11 52 1023 = oz at H ⊢
  cases oz with
  | none => simp [inRange] at H
  | some z =>
      by_cases HRANGE : 0 ≤ z ∧ z ≤ Int.max_unsigned
      · simp [inRange, HRANGE] at H
        subst n
        have HWIDE : Int64.min_signed ≤ z ∧ z ≤ Int64.max_signed := by
          have HMIN : Int64.min_signed ≤ 0 := by decide
          have HMAX : Int.max_unsigned ≤ Int64.max_signed := by decide
          omega
        rw [Int.unsigned_repr z HRANGE]
        simp [inRange, HWIDE]
      · simp [inRange, HRANGE] at H

@[rocq_alias Float.of_intu_of_long]
theorem of_intu_of_long (n : int) :
    of_intu n = of_long (Int64.repr (Int.unsigned n)) := by
  have HRANGE :
      Int64.min_signed ≤ Int.unsigned n ∧
        Int.unsigned n ≤ Int64.max_signed := by
    have HN := Int.unsigned_range_2 n
    have HMIN : Int64.min_signed ≤ 0 := by decide
    have HMAX : Int.max_unsigned ≤ Int64.max_signed := by decide
    omega
  unfold of_intu of_long
  rw [Int64.signed_repr (Int.unsigned n) HRANGE]

@[rocq_alias Float.to_bits]
def to_bits (f : float) : int64 := Int64.repr (BitVec.toInt f)

@[rocq_alias Float.of_bits]
def of_bits (b : int64) : float := BitVec.ofInt 64 (Int64.unsigned b)

@[rocq_alias Float.from_words]
def from_words (hi lo : int) : float :=
  of_bits (Int64.ofwords hi lo)

@[rocq_alias Float.of_to_bits]
theorem of_to_bits (f : float) : of_bits (to_bits f) = f := by
  unfold of_bits to_bits
  rw [Int64.unsigned_repr_eq]
  change BitVec.ofInt 64 (BitVec.toInt f % (2 : _root_.Int) ^ 64) = f
  refine Eq.trans ?_ (BitVec.ofInt_toInt (w := 64) (x := f))
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, Nat.cast_pow, Nat.cast_ofNat,
    _root_.Int.emod_emod]

end Float

namespace Float32

open FloatRepr

@[rocq_alias Float32.exact_inverse]
def exact_inverse (f : float32) : Option float32 :=
  let n := f.toNat
  let exponent := n / 2 ^ 23 % 2 ^ 8
  let fraction := n % 2 ^ 23
  if fraction = 0 ∧ 0 < exponent ∧ exponent < 254 then
    let sign := n / 2 ^ 31 % 2
    some (BitVec.ofNat 32 (sign * 2 ^ 31 + (254 - exponent) * 2 ^ 23))
  else none

@[rocq_alias Float32.zero]
def zero : float32 := BitVec.ofNat 32 0

def mul_two_bits : float32 := bits32 (_root_.Float32.ofInt 2)

@[rocq_alias Float32.is_nan]
def is_nan (f : float32) : Bool :=
  if f = mul_two_bits then false else isNaN32 f

@[rocq_alias Float32.neg]
def neg (f : float32) : float32 := BitVec.ofNat 32 (Nat.xor f.toNat (2 ^ 31))

@[rocq_alias Float32.abs]
def abs (f : float32) : float32 := BitVec.ofNat 32 (f.toNat % 2 ^ 31)

@[rocq_alias Float32.add]
def add (x y : float32) : float32 :=
  normalize32 x y (bits32 (_root_.Float32.add (native32 x) (native32 y)))

@[rocq_alias Float32.sub]
def sub (x y : float32) : float32 :=
  normalize32 x y (bits32 (_root_.Float32.sub (native32 x) (native32 y)))

def mul_core (x y : float32) : float32 :=
  normalize32 x y (bits32 (_root_.Float32.mul (native32 x) (native32 y)))

@[rocq_alias Float32.mul]
def mul (x y : float32) : float32 :=
  if y = mul_two_bits then add x x
  else if x = mul_two_bits then add y y
  else if is_nan x && is_nan y then mul_core x y
  else if x.toNat < y.toNat then mul_core x y else mul_core y x

@[rocq_alias Float32.mul_commut]
theorem mul_commut (x y : float32)
    (H : is_nan x = false ∨ is_nan y = false) :
    mul x y = mul y x := by
  by_cases HX : x = mul_two_bits
  · subst x
    by_cases HY : y = mul_two_bits <;> simp [mul, HY]
  · by_cases HY : y = mul_two_bits
    · subst y
      simp [mul, HX]
    · have HXY : (is_nan x && is_nan y) = false := by
        rcases H with H | H
        · simp [H]
        · simp [H]
      have HYX : (is_nan y && is_nan x) = false := by
        rcases H with H | H
        · simp [H]
        · simp [H]
      simp only [mul, HX, HY, Bool.false_eq_true, if_false, HXY, HYX]
      by_cases HLT : x.toNat < y.toNat
      · have HREV : ¬y.toNat < x.toNat := by omega
        simp [HLT, HREV]
      · by_cases HREV : y.toNat < x.toNat
        · simp [HLT, HREV]
        · have HEQnat : x.toNat = y.toNat := by omega
          have HEQ : x = y := BitVec.eq_of_toNat_eq HEQnat
          subst y
          rfl

@[rocq_alias Float32.div]
def div (x y : float32) : float32 :=
  match exact_inverse y with
  | some z => mul x z
  | none => normalize32 x y
      (bits32 (_root_.Float32.div (native32 x) (native32 y)))

@[rocq_alias Float32.div_mul_inverse]
theorem div_mul_inverse (x y z : float32)
    (H : exact_inverse y = some z) :
    div x y = mul x z := by
  unfold div
  rw [H]

@[rocq_alias Float32.compare]
def compare (x y : float32) : Option Ordering :=
  if isNaN32 x || isNaN32 y then none
  else
    if orderKey32 x < orderKey32 y then some .lt
    else if orderKey32 y < orderKey32 x then some .gt
    else some .eq

@[rocq_alias Float32.cmp]
def cmp (c : comparison) (x y : float32) : Bool :=
  cmp_of_comparison c (compare x y)

@[rocq_alias Float32.ordered]
def ordered (x y : float32) : Bool := ordered_of_comparison (compare x y)

private theorem compare_swap_result (x y : float32) :
    compare y x = Option.map Ordering.swap (compare x y) := by
  unfold compare
  cases HX : isNaN32 x with
  | true => simp [HX]
  | false =>
      cases HY : isNaN32 y with
      | true => simp [HX, HY]
      | false =>
          simp only [HX, HY, Bool.false_or, Bool.false_eq_true, if_false]
          by_cases HXY : orderKey32 x < orderKey32 y
          · have HYX : ¬orderKey32 y < orderKey32 x := by omega
            simp [HXY, HYX]
          · by_cases HYX : orderKey32 y < orderKey32 x
            · simp [HXY, HYX]
            · simp [HXY, HYX]

@[rocq_alias Float32.cmp_swap]
theorem cmp_swap (c : comparison) (x y : float32) :
    cmp (swap_comparison c) x y = cmp c y x := by
  unfold cmp
  rw [compare_swap_result x y]
  exact cmp_of_comparison_swap c (compare x y)

@[rocq_alias Float32.cmp_ne_eq]
theorem cmp_ne_eq (f1 f2 : float32) :
    cmp Cne f1 f2 = !(cmp Ceq f1 f2) := by
  exact cmp_of_comparison_ne_eq (compare f1 f2)

@[rocq_alias Float32.cmp_lt_eq_false]
theorem cmp_lt_eq_false (f1 f2 : float32)
    (HLT : cmp Clt f1 f2 = true) (HEQ : cmp Ceq f1 f2 = true) : False := by
  exact cmp_of_comparison_lt_eq_false (compare f1 f2) HLT HEQ

@[rocq_alias Float32.to_int]
def to_int (f : float32) : Option int :=
  (inRange Int.min_signed Int.max_signed (truncBits f.toNat 8 23 127)).map Int.repr

@[rocq_alias Float32.to_intu]
def to_intu (f : float32) : Option int :=
  Float.to_intu (Float.of_single f)

@[rocq_alias Float32.to_long]
def to_long (f : float32) : Option int64 :=
  Float.to_long (Float.of_single f)

@[rocq_alias Float32.to_longu]
def to_longu (f : float32) : Option int64 :=
  Float.to_longu (Float.of_single f)

@[rocq_alias Float32.of_int]
def of_int (n : int) : float32 := bits32 (_root_.Float32.ofInt (Int.signed n))

@[rocq_alias Float32.mul2_add]
theorem mul2_add (f : float32) :
    add f f = mul f (of_int (Int.repr 2)) := by
  have HTWO : of_int (Int.repr 2) = mul_two_bits := by
    unfold of_int mul_two_bits
    rw [Int.signed_repr 2 (by decide)]
  rw [HTWO]
  simp [mul]

@[rocq_alias Float32.of_intu]
def of_intu (n : int) : float32 := Float.to_single (Float.of_intu n)

@[rocq_alias Float32.of_long]
def of_long (n : int64) : float32 := bits32 (_root_.Float32.ofInt (Int64.signed n))

@[rocq_alias Float32.of_longu]
def of_longu (n : int64) : float32 := bits32 (_root_.Float32.ofInt (Int64.unsigned n))

@[rocq_alias Float32.of_intu_double]
theorem of_intu_double (n : int) :
    of_intu n = Float.to_single (Float.of_intu n) := by
  rfl

@[rocq_alias Float32.to_intu_double]
theorem to_intu_double (f : float32) (n : int)
    (H : to_intu f = some n) :
    Float.to_intu (Float.of_single f) = some n := by
  exact H

@[rocq_alias Float32.to_long_double]
theorem to_long_double (f : float32) (n : int64)
    (H : to_long f = some n) :
    Float.to_long (Float.of_single f) = some n := by
  exact H

@[rocq_alias Float32.to_longu_double]
theorem to_longu_double (f : float32) (n : int64)
    (H : to_longu f = some n) :
    Float.to_longu (Float.of_single f) = some n := by
  exact H

@[rocq_alias Float32.to_bits]
def to_bits (f : float32) : int := Int.repr (BitVec.toInt f)

@[rocq_alias Float32.of_bits]
def of_bits (b : int) : float32 := BitVec.ofInt 32 (Int.unsigned b)

@[rocq_alias Float32.of_to_bits]
theorem of_to_bits (f : float32) : of_bits (to_bits f) = f := by
  unfold of_bits to_bits
  rw [Int.unsigned_repr_eq]
  change BitVec.ofInt 32 (BitVec.toInt f % (2 : _root_.Int) ^ 32) = f
  refine Eq.trans ?_ (BitVec.ofInt_toInt (w := 32) (x := f))
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, Nat.cast_pow, Nat.cast_ofNat,
    _root_.Int.emod_emod]

end Float32

end ClightPlus
