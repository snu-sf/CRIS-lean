/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Archi
public import ClightPlus.CompCert.Coqlib
public import ClightPlus.CompCert.Zbits
public import Mathlib.Data.Int.Bitwise
public import Mathlib.Data.Int.ModEq
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # CompCert integer carriers

Dependency slice of `CompCert-intptr/lib/Integers.v`. The public word carriers
retain the Coq record invariant; operations and theorems will be added as their
first consumers are ported.
-/

namespace ClightPlus

@[rocq_alias comparison]
inductive comparison : Type where
  | Ceq
  | Cne
  | Clt
  | Cle
  | Cgt
  | Cge
  deriving DecidableEq, Repr

export comparison (Ceq Cne Clt Cle Cgt Cge)

@[rocq_alias negate_comparison]
def negate_comparison : comparison → comparison
  | Ceq => Cne
  | Cne => Ceq
  | Clt => Cge
  | Cle => Cgt
  | Cgt => Cle
  | Cge => Clt

@[rocq_alias swap_comparison]
def swap_comparison : comparison → comparison
  | Ceq => Ceq
  | Cne => Cne
  | Clt => Cgt
  | Cle => Cge
  | Cgt => Clt
  | Cge => Cle

/-- Lean implementation carrier shared by CompCert's instantiated word modules. -/
structure word (wordsize : Nat) : Type where
  intval : _root_.Int
  intrange : -1 < intval ∧ intval < (2 : _root_.Int) ^ wordsize

theorem word_ext {wordsize : Nat} (x y : word wordsize)
    (H : x.intval = y.intval) : x = y := by
  cases x
  cases y
  simpa using H

instance instDecidableEqWord {wordsize : Nat} : DecidableEq (word wordsize) :=
  fun x y =>
    if H : x.intval = y.intval then isTrue (word_ext x y H)
    else isFalse (fun Hxy => H (congrArg word.intval Hxy))

def wordModulus (wordsize : Nat) : _root_.Int := (2 : _root_.Int) ^ wordsize

theorem wordModulus_pos (wordsize : Nat) : 0 < wordModulus wordsize :=
  _root_.Int.pow_pos (by decide)

def wordHalfModulus (wordsize : Nat) : _root_.Int := wordModulus wordsize / 2

def wordMaxUnsigned (wordsize : Nat) : _root_.Int := wordModulus wordsize - 1

def wordMaxSigned (wordsize : Nat) : _root_.Int := wordHalfModulus wordsize - 1

def wordMinSigned (wordsize : Nat) : _root_.Int := -wordHalfModulus wordsize

def wordUnsigned {wordsize : Nat} (n : word wordsize) : _root_.Int := n.intval

def wordSigned {wordsize : Nat} (n : word wordsize) : _root_.Int :=
  if n.intval < wordHalfModulus wordsize then n.intval
  else n.intval - wordModulus wordsize

def wordRepr (wordsize : Nat) (x : _root_.Int) : word wordsize where
  intval := x % wordModulus wordsize
  intrange := by
    have hmod := wordModulus_pos wordsize
    have hne : wordModulus wordsize ≠ 0 := by omega
    have hnonneg := _root_.Int.emod_nonneg x hne
    have hlt := _root_.Int.emod_lt_of_pos x hmod
    exact ⟨by omega, by simpa [wordModulus] using hlt⟩

def wordEq {wordsize : Nat} (x y : word wordsize) : Bool :=
  decide (x.intval = y.intval)

def wordLtu {wordsize : Nat} (x y : word wordsize) : Bool :=
  decide (x.intval < y.intval)

def wordLt {wordsize : Nat} (x y : word wordsize) : Bool :=
  decide (wordSigned x < wordSigned y)

def wordNeg {wordsize : Nat} (x : word wordsize) : word wordsize :=
  wordRepr wordsize (-x.intval)

def wordAdd {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  wordRepr wordsize (x.intval + y.intval)

def wordSub {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  wordRepr wordsize (x.intval - y.intval)

def wordMul {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  wordRepr wordsize (x.intval * y.intval)

def wordMulhu {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  wordRepr wordsize ((x.intval * y.intval) / wordModulus wordsize)

def wordMulhs {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  wordRepr wordsize ((wordSigned x * wordSigned y) / wordModulus wordsize)

def wordDivs {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  wordRepr wordsize (_root_.Int.tdiv (wordSigned x) (wordSigned y))

def wordMods {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  wordRepr wordsize (_root_.Int.tmod (wordSigned x) (wordSigned y))

def wordDivu {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  wordRepr wordsize (_root_.Int.ediv x.intval y.intval)

def wordModu {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  wordRepr wordsize (_root_.Int.emod x.intval y.intval)

def wordAnd {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  wordRepr wordsize (_root_.Int.land x.intval y.intval)

def wordOr {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  wordRepr wordsize (_root_.Int.lor x.intval y.intval)

def wordXor {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  wordRepr wordsize (_root_.Int.xor x.intval y.intval)

theorem wordAnd_assoc {bits : Nat} (x y z : word bits) :
    wordAnd (wordAnd x y) z = wordAnd x (wordAnd y z) := by
  apply word_ext
  unfold wordAnd
  simp only [wordRepr]
  have Hx := x.intrange
  have Hy := y.intrange
  have Hz := z.intrange
  cases hx : x.intval with
  | ofNat xn =>
      rw [hx] at Hx
      cases hy : y.intval with
      | ofNat yn =>
          rw [hy] at Hy
          cases hz : z.intval with
          | ofNat zn =>
              rw [hz] at Hz
              have Hxn : xn < 2 ^ bits :=
                _root_.Int.ofNat_lt.mp (by
                  simpa only [_root_.Int.natCast_pow] using! Hx.2)
              have Hyn : yn < 2 ^ bits :=
                _root_.Int.ofNat_lt.mp (by
                  simpa only [_root_.Int.natCast_pow] using! Hy.2)
              have Hzn : zn < 2 ^ bits :=
                _root_.Int.ofNat_lt.mp (by
                  simpa only [_root_.Int.natCast_pow] using! Hz.2)
              have Hxy := Nat.and_lt_two_pow xn Hyn
              have Hyz := Nat.and_lt_two_pow yn Hzn
              have HxyMod :
                  ((xn &&& yn : Nat) : _root_.Int) %
                      wordModulus bits = (xn &&& yn : Nat) := by
                apply _root_.Int.emod_eq_of_lt
                · omega
                · unfold wordModulus
                  exact_mod_cast Hxy
              have HyzMod :
                  ((yn &&& zn : Nat) : _root_.Int) %
                      wordModulus bits = (yn &&& zn : Nat) := by
                apply _root_.Int.emod_eq_of_lt
                · omega
                · unfold wordModulus
                  exact_mod_cast Hyz
              simp [_root_.Int.land, HxyMod, HyzMod, Nat.and_assoc]
          | negSucc zn =>
              rw [hz] at Hz
              omega
      | negSucc yn =>
          rw [hy] at Hy
          omega
  | negSucc xn =>
      rw [hx] at Hx
      omega

theorem wordOr_assoc {bits : Nat} (x y z : word bits) :
    wordOr (wordOr x y) z = wordOr x (wordOr y z) := by
  apply word_ext
  unfold wordOr
  simp only [wordRepr]
  have Hx := x.intrange
  have Hy := y.intrange
  have Hz := z.intrange
  cases hx : x.intval with
  | ofNat xn =>
      rw [hx] at Hx
      cases hy : y.intval with
      | ofNat yn =>
          rw [hy] at Hy
          cases hz : z.intval with
          | ofNat zn =>
              rw [hz] at Hz
              have Hxn : xn < 2 ^ bits :=
                _root_.Int.ofNat_lt.mp (by
                  simpa only [_root_.Int.natCast_pow] using! Hx.2)
              have Hyn : yn < 2 ^ bits :=
                _root_.Int.ofNat_lt.mp (by
                  simpa only [_root_.Int.natCast_pow] using! Hy.2)
              have Hzn : zn < 2 ^ bits :=
                _root_.Int.ofNat_lt.mp (by
                  simpa only [_root_.Int.natCast_pow] using! Hz.2)
              have Hxy := Nat.or_lt_two_pow Hxn Hyn
              have Hyz := Nat.or_lt_two_pow Hyn Hzn
              have HxyMod :
                  ((xn ||| yn : Nat) : _root_.Int) %
                      wordModulus bits = (xn ||| yn : Nat) := by
                apply _root_.Int.emod_eq_of_lt
                · omega
                · unfold wordModulus
                  exact_mod_cast Hxy
              have HyzMod :
                  ((yn ||| zn : Nat) : _root_.Int) %
                      wordModulus bits = (yn ||| zn : Nat) := by
                apply _root_.Int.emod_eq_of_lt
                · omega
                · unfold wordModulus
                  exact_mod_cast Hyz
              simp [_root_.Int.lor, HxyMod, HyzMod, Nat.or_assoc]
          | negSucc zn =>
              rw [hz] at Hz
              omega
      | negSucc yn =>
          rw [hy] at Hy
          omega
  | negSucc xn =>
      rw [hx] at Hx
      omega

theorem wordXor_assoc {bits : Nat} (x y z : word bits) :
    wordXor (wordXor x y) z = wordXor x (wordXor y z) := by
  apply word_ext
  unfold wordXor
  simp only [wordRepr]
  have Hx := x.intrange
  have Hy := y.intrange
  have Hz := z.intrange
  cases hx : x.intval with
  | ofNat xn =>
      rw [hx] at Hx
      cases hy : y.intval with
      | ofNat yn =>
          rw [hy] at Hy
          cases hz : z.intval with
          | ofNat zn =>
              rw [hz] at Hz
              have Hxn : xn < 2 ^ bits :=
                _root_.Int.ofNat_lt.mp (by
                  simpa only [_root_.Int.natCast_pow] using! Hx.2)
              have Hyn : yn < 2 ^ bits :=
                _root_.Int.ofNat_lt.mp (by
                  simpa only [_root_.Int.natCast_pow] using! Hy.2)
              have Hzn : zn < 2 ^ bits :=
                _root_.Int.ofNat_lt.mp (by
                  simpa only [_root_.Int.natCast_pow] using! Hz.2)
              have Hxy := Nat.xor_lt_two_pow Hxn Hyn
              have Hyz := Nat.xor_lt_two_pow Hyn Hzn
              have HxyMod :
                  ((xn ^^^ yn : Nat) : _root_.Int) %
                      wordModulus bits = (xn ^^^ yn : Nat) := by
                apply _root_.Int.emod_eq_of_lt
                · omega
                · unfold wordModulus
                  exact_mod_cast Hxy
              have HyzMod :
                  ((yn ^^^ zn : Nat) : _root_.Int) %
                      wordModulus bits = (yn ^^^ zn : Nat) := by
                apply _root_.Int.emod_eq_of_lt
                · omega
                · unfold wordModulus
                  exact_mod_cast Hyz
              simp [_root_.Int.xor, HxyMod, HyzMod, Nat.xor_assoc]
          | negSucc zn =>
              rw [hz] at Hz
              omega
      | negSucc yn =>
          rw [hy] at Hy
          omega
  | negSucc xn =>
      rw [hx] at Hx
      omega

def wordNot {wordsize : Nat} (x : word wordsize) : word wordsize :=
  wordXor x (wordRepr wordsize (-1))

def wordShl {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  wordRepr wordsize (_root_.Int.shiftLeft x.intval y.intval.toNat)

def wordShru {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  wordRepr wordsize (_root_.Int.shiftRight x.intval y.intval.toNat)

def wordShr {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  wordRepr wordsize (_root_.Int.shiftRight (wordSigned x) y.intval.toNat)

def wordRol {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  let n := y.intval % (wordsize : _root_.Int)
  wordRepr wordsize
    (_root_.Int.lor
      (_root_.Int.shiftLeft x.intval n.toNat)
      (_root_.Int.shiftRight x.intval ((wordsize : _root_.Int) - n).toNat))

def wordRor {wordsize : Nat} (x y : word wordsize) : word wordsize :=
  let n := y.intval % (wordsize : _root_.Int)
  wordRepr wordsize
    (_root_.Int.lor
      (_root_.Int.shiftRight x.intval n.toNat)
      (_root_.Int.shiftLeft x.intval ((wordsize : _root_.Int) - n).toNat))

def wordDivmodu2 {wordsize : Nat} (nhi nlo d : word wordsize) :
    Option (word wordsize × word wordsize) :=
  if d = wordRepr wordsize 0 then none
  else
    let n := nhi.intval * wordModulus wordsize + nlo.intval
    let q := n / d.intval
    let r := n % d.intval
    if decide (q ≤ wordMaxUnsigned wordsize) then
      some (wordRepr wordsize q, wordRepr wordsize r)
    else none

def wordDivmods2 {wordsize : Nat} (nhi nlo d : word wordsize) :
    Option (word wordsize × word wordsize) :=
  if d = wordRepr wordsize 0 then none
  else
    let n := wordSigned nhi * wordModulus wordsize + nlo.intval
    let q := _root_.Int.tdiv n (wordSigned d)
    let r := _root_.Int.tmod n (wordSigned d)
    if decide (wordMinSigned wordsize ≤ q) &&
        decide (q ≤ wordMaxSigned wordsize) then
      some (wordRepr wordsize q, wordRepr wordsize r)
    else none

def wordCmp {wordsize : Nat} (c : comparison) (x y : word wordsize) : Bool :=
  match c with
  | Ceq => wordEq x y
  | Cne => !(wordEq x y)
  | Clt => wordLt x y
  | Cle => !(wordLt y x)
  | Cgt => wordLt y x
  | Cge => !(wordLt x y)

def wordZeroExt {wordsize : Nat} (n : _root_.Int) (x : word wordsize) :
    word wordsize :=
  wordRepr wordsize (x.intval % ((2 : _root_.Int) ^ n.toNat))

def wordSignExt {wordsize : Nat} (n : _root_.Int) (x : word wordsize) :
    word wordsize :=
  if n ≤ 0 then wordRepr wordsize 0
  else
    let modulus := (2 : _root_.Int) ^ n.toNat
    let y := x.intval % modulus
    wordRepr wordsize (if y < modulus / 2 then y else y - modulus)

def wordCmpu {wordsize : Nat} (c : comparison) (x y : word wordsize) : Bool :=
  match c with
  | Ceq => wordEq x y
  | Cne => !(wordEq x y)
  | Clt => wordLtu x y
  | Cle => !(wordLtu y x)
  | Cgt => wordLtu y x
  | Cge => !(wordLtu x y)

namespace Int

@[irreducible, rocq_alias Wordsize_32.wordsize]
def wordsize : Nat := 32

@[rocq_alias Int.int]
abbrev int := word 32

@[match_pattern, rocq_alias Int.mkint]
abbrev mkint (intval : _root_.Int)
    (intrange : -1 < intval ∧ intval < (2 : _root_.Int) ^ 32) : int :=
  word.mk intval intrange

@[rocq_alias Int.intval]
def intval (n : int) : _root_.Int := n.intval

@[rocq_alias Int.zwordsize]
def zwordsize : _root_.Int := 32

@[rocq_alias Int.modulus]
def modulus : _root_.Int := wordModulus 32

@[rocq_alias Int.half_modulus]
def half_modulus : _root_.Int := wordHalfModulus 32

@[rocq_alias Int.max_unsigned]
def max_unsigned : _root_.Int := wordMaxUnsigned 32

@[rocq_alias Int.max_signed]
def max_signed : _root_.Int := wordMaxSigned 32

@[rocq_alias Int.min_signed]
def min_signed : _root_.Int := wordMinSigned 32

@[rocq_alias Int.modulus_power]
theorem modulus_power : modulus = two_p zwordsize := by
  decide

@[rocq_alias Int.modulus_pos]
theorem modulus_pos : 0 < modulus := by
  decide

@[rocq_alias Int.half_modulus_power]
theorem half_modulus_power : half_modulus = two_p (zwordsize - 1) := by
  decide

@[rocq_alias Int.half_modulus_pos]
theorem half_modulus_pos : 0 < half_modulus := by
  decide

@[rocq_alias Int.unsigned]
def unsigned (n : int) : _root_.Int := intval n

@[rocq_alias Int.signed]
def signed (n : int) : _root_.Int := wordSigned n

@[irreducible, rocq_alias Int.repr]
def repr (x : _root_.Int) : int := wordRepr 32 x

@[rocq_alias Int.zero]
def zero : int := repr 0

@[rocq_alias Int.one]
def one : int := repr 1

@[rocq_alias Int.mone]
def mone : int := repr (-1)

@[rocq_alias Int.eq]
def eq (x y : int) : Bool := wordEq x y

@[rocq_alias Int.lt]
def lt (x y : int) : Bool := wordLt x y

@[rocq_alias Int.ltu]
def ltu (x y : int) : Bool := wordLtu x y

@[rocq_alias Int.neg]
def neg (x : int) : int := wordNeg x

@[rocq_alias Int.add]
def add (x y : int) : int := wordAdd x y

@[rocq_alias Int.sub]
def sub (x y : int) : int := wordSub x y

@[rocq_alias Int.mul]
def mul (x y : int) : int := wordMul x y

@[rocq_alias Int.mulhu]
def mulhu (x y : int) : int := wordMulhu x y

@[rocq_alias Int.mulhs]
def mulhs (x y : int) : int := wordMulhs x y

@[rocq_alias Int.negative]
def negative (x : int) : int :=
  if lt x zero then one else zero

@[rocq_alias Int.sub_overflow]
def sub_overflow (x y bin : int) : int :=
  let s := signed x - signed y - signed bin
  if decide (min_signed ≤ s) && decide (s ≤ max_signed) then zero else one

@[rocq_alias Int.divs]
def divs (x y : int) : int := wordDivs x y

@[rocq_alias Int.mods]
def mods (x y : int) : int := wordMods x y

@[rocq_alias Int.divu]
def divu (x y : int) : int := wordDivu x y

@[rocq_alias Int.modu]
def modu (x y : int) : int := wordModu x y

@[rocq_alias Int.and]
def and (x y : int) : int := wordAnd x y

@[rocq_alias Int.or]
def or (x y : int) : int := wordOr x y

@[rocq_alias Int.xor]
def xor (x y : int) : int := wordXor x y

@[rocq_alias Int.and_commut]
theorem and_commut (x y : int) : and x y = and y x := by
  unfold and wordAnd
  congr 1
  cases x.intval <;> cases y.intval <;>
    simp [_root_.Int.land, Nat.and_comm, Nat.or_comm]

@[rocq_alias Int.and_assoc]
theorem and_assoc (x y z : int) :
    and (and x y) z = and x (and y z) :=
  wordAnd_assoc x y z

@[rocq_alias Int.and_zero]
theorem and_zero (x : int) : and x zero = zero := by
  have HR := x.intrange
  cases HX : x.intval with
  | ofNat n =>
      rw [HX] at HR
      apply word_ext
      simp [and, zero, wordAnd, repr, wordRepr, _root_.Int.land, HX]
  | negSucc n =>
      rw [HX] at HR
      omega

@[rocq_alias Int.and_mone]
theorem and_mone (x : int) : and x mone = x := by
  have HR := x.intrange
  cases HX : x.intval with
  | ofNat n =>
      rw [HX] at HR
      have HPOWI : (2 : _root_.Int) ^ 32 = 4294967296 := by decide
      rw [HPOWI] at HR
      have HNNUM : n < 4294967296 := _root_.Int.ofNat_lt.mp HR.2
      have HPOWN : (2 : Nat) ^ 32 = 4294967296 := by decide
      have HN : n < 2 ^ 32 := by
        rw [HPOWN]
        exact HNNUM
      have HMONE :
          (-1 : _root_.Int) % wordModulus 32 =
            ((2 ^ 32 - 1 : Nat) : _root_.Int) := by
        unfold wordModulus
        decide
      have HAND : n &&& (2 ^ 32 - 1) = n :=
        Nat.and_two_pow_sub_one_of_lt_two_pow HN
      apply word_ext
      simp only [and, mone, wordAnd, repr, wordRepr]
      rw [HMONE, HX]
      simp only [_root_.Int.land]
      rw [HAND]
      apply _root_.Int.emod_eq_of_lt (by omega)
      unfold wordModulus
      rw [HPOWI]
      exact HR.2
  | negSucc n =>
      rw [HX] at HR
      omega

@[rocq_alias Int.and_idem]
theorem and_idem (x : int) : and x x = x := by
  apply word_ext
  unfold and wordAnd
  have HR := x.intrange
  cases HX : x.intval with
  | ofNat n =>
      rw [HX] at HR
      simp only [_root_.Int.land, Nat.and_self, wordRepr]
      exact _root_.Int.emod_eq_of_lt (by omega) HR.2
  | negSucc n =>
      rw [HX] at HR
      omega

@[rocq_alias Int.or_commut]
theorem or_commut (x y : int) : or x y = or y x := by
  unfold or wordOr
  congr 1
  cases x.intval <;> cases y.intval <;>
    simp [_root_.Int.lor, Nat.or_comm, Nat.and_comm]

@[rocq_alias Int.or_assoc]
theorem or_assoc (x y z : int) :
    or (or x y) z = or x (or y z) :=
  wordOr_assoc x y z

@[rocq_alias Int.or_zero]
theorem or_zero (x : int) : or x zero = x := by
  have HR := x.intrange
  cases HX : x.intval with
  | ofNat n =>
      rw [HX] at HR
      apply word_ext
      simp [or, zero, wordOr, repr, wordRepr, _root_.Int.lor, HX]
      apply _root_.Int.emod_eq_of_lt (by omega)
      unfold wordModulus
      exact HR.2
  | negSucc n =>
      rw [HX] at HR
      omega

@[rocq_alias Int.or_mone]
theorem or_mone (x : int) : or x mone = mone := by
  have HR := x.intrange
  cases HX : x.intval with
  | ofNat n =>
      rw [HX] at HR
      have HPOWI : (2 : _root_.Int) ^ 32 = 4294967296 := by decide
      rw [HPOWI] at HR
      have HNNUM : n < 4294967296 := _root_.Int.ofNat_lt.mp HR.2
      have HPOWN : (2 : Nat) ^ 32 = 4294967296 := by decide
      have HN : n < 2 ^ 32 := by
        rw [HPOWN]
        exact HNNUM
      have HMONE :
          (-1 : _root_.Int) % wordModulus 32 =
            ((2 ^ 32 - 1 : Nat) : _root_.Int) := by
        unfold wordModulus
        decide
      have HOR : n ||| (2 ^ 32 - 1) = 2 ^ 32 - 1 := by
        apply Nat.eq_of_testBit_eq
        intro bit
        simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
        by_cases HBIT : bit < 32
        · simp [HBIT]
        · have HPOW : 2 ^ 32 ≤ 2 ^ bit :=
            Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
          have HNB : n < 2 ^ bit := lt_of_lt_of_le HN HPOW
          have HTEST : n.testBit bit = false :=
            Nat.testBit_lt_two_pow HNB
          simp [HBIT, HTEST]
      apply word_ext
      simp only [or, mone, wordOr, repr, wordRepr]
      rw [HMONE, HX]
      simp only [_root_.Int.lor]
      rw [HOR]
      exact _root_.Int.emod_eq_of_lt (by omega) (by
        unfold wordModulus
        rw [HPOWI]
        omega)
  | negSucc n =>
      rw [HX] at HR
      omega

@[rocq_alias Int.or_idem]
theorem or_idem (x : int) : or x x = x := by
  apply word_ext
  unfold or wordOr
  have HR := x.intrange
  cases HX : x.intval with
  | ofNat n =>
      rw [HX] at HR
      simp only [_root_.Int.lor, Nat.or_self, wordRepr]
      exact _root_.Int.emod_eq_of_lt (by omega) HR.2
  | negSucc n =>
      rw [HX] at HR
      omega

@[rocq_alias Int.xor_commut]
theorem xor_commut (x y : int) : xor x y = xor y x := by
  unfold xor wordXor
  congr 1
  cases x.intval <;> cases y.intval <;>
    simp [_root_.Int.xor, Nat.xor_comm]

@[rocq_alias Int.xor_assoc]
theorem xor_assoc (x y z : int) :
    xor (xor x y) z = xor x (xor y z) :=
  wordXor_assoc x y z

@[rocq_alias Int.xor_idem]
theorem xor_idem (x : int) : xor x x = zero := by
  apply word_ext
  unfold xor zero wordXor repr
  simp only [wordRepr]
  have HR := x.intrange
  cases HX : x.intval with
  | ofNat n => simp [_root_.Int.xor, Nat.xor_self]
  | negSucc n =>
      rw [HX] at HR
      omega

@[rocq_alias Int.xor_zero]
theorem xor_zero (x : int) : xor x zero = x := by
  apply word_ext
  simp only [xor, zero, wordXor, repr, wordRepr]
  have Hnonneg : 0 ≤ x.intval := by
    have H := x.intrange.1
    omega
  have Hlt := x.intrange.2
  cases h : x.intval with
  | ofNat n =>
      rw [h] at Hnonneg Hlt
      simp only [_root_.Int.xor, _root_.Int.zero_emod, Nat.xor_zero]
      exact _root_.Int.emod_eq_of_lt Hnonneg
        (by simpa [wordModulus] using Hlt)
  | negSucc n =>
      rw [h] at Hnonneg
      omega

@[rocq_alias Int.xor_zero_l]
theorem xor_zero_l (x : int) : xor zero x = x := by
  rw [xor_commut]
  exact xor_zero x

@[rocq_alias Int.not]
def not (x : int) : int := wordNot x

@[rocq_alias Int.shl]
def shl (x y : int) : int := wordShl x y

@[rocq_alias Int.shru]
def shru (x y : int) : int := wordShru x y

@[rocq_alias Int.shr]
def shr (x y : int) : int := wordShr x y

@[rocq_alias Int.rol]
def rol (x y : int) : int := wordRol x y

@[rocq_alias Int.shrx]
def shrx (x y : int) : int := divs x (shl one y)

@[rocq_alias Int.ror]
def ror (x y : int) : int := wordRor x y

@[rocq_alias Int.rolm]
def rolm (x a m : int) : int := and (rol x a) m

@[rocq_alias Int.iwordsize]
def iwordsize : int := repr zwordsize

@[rocq_alias Int.cmp]
def cmp (c : comparison) (x y : int) : Bool := wordCmp c x y

@[rocq_alias Int.zero_ext]
def zero_ext (n : _root_.Int) (x : int) : int := wordZeroExt n x

@[rocq_alias Int.sign_ext]
def sign_ext (n : _root_.Int) (x : int) : int := wordSignExt n x

@[rocq_alias Int.one_bits]
def one_bits (x : int) : List int :=
  (Z_one_bits wordsize (unsigned x) 0).map repr

@[rocq_alias Int.is_power2]
def is_power2 (x : int) : Option int :=
  (Z_is_power2 (unsigned x)).map repr

@[rocq_alias Int.cmpu]
def cmpu (c : comparison) (x y : int) : Bool := wordCmpu c x y

@[rocq_alias Int.negate_cmp]
theorem negate_cmp (c : comparison) (x y : int) :
    cmp (negate_comparison c) x y = !(cmp c x y) := by
  cases c <;> simp [cmp, wordCmp, negate_comparison]

@[rocq_alias Int.negate_cmpu]
theorem negate_cmpu (c : comparison) (x y : int) :
    cmpu (negate_comparison c) x y = !(cmpu c x y) := by
  cases c <;> simp [cmpu, wordCmpu, negate_comparison]

@[rocq_alias Int.swap_cmp]
theorem swap_cmp (c : comparison) (x y : int) :
    cmp (swap_comparison c) x y = cmp c y x := by
  cases c <;> simp [cmp, wordCmp, swap_comparison, wordEq, eq_comm]

@[rocq_alias Int.swap_cmpu]
theorem swap_cmpu (c : comparison) (x y : int) :
    cmpu (swap_comparison c) x y = cmpu c y x := by
  cases c <;> simp [cmpu, wordCmpu, swap_comparison, wordEq, eq_comm]

@[rocq_alias Int.divmodu2]
def divmodu2 (nhi nlo d : int) : Option (int × int) :=
  wordDivmodu2 nhi nlo d

@[rocq_alias Int.divmods2]
def divmods2 (nhi nlo d : int) : Option (int × int) :=
  wordDivmods2 nhi nlo d

@[rocq_alias Int.unsigned_range]
theorem unsigned_range (i : int) :
    0 ≤ unsigned i ∧ unsigned i < modulus := by
  constructor
  · have H := i.intrange.1
    simp only [unsigned, intval] at *
    omega
  · simpa only [unsigned, intval, modulus, wordModulus] using
      i.intrange.2

@[rocq_alias Int.unsigned_range_2]
theorem unsigned_range_2 (i : int) :
    0 ≤ unsigned i ∧ unsigned i ≤ max_unsigned := by
  have H := unsigned_range i
  constructor
  · exact H.1
  · unfold max_unsigned wordMaxUnsigned modulus at *
    omega

@[rocq_alias Int.divmodu2_divu_modu]
theorem divmodu2_divu_modu (n d : int) (H : d ≠ zero) :
    divmodu2 zero n d = some (divu n d, modu n d) := by
  unfold divmodu2 wordDivmodu2
  have HD : d ≠ wordRepr 32 0 := by
    simpa [zero, repr] using H
  rw [if_neg HD]
  have HZERO : zero.intval = 0 := by
    simp [zero, repr, wordRepr, wordModulus]
  simp only [HZERO, _root_.Int.zero_mul, _root_.Int.zero_add]
  have HQ : n.intval / d.intval ≤ wordMaxUnsigned 32 := by
    have HDIV := _root_.Int.ediv_le_self d.intval n.intrange.1
    have HMAX : n.intval ≤ wordMaxUnsigned 32 := (unsigned_range_2 n).2
    exact le_trans HDIV HMAX
  rw [if_pos (by simpa using HQ)]
  rfl

@[rocq_alias Int.unsigned_repr]
theorem unsigned_repr (z : _root_.Int)
    (H : 0 ≤ z ∧ z ≤ max_unsigned) : unsigned (repr z) = z := by
  have Hlt : z < modulus := by
    unfold max_unsigned wordMaxUnsigned at H
    unfold modulus
    omega
  simp only [unsigned, intval, repr, wordRepr]
  exact _root_.Int.emod_eq_of_lt H.1 Hlt

@[rocq_alias Int.ltu_inv]
theorem ltu_inv (x y : int) (H : ltu x y = true) :
    0 ≤ unsigned x ∧ unsigned x < unsigned y := by
  constructor
  · exact (unsigned_range x).1
  · unfold ltu wordLtu at H
    exact of_decide_eq_true H

@[rocq_alias Int.unsigned_repr_eq]
theorem unsigned_repr_eq (z : _root_.Int) :
    unsigned (repr z) = z % modulus := by
  unfold unsigned intval repr modulus wordRepr wordModulus
  rfl

@[rocq_alias Int.signed_repr_eq]
theorem signed_repr_eq (z : _root_.Int) :
    signed (repr z) =
      if z % modulus < half_modulus then z % modulus
      else z % modulus - modulus := by
  change (if unsigned (repr z) < half_modulus then unsigned (repr z)
    else unsigned (repr z) - modulus) = _
  rw [unsigned_repr_eq]

@[rocq_alias Int.min_signed_neg]
theorem min_signed_neg : min_signed < 0 := by decide

@[rocq_alias Int.signed_range]
theorem signed_range (i : int) : min_signed ≤ signed i ∧ signed i ≤ max_signed := by
  have HI := i.intrange
  simp only [signed, wordSigned, min_signed, max_signed, wordMinSigned,
    wordMaxSigned, wordHalfModulus, wordModulus] at HI ⊢
  have HPOW : (2 : _root_.Int) ^ 32 = 4294967296 := by decide
  have HHALF : (4294967296 : _root_.Int) / 2 = 2147483648 := by decide
  simp only [HPOW, HHALF] at HI ⊢
  split <;> omega

@[rocq_alias Int.signed_repr]
theorem signed_repr (z : _root_.Int)
    (H : min_signed ≤ z ∧ z ≤ max_signed) : signed (repr z) = z := by
  simp only [signed, wordSigned, repr, wordRepr, min_signed, max_signed,
    wordMinSigned, wordMaxSigned, wordHalfModulus, wordModulus] at H ⊢
  have HPOW : (2 : _root_.Int) ^ 32 = 4294967296 := by decide
  have HHALF : (4294967296 : _root_.Int) / 2 = 2147483648 := by decide
  rw [HPOW, HHALF] at H ⊢
  by_cases HZ : 0 ≤ z
  · rw [_root_.Int.emod_eq_of_lt HZ (by omega)]
    rw [if_pos (by omega)]
  · have HEMOD : z % 4294967296 = z + 4294967296 := by
      rw [_root_.Int.emod_eq_add_self_emod]
      rw [_root_.Int.emod_eq_of_lt (by omega) (by omega)]
    rw [HEMOD, if_neg (by omega)]
    omega

@[rocq_alias Int.signed_zero]
theorem signed_zero : signed zero = 0 := by
  unfold zero
  apply signed_repr
  exact ⟨min_signed_neg.le, by decide⟩

@[rocq_alias Int.signed_mone]
theorem signed_mone : signed mone = -1 := by
  unfold mone
  apply signed_repr
  constructor <;> decide

@[rocq_alias Int.unsigned_signed]
theorem unsigned_signed (n : int) :
    unsigned n = if lt n zero then signed n + modulus else signed n := by
  have HU := unsigned_range n
  change 0 ≤ n.intval ∧ n.intval < wordModulus 32 at HU
  change unsigned n =
    if decide (signed n < signed zero) = true then
      signed n + modulus else signed n
  rw [signed_zero]
  unfold signed wordSigned unsigned intval modulus
  by_cases HHALF : n.intval < wordHalfModulus 32
  · rw [if_pos HHALF]
    have HNONNEG : 0 ≤ n.intval := HU.1
    simp [HNONNEG]
  · rw [if_neg HHALF]
    have HMOD : wordModulus 32 = 4294967296 := by decide
    have HHALFVAL : wordHalfModulus 32 = 2147483648 := by decide
    simp only [HMOD, HHALFVAL] at HU HHALF ⊢
    have HNEG : n.intval - 4294967296 < 0 := by omega
    simp [HNEG]

@[rocq_alias Int.unsigned_zero]
theorem unsigned_zero : unsigned zero = 0 := by
  unfold zero
  rw [unsigned_repr_eq]
  simp

@[rocq_alias Int.unsigned_one]
theorem unsigned_one : unsigned one = 1 := by
  unfold one
  rw [unsigned_repr_eq]
  decide

@[rocq_alias Int.signed_one]
theorem signed_one (H : zwordsize > 1) : signed one = 1 := by
  unfold signed wordSigned
  have HU : one.intval = 1 := unsigned_one
  rw [HU]
  have HH : (1 : _root_.Int) < wordHalfModulus 32 := by
    unfold wordHalfModulus wordModulus
    decide
  rw [if_pos HH]

@[rocq_alias Int.one_not_zero]
theorem one_not_zero : one ≠ zero := by
  intro H
  have HU := congrArg unsigned H
  rw [unsigned_one, unsigned_zero] at HU
  omega

@[rocq_alias Int.eqm]
def eqm (x y : _root_.Int) : Prop :=
  _root_.Int.ModEq modulus x y

@[rocq_alias Int.eqm_refl]
theorem eqm_refl (x : _root_.Int) : eqm x x :=
  _root_.Int.ModEq.refl x

@[rocq_alias Int.eqm_refl2]
theorem eqm_refl2 (x y : _root_.Int) (H : x = y) : eqm x y := by
  subst y
  exact eqm_refl x

@[rocq_alias Int.eqm_sym]
theorem eqm_sym (x y : _root_.Int) (H : eqm x y) : eqm y x :=
  H.symm

@[rocq_alias Int.eqm_trans]
theorem eqm_trans (x y z : _root_.Int) (HXY : eqm x y) (HYZ : eqm y z) :
    eqm x z :=
  HXY.trans HYZ

@[rocq_alias Int.eqm_add]
theorem eqm_add (a b c d : _root_.Int) (HAB : eqm a b)
    (HCD : eqm c d) : eqm (a + c) (b + d) :=
  HAB.add HCD

@[rocq_alias Int.eqm_mult]
theorem eqm_mult (a b c d : _root_.Int) (HAB : eqm a b)
    (HCD : eqm c d) : eqm (a * c) (b * d) :=
  HAB.mul HCD

@[rocq_alias Int.eqm_samerepr]
theorem eqm_samerepr (x y : _root_.Int) (H : eqm x y) :
    repr x = repr y := by
  apply word_ext
  unfold eqm _root_.Int.ModEq at H
  simpa only [repr, wordRepr, modulus] using H

@[rocq_alias Int.eqm_unsigned_repr]
theorem eqm_unsigned_repr (z : _root_.Int) :
    eqm z (unsigned (repr z)) := by
  unfold eqm _root_.Int.ModEq
  rw [unsigned_repr_eq]
  rw [_root_.Int.emod_emod]

@[rocq_alias Int.eqm_unsigned_repr_l]
theorem eqm_unsigned_repr_l (a b : _root_.Int) (H : eqm a b) :
    eqm (unsigned (repr a)) b :=
  (eqm_unsigned_repr a).symm.trans H

@[rocq_alias Int.eqm_unsigned_repr_r]
theorem eqm_unsigned_repr_r (a b : _root_.Int) (H : eqm a b) :
    eqm a (unsigned (repr b)) :=
  H.trans (eqm_unsigned_repr b)

@[rocq_alias Int.eqm_signed_unsigned]
theorem eqm_signed_unsigned (x : int) : eqm (signed x) (unsigned x) := by
  unfold eqm signed unsigned wordSigned intval
  split
  · exact _root_.Int.ModEq.refl _
  · unfold _root_.Int.ModEq modulus wordModulus
    rw [_root_.Int.sub_emod, _root_.Int.emod_self]
    simp

@[rocq_alias Int.repr_unsigned]
theorem repr_unsigned (i : int) : repr (unsigned i) = i := by
  apply word_ext
  simp only [repr, unsigned, intval, wordRepr]
  exact _root_.Int.emod_eq_of_lt i.intrange.1 i.intrange.2

@[rocq_alias Int.repr_signed]
theorem repr_signed (i : int) : repr (signed i) = i := by
  calc
    repr (signed i) = repr (unsigned i) := by
      apply eqm_samerepr
      unfold eqm signed unsigned wordSigned intval
      split
      · exact _root_.Int.ModEq.refl _
      · unfold _root_.Int.ModEq modulus wordModulus
        rw [_root_.Int.sub_emod, _root_.Int.emod_self]
        simp
    _ = i := repr_unsigned i

@[rocq_alias Int.divmods2_divs_mods]
theorem divmods2_divs_mods (n d : int)
    (H : d ≠ zero)
    (H0 : n ≠ repr min_signed ∨ d ≠ mone) :
    divmods2 (if lt n zero then mone else zero) n d =
      some (divs n d, mods n d) := by
  unfold divmods2 wordDivmods2
  have HDword : d ≠ wordRepr 32 0 := by
    simpa [zero, repr] using H
  rw [if_neg HDword]
  generalize HNdef :
    wordSigned (if lt n zero = true then mone else zero) *
      wordModulus 32 + n.intval = N
  generalize HDdef : wordSigned d = D
  have HD : D ≠ 0 := by
    intro HD0
    apply H
    calc
      d = repr (signed d) := (repr_signed d).symm
      _ = repr 0 := congrArg repr (HDdef.trans HD0)
      _ = zero := rfl
  have HN : N = signed n := by
    rw [← HNdef]
    change
      signed (if lt n zero = true then mone else zero) * modulus +
          unsigned n =
        signed n
    cases HLT : lt n zero with
    | false =>
        simp only [Bool.false_eq_true, if_false]
        rw [signed_zero, unsigned_signed, HLT]
        simp
    | true =>
        simp only [if_true]
        rw [signed_mone, unsigned_signed, HLT]
        simp
  have Hoverflow : N ≠ wordMinSigned 32 ∨ D ≠ -1 := by
    rcases H0 with Hn | Hd
    · left
      intro HNmin
      apply Hn
      calc
        n = repr (signed n) := (repr_signed n).symm
        _ = repr (wordMinSigned 32) := by rw [← HN, HNmin]
        _ = repr min_signed := by rfl
    · right
      intro HDmone
      apply Hd
      calc
        d = repr (signed d) := (repr_signed d).symm
        _ = repr (-1) := congrArg repr (HDdef.trans HDmone)
        _ = mone := rfl
  have HNrange :
      (-2147483648 : _root_.Int) ≤ N ∧ N ≤ 2147483647 := by
    rw [HN]
    simpa [min_signed, max_signed, wordMinSigned, wordMaxSigned,
      wordHalfModulus, wordModulus] using signed_range n
  have Hoverflow' : N ≠ (-2147483648 : _root_.Int) ∨ D ≠ -1 := by
    simpa [wordMinSigned, wordHalfModulus, wordModulus] using Hoverflow
  have HQ :
      (-2147483648 : _root_.Int) ≤ N.tdiv D ∧
        N.tdiv D ≤ 2147483647 := by
    by_cases HD1 : D = 1
    · rw [HD1]
      simpa using HNrange
    by_cases HDm1 : D = -1
    · have HNne : N ≠ (-2147483648 : _root_.Int) := by
        rcases Hoverflow' with HNne | Hfalse
        · exact HNne
        · exact (Hfalse HDm1).elim
      have HQneg : N.tdiv D = -N := by
        rw [HDm1, _root_.Int.tdiv_neg, _root_.Int.tdiv_one]
      rw [HQneg]
      omega
    have HDabs : 1 < D.natAbs := by
      cases D with
      | ofNat d' => omega
      | negSucc d' => omega
    have HNabs : N.natAbs ≤ 2147483648 := by
      cases N with
      | ofNat n' => omega
      | negSucc n' => omega
    have HQabs : (N.tdiv D).natAbs < 2147483648 := by
      rw [_root_.Int.natAbs_tdiv]
      calc
        N.natAbs / D.natAbs ≤ 2147483648 / D.natAbs :=
          Nat.div_le_div_right HNabs
        _ < 2147483648 := Nat.div_lt_self (by omega) HDabs
    have HQabsZ : ((N.tdiv D).natAbs : _root_.Int) < 2147483648 :=
      _root_.Int.ofNat_lt.mpr HQabs
    constructor
    · have Hlower := _root_.Int.le_natAbs (a := -(N.tdiv D))
      rw [_root_.Int.natAbs_neg] at Hlower
      omega
    · have Hupper := _root_.Int.le_natAbs (a := N.tdiv D)
      omega
  have HQ' :
      wordMinSigned 32 ≤ N.tdiv D ∧
        N.tdiv D ≤ wordMaxSigned 32 := by
    simpa [wordMinSigned, wordMaxSigned, wordHalfModulus, wordModulus]
      using HQ
  rw [if_pos (by simp [HQ'.1, HQ'.2])]
  unfold divs mods wordDivs wordMods
  rw [HN, ← HDdef]
  rfl

def toBits (x : int) : BitVec 32 :=
  BitVec.ofInt 32 (unsigned x)

private theorem toBits_wordRepr (z : _root_.Int) :
    toBits (wordRepr 32 z) = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toNat_eq
  simp only [toBits, BitVec.toNat_ofInt, unsigned, wordRepr]
  change (z % (4294967296 : _root_.Int) %
      (4294967296 : _root_.Int)).toNat =
    (z % (4294967296 : _root_.Int)).toNat
  rw [_root_.Int.emod_emod]

private theorem toBits_repr (z : _root_.Int) :
    toBits (repr z) = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toNat_eq
  simp only [toBits, BitVec.toNat_ofInt, unsigned_repr_eq, modulus]
  unfold wordModulus
  change (z % (4294967296 : _root_.Int) %
      (4294967296 : _root_.Int)).toNat =
    (z % (4294967296 : _root_.Int)).toNat
  rw [_root_.Int.emod_emod]

private theorem toBits_nonneg (x : int) :
    toBits x = BitVec.ofNat 32 (unsigned x).toNat := by
  unfold toBits
  have HX := (unsigned_range x).1
  rw [← _root_.Int.natCast_toNat_eq_self.mpr HX]
  exact BitVec.ofInt_natCast 32 (unsigned x).toNat

private theorem toBits_toNat (x : int) :
    (toBits x).toNat = (unsigned x).toNat := by
  rw [toBits_nonneg]
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have HX := unsigned_range x
  have HXcast : ((unsigned x).toNat : _root_.Int) = unsigned x :=
    _root_.Int.natCast_toNat_eq_self.mpr HX.1
  have Hlt : ((unsigned x).toNat : _root_.Int) <
      (((2 : Nat) ^ 32 : Nat) : _root_.Int) := by
    rw [HXcast]
    simpa only [modulus, wordModulus, _root_.Int.natCast_pow] using! HX.2
  exact_mod_cast Hlt

private theorem toBits_toInt (x : int) :
    (toBits x).toInt = signed x := by
  unfold toBits
  rw [BitVec.toInt_ofInt]
  unfold _root_.Int.bmod
  dsimp only
  have HU := unsigned_range x
  have HpowNat : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [HpowNat]
  have Hmod :
      unsigned x % ((4294967296 : Nat) : _root_.Int) = unsigned x := by
    apply _root_.Int.emod_eq_of_lt HU.1
    simpa [modulus, wordModulus] using HU.2
  rw [Hmod]
  have Hhalf :
      (((4294967296 : Nat) : _root_.Int) + 1) / 2 =
        2147483648 := by
    decide
  rw [Hhalf]
  unfold signed wordSigned unsigned intval wordHalfModulus wordModulus
  have HpowInt : (2 : _root_.Int) ^ 32 = 4294967296 := by decide
  have HhalfInt : (4294967296 : _root_.Int) / 2 =
      2147483648 := by decide
  rw [HpowInt, HhalfInt]
  have Hcast :
      ((4294967296 : Nat) : _root_.Int) = 4294967296 := rfl
  rw [Hcast]

private theorem toBits_shl (x y : int) :
    toBits (shl x y) = toBits x <<< (unsigned y).toNat := by
  unfold shl wordShl
  rw [toBits_wordRepr]
  rw [toBits_nonneg]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat]
  have HX : (x.intval.toNat : _root_.Int) = x.intval :=
    _root_.Int.natCast_toNat_eq_self.mpr (unsigned_range x).1
  unfold unsigned intval
  rw [← HX]
  have Hshift :
      _root_.Int.shiftLeft (x.intval.toNat : _root_.Int) y.intval.toNat =
        (x.intval.toNat : _root_.Int) * 2 ^ y.intval.toNat := by
    exact _root_.Int.shiftLeft_eq _ _
  rw [Hshift]
  have Hpow : (0 : _root_.Int) ≤ 2 ^ y.intval.toNat :=
    _root_.Int.pow_nonneg (by omega)
  have Hprod :
      (0 : _root_.Int) ≤
        (x.intval.toNat : _root_.Int) * 2 ^ y.intval.toNat :=
    _root_.Int.mul_nonneg (_root_.Int.natCast_nonneg _) Hpow
  rw [_root_.Int.toNat_emod Hprod (by omega)]
  rw [_root_.Int.toNat_mul (_root_.Int.natCast_nonneg _) Hpow]
  rw [_root_.Int.toNat_natCast]
  rw [_root_.Int.toNat_pow_of_nonneg (by omega)]
  have Htwo : (2 : _root_.Int).toNat = 2 := rfl
  rw [Htwo]
  have Hmodulus :
      (((2 : Nat) ^ 32 : Nat) : _root_.Int).toNat = 2 ^ 32 :=
    _root_.Int.toNat_natCast _
  rw [Hmodulus]
  rw [Nat.shiftLeft_eq]
  have HxltZ :
      (x.intval.toNat : _root_.Int) <
        (((2 : Nat) ^ 32 : Nat) : _root_.Int) := by
    rw [HX]
    exact x.intrange.2
  have Hxlt : x.intval.toNat < 2 ^ 32 := by
    exact_mod_cast HxltZ
  rw [Nat.mod_eq_of_lt Hxlt]

private theorem toBits_shru (x y : int) :
    toBits (shru x y) = toBits x >>> (unsigned y).toNat := by
  unfold shru wordShru
  rw [toBits_wordRepr]
  have HX : (x.intval.toNat : _root_.Int) = x.intval :=
    _root_.Int.natCast_toNat_eq_self.mpr (unsigned_range x).1
  rw [← HX]
  have Hshift :
      _root_.Int.shiftRight (x.intval.toNat : _root_.Int) y.intval.toNat =
        ((x.intval.toNat >>> y.intval.toNat : Nat) : _root_.Int) := by
    exact (_root_.Int.natCast_shiftRight _ _).symm
  rw [Hshift]
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  rw [BitVec.toNat_ushiftRight]
  rw [toBits_toNat]
  unfold unsigned intval
  have HxltZ :
      (x.intval.toNat : _root_.Int) <
        (((2 : Nat) ^ 32 : Nat) : _root_.Int) := by
    rw [HX]
    exact x.intrange.2
  have Hxlt : x.intval.toNat < 2 ^ 32 := by
    exact_mod_cast HxltZ
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.shiftRight_le x.intval.toNat y.intval.toNat) Hxlt)]

private theorem toBits_shr (x y : int) :
    toBits (shr x y) =
      (toBits x).sshiftRight (unsigned y).toNat := by
  unfold shr wordShr
  rw [toBits_wordRepr]
  rw [BitVec.sshiftRight_eq]
  rw [toBits_toInt]
  rfl

private theorem toBits_rol (x y : int) :
    toBits (rol x y) =
      (toBits x).rotateLeft (unsigned y).toNat := by
  unfold rol wordRol
  dsimp only
  rw [toBits_wordRepr]
  rw [BitVec.rotateLeft_def]
  rw [toBits_nonneg]
  have HX : (x.intval.toNat : _root_.Int) = x.intval :=
    _root_.Int.natCast_toNat_eq_self.mpr (unsigned_range x).1
  have HY : (y.intval.toNat : _root_.Int) = y.intval :=
    _root_.Int.natCast_toNat_eq_self.mpr (unsigned_range y).1
  unfold unsigned intval
  rw [← HX, ← HY]
  have Hjlt : y.intval.toNat % 32 ≤ 32 :=
    Nat.le_of_lt (Nat.mod_lt _ (by omega))
  have Hsubcast :
      ((32 - y.intval.toNat % 32 : Nat) : _root_.Int) =
        ((32 : Nat) : _root_.Int) -
          ((y.intval.toNat % 32 : Nat) : _root_.Int) := by
    exact _root_.Int.natCast_sub Hjlt
  have Hleft :
      _root_.Int.shiftLeft (x.intval.toNat : _root_.Int)
          (y.intval.toNat % 32) =
        ((x.intval.toNat <<< (y.intval.toNat % 32) : Nat) :
          _root_.Int) := by
    exact (_root_.Int.natCast_shiftLeft _ _).symm
  have Hright :
      _root_.Int.shiftRight (x.intval.toNat : _root_.Int)
          (32 - y.intval.toNat % 32) =
        ((x.intval.toNat >>> (32 - y.intval.toNat % 32) : Nat) :
          _root_.Int) := by
    exact (_root_.Int.natCast_shiftRight _ _).symm
  rw [← _root_.Int.natCast_emod]
  rw [_root_.Int.toNat_natCast]
  rw [← Hsubcast]
  rw [_root_.Int.toNat_natCast]
  rw [Hleft, Hright]
  have Hor (a b : Nat) :
      _root_.Int.lor (a : _root_.Int) (b : _root_.Int) =
        ((a ||| b : Nat) : _root_.Int) := by
    rfl
  rw [Hor]
  rw [BitVec.ofInt_natCast]
  rw [BitVec.ofNat_or]
  have HxltZ :
      (x.intval.toNat : _root_.Int) <
        (((2 : Nat) ^ 32 : Nat) : _root_.Int) := by
    rw [HX]
    exact x.intrange.2
  have Hxlt : x.intval.toNat < 2 ^ 32 := by
    exact_mod_cast HxltZ
  have HleftBV :
      BitVec.ofNat 32
          (x.intval.toNat <<< (y.intval.toNat % 32)) =
        BitVec.ofNat 32 x.intval.toNat <<<
          (y.intval.toNat % 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    rw [BitVec.toNat_shiftLeft]
    rw [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt Hxlt]
  have HrightBV :
      BitVec.ofNat 32
          (x.intval.toNat >>> (32 - y.intval.toNat % 32)) =
        BitVec.ofNat 32 x.intval.toNat >>>
          (32 - y.intval.toNat % 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    rw [BitVec.toNat_ushiftRight]
    rw [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt Hxlt]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.shiftRight_le x.intval.toNat
        (32 - y.intval.toNat % 32)) Hxlt)]
  rw [HleftBV, HrightBV]
  simp only [_root_.Int.toNat_natCast]

private theorem toBits_ror (x y : int) :
    toBits (ror x y) =
      (toBits x).rotateRight (unsigned y).toNat := by
  unfold ror wordRor
  dsimp only
  rw [toBits_wordRepr]
  rw [BitVec.rotateRight_def]
  rw [toBits_nonneg]
  have HX : (x.intval.toNat : _root_.Int) = x.intval :=
    _root_.Int.natCast_toNat_eq_self.mpr (unsigned_range x).1
  have HY : (y.intval.toNat : _root_.Int) = y.intval :=
    _root_.Int.natCast_toNat_eq_self.mpr (unsigned_range y).1
  unfold unsigned intval
  rw [← HX, ← HY]
  have Hjlt : y.intval.toNat % 32 ≤ 32 :=
    Nat.le_of_lt (Nat.mod_lt _ (by omega))
  have Hsubcast :
      ((32 - y.intval.toNat % 32 : Nat) : _root_.Int) =
        ((32 : Nat) : _root_.Int) -
          ((y.intval.toNat % 32 : Nat) : _root_.Int) := by
    exact _root_.Int.natCast_sub Hjlt
  have Hright :
      _root_.Int.shiftRight (x.intval.toNat : _root_.Int)
          (y.intval.toNat % 32) =
        ((x.intval.toNat >>> (y.intval.toNat % 32) : Nat) :
          _root_.Int) := by
    exact (_root_.Int.natCast_shiftRight _ _).symm
  have Hleft :
      _root_.Int.shiftLeft (x.intval.toNat : _root_.Int)
          (32 - y.intval.toNat % 32) =
        ((x.intval.toNat <<< (32 - y.intval.toNat % 32) : Nat) :
          _root_.Int) := by
    exact (_root_.Int.natCast_shiftLeft _ _).symm
  rw [← _root_.Int.natCast_emod]
  rw [_root_.Int.toNat_natCast]
  rw [← Hsubcast]
  rw [_root_.Int.toNat_natCast]
  rw [Hright, Hleft]
  have Hor (a b : Nat) :
      _root_.Int.lor (a : _root_.Int) (b : _root_.Int) =
        ((a ||| b : Nat) : _root_.Int) := by
    rfl
  rw [Hor]
  rw [BitVec.ofInt_natCast]
  rw [BitVec.ofNat_or]
  have HxltZ :
      (x.intval.toNat : _root_.Int) <
        (((2 : Nat) ^ 32 : Nat) : _root_.Int) := by
    rw [HX]
    exact x.intrange.2
  have Hxlt : x.intval.toNat < 2 ^ 32 := by
    exact_mod_cast HxltZ
  have HrightBV :
      BitVec.ofNat 32
          (x.intval.toNat >>> (y.intval.toNat % 32)) =
        BitVec.ofNat 32 x.intval.toNat >>>
          (y.intval.toNat % 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    rw [BitVec.toNat_ushiftRight]
    rw [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt Hxlt]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.shiftRight_le x.intval.toNat
        (y.intval.toNat % 32)) Hxlt)]
  have HleftBV :
      BitVec.ofNat 32
          (x.intval.toNat <<< (32 - y.intval.toNat % 32)) =
        BitVec.ofNat 32 x.intval.toNat <<<
          (32 - y.intval.toNat % 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    rw [BitVec.toNat_shiftLeft]
    rw [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt Hxlt]
  rw [HrightBV, HleftBV]
  simp only [_root_.Int.toNat_natCast]

private theorem rol_index (y : int) (i : _root_.Int)
    (HI : 0 ≤ i ∧ i < zwordsize) :
    ((i - unsigned y) % zwordsize).toNat =
      if i.toNat < (unsigned y).toNat % 32
      then 32 - (unsigned y).toNat % 32 + i.toNat
      else i.toNat - (unsigned y).toNat % 32 := by
  have HIcast : (i.toNat : _root_.Int) = i :=
    _root_.Int.natCast_toNat_eq_self.mpr HI.1
  have HY := unsigned_range y
  have HYcast : ((unsigned y).toNat : _root_.Int) = unsigned y :=
    _root_.Int.natCast_toNat_eq_self.mpr HY.1
  have Hjcast :
      (((unsigned y).toNat % 32 : Nat) : _root_.Int) =
        unsigned y % zwordsize := by
    rw [_root_.Int.natCast_emod, HYcast]
    unfold zwordsize
    rfl
  rw [_root_.Int.sub_emod]
  rw [_root_.Int.emod_eq_of_lt HI.1 HI.2]
  rw [← Hjcast]
  by_cases Hlt : i.toNat < (unsigned y).toNat % 32
  · rw [if_pos Hlt]
    have Hlo :
        0 ≤ i - ((unsigned y).toNat % 32 : Nat) +
          zwordsize := by
      unfold zwordsize
      omega
    have Hhi :
        i - ((unsigned y).toNat % 32 : Nat) +
          zwordsize < zwordsize := by
      omega
    have Hemod :
        (i - ((unsigned y).toNat % 32 : Nat)) % zwordsize =
          i - ((unsigned y).toNat % 32 : Nat) +
            zwordsize := by
      calc
        (i - ((unsigned y).toNat % 32 : Nat)) % zwordsize =
            (i - ((unsigned y).toNat % 32 : Nat) +
              zwordsize) % zwordsize :=
          _root_.Int.emod_eq_add_self_emod
        _ = i - ((unsigned y).toNat % 32 : Nat) +
              zwordsize :=
          _root_.Int.emod_eq_of_lt Hlo Hhi
    rw [Hemod]
    have Hcast :
        ((32 - (unsigned y).toNat % 32 + i.toNat : Nat) :
            _root_.Int) =
          i - ((unsigned y).toNat % 32 : Nat) +
            zwordsize := by
      rw [_root_.Int.natCast_add]
      rw [_root_.Int.natCast_sub
        (Nat.le_of_lt (Nat.mod_lt _ (by omega)))]
      rw [HIcast]
      unfold zwordsize
      omega
    have HtoNat :
        (((i - ((unsigned y).toNat % 32 : Nat) +
          zwordsize).toNat : Nat) : _root_.Int) =
            i - ((unsigned y).toNat % 32 : Nat) +
              zwordsize :=
      _root_.Int.natCast_toNat_eq_self.mpr Hlo
    exact _root_.Int.natCast_inj.mp (HtoNat.trans Hcast.symm)
  · rw [if_neg Hlt]
    have Hlo :
        0 ≤ i - ((unsigned y).toNat % 32 : Nat) := by
      omega
    have Hhi :
        i - ((unsigned y).toNat % 32 : Nat) <
          zwordsize := by
      omega
    rw [_root_.Int.emod_eq_of_lt Hlo Hhi]
    have Hcast :
        ((i.toNat - (unsigned y).toNat % 32 : Nat) :
            _root_.Int) =
          i - ((unsigned y).toNat % 32 : Nat) := by
      rw [_root_.Int.natCast_sub (Nat.le_of_not_gt Hlt)]
      rw [HIcast]
    have HtoNat :
        (((i - ((unsigned y).toNat % 32 : Nat)).toNat : Nat) :
            _root_.Int) =
          i - ((unsigned y).toNat % 32 : Nat) :=
      _root_.Int.natCast_toNat_eq_self.mpr Hlo
    exact _root_.Int.natCast_inj.mp (HtoNat.trans Hcast.symm)

private theorem ror_index (y : int) (i : _root_.Int)
    (HI : 0 ≤ i ∧ i < zwordsize) :
    ((i + unsigned y) % zwordsize).toNat =
      if i.toNat < 32 - (unsigned y).toNat % 32
      then (unsigned y).toNat % 32 + i.toNat
      else i.toNat - (32 - (unsigned y).toNat % 32) := by
  have HIcast : (i.toNat : _root_.Int) = i :=
    _root_.Int.natCast_toNat_eq_self.mpr HI.1
  have HY := unsigned_range y
  have HYcast : ((unsigned y).toNat : _root_.Int) = unsigned y :=
    _root_.Int.natCast_toNat_eq_self.mpr HY.1
  have Hjcast :
      (((unsigned y).toNat % 32 : Nat) : _root_.Int) =
        unsigned y % zwordsize := by
    rw [_root_.Int.natCast_emod, HYcast]
    unfold zwordsize
    rfl
  rw [_root_.Int.add_emod]
  rw [_root_.Int.emod_eq_of_lt HI.1 HI.2]
  rw [← Hjcast]
  have HKLT : (unsigned y).toNat % 32 < 32 :=
    Nat.mod_lt _ (by omega)
  by_cases HLT : i.toNat < 32 - (unsigned y).toNat % 32
  · rw [if_pos HLT]
    have HLO :
        0 ≤ i + ((unsigned y).toNat % 32 : Nat) := by omega
    have HHI :
        i + ((unsigned y).toNat % 32 : Nat) < zwordsize := by
      unfold zwordsize
      omega
    rw [_root_.Int.emod_eq_of_lt HLO HHI]
    have Hcast :
        (((unsigned y).toNat % 32 + i.toNat : Nat) : _root_.Int) =
          i + ((unsigned y).toNat % 32 : Nat) := by
      rw [_root_.Int.natCast_add, HIcast]
      omega
    have HtoNat :
        ((((i + ((unsigned y).toNat % 32 : Nat)).toNat : Nat) :
          _root_.Int)) = i + ((unsigned y).toNat % 32 : Nat) :=
      _root_.Int.natCast_toNat_eq_self.mpr HLO
    exact _root_.Int.natCast_inj.mp (HtoNat.trans Hcast.symm)
  · rw [if_neg HLT]
    have HSUMLO : zwordsize ≤
        i + ((unsigned y).toNat % 32 : Nat) := by
      unfold zwordsize
      rw [← HIcast]
      omega
    have HLO : 0 ≤
        i + ((unsigned y).toNat % 32 : Nat) - zwordsize := by omega
    have HHI :
        i + ((unsigned y).toNat % 32 : Nat) - zwordsize <
          zwordsize := by
      unfold zwordsize at HI ⊢
      omega
    have HADDMOD := _root_.Int.emod_eq_add_self_emod
      (a := i + ((unsigned y).toNat % 32 : Nat) - zwordsize)
      (b := zwordsize)
    have HSUM :
        i + ((unsigned y).toNat % 32 : Nat) - zwordsize +
          zwordsize = i + ((unsigned y).toNat % 32 : Nat) := by omega
    rw [HSUM] at HADDMOD
    rw [← HADDMOD]
    rw [_root_.Int.emod_eq_of_lt HLO HHI]
    have HKLE : (unsigned y).toNat % 32 ≤ 32 :=
      Nat.le_of_lt HKLT
    have HRLE : 32 - (unsigned y).toNat % 32 ≤ i.toNat :=
      Nat.le_of_not_gt HLT
    have Hsubcast :
        (((32 - (unsigned y).toNat % 32 : Nat) : _root_.Int)) =
          32 - ((unsigned y).toNat % 32 : Nat) := by
      exact _root_.Int.natCast_sub HKLE
    have Hcast :
        ((i.toNat - (32 - (unsigned y).toNat % 32) : Nat) :
            _root_.Int) =
          i + ((unsigned y).toNat % 32 : Nat) - zwordsize := by
      rw [_root_.Int.natCast_sub HRLE, Hsubcast, HIcast]
      unfold zwordsize
      omega
    have HtoNat :
        ((((i + ((unsigned y).toNat % 32 : Nat) -
          zwordsize).toNat : Nat) : _root_.Int)) =
            i + ((unsigned y).toNat % 32 : Nat) - zwordsize :=
      _root_.Int.natCast_toNat_eq_self.mpr HLO
    exact _root_.Int.natCast_inj.mp (HtoNat.trans Hcast.symm)

private theorem getLsbD_ofInt_lt (z : _root_.Int) (i w : Nat)
    (HI : i < w) :
    (BitVec.ofInt w z).getLsbD i = _root_.Int.testBit z i := by
  cases z with
  | ofNat n =>
      change (BitVec.ofNat w n).getLsbD i = Nat.testBit n i
      rw [BitVec.getLsbD_ofNat]
      simp only [HI, decide_true, Bool.true_and]
  | negSucc n =>
      rw [BitVec.ofInt_negSucc_eq_not_ofNat]
      rw [BitVec.getLsbD_not]
      rw [BitVec.getLsbD_ofNat]
      simp only [HI, decide_true, Bool.true_and]
      rfl

@[rocq_alias Int.testbit]
def testbit (x : int) (i : _root_.Int) : Bool :=
  if i < 0 then false else (toBits x).getLsbD i.toNat

@[rocq_alias Int.testbit_repr]
theorem testbit_repr (x i : _root_.Int)
    (HI : 0 ≤ i ∧ i < zwordsize) :
    testbit (repr x) i = _root_.Int.testBit x i.toNat := by
  have HInonneg : ¬i < 0 := by omega
  have HIcast : (i.toNat : _root_.Int) = i :=
    _root_.Int.natCast_toNat_eq_self.mpr HI.1
  have HInat : i.toNat < 32 := by
    unfold zwordsize at HI
    omega
  unfold testbit
  rw [if_neg HInonneg]
  rw [toBits_repr]
  exact getLsbD_ofInt_lt x i.toNat 32 HInat

private theorem testbit_eq_testBit_unsigned (x : int) (i : _root_.Int)
    (HI : 0 ≤ i) :
    testbit x i = _root_.Int.testBit (unsigned x) i.toNat := by
  have HInonneg : ¬i < 0 := by omega
  unfold testbit toBits
  rw [if_neg HInonneg]
  have HX := unsigned_range x
  have HXcast : ((unsigned x).toNat : _root_.Int) = unsigned x :=
    _root_.Int.natCast_toNat_eq_self.mpr HX.1
  rw [← HXcast]
  change (BitVec.ofNat 32 (unsigned x).toNat).getLsbD i.toNat =
    Nat.testBit (unsigned x).toNat i.toNat
  rw [BitVec.getLsbD_ofNat]
  by_cases HIword : i.toNat < 32
  · simp only [HIword, decide_true, Bool.true_and]
  · have H32 : 32 ≤ i.toNat := Nat.le_of_not_gt HIword
    have Huint : (unsigned x).toNat < 2 ^ 32 := by
      have HuintZ : ((unsigned x).toNat : _root_.Int) <
          (((2 : Nat) ^ 32 : Nat) : _root_.Int) := by
        rw [HXcast]
        simpa only [modulus, wordModulus, _root_.Int.natCast_pow] using! HX.2
      exact_mod_cast HuintZ
    have Hpow : 2 ^ 32 ≤ 2 ^ i.toNat :=
      Nat.pow_le_pow_right (by omega) H32
    have Hlt : (unsigned x).toNat < 2 ^ i.toNat :=
      Nat.lt_of_lt_of_le Huint Hpow
    rw [Nat.testBit_lt_two_pow Hlt]
    simp only [HIword, decide_false, Bool.false_and]

@[rocq_alias Int.same_bits_eq]
theorem same_bits_eq (x y : int)
    (H : ∀ i, 0 ≤ i ∧ i < zwordsize → testbit x i = testbit y i) :
    x = y := by
  have HB : toBits x = toBits y := by
    apply BitVec.eq_of_getLsbD_eq
    intro i HI
    have HI' : 0 ≤ (i : _root_.Int) ∧
        (i : _root_.Int) < zwordsize := by
      unfold zwordsize
      exact_mod_cast And.intro (Nat.zero_le i) HI
    have HEQ := H (i : _root_.Int) HI'
    simpa [testbit, _root_.Int.not_lt.mpr HI'.1] using HEQ
  have HNat := congrArg BitVec.toNat HB
  rw [toBits_toNat x, toBits_toNat y] at HNat
  have HX := (unsigned_range x).1
  have HY := (unsigned_range y).1
  have HXcast : ((unsigned x).toNat : _root_.Int) = unsigned x :=
    _root_.Int.natCast_toNat_eq_self.mpr HX
  have HYcast : ((unsigned y).toNat : _root_.Int) = unsigned y :=
    _root_.Int.natCast_toNat_eq_self.mpr HY
  apply word_ext
  change unsigned x = unsigned y
  rw [← HXcast, ← HYcast]
  exact congrArg _root_.Int.ofNat HNat

@[rocq_alias Int.bits_above]
theorem bits_above (x : int) (i : _root_.Int)
    (HI : i ≥ zwordsize) : testbit x i = false := by
  have HInonneg : ¬i < 0 := by
    unfold zwordsize at HI
    omega
  have HIcast : (i.toNat : _root_.Int) = i :=
    _root_.Int.natCast_toNat_eq_self.mpr (by omega)
  have HInat : 32 ≤ i.toNat := by
    unfold zwordsize at HI
    omega
  unfold testbit
  rw [if_neg HInonneg]
  exact BitVec.getLsbD_of_ge (toBits x) i.toNat HInat

@[rocq_alias Int.bits_below]
theorem bits_below (x : int) (i : _root_.Int)
    (HI : i < 0) : testbit x i = false := by
  simp only [testbit, if_pos HI]

@[rocq_alias Int.bits_zero]
theorem bits_zero (i : _root_.Int) : testbit zero i = false := by
  by_cases HI : i < 0
  · exact bits_below zero i HI
  · unfold testbit
    rw [if_neg HI]
    unfold zero
    rw [toBits_repr]
    exact BitVec.getLsbD_zero

@[rocq_alias Int.bits_one]
theorem bits_one (i : _root_.Int) :
    testbit one i = decide (i = 0) := by
  cases i with
  | ofNat i =>
      unfold testbit one
      rw [if_neg (by simp)]
      rw [toBits_repr]
      change (BitVec.ofNat 32 1).getLsbD i =
        decide ((_root_.Int.ofNat i) = 0)
      cases i with
      | zero => decide
      | succ i =>
          have Hne : (_root_.Int.ofNat (Nat.succ i)) ≠ 0 :=
            _root_.Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero i)
          rw [decide_eq_false Hne]
          rw [BitVec.getLsbD_ofNat]
          simp [Nat.testBit_succ]
  | negSucc i =>
      simp [testbit]

@[rocq_alias Int.bits_mone]
theorem bits_mone (i : _root_.Int)
    (HI : 0 ≤ i ∧ i < zwordsize) : testbit mone i = true := by
  have HInonneg : ¬i < 0 := by omega
  have HIcast : (i.toNat : _root_.Int) = i :=
    _root_.Int.natCast_toNat_eq_self.mpr HI.1
  have HInat : i.toNat < 32 := by
    unfold zwordsize at HI
    omega
  unfold testbit mone
  rw [if_neg HInonneg]
  rw [toBits_repr]
  change (BitVec.ofInt 32 (_root_.Int.negSucc 0)).getLsbD i.toNat = true
  rw [BitVec.ofInt_negSucc_eq_not_ofNat]
  rw [BitVec.getLsbD_not]
  rw [BitVec.getLsbD_ofNat]
  simp only [HInat, decide_true, Bool.true_and, Nat.zero_testBit,
    Bool.not_false]

private theorem toBits_and (x y : int) :
    toBits (and x y) = toBits x &&& toBits y := by
  have HREPR (z : _root_.Int) : wordRepr 32 z = repr z := by
    unfold repr
    rfl
  unfold and wordAnd
  rw [HREPR, toBits_repr, toBits_nonneg x, toBits_nonneg y]
  have HX : 0 ≤ x.intval := by exact (unsigned_range x).1
  have HY : 0 ≤ y.intval := by exact (unsigned_range y).1
  have HXcast := _root_.Int.natCast_toNat_eq_self.mpr HX
  have HYcast := _root_.Int.natCast_toNat_eq_self.mpr HY
  rw [← HXcast, ← HYcast]
  exact BitVec.ofNat_and

private theorem toBits_or (x y : int) :
    toBits (or x y) = toBits x ||| toBits y := by
  have HREPR (z : _root_.Int) : wordRepr 32 z = repr z := by
    unfold repr
    rfl
  unfold or wordOr
  rw [HREPR, toBits_repr, toBits_nonneg x, toBits_nonneg y]
  have HX : 0 ≤ x.intval := by exact (unsigned_range x).1
  have HY : 0 ≤ y.intval := by exact (unsigned_range y).1
  have HXcast := _root_.Int.natCast_toNat_eq_self.mpr HX
  have HYcast := _root_.Int.natCast_toNat_eq_self.mpr HY
  rw [← HXcast, ← HYcast]
  exact BitVec.ofNat_or

private theorem toBits_xor (x y : int) :
    toBits (xor x y) = toBits x ^^^ toBits y := by
  have HREPR (z : _root_.Int) : wordRepr 32 z = repr z := by
    unfold repr
    rfl
  unfold xor wordXor
  rw [HREPR, toBits_repr, toBits_nonneg x, toBits_nonneg y]
  have HX : 0 ≤ x.intval := by exact (unsigned_range x).1
  have HY : 0 ≤ y.intval := by exact (unsigned_range y).1
  have HXcast := _root_.Int.natCast_toNat_eq_self.mpr HX
  have HYcast := _root_.Int.natCast_toNat_eq_self.mpr HY
  rw [← HXcast, ← HYcast]
  exact BitVec.ofNat_xor

@[rocq_alias Int.bits_and]
theorem bits_and (x y : int) (i : _root_.Int)
    (HI : 0 ≤ i ∧ i < zwordsize) :
    testbit (and x y) i = (testbit x i && testbit y i) := by
  have HInonneg : ¬i < 0 := by omega
  simp only [testbit, if_neg HInonneg]
  rw [toBits_and]
  exact BitVec.getLsbD_and

@[rocq_alias Int.bits_or]
theorem bits_or (x y : int) (i : _root_.Int)
    (HI : 0 ≤ i ∧ i < zwordsize) :
    testbit (or x y) i = (testbit x i || testbit y i) := by
  have HInonneg : ¬i < 0 := by omega
  simp only [testbit, if_neg HInonneg]
  rw [toBits_or]
  exact BitVec.getLsbD_or

@[rocq_alias Int.bits_xor]
theorem bits_xor (x y : int) (i : _root_.Int)
    (HI : 0 ≤ i ∧ i < zwordsize) :
    testbit (xor x y) i = Bool.xor (testbit x i) (testbit y i) := by
  have HInonneg : ¬i < 0 := by omega
  simp only [testbit, if_neg HInonneg]
  rw [toBits_xor]
  exact BitVec.getLsbD_xor

@[rocq_alias Int.bits_not]
theorem bits_not (x : int) (i : _root_.Int)
    (HI : 0 ≤ i ∧ i < zwordsize) :
    testbit (not x) i = !(testbit x i) := by
  have Hnot : not x = xor x mone := by
    unfold not wordNot xor mone repr
    rfl
  rw [Hnot]
  rw [bits_xor x mone i HI]
  rw [bits_mone i HI]
  cases testbit x i <;> rfl

@[rocq_alias Int.not_involutive]
theorem not_involutive (x : int) : not (not x) = x := by
  unfold not wordNot
  rw [wordXor_assoc]
  rw [show wordXor (wordRepr 32 (-1)) (wordRepr 32 (-1)) = zero from
    xor_idem _]
  exact xor_zero x

@[rocq_alias Int.not_or_and_not]
theorem not_or_and_not (x y : int) :
    not (or x y) = and (not x) (not y) := by
  apply same_bits_eq
  intro i HI
  rw [bits_not (or x y) i HI, bits_or x y i HI,
    bits_and (not x) (not y) i HI,
    bits_not x i HI, bits_not y i HI]
  cases testbit x i <;> cases testbit y i <;> rfl

private theorem zero_ext_eq_repr_toNat (n : _root_.Int) (x : int) :
    zero_ext n x =
      repr ((BitVec.ofInt n.toNat (unsigned x)).toNat : _root_.Int) := by
  have HREPR (z : _root_.Int) : wordRepr 32 z = repr z := by
    unfold repr
    rfl
  unfold zero_ext wordZeroExt
  rw [HREPR]
  congr 1
  rw [BitVec.toNat_ofInt]
  have Hpow : ((((2 : Nat) ^ n.toNat : Nat) : _root_.Int)) =
      (2 : _root_.Int) ^ n.toNat :=
    _root_.Int.natCast_pow 2 n.toNat
  rw [Hpow]
  exact (_root_.Int.natCast_toNat_eq_self.mpr
    (_root_.Int.emod_nonneg _ (by
      exact ne_of_gt (_root_.Int.pow_pos (by omega))))).symm

private theorem toBits_zero_ext (n : _root_.Int) (x : int) :
    toBits (zero_ext n x) =
      (BitVec.ofInt n.toNat (unsigned x)).setWidth 32 := by
  rw [zero_ext_eq_repr_toNat]
  rw [toBits_repr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth]
  rfl

private theorem sign_ext_eq_repr_toInt (n : _root_.Int) (x : int) :
    sign_ext n x =
      repr (if n ≤ 0 then 0 else
        (BitVec.ofInt n.toNat (unsigned x)).toInt) := by
  by_cases Hn : n ≤ 0
  · simp only [sign_ext, wordSignExt, Hn, if_pos]
    unfold repr
    rfl
  · simp only [sign_ext, wordSignExt, Hn, if_false]
    have HREPR (z : _root_.Int) : wordRepr 32 z = repr z := by
      unfold repr
      rfl
    rw [HREPR]
    congr 1
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofInt]
    let M : _root_.Int := (2 : _root_.Int) ^ n.toNat
    let y : _root_.Int := unsigned x % M
    let yn : Nat := (unsigned x % ((2 : Nat) ^ n.toNat : Nat)).toNat
    have Hpow : ((((2 : Nat) ^ n.toNat : Nat) : _root_.Int)) = M := by
      dsimp only [M]
      exact _root_.Int.natCast_pow 2 n.toNat
    have HMpos : 0 < M := by
      dsimp only [M]
      exact _root_.Int.pow_pos (by omega)
    have Hy0 : 0 ≤ y := by
      dsimp only [y]
      exact _root_.Int.emod_nonneg _ (by omega)
    have Hyn : (yn : _root_.Int) = y := by
      dsimp only [yn, y]
      rw [Hpow]
      exact _root_.Int.natCast_toNat_eq_self.mpr Hy0
    have Hncast : (n.toNat : _root_.Int) = n :=
      _root_.Int.natCast_toNat_eq_self.mpr (by omega)
    have Hnpos : 0 < n.toNat := by omega
    have Hexp : n.toNat = (n.toNat - 1) + 1 := by omega
    have HMhalf : M / 2 = (2 : _root_.Int) ^ (n.toNat - 1) := by
      dsimp only [M]
      rw [Hexp, pow_succ]
      simp
    have HMdouble : M = 2 * (M / 2) := by
      have HMmod : M % 2 = 0 := by
        dsimp only [M]
        rw [Hexp, pow_succ]
        simp
      have Hdecomp := _root_.Int.mul_ediv_add_emod M 2
      rw [HMmod] at Hdecomp
      omega
    change (if y < M / 2 then y else y - M) =
      if 2 * yn < 2 ^ n.toNat then (yn : _root_.Int)
      else (yn : _root_.Int) - ((2 ^ n.toNat : Nat) : _root_.Int)
    by_cases Hhalf : y < M / 2
    · have Hcond : 2 * yn < 2 ^ n.toNat := by
        have HcondZ : (2 : _root_.Int) * y < M := by omega
        have HcondCast : (2 : _root_.Int) * (yn : _root_.Int) <
            (((2 : Nat) ^ n.toNat : Nat) : _root_.Int) := by
          rw [Hyn, Hpow]
          exact HcondZ
        exact_mod_cast HcondCast
      rw [if_pos Hhalf, if_pos Hcond]
      exact Hyn.symm
    · have Hcond : ¬2 * yn < 2 ^ n.toNat := by
        intro Hlt
        have HltCast : (2 : _root_.Int) * (yn : _root_.Int) <
            (((2 : Nat) ^ n.toNat : Nat) : _root_.Int) := by
          exact_mod_cast Hlt
        have Hlt' : (2 : _root_.Int) * y < M := by
          rw [← Hyn, ← Hpow]
          exact HltCast
        apply Hhalf
        omega
      rw [if_neg Hhalf, if_neg Hcond, Hyn, Hpow]

private theorem toBits_sign_ext (n : _root_.Int) (x : int) :
    toBits (sign_ext n x) =
      (BitVec.ofInt n.toNat (unsigned x)).signExtend 32 := by
  rw [sign_ext_eq_repr_toInt]
  rw [toBits_repr]
  unfold BitVec.signExtend
  by_cases Hn : n ≤ 0
  · rw [if_pos Hn]
    have Hnat : n.toNat = 0 := by omega
    rw [Hnat]
    simp
  · rw [if_neg Hn]

@[rocq_alias Int.bits_zero_ext]
theorem bits_zero_ext (n : _root_.Int) (x : int)
    (i : _root_.Int) (HI : 0 ≤ i) :
    testbit (zero_ext n x) i =
      if i < n then testbit x i else false := by
  have HInonneg : ¬i < 0 := by omega
  have HIcast : (i.toNat : _root_.Int) = i :=
    _root_.Int.natCast_toNat_eq_self.mpr HI
  unfold testbit
  rw [if_neg HInonneg]
  rw [toBits_zero_ext]
  rw [BitVec.getLsbD_setWidth]
  by_cases HIword : i < zwordsize
  · have HInat32 : i.toNat < 32 := by
      unfold zwordsize at HIword
      omega
    simp only [HInat32, decide_true, Bool.true_and]
    by_cases HIn : i < n
    · have Hn0 : 0 ≤ n := by omega
      have Hncast : (n.toNat : _root_.Int) = n :=
        _root_.Int.natCast_toNat_eq_self.mpr Hn0
      have HInat : i.toNat < n.toNat := by omega
      rw [if_pos HIn]
      rw [getLsbD_ofInt_lt (unsigned x) i.toNat n.toNat HInat]
      rw [← testbit_eq_testBit_unsigned x i HI]
      rfl
    · have HInat : n.toNat ≤ i.toNat := by
        by_cases Hnneg : n < 0
        · have HntoNat : n.toNat = 0 :=
            _root_.Int.toNat_of_nonpos (by omega)
          omega
        · have Hncast : (n.toNat : _root_.Int) = n :=
            _root_.Int.natCast_toNat_eq_self.mpr (by omega)
          omega
      rw [if_neg HIn]
      exact BitVec.getLsbD_of_ge _ _ HInat
  · have HInat32 : ¬i.toNat < 32 := by
      intro Hlt
      apply HIword
      unfold zwordsize
      omega
    simp only [HInat32, decide_false, Bool.false_and]
    by_cases HIn : i < n
    · rw [if_pos HIn]
      exact (bits_above x i (by omega)).symm
    · rw [if_neg HIn]

@[rocq_alias Int.bits_sign_ext]
theorem bits_sign_ext (n : _root_.Int) (x : int)
    (i : _root_.Int) (HI : 0 ≤ i ∧ i < zwordsize) :
    testbit (sign_ext n x) i =
      testbit x (if i < n then i else n - 1) := by
  by_cases Hn : n ≤ 0
  · have HSE : sign_ext n x = zero := by
      unfold sign_ext wordSignExt zero repr
      rw [if_pos Hn]
    rw [HSE]
    rw [bits_zero]
    rw [if_neg (by omega : ¬i < n)]
    rw [bits_below x (n - 1) (by omega)]
  · have HInonneg : ¬i < 0 := by omega
    have HIcast : (i.toNat : _root_.Int) = i :=
      _root_.Int.natCast_toNat_eq_self.mpr HI.1
    have HInat32 : i.toNat < 32 := by
      unfold zwordsize at HI
      omega
    have Hnpos : 0 < n := by omega
    have Hncast : (n.toNat : _root_.Int) = n :=
      _root_.Int.natCast_toNat_eq_self.mpr (by omega)
    unfold testbit
    rw [if_neg HInonneg]
    rw [toBits_sign_ext]
    rw [BitVec.getLsbD_signExtend]
    simp only [HInat32, decide_true, Bool.true_and]
    by_cases HIn : i < n
    · have HInat : i.toNat < n.toNat := by omega
      rw [if_pos HInat]
      rw [if_pos HIn]
      rw [getLsbD_ofInt_lt (unsigned x) i.toNat n.toNat HInat]
      rw [← testbit_eq_testBit_unsigned x i HI.1]
      rfl
    · have HInat : ¬i.toNat < n.toNat := by omega
      rw [if_neg HInat]
      rw [if_neg HIn]
      rw [BitVec.msb_eq_getLsbD_last]
      have HnNatPos : 0 < n.toNat := by omega
      have Hlast : n.toNat - 1 < n.toNat := by omega
      rw [getLsbD_ofInt_lt (unsigned x) (n.toNat - 1) n.toNat Hlast]
      have Hpred : (n - 1).toNat = n.toNat - 1 := by
        have Hpred0 : 0 ≤ n - 1 := by omega
        have Hpredcast : ((n - 1).toNat : _root_.Int) = n - 1 :=
          _root_.Int.natCast_toNat_eq_self.mpr Hpred0
        omega
      rw [← Hpred]
      rw [← testbit_eq_testBit_unsigned x (n - 1) (by omega)]
      rfl

@[rocq_alias Int.bits_shl]
theorem bits_shl (x y : int) (i : _root_.Int)
    (HI : 0 ≤ i ∧ i < zwordsize) :
    testbit (shl x y) i =
      if i < unsigned y then false
      else testbit x (i - unsigned y) := by
  have HInonneg : ¬i < 0 := by omega
  have HIcast : (i.toNat : _root_.Int) = i :=
    _root_.Int.natCast_toNat_eq_self.mpr HI.1
  have HInat32 : i.toNat < 32 := by
    unfold zwordsize at HI
    omega
  have HY := unsigned_range y
  have HYcast : ((unsigned y).toNat : _root_.Int) = unsigned y :=
    _root_.Int.natCast_toNat_eq_self.mpr HY.1
  by_cases Hlt : i < unsigned y
  · rw [if_pos Hlt]
    unfold testbit
    rw [if_neg HInonneg]
    rw [toBits_shl]
    rw [BitVec.getLsbD_shiftLeft]
    have Hnatlt : i.toNat < (unsigned y).toNat := by omega
    simp only [HInat32, Hnatlt, decide_true, Bool.not_true,
      Bool.false_and, Bool.true_and]
  · rw [if_neg Hlt]
    have Hdiff : ¬ i - unsigned y < 0 := by omega
    have Hsub :
        (i - unsigned y).toNat =
          i.toNat - (unsigned y).toNat := by
      omega
    unfold testbit
    rw [if_neg HInonneg]
    rw [toBits_shl]
    rw [BitVec.getLsbD_shiftLeft]
    rw [if_neg Hdiff]
    have Hnatlt : ¬ i.toNat < (unsigned y).toNat := by omega
    simp only [HInat32, Hnatlt, decide_true, decide_false,
      Bool.not_false, Bool.true_and]
    rw [Hsub]

@[rocq_alias Int.bits_shru]
theorem bits_shru (x y : int) (i : _root_.Int)
    (HI : 0 ≤ i ∧ i < zwordsize) :
    testbit (shru x y) i =
      if i + unsigned y < zwordsize
      then testbit x (i + unsigned y) else false := by
  have HInonneg : ¬i < 0 := by omega
  have HIcast : (i.toNat : _root_.Int) = i :=
    _root_.Int.natCast_toNat_eq_self.mpr HI.1
  have HY := unsigned_range y
  have HYcast : ((unsigned y).toNat : _root_.Int) = unsigned y :=
    _root_.Int.natCast_toNat_eq_self.mpr HY.1
  by_cases Hsum : i + unsigned y < zwordsize
  · rw [if_pos Hsum]
    have HsumNonneg : ¬ i + unsigned y < 0 := by omega
    have HsumNat :
        (i + unsigned y).toNat =
          i.toNat + (unsigned y).toNat := by
      omega
    unfold testbit
    rw [if_neg HInonneg]
    rw [toBits_shru]
    rw [BitVec.getLsbD_ushiftRight]
    rw [if_neg HsumNonneg]
    rw [HsumNat, Nat.add_comm]
  · rw [if_neg Hsum]
    unfold testbit
    rw [if_neg HInonneg]
    rw [toBits_shru]
    rw [BitVec.getLsbD_ushiftRight]
    apply BitVec.getLsbD_of_ge
    unfold zwordsize at Hsum
    omega

@[rocq_alias Int.bits_shr]
theorem bits_shr (x y : int) (i : _root_.Int)
    (HI : 0 ≤ i ∧ i < zwordsize) :
    testbit (shr x y) i =
      testbit x
        (if i + unsigned y < zwordsize
         then i + unsigned y else zwordsize - 1) := by
  have HInonneg : ¬i < 0 := by omega
  have HIcast : (i.toNat : _root_.Int) = i :=
    _root_.Int.natCast_toNat_eq_self.mpr HI.1
  have HInat32 : i.toNat < 32 := by
    unfold zwordsize at HI
    omega
  have Hnotle32 : ¬32 ≤ i.toNat := by omega
  have HY := unsigned_range y
  have HYcast : ((unsigned y).toNat : _root_.Int) = unsigned y :=
    _root_.Int.natCast_toNat_eq_self.mpr HY.1
  by_cases Hsum : i + unsigned y < zwordsize
  · rw [if_pos Hsum]
    have HsumNonneg : ¬ i + unsigned y < 0 := by omega
    have HsumNat :
        (i + unsigned y).toNat =
          i.toNat + (unsigned y).toNat := by
      omega
    have HsumNatLt :
        (unsigned y).toNat + i.toNat < 32 := by
      unfold zwordsize at Hsum
      omega
    unfold testbit
    rw [if_neg HInonneg]
    rw [toBits_shr]
    rw [BitVec.getLsbD_sshiftRight]
    simp only [Hnotle32, decide_false, Bool.not_false,
      Bool.true_and]
    rw [if_pos HsumNatLt]
    rw [if_neg HsumNonneg]
    rw [HsumNat, Nat.add_comm]
  · rw [if_neg Hsum]
    have HtopNonneg : ¬ zwordsize - 1 < 0 := by
      unfold zwordsize
      omega
    have HsumNatNot :
        ¬ (unsigned y).toNat + i.toNat < 32 := by
      unfold zwordsize at Hsum
      omega
    unfold testbit
    rw [if_neg HInonneg]
    rw [toBits_shr]
    rw [BitVec.getLsbD_sshiftRight]
    simp only [Hnotle32, decide_false, Bool.not_false,
      Bool.true_and]
    rw [if_neg HsumNatNot]
    rw [BitVec.msb_eq_getLsbD_last]
    rw [if_neg HtopNonneg]
    unfold zwordsize
    rfl

@[rocq_alias Int.bits_rol]
theorem bits_rol (x y : int) (i : _root_.Int)
    (HI : 0 ≤ i ∧ i < zwordsize) :
    testbit (rol x y) i =
      testbit x ((i - unsigned y) % zwordsize) := by
  have HInonneg : ¬i < 0 := by omega
  have HInat32 : i.toNat < 32 := by
    unfold zwordsize at HI
    omega
  have HindexNonneg :
      ¬ (i - unsigned y) % zwordsize < 0 := by
    apply not_lt.mpr
    apply _root_.Int.emod_nonneg
    unfold zwordsize
    omega
  unfold testbit
  rw [if_neg HInonneg]
  rw [toBits_rol]
  rw [BitVec.getLsbD_rotateLeft]
  rw [if_neg HindexNonneg]
  rw [rol_index y i HI]
  by_cases Hlt : i.toNat < (unsigned y).toNat % 32
  · simp only [Hlt, decide_true]
    rfl
  · simp only [Hlt, decide_false, HInat32]
    rfl

@[rocq_alias Int.bits_ror]
theorem bits_ror (x y : int) (i : _root_.Int)
    (HI : 0 ≤ i ∧ i < zwordsize) :
    testbit (ror x y) i =
      testbit x ((i + unsigned y) % zwordsize) := by
  have HInonneg : ¬i < 0 := by omega
  have HInat32 : i.toNat < 32 := by
    unfold zwordsize at HI
    omega
  have HindexNonneg :
      ¬ (i + unsigned y) % zwordsize < 0 := by
    apply not_lt.mpr
    apply _root_.Int.emod_nonneg
    unfold zwordsize
    omega
  unfold testbit
  rw [if_neg HInonneg]
  rw [toBits_ror]
  rw [BitVec.getLsbD_rotateRight]
  rw [if_neg HindexNonneg]
  rw [ror_index y i HI]
  by_cases Hlt : i.toNat < 32 - (unsigned y).toNat % 32
  · simp only [Hlt, decide_true]
    rfl
  · simp only [Hlt, decide_false, HInat32]
    rfl

@[rocq_alias Int.rol_zero]
theorem rol_zero (x : int) : rol x zero = x := by
  apply same_bits_eq
  intro i HI
  rw [bits_rol x zero i HI]
  have HINDEX : (i - unsigned zero) % zwordsize = i := by
    rw [unsigned_zero, sub_zero]
    exact _root_.Int.emod_eq_of_lt HI.1 HI.2
  rw [HINDEX]

@[rocq_alias Int.ror_zero]
theorem ror_zero (x : int) : ror x zero = x := by
  apply same_bits_eq
  intro i HI
  rw [bits_ror x zero i HI]
  have HINDEX : (i + unsigned zero) % zwordsize = i := by
    rw [unsigned_zero, add_zero]
    exact _root_.Int.emod_eq_of_lt HI.1 HI.2
  rw [HINDEX]

@[rocq_alias Int.rolm_zero]
theorem rolm_zero (x m : int) : rolm x zero m = and x m := by
  unfold rolm
  rw [rol_zero]

@[rocq_alias Int.zero_ext_above]
theorem zero_ext_above (n : _root_.Int) (x : int)
    (H : n ≥ zwordsize) : zero_ext n x = x := by
  apply same_bits_eq
  intro i RANGE
  rw [bits_zero_ext n x i RANGE.1]
  rw [if_pos (by omega : i < n)]

@[rocq_alias Int.zero_ext_below]
theorem zero_ext_below (n : _root_.Int) (x : int)
    (H : n ≤ 0) : zero_ext n x = zero := by
  apply same_bits_eq
  intro i RANGE
  rw [bits_zero_ext n x i RANGE.1]
  rw [if_neg (by omega : ¬i < n)]
  exact (bits_zero i).symm

@[rocq_alias Int.sign_ext_above]
theorem sign_ext_above (n : _root_.Int) (x : int)
    (H : n ≥ zwordsize) : sign_ext n x = x := by
  apply same_bits_eq
  intro i RANGE
  rw [bits_sign_ext n x i RANGE]
  rw [if_pos (by omega : i < n)]

@[rocq_alias Int.sign_ext_below]
theorem sign_ext_below (n : _root_.Int) (x : int)
    (H : n ≤ 0) : sign_ext n x = zero := by
  apply same_bits_eq
  intro i RANGE
  rw [bits_sign_ext n x i RANGE]
  rw [if_neg (by omega : ¬i < n)]
  rw [bits_below x (n - 1) (by omega)]
  exact (bits_zero i).symm

@[rocq_alias Int.sign_ext_widen]
theorem sign_ext_widen (x : int) (n n' : _root_.Int)
    (H : 0 < n ∧ n ≤ n') :
    sign_ext n' (sign_ext n x) = sign_ext n x := by
  by_cases Hn' : n' < zwordsize
  · apply same_bits_eq
    intro i RANGE
    rw [bits_sign_ext n' (sign_ext n x) i RANGE]
    by_cases Hi : i < n'
    · rw [if_pos Hi]
    · rw [if_neg Hi]
      have RANGE' : 0 ≤ n' - 1 ∧ n' - 1 < zwordsize := by
        constructor <;> omega
      rw [bits_sign_ext n x (n' - 1) RANGE']
      rw [bits_sign_ext n x i RANGE]
      rw [if_neg (by omega : ¬i < n)]
      by_cases Hpred : n' - 1 < n
      · rw [if_pos Hpred]
        congr 1
        omega
      · rw [if_neg Hpred]
  · apply sign_ext_above
    omega

@[rocq_alias Int.size]
def size (x : int) : _root_.Int :=
  Nat.size (unsigned x).toNat

@[rocq_alias Int.size_zero]
theorem size_zero : size zero = 0 := by
  simp [size, unsigned_zero]

@[rocq_alias Int.bits_size_2]
theorem bits_size_2 (x : int) (i : _root_.Int)
    (HI : size x ≤ i) : testbit x i = false := by
  have Hsize_nonneg : 0 ≤ size x := by
    unfold size
    omega
  have HInonneg : ¬i < 0 := by omega
  have HIcast : (i.toNat : _root_.Int) = i :=
    _root_.Int.natCast_toNat_eq_self.mpr (by omega)
  have Hsize_nat : Nat.size (unsigned x).toNat ≤ i.toNat := by
    unfold size at HI
    rw [← HIcast] at HI
    exact_mod_cast HI
  have Hlt : (unsigned x).toNat < 2 ^ i.toNat :=
    Nat.size_le.mp Hsize_nat
  unfold testbit
  rw [if_neg HInonneg]
  rw [toBits_nonneg]
  rw [BitVec.getLsbD_ofNat]
  rw [Nat.testBit_lt_two_pow Hlt]
  simp

@[rocq_alias Int.size_range]
theorem size_range (x : int) : 0 ≤ size x ∧ size x ≤ zwordsize := by
  constructor
  · unfold size
    omega
  · have HX := unsigned_range x
    have HXcast : ((unsigned x).toNat : _root_.Int) = unsigned x :=
      _root_.Int.natCast_toNat_eq_self.mpr HX.1
    have HltZ : ((unsigned x).toNat : _root_.Int) <
        (((2 : Nat) ^ 32 : Nat) : _root_.Int) := by
      rw [HXcast]
      simpa only [modulus, wordModulus, _root_.Int.natCast_pow] using! HX.2
    have Hlt : (unsigned x).toNat < 2 ^ 32 := by
      exact_mod_cast HltZ
    have Hsize : Nat.size (unsigned x).toNat ≤ 32 :=
      Nat.size_le.mpr Hlt
    unfold size zwordsize
    exact_mod_cast Hsize

@[rocq_alias Int.eq_true]
theorem eq_true (x : int) : eq x x = true := by
  simp [eq, wordEq]

@[rocq_alias Int.same_if_eq]
theorem same_if_eq (x y : int) (H : eq x y = true) : x = y := by
  apply word_ext
  simpa [eq, wordEq, unsigned, intval] using H

@[rocq_alias Int.eq_false]
theorem eq_false (x y : int) (H : x ≠ y) : eq x y = false := by
  cases HEQ : eq x y with
  | false => rfl
  | true => exact False.elim (H (same_if_eq x y HEQ))

@[rocq_alias Int.eq_spec]
theorem eq_spec (x y : int) :
    if eq x y then x = y else x ≠ y := by
  unfold eq wordEq
  split
  · rename_i h
    exact word_ext x y (of_decide_eq_true h)
  · rename_i h
    intro hxy
    subst y
    simp at h

@[rocq_alias Int.eq_signed]
theorem eq_signed (x y : int) :
    eq x y = decide (signed x = signed y) := by
  by_cases HXY : x = y
  · subst y
    simp only [eq_true, decide_true]
  · have HSIGNED : signed x ≠ signed y := by
      intro H
      apply HXY
      rw [← repr_signed x, ← repr_signed y, H]
    rw [eq_false x y HXY]
    exact (decide_eq_false HSIGNED).symm

private theorem two_pow_mono (a b : Nat) (H : a ≤ b) :
    (2 : _root_.Int) ^ a ≤ (2 : _root_.Int) ^ b := by
  rcases Nat.exists_eq_add_of_le H with ⟨d, rfl⟩
  rw [pow_add]
  have Hbasepos : 0 < (2 : _root_.Int) ^ a :=
    _root_.Int.pow_pos (n := (2 : _root_.Int)) (m := a) (by omega)
  have Hbase : 0 ≤ (2 : _root_.Int) ^ a := by omega
  have Hfacpos : 0 < (2 : _root_.Int) ^ d :=
    _root_.Int.pow_pos (n := (2 : _root_.Int)) (m := d) (by omega)
  have Hfac : (1 : _root_.Int) ≤ (2 : _root_.Int) ^ d := by omega
  calc
    (2 : _root_.Int) ^ a = (2 : _root_.Int) ^ a * 1 := by
      rw [_root_.Int.mul_one]
    _ ≤ (2 : _root_.Int) ^ a * (2 : _root_.Int) ^ d :=
      _root_.Int.mul_le_mul_of_nonneg_left Hfac Hbase

@[rocq_alias Int.zero_ext_idem]
theorem zero_ext_idem (n : _root_.Int) (x : int) (Hn : 0 ≤ n) :
    zero_ext n (zero_ext n x) = zero_ext n x := by
  by_cases Hneg : n < 0
  · omega
  apply word_ext
  simp only [zero_ext, wordZeroExt, wordRepr]
  let m : _root_.Int := (2 : _root_.Int) ^ n.toNat
  let M : _root_.Int := wordModulus 32
  have Hrange := x.intrange
  have Hu0 : 0 ≤ x.intval := by omega
  have HuM : x.intval < M := by
    simpa [M, wordModulus] using Hrange.2
  have Hmpos : 0 < m := by
    dsimp [m]
    exact _root_.Int.pow_pos (n := (2 : _root_.Int))
      (m := n.toNat) (by omega)
  have Hmne : m ≠ 0 := by omega
  by_cases Hle : n.toNat ≤ 32
  · have HmM : m ≤ M := by
      dsimp [m, M, wordModulus]
      exact two_pow_mono _ _ Hle
    have Hy0 : 0 ≤ x.intval % m :=
      _root_.Int.emod_nonneg _ Hmne
    have Hym : x.intval % m < m :=
      _root_.Int.emod_lt_of_pos _ Hmpos
    have HyM : x.intval % m < M := by omega
    have HymodM : x.intval % m % M = x.intval % m :=
      _root_.Int.emod_eq_of_lt Hy0 HyM
    have Hymodm : x.intval % m % m = x.intval % m :=
      _root_.Int.emod_eq_of_lt Hy0 Hym
    change ((x.intval % m % M) % m) % M = x.intval % m % M
    simp only [HymodM, Hymodm]
  · have HMm : M ≤ m := by
      have Hge : 32 ≤ n.toNat := by omega
      dsimp [m, M, wordModulus]
      exact two_pow_mono _ _ Hge
    have Hum : x.intval < m := by omega
    have Humodm : x.intval % m = x.intval :=
      _root_.Int.emod_eq_of_lt Hu0 Hum
    have HumodM : x.intval % M = x.intval :=
      _root_.Int.emod_eq_of_lt Hu0 HuM
    change ((x.intval % m % M) % m) % M = x.intval % m % M
    simp only [Humodm, HumodM]

@[rocq_alias Int.sign_ext_idem]
theorem sign_ext_idem (n : _root_.Int) (x : int) (Hn : 0 < n) :
    sign_ext n (sign_ext n x) = sign_ext n x := by
  by_cases HPOS : 0 < n
  · let m : _root_.Int := (2 : _root_.Int) ^ n.toNat
    let M : _root_.Int := wordModulus 32
    have Hmpos : 0 < m := by
      dsimp [m]
      exact _root_.Int.pow_pos (by omega)
    have HMpos : 0 < M := wordModulus_pos 32
    have Hx0 : 0 ≤ x.intval := by
      have Hlower := x.intrange.1
      omega
    have HxM : x.intval < M := by
      simpa [M, wordModulus] using x.intrange.2
    by_cases Hsmall : n.toNat ≤ 32
    · have HDIV : m ∣ M := by
        dsimp [m, M, wordModulus]
        exact pow_dvd_pow (2 : _root_.Int) Hsmall
      let y : _root_.Int := x.intval % m
      let z : _root_.Int := if y < m / 2 then y else y - m
      have Hy0 : 0 ≤ y := by
        dsimp [y]
        exact _root_.Int.emod_nonneg _ (by omega)
      have Hym : y < m := by
        dsimp [y]
        exact _root_.Int.emod_lt_of_pos _ Hmpos
      have Hymod : y % m = y := _root_.Int.emod_eq_of_lt Hy0 Hym
      have Hzm : z % m = y := by
        dsimp [z]
        split
        next Hlt => exact Hymod
        next Hnot =>
          calc
            (y - m) % m = (y % m - m % m) % m :=
              _root_.Int.sub_emod y m m
            _ = y := by
              rw [Hymod, _root_.Int.emod_self]
              simpa using Hymod
      have HzMm : z % M % m = y := by
        rw [_root_.Int.emod_emod_of_dvd z HDIV]
        exact Hzm
      apply word_ext
      simp only [sign_ext, wordSignExt, if_neg (by omega : ¬n ≤ 0)]
      change
        (if z % M % m < m / 2 then z % M % m else z % M % m - m) % M =
          z % M
      rw [HzMm]
    · have Hlarge : 33 ≤ n.toNat := by omega
      have Hpow : (2 : _root_.Int) ^ 33 ≤ m := by
        dsimp [m]
        exact two_pow_mono 33 n.toNat Hlarge
      have HMhalf : M ≤ m / 2 := by
        rw [_root_.Int.le_ediv_iff_mul_le (by omega)]
        change (2 : _root_.Int) ^ 32 * 2 ≤ m
        rw [← pow_succ]
        exact Hpow
      have Hxm : x.intval < m := by
        have Hhalf_le : m / 2 ≤ m :=
          _root_.Int.ediv_le_self (a := m) 2 (by omega)
        omega
      have Hhalf : x.intval < m / 2 := by omega
      have Hmodm : x.intval % m = x.intval :=
        _root_.Int.emod_eq_of_lt Hx0 Hxm
      have HSAME : sign_ext n x = x := by
        apply word_ext
        simp only [sign_ext, wordSignExt, if_neg (by omega : ¬n ≤ 0)]
        change
          (if x.intval % m < m / 2 then x.intval % m
            else x.intval % m - m) % M = x.intval
        rw [Hmodm, if_pos Hhalf]
        exact _root_.Int.emod_eq_of_lt Hx0 HxM
      rw [HSAME]
      exact HSAME
  · exact (HPOS Hn).elim

@[rocq_alias Int.sign_ext_zero_ext]
theorem sign_ext_zero_ext (n : _root_.Int) (x : int) (Hn : 0 < n) :
    sign_ext n (zero_ext n x) = sign_ext n x := by
  by_cases Hnonpos : n ≤ 0
  · omega
  apply word_ext
  simp only [sign_ext, zero_ext, wordSignExt, wordZeroExt, wordRepr,
    if_neg Hnonpos]
  let m : _root_.Int := (2 : _root_.Int) ^ n.toNat
  let M : _root_.Int := wordModulus 32
  have Hrange := x.intrange
  have Hu0 : 0 ≤ x.intval := by omega
  have HuM : x.intval < M := by
    simpa [M, wordModulus] using Hrange.2
  have Hmpos : 0 < m := by
    dsimp [m]
    exact _root_.Int.pow_pos (n := (2 : _root_.Int))
      (m := n.toNat) (by omega)
  have Hmne : m ≠ 0 := by omega
  by_cases Hle : n.toNat ≤ 32
  · have HmM : m ≤ M := by
      dsimp [m, M, wordModulus]
      exact two_pow_mono _ _ Hle
    have Hy0 : 0 ≤ x.intval % m :=
      _root_.Int.emod_nonneg _ Hmne
    have Hym : x.intval % m < m :=
      _root_.Int.emod_lt_of_pos _ Hmpos
    have HyM : x.intval % m < M := by omega
    have HymodM : x.intval % m % M = x.intval % m :=
      _root_.Int.emod_eq_of_lt Hy0 HyM
    have Hymodm : x.intval % m % m = x.intval % m :=
      _root_.Int.emod_eq_of_lt Hy0 Hym
    change
      (if (x.intval % m % M) % m < m / 2 then
          (x.intval % m % M) % m
        else (x.intval % m % M) % m - m) % M =
        (if x.intval % m < m / 2 then x.intval % m
          else x.intval % m - m) % M
    simp only [HymodM, Hymodm]
  · have HMm : M ≤ m := by
      have Hge : 32 ≤ n.toNat := by omega
      dsimp [m, M, wordModulus]
      exact two_pow_mono _ _ Hge
    have Hum : x.intval < m := by omega
    have Humodm : x.intval % m = x.intval :=
      _root_.Int.emod_eq_of_lt Hu0 Hum
    have HumodM : x.intval % M = x.intval :=
      _root_.Int.emod_eq_of_lt Hu0 HuM
    change
      (if (x.intval % m % M) % m < m / 2 then
          (x.intval % m % M) % m
        else (x.intval % m % M) % m - m) % M =
        (if x.intval % m < m / 2 then x.intval % m
          else x.intval % m - m) % M
    simp only [Humodm, HumodM]

@[rocq_alias Int.add_unsigned]
theorem add_unsigned (x y : int) :
    add x y = repr (unsigned x + unsigned y) := by
  unfold add wordAdd repr unsigned intval
  rfl

@[rocq_alias Int.add_signed]
theorem add_signed (x y : int) :
    add x y = repr (signed x + signed y) := by
  rw [add_unsigned]
  apply eqm_samerepr
  exact eqm_add _ _ _ _ (eqm_sym _ _ (eqm_signed_unsigned x))
    (eqm_sym _ _ (eqm_signed_unsigned y))

@[rocq_alias Int.add_zero]
theorem add_zero (x : int) : add x zero = x := by
  apply word_ext
  simp only [add, zero, wordAdd, repr, wordRepr]
  rw [_root_.Int.zero_emod, _root_.Int.add_zero]
  exact _root_.Int.emod_eq_of_lt x.intrange.1 x.intrange.2

@[rocq_alias Int.add_commut]
theorem add_commut (x y : int) : add x y = add y x := by
  apply word_ext
  simp only [add, wordAdd, wordRepr]
  rw [_root_.Int.add_comm]

@[rocq_alias Int.add_assoc]
theorem add_assoc (x y z : int) : add (add x y) z = add x (add y z) := by
  apply word_ext
  simp only [add, wordAdd, wordRepr]
  rw [_root_.Int.emod_add_emod, _root_.Int.add_emod_emod]
  congr 1
  omega

@[rocq_alias Int.add_neg_zero]
theorem add_neg_zero (x : int) : add x (neg x) = zero := by
  apply word_ext
  simp [add, neg, zero, wordAdd, wordNeg, repr, wordRepr]

@[rocq_alias Int.add_zero_l]
theorem add_zero_l (x : int) : add zero x = x := by
  rw [add_commut]
  exact add_zero x

@[rocq_alias Int.neg_involutive]
theorem neg_involutive (x : int) : neg (neg x) = x := by
  have HLEFT : add (neg x) (neg (neg x)) = zero := add_neg_zero (neg x)
  have HRIGHT : add (neg x) x = zero := by
    rw [add_commut]
    exact add_neg_zero x
  have H := HLEFT.trans HRIGHT.symm
  have HCANCEL := congrArg (fun z => add x z) H
  have HCANCEL' :
      add (add x (neg x)) (neg (neg x)) =
        add (add x (neg x)) x := by
    calc
      add (add x (neg x)) (neg (neg x)) =
        add x (add (neg x) (neg (neg x))) := add_assoc _ _ _
      _ = add x (add (neg x) x) := HCANCEL
      _ = add (add x (neg x)) x := (add_assoc _ _ _).symm
  rw [add_neg_zero] at HCANCEL'
  simpa only [add_zero_l] using HCANCEL'

@[rocq_alias Int.sub_zero_l]
theorem sub_zero_l (x : int) : sub x zero = x := by
  apply word_ext
  simp only [sub, zero, wordSub, repr, wordRepr]
  rw [_root_.Int.zero_emod, _root_.Int.sub_zero]
  exact _root_.Int.emod_eq_of_lt x.intrange.1 x.intrange.2

@[rocq_alias Int.sub_signed]
theorem sub_signed (x y : int) :
    sub x y = repr (signed x - signed y) := by
  unfold sub wordSub repr
  apply word_ext
  simp only [wordRepr]
  have H := (eqm_signed_unsigned x).symm.sub
    (eqm_signed_unsigned y).symm
  unfold eqm _root_.Int.ModEq modulus at H
  exact H

@[rocq_alias Int.sub_add_opp]
theorem sub_add_opp (x y : int) : sub x y = add x (neg y) := by
  apply word_ext
  simp only [sub, add, neg, wordSub, wordAdd, wordNeg, wordRepr]
  rw [_root_.Int.add_emod_emod]
  rfl

@[rocq_alias Int.sub_zero_r]
theorem sub_zero_r (x : int) : sub zero x = neg x := by
  rw [sub_add_opp, add_zero_l]

@[rocq_alias Int.sub_idem]
theorem sub_idem (x : int) : sub x x = zero := by
  apply word_ext
  simp [sub, zero, wordSub, repr, wordRepr]

@[rocq_alias Int.sub_add_l]
theorem sub_add_l (x y z : int) : sub (add x y) z = add (sub x z) y := by
  apply word_ext
  simp only [sub, add, wordSub, wordAdd, wordRepr]
  rw [_root_.Int.emod_sub_emod, _root_.Int.emod_add_emod]
  congr 1
  omega

@[rocq_alias Int.sub_add_r]
theorem sub_add_r (x y z : int) :
    sub x (add y z) = add (sub x z) (neg y) := by
  apply word_ext
  simp only [sub, add, neg, wordSub, wordAdd, wordNeg, wordRepr]
  let M := wordModulus 32
  change _root_.Int.ModEq M
    (x.intval - (y.intval + z.intval) % M)
    ((x.intval - z.intval) % M + (-y.intval) % M)
  have HYZ : _root_.Int.ModEq M ((y.intval + z.intval) % M)
      (y.intval + z.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HXZ : _root_.Int.ModEq M ((x.intval - z.intval) % M)
      (x.intval - z.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HNY : _root_.Int.ModEq M ((-y.intval) % M) (-y.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HLEFT := (_root_.Int.ModEq.refl x.intval).sub HYZ
  have HRIGHT := HXZ.add HNY
  rw [show x.intval - (y.intval + z.intval) =
      (x.intval - z.intval) + -y.intval by omega] at HLEFT
  exact HLEFT.trans HRIGHT.symm

@[rocq_alias Int.mul_commut]
theorem mul_commut (x y : int) : mul x y = mul y x := by
  apply word_ext
  simp only [mul, wordMul, wordRepr]
  rw [_root_.Int.mul_comm]

@[rocq_alias Int.mul_assoc]
theorem mul_assoc (x y z : int) : mul (mul x y) z = mul x (mul y z) := by
  apply word_ext
  simp only [mul, wordMul, wordRepr]
  have HXY : _root_.Int.ModEq (wordModulus 32)
      ((x.intval * y.intval) % wordModulus 32)
      (x.intval * y.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HYZ : _root_.Int.ModEq (wordModulus 32)
      ((y.intval * z.intval) % wordModulus 32)
      (y.intval * z.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HLEFT := HXY.mul (_root_.Int.ModEq.refl z.intval)
  have HRIGHT := (_root_.Int.ModEq.refl x.intval).mul HYZ
  rw [_root_.Int.mul_assoc] at HLEFT
  unfold _root_.Int.ModEq at HLEFT HRIGHT
  exact HLEFT.trans HRIGHT.symm

@[rocq_alias Int.mul_zero]
theorem mul_zero (x : int) : mul x zero = zero := by
  apply word_ext
  simp [mul, zero, wordMul, repr, wordRepr]

@[rocq_alias Int.mul_one]
theorem mul_one (x : int) : mul x one = x := by
  apply word_ext
  simp only [mul, one, wordMul, repr, wordRepr]
  have HXMOD : x.intval % wordModulus 32 = x.intval :=
    _root_.Int.emod_eq_of_lt x.intrange.1 x.intrange.2
  have HONEMOD : 1 % wordModulus 32 = 1 := by decide
  rw [HONEMOD, _root_.Int.mul_one, HXMOD]

@[rocq_alias Int.mul_add_distr_l]
theorem mul_add_distr_l (x y z : int) :
    mul (add x y) z = add (mul x z) (mul y z) := by
  apply word_ext
  simp only [mul, add, wordMul, wordAdd, wordRepr]
  let M := wordModulus 32
  change _root_.Int.ModEq M
    ((x.intval + y.intval) % M * z.intval)
    ((x.intval * z.intval) % M + (y.intval * z.intval) % M)
  have HXY : _root_.Int.ModEq M ((x.intval + y.intval) % M)
      (x.intval + y.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HXZ : _root_.Int.ModEq M ((x.intval * z.intval) % M)
      (x.intval * z.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HYZ : _root_.Int.ModEq M ((y.intval * z.intval) % M)
      (y.intval * z.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HLEFT := HXY.mul (_root_.Int.ModEq.refl z.intval)
  have HRIGHT := HXZ.add HYZ
  rw [_root_.Int.add_mul] at HLEFT
  exact HLEFT.trans HRIGHT.symm

@[rocq_alias Int.mul_add_distr_r]
theorem mul_add_distr_r (x y z : int) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  rw [mul_commut]
  rw [mul_add_distr_l]
  rw [mul_commut y x, mul_commut z x]

@[rocq_alias Int.modu_divu_Euclid]
theorem modu_divu_Euclid (x y : int) (HNE : y ≠ zero) :
    x = add (mul (divu x y) y) (modu x y) := by
  have HREPR (z : _root_.Int) : wordRepr 32 z = repr z := by
    unfold repr
    rfl
  calc
    x = repr (unsigned x) := (repr_unsigned x).symm
    _ = add (mul (divu x y) y) (modu x y) := by
      rw [add_unsigned]
      apply eqm_samerepr
      let x' := unsigned x
      let y' := unsigned y
      have HYNE : y' ≠ 0 := by
        intro HY
        apply HNE
        calc
          y = repr (unsigned y) := (repr_unsigned y).symm
          _ = repr 0 := congrArg repr HY
          _ = zero := rfl
      have HEUCL : x' = (x' / y') * y' + x' % y' := by
        calc
          x' = y' * (x' / y') + x' % y' :=
            Coqlib.Z_div_mod_eq x' y' (by
              have HYRANGE := unsigned_range y
              omega)
          _ = (x' / y') * y' + x' % y' := by
            rw [_root_.Int.mul_comm y' (x' / y')]
      apply eqm_trans x' ((x' / y') * y' + x' % y')
          (unsigned (mul (divu x y) y) + unsigned (modu x y))
      · exact eqm_refl2 _ _ HEUCL
      · apply eqm_add
        · unfold mul wordMul
          rw [HREPR]
          change eqm ((x' / y') * y')
            (unsigned (repr (unsigned (divu x y) * y')))
          apply eqm_unsigned_repr_r
          apply eqm_mult
          · unfold divu wordDivu
            rw [HREPR]
            exact eqm_unsigned_repr (x' / y')
          · exact eqm_refl y'
        · unfold modu wordModu
          rw [HREPR]
          exact eqm_unsigned_repr_r (x' % y') (x' % y')
            (eqm_refl (x' % y'))

@[rocq_alias Int.modu_divu]
theorem modu_divu (x y : int) (HNE : y ≠ zero) :
    modu x y = sub x (mul (divu x y) y) := by
  let qy := mul (divu x y) y
  have HEUCL : x = add qy (modu x y) := modu_divu_Euclid x y HNE
  calc
    modu x y = add zero (modu x y) := (add_zero_l _).symm
    _ = add (sub qy qy) (modu x y) := by rw [sub_idem]
    _ = sub (add qy (modu x y)) qy := (sub_add_l qy (modu x y) qy).symm
    _ = sub x qy := by rw [← HEUCL]

@[rocq_alias Int.mods_divs_Euclid]
theorem mods_divs_Euclid (x y : int) :
    x = add (mul (divs x y) y) (mods x y) := by
  have HREPR (z : _root_.Int) : wordRepr 32 z = repr z := by
    unfold repr
    rfl
  calc
    x = repr (signed x) := (repr_signed x).symm
    _ = add (mul (divs x y) y) (mods x y) := by
      rw [add_unsigned]
      apply eqm_samerepr
      let x' := signed x
      let y' := signed y
      apply eqm_trans x'
        (_root_.Int.tdiv x' y' * y' + _root_.Int.tmod x' y')
        (unsigned (mul (divs x y) y) + unsigned (mods x y))
      · apply eqm_refl2
        exact (_root_.Int.tdiv_mul_add_tmod x' y').symm
      · apply eqm_add
        · unfold mul wordMul
          rw [HREPR]
          change eqm (_root_.Int.tdiv x' y' * y')
            (unsigned (repr (unsigned (divs x y) * unsigned y)))
          apply eqm_unsigned_repr_r
          apply eqm_mult
          · unfold divs wordDivs
            rw [HREPR]
            exact eqm_unsigned_repr (_root_.Int.tdiv x' y')
          · dsimp only [y']
            exact eqm_signed_unsigned y
        · unfold mods wordMods
          rw [HREPR]
          exact eqm_unsigned_repr_r (_root_.Int.tmod x' y')
            (_root_.Int.tmod x' y') (eqm_refl _)

@[rocq_alias Int.mods_divs]
theorem mods_divs (x y : int) :
    mods x y = sub x (mul (divs x y) y) := by
  let qy := mul (divs x y) y
  have HEUCL : x = add qy (mods x y) := mods_divs_Euclid x y
  calc
    mods x y = add zero (mods x y) := (add_zero_l _).symm
    _ = add (sub qy qy) (mods x y) := by rw [sub_idem]
    _ = sub (add qy (mods x y)) qy := (sub_add_l qy (mods x y) qy).symm
    _ = sub x qy := by rw [← HEUCL]

@[rocq_alias Int.divu_one]
theorem divu_one (x : int) : divu x one = x := by
  unfold divu wordDivu
  have HONE : one.intval = 1 := by
    simpa only [unsigned, intval] using unsigned_one
  rw [HONE]
  have HD : x.intval.ediv 1 = x.intval :=
    _root_.Int.ediv_one x.intval
  rw [HD]
  simpa only [repr, unsigned, intval] using repr_unsigned x

@[rocq_alias Int.divs_one]
theorem divs_one (x : int) (H : zwordsize > 1) : divs x one = x := by
  unfold divs wordDivs
  have HONE : wordSigned one = 1 := by
    simpa only [signed] using signed_one H
  rw [HONE]
  have HD : (wordSigned x).tdiv 1 = wordSigned x :=
    _root_.Int.tdiv_one (wordSigned x)
  rw [HD]
  simpa only [repr, signed] using repr_signed x

@[rocq_alias Int.ltu_iwordsize_inv]
theorem ltu_iwordsize_inv (x : int) (H : ltu x iwordsize = true) :
    0 ≤ unsigned x ∧ unsigned x < zwordsize := by
  have HX := ltu_inv x iwordsize H
  simpa [iwordsize, zwordsize, unsigned, intval, repr, wordRepr,
    wordModulus] using HX

@[rocq_alias Int.shl_zero]
theorem shl_zero (x : int) : shl x zero = x := by
  apply word_ext
  simp only [shl, zero, wordShl, repr, wordRepr]
  have HZERO : (0 % wordModulus 32).toNat = 0 := by
    simp [wordModulus]
  rw [HZERO]
  have HSHIFT : _root_.Int.shiftLeft x.intval 0 = x.intval := by
    cases x.intval <;> rfl
  rw [HSHIFT]
  exact _root_.Int.emod_eq_of_lt x.intrange.1 x.intrange.2

@[rocq_alias Int.shl_shl]
theorem shl_shl (x y z : int)
    (HYLT : ltu y iwordsize = true)
    (HZLT : ltu z iwordsize = true)
    (HADDLT : ltu (add y z) iwordsize = true) :
    shl (shl x y) z = shl x (add y z) := by
  have HY := ltu_iwordsize_inv y HYLT
  have HZ := ltu_iwordsize_inv z HZLT
  change 0 ≤ y.intval ∧ y.intval < 32 at HY
  change 0 ≤ z.intval ∧ z.intval < 32 at HZ
  have HM : (64 : _root_.Int) < wordModulus 32 := by decide
  have HADD : (add y z).intval = y.intval + z.intval := by
    unfold add wordAdd
    simp only [wordRepr]
    apply _root_.Int.emod_eq_of_lt
    · omega
    · omega
  have HCOUNT : (add y z).intval.toNat =
      y.intval.toNat + z.intval.toNat := by
    rw [HADD]
    exact _root_.Int.toNat_add HY.1 HZ.1
  apply word_ext
  simp only [shl, wordShl, wordRepr]
  let M := wordModulus 32
  have HSHIFT (a : _root_.Int) (n : Nat) :
      _root_.Int.shiftLeft a n = a * (2 : _root_.Int) ^ n := by
    change (a <<< n) = a * (2 : _root_.Int) ^ n
    exact _root_.Int.shiftLeft_eq a n
  have HSHIFTEMOD (a : _root_.Int) (n : Nat) :
      _root_.Int.shiftLeft (a % M) n % M =
        _root_.Int.shiftLeft a n % M := by
    have HCONG : _root_.Int.ModEq M (a % M) a := by
      unfold _root_.Int.ModEq
      rw [_root_.Int.emod_emod]
    have HMUL := HCONG.mul
      (_root_.Int.ModEq.refl ((2 : _root_.Int) ^ n))
    unfold _root_.Int.ModEq at HMUL
    simpa only [HSHIFT] using HMUL
  calc
    _root_.Int.shiftLeft
          (_root_.Int.shiftLeft x.intval y.intval.toNat % M)
          z.intval.toNat % M =
        _root_.Int.shiftLeft
          (_root_.Int.shiftLeft x.intval y.intval.toNat)
          z.intval.toNat % M :=
      HSHIFTEMOD (_root_.Int.shiftLeft x.intval y.intval.toNat)
        z.intval.toNat
    _ = _root_.Int.shiftLeft x.intval
          (y.intval.toNat + z.intval.toNat) % M := by
      congr 1
      change (x.intval <<< y.intval.toNat) <<< z.intval.toNat =
        x.intval <<< (y.intval.toNat + z.intval.toNat)
      exact (_root_.Int.shiftLeft_add x.intval
        y.intval.toNat z.intval.toNat).symm
    _ = _root_.Int.shiftLeft x.intval (add y z).intval.toNat % M := by
      rw [HCOUNT]

@[rocq_alias Int.shl_mul_two_p]
theorem shl_mul_two_p (x y : int) :
    shl x y = mul x (repr (two_p (unsigned y))) := by
  apply word_ext
  have HY : 0 ≤ unsigned y := (unsigned_range y).1
  have HP : two_p (unsigned y) = (2 : _root_.Int) ^ (unsigned y).toNat := by
    unfold two_p
    exact ite_eq_right (by omega : ¬ unsigned y < 0)
  rw [HP]
  simp only [shl, mul, wordShl, wordMul, repr, wordRepr, unsigned, intval]
  have HSHIFT :
      _root_.Int.shiftLeft x.intval y.intval.toNat =
        x.intval * (2 : _root_.Int) ^ y.intval.toNat := by
    change (x.intval <<< y.intval.toNat) =
      x.intval * (2 : _root_.Int) ^ y.intval.toNat
    exact _root_.Int.shiftLeft_eq x.intval y.intval.toNat
  rw [HSHIFT]
  have HCONG : _root_.Int.ModEq (wordModulus 32)
      ((2 : _root_.Int) ^ y.intval.toNat % wordModulus 32)
      ((2 : _root_.Int) ^ y.intval.toNat) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HMUL := (_root_.Int.ModEq.refl x.intval).mul HCONG
  unfold _root_.Int.ModEq at HMUL
  exact HMUL.symm

@[rocq_alias Int.shl_mul]
theorem shl_mul (x y : int) : shl x y = mul x (shl one y) := by
  apply word_ext
  simp only [shl, mul, one, wordShl, wordMul, repr, wordRepr]
  let M := wordModulus 32
  let n := y.intval.toNat
  have HONE : 1 % M = 1 := by
    dsimp only [M]
    decide
  have HSHIFT (a : _root_.Int) :
      _root_.Int.shiftLeft a n = a * (2 : _root_.Int) ^ n := by
    change (a <<< n) = a * (2 : _root_.Int) ^ n
    exact _root_.Int.shiftLeft_eq a n
  rw [HONE, HSHIFT x.intval, HSHIFT 1]
  simp only [_root_.Int.one_mul]
  have HCONG : _root_.Int.ModEq M
      ((2 : _root_.Int) ^ n % M) ((2 : _root_.Int) ^ n) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HMUL := (_root_.Int.ModEq.refl x.intval).mul HCONG
  unfold _root_.Int.ModEq at HMUL
  exact HMUL.symm

@[rocq_alias Int.shru_zero]
theorem shru_zero (x : int) : shru x zero = x := by
  apply word_ext
  simp only [shru, zero, wordShru, repr, wordRepr]
  have HZERO : (0 % wordModulus 32).toNat = 0 := by
    simp [wordModulus]
  rw [HZERO]
  have HSHIFT : _root_.Int.shiftRight x.intval 0 = x.intval := by
    cases x.intval <;> rfl
  rw [HSHIFT]
  exact _root_.Int.emod_eq_of_lt x.intrange.1 x.intrange.2

@[rocq_alias Int.shru_div_two_p]
theorem shru_div_two_p (x y : int) :
    shru x y = repr (unsigned x / two_p (unsigned y)) := by
  apply word_ext
  simp only [shru, wordShru, repr, wordRepr, unsigned, intval]
  change (x.intval >>> y.intval.toNat) % wordModulus 32 =
    x.intval / two_p y.intval % wordModulus 32
  rw [_root_.Int.shiftRight_eq_div_pow]
  have HY : ¬y.intval < 0 := by
    have := y.intrange.1
    omega
  simp only [two_p, if_neg HY]
  rw [_root_.Int.natCast_pow]
  rfl

@[rocq_alias Int.is_power2_inv]
theorem is_power2_inv (n logn : int) (H : is_power2 n = some logn) :
    Z_is_power2 (unsigned n) = some (unsigned logn) ∧
      0 ≤ unsigned logn ∧ unsigned logn < zwordsize := by
  unfold is_power2 at H
  cases HZ : Z_is_power2 (unsigned n) with
  | none => simp [HZ] at H
  | some i =>
      simp only [HZ, Option.map_some, Option.some.injEq] at H
      subst logn
      have HIRANGE : 0 ≤ i ∧ i < zwordsize := by
        apply Z_is_power2_range zwordsize (unsigned n) i
        · unfold zwordsize
          omega
        · have HURANGE := unsigned_range n
          rw [modulus_power] at HURANGE
          exact HURANGE
        · exact HZ
      have HUI : unsigned (repr i) = i := by
        apply unsigned_repr
        constructor
        · exact HIRANGE.1
        · have HMAX : zwordsize < max_unsigned := by decide
          omega
      rw [HUI]
      exact ⟨rfl, HIRANGE⟩

@[rocq_alias Int.is_power2_rng]
theorem is_power2_rng (n logn : int) (H : is_power2 n = some logn) :
    0 ≤ unsigned logn ∧ unsigned logn < zwordsize :=
  (is_power2_inv n logn H).2

@[rocq_alias Int.is_power2_range]
theorem is_power2_range (n logn : int) (H : is_power2 n = some logn) :
    ltu logn iwordsize = true := by
  unfold ltu wordLtu
  apply decide_eq_true
  change unsigned logn < unsigned iwordsize
  unfold iwordsize
  have HWS : unsigned (repr zwordsize) = zwordsize := by
    apply unsigned_repr
    decide
  rw [HWS]
  exact (is_power2_rng n logn H).2

@[rocq_alias Int.is_power2_correct]
theorem is_power2_correct (n logn : int) (H : is_power2 n = some logn) :
    unsigned n = two_p (unsigned logn) := by
  have HI := is_power2_inv n logn H
  exact (Z_is_power2_sound (unsigned n) (unsigned logn) HI.1).1

@[rocq_alias Int.mul_pow2]
theorem mul_pow2 (x n logn : int) (H : is_power2 n = some logn) :
    mul x n = shl x logn := by
  rw [shl_mul_two_p]
  rw [← is_power2_correct n logn H]
  rw [repr_unsigned]

@[rocq_alias Int.divu_pow2]
theorem divu_pow2 (x n logn : int) (H : is_power2 n = some logn) :
    divu x n = shru x logn := by
  rw [shru_div_two_p]
  unfold divu wordDivu
  have HC := is_power2_correct n logn H
  change n.intval = two_p (unsigned logn) at HC
  rw [HC]
  unfold repr
  rfl

@[rocq_alias Int.modu_and]
theorem modu_and (x n logn : int) (H : is_power2 n = some logn) :
    modu x n = and x (sub n one) := by
  apply word_ext
  unfold modu and sub one wordModu wordAnd wordSub
  simp only [repr, wordRepr]
  have HC := is_power2_correct n logn H
  change n.intval = two_p logn.intval at HC
  have HK := is_power2_rng n logn H
  change 0 ≤ logn.intval ∧ logn.intval < zwordsize at HK
  have HONE : (1 : _root_.Int) % wordModulus 32 = 1 := by decide
  rw [HONE, HC]
  unfold two_p
  rw [if_neg (by omega)]
  have HPOWPOS : 0 < (2 : _root_.Int) ^ logn.intval.toNat :=
    _root_.Int.pow_pos (by decide)
  have HPOWLT : (2 : _root_.Int) ^ logn.intval.toNat <
      wordModulus 32 := by
    have HSTRICT := two_p_monotone_strict logn.intval 32
      ⟨HK.1, by
        unfold zwordsize at HK
        exact HK.2⟩
    unfold two_p at HSTRICT
    simp only [if_neg (by omega : ¬logn.intval < 0), if_neg (by omega :
      ¬(32 : _root_.Int) < 0)] at HSTRICT
    simpa [wordModulus] using HSTRICT
  have HMASK :
      ((2 : _root_.Int) ^ logn.intval.toNat - 1) % wordModulus 32 =
        (2 : _root_.Int) ^ logn.intval.toNat - 1 :=
    _root_.Int.emod_eq_of_lt (by omega) (by omega)
  rw [HMASK]
  have HCORE :
      x.intval % ((2 : _root_.Int) ^ logn.intval.toNat) =
        _root_.Int.land x.intval
          ((2 : _root_.Int) ^ logn.intval.toNat - 1) := by
    have HXNON : 0 ≤ x.intval := by
      have HX := x.intrange.1
      omega
    cases HXVAL : x.intval with
    | ofNat ux =>
        let k := logn.intval.toNat
        have HPOW : (2 : _root_.Int) ^ k =
            _root_.Int.ofNat (2 ^ k) :=
          (_root_.Int.natCast_pow 2 k).symm
        rw [HPOW]
        have HSUB : (_root_.Int.ofNat (2 ^ k) - 1) =
            _root_.Int.ofNat (2 ^ k - 1) :=
          (_root_.Int.ofNat_sub Nat.one_le_two_pow).symm
        rw [HSUB]
        change _root_.Int.ofNat (ux % (2 ^ k)) =
          _root_.Int.ofNat (ux &&& (2 ^ k - 1))
        exact congrArg _ (Nat.and_two_pow_sub_one_eq_mod ux k).symm
    | negSucc ux =>
        rw [HXVAL] at HXNON
        omega
  exact congrArg (fun z : _root_.Int => z % wordModulus 32) HCORE

@[rocq_alias Int.shru_lt_zero]
theorem shru_lt_zero (x : int) :
    shru x (repr (zwordsize - 1)) =
      if lt x zero then one else zero := by
  rw [shru_div_two_p]
  have HCOUNT : unsigned (repr (zwordsize - 1)) = zwordsize - 1 := by
    apply unsigned_repr
    decide
  rw [HCOUNT, ← half_modulus_power]
  have HURANGE := unsigned_range x
  have HMODHALF : modulus = 2 * half_modulus := by decide
  by_cases HLOW : unsigned x < half_modulus
  · have HQ : unsigned x / half_modulus = 0 := by
      apply (_root_.Int.ediv_eq_iff_of_pos half_modulus_pos).2
      constructor <;> simp_all
    have HSIGNED : signed x = unsigned x := by
      change (if unsigned x < half_modulus then unsigned x
        else unsigned x - modulus) = unsigned x
      rw [if_pos HLOW]
    have HLT : lt x zero = false := by
      unfold lt wordLt
      change decide (signed x < signed zero) = false
      rw [signed_zero, HSIGNED]
      simp only [decide_eq_false_iff_not]
      omega
    rw [HQ, HLT]
    rfl
  · have HQ : unsigned x / half_modulus = 1 := by
      apply (_root_.Int.ediv_eq_iff_of_pos half_modulus_pos).2
      constructor
      · simpa using (le_of_not_gt HLOW)
      · rw [HMODHALF] at HURANGE
        omega
    have HSIGNED : signed x = unsigned x - modulus := by
      change (if unsigned x < half_modulus then unsigned x
        else unsigned x - modulus) = unsigned x - modulus
      rw [if_neg HLOW]
    have HLT : lt x zero = true := by
      unfold lt wordLt
      change decide (signed x < signed zero) = true
      rw [signed_zero, HSIGNED]
      simp only [decide_eq_true_eq]
      omega
    rw [HQ, HLT]
    rfl

@[rocq_alias Int.shr_lt_zero]
theorem shr_lt_zero (x : int) :
    shr x (repr (zwordsize - 1)) =
      if lt x zero then mone else zero := by
  have HCOUNT : (repr (zwordsize - 1)).intval.toNat = 31 := by
    simp [repr, zwordsize, wordRepr, wordModulus]
  unfold shr wordShr
  rw [HCOUNT]
  cases HLT : lt x zero with
  | false =>
      simp only [Bool.false_eq_true, if_false]
      have HNONNEG : 0 ≤ signed x := by
        unfold lt wordLt at HLT
        change decide (signed x < signed zero) = false at HLT
        rw [signed_zero] at HLT
        simpa using HLT
      have HRANGE := signed_range x
      have HSHIFT : _root_.Int.shiftRight (wordSigned x) 31 = 0 := by
        have HDIV :
            _root_.Int.shiftRight (wordSigned x) 31 =
              wordSigned x / ((2 : Nat) ^ 31 : _root_.Int) :=
          _root_.Int.shiftRight_eq_div_pow (wordSigned x) 31
        rw [HDIV]
        have HPOW : ((2 : Nat) ^ 31 : _root_.Int) = 2147483648 := by
          decide
        rw [HPOW]
        apply _root_.Int.ediv_eq_zero_of_lt HNONNEG
        unfold max_signed wordMaxSigned wordHalfModulus wordModulus at HRANGE
        omega
      rw [HSHIFT]
      simp [zero, repr]
  | true =>
      simp only [if_true]
      have HNEG : signed x < 0 := by
        unfold lt wordLt at HLT
        change decide (signed x < signed zero) = true at HLT
        rw [signed_zero] at HLT
        simpa using HLT
      have HRANGE := signed_range x
      have HSHIFT : _root_.Int.shiftRight (wordSigned x) 31 = -1 := by
        have HDIV :
            _root_.Int.shiftRight (wordSigned x) 31 =
              wordSigned x / ((2 : Nat) ^ 31 : _root_.Int) :=
          _root_.Int.shiftRight_eq_div_pow (wordSigned x) 31
        rw [HDIV]
        have HPOW : ((2 : Nat) ^ 31 : _root_.Int) = 2147483648 := by
          decide
        rw [HPOW]
        apply _root_.Int.ediv_eq_neg_one_of_neg_of_le HNEG
        unfold min_signed wordMinSigned wordHalfModulus wordModulus at HRANGE
        omega
      rw [HSHIFT]
      simp [mone, repr]

@[rocq_alias Int.shru_shru]
theorem shru_shru (x y z : int)
    (HYLT : ltu y iwordsize = true)
    (HZLT : ltu z iwordsize = true)
    (HADDLT : ltu (add y z) iwordsize = true) :
    shru (shru x y) z = shru x (add y z) := by
  have HY := ltu_iwordsize_inv y HYLT
  have HZ := ltu_iwordsize_inv z HZLT
  change 0 ≤ y.intval ∧ y.intval < 32 at HY
  change 0 ≤ z.intval ∧ z.intval < 32 at HZ
  have HM : (64 : _root_.Int) < wordModulus 32 := by decide
  have HADD : (add y z).intval = y.intval + z.intval := by
    unfold add wordAdd
    simp only [wordRepr]
    apply _root_.Int.emod_eq_of_lt
    · omega
    · omega
  have HCOUNT : (add y z).intval.toNat =
      y.intval.toNat + z.intval.toNat := by
    rw [HADD]
    exact _root_.Int.toNat_add HY.1 HZ.1
  have HSHIFTRANGE :
      0 ≤ _root_.Int.shiftRight x.intval y.intval.toNat ∧
        _root_.Int.shiftRight x.intval y.intval.toNat < wordModulus 32 := by
    constructor
    · exact _root_.Int.le_shiftRight_of_nonneg x.intrange.1
    · exact lt_of_le_of_lt
        (_root_.Int.shiftRight_le_of_nonneg x.intrange.1) x.intrange.2
  have HSHIFTMOD :
      _root_.Int.shiftRight x.intval y.intval.toNat % wordModulus 32 =
        _root_.Int.shiftRight x.intval y.intval.toNat :=
    _root_.Int.emod_eq_of_lt HSHIFTRANGE.1 HSHIFTRANGE.2
  apply word_ext
  simp only [shru, wordShru, wordRepr]
  rw [HSHIFTMOD]
  calc
    _root_.Int.shiftRight
          (_root_.Int.shiftRight x.intval y.intval.toNat)
          z.intval.toNat % wordModulus 32 =
        _root_.Int.shiftRight x.intval
          (y.intval.toNat + z.intval.toNat) % wordModulus 32 := by
      congr 1
      change (x.intval >>> y.intval.toNat) >>> z.intval.toNat =
        x.intval >>> (y.intval.toNat + z.intval.toNat)
      exact (_root_.Int.shiftRight_add x.intval
        y.intval.toNat z.intval.toNat).symm
    _ = _root_.Int.shiftRight x.intval
          (add y z).intval.toNat % wordModulus 32 := by
      rw [HCOUNT]

@[rocq_alias Int.shr_zero]
theorem shr_zero (x : int) : shr x zero = x := by
  apply word_ext
  simp only [shr, zero, wordShr, repr, wordRepr]
  have HZERO : (0 % wordModulus 32).toNat = 0 := by
    simp [wordModulus]
  rw [HZERO]
  have HSHIFT : _root_.Int.shiftRight (wordSigned x) 0 = wordSigned x := by
    cases wordSigned x <;> rfl
  rw [HSHIFT]
  simpa only [repr, signed, wordRepr] using
    congrArg (fun w : int => w.intval) (repr_signed x)

@[rocq_alias Int.shr_div_two_p]
theorem shr_div_two_p (x y : int) :
    shr x y = repr (signed x / two_p (unsigned y)) := by
  apply word_ext
  simp only [shr, wordShr, repr, wordRepr, signed, unsigned, intval]
  change (wordSigned x >>> y.intval.toNat) % wordModulus 32 =
    wordSigned x / two_p y.intval % wordModulus 32
  rw [_root_.Int.shiftRight_eq_div_pow]
  have HY : ¬y.intval < 0 := by
    have := y.intrange.1
    omega
  simp only [two_p, if_neg HY]
  rw [_root_.Int.natCast_pow]
  rfl

@[rocq_alias Int.shrx_shr]
theorem shrx_shr (x y : int)
    (H : ltu y (repr (zwordsize - 1)) = true) :
    shrx x y =
      shr (if lt x zero then add x (sub (shl one y) one) else x) y := by
  let uy := unsigned y
  have HUY : 0 ≤ uy ∧ uy < zwordsize - 1 := by
    have HR := ltu_inv y (repr (zwordsize - 1)) H
    have HREPR : unsigned (repr (zwordsize - 1)) = zwordsize - 1 := by
      apply unsigned_repr
      constructor <;> decide
    rw [HREPR] at HR
    exact HR
  have HSHL : shl one y = repr (two_p uy) := by
    rw [shl_mul_two_p, mul_commut, mul_one]
  have HPOS : 0 < two_p uy := two_p_gt_ZERO uy HUY.1
  have HHALF : two_p uy < half_modulus := by
    rw [half_modulus_power]
    exact two_p_monotone_strict uy (zwordsize - 1) HUY
  have HSSH : signed (shl one y) = two_p uy := by
    rw [HSHL]
    apply signed_repr
    constructor
    · exact le_trans min_signed_neg.le HPOS.le
    · unfold max_signed wordMaxSigned half_modulus wordHalfModulus at *
      omega
  rw [shr_div_two_p]
  unfold shrx divs wordDivs
  apply word_ext
  simp only [repr, wordRepr]
  change (signed x).tdiv (signed (shl one y)) % wordModulus 32 =
    signed (if lt x zero then add x (sub (shl one y) one) else x) /
      two_p uy % wordModulus 32
  rw [HSSH]
  congr 1
  cases HLT : lt x zero with
  | false =>
      change (signed x).tdiv (two_p uy) = signed x / two_p uy
      have HNONNEG : 0 ≤ signed x := by
        unfold lt wordLt at HLT
        change decide (signed x < signed zero) = false at HLT
        rw [signed_zero] at HLT
        exact le_of_not_gt (of_decide_eq_false HLT)
      exact _root_.Int.tdiv_eq_ediv_of_nonneg HNONNEG
  | true =>
      change (signed x).tdiv (two_p uy) =
        signed (add x (sub (shl one y) one)) / two_p uy
      have HNEG : signed x < 0 := by
        unfold lt wordLt at HLT
        change decide (signed x < signed zero) = true at HLT
        rw [signed_zero] at HLT
        exact of_decide_eq_true HLT
      have HSUB : signed (sub (shl one y) one) = two_p uy - 1 := by
        rw [sub_signed, HSSH, signed_one (by decide)]
        apply signed_repr
        constructor
        · unfold min_signed wordMinSigned
          have HMIN := min_signed_neg
          unfold min_signed wordMinSigned at HMIN
          omega
        · unfold max_signed wordMaxSigned half_modulus wordHalfModulus at *
          omega
      have HADD :
          signed (add x (sub (shl one y) one)) =
            signed x + (two_p uy - 1) := by
        rw [add_signed, HSUB]
        apply signed_repr
        have HR := signed_range x
        constructor
        · omega
        · unfold max_signed wordMaxSigned half_modulus wordHalfModulus at *
          omega
      rw [HADD]
      rw [_root_.Int.tdiv_cases]
      simp only [if_neg (not_le_of_gt HNEG), if_pos HPOS.le]
      symm
      apply (_root_.Int.ediv_eq_iff_of_pos HPOS).2
      have HQ := (_root_.Int.ediv_eq_iff_of_pos HPOS).1
        (show (-signed x) / two_p uy = (-signed x) / two_p uy from rfl)
      constructor
      · rw [_root_.Int.neg_mul]
        omega
      · rw [_root_.Int.neg_mul]
        omega

@[rocq_alias Int.divs_pow2]
theorem divs_pow2 (x n logn : int) (H : is_power2 n = some logn) :
    divs x n = shrx x logn := by
  have H0 := is_power2_correct n logn H
  unfold shrx
  rw [shl_mul_two_p, mul_commut, mul_one]
  rw [← H0, repr_unsigned]

@[rocq_alias Int.shr_shr]
theorem shr_shr (x y z : int)
    (HYLT : ltu y iwordsize = true)
    (HZLT : ltu z iwordsize = true)
    (HADDLT : ltu (add y z) iwordsize = true) :
    shr (shr x y) z = shr x (add y z) := by
  have HY := ltu_iwordsize_inv y HYLT
  have HZ := ltu_iwordsize_inv z HZLT
  change 0 ≤ y.intval ∧ y.intval < 32 at HY
  change 0 ≤ z.intval ∧ z.intval < 32 at HZ
  have HM : (64 : _root_.Int) < wordModulus 32 := by decide
  have HADD : (add y z).intval = y.intval + z.intval := by
    unfold add wordAdd
    simp only [wordRepr]
    apply _root_.Int.emod_eq_of_lt
    · omega
    · omega
  have HCOUNT : (add y z).intval.toNat =
      y.intval.toNat + z.intval.toNat := by
    rw [HADD]
    exact _root_.Int.toNat_add HY.1 HZ.1
  let q := _root_.Int.shiftRight (signed x) y.intval.toNat
  have HQ : min_signed ≤ q ∧ q ≤ max_signed := by
    have HS := signed_range x
    by_cases HNONNEG : 0 ≤ signed x
    · constructor
      · have HMIN : min_signed ≤ 0 := by decide
        exact le_trans HMIN
          (_root_.Int.le_shiftRight_of_nonneg HNONNEG)
      · exact le_trans
          (_root_.Int.shiftRight_le_of_nonneg HNONNEG) HS.2
    · have HNONPOS : signed x ≤ 0 := le_of_not_ge HNONNEG
      constructor
      · exact le_trans HS.1
          (_root_.Int.le_shiftRight_of_nonpos HNONPOS)
      · have HMAX : 0 ≤ max_signed := by decide
        exact le_trans
          (_root_.Int.shiftRight_le_of_nonpos HNONPOS) HMAX
  have HQREP := signed_repr q HQ
  unfold signed repr at HQREP
  apply word_ext
  simp only [shr, wordShr, wordRepr]
  change _root_.Int.shiftRight
      (wordSigned (wordRepr 32 q)) z.intval.toNat % wordModulus 32 =
    _root_.Int.shiftRight (signed x) (add y z).intval.toNat %
      wordModulus 32
  rw [HQREP]
  calc
    _root_.Int.shiftRight q z.intval.toNat % wordModulus 32 =
        _root_.Int.shiftRight (signed x)
          (y.intval.toNat + z.intval.toNat) % wordModulus 32 := by
      congr 1
      unfold q
      change ((signed x) >>> y.intval.toNat) >>> z.intval.toNat =
        (signed x) >>> (y.intval.toNat + z.intval.toNat)
      exact (_root_.Int.shiftRight_add (signed x)
        y.intval.toNat z.intval.toNat).symm
    _ = _root_.Int.shiftRight (signed x)
          (add y z).intval.toNat % wordModulus 32 := by
      rw [HCOUNT]

@[rocq_alias Int.or_ror]
theorem or_ror (x y z : int)
    (HYLT : ltu y iwordsize = true)
    (HZLT : ltu z iwordsize = true)
    (HADD : add y z = iwordsize) :
    ror x z = or (shl x y) (shru x z) := by
  have HY := ltu_iwordsize_inv y HYLT
  have HZ := ltu_iwordsize_inv z HZLT
  change 0 ≤ y.intval ∧ y.intval < 32 at HY
  change 0 ≤ z.intval ∧ z.intval < 32 at HZ
  have HSUM : y.intval + z.intval = 32 := by
    have HEQ := congrArg (fun w : int => w.intval) HADD
    simp only [add, iwordsize, wordAdd, repr, wordRepr] at HEQ
    have HL : (y.intval + z.intval) % wordModulus 32 =
        y.intval + z.intval := by
      apply _root_.Int.emod_eq_of_lt
      · omega
      · have HM : (64 : _root_.Int) < wordModulus 32 := by decide
        omega
    have HR : (32 : _root_.Int) % wordModulus 32 = 32 := by
      apply _root_.Int.emod_eq_of_lt (by omega)
      decide
    unfold zwordsize at HEQ
    rw [HL, HR] at HEQ
    exact HEQ
  have HZMOD : z.intval % 32 = z.intval :=
    _root_.Int.emod_eq_of_lt HZ.1 HZ.2
  have HCOUNT : (32 - z.intval).toNat = y.intval.toNat := by
    have HEQ : 32 - z.intval = y.intval := by omega
    rw [HEQ]
  have HR := x.intrange
  cases HX : x.intval with
  | ofNat xn =>
      apply word_ext
      simp only [ror, wordRor, or, wordOr, shl, wordShl, shru,
        wordShru, wordRepr]
      rw [HX]
      have HNAT32 : ((32 : Nat) : _root_.Int) = 32 := by rfl
      rw [HNAT32, HZMOD, HCOUNT]
      unfold wordModulus
      change
        ((((xn >>> z.intval.toNat) ||| (xn <<< y.intval.toNat)) %
            (2 : Nat) ^ 32 : Nat) : _root_.Int) =
          (((((xn <<< y.intval.toNat) % (2 : Nat) ^ 32) |||
              ((xn >>> z.intval.toNat) % (2 : Nat) ^ 32)) %
            (2 : Nat) ^ 32 : Nat) : _root_.Int)
      congr 1
      rw [Nat.or_comm (xn >>> z.intval.toNat) (xn <<< y.intval.toNat)]
      rw [Nat.or_mod_two_pow]
      exact (Nat.mod_eq_of_lt (Nat.or_lt_two_pow
        (Nat.mod_lt _ (Nat.two_pow_pos 32))
        (Nat.mod_lt _ (Nat.two_pow_pos 32)))).symm
  | negSucc xn =>
      rw [HX] at HR
      omega

@[rocq_alias Int.zero_ext_and]
theorem zero_ext_and (n : _root_.Int) (x : int) (HN : 0 ≤ n) :
    zero_ext n x = and x (repr (two_p n - 1)) := by
  have HR := x.intrange
  cases HX : x.intval with
  | ofNat xn =>
      apply word_ext
      simp only [zero_ext, wordZeroExt, and, wordAnd, repr, wordRepr,
        two_p, if_neg (by omega : ¬n < 0)]
      rw [HX]
      unfold wordModulus
      let P : Nat := 2 ^ n.toNat
      let M : Nat := 2 ^ 32
      have HP : (2 : _root_.Int) ^ n.toNat = (P : _root_.Int) := by
        dsimp only [P]
        exact (_root_.Int.natCast_pow 2 n.toNat).symm
      have HM : (2 : _root_.Int) ^ 32 = (M : _root_.Int) := by
        dsimp only [M]
        exact (_root_.Int.natCast_pow 2 32).symm
      have HMOD (a : Nat) :
          (a : _root_.Int) % (M : _root_.Int) = (a % M : Nat) :=
        (_root_.Int.natCast_mod a M).symm
      have HMODP :
          (xn : _root_.Int) % (P : _root_.Int) = (xn % P : Nat) :=
        (_root_.Int.natCast_mod xn P).symm
      have HPONE : 1 ≤ P := by
        dsimp only [P]
        exact Nat.one_le_two_pow
      have HMASK : (P : _root_.Int) - 1 = (P - 1 : Nat) :=
        (_root_.Int.natCast_sub HPONE).symm
      have HMASKMOD :
          ((2 : _root_.Int) ^ n.toNat - 1) %
              (2 : _root_.Int) ^ 32 =
            ((P - 1) % M : Nat) := by
        rw [HP, HM, HMASK]
        exact HMOD (P - 1)
      have HLAND :
          _root_.Int.land (xn : _root_.Int)
              (((P - 1) % M : Nat) : _root_.Int) =
            (xn &&& ((P - 1) % M) : Nat) := by
        rfl
      have HRIGHT :
          _root_.Int.land (xn : _root_.Int)
                (((2 : _root_.Int) ^ n.toNat - 1) %
                  (2 : _root_.Int) ^ 32) %
              (2 : _root_.Int) ^ 32 =
            ((xn &&& ((P - 1) % M)) % M : Nat) := by
        rw [HMASKMOD, HM, HLAND]
        exact HMOD _
      have HNAT :
          (xn % P) % M = (xn &&& ((P - 1) % M)) % M := by
        dsimp only [P, M]
        calc
          (xn % 2 ^ n.toNat) % 2 ^ 32 =
              (xn &&& (2 ^ n.toNat - 1)) % 2 ^ 32 := by
            rw [Nat.and_two_pow_sub_one_eq_mod]
          _ = (xn % 2 ^ 32) &&&
              ((2 ^ n.toNat - 1) % 2 ^ 32) :=
            Nat.and_mod_two_pow
          _ = (xn % 2 ^ 32) &&&
              (((2 ^ n.toNat - 1) % 2 ^ 32) % 2 ^ 32) := by
            rw [Nat.mod_mod]
          _ = (xn &&& ((2 ^ n.toNat - 1) % 2 ^ 32)) % 2 ^ 32 :=
            (Nat.and_mod_two_pow).symm
      calc
        ((xn : _root_.Int) % (2 : _root_.Int) ^ n.toNat) %
              (2 : _root_.Int) ^ 32 =
            ((xn % P) % M : Nat) := by
          rw [HP, HM, HMODP]
          exact HMOD _
        _ = ((xn &&& ((P - 1) % M)) % M : Nat) :=
          congrArg _root_.Int.ofNat HNAT
        _ = _root_.Int.land (xn : _root_.Int)
              (((2 : _root_.Int) ^ n.toNat - 1) %
                (2 : _root_.Int) ^ 32) %
              (2 : _root_.Int) ^ 32 := HRIGHT.symm
  | negSucc xn =>
      rw [HX] at HR
      omega

@[rocq_alias Int.zero_ext_mod]
theorem zero_ext_mod (n : _root_.Int) (x : int)
    (H : 0 ≤ n ∧ n < zwordsize) :
    unsigned (zero_ext n x) = unsigned x % two_p n := by
  have HPOWLE : two_p n ≤ modulus := by
    calc
      two_p n ≤ two_p zwordsize :=
        two_p_monotone n zwordsize ⟨H.1, le_of_lt H.2⟩
      _ = modulus := modulus_power.symm
  simp only [zero_ext, wordZeroExt, unsigned, intval, wordRepr]
  unfold two_p at HPOWLE ⊢
  rw [if_neg (by omega : ¬n < 0)] at HPOWLE ⊢
  have HPOS : 0 < (2 : _root_.Int) ^ n.toNat :=
    _root_.Int.pow_pos (by decide)
  have HMODNONNEG :
      0 ≤ x.intval % (2 : _root_.Int) ^ n.toNat :=
    _root_.Int.emod_nonneg x.intval (by omega)
  have HMODLT :
      x.intval % (2 : _root_.Int) ^ n.toNat <
        (2 : _root_.Int) ^ n.toNat :=
    _root_.Int.emod_lt_of_pos x.intval HPOS
  exact _root_.Int.emod_eq_of_lt HMODNONNEG
    (lt_of_lt_of_le HMODLT HPOWLE)

@[rocq_alias Int.zero_ext_range]
theorem zero_ext_range (n : _root_.Int) (x : int)
    (H : 0 ≤ n ∧ n < zwordsize) :
    0 ≤ unsigned (zero_ext n x) ∧
      unsigned (zero_ext n x) < two_p n := by
  rw [zero_ext_mod n x H]
  have HPOS := two_p_gt_ZERO n H.1
  exact ⟨_root_.Int.emod_nonneg (unsigned x) (by omega),
    _root_.Int.emod_lt_of_pos (unsigned x) HPOS⟩

@[rocq_alias Int.sign_ext_range]
theorem sign_ext_range (n : _root_.Int) (x : int)
    (H : 0 < n ∧ n < zwordsize) :
    -two_p (n - 1) ≤ signed (sign_ext n x) ∧
      signed (sign_ext n x) < two_p (n - 1) := by
  have HDOUBLE : two_p n = 2 * two_p (n - 1) := by
    calc
      two_p n = two_p ((n - 1) + 1) := by
        congr 1
        omega
      _ = two_p (n - 1) * two_p 1 :=
        two_p_is_exp (n - 1) 1 (by omega) (by omega)
      _ = 2 * two_p (n - 1) := by
        rw [show two_p 1 = 2 by decide]
        exact mul_comm _ _
  have HPOW : (2 : _root_.Int) ^ n.toNat = two_p n := by
    unfold two_p
    rw [if_neg (by omega : ¬n < 0)]
  let P := two_p n
  let Q := two_p (n - 1)
  let y := x.intval % P
  have PPOS : 0 < P := by
    dsimp only [P]
    exact two_p_gt_ZERO n (by omega)
  have YRANGE : 0 ≤ y ∧ y < P := by
    dsimp only [y]
    exact ⟨_root_.Int.emod_nonneg x.intval (by omega),
      _root_.Int.emod_lt_of_pos x.intval PPOS⟩
  have PQ : P = 2 * Q := HDOUBLE
  have PHALF : P / 2 = Q := by omega
  let z := if y < P / 2 then y else y - P
  have ZRANGE : -Q ≤ z ∧ z < Q := by
    dsimp only [z]
    split <;> omega
  have QLE : Q ≤ half_modulus := by
    dsimp only [Q]
    rw [half_modulus_power]
    apply two_p_monotone
    constructor <;> omega
  have ZWORDRANGE : min_signed ≤ z ∧ z ≤ max_signed := by
    unfold min_signed max_signed wordMinSigned wordMaxSigned
    change -half_modulus ≤ z ∧ z ≤ half_modulus - 1
    omega
  unfold sign_ext wordSignExt
  rw [if_neg (by omega : ¬n ≤ 0)]
  dsimp only
  rw [HPOW]
  have HWORD :
      wordRepr 32
          (if x.intval % two_p n < two_p n / 2 then
            x.intval % two_p n
          else x.intval % two_p n - two_p n) = repr z := by
    dsimp only [z, y, P]
    unfold repr
    rfl
  rw [HWORD, signed_repr z ZWORDRANGE]
  exact ZRANGE

@[rocq_alias Int.one_bits_range]
theorem one_bits_range (x i : int) (HIN : i ∈ one_bits x) :
    ltu i iwordsize = true := by
  unfold one_bits at HIN
  rcases List.mem_map.mp HIN with ⟨p, HP, HEQ⟩
  subst i
  have HR := Z_one_bits_range wordsize (unsigned x) p HP
  unfold wordsize at HR
  have HPMAX : 0 ≤ p ∧ p ≤ max_unsigned := by
    constructor
    · exact HR.1
    · unfold max_unsigned wordMaxUnsigned wordModulus
      omega
  have HIWS : 0 ≤ zwordsize ∧ zwordsize ≤ max_unsigned := by
    unfold zwordsize max_unsigned wordMaxUnsigned wordModulus
    omega
  unfold ltu wordLtu
  apply decide_eq_true
  change unsigned (repr p) < unsigned iwordsize
  rw [unsigned_repr p HPMAX]
  unfold iwordsize
  rw [unsigned_repr zwordsize HIWS]
  unfold zwordsize
  exact HR.2

@[rocq_alias Int.int_of_one_bits]
def int_of_one_bits : List int → int
  | [] => zero
  | a :: b => add (shl one a) (int_of_one_bits b)

@[rocq_alias Int.one_bits_decomp]
theorem one_bits_decomp (x : int) : x = int_of_one_bits (one_bits x) := by
  have HADD (u v : _root_.Int) :
      add (repr u) (repr v) = repr (u + v) := by
    apply word_ext
    simp only [add, repr, wordAdd, wordRepr]
    exact (_root_.Int.add_emod u v (wordModulus 32)).symm
  have HCONNECT : ∀ l : List _root_.Int,
      (∀ i, i ∈ l → 0 ≤ i ∧ i < 32) →
      repr (powerserie l) = int_of_one_bits (l.map repr) := by
    intro l
    induction l with
    | nil =>
        intro HR
        rfl
    | cons a l IH =>
        intro HR
        have HA : 0 ≤ a ∧ a < 32 := HR a (by simp)
        have HT : ∀ i, i ∈ l → 0 ≤ i ∧ i < 32 := by
          intro i HI
          exact HR i (by simp [HI])
        have HAMAX : 0 ≤ a ∧ a ≤ max_unsigned := by
          constructor
          · exact HA.1
          · unfold max_unsigned wordMaxUnsigned wordModulus
            omega
        simp only [powerserie, List.map_cons, int_of_one_bits]
        rw [shl_mul_two_p]
        rw [unsigned_repr a HAMAX]
        rw [mul_commut one (repr (two_p a)), mul_one]
        rw [← IH HT]
        rw [HADD]
  have HUR := unsigned_range x
  have HPOW : unsigned x < (2 : _root_.Int) ^ wordsize := by
    unfold modulus wordModulus at HUR
    unfold wordsize
    exact HUR.2
  have HDECOMP :=
    Z_one_bits_powerserie wordsize (unsigned x) HUR.1 HPOW
  have HRANGE : ∀ i,
      i ∈ Z_one_bits wordsize (unsigned x) 0 →
      0 ≤ i ∧ i < 32 := by
    intro i HI
    have HR := Z_one_bits_range wordsize (unsigned x) i HI
    unfold wordsize at HR
    exact HR
  calc
    x = repr (unsigned x) := (repr_unsigned x).symm
    _ = repr (powerserie (Z_one_bits wordsize (unsigned x) 0)) := by
      exact congrArg repr HDECOMP
    _ = int_of_one_bits
        ((Z_one_bits wordsize (unsigned x) 0).map repr) :=
      HCONNECT _ HRANGE
    _ = int_of_one_bits (one_bits x) := by rfl

@[rocq_alias Int.lt_sub_overflow]
theorem lt_sub_overflow (x y : int) :
    xor (sub_overflow x y zero) (negative (sub x y)) =
      if lt x y then one else zero := by
  let X := signed x
  let Y := signed y
  let D := X - Y
  have RX := signed_range x
  have RY := signed_range y
  have HM : modulus = 2 * half_modulus := by decide
  have HMIN : min_signed = -half_modulus := by rfl
  have HMAX : max_signed = half_modulus - 1 := by rfl
  have HHPOS : 0 < half_modulus := half_modulus_pos
  rw [HMIN, HMAX] at RX RY
  have HDLOW : -modulus < D := by
    unfold D X Y
    omega
  have HDHIGH : D < modulus := by
    unfold D X Y
    omega
  by_cases HD0 : 0 ≤ D
  · have HLTXY : lt x y = false := by
      unfold lt wordLt
      change decide (X < Y) = false
      apply decide_eq_false
      unfold D at HD0
      omega
    by_cases HDH : D < half_modulus
    · have HSUB : signed (sub x y) = D := by
        rw [sub_signed]
        change signed (repr D) = D
        apply signed_repr
        constructor
        · rw [HMIN]
          omega
        · rw [HMAX]
          omega
      have HOVER : sub_overflow x y zero = zero := by
        unfold sub_overflow
        rw [signed_zero]
        rw [_root_.Int.sub_zero]
        change
          (if decide (min_signed ≤ D) && decide (D ≤ max_signed) then
            zero
          else one) = zero
        have HLO : decide (min_signed ≤ D) = true := by
          apply decide_eq_true
          rw [HMIN]
          omega
        have HHI : decide (D ≤ max_signed) = true := by
          apply decide_eq_true
          rw [HMAX]
          omega
        simp only [HLO, HHI, Bool.and_self, Bool.true_eq, if_true]
      have HNEG : negative (sub x y) = zero := by
        unfold negative
        have HLT : lt (sub x y) zero = false := by
          unfold lt wordLt
          change decide (signed (sub x y) < signed zero) = false
          rw [signed_zero, HSUB]
          exact decide_eq_false (by omega)
        simp only [HLT, Bool.false_eq_true, if_false]
      simp only [HOVER, HNEG, HLTXY, Bool.false_eq_true, if_false]
      exact xor_zero zero
    · have HEMOD : D % modulus = D :=
        _root_.Int.emod_eq_of_lt HD0 HDHIGH
      have HSUB : signed (sub x y) = D - modulus := by
        rw [sub_signed]
        change signed (repr D) = D - modulus
        rw [signed_repr_eq, HEMOD, if_neg HDH]
      have HOVER : sub_overflow x y zero = one := by
        unfold sub_overflow
        rw [signed_zero]
        rw [_root_.Int.sub_zero]
        change
          (if decide (min_signed ≤ D) && decide (D ≤ max_signed) then
            zero
          else one) = one
        have HHI : decide (D ≤ max_signed) = false := by
          apply decide_eq_false
          rw [HMAX]
          omega
        simp only [HHI, Bool.and_false, Bool.false_eq_true, if_false]
      have HNEG : negative (sub x y) = one := by
        unfold negative
        have HLT : lt (sub x y) zero = true := by
          unfold lt wordLt
          change decide (signed (sub x y) < signed zero) = true
          rw [signed_zero, HSUB]
          apply decide_eq_true
          omega
        simp only [HLT, Bool.true_eq, if_true]
      simp only [HOVER, HNEG, HLTXY, Bool.false_eq_true, if_false]
      exact xor_idem one
  · have HDNEG : D < 0 := lt_of_not_ge HD0
    have HLTXY : lt x y = true := by
      unfold lt wordLt
      change decide (X < Y) = true
      apply decide_eq_true
      unfold D at HDNEG
      omega
    by_cases HDMIN : D < -half_modulus
    · have HEMOD : D % modulus = D + modulus := by
        rw [_root_.Int.emod_eq_add_self_emod]
        apply _root_.Int.emod_eq_of_lt
        · omega
        · omega
      have HSUB : signed (sub x y) = D + modulus := by
        rw [sub_signed]
        change signed (repr D) = D + modulus
        rw [signed_repr_eq, HEMOD]
        rw [if_pos (by omega)]
      have HOVER : sub_overflow x y zero = one := by
        unfold sub_overflow
        rw [signed_zero]
        rw [_root_.Int.sub_zero]
        change
          (if decide (min_signed ≤ D) && decide (D ≤ max_signed) then
            zero
          else one) = one
        have HLO : decide (min_signed ≤ D) = false := by
          apply decide_eq_false
          rw [HMIN]
          exact not_le_of_gt HDMIN
        simp only [HLO, Bool.false_and, Bool.false_eq_true, if_false]
      have HNEG : negative (sub x y) = zero := by
        unfold negative
        have HLT : lt (sub x y) zero = false := by
          unfold lt wordLt
          change decide (signed (sub x y) < signed zero) = false
          rw [signed_zero, HSUB]
          apply decide_eq_false
          omega
        simp only [HLT, Bool.false_eq_true, if_false]
      simp only [HOVER, HNEG, HLTXY, Bool.true_eq, if_true]
      exact xor_zero one
    · have HSUB : signed (sub x y) = D := by
        rw [sub_signed]
        change signed (repr D) = D
        apply signed_repr
        constructor
        · rw [HMIN]
          exact le_of_not_gt HDMIN
        · rw [HMAX]
          omega
      have HOVER : sub_overflow x y zero = zero := by
        unfold sub_overflow
        rw [signed_zero]
        rw [_root_.Int.sub_zero]
        change
          (if decide (min_signed ≤ D) && decide (D ≤ max_signed) then
            zero
          else one) = zero
        have HLO : decide (min_signed ≤ D) = true := by
          apply decide_eq_true
          rw [HMIN]
          exact le_of_not_gt HDMIN
        have HHI : decide (D ≤ max_signed) = true := by
          apply decide_eq_true
          rw [HMAX]
          omega
        simp only [HLO, HHI, Bool.and_self, Bool.true_eq, if_true]
      have HNEG : negative (sub x y) = one := by
        unfold negative
        have HLT : lt (sub x y) zero = true := by
          unfold lt wordLt
          change decide (signed (sub x y) < signed zero) = true
          rw [signed_zero, HSUB]
          exact decide_eq_true HDNEG
        simp only [HLT, Bool.true_eq, if_true]
      simp only [HOVER, HNEG, HLTXY, Bool.true_eq, if_true]
      exact xor_zero_l one

@[rocq_alias Int.signed_eq]
theorem signed_eq (x y : int) :
    eq x y = decide (signed x = signed y) := by
  by_cases HXY : x = y
  · subst y
    simp [eq, wordEq]
  · have HINT : x.intval ≠ y.intval := by
      intro H
      exact HXY (word_ext x y H)
    have HSIGNED : signed x ≠ signed y := by
      intro H
      apply HXY
      rw [← repr_signed x, ← repr_signed y, H]
    simp [eq, wordEq, HINT, HSIGNED]

@[rocq_alias Int.not_lt]
theorem not_lt (x y : int) :
    (!lt y x) = (lt x y || eq x y) := by
  rw [signed_eq]
  unfold lt wordLt
  refine (@Bool.eq_iff_iff (!decide (signed y < signed x))
    (decide (signed x < signed y) ||
      decide (signed x = signed y))).mpr ?_
  rw [Bool.not_eq]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro H
    have HREV : ¬ signed y < signed x := by
      intro HLT
      exact H (decide_eq_true HLT)
    omega
  · intro H HDEC
    have HREV : signed y < signed x := of_decide_eq_true HDEC
    rcases H with HLT | HEQ <;> omega

@[rocq_alias Int.lt_not]
theorem lt_not (x y : int) :
    lt y x = ((!lt x y) && (!eq x y)) := by
  rw [← Bool.not_or, ← not_lt x y, Bool.not_not]

@[rocq_alias Int.not_ltu]
theorem not_ltu (x y : int) :
    (!ltu y x) = (ltu x y || eq x y) := by
  unfold ltu wordLtu eq wordEq
  refine (@Bool.eq_iff_iff (!decide (x.intval > y.intval))
    (decide (x.intval < y.intval) ||
      decide (x.intval = y.intval))).mpr ?_
  rw [Bool.not_eq]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro H
    have HREV : ¬ x.intval > y.intval := by
      intro HLT
      exact H (decide_eq_true HLT)
    omega
  · intro H HDEC
    have HREV : x.intval > y.intval := of_decide_eq_true HDEC
    rcases H with HLT | HEQ <;> omega

@[rocq_alias Int.ltu_not]
theorem ltu_not (x y : int) :
    ltu y x = ((!ltu x y) && (!eq x y)) := by
  rw [← Bool.not_or, ← not_ltu x y, Bool.not_not]

end Int

@[rocq_alias int]
abbrev int := Int.int

namespace Byte

@[irreducible, rocq_alias Wordsize_8.wordsize]
def wordsize : Nat := 8

@[rocq_alias Byte.int]
abbrev int := word 8

@[match_pattern, rocq_alias Byte.mkint]
abbrev mkint (intval : _root_.Int)
    (intrange : -1 < intval ∧ intval < (2 : _root_.Int) ^ 8) : int :=
  word.mk intval intrange

@[rocq_alias Byte.intval]
def intval (n : int) : _root_.Int := n.intval

@[rocq_alias Byte.unsigned]
def unsigned (n : int) : _root_.Int := intval n

@[rocq_alias Byte.modulus]
def modulus : _root_.Int := wordModulus 8

@[irreducible, rocq_alias Byte.repr]
def repr (x : _root_.Int) : int := wordRepr 8 x

@[rocq_alias Byte.unsigned_range]
theorem unsigned_range (i : int) :
    0 ≤ unsigned i ∧ unsigned i < modulus := by
  have HRANGE := i.intrange
  constructor
  · unfold unsigned intval
    omega
  · simpa only [unsigned, intval, modulus, wordModulus] using HRANGE.2

@[rocq_alias Byte.eqm_samerepr]
theorem eqm_samerepr (x y : _root_.Int)
    (H : _root_.Int.ModEq modulus x y) : repr x = repr y := by
  apply word_ext
  unfold _root_.Int.ModEq at H
  simpa only [repr, wordRepr, modulus] using H

@[rocq_alias Byte.zero]
def zero : int := repr 0

@[rocq_alias Byte.unsigned_zero]
theorem unsigned_zero : unsigned zero = 0 := by
  unfold zero unsigned intval repr wordRepr
  simp [wordModulus]

end Byte

@[rocq_alias byte]
abbrev byte := Byte.int

namespace Int64

@[irreducible, rocq_alias Wordsize_64.wordsize]
def wordsize : Nat := 64

@[rocq_alias Int64.int]
abbrev int := word 64

@[match_pattern, rocq_alias Int64.mkint]
abbrev mkint (intval : _root_.Int)
    (intrange : -1 < intval ∧ intval < (2 : _root_.Int) ^ 64) : int :=
  word.mk intval intrange

@[rocq_alias Int64.intval]
def intval (n : int) : _root_.Int := n.intval

@[rocq_alias Int64.zwordsize]
def zwordsize : _root_.Int := 64

@[rocq_alias Int64.modulus]
def modulus : _root_.Int := wordModulus 64

@[rocq_alias Int64.half_modulus]
def half_modulus : _root_.Int := wordHalfModulus 64

@[rocq_alias Int64.max_unsigned]
def max_unsigned : _root_.Int := wordMaxUnsigned 64

@[rocq_alias Int64.max_signed]
def max_signed : _root_.Int := wordMaxSigned 64

@[rocq_alias Int64.min_signed]
def min_signed : _root_.Int := wordMinSigned 64

@[rocq_alias Int64.modulus_power]
theorem modulus_power : modulus = two_p zwordsize := by
  decide

@[rocq_alias Int64.modulus_pos]
theorem modulus_pos : 0 < modulus := by
  decide

@[rocq_alias Int64.half_modulus_power]
theorem half_modulus_power : half_modulus = two_p (zwordsize - 1) := by
  decide

@[rocq_alias Int64.half_modulus_pos]
theorem half_modulus_pos : 0 < half_modulus := by
  decide

@[rocq_alias Int64.unsigned]
def unsigned (n : int) : _root_.Int := intval n

@[rocq_alias Int64.signed]
def signed (n : int) : _root_.Int := wordSigned n

@[irreducible, rocq_alias Int64.repr]
def repr (x : _root_.Int) : int := wordRepr 64 x

@[rocq_alias Int64.zero]
def zero : int := repr 0

@[rocq_alias Int64.one]
def one : int := repr 1

@[rocq_alias Int64.mone]
def mone : int := repr (-1)

@[rocq_alias Int64.eq]
def eq (x y : int) : Bool := wordEq x y

@[rocq_alias Int64.lt]
def lt (x y : int) : Bool := wordLt x y

@[rocq_alias Int64.ltu]
def ltu (x y : int) : Bool := wordLtu x y

@[rocq_alias Int64.neg]
def neg (x : int) : int := wordNeg x

@[rocq_alias Int64.add]
def add (x y : int) : int := wordAdd x y

@[rocq_alias Int64.sub]
def sub (x y : int) : int := wordSub x y

@[rocq_alias Int64.mul]
def mul (x y : int) : int := wordMul x y

@[rocq_alias Int64.negative]
def negative (x : int) : int :=
  if lt x zero then one else zero

@[rocq_alias Int64.sub_overflow]
def sub_overflow (x y bin : int) : int :=
  let s := signed x - signed y - signed bin
  if decide (min_signed ≤ s) && decide (s ≤ max_signed) then zero else one

@[rocq_alias Int64.mulhu]
def mulhu (x y : int) : int := wordMulhu x y

@[rocq_alias Int64.mulhs]
def mulhs (x y : int) : int := wordMulhs x y

@[rocq_alias Int64.mul']
def mul' (x y : ClightPlus.Int.int) : int :=
  repr (ClightPlus.Int.unsigned x * ClightPlus.Int.unsigned y)

@[rocq_alias Int64.divs]
def divs (x y : int) : int := wordDivs x y

@[rocq_alias Int64.mods]
def mods (x y : int) : int := wordMods x y

@[rocq_alias Int64.divu]
def divu (x y : int) : int := wordDivu x y

@[rocq_alias Int64.modu]
def modu (x y : int) : int := wordModu x y

@[rocq_alias Int64.and]
def and (x y : int) : int := wordAnd x y

@[rocq_alias Int64.or]
def or (x y : int) : int := wordOr x y

@[rocq_alias Int64.xor]
def xor (x y : int) : int := wordXor x y

@[rocq_alias Int64.and_commut]
theorem and_commut (x y : int) : and x y = and y x := by
  unfold and wordAnd
  congr 1
  cases x.intval <;> cases y.intval <;>
    simp [_root_.Int.land, Nat.and_comm, Nat.or_comm]

@[rocq_alias Int64.and_assoc]
theorem and_assoc (x y z : int) :
    and (and x y) z = and x (and y z) :=
  wordAnd_assoc x y z

@[rocq_alias Int64.and_zero]
theorem and_zero (x : int) : and x zero = zero := by
  have HR := x.intrange
  cases HX : x.intval with
  | ofNat n =>
      rw [HX] at HR
      apply word_ext
      simp [and, zero, wordAnd, repr, wordRepr, _root_.Int.land, HX]
  | negSucc n =>
      rw [HX] at HR
      omega

@[rocq_alias Int64.and_mone]
theorem and_mone (x : int) : and x mone = x := by
  have HR := x.intrange
  cases HX : x.intval with
  | ofNat n =>
      rw [HX] at HR
      have HN : n < 2 ^ 64 := by
        exact _root_.Int.ofNat_lt.mp (by
          simpa only [_root_.Int.natCast_pow] using! HR.2)
      have HMONE :
        (-1 : _root_.Int) % wordModulus 64 =
            ((2 ^ 64 - 1 : Nat) : _root_.Int) := by
        unfold wordModulus
        decide
      have HAND : n &&& (2 ^ 64 - 1) = n :=
        Nat.and_two_pow_sub_one_of_lt_two_pow HN
      apply word_ext
      simp only [and, mone, wordAnd, repr, wordRepr]
      rw [HMONE, HX]
      simp only [_root_.Int.land]
      rw [HAND]
      exact _root_.Int.emod_eq_of_lt (by omega) HR.2
  | negSucc n =>
      rw [HX] at HR
      omega

@[rocq_alias Int64.and_idem]
theorem and_idem (x : int) : and x x = x := by
  apply word_ext
  unfold and wordAnd
  have HR := x.intrange
  cases HX : x.intval with
  | ofNat n =>
      rw [HX] at HR
      simp only [_root_.Int.land, Nat.and_self, wordRepr]
      exact _root_.Int.emod_eq_of_lt (by omega) HR.2
  | negSucc n =>
      rw [HX] at HR
      omega

@[rocq_alias Int64.or_commut]
theorem or_commut (x y : int) : or x y = or y x := by
  unfold or wordOr
  congr 1
  cases x.intval <;> cases y.intval <;>
    simp [_root_.Int.lor, Nat.or_comm, Nat.and_comm]

@[rocq_alias Int64.or_assoc]
theorem or_assoc (x y z : int) :
    or (or x y) z = or x (or y z) :=
  wordOr_assoc x y z

@[rocq_alias Int64.or_zero]
theorem or_zero (x : int) : or x zero = x := by
  have HR := x.intrange
  cases HX : x.intval with
  | ofNat n =>
      rw [HX] at HR
      apply word_ext
      simp [or, zero, wordOr, repr, wordRepr, _root_.Int.lor, HX]
      exact _root_.Int.emod_eq_of_lt (by omega) HR.2
  | negSucc n =>
      rw [HX] at HR
      omega

@[rocq_alias Int64.or_mone]
theorem or_mone (x : int) : or x mone = mone := by
  have HR := x.intrange
  cases HX : x.intval with
  | ofNat n =>
      rw [HX] at HR
      have HN : n < 2 ^ 64 := by
        exact _root_.Int.ofNat_lt.mp (by
          simpa only [_root_.Int.natCast_pow] using! HR.2)
      have HMONE :
        (-1 : _root_.Int) % wordModulus 64 =
            ((2 ^ 64 - 1 : Nat) : _root_.Int) := by
        unfold wordModulus
        decide
      have HOR : n ||| (2 ^ 64 - 1) = 2 ^ 64 - 1 := by
        apply Nat.eq_of_testBit_eq
        intro bit
        simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
        by_cases HBIT : bit < 64
        · simp [HBIT]
        · have HPOW : 2 ^ 64 ≤ 2 ^ bit :=
            Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
          have HNB : n < 2 ^ bit := lt_of_lt_of_le HN HPOW
          have HTEST : n.testBit bit = false := Nat.testBit_lt_two_pow HNB
          simp [HBIT, HTEST]
      apply word_ext
      simp only [or, mone, wordOr, repr, wordRepr]
      rw [HMONE, HX]
      simp only [_root_.Int.lor]
      rw [HOR]
      exact _root_.Int.emod_eq_of_lt (by omega) (by
        unfold wordModulus
        decide)
  | negSucc n =>
      rw [HX] at HR
      omega

@[rocq_alias Int64.or_idem]
theorem or_idem (x : int) : or x x = x := by
  apply word_ext
  unfold or wordOr
  have HR := x.intrange
  cases HX : x.intval with
  | ofNat n =>
      rw [HX] at HR
      simp only [_root_.Int.lor, Nat.or_self, wordRepr]
      exact _root_.Int.emod_eq_of_lt (by omega) HR.2
  | negSucc n =>
      rw [HX] at HR
      omega

@[rocq_alias Int64.xor_commut]
theorem xor_commut (x y : int) : xor x y = xor y x := by
  unfold xor wordXor
  congr 1
  cases x.intval <;> cases y.intval <;>
    simp [_root_.Int.xor, Nat.xor_comm]

@[rocq_alias Int64.xor_assoc]
theorem xor_assoc (x y z : int) :
    xor (xor x y) z = xor x (xor y z) :=
  wordXor_assoc x y z

@[rocq_alias Int64.xor_idem]
theorem xor_idem (x : int) : xor x x = zero := by
  apply word_ext
  unfold xor zero wordXor repr
  simp only [wordRepr]
  have Hx := x.intrange
  cases hx : x.intval with
  | ofNat xn => simp [_root_.Int.xor, Nat.xor_self]
  | negSucc xn =>
      rw [hx] at Hx
      omega

@[rocq_alias Int64.xor_zero]
theorem xor_zero (x : int) : xor x zero = x := by
  apply word_ext
  simp only [xor, zero, wordXor, repr, wordRepr]
  have Hnonneg : 0 ≤ x.intval := by
    have H := x.intrange.1
    omega
  have Hlt := x.intrange.2
  cases h : x.intval with
  | ofNat n =>
      rw [h] at Hnonneg Hlt
      simp only [_root_.Int.xor, _root_.Int.zero_emod, Nat.xor_zero]
      exact _root_.Int.emod_eq_of_lt Hnonneg
        (by simpa [wordModulus] using Hlt)
  | negSucc n =>
      rw [h] at Hnonneg
      omega

@[rocq_alias Int64.xor_zero_l]
theorem xor_zero_l (x : int) : xor zero x = x := by
  rw [xor_commut]
  exact xor_zero x

@[rocq_alias Int64.not]
def not (x : int) : int := wordNot x

@[rocq_alias Int64.not_involutive]
theorem not_involutive (x : int) : not (not x) = x := by
  unfold not wordNot
  rw [wordXor_assoc]
  rw [show wordXor (wordRepr 64 (-1)) (wordRepr 64 (-1)) = zero from
    xor_idem _]
  exact xor_zero x

@[rocq_alias Int64.shl]
def shl (x y : int) : int := wordShl x y

@[rocq_alias Int64.shru]
def shru (x y : int) : int := wordShru x y

@[rocq_alias Int64.shr]
def shr (x y : int) : int := wordShr x y

@[rocq_alias Int64.rol]
def rol (x y : int) : int := wordRol x y

@[rocq_alias Int64.ror]
def ror (x y : int) : int := wordRor x y

@[rocq_alias Int64.rolm]
def rolm (x a m : int) : int := and (rol x a) m

@[rocq_alias Int64.shl']
def shl' (x : int) (y : ClightPlus.Int.int) : int :=
  repr (_root_.Int.shiftLeft (unsigned x) (ClightPlus.Int.unsigned y).toNat)

@[rocq_alias Int64.shru']
def shru' (x : int) (y : ClightPlus.Int.int) : int :=
  repr (_root_.Int.shiftRight (unsigned x) (ClightPlus.Int.unsigned y).toNat)

@[rocq_alias Int64.shr']
def shr' (x : int) (y : ClightPlus.Int.int) : int :=
  repr (_root_.Int.shiftRight (signed x) (ClightPlus.Int.unsigned y).toNat)

@[rocq_alias Int64.shrx']
def shrx' (x : int) (y : ClightPlus.Int.int) : int :=
  divs x (shl' one y)

@[rocq_alias Int64.iwordsize]
def iwordsize : int := repr zwordsize

@[rocq_alias Int64.iwordsize']
def iwordsize' : ClightPlus.Int.int := ClightPlus.Int.repr zwordsize

@[rocq_alias Int64.one_bits']
def one_bits' (x : int) : List ClightPlus.Int.int :=
  (Z_one_bits wordsize (unsigned x) 0).map ClightPlus.Int.repr

@[rocq_alias Int64.one_bits'_range]
theorem one_bits'_range (x : int) (i : ClightPlus.Int.int)
    (HIN : i ∈ one_bits' x) :
    ClightPlus.Int.ltu i iwordsize' = true := by
  unfold one_bits' at HIN
  rcases List.mem_map.mp HIN with ⟨p, HP, HEQ⟩
  subst i
  have HR := Z_one_bits_range wordsize (unsigned x) p HP
  unfold wordsize at HR
  have HPMAX : 0 ≤ p ∧ p ≤ ClightPlus.Int.max_unsigned := by
    constructor
    · exact HR.1
    · unfold ClightPlus.Int.max_unsigned wordMaxUnsigned wordModulus
      omega
  have HIWS : 0 ≤ zwordsize ∧
      zwordsize ≤ ClightPlus.Int.max_unsigned := by
    unfold zwordsize ClightPlus.Int.max_unsigned wordMaxUnsigned wordModulus
    omega
  unfold ClightPlus.Int.ltu wordLtu
  apply decide_eq_true
  change ClightPlus.Int.unsigned (ClightPlus.Int.repr p) <
    ClightPlus.Int.unsigned iwordsize'
  rw [ClightPlus.Int.unsigned_repr p HPMAX]
  unfold iwordsize'
  rw [ClightPlus.Int.unsigned_repr zwordsize HIWS]
  unfold zwordsize
  exact HR.2

@[rocq_alias Int64.is_power2]
def is_power2 (x : int) : Option int :=
  (Z_is_power2 (unsigned x)).map repr

@[rocq_alias Int64.is_power2']
def is_power2' (x : int) : Option ClightPlus.Int.int :=
  match Z_one_bits wordsize (unsigned x) 0 with
  | [i] => some (ClightPlus.Int.repr i)
  | _ => none

@[rocq_alias Int64.loword]
def loword (n : int) : ClightPlus.Int.int := ClightPlus.Int.repr (unsigned n)

@[rocq_alias Int64.hiword]
def hiword (n : int) : ClightPlus.Int.int :=
  ClightPlus.Int.repr (unsigned (shru n (repr ClightPlus.Int.zwordsize)))

@[rocq_alias Int64.ofwords]
def ofwords (hi lo : ClightPlus.Int.int) : int :=
  or (shl (repr (ClightPlus.Int.unsigned hi))
      (repr ClightPlus.Int.zwordsize))
    (repr (ClightPlus.Int.unsigned lo))

@[rocq_alias Int64.lo_ofwords]
theorem lo_ofwords (hi lo : ClightPlus.Int.int) :
    loword (ofwords hi lo) = lo := by
  apply word_ext
  have HHI := hi.intrange
  have HLO := lo.intrange
  have HHI0 : 0 ≤ hi.intval := by omega
  have HLO0 : 0 ≤ lo.intval := by omega
  unfold loword ofwords or shl repr unsigned intval
  simp only [wordOr, wordShl, wordRepr, ClightPlus.Int.repr,
    ClightPlus.Int.unsigned, ClightPlus.Int.intval]
  rw [_root_.Int.emod_eq_of_lt HHI0
    (by unfold wordModulus at *; omega)]
  rw [_root_.Int.emod_eq_of_lt HLO0
    (by unfold wordModulus at *; omega)]
  have H32 : (ClightPlus.Int.zwordsize : _root_.Int) % wordModulus 64 =
      ClightPlus.Int.zwordsize := by
    apply _root_.Int.emod_eq_of_lt
    · simp [ClightPlus.Int.zwordsize]
    · simp [ClightPlus.Int.zwordsize, wordModulus]
  rw [H32]
  cases HHIval : hi.intval with
  | negSucc hn => omega
  | ofNat hn =>
      cases HLOval : lo.intval with
      | negSucc ln => omega
      | ofNat ln =>
          have POW32 : (2 : _root_.Int) ^ 32 =
              _root_.Int.ofNat ((2 : Nat) ^ 32) :=
            (_root_.Int.natCast_pow 2 32).symm
          have POW64 : (2 : _root_.Int) ^ 64 =
              _root_.Int.ofNat ((2 : Nat) ^ 64) :=
            (_root_.Int.natCast_pow 2 64).symm
          have HHIN : hn < 2 ^ 32 := by
            have H := HHI.2
            rw [HHIval, POW32] at H
            exact _root_.Int.ofNat_lt.mp H
          have HLON : ln < 2 ^ 32 := by
            have H := HLO.2
            rw [HLOval, POW32] at H
            exact _root_.Int.ofNat_lt.mp H
          have HSHIFTN : hn <<< 32 < 2 ^ 64 := by
            rw [Nat.shiftLeft_eq]
            omega
          have HSHIFT_MOD :
              (_root_.Int.ofNat (hn <<< 32)) % wordModulus 64 =
                _root_.Int.ofNat (hn <<< 32) := by
            apply _root_.Int.emod_eq_of_lt
            · exact _root_.Int.natCast_nonneg _
            · unfold wordModulus
              rw [POW64]
              exact _root_.Int.ofNat_lt.mpr HSHIFTN
          have T32 : (32 : _root_.Int).toNat = 32 := rfl
          simp only [ClightPlus.Int.zwordsize, T32, _root_.Int.shiftLeft,
            HSHIFT_MOD, _root_.Int.lor]
          have HDIV : wordModulus 32 ∣ wordModulus 64 := by
            unfold wordModulus
            use (2 : _root_.Int) ^ 32
            rw [← pow_add]
          rw [_root_.Int.emod_emod_of_dvd _ HDIV]
          have NATMOD : (hn <<< 32 ||| ln) % 2 ^ 32 = ln := by
            rw [Nat.or_mod_two_pow]
            rw [Nat.mod_eq_of_lt HLON]
            rw [Nat.shiftLeft_eq, Nat.mul_mod]
            simp
          unfold wordModulus
          rw [POW32]
          calc
            _root_.Int.ofNat (hn <<< 32 ||| ln) %
                _root_.Int.ofNat ((2 : Nat) ^ 32) =
              _root_.Int.ofNat ((hn <<< 32 ||| ln) % 2 ^ 32) :=
                (_root_.Int.natCast_emod _ _).symm
            _ = _root_.Int.ofNat ln := congrArg _root_.Int.ofNat NATMOD

@[rocq_alias Int64.hi_ofwords]
theorem hi_ofwords (hi lo : ClightPlus.Int.int) :
    hiword (ofwords hi lo) = hi := by
  apply word_ext
  have HHI := hi.intrange
  have HLO := lo.intrange
  have HHI0 : 0 ≤ hi.intval := by omega
  have HLO0 : 0 ≤ lo.intval := by omega
  unfold hiword ofwords or shl shru repr unsigned intval
  simp only [wordOr, wordShl, wordShru, wordRepr, ClightPlus.Int.repr,
    ClightPlus.Int.unsigned, ClightPlus.Int.intval]
  rw [_root_.Int.emod_eq_of_lt HHI0
    (by unfold wordModulus at *; omega)]
  rw [_root_.Int.emod_eq_of_lt HLO0
    (by unfold wordModulus at *; omega)]
  have H32 : (ClightPlus.Int.zwordsize : _root_.Int) % wordModulus 64 =
      ClightPlus.Int.zwordsize := by
    apply _root_.Int.emod_eq_of_lt
    · simp [ClightPlus.Int.zwordsize]
    · simp [ClightPlus.Int.zwordsize, wordModulus]
  rw [H32]
  cases HHIval : hi.intval with
  | negSucc hn => omega
  | ofNat hn =>
      cases HLOval : lo.intval with
      | negSucc ln => omega
      | ofNat ln =>
          have POW32 : (2 : _root_.Int) ^ 32 =
              _root_.Int.ofNat ((2 : Nat) ^ 32) :=
            (_root_.Int.natCast_pow 2 32).symm
          have POW64 : (2 : _root_.Int) ^ 64 =
              _root_.Int.ofNat ((2 : Nat) ^ 64) :=
            (_root_.Int.natCast_pow 2 64).symm
          have HHIN : hn < 2 ^ 32 := by
            have H := HHI.2
            rw [HHIval, POW32] at H
            exact _root_.Int.ofNat_lt.mp H
          have HLON : ln < 2 ^ 32 := by
            have H := HLO.2
            rw [HLOval, POW32] at H
            exact _root_.Int.ofNat_lt.mp H
          have HSHIFTN : hn <<< 32 < 2 ^ 64 := by
            rw [Nat.shiftLeft_eq]
            omega
          have HSHIFT_MOD :
              (_root_.Int.ofNat (hn <<< 32)) % wordModulus 64 =
                _root_.Int.ofNat (hn <<< 32) := by
            apply _root_.Int.emod_eq_of_lt
            · exact _root_.Int.natCast_nonneg _
            · unfold wordModulus
              rw [POW64]
              exact _root_.Int.ofNat_lt.mpr HSHIFTN
          have T32 : (32 : _root_.Int).toNat = 32 := rfl
          simp only [ClightPlus.Int.zwordsize, T32, _root_.Int.shiftLeft,
            HSHIFT_MOD, _root_.Int.lor]
          have HLON64 : ln < 2 ^ 64 := by omega
          have HORLT : hn <<< 32 ||| ln < 2 ^ 64 :=
            Nat.or_lt_two_pow HSHIFTN HLON64
          have HOR_MOD :
              ((hn <<< 32 ||| ln : Nat) : _root_.Int) % wordModulus 64 =
                ((hn <<< 32 ||| ln : Nat) : _root_.Int) := by
            apply _root_.Int.emod_eq_of_lt
            · exact _root_.Int.natCast_nonneg _
            · unfold wordModulus
              rw [POW64]
              simpa only [← _root_.Int.ofNat_eq_natCast] using
                (_root_.Int.ofNat_lt.mpr HORLT)
          rw [HOR_MOD]
          simp only [_root_.Int.shiftRight]
          have HSHR : (hn <<< 32 ||| ln) >>> 32 = hn := by
            rw [Nat.shiftRight_or_distrib, Nat.shiftLeft_shiftRight,
              Nat.shiftRight_eq_zero ln 32 HLON, Nat.or_zero]
          rw [HSHR]
          have HNMOD64 :
              _root_.Int.ofNat hn % wordModulus 64 =
                _root_.Int.ofNat hn := by
            apply _root_.Int.emod_eq_of_lt
            · exact _root_.Int.natCast_nonneg _
            · unfold wordModulus
              rw [POW64]
              exact _root_.Int.ofNat_lt.mpr (by omega)
          have HNMOD32 :
              _root_.Int.ofNat hn % wordModulus 32 =
                _root_.Int.ofNat hn := by
            apply _root_.Int.emod_eq_of_lt
            · exact _root_.Int.natCast_nonneg _
            · unfold wordModulus
              rw [POW32]
              exact _root_.Int.ofNat_lt.mpr HHIN
          rw [HNMOD64, HNMOD32]

@[rocq_alias Int64.ofwords_recompose]
theorem ofwords_recompose (n : int) :
    ofwords (hiword n) (loword n) = n := by
  apply word_ext
  have HN := n.intrange
  have HN0 : 0 ≤ n.intval := by omega
  unfold ofwords hiword loword or shl shru repr unsigned intval
  simp only [wordOr, wordShl, wordShru, wordRepr, ClightPlus.Int.repr,
    ClightPlus.Int.unsigned, ClightPlus.Int.intval]
  have H32 : (ClightPlus.Int.zwordsize : _root_.Int) % wordModulus 64 =
      ClightPlus.Int.zwordsize := by
    apply _root_.Int.emod_eq_of_lt
    · simp [ClightPlus.Int.zwordsize]
    · simp [ClightPlus.Int.zwordsize, wordModulus]
  rw [H32]
  cases HNval : n.intval with
  | negSucc nn => omega
  | ofNat nn =>
      have POW32 : (2 : _root_.Int) ^ 32 =
          _root_.Int.ofNat ((2 : Nat) ^ 32) :=
        (_root_.Int.natCast_pow 2 32).symm
      have POW64 : (2 : _root_.Int) ^ 64 =
          _root_.Int.ofNat ((2 : Nat) ^ 64) :=
        (_root_.Int.natCast_pow 2 64).symm
      have HNN : nn < 2 ^ 64 := by
        have H := HN.2
        rw [HNval, POW64] at H
        exact _root_.Int.ofNat_lt.mp H
      have T32 : (32 : _root_.Int).toNat = 32 := rfl
      simp only [ClightPlus.Int.zwordsize, T32, _root_.Int.shiftRight]
      have HHI : nn >>> 32 < 2 ^ 32 := by
        rw [Nat.shiftRight_eq_div_pow]
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 32)).mpr
        rw [← Nat.pow_add]
        change nn < 2 ^ 64
        exact HNN
      have HLO : nn % 2 ^ 32 < 2 ^ 32 :=
        Nat.mod_lt _ (Nat.two_pow_pos 32)
      have HHI_MOD64 :
          _root_.Int.ofNat (nn >>> 32) % wordModulus 64 =
            _root_.Int.ofNat (nn >>> 32) := by
        apply _root_.Int.emod_eq_of_lt
        · exact _root_.Int.natCast_nonneg _
        · unfold wordModulus
          rw [POW64]
          exact _root_.Int.ofNat_lt.mpr (by omega)
      have HHI_MOD32 :
          _root_.Int.ofNat (nn >>> 32) % wordModulus 32 =
            _root_.Int.ofNat (nn >>> 32) := by
        apply _root_.Int.emod_eq_of_lt
        · exact _root_.Int.natCast_nonneg _
        · unfold wordModulus
          rw [POW32]
          exact _root_.Int.ofNat_lt.mpr HHI
      have HLOW :
          _root_.Int.ofNat nn % wordModulus 32 =
            _root_.Int.ofNat (nn % 2 ^ 32) := by
        unfold wordModulus
        rw [POW32]
        exact (_root_.Int.natCast_emod nn (2 ^ 32)).symm
      have HLO_MOD64 :
          _root_.Int.ofNat (nn % 2 ^ 32) % wordModulus 64 =
            _root_.Int.ofNat (nn % 2 ^ 32) := by
        apply _root_.Int.emod_eq_of_lt
        · exact _root_.Int.natCast_nonneg _
        · unfold wordModulus
          rw [POW64]
          exact _root_.Int.ofNat_lt.mpr (by omega)
      rw [HHI_MOD64, HHI_MOD32, HHI_MOD64, HLOW, HLO_MOD64]
      simp only [_root_.Int.shiftLeft]
      have HSHIFT : (nn >>> 32) <<< 32 < 2 ^ 64 := by
        rw [Nat.shiftLeft_eq]
        have HDECOMP := Nat.div_add_mod nn (2 ^ 32)
        rw [Nat.shiftRight_eq_div_pow]
        omega
      have HSHIFT_MOD :
          _root_.Int.ofNat ((nn >>> 32) <<< 32) % wordModulus 64 =
            _root_.Int.ofNat ((nn >>> 32) <<< 32) := by
        apply _root_.Int.emod_eq_of_lt
        · exact _root_.Int.natCast_nonneg _
        · unfold wordModulus
          rw [POW64]
          exact _root_.Int.ofNat_lt.mpr HSHIFT
      rw [HSHIFT_MOD]
      simp only [_root_.Int.lor]
      have HORLT :
          (nn >>> 32) <<< 32 ||| nn % 2 ^ 32 < 2 ^ 64 :=
        Nat.or_lt_two_pow HSHIFT (by omega)
      have HOR_MOD :
          ((nn >>> 32) <<< 32 ||| nn % 2 ^ 32 : Nat) % 2 ^ 64 =
            ((nn >>> 32) <<< 32 ||| nn % 2 ^ 32 : Nat) :=
        Nat.mod_eq_of_lt HORLT
      unfold wordModulus
      rw [POW64]
      calc
        _root_.Int.ofNat ((nn >>> 32) <<< 32 ||| nn % 2 ^ 32) %
            _root_.Int.ofNat (2 ^ 64) =
          _root_.Int.ofNat
            (((nn >>> 32) <<< 32 ||| nn % 2 ^ 32) % 2 ^ 64) :=
              (_root_.Int.natCast_emod _ _).symm
        _ = _root_.Int.ofNat ((nn >>> 32) <<< 32 ||| nn % 2 ^ 32) := by
          rw [HOR_MOD]
        _ = _root_.Int.ofNat
            ((nn >>> 32) <<< 32 + nn % 2 ^ 32) := by
          rw [Nat.shiftLeft_add_eq_or_of_lt HLO]
        _ = _root_.Int.ofNat nn := by
          congr 1
          rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
          simpa only [Nat.mul_comm] using Nat.div_add_mod nn (2 ^ 32)

@[rocq_alias Int64.ofwords_add]
theorem ofwords_add (lo hi : ClightPlus.Int.int) :
    ofwords hi lo =
      repr (ClightPlus.Int.unsigned hi * two_p 32 +
        ClightPlus.Int.unsigned lo) := by
  apply word_ext
  have HHI := hi.intrange
  have HLO := lo.intrange
  have HHI0 : 0 ≤ hi.intval := by omega
  have HLO0 : 0 ≤ lo.intval := by omega
  unfold ofwords or shl repr
  simp only [wordOr, wordShl, wordRepr,
    ClightPlus.Int.unsigned, ClightPlus.Int.intval]
  rw [_root_.Int.emod_eq_of_lt HHI0
    (by unfold wordModulus at *; omega)]
  rw [_root_.Int.emod_eq_of_lt HLO0
    (by unfold wordModulus at *; omega)]
  have H32 : (ClightPlus.Int.zwordsize : _root_.Int) % wordModulus 64 =
      ClightPlus.Int.zwordsize := by
    apply _root_.Int.emod_eq_of_lt
    · simp [ClightPlus.Int.zwordsize]
    · simp [ClightPlus.Int.zwordsize, wordModulus]
  rw [H32]
  cases HHIval : hi.intval with
  | negSucc hn => omega
  | ofNat hn =>
      cases HLOval : lo.intval with
      | negSucc ln => omega
      | ofNat ln =>
          have POW32 : (2 : _root_.Int) ^ 32 =
              _root_.Int.ofNat ((2 : Nat) ^ 32) :=
            (_root_.Int.natCast_pow 2 32).symm
          have POW64 : (2 : _root_.Int) ^ 64 =
              _root_.Int.ofNat ((2 : Nat) ^ 64) :=
            (_root_.Int.natCast_pow 2 64).symm
          have HHIN : hn < 2 ^ 32 := by
            have H := HHI.2
            rw [HHIval, POW32] at H
            exact _root_.Int.ofNat_lt.mp H
          have HLON : ln < 2 ^ 32 := by
            have H := HLO.2
            rw [HLOval, POW32] at H
            exact _root_.Int.ofNat_lt.mp H
          have HSHIFTN : hn <<< 32 < 2 ^ 64 := by
            rw [Nat.shiftLeft_eq]
            omega
          have HSHIFT_MOD :
              _root_.Int.ofNat (hn <<< 32) % wordModulus 64 =
                _root_.Int.ofNat (hn <<< 32) := by
            apply _root_.Int.emod_eq_of_lt
            · exact _root_.Int.natCast_nonneg _
            · unfold wordModulus
              rw [POW64]
              exact _root_.Int.ofNat_lt.mpr HSHIFTN
          have T32 : (32 : _root_.Int).toNat = 32 := rfl
          simp only [ClightPlus.Int.zwordsize, T32,
            _root_.Int.shiftLeft, HSHIFT_MOD, two_p,
            show ¬(32 : _root_.Int) < 0 by omega, if_false]
          simp only [_root_.Int.lor]
          rw [POW32]
          change _root_.Int.ofNat (hn <<< 32 ||| ln) % wordModulus 64 =
            _root_.Int.ofNat (hn * 2 ^ 32 + ln) % wordModulus 64
          rw [← Nat.shiftLeft_eq]
          rw [Nat.shiftLeft_add_eq_or_of_lt HLON]

@[rocq_alias Int64.ofwords_add']
theorem ofwords_add' (lo hi : ClightPlus.Int.int) :
    unsigned (ofwords hi lo) =
      ClightPlus.Int.unsigned hi * two_p 32 +
        ClightPlus.Int.unsigned lo := by
  rw [ofwords_add]
  have HHI := ClightPlus.Int.unsigned_range hi
  have HLO := ClightPlus.Int.unsigned_range lo
  have POW32 : two_p 32 = 4294967296 := by decide
  rw [POW32]
  unfold ClightPlus.Int.modulus wordModulus at HHI HLO
  change 0 ≤ ClightPlus.Int.unsigned hi ∧
    ClightPlus.Int.unsigned hi < 4294967296 at HHI
  change 0 ≤ ClightPlus.Int.unsigned lo ∧
    ClightPlus.Int.unsigned lo < 4294967296 at HLO
  unfold unsigned intval repr wordRepr
  apply _root_.Int.emod_eq_of_lt
  · omega
  · unfold wordModulus
    change ClightPlus.Int.unsigned hi * 4294967296 +
      ClightPlus.Int.unsigned lo < 18446744073709551616
    omega

@[rocq_alias Int64.cmp]
def cmp (c : comparison) (x y : int) : Bool := wordCmp c x y

@[rocq_alias Int64.zero_ext]
def zero_ext (n : _root_.Int) (x : int) : int := wordZeroExt n x

@[rocq_alias Int64.sign_ext]
def sign_ext (n : _root_.Int) (x : int) : int := wordSignExt n x

@[rocq_alias Int64.cmpu]
def cmpu (c : comparison) (x y : int) : Bool := wordCmpu c x y

@[rocq_alias Int64.negate_cmp]
theorem negate_cmp (c : comparison) (x y : int) :
    cmp (negate_comparison c) x y = !(cmp c x y) := by
  cases c <;> simp [cmp, wordCmp, negate_comparison]

@[rocq_alias Int64.negate_cmpu]
theorem negate_cmpu (c : comparison) (x y : int) :
    cmpu (negate_comparison c) x y = !(cmpu c x y) := by
  cases c <;> simp [cmpu, wordCmpu, negate_comparison]

@[rocq_alias Int64.swap_cmp]
theorem swap_cmp (c : comparison) (x y : int) :
    cmp (swap_comparison c) x y = cmp c y x := by
  cases c <;> simp [cmp, wordCmp, swap_comparison, wordEq, eq_comm]

@[rocq_alias Int64.swap_cmpu]
theorem swap_cmpu (c : comparison) (x y : int) :
    cmpu (swap_comparison c) x y = cmpu c y x := by
  cases c <;> simp [cmpu, wordCmpu, swap_comparison, wordEq, eq_comm]

@[rocq_alias Int64.divmodu2]
def divmodu2 (nhi nlo d : int) : Option (int × int) :=
  wordDivmodu2 nhi nlo d

@[rocq_alias Int64.divmods2]
def divmods2 (nhi nlo d : int) : Option (int × int) :=
  wordDivmods2 nhi nlo d

@[rocq_alias Int64.unsigned_range]
theorem unsigned_range (i : int) :
    0 ≤ unsigned i ∧ unsigned i < modulus := by
  constructor
  · have H := i.intrange.1
    simp only [unsigned, intval] at *
    omega
  · simpa only [unsigned, intval, modulus, wordModulus] using
      i.intrange.2

@[rocq_alias Int64.unsigned_range_2]
theorem unsigned_range_2 (i : int) :
    0 ≤ unsigned i ∧ unsigned i ≤ max_unsigned := by
  have H := unsigned_range i
  constructor
  · exact H.1
  · unfold max_unsigned wordMaxUnsigned modulus at *
    omega

@[rocq_alias Int64.divmodu2_divu_modu]
theorem divmodu2_divu_modu (n d : int) (H : d ≠ zero) :
    divmodu2 zero n d = some (divu n d, modu n d) := by
  unfold divmodu2 wordDivmodu2
  have HD : d ≠ wordRepr 64 0 := by
    simpa [zero, repr] using H
  rw [if_neg HD]
  have HZERO : zero.intval = 0 := by
    simp [zero, repr, wordRepr, wordModulus]
  simp only [HZERO, _root_.Int.zero_mul, _root_.Int.zero_add]
  have HQ : n.intval / d.intval ≤ wordMaxUnsigned 64 := by
    have HDIV := _root_.Int.ediv_le_self d.intval n.intrange.1
    have HMAX : n.intval ≤ wordMaxUnsigned 64 := (unsigned_range_2 n).2
    exact le_trans HDIV HMAX
  rw [if_pos (by simpa using HQ)]
  rfl

@[rocq_alias Int64.ltu_inv]
theorem ltu_inv (x y : int) (H : ltu x y = true) :
    0 ≤ unsigned x ∧ unsigned x < unsigned y := by
  constructor
  · exact (unsigned_range x).1
  · unfold ltu wordLtu at H
    exact of_decide_eq_true H

@[rocq_alias Int64.unsigned_repr]
theorem unsigned_repr (z : _root_.Int)
    (H : 0 ≤ z ∧ z ≤ max_unsigned) : unsigned (repr z) = z := by
  have Hlt : z < modulus := by
    unfold max_unsigned wordMaxUnsigned at H
    unfold modulus
    omega
  simp only [unsigned, intval, repr, wordRepr]
  exact _root_.Int.emod_eq_of_lt H.1 Hlt

@[rocq_alias Int64.unsigned_repr_eq]
theorem unsigned_repr_eq (z : _root_.Int) :
    unsigned (repr z) = z % modulus := by
  unfold unsigned intval repr modulus wordRepr wordModulus
  rfl

@[rocq_alias Int64.signed_repr_eq]
theorem signed_repr_eq (z : _root_.Int) :
    signed (repr z) =
      if z % modulus < half_modulus then z % modulus
      else z % modulus - modulus := by
  change (if unsigned (repr z) < half_modulus then unsigned (repr z)
    else unsigned (repr z) - modulus) = _
  rw [unsigned_repr_eq]

@[rocq_alias Int64.min_signed_neg]
theorem min_signed_neg : min_signed < 0 := by
  decide

@[rocq_alias Int64.signed_range]
theorem signed_range (i : int) :
    min_signed ≤ signed i ∧ signed i ≤ max_signed := by
  have HI := i.intrange
  simp only [signed, wordSigned, min_signed, max_signed, wordMinSigned,
    wordMaxSigned, wordHalfModulus, wordModulus] at HI ⊢
  have HPOW : (2 : _root_.Int) ^ 64 = 18446744073709551616 := by decide
  have HHALF : (18446744073709551616 : _root_.Int) / 2 =
      9223372036854775808 := by decide
  simp only [HPOW, HHALF] at HI ⊢
  split <;> omega

@[rocq_alias Int64.signed_repr]
theorem signed_repr (z : _root_.Int)
    (H : min_signed ≤ z ∧ z ≤ max_signed) :
    signed (repr z) = z := by
  simp only [signed, wordSigned, repr, wordRepr, min_signed, max_signed,
    wordMinSigned, wordMaxSigned, wordHalfModulus, wordModulus] at H ⊢
  have hpow : (2 : _root_.Int) ^ 64 = 18446744073709551616 := by decide
  have hhalf : (18446744073709551616 : _root_.Int) / 2 =
      9223372036854775808 := by decide
  rw [hpow, hhalf] at H ⊢
  by_cases Hz : 0 ≤ z
  · rw [_root_.Int.emod_eq_of_lt Hz (by omega)]
    rw [if_pos (by omega)]
  · have Hemod : z % 18446744073709551616 =
        z + 18446744073709551616 := by
      rw [_root_.Int.emod_eq_add_self_emod]
      rw [_root_.Int.emod_eq_of_lt (by omega) (by omega)]
    rw [Hemod, if_neg (by omega)]
    omega

@[rocq_alias Int64.signed_zero]
theorem signed_zero : signed zero = 0 := by
  unfold zero
  apply signed_repr
  constructor
  · exact le_of_lt min_signed_neg
  · decide

@[rocq_alias Int64.signed_mone]
theorem signed_mone : signed mone = -1 := by
  unfold mone
  apply signed_repr
  constructor <;> decide

@[rocq_alias Int64.unsigned_signed]
theorem unsigned_signed (n : int) :
    unsigned n = if lt n zero then signed n + modulus else signed n := by
  have HU := unsigned_range n
  change 0 ≤ n.intval ∧ n.intval < wordModulus 64 at HU
  change unsigned n =
    if decide (signed n < signed zero) = true then
      signed n + modulus else signed n
  rw [signed_zero]
  unfold signed wordSigned unsigned intval modulus
  by_cases HHALF : n.intval < wordHalfModulus 64
  · rw [if_pos HHALF]
    have HNONNEG : 0 ≤ n.intval := HU.1
    simp [HNONNEG]
  · rw [if_neg HHALF]
    have HMOD : wordModulus 64 = 18446744073709551616 := by decide
    have HHALFVAL : wordHalfModulus 64 = 9223372036854775808 := by decide
    simp only [HMOD, HHALFVAL] at HU HHALF ⊢
    have HNEG : n.intval - 18446744073709551616 < 0 := by omega
    simp [HNEG]

@[rocq_alias Int64.unsigned_zero]
theorem unsigned_zero : unsigned zero = 0 := by
  unfold zero
  rw [unsigned_repr_eq]
  simp

@[rocq_alias Int64.unsigned_one]
theorem unsigned_one : unsigned one = 1 := by
  unfold one
  rw [unsigned_repr_eq]
  decide

@[rocq_alias Int64.one_not_zero]
theorem one_not_zero : one ≠ zero := by
  intro H
  have HU := congrArg unsigned H
  rw [unsigned_one, unsigned_zero] at HU
  omega

@[rocq_alias Int64.unsigned_mone]
theorem unsigned_mone : unsigned mone = modulus - 1 := by
  unfold mone
  rw [unsigned_repr_eq]
  unfold modulus wordModulus
  decide

@[rocq_alias Int64.eqm]
def eqm (x y : _root_.Int) : Prop :=
  _root_.Int.ModEq modulus x y

@[rocq_alias Int64.eqm_refl]
theorem eqm_refl (x : _root_.Int) : eqm x x :=
  _root_.Int.ModEq.refl x

@[rocq_alias Int64.eqm_refl2]
theorem eqm_refl2 (x y : _root_.Int) (H : x = y) : eqm x y := by
  subst y
  exact eqm_refl x

@[rocq_alias Int64.eqm_sym]
theorem eqm_sym (x y : _root_.Int) (H : eqm x y) : eqm y x :=
  H.symm

@[rocq_alias Int64.eqm_trans]
theorem eqm_trans (x y z : _root_.Int) (HXY : eqm x y) (HYZ : eqm y z) :
    eqm x z :=
  HXY.trans HYZ

@[rocq_alias Int64.eqm_add]
theorem eqm_add (a b c d : _root_.Int) (HAB : eqm a b)
    (HCD : eqm c d) : eqm (a + c) (b + d) :=
  HAB.add HCD

@[rocq_alias Int64.eqm_mult]
theorem eqm_mult (a b c d : _root_.Int) (HAB : eqm a b)
    (HCD : eqm c d) : eqm (a * c) (b * d) :=
  HAB.mul HCD

@[rocq_alias Int64.eqm_samerepr]
theorem eqm_samerepr (x y : _root_.Int) (H : eqm x y) :
    repr x = repr y := by
  apply word_ext
  unfold eqm _root_.Int.ModEq at H
  simpa only [repr, wordRepr, modulus] using H

@[rocq_alias Int64.eqm_unsigned_repr]
theorem eqm_unsigned_repr (z : _root_.Int) :
    eqm z (unsigned (repr z)) := by
  unfold eqm _root_.Int.ModEq
  rw [unsigned_repr_eq]
  rw [_root_.Int.emod_emod]

@[rocq_alias Int64.eqm_unsigned_repr_l]
theorem eqm_unsigned_repr_l (a b : _root_.Int) (H : eqm a b) :
    eqm (unsigned (repr a)) b :=
  (eqm_unsigned_repr a).symm.trans H

@[rocq_alias Int64.eqm_unsigned_repr_r]
theorem eqm_unsigned_repr_r (a b : _root_.Int) (H : eqm a b) :
    eqm a (unsigned (repr b)) :=
  H.trans (eqm_unsigned_repr b)

@[rocq_alias Int64.eqm_signed_unsigned]
theorem eqm_signed_unsigned (x : int) : eqm (signed x) (unsigned x) := by
  unfold eqm signed unsigned wordSigned intval
  split
  · exact _root_.Int.ModEq.refl _
  · unfold _root_.Int.ModEq modulus wordModulus
    rw [_root_.Int.sub_emod, _root_.Int.emod_self]
    simp

@[rocq_alias Int64.repr_unsigned]
theorem repr_unsigned (i : int) : repr (unsigned i) = i := by
  apply word_ext
  simp only [repr, unsigned, intval, wordRepr]
  exact _root_.Int.emod_eq_of_lt i.intrange.1 i.intrange.2

@[rocq_alias Int64.repr_signed]
theorem repr_signed (i : int) : repr (signed i) = i := by
  calc
    repr (signed i) = repr (unsigned i) := by
      apply eqm_samerepr
      unfold eqm signed unsigned wordSigned intval
      split
      · exact _root_.Int.ModEq.refl _
      · unfold _root_.Int.ModEq modulus wordModulus
        rw [_root_.Int.sub_emod, _root_.Int.emod_self]
        simp
    _ = i := repr_unsigned i

@[rocq_alias Int64.divmods2_divs_mods]
theorem divmods2_divs_mods (n d : int)
    (H : d ≠ zero)
    (H0 : n ≠ repr min_signed ∨ d ≠ mone) :
    divmods2 (if lt n zero then mone else zero) n d =
      some (divs n d, mods n d) := by
  unfold divmods2 wordDivmods2
  have HDword : d ≠ wordRepr 64 0 := by
    simpa [zero, repr] using H
  rw [if_neg HDword]
  generalize HNdef :
    wordSigned (if lt n zero = true then mone else zero) *
      wordModulus 64 + n.intval = N
  generalize HDdef : wordSigned d = D
  have HD : D ≠ 0 := by
    intro HD0
    apply H
    calc
      d = repr (signed d) := (repr_signed d).symm
      _ = repr 0 := congrArg repr (HDdef.trans HD0)
      _ = zero := rfl
  have HN : N = signed n := by
    rw [← HNdef]
    change
      signed (if lt n zero = true then mone else zero) * modulus +
          unsigned n =
        signed n
    cases HLT : lt n zero with
    | false =>
        simp only [Bool.false_eq_true, if_false]
        rw [signed_zero, unsigned_signed, HLT]
        simp
    | true =>
        simp only [if_true]
        rw [signed_mone, unsigned_signed, HLT]
        simp
  have Hoverflow : N ≠ wordMinSigned 64 ∨ D ≠ -1 := by
    rcases H0 with Hn | Hd
    · left
      intro HNmin
      apply Hn
      calc
        n = repr (signed n) := (repr_signed n).symm
        _ = repr (wordMinSigned 64) := by rw [← HN, HNmin]
        _ = repr min_signed := by rfl
    · right
      intro HDmone
      apply Hd
      calc
        d = repr (signed d) := (repr_signed d).symm
        _ = repr (-1) := congrArg repr (HDdef.trans HDmone)
        _ = mone := rfl
  have HNrange :
      (-9223372036854775808 : _root_.Int) ≤ N ∧
        N ≤ 9223372036854775807 := by
    rw [HN]
    simpa [min_signed, max_signed, wordMinSigned, wordMaxSigned,
      wordHalfModulus, wordModulus] using signed_range n
  have Hoverflow' :
      N ≠ (-9223372036854775808 : _root_.Int) ∨ D ≠ -1 := by
    simpa [wordMinSigned, wordHalfModulus, wordModulus] using Hoverflow
  have HQ :
      (-9223372036854775808 : _root_.Int) ≤ N.tdiv D ∧
        N.tdiv D ≤ 9223372036854775807 := by
    by_cases HD1 : D = 1
    · rw [HD1]
      simpa using HNrange
    by_cases HDm1 : D = -1
    · have HNne : N ≠ (-9223372036854775808 : _root_.Int) := by
        rcases Hoverflow' with HNne | Hfalse
        · exact HNne
        · exact (Hfalse HDm1).elim
      have HQneg : N.tdiv D = -N := by
        rw [HDm1, _root_.Int.tdiv_neg, _root_.Int.tdiv_one]
      rw [HQneg]
      omega
    have HDabs : 1 < D.natAbs := by
      cases D with
      | ofNat d' => omega
      | negSucc d' => omega
    have HNabs : N.natAbs ≤ 9223372036854775808 := by
      cases N with
      | ofNat n' => omega
      | negSucc n' => omega
    have HQabs : (N.tdiv D).natAbs < 9223372036854775808 := by
      rw [_root_.Int.natAbs_tdiv]
      calc
        N.natAbs / D.natAbs ≤ 9223372036854775808 / D.natAbs :=
          Nat.div_le_div_right HNabs
        _ < 9223372036854775808 := Nat.div_lt_self (by omega) HDabs
    have HQabsZ :
        ((N.tdiv D).natAbs : _root_.Int) < 9223372036854775808 :=
      _root_.Int.ofNat_lt.mpr HQabs
    constructor
    · have Hlower := _root_.Int.le_natAbs (a := -(N.tdiv D))
      rw [_root_.Int.natAbs_neg] at Hlower
      omega
    · have Hupper := _root_.Int.le_natAbs (a := N.tdiv D)
      omega
  have HQ' :
      wordMinSigned 64 ≤ N.tdiv D ∧
        N.tdiv D ≤ wordMaxSigned 64 := by
    simpa [wordMinSigned, wordMaxSigned, wordHalfModulus, wordModulus]
      using HQ
  rw [if_pos (by simp [HQ'.1, HQ'.2])]
  unfold divs mods wordDivs wordMods
  rw [HN, ← HDdef]
  rfl

@[rocq_alias Int64.eq_true]
theorem eq_true (x : int) : eq x x = true := by
  simp [eq, wordEq]

@[rocq_alias Int64.same_if_eq]
theorem same_if_eq (x y : int) (H : eq x y = true) : x = y := by
  apply word_ext
  simpa [eq, wordEq, unsigned, intval] using H

@[rocq_alias Int64.eq_false]
theorem eq_false (x y : int) (H : x ≠ y) : eq x y = false := by
  cases HEQ : eq x y with
  | false => rfl
  | true => exact False.elim (H (same_if_eq x y HEQ))

@[rocq_alias Int64.eq_spec]
theorem eq_spec (x y : int) :
    if eq x y then x = y else x ≠ y := by
  unfold eq wordEq
  split
  · rename_i h
    exact word_ext x y (of_decide_eq_true h)
  · rename_i h
    intro hxy
    subst y
    simp at h

@[rocq_alias Int64.add_unsigned]
theorem add_unsigned (x y : int) :
    add x y = repr (unsigned x + unsigned y) := by
  unfold add wordAdd repr unsigned intval
  rfl

@[rocq_alias Int64.add_signed]
theorem add_signed (x y : int) :
    add x y = repr (signed x + signed y) := by
  rw [add_unsigned]
  apply eqm_samerepr
  exact eqm_add _ _ _ _ (eqm_sym _ _ (eqm_signed_unsigned x))
    (eqm_sym _ _ (eqm_signed_unsigned y))

@[rocq_alias Int64.add_zero]
theorem add_zero (x : int) : add x zero = x := by
  apply word_ext
  simp only [add, zero, wordAdd, repr, wordRepr]
  rw [_root_.Int.zero_emod, _root_.Int.add_zero]
  exact _root_.Int.emod_eq_of_lt x.intrange.1 x.intrange.2

@[rocq_alias Int64.add_commut]
theorem add_commut (x y : int) : add x y = add y x := by
  apply word_ext
  simp only [add, wordAdd, wordRepr]
  rw [_root_.Int.add_comm]

@[rocq_alias Int64.add_assoc]
theorem add_assoc (x y z : int) : add (add x y) z = add x (add y z) := by
  apply word_ext
  simp only [add, wordAdd, wordRepr]
  rw [_root_.Int.emod_add_emod, _root_.Int.add_emod_emod]
  congr 1
  omega

@[rocq_alias Int64.add_neg_zero]
theorem add_neg_zero (x : int) : add x (neg x) = zero := by
  apply word_ext
  simp [add, neg, zero, wordAdd, wordNeg, repr, wordRepr]

@[rocq_alias Int64.add_zero_l]
theorem add_zero_l (x : int) : add zero x = x := by
  rw [add_commut]
  exact add_zero x

@[rocq_alias Int64.neg_involutive]
theorem neg_involutive (x : int) : neg (neg x) = x := by
  have HLEFT : add (neg x) (neg (neg x)) = zero := add_neg_zero (neg x)
  have HRIGHT : add (neg x) x = zero := by
    rw [add_commut]
    exact add_neg_zero x
  have H := HLEFT.trans HRIGHT.symm
  have HCANCEL := congrArg (fun z => add x z) H
  have HCANCEL' :
      add (add x (neg x)) (neg (neg x)) =
        add (add x (neg x)) x := by
    calc
      add (add x (neg x)) (neg (neg x)) =
          add x (add (neg x) (neg (neg x))) := add_assoc _ _ _
      _ = add x (add (neg x) x) := HCANCEL
      _ = add (add x (neg x)) x := (add_assoc _ _ _).symm
  rw [add_neg_zero] at HCANCEL'
  simpa only [add_zero_l] using HCANCEL'

@[rocq_alias Int64.sub_zero_l]
theorem sub_zero_l (x : int) : sub x zero = x := by
  apply word_ext
  simp only [sub, zero, wordSub, repr, wordRepr]
  rw [_root_.Int.zero_emod, _root_.Int.sub_zero]
  exact _root_.Int.emod_eq_of_lt x.intrange.1 x.intrange.2

@[rocq_alias Int64.sub_signed]
theorem sub_signed (x y : int) :
    sub x y = repr (signed x - signed y) := by
  unfold sub wordSub repr
  apply word_ext
  simp only [wordRepr]
  have H := (eqm_signed_unsigned x).symm.sub
    (eqm_signed_unsigned y).symm
  unfold eqm _root_.Int.ModEq modulus at H
  exact H

@[rocq_alias Int64.sub_add_opp]
theorem sub_add_opp (x y : int) : sub x y = add x (neg y) := by
  apply word_ext
  simp only [sub, add, neg, wordSub, wordAdd, wordNeg, wordRepr]
  rw [_root_.Int.add_emod_emod]
  rfl

@[rocq_alias Int64.sub_zero_r]
theorem sub_zero_r (x : int) : sub zero x = neg x := by
  rw [sub_add_opp, add_zero_l]

@[rocq_alias Int64.sub_idem]
theorem sub_idem (x : int) : sub x x = zero := by
  apply word_ext
  simp [sub, zero, wordSub, repr, wordRepr]

@[rocq_alias Int64.sub_add_l]
theorem sub_add_l (x y z : int) : sub (add x y) z = add (sub x z) y := by
  apply word_ext
  simp only [sub, add, wordSub, wordAdd, wordRepr]
  rw [_root_.Int.emod_sub_emod, _root_.Int.emod_add_emod]
  congr 1
  omega

@[rocq_alias Int64.sub_add_r]
theorem sub_add_r (x y z : int) :
    sub x (add y z) = add (sub x z) (neg y) := by
  apply word_ext
  simp only [sub, add, neg, wordSub, wordAdd, wordNeg, wordRepr]
  let m := wordModulus 64
  change _root_.Int.ModEq m
    (x.intval - (y.intval + z.intval) % m)
    ((x.intval - z.intval) % m + (-y.intval) % m)
  have hyz : _root_.Int.ModEq m ((y.intval + z.intval) % m)
      (y.intval + z.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have hxz : _root_.Int.ModEq m ((x.intval - z.intval) % m)
      (x.intval - z.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have hny : _root_.Int.ModEq m ((-y.intval) % m) (-y.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have hleft := (_root_.Int.ModEq.refl x.intval).sub hyz
  have hright := hxz.add hny
  rw [show x.intval - (y.intval + z.intval) =
      (x.intval - z.intval) + -y.intval by omega] at hleft
  exact hleft.trans hright.symm

@[rocq_alias Int64.mul_commut]
theorem mul_commut (x y : int) : mul x y = mul y x := by
  apply word_ext
  simp only [mul, wordMul, wordRepr]
  rw [_root_.Int.mul_comm]

@[rocq_alias Int64.mul_assoc]
theorem mul_assoc (x y z : int) : mul (mul x y) z = mul x (mul y z) := by
  apply word_ext
  simp only [mul, wordMul, wordRepr]
  have HXY : _root_.Int.ModEq (wordModulus 64)
      ((x.intval * y.intval) % wordModulus 64)
      (x.intval * y.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HYZ : _root_.Int.ModEq (wordModulus 64)
      ((y.intval * z.intval) % wordModulus 64)
      (y.intval * z.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HLEFT := HXY.mul (_root_.Int.ModEq.refl z.intval)
  have HRIGHT := (_root_.Int.ModEq.refl x.intval).mul HYZ
  rw [_root_.Int.mul_assoc] at HLEFT
  unfold _root_.Int.ModEq at HLEFT HRIGHT
  exact HLEFT.trans HRIGHT.symm

@[rocq_alias Int64.mul_zero]
theorem mul_zero (x : int) : mul x zero = zero := by
  apply word_ext
  simp [mul, zero, wordMul, repr, wordRepr]

@[rocq_alias Int64.mul_one]
theorem mul_one (x : int) : mul x one = x := by
  apply word_ext
  simp only [mul, one, wordMul, repr, wordRepr]
  have HXMOD : x.intval % wordModulus 64 = x.intval :=
    _root_.Int.emod_eq_of_lt x.intrange.1 x.intrange.2
  have HONEMOD : 1 % wordModulus 64 = 1 := by decide
  rw [HONEMOD, _root_.Int.mul_one, HXMOD]

@[rocq_alias Int64.mul_add_distr_l]
theorem mul_add_distr_l (x y z : int) :
    mul (add x y) z = add (mul x z) (mul y z) := by
  apply word_ext
  simp only [mul, add, wordMul, wordAdd, wordRepr]
  let M := wordModulus 64
  change _root_.Int.ModEq M
    ((x.intval + y.intval) % M * z.intval)
    ((x.intval * z.intval) % M + (y.intval * z.intval) % M)
  have HXY : _root_.Int.ModEq M ((x.intval + y.intval) % M)
      (x.intval + y.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HXZ : _root_.Int.ModEq M ((x.intval * z.intval) % M)
      (x.intval * z.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HYZ : _root_.Int.ModEq M ((y.intval * z.intval) % M)
      (y.intval * z.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HLEFT := HXY.mul (_root_.Int.ModEq.refl z.intval)
  have HRIGHT := HXZ.add HYZ
  rw [_root_.Int.add_mul] at HLEFT
  exact HLEFT.trans HRIGHT.symm

@[rocq_alias Int64.mul_add_distr_r]
theorem mul_add_distr_r (x y z : int) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  rw [mul_commut]
  rw [mul_add_distr_l]
  rw [mul_commut y x, mul_commut z x]

@[rocq_alias Int64.modu_divu_Euclid]
theorem modu_divu_Euclid (x y : int) (HNE : y ≠ zero) :
    x = add (mul (divu x y) y) (modu x y) := by
  have HREPR (z : _root_.Int) : wordRepr 64 z = repr z := by
    unfold repr
    rfl
  calc
    x = repr (unsigned x) := (repr_unsigned x).symm
    _ = add (mul (divu x y) y) (modu x y) := by
      rw [add_unsigned]
      apply eqm_samerepr
      let x' := unsigned x
      let y' := unsigned y
      have HYNE : y' ≠ 0 := by
        intro HY
        apply HNE
        calc
          y = repr (unsigned y) := (repr_unsigned y).symm
          _ = repr 0 := congrArg repr HY
          _ = zero := rfl
      have HEUCL : x' = (x' / y') * y' + x' % y' := by
        calc
          x' = y' * (x' / y') + x' % y' :=
            Coqlib.Z_div_mod_eq x' y' (by
              have HYRANGE := unsigned_range y
              omega)
          _ = (x' / y') * y' + x' % y' := by
            rw [_root_.Int.mul_comm y' (x' / y')]
      apply eqm_trans x' ((x' / y') * y' + x' % y')
          (unsigned (mul (divu x y) y) + unsigned (modu x y))
      · exact eqm_refl2 _ _ HEUCL
      · apply eqm_add
        · unfold mul wordMul
          rw [HREPR]
          change eqm ((x' / y') * y')
            (unsigned (repr (unsigned (divu x y) * y')))
          apply eqm_unsigned_repr_r
          apply eqm_mult
          · unfold divu wordDivu
            rw [HREPR]
            exact eqm_unsigned_repr (x' / y')
          · exact eqm_refl y'
        · unfold modu wordModu
          rw [HREPR]
          exact eqm_unsigned_repr_r (x' % y') (x' % y')
            (eqm_refl (x' % y'))

@[rocq_alias Int64.modu_divu]
theorem modu_divu (x y : int) (HNE : y ≠ zero) :
    modu x y = sub x (mul (divu x y) y) := by
  let qy := mul (divu x y) y
  have HEUCL : x = add qy (modu x y) := modu_divu_Euclid x y HNE
  calc
    modu x y = add zero (modu x y) := (add_zero_l _).symm
    _ = add (sub qy qy) (modu x y) := by rw [sub_idem]
    _ = sub (add qy (modu x y)) qy := (sub_add_l qy (modu x y) qy).symm
    _ = sub x qy := by rw [← HEUCL]

@[rocq_alias Int64.mods_divs_Euclid]
theorem mods_divs_Euclid (x y : int) :
    x = add (mul (divs x y) y) (mods x y) := by
  have HREPR (z : _root_.Int) : wordRepr 64 z = repr z := by
    unfold repr
    rfl
  calc
    x = repr (signed x) := (repr_signed x).symm
    _ = add (mul (divs x y) y) (mods x y) := by
      rw [add_unsigned]
      apply eqm_samerepr
      let x' := signed x
      let y' := signed y
      apply eqm_trans x'
        (_root_.Int.tdiv x' y' * y' + _root_.Int.tmod x' y')
        (unsigned (mul (divs x y) y) + unsigned (mods x y))
      · apply eqm_refl2
        exact (_root_.Int.tdiv_mul_add_tmod x' y').symm
      · apply eqm_add
        · unfold mul wordMul
          rw [HREPR]
          change eqm (_root_.Int.tdiv x' y' * y')
            (unsigned (repr (unsigned (divs x y) * unsigned y)))
          apply eqm_unsigned_repr_r
          apply eqm_mult
          · unfold divs wordDivs
            rw [HREPR]
            exact eqm_unsigned_repr (_root_.Int.tdiv x' y')
          · dsimp only [y']
            exact eqm_signed_unsigned y
        · unfold mods wordMods
          rw [HREPR]
          exact eqm_unsigned_repr_r (_root_.Int.tmod x' y')
            (_root_.Int.tmod x' y') (eqm_refl _)

@[rocq_alias Int64.mods_divs]
theorem mods_divs (x y : int) :
    mods x y = sub x (mul (divs x y) y) := by
  let qy := mul (divs x y) y
  have HEUCL : x = add qy (mods x y) := mods_divs_Euclid x y
  calc
    mods x y = add zero (mods x y) := (add_zero_l _).symm
    _ = add (sub qy qy) (mods x y) := by rw [sub_idem]
    _ = sub (add qy (mods x y)) qy := (sub_add_l qy (mods x y) qy).symm
    _ = sub x qy := by rw [← HEUCL]

@[rocq_alias Int64.ltu_iwordsize_inv]
theorem ltu_iwordsize_inv (x : int) (H : ltu x iwordsize = true) :
    0 ≤ unsigned x ∧ unsigned x < zwordsize := by
  have HX := ltu_inv x iwordsize H
  simpa [iwordsize, zwordsize, unsigned, intval, repr, wordRepr,
    wordModulus] using HX

@[rocq_alias Int64.shl_zero]
theorem shl_zero (x : int) : shl x zero = x := by
  apply word_ext
  simp only [shl, zero, wordShl, repr, wordRepr]
  have HZERO : (0 % wordModulus 64).toNat = 0 := by
    simp [wordModulus]
  rw [HZERO]
  have HSHIFT : _root_.Int.shiftLeft x.intval 0 = x.intval := by
    cases x.intval <;> rfl
  rw [HSHIFT]
  exact _root_.Int.emod_eq_of_lt x.intrange.1 x.intrange.2

@[rocq_alias Int64.shru_zero]
theorem shru_zero (x : int) : shru x zero = x := by
  apply word_ext
  simp only [shru, zero, wordShru, repr, wordRepr]
  have HZERO : (0 % wordModulus 64).toNat = 0 := by
    simp [wordModulus]
  rw [HZERO]
  have HSHIFT : _root_.Int.shiftRight x.intval 0 = x.intval := by
    cases x.intval <;> rfl
  rw [HSHIFT]
  exact _root_.Int.emod_eq_of_lt x.intrange.1 x.intrange.2

@[rocq_alias Int64.shr_zero]
theorem shr_zero (x : int) : shr x zero = x := by
  apply word_ext
  simp only [shr, zero, wordShr, repr, wordRepr]
  have HZERO : (0 % wordModulus 64).toNat = 0 := by
    simp [wordModulus]
  rw [HZERO]
  have HSHIFT : _root_.Int.shiftRight (wordSigned x) 0 = wordSigned x := by
    cases wordSigned x <;> rfl
  rw [HSHIFT]
  simpa only [repr, signed, wordRepr] using
    congrArg (fun w : int ↦ w.intval) (repr_signed x)

@[rocq_alias Int64.shru_div_two_p]
theorem shru_div_two_p (x y : int) :
    shru x y = repr (unsigned x / two_p (unsigned y)) := by
  apply word_ext
  simp only [shru, wordShru, repr, wordRepr, unsigned, intval]
  change (x.intval >>> y.intval.toNat) % wordModulus 64 =
    x.intval / two_p y.intval % wordModulus 64
  rw [_root_.Int.shiftRight_eq_div_pow]
  have HY : ¬y.intval < 0 := by
    have := y.intrange.1
    omega
  simp only [two_p, if_neg HY]
  rw [_root_.Int.natCast_pow]
  rfl

@[rocq_alias Int64.is_power2_inv]
theorem is_power2_inv (n logn : int) (H : is_power2 n = some logn) :
    Z_is_power2 (unsigned n) = some (unsigned logn) ∧
      0 ≤ unsigned logn ∧ unsigned logn < zwordsize := by
  unfold is_power2 at H
  cases HZ : Z_is_power2 (unsigned n) with
  | none => simp [HZ] at H
  | some i =>
      simp only [HZ, Option.map_some, Option.some.injEq] at H
      subst logn
      have HIRANGE : 0 ≤ i ∧ i < zwordsize := by
        apply Z_is_power2_range zwordsize (unsigned n) i
        · unfold zwordsize
          omega
        · have HURANGE := unsigned_range n
          rw [modulus_power] at HURANGE
          exact HURANGE
        · exact HZ
      have HUI : unsigned (repr i) = i := by
        apply unsigned_repr
        constructor
        · exact HIRANGE.1
        · have HMAX : zwordsize < max_unsigned := by decide
          omega
      rw [HUI]
      exact ⟨rfl, HIRANGE⟩

@[rocq_alias Int64.is_power2_rng]
theorem is_power2_rng (n logn : int) (H : is_power2 n = some logn) :
    0 ≤ unsigned logn ∧ unsigned logn < zwordsize :=
  (is_power2_inv n logn H).2

@[rocq_alias Int64.is_power2_range]
theorem is_power2_range (n logn : int) (H : is_power2 n = some logn) :
    ltu logn iwordsize = true := by
  unfold ltu wordLtu
  apply decide_eq_true
  change unsigned logn < unsigned iwordsize
  unfold iwordsize
  have HWS : unsigned (repr zwordsize) = zwordsize := by
    apply unsigned_repr
    decide
  rw [HWS]
  exact (is_power2_rng n logn H).2

@[rocq_alias Int64.is_power2_correct]
theorem is_power2_correct (n logn : int) (H : is_power2 n = some logn) :
    unsigned n = two_p (unsigned logn) := by
  have HI := is_power2_inv n logn H
  exact (Z_is_power2_sound (unsigned n) (unsigned logn) HI.1).1

@[rocq_alias Int64.divu_pow2]
theorem divu_pow2 (x n logn : int) (H : is_power2 n = some logn) :
    divu x n = shru x logn := by
  rw [shru_div_two_p]
  unfold divu wordDivu
  have HC := is_power2_correct n logn H
  change n.intval = two_p (unsigned logn) at HC
  rw [HC]
  unfold repr
  rfl

@[rocq_alias Int64.modu_and]
theorem modu_and (x n logn : int) (H : is_power2 n = some logn) :
    modu x n = and x (sub n one) := by
  apply word_ext
  unfold modu and sub one wordModu wordAnd wordSub
  simp only [repr, wordRepr]
  have HC := is_power2_correct n logn H
  change n.intval = two_p logn.intval at HC
  have HK := is_power2_rng n logn H
  change 0 ≤ logn.intval ∧ logn.intval < zwordsize at HK
  have HONE : (1 : _root_.Int) % wordModulus 64 = 1 := by decide
  rw [HONE, HC]
  unfold two_p
  rw [if_neg (by omega)]
  have HPOWPOS : 0 < (2 : _root_.Int) ^ logn.intval.toNat :=
    _root_.Int.pow_pos (by decide)
  have HPOWLT : (2 : _root_.Int) ^ logn.intval.toNat <
      wordModulus 64 := by
    have HSTRICT := two_p_monotone_strict logn.intval 64
      ⟨HK.1, by
        unfold zwordsize at HK
        exact HK.2⟩
    unfold two_p at HSTRICT
    simp only [if_neg (by omega : ¬logn.intval < 0), if_neg (by omega :
      ¬(64 : _root_.Int) < 0)] at HSTRICT
    simpa [wordModulus] using HSTRICT
  have HMASK :
      ((2 : _root_.Int) ^ logn.intval.toNat - 1) % wordModulus 64 =
        (2 : _root_.Int) ^ logn.intval.toNat - 1 :=
    _root_.Int.emod_eq_of_lt (by omega) (by omega)
  rw [HMASK]
  have HCORE :
      x.intval % ((2 : _root_.Int) ^ logn.intval.toNat) =
        _root_.Int.land x.intval
          ((2 : _root_.Int) ^ logn.intval.toNat - 1) := by
    have HXNON : 0 ≤ x.intval := by
      have HX := x.intrange.1
      omega
    cases HXVAL : x.intval with
    | ofNat ux =>
        let k := logn.intval.toNat
        have HPOW : (2 : _root_.Int) ^ k =
            _root_.Int.ofNat (2 ^ k) :=
          (_root_.Int.natCast_pow 2 k).symm
        rw [HPOW]
        have HSUB : (_root_.Int.ofNat (2 ^ k) - 1) =
            _root_.Int.ofNat (2 ^ k - 1) :=
          (_root_.Int.ofNat_sub Nat.one_le_two_pow).symm
        rw [HSUB]
        change _root_.Int.ofNat (ux % (2 ^ k)) =
          _root_.Int.ofNat (ux &&& (2 ^ k - 1))
        exact congrArg _ (Nat.and_two_pow_sub_one_eq_mod ux k).symm
    | negSucc ux =>
        rw [HXVAL] at HXNON
        omega
  exact congrArg (fun z : _root_.Int ↦ z % wordModulus 64) HCORE

@[rocq_alias Int64.shru_lt_zero]
theorem shru_lt_zero (x : int) :
    shru x (repr (zwordsize - 1)) =
      if lt x zero then one else zero := by
  rw [shru_div_two_p]
  have HCOUNT : unsigned (repr (zwordsize - 1)) = zwordsize - 1 := by
    apply unsigned_repr
    decide
  rw [HCOUNT, ← half_modulus_power]
  have HURANGE := unsigned_range x
  have HMODHALF : modulus = 2 * half_modulus := by decide
  by_cases HLOW : unsigned x < half_modulus
  · have HQ : unsigned x / half_modulus = 0 := by
      apply (_root_.Int.ediv_eq_iff_of_pos half_modulus_pos).2
      constructor <;> simp_all
    have HSIGNED : signed x = unsigned x := by
      change (if unsigned x < half_modulus then unsigned x
        else unsigned x - modulus) = unsigned x
      rw [if_pos HLOW]
    have HLT : lt x zero = false := by
      unfold lt wordLt
      change decide (signed x < signed zero) = false
      rw [signed_zero, HSIGNED]
      simp only [decide_eq_false_iff_not]
      omega
    rw [HQ, HLT]
    rfl
  · have HQ : unsigned x / half_modulus = 1 := by
      apply (_root_.Int.ediv_eq_iff_of_pos half_modulus_pos).2
      constructor
      · simpa using (le_of_not_gt HLOW)
      · rw [HMODHALF] at HURANGE
        omega
    have HSIGNED : signed x = unsigned x - modulus := by
      change (if unsigned x < half_modulus then unsigned x
        else unsigned x - modulus) = unsigned x - modulus
      rw [if_neg HLOW]
    have HLT : lt x zero = true := by
      unfold lt wordLt
      change decide (signed x < signed zero) = true
      rw [signed_zero, HSIGNED]
      simp only [decide_eq_true_eq]
      omega
    rw [HQ, HLT]
    rfl

@[rocq_alias Int64.shr_lt_zero]
theorem shr_lt_zero (x : int) :
    shr x (repr (zwordsize - 1)) =
      if lt x zero then mone else zero := by
  have HCOUNT : (repr (zwordsize - 1)).intval.toNat = 63 := by
    simp [repr, zwordsize, wordRepr, wordModulus]
  unfold shr wordShr
  rw [HCOUNT]
  cases HLT : lt x zero with
  | false =>
      simp only [Bool.false_eq_true, if_false]
      have HNONNEG : 0 ≤ signed x := by
        unfold lt wordLt at HLT
        change decide (signed x < signed zero) = false at HLT
        rw [signed_zero] at HLT
        simpa using HLT
      have HRANGE := signed_range x
      have HSHIFT : _root_.Int.shiftRight (wordSigned x) 63 = 0 := by
        have HDIV :
            _root_.Int.shiftRight (wordSigned x) 63 =
              wordSigned x / ((2 : Nat) ^ 63 : _root_.Int) :=
          _root_.Int.shiftRight_eq_div_pow (wordSigned x) 63
        rw [HDIV]
        have HPOW :
            ((2 : Nat) ^ 63 : _root_.Int) = 9223372036854775808 := by
          decide
        rw [HPOW]
        apply _root_.Int.ediv_eq_zero_of_lt HNONNEG
        unfold max_signed wordMaxSigned wordHalfModulus wordModulus at HRANGE
        omega
      rw [HSHIFT]
      simp [zero, repr]
  | true =>
      simp only [if_true]
      have HNEG : signed x < 0 := by
        unfold lt wordLt at HLT
        change decide (signed x < signed zero) = true at HLT
        rw [signed_zero] at HLT
        simpa using HLT
      have HRANGE := signed_range x
      have HSHIFT : _root_.Int.shiftRight (wordSigned x) 63 = -1 := by
        have HDIV :
            _root_.Int.shiftRight (wordSigned x) 63 =
              wordSigned x / ((2 : Nat) ^ 63 : _root_.Int) :=
          _root_.Int.shiftRight_eq_div_pow (wordSigned x) 63
        rw [HDIV]
        have HPOW :
            ((2 : Nat) ^ 63 : _root_.Int) = 9223372036854775808 := by
          decide
        rw [HPOW]
        apply _root_.Int.ediv_eq_neg_one_of_neg_of_le HNEG
        unfold min_signed wordMinSigned wordHalfModulus wordModulus at HRANGE
        omega
      rw [HSHIFT]
      simp [mone, repr]

@[rocq_alias Int64.shl'_mul_two_p]
theorem shl'_mul_two_p (x : int) (y : ClightPlus.Int.int) :
    shl' x y = mul x (repr (two_p (ClightPlus.Int.unsigned y))) := by
  apply word_ext
  simp only [shl', mul, wordMul, repr, wordRepr, two_p, unsigned, intval]
  have HY : 0 ≤ ClightPlus.Int.unsigned y :=
    (ClightPlus.Int.unsigned_range y).1
  rw [if_neg (by omega : ¬ClightPlus.Int.unsigned y < 0)]
  have HSHIFT :
      _root_.Int.shiftLeft x.intval (ClightPlus.Int.unsigned y).toNat =
        x.intval * (2 : _root_.Int) ^ (ClightPlus.Int.unsigned y).toNat := by
    exact _root_.Int.shiftLeft_eq x.intval (ClightPlus.Int.unsigned y).toNat
  rw [HSHIFT]
  have HCONG : _root_.Int.ModEq (wordModulus 64)
      ((2 : _root_.Int) ^ (ClightPlus.Int.unsigned y).toNat % wordModulus 64)
      ((2 : _root_.Int) ^ (ClightPlus.Int.unsigned y).toNat) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HMUL := (_root_.Int.ModEq.refl x.intval).mul HCONG
  unfold _root_.Int.ModEq at HMUL
  exact HMUL.symm

@[rocq_alias Int64.shl'_one_two_p]
theorem shl'_one_two_p (y : ClightPlus.Int.int) :
    shl' one y = repr (two_p (ClightPlus.Int.unsigned y)) := by
  rw [shl'_mul_two_p, mul_commut, mul_one]

@[rocq_alias Int64.shl'_mul]
theorem shl'_mul (x : int) (y : ClightPlus.Int.int) :
    shl' x y = mul x (shl' one y) := by
  rw [shl'_one_two_p]
  exact shl'_mul_two_p x y

@[rocq_alias Int64.shl'_zero]
theorem shl'_zero (x : int) : shl' x ClightPlus.Int.zero = x := by
  unfold shl'
  rw [ClightPlus.Int.unsigned_zero]
  simp only [_root_.Int.toNat_zero]
  have HSHIFT : _root_.Int.shiftLeft (unsigned x) 0 = unsigned x := by
    cases unsigned x <;> rfl
  rw [HSHIFT]
  exact repr_unsigned x

@[rocq_alias Int64.shru'_zero]
theorem shru'_zero (x : int) : shru' x ClightPlus.Int.zero = x := by
  unfold shru'
  rw [ClightPlus.Int.unsigned_zero]
  simp only [_root_.Int.toNat_zero]
  have HSHIFT : _root_.Int.shiftRight (unsigned x) 0 = unsigned x := by
    cases unsigned x <;> rfl
  rw [HSHIFT]
  exact repr_unsigned x

@[rocq_alias Int64.shr'_zero]
theorem shr'_zero (x : int) : shr' x ClightPlus.Int.zero = x := by
  unfold shr'
  rw [ClightPlus.Int.unsigned_zero]
  simp only [_root_.Int.toNat_zero]
  have HSHIFT : _root_.Int.shiftRight (signed x) 0 = signed x := by
    cases signed x <;> rfl
  rw [HSHIFT]
  exact repr_signed x

@[rocq_alias Int64.shrx'_zero]
theorem shrx'_zero (x : int) : shrx' x ClightPlus.Int.zero = x := by
  unfold shrx'
  rw [shl'_zero]
  unfold divs wordDivs
  have HONE : wordSigned one = 1 := by
    simp [one, repr, wordSigned, wordRepr, wordHalfModulus,
      wordModulus]
  rw [HONE, _root_.Int.tdiv_one]
  have H := repr_signed x
  unfold repr signed at H
  exact H

@[rocq_alias Int64.shrx'_shr_2]
theorem shrx'_shr_2 (x : int) (y : ClightPlus.Int.int)
    (H : ClightPlus.Int.ltu y (ClightPlus.Int.repr 63) = true) :
    shrx' x y =
      shr'
        (add x
          (shru' (shr' x (ClightPlus.Int.repr 63))
            (ClightPlus.Int.sub (ClightPlus.Int.repr 64) y))) y := by
  let uy := ClightPlus.Int.unsigned y
  have HUY : 0 ≤ uy ∧ uy < 63 := by
    have HR := ClightPlus.Int.ltu_inv y (ClightPlus.Int.repr 63) H
    have H63 : ClightPlus.Int.unsigned (ClightPlus.Int.repr 63) = 63 := by
      apply ClightPlus.Int.unsigned_repr
      constructor <;> decide
    rw [H63] at HR
    exact HR
  have HPOS : 0 < two_p uy := two_p_gt_ZERO uy HUY.1
  have HHALF : two_p uy < half_modulus := by
    rw [half_modulus_power]
    exact two_p_monotone_strict uy (zwordsize - 1) (by
      constructor
      · exact HUY.1
      · unfold zwordsize
        exact HUY.2)
  have HSHL : shl' one y = repr (two_p uy) := by
    exact shl'_one_two_p y
  have HSSH : signed (shl' one y) = two_p uy := by
    rw [HSHL]
    apply signed_repr
    constructor
    · exact le_trans min_signed_neg.le HPOS.le
    · unfold max_signed wordMaxSigned half_modulus wordHalfModulus at *
      omega
  have HSHRX :
      shrx' x y =
        shr'
          (if lt x zero then add x (sub (shl' one y) one) else x) y := by
    unfold shrx' divs wordDivs shr'
    apply word_ext
    simp only [repr, wordRepr]
    change
      (signed x).tdiv (signed (shl' one y)) % wordModulus 64 =
        (signed
            (if lt x zero then add x (sub (shl' one y) one) else x) >>>
          uy.toNat) % wordModulus 64
    rw [HSSH, _root_.Int.shiftRight_eq_div_pow]
    have HPOW :
        (((2 : Nat) ^ uy.toNat : Nat) : _root_.Int) = two_p uy := by
      unfold two_p
      rw [if_neg (by omega)]
      rw [_root_.Int.natCast_pow]
      rfl
    rw [HPOW]
    congr 1
    cases HLT : lt x zero with
    | false =>
        change (signed x).tdiv (two_p uy) = signed x / two_p uy
        have HNONNEG : 0 ≤ signed x := by
          unfold lt wordLt at HLT
          change decide (signed x < signed zero) = false at HLT
          rw [signed_zero] at HLT
          exact le_of_not_gt (of_decide_eq_false HLT)
        exact _root_.Int.tdiv_eq_ediv_of_nonneg HNONNEG
    | true =>
        change (signed x).tdiv (two_p uy) =
          signed (add x (sub (shl' one y) one)) / two_p uy
        have HNEG : signed x < 0 := by
          unfold lt wordLt at HLT
          change decide (signed x < signed zero) = true at HLT
          rw [signed_zero] at HLT
          exact of_decide_eq_true HLT
        have HONE : signed one = 1 := by
          apply signed_repr
          constructor <;> decide
        have HSUB : signed (sub (shl' one y) one) = two_p uy - 1 := by
          rw [sub_signed, HSSH, HONE]
          apply signed_repr
          constructor
          · have HMIN := min_signed_neg
            omega
          · unfold max_signed wordMaxSigned half_modulus wordHalfModulus at *
            omega
        have HADD :
            signed (add x (sub (shl' one y) one)) =
              signed x + (two_p uy - 1) := by
          rw [add_signed, HSUB]
          apply signed_repr
          have HR := signed_range x
          constructor
          · omega
          · unfold max_signed wordMaxSigned half_modulus wordHalfModulus at *
            omega
        rw [HADD]
        rw [_root_.Int.tdiv_cases]
        simp only [if_neg (not_le_of_gt HNEG), if_pos HPOS.le]
        symm
        apply (_root_.Int.ediv_eq_iff_of_pos HPOS).2
        have HQ := (_root_.Int.ediv_eq_iff_of_pos HPOS).1
          (show (-signed x) / two_p uy = (-signed x) / two_p uy from rfl)
        constructor
        · rw [_root_.Int.neg_mul]
          omega
        · rw [_root_.Int.neg_mul]
          omega
  have HCOUNT :
      ClightPlus.Int.unsigned
          (ClightPlus.Int.sub (ClightPlus.Int.repr 64) y) =
        64 - uy := by
    have HUY' : 0 ≤ y.intval ∧ y.intval < 63 := by
      simpa [uy, ClightPlus.Int.unsigned, ClightPlus.Int.intval] using HUY
    unfold ClightPlus.Int.sub wordSub ClightPlus.Int.repr
    unfold ClightPlus.Int.unsigned ClightPlus.Int.intval uy
    simp only [wordRepr]
    have H64 : (64 : _root_.Int) % wordModulus 32 = 64 := by
      apply _root_.Int.emod_eq_of_lt (by omega)
      decide
    rw [H64]
    apply _root_.Int.emod_eq_of_lt
    · omega
    · have HM32 : (64 : _root_.Int) < wordModulus 32 := by decide
      omega
  have HSIGN :
      shr' x (ClightPlus.Int.repr 63) =
        if lt x zero then mone else zero := by
    have HEQ :
        shr' x (ClightPlus.Int.repr 63) = shr x (repr 63) := by
      apply word_ext
      simp [shr', shr, wordShr, ClightPlus.Int.unsigned,
        ClightPlus.Int.intval, ClightPlus.Int.repr, repr, wordRepr,
        wordModulus]
      rfl
    rw [HEQ]
    have H63 : repr 63 = repr (zwordsize - 1) := rfl
    rw [H63, shr_lt_zero]
  have HSHRUZERO (c : ClightPlus.Int.int) : shru' zero c = zero := by
    apply word_ext
    simp only [shru', zero, unsigned, ClightPlus.Int.unsigned, repr,
      wordRepr]
    change
      ((0 % wordModulus 64) >>> (ClightPlus.Int.intval c).toNat) %
          wordModulus 64 =
        0 % wordModulus 64
    rw [_root_.Int.zero_emod, _root_.Int.zero_shiftRight,
      _root_.Int.zero_emod]
  have HMASK :
      shru' mone
          (ClightPlus.Int.sub (ClightPlus.Int.repr 64) y) =
        sub (shl' one y) one := by
    have HCPOS : 0 < two_p (64 - uy) :=
      two_p_gt_ZERO (64 - uy) (by omega)
    have HCPOW :
        (((2 : Nat) ^ (64 - uy).toNat : Nat) : _root_.Int) =
          two_p (64 - uy) := by
      unfold two_p
      rw [if_neg (by omega)]
      rw [_root_.Int.natCast_pow]
      rfl
    have HPROD :
        two_p uy * two_p (64 - uy) = two_p 64 := by
      have HP := two_p_is_exp uy (64 - uy) HUY.1 (by omega)
      rw [show uy + (64 - uy) = 64 by omega] at HP
      exact HP.symm
    have HDIV :
        (two_p 64 - 1) / two_p (64 - uy) = two_p uy - 1 := by
      apply (_root_.Int.ediv_eq_iff_of_pos HCPOS).2
      constructor
      · rw [_root_.Int.sub_mul, HPROD]
        omega
      · rw [_root_.Int.sub_mul, HPROD]
        omega
    have HSHIFT :
        _root_.Int.shiftRight (unsigned mone)
            (ClightPlus.Int.unsigned
              (ClightPlus.Int.sub (ClightPlus.Int.repr 64) y)).toNat =
          two_p uy - 1 := by
      rw [unsigned_mone, HCOUNT]
      change
        ((modulus - 1) >>> (64 - uy).toNat) = two_p uy - 1
      rw [_root_.Int.shiftRight_eq_div_pow, HCPOW, modulus_power]
      unfold zwordsize
      exact HDIV
    have HONE : signed one = 1 := by
      apply signed_repr
      constructor <;> decide
    calc
      shru' mone
          (ClightPlus.Int.sub (ClightPlus.Int.repr 64) y) =
          repr (two_p uy - 1) := by
        unfold shru'
        rw [HSHIFT]
      _ = sub (shl' one y) one := by
        rw [sub_signed, HSSH, HONE]
  have HCORR :
      add x
          (shru' (shr' x (ClightPlus.Int.repr 63))
            (ClightPlus.Int.sub (ClightPlus.Int.repr 64) y)) =
        if lt x zero then add x (sub (shl' one y) one) else x := by
    rw [HSIGN]
    cases HLT : lt x zero with
    | false =>
        simp only [Bool.false_eq_true, if_false]
        rw [HSHRUZERO, add_zero]
    | true =>
        simp only [Bool.true_eq, if_true]
        rw [HMASK]
  rw [HSHRX, HCORR]

@[rocq_alias Int64.shl'_shl']
theorem shl'_shl' (x : int) (y z : ClightPlus.Int.int)
    (HYLT : ClightPlus.Int.ltu y iwordsize' = true)
    (HZLT : ClightPlus.Int.ltu z iwordsize' = true)
    (_HADDLT : ClightPlus.Int.ltu (ClightPlus.Int.add y z) iwordsize' = true) :
    shl' (shl' x y) z = shl' x (ClightPlus.Int.add y z) := by
  have HY := ClightPlus.Int.ltu_inv y iwordsize' HYLT
  have HZ := ClightPlus.Int.ltu_inv z iwordsize' HZLT
  have HY' : 0 ≤ y.intval ∧ y.intval < 64 := by
    simpa [ClightPlus.Int.unsigned, ClightPlus.Int.intval, iwordsize',
      ClightPlus.Int.repr, wordRepr, wordModulus, zwordsize] using HY
  have HZ' : 0 ≤ z.intval ∧ z.intval < 64 := by
    simpa [ClightPlus.Int.unsigned, ClightPlus.Int.intval, iwordsize',
      ClightPlus.Int.repr, wordRepr, wordModulus, zwordsize] using HZ
  have HADD : (ClightPlus.Int.add y z).intval = y.intval + z.intval := by
    unfold ClightPlus.Int.add wordAdd
    simp only [wordRepr]
    apply _root_.Int.emod_eq_of_lt
    · omega
    · have HM : (128 : _root_.Int) < wordModulus 32 := by decide
      omega
  have HCOUNT : (ClightPlus.Int.add y z).intval.toNat =
      y.intval.toNat + z.intval.toNat := by
    rw [HADD]
    exact _root_.Int.toNat_add HY'.1 HZ'.1
  apply word_ext
  simp only [shl', unsigned, intval, ClightPlus.Int.unsigned,
    ClightPlus.Int.intval, repr, wordRepr]
  let M := wordModulus 64
  have HSHIFTEMOD (a : _root_.Int) (n : Nat) :
      _root_.Int.shiftLeft (a % M) n % M =
        _root_.Int.shiftLeft a n % M := by
    have HCONG : _root_.Int.ModEq M (a % M) a := by
      unfold _root_.Int.ModEq
      rw [_root_.Int.emod_emod]
    have HMUL := HCONG.mul
      (_root_.Int.ModEq.refl ((2 : _root_.Int) ^ n))
    unfold _root_.Int.ModEq at HMUL
    have HLEFT : _root_.Int.shiftLeft (a % M) n =
        (a % M) * (2 : _root_.Int) ^ n :=
      _root_.Int.shiftLeft_eq (a % M) n
    have HRIGHT : _root_.Int.shiftLeft a n =
        a * (2 : _root_.Int) ^ n :=
      _root_.Int.shiftLeft_eq a n
    rw [HLEFT, HRIGHT]
    exact HMUL
  calc
    _root_.Int.shiftLeft
          (_root_.Int.shiftLeft x.intval y.intval.toNat % M)
          z.intval.toNat % M =
        _root_.Int.shiftLeft
          (_root_.Int.shiftLeft x.intval y.intval.toNat)
          z.intval.toNat % M :=
      HSHIFTEMOD (_root_.Int.shiftLeft x.intval y.intval.toNat)
        z.intval.toNat
    _ = _root_.Int.shiftLeft x.intval
          (y.intval.toNat + z.intval.toNat) % M := by
      congr 1
      exact (_root_.Int.shiftLeft_add x.intval
        y.intval.toNat z.intval.toNat).symm
    _ = _root_.Int.shiftLeft x.intval
          (ClightPlus.Int.add y z).intval.toNat % M := by
      rw [HCOUNT]

@[rocq_alias Int64.shru'_shru']
theorem shru'_shru' (x : int) (y z : ClightPlus.Int.int)
    (HYLT : ClightPlus.Int.ltu y iwordsize' = true)
    (HZLT : ClightPlus.Int.ltu z iwordsize' = true)
    (_HADDLT : ClightPlus.Int.ltu (ClightPlus.Int.add y z) iwordsize' = true) :
    shru' (shru' x y) z = shru' x (ClightPlus.Int.add y z) := by
  have HY := ClightPlus.Int.ltu_inv y iwordsize' HYLT
  have HZ := ClightPlus.Int.ltu_inv z iwordsize' HZLT
  have HY' : 0 ≤ y.intval ∧ y.intval < 64 := by
    simpa [ClightPlus.Int.unsigned, ClightPlus.Int.intval, iwordsize',
      ClightPlus.Int.repr, wordRepr, wordModulus, zwordsize] using HY
  have HZ' : 0 ≤ z.intval ∧ z.intval < 64 := by
    simpa [ClightPlus.Int.unsigned, ClightPlus.Int.intval, iwordsize',
      ClightPlus.Int.repr, wordRepr, wordModulus, zwordsize] using HZ
  have HADD : (ClightPlus.Int.add y z).intval = y.intval + z.intval := by
    unfold ClightPlus.Int.add wordAdd
    simp only [wordRepr]
    apply _root_.Int.emod_eq_of_lt
    · omega
    · have HM : (128 : _root_.Int) < wordModulus 32 := by decide
      omega
  have HCOUNT : (ClightPlus.Int.add y z).intval.toNat =
      y.intval.toNat + z.intval.toNat := by
    rw [HADD]
    exact _root_.Int.toNat_add HY'.1 HZ'.1
  have HSHIFTRANGE :
      0 ≤ _root_.Int.shiftRight x.intval y.intval.toNat ∧
        _root_.Int.shiftRight x.intval y.intval.toNat < wordModulus 64 := by
    constructor
    · exact _root_.Int.le_shiftRight_of_nonneg x.intrange.1
    · exact lt_of_le_of_lt
        (_root_.Int.shiftRight_le_of_nonneg x.intrange.1) x.intrange.2
  have HSHIFTMOD :
      _root_.Int.shiftRight x.intval y.intval.toNat % wordModulus 64 =
        _root_.Int.shiftRight x.intval y.intval.toNat :=
    _root_.Int.emod_eq_of_lt HSHIFTRANGE.1 HSHIFTRANGE.2
  apply word_ext
  simp only [shru', unsigned, intval, ClightPlus.Int.unsigned,
    ClightPlus.Int.intval, repr, wordRepr]
  rw [HSHIFTMOD]
  calc
    _root_.Int.shiftRight
          (_root_.Int.shiftRight x.intval y.intval.toNat)
          z.intval.toNat % wordModulus 64 =
        _root_.Int.shiftRight x.intval
          (y.intval.toNat + z.intval.toNat) % wordModulus 64 := by
      congr 1
      exact (_root_.Int.shiftRight_add x.intval
        y.intval.toNat z.intval.toNat).symm
    _ = _root_.Int.shiftRight x.intval
          (ClightPlus.Int.add y z).intval.toNat % wordModulus 64 := by
      rw [HCOUNT]

@[rocq_alias Int64.shr'_shr']
theorem shr'_shr' (x : int) (y z : ClightPlus.Int.int)
    (HYLT : ClightPlus.Int.ltu y iwordsize' = true)
    (HZLT : ClightPlus.Int.ltu z iwordsize' = true)
    (_HADDLT : ClightPlus.Int.ltu (ClightPlus.Int.add y z) iwordsize' = true) :
    shr' (shr' x y) z = shr' x (ClightPlus.Int.add y z) := by
  have HY := ClightPlus.Int.ltu_inv y iwordsize' HYLT
  have HZ := ClightPlus.Int.ltu_inv z iwordsize' HZLT
  have HY' : 0 ≤ y.intval ∧ y.intval < 64 := by
    simpa [ClightPlus.Int.unsigned, ClightPlus.Int.intval, iwordsize',
      ClightPlus.Int.repr, wordRepr, wordModulus, zwordsize] using HY
  have HZ' : 0 ≤ z.intval ∧ z.intval < 64 := by
    simpa [ClightPlus.Int.unsigned, ClightPlus.Int.intval, iwordsize',
      ClightPlus.Int.repr, wordRepr, wordModulus, zwordsize] using HZ
  have HADD : (ClightPlus.Int.add y z).intval = y.intval + z.intval := by
    unfold ClightPlus.Int.add wordAdd
    simp only [wordRepr]
    apply _root_.Int.emod_eq_of_lt
    · omega
    · have HM : (128 : _root_.Int) < wordModulus 32 := by decide
      omega
  have HCOUNT : (ClightPlus.Int.add y z).intval.toNat =
      y.intval.toNat + z.intval.toNat := by
    rw [HADD]
    exact _root_.Int.toNat_add HY'.1 HZ'.1
  let q := _root_.Int.shiftRight (signed x) y.intval.toNat
  have HQ : min_signed ≤ q ∧ q ≤ max_signed := by
    have HS := signed_range x
    by_cases HNONNEG : 0 ≤ signed x
    · constructor
      · exact le_trans (by decide : min_signed ≤ 0)
          (_root_.Int.le_shiftRight_of_nonneg HNONNEG)
      · exact le_trans
          (_root_.Int.shiftRight_le_of_nonneg HNONNEG) HS.2
    · have HNONPOS : signed x ≤ 0 := le_of_not_ge HNONNEG
      constructor
      · exact le_trans HS.1
          (_root_.Int.le_shiftRight_of_nonpos HNONPOS)
      · exact le_trans
          (_root_.Int.shiftRight_le_of_nonpos HNONPOS)
          (by decide : 0 ≤ max_signed)
  have HQREP := signed_repr q HQ
  unfold signed repr at HQREP
  apply word_ext
  simp only [shr', ClightPlus.Int.unsigned, ClightPlus.Int.intval,
    repr, wordRepr]
  change _root_.Int.shiftRight
      (wordSigned (wordRepr 64 q)) z.intval.toNat % wordModulus 64 =
    _root_.Int.shiftRight (signed x)
      (ClightPlus.Int.add y z).intval.toNat % wordModulus 64
  rw [HQREP]
  calc
    _root_.Int.shiftRight q z.intval.toNat % wordModulus 64 =
        _root_.Int.shiftRight (signed x)
          (y.intval.toNat + z.intval.toNat) % wordModulus 64 := by
      congr 1
      unfold q
      exact (_root_.Int.shiftRight_add (signed x)
        y.intval.toNat z.intval.toNat).symm
    _ = _root_.Int.shiftRight (signed x)
          (ClightPlus.Int.add y z).intval.toNat % wordModulus 64 := by
      rw [HCOUNT]

@[rocq_alias Int64.or_ror']
theorem or_ror' (x : int) (y z : ClightPlus.Int.int)
    (HYLT : ClightPlus.Int.ltu y iwordsize' = true)
    (HZLT : ClightPlus.Int.ltu z iwordsize' = true)
    (HADD : ClightPlus.Int.add y z = iwordsize') :
    ror x (repr (ClightPlus.Int.unsigned z)) =
      or (shl' x y) (shru' x z) := by
  have HY := ClightPlus.Int.ltu_inv y iwordsize' HYLT
  have HZ := ClightPlus.Int.ltu_inv z iwordsize' HZLT
  have HY' : 0 ≤ ClightPlus.Int.unsigned y ∧
      ClightPlus.Int.unsigned y < 64 := by
    simpa [iwordsize', ClightPlus.Int.unsigned, ClightPlus.Int.intval,
      ClightPlus.Int.repr, wordRepr, wordModulus, zwordsize] using HY
  have HZ' : 0 ≤ ClightPlus.Int.unsigned z ∧
      ClightPlus.Int.unsigned z < 64 := by
    simpa [iwordsize', ClightPlus.Int.unsigned, ClightPlus.Int.intval,
      ClightPlus.Int.repr, wordRepr, wordModulus, zwordsize] using HZ
  have HUADD : ClightPlus.Int.unsigned (ClightPlus.Int.add y z) =
      ClightPlus.Int.unsigned y + ClightPlus.Int.unsigned z := by
    rw [ClightPlus.Int.add_unsigned]
    apply ClightPlus.Int.unsigned_repr
    constructor
    · omega
    · have HMAX : (128 : _root_.Int) < ClightPlus.Int.max_unsigned := by
        decide
      omega
  have HIWORD : ClightPlus.Int.unsigned iwordsize' = 64 := by
    simp [iwordsize', zwordsize, ClightPlus.Int.unsigned, ClightPlus.Int.intval,
      ClightPlus.Int.repr, wordRepr, wordModulus]
  have HSUM : ClightPlus.Int.unsigned y + ClightPlus.Int.unsigned z = 64 := by
    have EQ := congrArg ClightPlus.Int.unsigned HADD
    rw [HUADD, HIWORD] at EQ
    exact EQ
  have HZMOD : z.intval % (64 : _root_.Int) = z.intval :=
    _root_.Int.emod_eq_of_lt HZ'.1 HZ'.2
  have HCOUNT : (64 - z.intval).toNat = y.intval.toNat := by
    have EQ : (64 : _root_.Int) - z.intval = y.intval := by
      change (64 : _root_.Int) - ClightPlus.Int.unsigned z =
        ClightPlus.Int.unsigned y
      omega
    rw [EQ]
  have HZMODWORD : z.intval % wordModulus 64 = z.intval := by
    apply _root_.Int.emod_eq_of_lt HZ'.1
    have HM : (64 : _root_.Int) < wordModulus 64 := by decide
    omega
  have HR := x.intrange
  cases HX : x.intval with
  | ofNat xn =>
      apply word_ext
      simp only [ror, wordRor, or, wordOr, shl', shru', repr,
        unsigned, intval, wordRepr, ClightPlus.Int.unsigned,
        ClightPlus.Int.intval]
      rw [HX, HZMODWORD]
      have HNAT64 : (((64 : Nat) : _root_.Int)) = 64 := by rfl
      rw [HNAT64, HZMOD, HCOUNT]
      unfold wordModulus
      change
        ((((xn >>> (ClightPlus.Int.unsigned z).toNat) |||
              (xn <<< (ClightPlus.Int.unsigned y).toNat)) %
            (2 : Nat) ^ 64 : Nat) : _root_.Int) =
          (((((xn <<< (ClightPlus.Int.unsigned y).toNat) %
                (2 : Nat) ^ 64) |||
              ((xn >>> (ClightPlus.Int.unsigned z).toNat) %
                (2 : Nat) ^ 64)) %
            (2 : Nat) ^ 64 : Nat) : _root_.Int)
      congr 1
      rw [Nat.or_comm
        (xn >>> (ClightPlus.Int.unsigned z).toNat)
        (xn <<< (ClightPlus.Int.unsigned y).toNat)]
      rw [Nat.or_mod_two_pow]
      exact (Nat.mod_eq_of_lt (Nat.or_lt_two_pow
        (Nat.mod_lt _ (Nat.two_pow_pos 64))
        (Nat.mod_lt _ (Nat.two_pow_pos 64)))).symm
  | negSucc xn =>
      rw [HX] at HR
      omega

@[rocq_alias Int64.int_of_one_bits']
def int_of_one_bits' : List ClightPlus.Int.int → int
  | [] => zero
  | a :: b => add (shl' one a) (int_of_one_bits' b)

@[rocq_alias Int64.one_bits'_decomp]
theorem one_bits'_decomp (x : int) :
    x = int_of_one_bits' (one_bits' x) := by
  have HADD (u v : _root_.Int) :
      add (repr u) (repr v) = repr (u + v) := by
    apply word_ext
    simp only [add, repr, wordAdd, wordRepr]
    exact (_root_.Int.add_emod u v (wordModulus 64)).symm
  have HCONNECT : ∀ l : List _root_.Int,
      (∀ i, i ∈ l → 0 ≤ i ∧ i < 64) →
      repr (powerserie l) =
        int_of_one_bits' (l.map ClightPlus.Int.repr) := by
    intro l
    induction l with
    | nil =>
        intro HR
        rfl
    | cons a l IH =>
        intro HR
        have HA : 0 ≤ a ∧ a < 64 := HR a (by simp)
        have HT : ∀ i, i ∈ l → 0 ≤ i ∧ i < 64 := by
          intro i HI
          exact HR i (by simp [HI])
        have HAMAX : 0 ≤ a ∧ a ≤ ClightPlus.Int.max_unsigned := by
          constructor
          · exact HA.1
          · unfold ClightPlus.Int.max_unsigned wordMaxUnsigned wordModulus
            omega
        simp only [powerserie, List.map_cons, int_of_one_bits']
        rw [shl'_one_two_p]
        rw [ClightPlus.Int.unsigned_repr a HAMAX]
        rw [← IH HT]
        rw [HADD]
  have HUR := unsigned_range x
  have HPOW : unsigned x < (2 : _root_.Int) ^ wordsize := by
    unfold modulus wordModulus at HUR
    unfold wordsize
    exact HUR.2
  have HDECOMP :=
    Z_one_bits_powerserie wordsize (unsigned x) HUR.1 HPOW
  have HRANGE : ∀ i,
      i ∈ Z_one_bits wordsize (unsigned x) 0 →
      0 ≤ i ∧ i < 64 := by
    intro i HI
    have HR := Z_one_bits_range wordsize (unsigned x) i HI
    unfold wordsize at HR
    exact HR
  calc
    x = repr (unsigned x) := (repr_unsigned x).symm
    _ = repr (powerserie (Z_one_bits wordsize (unsigned x) 0)) := by
      exact congrArg repr HDECOMP
    _ = int_of_one_bits'
        ((Z_one_bits wordsize (unsigned x) 0).map ClightPlus.Int.repr) :=
      HCONNECT _ HRANGE
    _ = int_of_one_bits' (one_bits' x) := by rfl

@[rocq_alias Int64.is_power2'_rng]
theorem is_power2'_rng (n : int) (logn : ClightPlus.Int.int)
    (H : is_power2' n = some logn) :
    0 ≤ ClightPlus.Int.unsigned logn ∧
      ClightPlus.Int.unsigned logn < zwordsize := by
  unfold is_power2' at H
  cases HB : Z_one_bits wordsize (unsigned n) 0 with
  | nil => simp [HB] at H
  | cons i l =>
      cases l with
      | nil =>
          simp only [HB, Option.some.injEq] at H
          subst logn
          have HR := Z_one_bits_range wordsize (unsigned n) i (by
            rw [HB]
            simp)
          have HIRANGE : 0 ≤ i ∧
              i ≤ ClightPlus.Int.max_unsigned := by
            constructor
            · exact HR.1
            · unfold wordsize at HR
              unfold ClightPlus.Int.max_unsigned wordMaxUnsigned wordModulus
              omega
          rw [ClightPlus.Int.unsigned_repr i HIRANGE]
          unfold wordsize at HR
          exact HR
      | cons j l => simp [HB] at H

@[rocq_alias Int64.is_power2'_range]
theorem is_power2'_range (n : int) (logn : ClightPlus.Int.int)
    (H : is_power2' n = some logn) :
    ClightPlus.Int.ltu logn iwordsize' = true := by
  unfold ClightPlus.Int.ltu wordLtu
  apply decide_eq_true
  change ClightPlus.Int.unsigned logn <
    ClightPlus.Int.unsigned iwordsize'
  unfold iwordsize'
  have HSIZE : 0 ≤ zwordsize ∧
      zwordsize ≤ ClightPlus.Int.max_unsigned := by
    unfold zwordsize ClightPlus.Int.max_unsigned wordMaxUnsigned wordModulus
    omega
  rw [ClightPlus.Int.unsigned_repr zwordsize HSIZE]
  exact (is_power2'_rng n logn H).2

@[rocq_alias Int64.is_power2'_correct]
theorem is_power2'_correct (n : int) (logn : ClightPlus.Int.int)
    (H : is_power2' n = some logn) :
    unsigned n = two_p (ClightPlus.Int.unsigned logn) := by
  unfold is_power2' at H
  cases HB : Z_one_bits wordsize (unsigned n) 0 with
  | nil => simp [HB] at H
  | cons i l =>
      cases l with
      | nil =>
          simp only [HB, Option.some.injEq] at H
          subst logn
          have HR := Z_one_bits_range wordsize (unsigned n) i (by
            rw [HB]
            simp)
          have HIRANGE : 0 ≤ i ∧
              i ≤ ClightPlus.Int.max_unsigned := by
            constructor
            · exact HR.1
            · unfold wordsize at HR
              unfold ClightPlus.Int.max_unsigned wordMaxUnsigned wordModulus
              omega
          rw [ClightPlus.Int.unsigned_repr i HIRANGE]
          have HUR := unsigned_range n
          have HPOW : unsigned n < (2 : _root_.Int) ^ wordsize := by
            unfold modulus wordModulus at HUR
            unfold wordsize
            exact HUR.2
          have HDECOMP :=
            Z_one_bits_powerserie wordsize (unsigned n) HUR.1 HPOW
          rw [HB] at HDECOMP
          simpa [powerserie] using HDECOMP
      | cons j l => simp [HB] at H

@[rocq_alias Int64.mul_pow2']
theorem mul_pow2' (x n : int) (logn : ClightPlus.Int.int)
    (H : is_power2' n = some logn) :
    mul x n = shl' x logn := by
  rw [shl'_mul, shl'_one_two_p]
  rw [← repr_unsigned n]
  exact congrArg (mul x) (congrArg repr (is_power2'_correct n logn H))

@[rocq_alias Int64.divu_pow2']
theorem divu_pow2' (x n : int) (logn : ClightPlus.Int.int)
    (H : is_power2' n = some logn) :
    divu x n = shru' x logn := by
  have H0 := is_power2'_correct n logn H
  change n.intval = two_p logn.intval at H0
  apply word_ext
  simp only [divu, wordDivu, shru', repr, wordRepr, unsigned, intval,
    ClightPlus.Int.unsigned, ClightPlus.Int.intval]
  rw [H0]
  change x.intval / two_p logn.intval % wordModulus 64 =
    (x.intval >>> logn.intval.toNat) % wordModulus 64
  rw [_root_.Int.shiftRight_eq_div_pow]
  have HNONNEG : ¬logn.intval < 0 := by
    exact not_lt_of_ge logn.intrange.1
  simp only [two_p, if_neg HNONNEG]
  rw [_root_.Int.natCast_pow]
  rfl

@[rocq_alias Int64.lt_sub_overflow]
theorem lt_sub_overflow (x y : int) :
    xor (sub_overflow x y zero) (negative (sub x y)) =
      if lt x y then one else zero := by
  let X := signed x
  let Y := signed y
  let D := X - Y
  have RX := signed_range x
  have RY := signed_range y
  have HM : modulus = 2 * half_modulus := by decide
  have HMIN : min_signed = -half_modulus := by rfl
  have HMAX : max_signed = half_modulus - 1 := by rfl
  have HHPOS : 0 < half_modulus := half_modulus_pos
  rw [HMIN, HMAX] at RX RY
  have HDLOW : -modulus < D := by
    unfold D X Y
    omega
  have HDHIGH : D < modulus := by
    unfold D X Y
    omega
  by_cases HD0 : 0 ≤ D
  · have HLTXY : lt x y = false := by
      unfold lt wordLt
      change decide (X < Y) = false
      apply decide_eq_false
      unfold D at HD0
      omega
    by_cases HDH : D < half_modulus
    · have HSUB : signed (sub x y) = D := by
        rw [sub_signed]
        change signed (repr D) = D
        apply signed_repr
        constructor
        · rw [HMIN]
          omega
        · rw [HMAX]
          omega
      have HOVER : sub_overflow x y zero = zero := by
        unfold sub_overflow
        rw [signed_zero]
        rw [_root_.Int.sub_zero]
        change
          (if decide (min_signed ≤ D) && decide (D ≤ max_signed) then
            zero
          else one) = zero
        have HLO : decide (min_signed ≤ D) = true := by
          apply decide_eq_true
          rw [HMIN]
          omega
        have HHI : decide (D ≤ max_signed) = true := by
          apply decide_eq_true
          rw [HMAX]
          omega
        simp only [HLO, HHI, Bool.and_self, Bool.true_eq, if_true]
      have HNEG : negative (sub x y) = zero := by
        unfold negative
        have HLT : lt (sub x y) zero = false := by
          unfold lt wordLt
          change decide (signed (sub x y) < signed zero) = false
          rw [signed_zero, HSUB]
          exact decide_eq_false (by omega)
        simp only [HLT, Bool.false_eq_true, if_false]
      simp only [HOVER, HNEG, HLTXY, Bool.false_eq_true, if_false]
      exact xor_zero zero
    · have HEMOD : D % modulus = D :=
        _root_.Int.emod_eq_of_lt HD0 HDHIGH
      have HSUB : signed (sub x y) = D - modulus := by
        rw [sub_signed]
        change signed (repr D) = D - modulus
        rw [signed_repr_eq, HEMOD, if_neg HDH]
      have HOVER : sub_overflow x y zero = one := by
        unfold sub_overflow
        rw [signed_zero]
        rw [_root_.Int.sub_zero]
        change
          (if decide (min_signed ≤ D) && decide (D ≤ max_signed) then
            zero
          else one) = one
        have HHI : decide (D ≤ max_signed) = false := by
          apply decide_eq_false
          rw [HMAX]
          omega
        simp only [HHI, Bool.and_false, Bool.false_eq_true, if_false]
      have HNEG : negative (sub x y) = one := by
        unfold negative
        have HLT : lt (sub x y) zero = true := by
          unfold lt wordLt
          change decide (signed (sub x y) < signed zero) = true
          rw [signed_zero, HSUB]
          apply decide_eq_true
          omega
        simp only [HLT, Bool.true_eq, if_true]
      simp only [HOVER, HNEG, HLTXY, Bool.false_eq_true, if_false]
      exact xor_idem one
  · have HDNEG : D < 0 := lt_of_not_ge HD0
    have HLTXY : lt x y = true := by
      unfold lt wordLt
      change decide (X < Y) = true
      apply decide_eq_true
      unfold D at HDNEG
      omega
    by_cases HDMIN : D < -half_modulus
    · have HEMOD : D % modulus = D + modulus := by
        rw [_root_.Int.emod_eq_add_self_emod]
        apply _root_.Int.emod_eq_of_lt
        · omega
        · omega
      have HSUB : signed (sub x y) = D + modulus := by
        rw [sub_signed]
        change signed (repr D) = D + modulus
        rw [signed_repr_eq, HEMOD]
        rw [if_pos (by omega)]
      have HOVER : sub_overflow x y zero = one := by
        unfold sub_overflow
        rw [signed_zero]
        rw [_root_.Int.sub_zero]
        change
          (if decide (min_signed ≤ D) && decide (D ≤ max_signed) then
            zero
          else one) = one
        have HLO : decide (min_signed ≤ D) = false := by
          apply decide_eq_false
          rw [HMIN]
          exact not_le_of_gt HDMIN
        simp only [HLO, Bool.false_and, Bool.false_eq_true, if_false]
      have HNEG : negative (sub x y) = zero := by
        unfold negative
        have HLT : lt (sub x y) zero = false := by
          unfold lt wordLt
          change decide (signed (sub x y) < signed zero) = false
          rw [signed_zero, HSUB]
          apply decide_eq_false
          omega
        simp only [HLT, Bool.false_eq_true, if_false]
      simp only [HOVER, HNEG, HLTXY, Bool.true_eq, if_true]
      exact xor_zero one
    · have HSUB : signed (sub x y) = D := by
        rw [sub_signed]
        change signed (repr D) = D
        apply signed_repr
        constructor
        · rw [HMIN]
          exact le_of_not_gt HDMIN
        · rw [HMAX]
          omega
      have HOVER : sub_overflow x y zero = zero := by
        unfold sub_overflow
        rw [signed_zero]
        rw [_root_.Int.sub_zero]
        change
          (if decide (min_signed ≤ D) && decide (D ≤ max_signed) then
            zero
          else one) = zero
        have HLO : decide (min_signed ≤ D) = true := by
          apply decide_eq_true
          rw [HMIN]
          exact le_of_not_gt HDMIN
        have HHI : decide (D ≤ max_signed) = true := by
          apply decide_eq_true
          rw [HMAX]
          omega
        simp only [HLO, HHI, Bool.and_self, Bool.true_eq, if_true]
      have HNEG : negative (sub x y) = one := by
        unfold negative
        have HLT : lt (sub x y) zero = true := by
          unfold lt wordLt
          change decide (signed (sub x y) < signed zero) = true
          rw [signed_zero, HSUB]
          exact decide_eq_true HDNEG
        simp only [HLT, Bool.true_eq, if_true]
      simp only [HOVER, HNEG, HLTXY, Bool.true_eq, if_true]
      exact xor_zero_l one

@[rocq_alias Int64.signed_eq]
theorem signed_eq (x y : int) :
    eq x y = decide (signed x = signed y) := by
  by_cases HXY : x = y
  · subst y
    simp [eq, wordEq]
  · have HINT : x.intval ≠ y.intval := by
      intro H
      exact HXY (word_ext x y H)
    have HSIGNED : signed x ≠ signed y := by
      intro H
      apply HXY
      rw [← repr_signed x, ← repr_signed y, H]
    simp [eq, wordEq, HINT, HSIGNED]

@[rocq_alias Int64.not_lt]
theorem not_lt (x y : int) :
    (!lt y x) = (lt x y || eq x y) := by
  rw [signed_eq]
  unfold lt wordLt
  refine (@Bool.eq_iff_iff (!decide (signed y < signed x))
    (decide (signed x < signed y) ||
      decide (signed x = signed y))).mpr ?_
  rw [Bool.not_eq]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro H
    have HREV : ¬ signed y < signed x := by
      intro HLT
      exact H (decide_eq_true HLT)
    omega
  · intro H HDEC
    have HREV : signed y < signed x := of_decide_eq_true HDEC
    rcases H with HLT | HEQ <;> omega

@[rocq_alias Int64.lt_not]
theorem lt_not (x y : int) :
    lt y x = ((!lt x y) && (!eq x y)) := by
  rw [← Bool.not_or, ← not_lt x y, Bool.not_not]

@[rocq_alias Int64.not_ltu]
theorem not_ltu (x y : int) :
    (!ltu y x) = (ltu x y || eq x y) := by
  unfold ltu wordLtu eq wordEq
  refine (@Bool.eq_iff_iff (!decide (x.intval > y.intval))
    (decide (x.intval < y.intval) ||
      decide (x.intval = y.intval))).mpr ?_
  rw [Bool.not_eq]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro H
    have HREV : ¬ x.intval > y.intval := by
      intro HLT
      exact H (decide_eq_true HLT)
    omega
  · intro H HDEC
    have HREV : x.intval > y.intval := of_decide_eq_true HDEC
    rcases H with HLT | HEQ <;> omega

@[rocq_alias Int64.ltu_not]
theorem ltu_not (x y : int) :
    ltu y x = ((!ltu x y) && (!eq x y)) := by
  rw [← Bool.not_or, ← not_ltu x y, Bool.not_not]

end Int64

@[rocq_alias int64]
abbrev int64 := Int64.int

namespace Ptrofs

@[irreducible, rocq_alias Wordsize_Ptrofs.wordsize]
def wordsize : Nat := if Archi.ptr64 then 64 else 32

@[rocq_alias Ptrofs.int]
abbrev int := word wordsize

@[match_pattern, rocq_alias Ptrofs.mkint]
abbrev mkint (intval : _root_.Int)
    (intrange : -1 < intval ∧ intval < (2 : _root_.Int) ^ wordsize) : int :=
  word.mk intval intrange

@[rocq_alias Ptrofs.intval]
def intval (n : int) : _root_.Int := n.intval

@[rocq_alias Ptrofs.unsigned]
def unsigned (n : int) : _root_.Int := intval n

@[rocq_alias Ptrofs.zwordsize]
def zwordsize : _root_.Int := wordsize

@[rocq_alias Ptrofs.modulus]
def modulus : _root_.Int := wordModulus wordsize

@[rocq_alias Ptrofs.half_modulus]
def half_modulus : _root_.Int := wordHalfModulus wordsize

@[rocq_alias Ptrofs.max_unsigned]
def max_unsigned : _root_.Int := wordMaxUnsigned wordsize

@[rocq_alias Ptrofs.max_signed]
def max_signed : _root_.Int := wordMaxSigned wordsize

@[rocq_alias Ptrofs.min_signed]
def min_signed : _root_.Int := wordMinSigned wordsize

@[rocq_alias Ptrofs.signed]
def signed (n : int) : _root_.Int := wordSigned n

@[irreducible, rocq_alias Ptrofs.repr]
def repr (x : _root_.Int) : int := wordRepr wordsize x

@[rocq_alias Ptrofs.zero]
def zero : int := repr 0

@[rocq_alias Ptrofs.one]
def one : int := repr 1

@[rocq_alias Ptrofs.mone]
def mone : int := repr (-1)

@[rocq_alias Ptrofs.eq]
def eq (x y : int) : Bool := wordEq x y

@[rocq_alias Ptrofs.lt]
def lt (x y : int) : Bool := wordLt x y

@[rocq_alias Ptrofs.ltu]
def ltu (x y : int) : Bool := wordLtu x y

@[rocq_alias Ptrofs.neg]
def neg (x : int) : int := wordNeg x

@[rocq_alias Ptrofs.add]
def add (x y : int) : int := wordAdd x y

@[rocq_alias Ptrofs.sub]
def sub (x y : int) : int := wordSub x y

@[rocq_alias Ptrofs.mul]
def mul (x y : int) : int := wordMul x y

@[rocq_alias Ptrofs.mulhu]
def mulhu (x y : int) : int := wordMulhu x y

@[rocq_alias Ptrofs.mulhs]
def mulhs (x y : int) : int := wordMulhs x y

@[rocq_alias Ptrofs.negative]
def negative (x : int) : int :=
  if lt x zero then one else zero

@[rocq_alias Ptrofs.sub_overflow]
def sub_overflow (x y bin : int) : int :=
  let s := signed x - signed y - signed bin
  if decide (min_signed ≤ s) && decide (s ≤ max_signed) then zero else one

@[rocq_alias Ptrofs.divs]
def divs (x y : int) : int := wordDivs x y

@[rocq_alias Ptrofs.ror]
def ror (x y : int) : int := wordRor x y

@[rocq_alias Ptrofs.divmodu2]
def divmodu2 (nhi nlo d : int) : Option (int × int) :=
  wordDivmodu2 nhi nlo d

@[rocq_alias Ptrofs.divmods2]
def divmods2 (nhi nlo d : int) : Option (int × int) :=
  wordDivmods2 nhi nlo d

@[rocq_alias Ptrofs.xor]
def xor (x y : int) : int := wordXor x y

@[rocq_alias Ptrofs.xor_commut]
theorem xor_commut (x y : int) : xor x y = xor y x := by
  unfold xor wordXor
  congr 1
  cases x.intval <;> cases y.intval <;>
    simp [_root_.Int.xor, Nat.xor_comm]

@[rocq_alias Ptrofs.xor_assoc]
theorem xor_assoc (x y z : int) :
    xor (xor x y) z = xor x (xor y z) := by
  apply word_ext
  unfold xor wordXor
  simp only [wordRepr]
  have Hx := x.intrange
  have Hy := y.intrange
  have Hz := z.intrange
  cases hx : x.intval with
  | ofNat xn =>
      rw [hx] at Hx
      cases hy : y.intval with
      | ofNat yn =>
          rw [hy] at Hy
          cases hz : z.intval with
          | ofNat zn =>
              rw [hz] at Hz
              have Hxn : xn < 2 ^ wordsize :=
                _root_.Int.ofNat_lt.mp (by
                  simpa only [_root_.Int.natCast_pow] using! Hx.2)
              have Hyn : yn < 2 ^ wordsize :=
                _root_.Int.ofNat_lt.mp (by
                  simpa only [_root_.Int.natCast_pow] using! Hy.2)
              have Hzn : zn < 2 ^ wordsize :=
                _root_.Int.ofNat_lt.mp (by
                  simpa only [_root_.Int.natCast_pow] using! Hz.2)
              have Hxy := Nat.xor_lt_two_pow Hxn Hyn
              have Hyz := Nat.xor_lt_two_pow Hyn Hzn
              have HxyMod :
                  ((xn ^^^ yn : Nat) : _root_.Int) %
                      (2 : _root_.Int) ^ wordsize =
                    (xn ^^^ yn : Nat) := by
                apply _root_.Int.emod_eq_of_lt
                · omega
                · exact_mod_cast Hxy
              have HyzMod :
                  ((yn ^^^ zn : Nat) : _root_.Int) %
                      (2 : _root_.Int) ^ wordsize =
                    (yn ^^^ zn : Nat) := by
                apply _root_.Int.emod_eq_of_lt
                · omega
                · exact_mod_cast Hyz
              simp [_root_.Int.xor, wordModulus,
                HxyMod, HyzMod, Nat.xor_assoc]
          | negSucc zn =>
              rw [hz] at Hz
              omega
      | negSucc yn =>
          rw [hy] at Hy
          omega
  | negSucc xn =>
      rw [hx] at Hx
      omega

@[rocq_alias Ptrofs.xor_zero]
theorem xor_zero (x : int) : xor x zero = x := by
  apply word_ext
  simp only [xor, zero, wordXor, repr, wordRepr]
  have Hnonneg : 0 ≤ x.intval := by
    have H := x.intrange.1
    omega
  have Hlt := x.intrange.2
  cases h : x.intval with
  | ofNat n =>
      rw [h] at Hnonneg Hlt
      simp only [_root_.Int.xor, _root_.Int.zero_emod, Nat.xor_zero]
      exact _root_.Int.emod_eq_of_lt Hnonneg
        (by simpa [wordModulus] using Hlt)
  | negSucc n =>
      rw [h] at Hnonneg
      omega

@[rocq_alias Ptrofs.xor_zero_l]
theorem xor_zero_l (x : int) : xor zero x = x := by
  rw [xor_commut]
  exact xor_zero x

@[rocq_alias Ptrofs.xor_idem]
theorem xor_idem (x : int) : xor x x = zero := by
  apply word_ext
  unfold xor zero wordXor repr
  simp only [wordRepr]
  have Hx := x.intrange
  cases hx : x.intval with
  | ofNat xn =>
      simp [_root_.Int.xor, Nat.xor_self]
  | negSucc xn =>
      rw [hx] at Hx
      omega

@[rocq_alias Ptrofs.zero_ext]
def zero_ext (n : _root_.Int) (x : int) : int := wordZeroExt n x

@[rocq_alias Ptrofs.sign_ext]
def sign_ext (n : _root_.Int) (x : int) : int := wordSignExt n x

@[rocq_alias Ptrofs.cmpu]
def cmpu (c : comparison) (x y : int) : Bool := wordCmpu c x y

@[rocq_alias Ptrofs.negate_cmpu]
theorem negate_cmpu (c : comparison) (x y : int) :
    cmpu (negate_comparison c) x y = !(cmpu c x y) := by
  cases c <;> simp [cmpu, wordCmpu, negate_comparison]

@[rocq_alias Ptrofs.swap_cmpu]
theorem swap_cmpu (c : comparison) (x y : int) :
    cmpu (swap_comparison c) x y = cmpu c y x := by
  cases c <;> simp [cmpu, wordCmpu, swap_comparison, wordEq, eq_comm]

@[rocq_alias Ptrofs.to_int]
def to_int (x : int) : Int.int := Int.repr (unsigned x)

@[rocq_alias Ptrofs.to_int64]
def to_int64 (x : int) : Int64.int := Int64.repr (unsigned x)

@[rocq_alias Ptrofs.of_int]
def of_int (x : Int.int) : int := repr (Int.unsigned x)

@[rocq_alias Ptrofs.of_intu]
def of_intu := of_int

@[rocq_alias Ptrofs.of_ints]
def of_ints (x : Int.int) : int := repr (Int.signed x)

@[rocq_alias Ptrofs.of_int64]
def of_int64 (x : Int64.int) : int := repr (Int64.unsigned x)

@[rocq_alias Ptrofs.of_int64u]
def of_int64u := of_int64

@[rocq_alias Ptrofs.of_int64s]
def of_int64s (x : Int64.int) : int := repr (Int64.signed x)

@[rocq_alias Ptrofs.unsigned_range]
theorem unsigned_range (i : int) :
    0 ≤ unsigned i ∧ unsigned i < modulus := by
  constructor
  · have H := i.intrange.1
    simp only [unsigned, intval] at *
    omega
  · simpa only [unsigned, intval, modulus, wordModulus] using
      i.intrange.2

@[rocq_alias Ptrofs.unsigned_range_2]
theorem unsigned_range_2 (i : int) :
    0 ≤ unsigned i ∧ unsigned i ≤ max_unsigned := by
  have H := unsigned_range i
  constructor
  · exact H.1
  · unfold max_unsigned wordMaxUnsigned modulus at *
    omega

@[rocq_alias Ptrofs.unsigned_repr]
theorem unsigned_repr (z : _root_.Int)
    (H : 0 ≤ z ∧ z ≤ max_unsigned) : unsigned (repr z) = z := by
  have Hmod : 0 < modulus := by
    exact wordModulus_pos wordsize
  have Hlt : z < modulus := by
    unfold modulus
    unfold max_unsigned wordMaxUnsigned at H
    omega
  simp only [unsigned, intval, repr, wordRepr]
  exact _root_.Int.emod_eq_of_lt H.1 Hlt

@[rocq_alias Ptrofs.signed_repr]
theorem signed_repr (z : _root_.Int)
    (H : min_signed ≤ z ∧ z ≤ max_signed) :
    signed (repr z) = z := by
  simp only [signed, wordSigned, repr, wordRepr, min_signed, max_signed,
    wordMinSigned, wordMaxSigned, wordHalfModulus,
    wordsize, Archi.ptr64, wordModulus, ite_true] at H ⊢
  have hpow : (2 : _root_.Int) ^ 64 = 18446744073709551616 := by decide
  have hhalf : (18446744073709551616 : _root_.Int) / 2 =
      9223372036854775808 := by decide
  rw [hpow, hhalf] at H ⊢
  by_cases Hz : 0 ≤ z
  · rw [_root_.Int.emod_eq_of_lt Hz (by omega)]
    rw [if_pos (by omega)]
  · have Hemod : z % 18446744073709551616 =
        z + 18446744073709551616 := by
      rw [_root_.Int.emod_eq_add_self_emod]
      apply _root_.Int.emod_eq_of_lt <;> omega
    rw [Hemod, if_neg (by omega)]
    omega

@[rocq_alias Ptrofs.unsigned_repr_eq]
theorem unsigned_repr_eq (z : _root_.Int) :
    unsigned (repr z) = z % modulus := by
  unfold unsigned intval repr modulus wordRepr wordModulus
  rfl

@[rocq_alias Ptrofs.unsigned_zero]
theorem unsigned_zero : unsigned zero = 0 := by
  unfold zero
  rw [unsigned_repr_eq]
  simp

@[rocq_alias Ptrofs.unsigned_one]
theorem unsigned_one : unsigned one = 1 := by
  unfold one
  rw [unsigned_repr_eq]
  unfold modulus wordsize wordModulus
  simp [Archi.ptr64]

@[rocq_alias Ptrofs.eqm]
def eqm (x y : _root_.Int) : Prop :=
  _root_.Int.ModEq modulus x y

@[rocq_alias Ptrofs.eqm_samerepr]
theorem eqm_samerepr (x y : _root_.Int) (H : eqm x y) :
    repr x = repr y := by
  apply word_ext
  unfold eqm _root_.Int.ModEq at H
  simpa only [repr, wordRepr, modulus] using H

@[rocq_alias Ptrofs.eqm_unsigned_repr]
theorem eqm_unsigned_repr (z : _root_.Int) :
    eqm z (unsigned (repr z)) := by
  unfold eqm _root_.Int.ModEq
  rw [unsigned_repr_eq]
  rw [_root_.Int.emod_emod]

@[rocq_alias Ptrofs.modulus_eq32]
theorem modulus_eq32 (H : Archi.ptr64 = false) :
    modulus = Int.modulus := by
  unfold modulus wordsize Int.modulus
  rw [H]
  simp only [Bool.false_eq_true, if_false]

@[rocq_alias Ptrofs.eqm32]
theorem eqm32 (H : Archi.ptr64 = false) (x y : _root_.Int) :
    Int.eqm x y ↔ eqm x y := by
  unfold Int.eqm eqm
  rw [modulus_eq32 H]

@[rocq_alias Ptrofs.modulus_eq64]
theorem modulus_eq64 (H : Archi.ptr64 = true) :
    modulus = Int64.modulus := by
  unfold modulus wordsize Int64.modulus
  rw [H]
  rw [if_pos (show true = true from rfl)]

@[rocq_alias Ptrofs.eqm64]
theorem eqm64 (H : Archi.ptr64 = true) (x y : _root_.Int) :
    Int64.eqm x y ↔ eqm x y := by
  unfold Int64.eqm eqm
  rw [modulus_eq64 H]

@[rocq_alias Ptrofs.repr_unsigned]
theorem repr_unsigned (i : int) : repr (unsigned i) = i := by
  apply word_ext
  simp only [repr, unsigned, intval, wordRepr]
  exact _root_.Int.emod_eq_of_lt i.intrange.1 i.intrange.2

@[rocq_alias Ptrofs.repr_signed]
theorem repr_signed (i : int) : repr (signed i) = i := by
  calc
    repr (signed i) = repr (unsigned i) := by
      apply eqm_samerepr
      unfold eqm signed unsigned wordSigned intval
      split
      · exact _root_.Int.ModEq.refl _
      · unfold _root_.Int.ModEq modulus wordModulus
        rw [_root_.Int.sub_emod, _root_.Int.emod_self]
        simp
    _ = i := repr_unsigned i

@[rocq_alias Ptrofs.add_unsigned]
theorem add_unsigned (x y : int) :
    add x y = repr (unsigned x + unsigned y) := by
  unfold add wordAdd repr unsigned intval
  rfl

@[rocq_alias Ptrofs.add_commut]
theorem add_commut (x y : int) : add x y = add y x := by
  apply word_ext
  simp only [add, wordAdd, wordRepr]
  rw [_root_.Int.add_comm]

@[rocq_alias Ptrofs.sub_add_opp]
theorem sub_add_opp (x y : int) : sub x y = add x (neg y) := by
  apply word_ext
  simp only [sub, add, neg, wordSub, wordAdd, wordNeg, wordRepr]
  rw [_root_.Int.add_emod_emod]
  rfl

@[rocq_alias Ptrofs.sub_shifted]
theorem sub_shifted (x y z : int) :
    sub (add x z) (add y z) = sub x y := by
  apply word_ext
  simp only [sub, add, wordSub, wordAdd, wordRepr]
  let M := wordModulus wordsize
  change _root_.Int.ModEq M
    ((x.intval + z.intval) % M - (y.intval + z.intval) % M)
    (x.intval - y.intval)
  have hleft : (x.intval + z.intval) % M ≡
      x.intval + z.intval [ZMOD M] := by
    unfold _root_.Int.ModEq
    simp only [_root_.Int.emod_emod]
  have hright : (y.intval + z.intval) % M ≡
      y.intval + z.intval [ZMOD M] := by
    unfold _root_.Int.ModEq
    simp only [_root_.Int.emod_emod]
  have H := hleft.sub hright
  convert H using 1
  all_goals omega

@[rocq_alias Ptrofs.eq_true]
theorem eq_true (x : int) : eq x x = true := by
  simp [eq, wordEq]

@[rocq_alias Ptrofs.same_if_eq]
theorem same_if_eq (x y : int) (H : eq x y = true) : x = y := by
  apply word_ext
  simpa [eq, wordEq, unsigned, intval] using H

@[rocq_alias Ptrofs.eq_spec]
theorem eq_spec (x y : int) :
    if eq x y then x = y else x ≠ y := by
  unfold eq wordEq
  split
  · rename_i h
    exact word_ext x y (of_decide_eq_true h)
  · rename_i h
    intro hxy
    subst y
    simp at h

@[rocq_alias Ptrofs.add_zero]
theorem add_zero (x : int) : add x zero = x := by
  apply word_ext
  simp only [add, zero, wordAdd, repr, wordRepr]
  rw [_root_.Int.zero_emod, _root_.Int.add_zero]
  simpa [wordModulus] using
    Int.emod_eq_of_lt x.intrange.1 x.intrange.2

@[rocq_alias Ptrofs.sub_zero_l]
theorem sub_zero_l (x : int) : sub x zero = x := by
  apply word_ext
  simp only [sub, zero, wordSub, repr, wordRepr]
  rw [Int.zero_emod, Int.sub_zero]
  simpa [wordModulus] using
    Int.emod_eq_of_lt x.intrange.1 x.intrange.2

@[rocq_alias Ptrofs.add_zero_l]
theorem add_zero_l (x : int) : add zero x = x := by
  apply word_ext
  simp only [add, zero, wordAdd, repr, wordRepr]
  rw [Int.zero_emod, Int.zero_add]
  simpa [wordModulus] using
    Int.emod_eq_of_lt x.intrange.1 x.intrange.2

@[rocq_alias Ptrofs.add_assoc]
theorem add_assoc (x y z : int) : add (add x y) z = add x (add y z) := by
  apply word_ext
  simp only [add, wordAdd, wordRepr]
  rw [Int.emod_add_emod, Int.add_emod_emod]
  congr 1
  omega

@[rocq_alias Ptrofs.add_neg_zero]
theorem add_neg_zero (x : int) : add x (neg x) = zero := by
  apply word_ext
  simp [add, neg, zero, wordAdd, wordNeg, repr, wordRepr]

@[rocq_alias Ptrofs.translate_eq]
theorem translate_eq (x y d : int) :
    eq (add x d) (add y d) = eq x y := by
  by_cases Hxy : x.intval = y.intval
  · have H : x = y := word_ext x y Hxy
    subst y
    rw [eq_true, eq_true]
  · have Hadd : (add x d).intval ≠ (add y d).intval := by
      intro Hval
      have Heq : add x d = add y d :=
        word_ext (add x d) (add y d) Hval
      have Hcancel := congrArg (fun z => add z (neg d)) Heq
      have Hword : x = y := by
        simpa only [add_assoc, add_neg_zero, add_zero] using Hcancel
      exact Hxy (congrArg word.intval Hword)
    simp [eq, wordEq, Hxy, Hadd]

@[rocq_alias Ptrofs.translate_ltu]
theorem translate_ltu (x y d : int)
    (HX : 0 ≤ unsigned x + unsigned d ∧
      unsigned x + unsigned d ≤ max_unsigned)
    (HY : 0 ≤ unsigned y + unsigned d ∧
      unsigned y + unsigned d ≤ max_unsigned) :
    ltu (add x d) (add y d) = ltu x y := by
  have UX : unsigned (add x d) = unsigned x + unsigned d := by
    rw [add_unsigned]
    exact unsigned_repr _ HX
  have UY : unsigned (add y d) = unsigned y + unsigned d := by
    rw [add_unsigned]
    exact unsigned_repr _ HY
  unfold ltu wordLtu
  change decide (unsigned (add x d) < unsigned (add y d)) =
    decide (unsigned x < unsigned y)
  rw [UX, UY]
  by_cases HXY : unsigned x < unsigned y
  · have HXYD : unsigned x + unsigned d < unsigned y + unsigned d := by
      omega
    simp [HXY, HXYD]
  · have HXYD : ¬unsigned x + unsigned d < unsigned y + unsigned d := by
      omega
    simp [HXY, HXYD]

@[rocq_alias Ptrofs.translate_cmpu]
theorem translate_cmpu (c : comparison) (x y d : int)
    (HX : 0 ≤ unsigned x + unsigned d ∧
      unsigned x + unsigned d ≤ max_unsigned)
    (HY : 0 ≤ unsigned y + unsigned d ∧
      unsigned y + unsigned d ≤ max_unsigned) :
    cmpu c (add x d) (add y d) = cmpu c x y := by
  cases c with
  | Ceq => exact translate_eq x y d
  | Cne =>
      change Bool.not (eq (add x d) (add y d)) = Bool.not (eq x y)
      rw [translate_eq x y d]
  | Clt => exact translate_ltu x y d HX HY
  | Cle =>
      change Bool.not (ltu (add y d) (add x d)) = Bool.not (ltu y x)
      rw [translate_ltu y x d HY HX]
  | Cgt => exact translate_ltu y x d HY HX
  | Cge =>
      change Bool.not (ltu (add x d) (add y d)) = Bool.not (ltu x y)
      rw [translate_ltu x y d HX HY]

@[rocq_alias Ptrofs.sub_idem]
theorem sub_idem (x : int) : sub x x = zero := by
  apply word_ext
  simp [sub, zero, wordSub, repr, wordRepr]

@[rocq_alias Ptrofs.sub_add_l]
theorem sub_add_l (x y z : int) : sub (add x y) z = add (sub x z) y := by
  apply word_ext
  simp only [sub, add, wordSub, wordAdd, wordRepr]
  rw [Int.emod_sub_emod, Int.emod_add_emod]
  congr 1
  omega

@[rocq_alias Ptrofs.sub_add_r]
theorem sub_add_r (x y z : int) :
    sub x (add y z) = add (sub x z) (neg y) := by
  apply word_ext
  simp only [sub, add, neg, wordSub, wordAdd, wordNeg, wordRepr]
  let M := wordModulus wordsize
  change _root_.Int.ModEq M
    (x.intval - (y.intval + z.intval) % M)
    ((x.intval - z.intval) % M + (-y.intval) % M)
  have HYZ : _root_.Int.ModEq M ((y.intval + z.intval) % M)
      (y.intval + z.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HXZ : _root_.Int.ModEq M ((x.intval - z.intval) % M)
      (x.intval - z.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HNY : _root_.Int.ModEq M ((-y.intval) % M) (-y.intval) := by
    unfold _root_.Int.ModEq
    rw [_root_.Int.emod_emod]
  have HLEFT := (_root_.Int.ModEq.refl x.intval).sub HYZ
  have HRIGHT := HXZ.add HNY
  rw [show x.intval - (y.intval + z.intval) =
      (x.intval - z.intval) + -y.intval by omega] at HLEFT
  exact HLEFT.trans HRIGHT.symm

@[rocq_alias Ptrofs.agree32]
def agree32 (a : Ptrofs.int) (b : Int.int) : Prop :=
  Ptrofs.unsigned a = Int.unsigned b

@[rocq_alias Ptrofs.agree32_repr]
theorem agree32_repr (H : Archi.ptr64 = false) (i : _root_.Int) :
    agree32 (Ptrofs.repr i) (Int.repr i) := by
  unfold agree32
  rw [Ptrofs.unsigned_repr_eq, Int.unsigned_repr_eq,
    Ptrofs.modulus_eq32 H]

@[rocq_alias Ptrofs.agree32_signed]
theorem agree32_signed (H : Archi.ptr64 = false)
    (a : Ptrofs.int) (b : Int.int) (AGREE : agree32 a b) :
    Ptrofs.signed a = Int.signed b := by
  unfold agree32 at AGREE
  unfold Ptrofs.signed Int.signed wordSigned
  simp only [Ptrofs.wordsize, H, Bool.false_eq_true, if_false]
  change a.intval = b.intval at AGREE
  rw [AGREE]

@[rocq_alias Ptrofs.agree32_of_int]
theorem agree32_of_int (H : Archi.ptr64 = false) (b : Int.int) :
    agree32 (Ptrofs.of_int b) b := by
  unfold Ptrofs.of_int
  simpa only [Int.repr_unsigned] using
    agree32_repr H (Int.unsigned b)

@[rocq_alias Ptrofs.agree32_of_ints]
theorem agree32_of_ints (H : Archi.ptr64 = false) (b : Int.int) :
    agree32 (Ptrofs.of_ints b) b := by
  unfold Ptrofs.of_ints
  simpa only [Int.repr_signed] using
    agree32_repr H (Int.signed b)

@[rocq_alias Ptrofs.agree32_of_int_eq]
theorem agree32_of_int_eq (a : Ptrofs.int) (b : Int.int)
    (AGREE : agree32 a b) : Ptrofs.of_int b = a := by
  unfold agree32 at AGREE
  unfold Ptrofs.of_int
  rw [← AGREE]
  exact Ptrofs.repr_unsigned a

@[rocq_alias Ptrofs.agree32_of_ints_eq]
theorem agree32_of_ints_eq (H : Archi.ptr64 = false)
    (a : Ptrofs.int) (b : Int.int) (AGREE : agree32 a b) :
    Ptrofs.of_ints b = a := by
  unfold Ptrofs.of_ints
  rw [← agree32_signed H a b AGREE]
  exact Ptrofs.repr_signed a

@[rocq_alias Ptrofs.agree32_to_int]
theorem agree32_to_int (H : Archi.ptr64 = false) (a : Ptrofs.int) :
    agree32 a (Ptrofs.to_int a) := by
  unfold Ptrofs.to_int
  simpa only [Ptrofs.repr_unsigned] using
    agree32_repr H (Ptrofs.unsigned a)

@[rocq_alias Ptrofs.agree32_to_int_eq]
theorem agree32_to_int_eq (a : Ptrofs.int) (b : Int.int)
    (AGREE : agree32 a b) : Ptrofs.to_int a = b := by
  unfold agree32 at AGREE
  unfold Ptrofs.to_int
  rw [AGREE]
  exact Int.repr_unsigned b

@[rocq_alias Ptrofs.agree32_neg]
theorem agree32_neg (H : Archi.ptr64 = false)
    (a1 : Ptrofs.int) (b1 : Int.int) (AGREE1 : agree32 a1 b1) :
    agree32 (Ptrofs.neg a1) (Int.neg b1) := by
  unfold agree32 Ptrofs.unsigned Ptrofs.intval
    Int.unsigned Int.intval at AGREE1 ⊢
  unfold Ptrofs.neg Int.neg wordNeg
  simp only [wordRepr]
  rw [AGREE1]
  simp [Ptrofs.wordsize, H]

@[rocq_alias Ptrofs.agree32_add]
theorem agree32_add (H : Archi.ptr64 = false)
    (a1 : Ptrofs.int) (b1 : Int.int)
    (a2 : Ptrofs.int) (b2 : Int.int)
    (AGREE1 : agree32 a1 b1) (AGREE2 : agree32 a2 b2) :
    agree32 (Ptrofs.add a1 a2) (Int.add b1 b2) := by
  unfold agree32 Ptrofs.unsigned Ptrofs.intval
    Int.unsigned Int.intval at AGREE1 AGREE2 ⊢
  unfold Ptrofs.add Int.add wordAdd
  simp only [wordRepr]
  rw [AGREE1, AGREE2]
  simp [Ptrofs.wordsize, H]

@[rocq_alias Ptrofs.agree32_sub]
theorem agree32_sub (H : Archi.ptr64 = false)
    (a1 : Ptrofs.int) (b1 : Int.int)
    (a2 : Ptrofs.int) (b2 : Int.int)
    (AGREE1 : agree32 a1 b1) (AGREE2 : agree32 a2 b2) :
    agree32 (Ptrofs.sub a1 a2) (Int.sub b1 b2) := by
  unfold agree32 Ptrofs.unsigned Ptrofs.intval
    Int.unsigned Int.intval at AGREE1 AGREE2 ⊢
  unfold Ptrofs.sub Int.sub wordSub
  simp only [wordRepr]
  rw [AGREE1, AGREE2]
  simp [Ptrofs.wordsize, H]

@[rocq_alias Ptrofs.agree32_mul]
theorem agree32_mul (H : Archi.ptr64 = false)
    (a1 : Ptrofs.int) (b1 : Int.int)
    (a2 : Ptrofs.int) (b2 : Int.int)
    (AGREE1 : agree32 a1 b1) (AGREE2 : agree32 a2 b2) :
    agree32 (Ptrofs.mul a1 a2) (Int.mul b1 b2) := by
  unfold agree32 Ptrofs.unsigned Ptrofs.intval
    Int.unsigned Int.intval at AGREE1 AGREE2 ⊢
  unfold Ptrofs.mul Int.mul wordMul
  simp only [wordRepr]
  rw [AGREE1, AGREE2]
  simp [Ptrofs.wordsize, H]

@[rocq_alias Ptrofs.agree32_divs]
theorem agree32_divs (H : Archi.ptr64 = false)
    (a1 : Ptrofs.int) (b1 : Int.int)
    (a2 : Ptrofs.int) (b2 : Int.int)
    (AGREE1 : agree32 a1 b1) (AGREE2 : agree32 a2 b2) :
    agree32 (Ptrofs.divs a1 a2) (Int.divs b1 b2) := by
  have SIGNED1 := agree32_signed H a1 b1 AGREE1
  have SIGNED2 := agree32_signed H a2 b2 AGREE2
  change wordSigned a1 = wordSigned b1 at SIGNED1
  change wordSigned a2 = wordSigned b2 at SIGNED2
  unfold agree32 Ptrofs.unsigned Ptrofs.intval Int.unsigned Int.intval
  unfold Ptrofs.divs Int.divs wordDivs
  simp only [wordRepr]
  rw [SIGNED1, SIGNED2]
  simp [Ptrofs.wordsize, H]

@[rocq_alias Ptrofs.agree64]
def agree64 (a : Ptrofs.int) (b : Int64.int) : Prop :=
  Ptrofs.unsigned a = Int64.unsigned b

@[rocq_alias Ptrofs.agree64_repr]
theorem agree64_repr (H : Archi.ptr64 = true) (i : _root_.Int) :
    agree64 (Ptrofs.repr i) (Int64.repr i) := by
  unfold agree64
  rw [Ptrofs.unsigned_repr_eq, Int64.unsigned_repr_eq,
    Ptrofs.modulus_eq64 H]

@[rocq_alias Ptrofs.agree64_signed]
theorem agree64_signed (H : Archi.ptr64 = true)
    (a : Ptrofs.int) (b : Int64.int) (AGREE : agree64 a b) :
    Ptrofs.signed a = Int64.signed b := by
  unfold agree64 at AGREE
  unfold Ptrofs.signed Int64.signed wordSigned
  simp only [Ptrofs.wordsize, H, if_true]
  change a.intval = b.intval at AGREE
  rw [AGREE]

@[rocq_alias Ptrofs.agree64_of_int]
theorem agree64_of_int (H : Archi.ptr64 = true) (b : Int64.int) :
    agree64 (Ptrofs.of_int64 b) b := by
  unfold Ptrofs.of_int64
  simpa only [Int64.repr_unsigned] using
    agree64_repr H (Int64.unsigned b)

@[rocq_alias Ptrofs.agree64_of_int_eq]
theorem agree64_of_int_eq (a : Ptrofs.int) (b : Int64.int)
    (AGREE : agree64 a b) : Ptrofs.of_int64 b = a := by
  unfold agree64 at AGREE
  unfold Ptrofs.of_int64
  rw [← AGREE]
  exact Ptrofs.repr_unsigned a

@[rocq_alias Ptrofs.agree64_to_int]
theorem agree64_to_int (H : Archi.ptr64 = true) (a : Ptrofs.int) :
    agree64 a (Ptrofs.to_int64 a) := by
  unfold Ptrofs.to_int64
  simpa only [Ptrofs.repr_unsigned] using
    agree64_repr H (Ptrofs.unsigned a)

@[rocq_alias Ptrofs.agree64_to_int_eq]
theorem agree64_to_int_eq (a : Ptrofs.int) (b : Int64.int)
    (AGREE : agree64 a b) : Ptrofs.to_int64 a = b := by
  unfold agree64 at AGREE
  unfold Ptrofs.to_int64
  rw [AGREE]
  exact Int64.repr_unsigned b

@[rocq_alias Ptrofs.agree64_neg]
theorem agree64_neg (H : Archi.ptr64 = true)
    (a1 : Ptrofs.int) (b1 : Int64.int) (AGREE1 : agree64 a1 b1) :
    agree64 (Ptrofs.neg a1) (Int64.neg b1) := by
  unfold agree64 Ptrofs.unsigned Ptrofs.intval
    Int64.unsigned Int64.intval at AGREE1 ⊢
  unfold Ptrofs.neg Int64.neg wordNeg
  simp only [wordRepr]
  rw [AGREE1]
  simp [Ptrofs.wordsize, H]

@[rocq_alias Ptrofs.agree64_add]
theorem agree64_add (H : Archi.ptr64 = true)
    (a1 : Ptrofs.int) (b1 : Int64.int)
    (a2 : Ptrofs.int) (b2 : Int64.int)
    (AGREE1 : agree64 a1 b1) (AGREE2 : agree64 a2 b2) :
    agree64 (Ptrofs.add a1 a2) (Int64.add b1 b2) := by
  unfold agree64 Ptrofs.unsigned Ptrofs.intval
    Int64.unsigned Int64.intval at AGREE1 AGREE2 ⊢
  unfold Ptrofs.add Int64.add wordAdd
  simp only [wordRepr]
  rw [AGREE1, AGREE2]
  simp [Ptrofs.wordsize, H]

@[rocq_alias Ptrofs.agree64_sub]
theorem agree64_sub (H : Archi.ptr64 = true)
    (a1 : Ptrofs.int) (b1 : Int64.int)
    (a2 : Ptrofs.int) (b2 : Int64.int)
    (AGREE1 : agree64 a1 b1) (AGREE2 : agree64 a2 b2) :
    agree64 (Ptrofs.sub a1 a2) (Int64.sub b1 b2) := by
  unfold agree64 Ptrofs.unsigned Ptrofs.intval
    Int64.unsigned Int64.intval at AGREE1 AGREE2 ⊢
  unfold Ptrofs.sub Int64.sub wordSub
  simp only [wordRepr]
  rw [AGREE1, AGREE2]
  simp [Ptrofs.wordsize, H]

@[rocq_alias Ptrofs.agree64_mul]
theorem agree64_mul (H : Archi.ptr64 = true)
    (a1 : Ptrofs.int) (b1 : Int64.int)
    (a2 : Ptrofs.int) (b2 : Int64.int)
    (AGREE1 : agree64 a1 b1) (AGREE2 : agree64 a2 b2) :
    agree64 (Ptrofs.mul a1 a2) (Int64.mul b1 b2) := by
  unfold agree64 Ptrofs.unsigned Ptrofs.intval
    Int64.unsigned Int64.intval at AGREE1 AGREE2 ⊢
  unfold Ptrofs.mul Int64.mul wordMul
  simp only [wordRepr]
  rw [AGREE1, AGREE2]
  simp [Ptrofs.wordsize, H]

@[rocq_alias Ptrofs.agree64_divs]
theorem agree64_divs (H : Archi.ptr64 = true)
    (a1 : Ptrofs.int) (b1 : Int64.int)
    (a2 : Ptrofs.int) (b2 : Int64.int)
    (AGREE1 : agree64 a1 b1) (AGREE2 : agree64 a2 b2) :
    agree64 (Ptrofs.divs a1 a2) (Int64.divs b1 b2) := by
  have SIGNED1 := agree64_signed H a1 b1 AGREE1
  have SIGNED2 := agree64_signed H a2 b2 AGREE2
  change wordSigned a1 = wordSigned b1 at SIGNED1
  change wordSigned a2 = wordSigned b2 at SIGNED2
  unfold agree64 Ptrofs.unsigned Ptrofs.intval
    Int64.unsigned Int64.intval
  unfold Ptrofs.divs Int64.divs wordDivs
  simp only [wordRepr]
  rw [SIGNED1, SIGNED2]
  simp [Ptrofs.wordsize, H]

@[rocq_alias Ptrofs.of_int_to_int]
theorem of_int_to_int (n : int) (H : Archi.ptr64 = false) :
    of_int (to_int n) = n := by
  apply word_ext
  have Hlt := n.intrange.2
  simp [Ptrofs.wordsize, H] at Hlt
  simp only [of_int, to_int, Int.repr, Ptrofs.repr, wordRepr,
    Int.unsigned, Int.intval, Ptrofs.unsigned, Ptrofs.intval,
    Ptrofs.wordsize, H, Bool.false_eq_true, if_false]
  rw [_root_.Int.emod_emod]
  exact _root_.Int.emod_eq_of_lt n.intrange.1 Hlt

@[rocq_alias Ptrofs.to_int_of_int]
theorem to_int_of_int (n : Int.int) (H : Archi.ptr64 = false) :
    to_int (of_int n) = n := by
  apply word_ext
  have Hlt := n.intrange.2
  simp only [to_int, of_int, Int.repr, Ptrofs.repr, wordRepr,
    Ptrofs.unsigned, Ptrofs.intval, Int.unsigned, Int.intval,
    Ptrofs.wordsize, H, Bool.false_eq_true, if_false]
  rw [_root_.Int.emod_emod]
  exact _root_.Int.emod_eq_of_lt n.intrange.1 Hlt

@[rocq_alias Ptrofs.of_int64_to_int64]
theorem of_int64_to_int64 (n : int) (H : Archi.ptr64 = true) :
    of_int64 (to_int64 n) = n := by
  apply word_ext
  have Hlt := n.intrange.2
  simp [Ptrofs.wordsize, H] at Hlt
  simp only [of_int64, to_int64, Int64.repr, Ptrofs.repr, wordRepr,
    Int64.unsigned, Int64.intval, Ptrofs.unsigned, Ptrofs.intval,
    Ptrofs.wordsize, H, if_true]
  rw [Int.emod_emod]
  exact Int.emod_eq_of_lt n.intrange.1 Hlt

@[rocq_alias Ptrofs.to_int64_of_int64]
theorem to_int64_of_int64 (n : Int64.int) (H : Archi.ptr64 = true) :
    to_int64 (of_int64 n) = n := by
  apply word_ext
  have Hlt := n.intrange.2
  simp only [to_int64, of_int64, Int64.repr, Ptrofs.repr, wordRepr,
    Ptrofs.unsigned, Ptrofs.intval, Int64.unsigned, Int64.intval,
    Ptrofs.wordsize, H, if_true]
  rw [_root_.Int.emod_emod]
  exact _root_.Int.emod_eq_of_lt n.intrange.1 Hlt

@[rocq_alias Ptrofs.not_ltu]
theorem not_ltu (x y : int) :
    (!ltu y x) = (ltu x y || eq x y) := by
  unfold ltu wordLtu eq wordEq
  refine (@Bool.eq_iff_iff (!decide (x.intval > y.intval))
    (decide (x.intval < y.intval) ||
      decide (x.intval = y.intval))).mpr ?_
  rw [Bool.not_eq]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro H
    have HREV : ¬ x.intval > y.intval := by
      intro HLT
      exact H (decide_eq_true HLT)
    omega
  · intro H HDEC
    have HREV : x.intval > y.intval := of_decide_eq_true HDEC
    rcases H with HLT | HEQ <;> omega

@[rocq_alias Ptrofs.ltu_not]
theorem ltu_not (x y : int) :
    ltu y x = ((!ltu x y) && (!eq x y)) := by
  rw [← Bool.not_or, ← not_ltu x y, Bool.not_not]

end Ptrofs

@[rocq_alias ptrofs]
abbrev ptrofs := Ptrofs.int

end ClightPlus
